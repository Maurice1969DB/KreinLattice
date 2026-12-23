import Mathlib
import KreinLattice.Lattice.Scalars

/-!
# The scalars of a frame form a division ring

In `KreinLattice.Lattice.Scalars` it is shown by lattice geometry that the points of the
line `ℓ` other than `u = ∞`, with `sum`, `neg`, `mul` and `inv`, satisfy the axioms of a
division ring. This file packages these facts as a Mathlib object:

* `WithUnit α`: a frame together with a unit point `e` (the scalar 1);
* `WithUnit.Scalar B`: the scalars of such a frame, as a type;
* `WithUnit.scalarDivisionRing`: the `DivisionRing` instance on `B.Scalar`.
-/

namespace KreinLattice

open RelLattice

universe v

variable {α : Type v} [RelLattice α]

/-- A frame with a unit point: a scalar `e ≠ 0` that serves as 1. -/
structure WithUnit (α : Type v) [RelLattice α] where
  /-- The frame (`o = 0`, `u = ∞`, `w`, `P`). -/
  A : Frame α
  /-- The unit point, the scalar 1. -/
  e : α
  he : A.IsScalar e
  heo : e ≠ A.o

namespace WithUnit

variable (B : WithUnit α)

/-- The scalars of the frame: the points of `ℓ` other than `u`. -/
def Scalar : Type v := {x : α // B.A.IsScalar x}

variable {B}

/-- Two scalars are equal if their points are equal. -/
@[ext] theorem Scalar.ext {x y : B.Scalar} (h : x.val = y.val) : x = y := Subtype.ext h

instance : Zero B.Scalar := ⟨⟨B.A.o, B.A.o_scalar⟩⟩
instance : One B.Scalar := ⟨⟨B.e, B.he⟩⟩

instance [AC α] : Add B.Scalar :=
  ⟨fun x y ↦ ⟨B.A.sum x.val y.val, B.A.sum_scalar x.property y.property⟩⟩
instance [AC α] : Neg B.Scalar := ⟨fun x ↦ ⟨B.A.neg x.val, B.A.neg_scalar x.property⟩⟩
instance [AC α] : Mul B.Scalar :=
  ⟨fun x y ↦ ⟨B.A.mul B.e x.val y.val, B.A.mul_scalar B.he B.heo x.property y.property⟩⟩

open Classical in
/-- The inverse, with the Mathlib convention `0⁻¹ = 0`. -/
noncomputable def invF [AC α] (x : B.Scalar) : B.Scalar :=
  if h : x.val = B.A.o then 0
  else ⟨B.A.inv B.e x.val, B.A.inv_scalar B.he B.heo x.property h⟩

noncomputable instance [AC α] : Inv B.Scalar := ⟨invF⟩

/-- For `x ≠ 0`, `invF x` is the construction `inv`. -/
theorem invF_ne [AC α] (x : B.Scalar) (h : x.val ≠ B.A.o) :
    invF x = ⟨B.A.inv B.e x.val, B.A.inv_scalar B.he B.heo x.property h⟩ :=
  dite_eq_right_of_eq_false (eq_false h)

/-- `invF 0 = 0`. -/
theorem invF_zero [AC α] : invF (0 : B.Scalar) = 0 :=
  dite_eq_left_of_eq_true (eq_true rfl)

/-- Multiplication of scalars is the construction `mul`. -/
theorem val_mul [AC α] (x y : B.Scalar) : (x * y).val = B.A.mul B.e x.val y.val := rfl

/-- For `x ≠ 0`, `x⁻¹` is the construction `inv`. -/
theorem val_inv [AC α] (x : B.Scalar) (h : x.val ≠ B.A.o) :
    (x⁻¹).val = B.A.inv B.e x.val := by
  change (invF x).val = _
  rw [invF_ne x h]

/-- **The scalars form a division ring.** Each field is a theorem of
`KreinLattice.Lattice.Scalars`. -/
noncomputable instance scalarDivisionRing [AC α] [ThirdAtom α] [DimThree α] :
    DivisionRing B.Scalar where
  add_assoc x y z := Scalar.ext (B.A.sum_assoc x.property y.property z.property)
  zero_add x := Scalar.ext (B.A.sum_zero_left x.property)
  add_zero x := Scalar.ext (B.A.sum_zero_right x.property)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := Scalar.ext (by
    change B.A.sum (B.A.neg x.val) x.val = B.A.o
    rw [B.A.sum_comm (B.A.neg_scalar x.property) x.property]
    exact B.A.sum_neg x.property)
  add_comm x y := Scalar.ext (B.A.sum_comm x.property y.property)
  left_distrib x y z :=
    Scalar.ext (B.A.distrib_left B.he B.heo x.property y.property z.property)
  right_distrib x y z :=
    Scalar.ext (B.A.distrib_right B.he B.heo x.property y.property z.property)
  zero_mul x := Scalar.ext (B.A.mul_zero_left B.he B.heo x.property)
  mul_zero x := Scalar.ext (B.A.mul_zero_right B.he B.heo x.property)
  mul_assoc x y z := Scalar.ext (B.A.mul_assoc' B.he B.heo x.property y.property z.property)
  one_mul x := Scalar.ext (B.A.mul_one_left B.he B.heo x.property)
  mul_one x := Scalar.ext (B.A.mul_one_right B.he B.heo x.property)
  exists_pair_ne := ⟨0, 1, fun h ↦ B.heo (congrArg Subtype.val h).symm⟩
  mul_inv_cancel x hx := by
    have hxo : x.val ≠ B.A.o := fun h ↦ hx (Scalar.ext h)
    apply Scalar.ext
    rw [val_mul, val_inv x hxo]
    exact B.A.mul_inv_right B.he B.heo x.property hxo
  inv_zero := invF_zero
  nnqsmul := _
  qsmul := _

end WithUnit

end KreinLattice
