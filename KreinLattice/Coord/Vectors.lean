import Mathlib
import KreinLattice.Lattice.Space

/-!
# The vectors of an affine space form an abelian group

In `KreinLattice.Lattice.Space` it is shown by lattice geometry that the vectors (atoms
outside the hyperplane at infinity `H`) with `vadd` and `vneg` satisfy the axioms of an
abelian group: `vadd_assoc'` (via translations and Desargues), `vadd_o_left`,
`vadd_o_right`, `vadd_neg_left` and `vadd_comm'`. This file packages these facts as a
Mathlib `AddCommGroup` on the type `V.Vector`.
-/

namespace KreinLattice

open RelLattice

universe v

variable {α : Type v} [RelLattice α]

namespace Space

variable (V : Space α)

/-- The vectors of the space: the atoms outside `H`. -/
def Vector : Type v := {X : α // V.IsVector X}

variable {V}

/-- Two vectors are equal if their atoms are equal. -/
@[ext] theorem Vector.ext {X Y : V.Vector} (h : X.val = Y.val) : X = Y := Subtype.ext h

instance : Zero V.Vector := ⟨⟨V.o, V.o_vector⟩⟩

noncomputable instance [AC α] [ThirdAtom α] [DimThree α] : Add V.Vector :=
  ⟨fun X Y ↦ ⟨V.vadd X.val Y.val, V.vadd_vector X.property Y.property⟩⟩

noncomputable instance [AC α] [ThirdAtom α] [DimThree α] : Neg V.Vector :=
  ⟨fun X ↦ ⟨V.vneg X.val, V.vneg_vector X.property⟩⟩

/-- **The vectors form an abelian group.** Each field is a theorem of
`KreinLattice.Lattice.Space`. -/
noncomputable instance vectorGroup [AC α] [ThirdAtom α] [DimThree α] :
    AddCommGroup V.Vector where
  add_assoc X Y Z := Vector.ext (V.vadd_assoc' X.property Y.property Z.property)
  zero_add X := Vector.ext (V.vadd_o_left X.val)
  add_zero X := Vector.ext (V.vadd_o_right X.property)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel X := Vector.ext (V.vadd_neg_left X.property)
  add_comm X Y := Vector.ext (V.vadd_comm' X.property Y.property)

end Space

end KreinLattice
