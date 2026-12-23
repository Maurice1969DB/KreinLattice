import Mathlib
import KreinLattice.Lattice.VectorSpace
import KreinLattice.Coord.ScalarRing
import KreinLattice.Coord.Vectors

/-!
# The vectors form a vector space over the scalars

Choose a unit vector `E ≠ o` (`UnitPoint`). The scalars are the vectors on the line `o ⋎ E`;
with an auxiliary point `W` outside that line they form the division ring
`WithUnit.Scalar`, here called `D`.

Vectors are multiplied **on the right**: `X · λ = smul E X λ`. A Mathlib `Module` acts on
the left, so `X · λ` becomes `op λ • X`, an action of `Dᵐᵒᵖ`:
`(op a * op b) • X = op (b a) • X = X · (b a) = (X · b) · a = op a • (op b • X)`.

Main results:
* `UnitPoint.vectorSpace`: the `Module Dᵐᵒᵖ` instance;
* `UnitPoint.line_span`: a line through `o` is the span of one vector;
* `UnitPoint.subspace`: elements above `o` give submodules, with `subspace_le_iff`,
  `subspace_join` and `subspace_plane`.
-/

namespace KreinLattice

open RelLattice

universe v

variable {α : Type v} [RelLattice α]

namespace Space

/-- **A unit vector**: a vector `E ≠ o`. It determines the scalars (the vectors on
`o ⋎ E`) and serves as the scalar 1. -/
structure UnitPoint (V : Space α) where
  /-- The unit vector. -/
  E : α
  hE : V.IsVector E
  hEo : E ≠ V.o

variable {V : Space α}

namespace UnitPoint

variable [AC α] [ThirdAtom α] [DimThree α] (U : V.UnitPoint)

/-- There is an auxiliary point `W` outside the line `o ⋎ E`. -/
theorem aux_exists : ∃ W, V.IsVector W ∧ ¬ W ≼ V.o ⋎ U.E := V.vector_outside U.hE.1

/-- The chosen auxiliary point `W`; the choice does not matter (`sum_indep`, `mul_indep`). -/
noncomputable def W : α := Classical.choose U.aux_exists

/-- `W` is a vector. -/
theorem hW : V.IsVector U.W := (Classical.choose_spec U.aux_exists).1

/-- `W` lies outside `o ⋎ E`. -/
theorem hWl : ¬ U.W ≼ V.o ⋎ U.E := (Classical.choose_spec U.aux_exists).2

/-- **The division ring** of the space: the frame on `o ⋎ E` with auxiliary point `W`,
with `E` as 1. -/
noncomputable def field : WithUnit α where
  A := V.frame U.hE U.hEo U.hW U.hWl
  e := U.E
  he := V.scalar_on U.hE U.hEo U.hW U.hWl U.hE (rle_join_right _ _)
  heo := U.hEo

/-- **`D`**: the scalars, a `DivisionRing` (`scalarDivisionRing`). -/
abbrev D : Type v := U.field.Scalar

/-- A scalar is a vector on the line `o ⋎ E`. -/
theorem scalar_facts (x : U.D) : V.IsVector x.val ∧ x.val ≼ V.o ⋎ U.E :=
  V.vector_of_scalar U.hE U.hEo U.hW U.hWl x.property

/-- **Scalar multiplication**, on the right: `op λ • X = X · λ`. -/
noncomputable instance : SMul U.Dᵐᵒᵖ V.Vector :=
  ⟨fun c X ↦ ⟨V.smul U.E X.val c.unop.val,
    (V.smul_vector U.hE U.hEo X.property (U.scalar_facts c.unop).1
      (U.scalar_facts c.unop).2).1⟩⟩

/-- The scalar action is the construction `smul`. -/
theorem val_smul (c : U.Dᵐᵒᵖ) (X : V.Vector) :
    (c • X).val = V.smul U.E X.val c.unop.val := rfl

/-- **The vectors form a vector space over `D`** (on the right, so a `Module` over `Dᵐᵒᵖ`).
Each field is a theorem of `KreinLattice.Lattice.VectorSpace`. -/
noncomputable instance vectorSpace : Module U.Dᵐᵒᵖ V.Vector where
  -- X · 1 = X
  one_smul X := Vector.ext (V.smul_one U.hE U.hEo X.property)
  -- X · (b a) = (X · b) · a; the product of D is `mul`, which agrees with `smul`
  mul_smul a b X := by
    have ha := U.scalar_facts a.unop
    have hb := U.scalar_facts b.unop
    apply Vector.ext
    change V.smul U.E X.val ((V.frame U.hE U.hEo U.hW U.hWl).mul U.E b.unop.val a.unop.val) =
      V.smul U.E (V.smul U.E X.val b.unop.val) a.unop.val
    rw [← V.smul_frame U.hE U.hEo U.hW U.hWl hb.1 hb.2 ha.1 ha.2]
    exact V.smul_smul U.hE U.hEo X.property hb.1 hb.2 ha.1 ha.2
  -- o · λ = o
  smul_zero c := Vector.ext (V.smul_o U.E c.unop.val)
  -- (X + Y) · λ = X · λ + Y · λ
  smul_add c X Y := by
    exact Vector.ext (V.smul_vadd U.hE U.hEo X.property Y.property
      (U.scalar_facts c.unop).1 (U.scalar_facts c.unop).2)
  -- X · (a + b) = X · a + X · b; the sum of D is `sum`, which agrees with `vadd`
  add_smul a b X := by
    have ha := U.scalar_facts a.unop
    have hb := U.scalar_facts b.unop
    apply Vector.ext
    change V.smul U.E X.val ((V.frame U.hE U.hEo U.hW U.hWl).sum a.unop.val b.unop.val) =
      V.vadd (V.smul U.E X.val a.unop.val) (V.smul U.E X.val b.unop.val)
    rw [← V.vadd_frame U.hE U.hEo U.hW U.hWl ha.1 ha.2 hb.1 hb.2]
    exact V.smul_sum U.hE U.hEo X.property ha.1 ha.2 hb.1 hb.2
  -- X · 0 = o
  zero_smul X := Vector.ext (V.smul_scalar_zero U.hE U.hEo X.property)

/-! ### Lines through `o` are spans of one vector -/

/-- The unit vector `E` as an element of the vector space. -/
def vecE : V.Vector := ⟨U.E, U.hE⟩

/-- A scalar as a vector (a point of `o ⋎ E`). -/
def scalarVec (x : U.D) : V.Vector := ⟨x.val, (U.scalar_facts x).1⟩

/-- Every vector on `o ⋎ E` is a scalar. -/
theorem scalar_of (Y : V.Vector) (hY : Y.val ≼ V.o ⋎ U.E) :
    ∃ x : U.D, U.scalarVec x = Y :=
  ⟨⟨Y.val, V.scalar_on U.hE U.hEo U.hW U.hWl Y.property hY⟩, rfl⟩

/-- `E · x = x`: the scalar `x` is the unit vector dilated by `x` (`smul_E`). -/
theorem smul_vecE (x : U.D) : MulOpposite.op x • U.vecE = U.scalarVec x :=
  Vector.ext (V.smul_E U.hE U.hEo (U.scalar_facts x).1 (U.scalar_facts x).2)

/-- **A line through `o` is the span of one vector**: `Y` lies on `o ⋎ X` iff
`Y = X · λ` for a scalar `λ`. For `X` on `o ⋎ E` write `X = E · ξ`, `Y = E · η` and take
`λ = ξ⁻¹ η`; for `X` outside `o ⋎ E` use `smul_covers`. -/
theorem line_span (X Y : V.Vector) :
    Y ∈ Submodule.span U.Dᵐᵒᵖ {X} ↔ Y.val ≼ V.o ⋎ X.val := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact (V.smul_vector U.hE U.hEo X.property (U.scalar_facts a.unop).1
      (U.scalar_facts a.unop).2).2
  intro hY
  rcases Classical.em (X.val = V.o) with hXo | hXo
  · -- `X = o`, so `Y = o`.
    refine ⟨0, ?_⟩
    rw [zero_smul]
    have h : Y.val ≼ V.o := by rwa [hXo, join_self] at hY
    exact (Vector.ext (atom_le_atom V.ho Y.property.1 h)).symm
  rcases Classical.em (X.val ≼ V.o ⋎ U.E) with hXl | hXl
  · -- `X` on `o ⋎ E`: algebra in `D`.
    have hYl : Y.val ≼ V.o ⋎ U.E := by
      have l := line_unique V.ho X.property.1 V.ho U.hE.1 (fun h ↦ hXo h.symm)
        (rle_join_left _ _) hXl
      rwa [← l]
    obtain ⟨ξ, rfl⟩ := U.scalar_of X hXl
    obtain ⟨η, rfl⟩ := U.scalar_of Y hYl
    have hξ : ξ ≠ 0 := fun h ↦ hXo (by rw [h]; rfl)
    refine ⟨MulOpposite.op (ξ⁻¹ * η), ?_⟩
    rw [← U.smul_vecE ξ, ← U.smul_vecE η, _root_.smul_smul, ← MulOpposite.op_mul,
      mul_inv_cancel_left₀ hξ]
  · -- `X` outside `o ⋎ E`: geometry.
    obtain ⟨l, hl, hll, e⟩ := V.smul_covers U.hE U.hEo X.property hXl Y.property hY
    obtain ⟨x, hx⟩ := U.scalar_of ⟨l, hl⟩ hll
    refine ⟨MulOpposite.op x, Vector.ext ?_⟩
    have hxl : x.val = l := congrArg (fun Z : V.Vector ↦ Z.val) hx
    rw [val_smul, MulOpposite.unop_op, hxl, e]

/-! ### Elements above `o` are subspaces -/

/-- **The subspace of `x`** (with `o ≼ x`): the vectors below `x`. It is closed under
addition (`vadd_le`) and under `X ↦ X · λ`, since `X · λ` lies on `o ⋎ X ≼ x`. -/
def subspace (x : α) (hx : V.o ≼ x) : Submodule U.Dᵐᵒᵖ V.Vector where
  carrier := {Y | Y.val ≼ x}
  add_mem' {X Y} hX hY := V.vadd_le X.property Y.property hx hX hY
  zero_mem' := hx
  smul_mem' c X hX := rle_trans _ _ _
    (V.smul_vector U.hE U.hEo X.property (U.scalar_facts c.unop).1
      (U.scalar_facts c.unop).2).2 (join_rle _ _ _ hx hX)

/-- Membership in `subspace x`. -/
theorem mem_subspace {x : α} {hx : V.o ≼ x} {Y : V.Vector} :
    Y ∈ U.subspace x hx ↔ Y.val ≼ x := Iff.rfl

/-- **The order is preserved and reflected**: `subspace x ≤ subspace y` iff `x ≼ y`
(`le_via_vectors`). -/
theorem subspace_le_iff {x y : α} (hx : V.o ≼ x) (hy : V.o ≼ y) :
    U.subspace x hx ≤ U.subspace y hy ↔ x ≼ y :=
  ⟨fun h ↦ V.le_via_vectors hx hy fun Y hY hYx ↦ h (show ⟨Y, hY⟩ ∈ U.subspace x hx from hYx),
    fun h _ hY ↦ rle_trans _ _ _ hY h⟩

/-- The line `o ⋎ X` gives the span of `X` (`line_span`). -/
theorem subspace_line (X : V.Vector) :
    U.subspace (V.o ⋎ X.val) (rle_join_left _ _) = Submodule.span U.Dᵐᵒᵖ {X} := by
  ext Y; exact (U.line_span X Y).symm

/-- **Join with a vector is sum with a span**: `subspace (x ⋎ Y) = subspace x ⊔ span {Y}`.
For `⊆`: if `Z ≼ x ⋎ Y` and `Z ⋠ x`, `join_split` gives `A ≼ x` with `AZ ∥ oY`; the
translation by `−A` shows that `−A + Z` lies on `o ⋎ Y`, and `Z = A + (−A + Z)`. -/
theorem subspace_join (x : α) (hx : V.o ≼ x) (Y : V.Vector) :
    U.subspace (x ⋎ Y.val) (rle_trans _ _ _ hx (rle_join_left _ _)) =
      U.subspace x hx ⊔ Submodule.span U.Dᵐᵒᵖ {Y} := by
  apply le_antisymm
  · intro Z hZ
    rw [mem_subspace] at hZ
    rcases Classical.em (Z.val ≼ x) with hZx | hZx
    · exact Submodule.mem_sup_left hZx
    rcases Classical.em (Y.val = V.o) with hYo | hYo
    · -- `Y = o`, so `x ⋎ Y = x`.
      exfalso; apply hZx
      have e : x ⋎ V.o = x :=
        rle_antisymm _ _ (join_rle _ _ _ (rle_refl _) hx) (rle_join_left _ _)
      rwa [hYo, e] at hZ
    obtain ⟨A, hA, hAx, hAZ, e⟩ := V.join_split hx Y.property hYo Z.property hZ hZx
    let Av : V.Vector := ⟨A, hA⟩
    -- `−A + Z` lies on `o ⋎ Y`.
    have hW : (-Av + Z).val ≼ V.o ⋎ Y.val := by
      obtain ⟨h1, h2⟩ := V.translation (V.vneg_vector hA) hA Z.property hAZ
      rw [V.vadd_neg_left hA, e] at h2
      rw [V.vadd_neg_left hA] at h1
      have hWv := V.vadd_vector (V.vneg_vector hA) Z.property
      have l := V.line_o hWv (fun h ↦ h1 h.symm)
      rw [h2, V.line_o Y.property hYo] at l
      change V.vadd (V.vneg A) Z.val ≼ V.o ⋎ Y.val
      rw [l]; exact rle_join_right _ _
    rw [← add_neg_cancel_left Av Z]
    exact Submodule.add_mem_sup (show Av ∈ U.subspace x hx from hAx) ((U.line_span Y _).2 hW)
  · apply sup_le
    · exact (U.subspace_le_iff _ _).2 (rle_join_left _ _)
    · rw [← U.subspace_line]
      exact (U.subspace_le_iff _ _).2
        (join_rle _ _ _ (rle_trans _ _ _ hx (rle_join_left _ _)) (rle_join_right _ _))

/-- **The plane `o ⋎ X ⋎ Y` is the span of `X` and `Y`.** -/
theorem subspace_plane (X Y : V.Vector) :
    U.subspace (V.o ⋎ X.val ⋎ Y.val)
        (rle_trans _ _ _ (rle_join_left _ _) (rle_join_left _ _)) =
      Submodule.span U.Dᵐᵒᵖ {X, Y} := by
  rw [U.subspace_join (V.o ⋎ X.val) (rle_join_left _ _) Y, U.subspace_line,
    Submodule.span_insert]

end UnitPoint

end Space

end KreinLattice
