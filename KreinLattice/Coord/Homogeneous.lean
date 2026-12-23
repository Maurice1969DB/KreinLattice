import Mathlib
import KreinLattice.Coord.Module

/-!
# Homogenization

The vectors (`Space.Vector`) are only the atoms outside the hyperplane `H`. To give the
atoms on `H` a place as well, we use the space `Hom = W = Vector × D` (one extra coordinate),
with `(X, a) · λ = (X · λ, a λ)`; in Mathlib this is the product of two `Dᵐᵒᵖ`-modules.

Every atom becomes a one-dimensional subspace of `W` (`point`):
* a vector `X` (not on `H`) becomes `span {(X, 1)}`;
* an atom `R` on `H` becomes `span {(Z, 0)}`, for a vector `Z ≠ o` in the direction `R`
  (`vector_on_dir`); the choice of `Z` does not matter (`point_H`).

This is a bijection between atoms and one-dimensional subspaces (`point_inj`,
`point_surj`) that respects lines (`point_line`). Every element `x` gives a subspace
`flat x` with `flat x ≤ flat y ↔ x ≼ y` (`flat_le_iff`) and `flat c = point c` for atoms.
Together this makes `flat` a point system (`Space.UnitPoint.hpointSystem` in
`KreinLattice.Form.HBridge`), the input for Holland's Theorem 3.6.
-/

namespace KreinLattice

open RelLattice

universe v

variable {α : Type v} [RelLattice α]

namespace Space

variable {V : Space α}

section

variable (V)

/-- Two vectors `≠ o` with the same direction from `o` lie on the same line through `o`. -/
theorem same_line [AC α] {Z Z' : α} (hZ : V.IsVector Z) (hZo : Z ≠ V.o)
    (hZ' : V.IsVector Z') (hZ'o : Z' ≠ V.o) (e : V.dir V.o Z' = V.dir V.o Z) :
    Z' ≼ V.o ⋎ Z := by
  rw [← V.line_o hZ hZo, ← e, V.line_o hZ' hZ'o]; exact rle_join_right _ _

/-- An atom is a vector or lies on `H`. -/
theorem atom_kinds {a : α} (ha : IsLatAtom a) : V.IsVector a ∨ a ≼ V.H := by
  rcases Classical.em (a ≼ V.H) with h | h
  · exact Or.inr h
  · exact Or.inl ⟨ha, h⟩

/-- For vectors `W, D ≠ o`: `W` lies on `o ⋎ D` iff they have the same direction from `o`. -/
theorem line_dir_iff [AC α] {W D : α} (hW : V.IsVector W) (hWo : W ≠ V.o)
    (hD : V.IsVector D) (hDo : D ≠ V.o) :
    W ≼ V.o ⋎ D ↔ V.dir V.o W = V.dir V.o D := by
  constructor
  · intro h
    have l := line_unique V.ho hW.1 V.ho hD.1 (fun e ↦ hWo e.symm) (rle_join_left _ _) h
    unfold dir; rw [l]
  · exact V.same_line hD hDo hW hWo

/-- An atom `R′` on `H` lies on the line `X ⋎ R` (`X` a vector, `R` on `H`) iff `R′ = R`:
that line meets `H` only in `R`. -/
theorem H_on_line_iff [AC α] {X R R' : α} (hX : V.IsVector X) (hR : IsLatAtom R)
    (hRH : R ≼ V.H) (hR' : IsLatAtom R') (hR'H : R' ≼ V.H) : R' ≼ X ⋎ R ↔ R' = R := by
  constructor
  · intro h
    have h2 : R' ≼ (X ⋎ R) ⋏ V.H := rle_meet _ _ _ h hR'H
    rw [V.line_dir hX hR hRH] at h2
    exact atom_le_atom hR hR' h2
  · rintro rfl; exact rle_join_right _ _

end

/-- **The join of a list** `a₁ ⋎ (a₂ ⋎ (… ⋎ 𝟎))`. -/
def seqJoin : List α → α
  | [] => 𝟎
  | a :: l => a ⋎ seqJoin l

/-- The join of a list lies below `y` iff every element does. -/
theorem seqJoin_rle (l : List α) (y : α) : seqJoin l ≼ y ↔ ∀ a ∈ l, a ≼ y := by
  induction l with
  | nil =>
    constructor
    · intro _ a ha; simp at ha
    · intro _; exact zero_rle y
  | cons a l ih =>
    change a ⋎ seqJoin l ≼ y ↔ _
    rw [List.forall_mem_cons, ← ih]
    exact ⟨fun h ↦ ⟨rle_trans _ _ _ (rle_join_left _ _) h,
      rle_trans _ _ _ (rle_join_right _ _) h⟩, fun h ↦ join_rle _ _ _ h.1 h.2⟩

namespace UnitPoint

variable [AC α] [ThirdAtom α] [DimThree α] (U : V.UnitPoint)

/-- **The homogeneous space** `W = Vector × D`, a `Module` over `Dᵐᵒᵖ`. -/
abbrev Hom : Type v := V.Vector × U.Dᵐᵒᵖ

open Classical in
/-- **The point of `W` of an atom `a`**: `span {(a, 1)}` if `a` is a vector,
`span {(Z, 0)}` if `a` lies on `H` (`Z` a chosen vector with direction `o Z = a`), and `⊥`
for non-atoms. -/
noncomputable def point (a : α) : Submodule U.Dᵐᵒᵖ U.Hom :=
  if h : V.IsVector a then Submodule.span U.Dᵐᵒᵖ {((⟨a, h⟩ : V.Vector), (1 : U.Dᵐᵒᵖ))}
  else if h2 : IsLatAtom a ∧ a ≼ V.H then
    Submodule.span U.Dᵐᵒᵖ
      {((⟨Classical.choose (V.vector_on_dir h2.1 h2.2),
          (Classical.choose_spec (V.vector_on_dir h2.1 h2.2)).1⟩ : V.Vector),
        (0 : U.Dᵐᵒᵖ))}
  else ⊥

/-- For a vector `X` the point is `span {(X, 1)}`. -/
theorem point_vector (X : V.Vector) :
    U.point X.val = Submodule.span U.Dᵐᵒᵖ {(X, (1 : U.Dᵐᵒᵖ))} := by
  unfold point
  split
  next => rfl
  next h => exact absurd X.property h

/-- Two vectors on the same line through `o` give, with last coordinate 0, the same
subspace of `W`. -/
theorem span_zero_eq (Z Z' : V.Vector) (h : Z'.val ≼ V.o ⋎ Z.val)
    (h' : Z.val ≼ V.o ⋎ Z'.val) :
    Submodule.span U.Dᵐᵒᵖ {(Z, (0 : U.Dᵐᵒᵖ))} =
      Submodule.span U.Dᵐᵒᵖ {(Z', (0 : U.Dᵐᵒᵖ))} := by
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((U.line_span Z' Z).2 h')
    exact ⟨c, by rw [Prod.smul_mk, hc, smul_zero]⟩
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((U.line_span Z Z').2 h)
    exact ⟨c, by rw [Prod.smul_mk, hc, smul_zero]⟩

/-- **For an atom `R` on `H` the point is `span {(Z, 0)}`**, for every vector `Z ≠ o`
with direction `o Z = R`. -/
theorem point_H (Z : V.Vector) (hZo : Z.val ≠ V.o) {R : α} (e : V.dir V.o Z.val = R) :
    U.point R = Submodule.span U.Dᵐᵒᵖ {(Z, (0 : U.Dᵐᵒᵖ))} := by
  have hR := V.dir_atom V.o_vector Z.property.1 (fun h ↦ hZo h.symm)
  have hRH : V.dir V.o Z.val ≼ V.H := meet_rle_right _ _
  rw [e] at hR hRH
  unfold point
  split
  next h => exact absurd hRH h.2
  next =>
    split
    next h2 =>
      obtain ⟨hZ₀, hZ₀o, e₀⟩ := Classical.choose_spec (V.vector_on_dir h2.1 h2.2)
      exact U.span_zero_eq _ Z
        (V.same_line hZ₀ hZ₀o Z.property hZo (e.trans e₀.symm))
        (V.same_line Z.property hZo hZ₀ hZ₀o (e₀.trans e.symm))
    next h2 => exact absurd ⟨hR, hRH⟩ h2

/-- For an atom `R` on `H` there is a vector `Z ≠ o` with `point R = span {(Z, 0)}`. -/
theorem point_H_exists {R : α} (hR : IsLatAtom R) (hRH : R ≼ V.H) :
    ∃ Z : V.Vector, Z.val ≠ V.o ∧ V.dir V.o Z.val = R ∧
      U.point R = Submodule.span U.Dᵐᵒᵖ {(Z, (0 : U.Dᵐᵒᵖ))} := by
  obtain ⟨Z, hZ, hZo, e⟩ := V.vector_on_dir hR hRH
  exact ⟨⟨Z, hZ⟩, hZo, e, U.point_H ⟨Z, hZ⟩ hZo e⟩

/-- **Distinct atoms give distinct points of `W`.** For two vectors, `(Y, 1) = c • (X, 1)`
gives `c = 1`; a vector and a point on `H` would give `1 = 0`; for two points on `H`,
`Z' = c • Z` lies on `o ⋎ Z`, so the directions agree. -/
theorem point_inj {a b : α} (ha : IsLatAtom a) (hb : IsLatAtom b)
    (h : U.point a = U.point b) : a = b := by
  rcases V.atom_kinds ha with haV | haH <;> rcases V.atom_kinds hb with hbV | hbH
  · -- Two vectors: the second coordinate gives `c = 1`.
    rw [U.point_vector ⟨a, haV⟩, U.point_vector ⟨b, hbV⟩] at h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_span_singleton_self _)
    have h2 : c * 1 = 1 := congrArg Prod.snd hc
    rw [mul_one] at h2
    have h1 := congrArg (fun w : U.Hom ↦ w.1.val) hc
    simpa [h2] using h1.symm
  · -- A vector and a point on `H`: the second coordinate gives `0 = 1`.
    obtain ⟨Z, -, -, eb⟩ := U.point_H_exists hb hbH
    rw [U.point_vector ⟨a, haV⟩, eb] at h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_span_singleton_self _)
    have h2 : c * 0 = 1 := congrArg Prod.snd hc
    exact absurd (mul_zero c ▸ h2) zero_ne_one
  · -- A point on `H` and a vector: as before.
    obtain ⟨Z, -, -, ea⟩ := U.point_H_exists ha haH
    rw [ea, U.point_vector ⟨b, hbV⟩] at h
    obtain ⟨c, hc⟩ :=
      Submodule.mem_span_singleton.1 (h.symm ▸ Submodule.mem_span_singleton_self _)
    have h2 : c * 0 = 1 := congrArg Prod.snd hc
    exact absurd (mul_zero c ▸ h2) zero_ne_one
  · -- Two points on `H`: `Z′ = c • Z` lies on `o ⋎ Z`.
    obtain ⟨Z, hZo, eZ, ea⟩ := U.point_H_exists ha haH
    obtain ⟨Z', hZ'o, eZ', eb⟩ := U.point_H_exists hb hbH
    rw [ea, eb] at h
    have hm := h ▸ Submodule.mem_span_singleton_self ((Z', (0 : U.Dᵐᵒᵖ)) : U.Hom)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
    rw [Prod.smul_mk, Prod.mk.injEq] at hc
    have hl : Z'.val ≼ V.o ⋎ Z.val :=
      (U.line_span Z Z').1 (Submodule.mem_span_singleton.2 ⟨c, hc.1⟩)
    have l := line_unique V.ho Z'.property.1 V.ho Z.property.1 (fun h ↦ hZ'o h.symm)
      (rle_join_left _ _) hl
    rw [← eZ, ← eZ']
    unfold dir
    rw [l]

/-- **Every one-dimensional subspace of `W` is a point.** For `w = (Y, c)` with `c ≠ 0`,
`span {w}` is the point of the vector `Y · c⁻¹`; for `c = 0`, `span {(Y, 0)}` is the point
of the direction of `oY`. -/
theorem point_surj (w : U.Hom) (hw : w ≠ 0) :
    ∃ a, IsLatAtom a ∧ U.point a = Submodule.span U.Dᵐᵒᵖ {w} := by
  obtain ⟨Y, c⟩ := w
  rcases Classical.em (c = 0) with hc | hc
  · -- `c = 0`: a point on `H`.
    subst hc
    have hYo : Y.val ≠ V.o := by
      intro h; apply hw; rw [show Y = 0 from Vector.ext h]; rfl
    exact ⟨V.dir V.o Y.val, V.dir_atom V.o_vector Y.property.1 (fun h ↦ hYo h.symm),
      U.point_H Y hYo rfl⟩
  · -- `c ≠ 0`: rescale to `(X, 1)`.
    refine ⟨(c⁻¹ • Y).val, (c⁻¹ • Y).property.1, ?_⟩
    rw [U.point_vector,
      ← Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 (inv_ne_zero hc)) ((Y, c) : U.Hom),
      Prod.smul_mk, smul_eq_mul, inv_mul_cancel₀ hc]

/-! ### Lines in `W`

For atoms `a ≠ b` and `c`: `c ≼ a ⋎ b ↔ point c ≤ point a ⊔ point b` (`point_line`).
For each kind of atom this is a computation in `D` plus a little geometry. -/

/-- **Key lemma**: `Z` lies on the line through `X` with the direction of `oD` iff `−X + Z`
is a multiple of `D`. The translation by `−X` turns the direction of `XZ` into the
direction of `o(−X + Z)`. -/
theorem diff_iff (X Z D : V.Vector) (hDo : D.val ≠ V.o) :
    Z.val ≼ X.val ⋎ V.dir V.o D.val ↔ -X + Z ∈ Submodule.span U.Dᵐᵒᵖ {D} := by
  rw [U.line_span D (-X + Z)]
  rcases Classical.em (Z = X) with rfl | hZX
  · rw [neg_add_cancel]
    exact ⟨fun _ ↦ rle_join_left _ _, fun _ ↦ rle_join_left _ _⟩
  have hXZ : X.val ≠ Z.val := fun e ↦ hZX (Vector.ext e).symm
  obtain ⟨h1, h2⟩ := V.translation (V.vneg_vector X.property) X.property Z.property hXZ
  rw [V.vadd_neg_left X.property] at h1 h2
  have hWo : (-X + Z).val ≠ V.o := fun e ↦ h1 e.symm
  have hR := V.dir_atom V.o_vector D.property.1 (fun e ↦ hDo e.symm)
  have hRH : V.dir V.o D.val ≼ V.H := meet_rle_right _ _
  rw [V.line_dir_iff (-X + Z).property hWo D.property hDo]
  change _ ↔ V.dir V.o (V.vadd (V.vneg X.val) Z.val) = _
  rw [h2]
  constructor
  · exact V.dir_through X.property Z.property.1 hR hRH (fun e ↦ hXZ e.symm)
  · intro h; rw [← h]; exact V.on_dir X.property Z.property.1 hXZ

/-- `X ⋎ Y` is the line through `X` with the direction of `o(−X + Y)`. -/
theorem line_diff (X Y : V.Vector) (hXY : X.val ≠ Y.val) :
    V.dir V.o (-X + Y).val = V.dir X.val Y.val ∧
      X.val ⋎ Y.val = X.val ⋎ V.dir V.o (-X + Y).val := by
  obtain ⟨-, e⟩ := V.translation (V.vneg_vector X.property) X.property Y.property hXY
  rw [V.vadd_neg_left X.property] at e
  refine ⟨e, ?_⟩
  change _ = X.val ⋎ V.dir V.o (V.vadd (V.vneg X.val) Y.val)
  rw [e, V.dir_line X.property Y.property.1 hXY]

/-- `−X + Y ≠ o` if `X ≠ Y`. -/
theorem diff_ne (X Y : V.Vector) (hXY : X ≠ Y) : (-X + Y).val ≠ V.o :=
  fun e ↦ hXY (neg_add_eq_zero.1 (Vector.ext e))

/-- Line through two vectors, third point a vector:
`(Z, 1) = s (X, 1) + t (Y, 1) ↔ −X + Z = t (−X + Y) ↔ Z ≼ X ⋎ Y`. -/
theorem line_VV (X Y Z : V.Vector) (hXY : X ≠ Y) :
    ((Z, 1) : U.Hom) ∈ Submodule.span U.Dᵐᵒᵖ {((X, 1) : U.Hom), ((Y, 1) : U.Hom)} ↔
      Z.val ≼ X.val ⋎ Y.val := by
  have hXY' : X.val ≠ Y.val := fun e ↦ hXY (Vector.ext e)
  rw [(line_diff X Y hXY').2, U.diff_iff X Z (-X + Y) (diff_ne X Y hXY),
    Submodule.mem_span_pair, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨s, t, h⟩
    have h1 : s • X + t • Y = Z := congrArg Prod.fst h
    have h2 : s * 1 + t * 1 = 1 := congrArg Prod.snd h
    rw [mul_one, mul_one] at h2
    have hs : s = 1 - t := eq_sub_of_add_eq h2
    refine ⟨t, ?_⟩
    rw [← h1, hs, sub_smul, one_smul, smul_add, smul_neg]; abel
  · rintro ⟨t, h⟩
    refine ⟨1 - t, t, Prod.ext ?_ ?_⟩
    · change (1 - t) • X + t • Y = Z
      rw [← add_neg_cancel_left X Z, ← h, sub_smul, one_smul, smul_add, smul_neg]; abel
    · change (1 - t) * 1 + t * 1 = 1
      rw [mul_one, mul_one, sub_add_cancel]

/-- Line through two vectors, third point on `H`: `(Z, 0) = s (X, 1) + t (Y, 1)` iff
`Z = t (−X + Y)` iff the direction of `oZ` is that of `XY` iff it lies on `X ⋎ Y`. -/
theorem line_VV_H (X Y Z : V.Vector) (hXY : X ≠ Y) (hZo : Z.val ≠ V.o) :
    ((Z, 0) : U.Hom) ∈ Submodule.span U.Dᵐᵒᵖ {((X, 1) : U.Hom), ((Y, 1) : U.Hom)} ↔
      V.dir V.o Z.val ≼ X.val ⋎ Y.val := by
  have hXY' : X.val ≠ Y.val := fun e ↦ hXY (Vector.ext e)
  have hR' := V.dir_atom V.o_vector Z.property.1 (fun e ↦ hZo e.symm)
  have hR'H : V.dir V.o Z.val ≼ V.H := meet_rle_right _ _
  have r : V.dir V.o Z.val ≼ X.val ⋎ Y.val ↔
      V.dir V.o Z.val = V.dir X.val Y.val := by
    constructor
    · intro h
      exact atom_le_atom (V.dir_atom X.property Y.property.1 hXY') hR'
        (rle_meet _ _ _ h hR'H)
    · intro h; rw [h]; exact meet_rle_left _ _
  rw [r, ← (line_diff X Y hXY').1,
    ← V.line_dir_iff Z.property hZo (-X + Y).property (diff_ne X Y hXY),
    ← U.line_span (-X + Y) Z, Submodule.mem_span_pair, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨s, t, h⟩
    have h1 : s • X + t • Y = Z := congrArg Prod.fst h
    have h2 : s * 1 + t * 1 = 0 := congrArg Prod.snd h
    rw [mul_one, mul_one] at h2
    have hs : s = -t := eq_neg_of_add_eq_zero_left h2
    refine ⟨t, ?_⟩
    rw [← h1, hs, smul_add, smul_neg, neg_smul]
  · rintro ⟨t, h⟩
    refine ⟨-t, t, Prod.ext ?_ ?_⟩
    · change (-t) • X + t • Y = Z
      rw [← h, smul_add, smul_neg, neg_smul]
    · change (-t) * 1 + t * 1 = 0
      rw [mul_one, mul_one, neg_add_cancel]

/-- Line through a vector `X` and a point `R` on `H`, third point a vector:
`(Z, 1) = s (X, 1) + t (Zr, 0) ↔ −X + Z = t Zr ↔ Z ≼ X ⋎ R`. -/
theorem line_VH_V (X Zr Z : V.Vector) (hZro : Zr.val ≠ V.o) :
    ((Z, 1) : U.Hom) ∈ Submodule.span U.Dᵐᵒᵖ {((X, 1) : U.Hom), ((Zr, 0) : U.Hom)} ↔
      Z.val ≼ X.val ⋎ V.dir V.o Zr.val := by
  rw [U.diff_iff X Z Zr hZro, Submodule.mem_span_pair, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨s, t, h⟩
    have h1 : s • X + t • Zr = Z := congrArg Prod.fst h
    have h2 : s * 1 + t * 0 = 1 := congrArg Prod.snd h
    rw [mul_one, mul_zero, add_zero] at h2
    refine ⟨t, ?_⟩
    rw [← h1, h2, one_smul, neg_add_cancel_left]
  · rintro ⟨t, h⟩
    refine ⟨1, t, Prod.ext ?_ ?_⟩
    · change (1 : U.Dᵐᵒᵖ) • X + t • Zr = Z
      rw [one_smul, h, add_neg_cancel_left]
    · change (1 : U.Dᵐᵒᵖ) * 1 + t * 0 = 1
      rw [mul_one, mul_zero, add_zero]

/-- Line through a vector `X` and a point `R` on `H`, third point on `H`:
`(Z, 0) = s (X, 1) + t (Zr, 0) ↔ Z = t Zr ↔` same direction `↔` on `X ⋎ R`. -/
theorem line_VH_H (X Zr Z : V.Vector) (hZro : Zr.val ≠ V.o) (hZo : Z.val ≠ V.o) :
    ((Z, 0) : U.Hom) ∈ Submodule.span U.Dᵐᵒᵖ {((X, 1) : U.Hom), ((Zr, 0) : U.Hom)} ↔
      V.dir V.o Z.val ≼ X.val ⋎ V.dir V.o Zr.val := by
  have hR := V.dir_atom V.o_vector Zr.property.1 (fun e ↦ hZro e.symm)
  have hR' := V.dir_atom V.o_vector Z.property.1 (fun e ↦ hZo e.symm)
  rw [V.H_on_line_iff X.property hR (meet_rle_right _ _) hR' (meet_rle_right _ _),
    ← V.line_dir_iff Z.property hZo Zr.property hZro, ← U.line_span Zr Z,
    Submodule.mem_span_pair, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨s, t, h⟩
    have h1 : s • X + t • Zr = Z := congrArg Prod.fst h
    have h2 : s * 1 + t * 0 = 0 := congrArg Prod.snd h
    rw [mul_one, mul_zero, add_zero] at h2
    refine ⟨t, ?_⟩
    rw [← h1, h2, zero_smul, zero_add]
  · rintro ⟨t, h⟩
    refine ⟨0, t, Prod.ext ?_ ?_⟩
    · change (0 : U.Dᵐᵒᵖ) • X + t • Zr = Z
      rw [zero_smul, zero_add, h]
    · change (0 : U.Dᵐᵒᵖ) * 1 + t * 0 = 0
      rw [zero_mul, mul_zero, add_zero]

/-- Line through two points on `H`, third point a vector: both sides are false (last
coordinate `1 ≠ 0`; a vector does not lie on `H`). -/
theorem line_HH_V (Z Z1 Z2 : V.Vector) :
    ((Z, 1) : U.Hom) ∈ Submodule.span U.Dᵐᵒᵖ {((Z1, 0) : U.Hom), ((Z2, 0) : U.Hom)} ↔
      Z.val ≼ V.dir V.o Z1.val ⋎ V.dir V.o Z2.val := by
  constructor
  · intro h
    exfalso
    obtain ⟨s, t, h⟩ := Submodule.mem_span_pair.1 h
    have h2 : s * 0 + t * 0 = (1 : U.Dᵐᵒᵖ) := congrArg Prod.snd h
    rw [mul_zero, mul_zero, add_zero] at h2
    exact zero_ne_one h2
  · intro h
    exfalso
    exact Z.property.2
      (rle_trans _ _ _ h (join_rle _ _ _ (meet_rle_right _ _) (meet_rle_right _ _)))

/-- Line through two points on `H`, third point on `H`:
`(Z, 0) ∈ span {(Z1, 0), (Z2, 0)} ↔ Z ∈ span {Z1, Z2} ↔ Z ≼ o ⋎ Z1 ⋎ Z2`
(`subspace_plane`) `↔ R ≼ R1 ⋎ R2` (`H_mem_plane`). -/
theorem line_HH_H (Z Z1 Z2 : V.Vector) (hZo : Z.val ≠ V.o) (h1o : Z1.val ≠ V.o)
    (h2o : Z2.val ≠ V.o) :
    ((Z, 0) : U.Hom) ∈ Submodule.span U.Dᵐᵒᵖ {((Z1, 0) : U.Hom), ((Z2, 0) : U.Hom)} ↔
      V.dir V.o Z.val ≼ V.dir V.o Z1.val ⋎ V.dir V.o Z2.val := by
  have alg :
      ((Z, 0) : U.Hom) ∈ Submodule.span U.Dᵐᵒᵖ {((Z1, 0) : U.Hom), ((Z2, 0) : U.Hom)} ↔
      Z ∈ Submodule.span U.Dᵐᵒᵖ {Z1, Z2} := by
    rw [Submodule.mem_span_pair, Submodule.mem_span_pair]
    constructor
    · rintro ⟨s, t, h⟩; exact ⟨s, t, congrArg Prod.fst h⟩
    · rintro ⟨s, t, h⟩
      refine ⟨s, t, Prod.ext h ?_⟩
      change s * 0 + t * 0 = (0 : U.Dᵐᵒᵖ)
      rw [mul_zero, mul_zero, add_zero]
  rw [alg, ← U.subspace_plane, mem_subspace]
  -- The plane `o ⋎ Z1 ⋎ Z2` is the plane `o ⋎ R1 ⋎ R2`.
  have a : ∀ W : V.Vector, W.val ≠ V.o → W.val ≼ V.o ⋎ V.dir V.o W.val :=
    fun W hW ↦ by rw [V.line_o W.property hW]; exact rle_join_right _ _
  have b : ∀ W : V.Vector, V.dir V.o W.val ≼ V.o ⋎ W.val := fun _ ↦ meet_rle_left _ _
  have hoQ : V.o ≼ V.o ⋎ V.dir V.o Z1.val ⋎ V.dir V.o Z2.val :=
    rle_trans _ _ _ (rle_join_left _ _) (rle_join_left _ _)
  have hR1Q : V.dir V.o Z1.val ≼ V.o ⋎ V.dir V.o Z1.val ⋎ V.dir V.o Z2.val :=
    rle_trans _ _ _ (rle_join_right _ _) (rle_join_left _ _)
  have hR2Q : V.dir V.o Z2.val ≼ V.o ⋎ V.dir V.o Z1.val ⋎ V.dir V.o Z2.val :=
    rle_join_right _ _
  have hoP : V.o ≼ V.o ⋎ Z1.val ⋎ Z2.val :=
    rle_trans _ _ _ (rle_join_left _ _) (rle_join_left _ _)
  have hZ1P : Z1.val ≼ V.o ⋎ Z1.val ⋎ Z2.val :=
    rle_trans _ _ _ (rle_join_right _ _) (rle_join_left _ _)
  have hZ2P : Z2.val ≼ V.o ⋎ Z1.val ⋎ Z2.val := rle_join_right _ _
  have hPQ : V.o ⋎ Z1.val ⋎ Z2.val ≼ V.o ⋎ V.dir V.o Z1.val ⋎ V.dir V.o Z2.val :=
    join_rle _ _ _ (join_rle _ _ _ hoQ (rle_trans _ _ _ (a Z1 h1o) (join_rle _ _ _ hoQ hR1Q)))
      (rle_trans _ _ _ (a Z2 h2o) (join_rle _ _ _ hoQ hR2Q))
  have hQP : V.o ⋎ V.dir V.o Z1.val ⋎ V.dir V.o Z2.val ≼ V.o ⋎ Z1.val ⋎ Z2.val :=
    join_rle _ _ _ (join_rle _ _ _ hoP (rle_trans _ _ _ (b Z1) (join_rle _ _ _ hoP hZ1P)))
      (rle_trans _ _ _ (b Z2) (join_rle _ _ _ hoP hZ2P))
  constructor
  · intro hZ
    have hRQ := rle_trans _ _ _ (rle_trans _ _ _ (b Z) (join_rle _ _ _ hoP hZ)) hPQ
    exact V.H_mem_plane (meet_rle_right _ _) (meet_rle_right _ _) (meet_rle_right _ _) hRQ
  · intro hR
    exact rle_trans _ _ _ (rle_trans _ _ _ (a Z hZo)
      (join_rle _ _ _ hoQ (rle_trans _ _ _ hR (join_rle _ _ _ hR1Q hR2Q)))) hQP

/-- An atom is a vector `X` (point `span {(X, 1)}`) or the direction of a vector `Z ≠ o`
(point `span {(Z, 0)}`). -/
theorem point_kind {x : α} (hx : IsLatAtom x) :
    (∃ X : V.Vector, X.val = x ∧ U.point x = Submodule.span U.Dᵐᵒᵖ {((X, 1) : U.Hom)}) ∨
      (∃ Z : V.Vector, Z.val ≠ V.o ∧ V.dir V.o Z.val = x ∧
        U.point x = Submodule.span U.Dᵐᵒᵖ {((Z, 0) : U.Hom)}) := by
  rcases V.atom_kinds hx with hV | hH
  · exact Or.inl ⟨⟨x, hV⟩, rfl, U.point_vector ⟨x, hV⟩⟩
  · exact Or.inr (U.point_H_exists hx hH)

/-- **Lines in `W`.** For atoms `a ≠ b` and `c`: `c` lies on the line `a ⋎ b` iff the point
of `c` lies in `point a ⊔ point b`. There are eight cases (`a`, `b`, `c` each a vector or on
`H`); two follow from others by swapping `a` and `b`. -/
theorem point_line {a b c : α} (ha : IsLatAtom a) (hb : IsLatAtom b) (hc : IsLatAtom c)
    (hab : a ≠ b) :
    U.point c ≤ U.point a ⊔ U.point b ↔ c ≼ a ⋎ b := by
  rcases U.point_kind ha with ⟨X, rfl, ea⟩ | ⟨Za, hZao, rfl, ea⟩ <;>
  rcases U.point_kind hb with ⟨Y, rfl, eb⟩ | ⟨Zb, hZbo, rfl, eb⟩ <;>
  rcases U.point_kind hc with ⟨Z, rfl, ec⟩ | ⟨Zc, hZco, rfl, ec⟩ <;>
  rw [ea, eb, ec, Submodule.span_singleton_le_iff_mem, ← Submodule.span_insert]
  · exact U.line_VV X Y Z (by rintro rfl; exact hab rfl)
  · exact U.line_VV_H X Y Zc (by rintro rfl; exact hab rfl) hZco
  · exact U.line_VH_V X Zb Z hZbo
  · exact U.line_VH_H X Zb Zc hZbo hZco
  · rw [Set.pair_comm, join_comm' (V.dir V.o Za.val) Y.val]
    exact U.line_VH_V Y Za Z hZao
  · rw [Set.pair_comm, join_comm' (V.dir V.o Za.val) Y.val]
    exact U.line_VH_H Y Za Zc hZao hZco
  · exact U.line_HH_V Z Za Zb
  · exact U.line_HH_H Zc Za Zb hZco hZao hZbo

/-! ### Finite elements

A finite element is a join of finitely many atoms (`seqJoin`). It corresponds to the sum of
their points (`seqPoint`): an atom lies below it iff its point lies in that sum
(`seq_agrees`). -/

/-- Every point is the span of a vector `w ≠ 0`. -/
theorem point_gen {a : α} (ha : IsLatAtom a) :
    ∃ v : U.Hom, v ≠ 0 ∧ U.point a = Submodule.span U.Dᵐᵒᵖ {v} := by
  rcases U.point_kind ha with ⟨X, -, e⟩ | ⟨Z, hZo, -, e⟩
  · exact ⟨(X, 1), fun h ↦ one_ne_zero (congrArg Prod.snd h : (1 : U.Dᵐᵒᵖ) = 0), e⟩
  · exact ⟨(Z, 0), fun h ↦ hZo (congrArg Subtype.val (congrArg Prod.fst h : Z = 0)), e⟩

/-- A point is not the zero subspace. -/
theorem point_ne_bot {a : α} (ha : IsLatAtom a) : U.point a ≠ ⊥ := by
  obtain ⟨v, hv, e⟩ := U.point_gen ha
  rwa [e, Ne, Submodule.span_singleton_eq_bot]

/-- If a one-dimensional subspace lies in another one, they are equal. -/
theorem span_le_eq (v w : U.Hom) (hv : v ≠ 0)
    (h : Submodule.span U.Dᵐᵒᵖ {v} ≤ Submodule.span U.Dᵐᵒᵖ {w}) :
    Submodule.span U.Dᵐᵒᵖ {v} = Submodule.span U.Dᵐᵒᵖ {w} := by
  rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton] at h
  obtain ⟨t, rfl⟩ := h
  have ht : t ≠ 0 := by rintro rfl; exact hv (zero_smul _ w)
  exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 ht) w

/-- The point of `c` lies in that of `b` iff `c = b`. -/
theorem point_le_iff {b c : α} (hc : IsLatAtom c) (hb : IsLatAtom b) :
    U.point c ≤ U.point b ↔ c = b := by
  constructor
  · intro h
    obtain ⟨v, hv, ec⟩ := U.point_gen hc
    obtain ⟨w, -, eb⟩ := U.point_gen hb
    rw [ec, eb] at h
    exact U.point_inj hc hb (by rw [ec, eb]; exact U.span_le_eq v w hv h)
  · rintro rfl; exact le_rfl

/-- **`x` and `P` agree**: an atom lies below `x` iff its point lies in `P`. -/
def Agrees (x : α) (P : Submodule U.Dᵐᵒᵖ U.Hom) : Prop :=
  ∀ c, IsLatAtom c → (U.point c ≤ P ↔ c ≼ x)

/-- `𝟎` agrees with the zero subspace. -/
theorem agrees_zero : U.Agrees 𝟎 ⊥ := by
  intro c hc
  constructor
  · intro h; exact absurd (le_bot_iff.1 h) (U.point_ne_bot hc)
  · intro h; exact absurd (is_zero h) hc.1

/-- **The induction step**: if `x` agrees with `P`, then `b ⋎ x` agrees with
`point b ⊔ P`. If `c ≼ b ⋎ x`, `c ⋠ x` and `c ≠ b`, the line `c ⋎ b` meets `x` in an atom
`d`, and `c` lies on `d ⋎ b` (`point_line`). Conversely, if the vector of `c` is `y + z`
with `y ∈ point b` and `z ∈ P`, then `z = 0` (and `c = b`), or `span {z}` is the point of
some `d ≼ x` and `c` lies on `d ⋎ b`. -/
theorem agrees_join {x b : α} {P : Submodule U.Dᵐᵒᵖ U.Hom} (hK : U.Agrees x P)
    (hb : IsLatAtom b) :
    U.Agrees (b ⋎ x) (U.point b ⊔ P) := by
  intro c hc
  constructor
  · intro h
    obtain ⟨vc, -, ec⟩ := U.point_gen hc
    rw [ec, Submodule.span_singleton_le_iff_mem, Submodule.mem_sup] at h
    obtain ⟨y, hy, z, hz, e⟩ := h
    rcases eq_or_ne z 0 with rfl | hz0
    · -- `z = 0`, so `c = b`.
      rw [add_zero] at e
      subst e
      have h1 : U.point c ≤ U.point b := by
        rw [ec, Submodule.span_singleton_le_iff_mem]; exact hy
      rw [(U.point_le_iff hc hb).1 h1]; exact rle_join_left _ _
    obtain ⟨d, hd, ed⟩ := U.point_surj z hz0
    have hdx : d ≼ x := (hK d hd).1 (by rwa [ed, Submodule.span_singleton_le_iff_mem])
    have hzd : z ∈ U.point d := by rw [ed]; exact Submodule.mem_span_singleton_self z
    rcases Classical.em (d = b) with hdb | hdb
    · -- `d = b`, so `c = b`.
      have h1 : U.point c ≤ U.point b := by
        rw [ec, Submodule.span_singleton_le_iff_mem, ← e]
        exact add_mem hy (by rw [← hdb]; exact hzd)
      rw [(U.point_le_iff hc hb).1 h1]; exact rle_join_left _ _
    · -- `c` lies on the line `d ⋎ b`.
      have h1 : U.point c ≤ U.point b ⊔ U.point d := by
        rw [ec, Submodule.span_singleton_le_iff_mem, ← e]
        exact Submodule.add_mem_sup hy hzd
      have h2 := (U.point_line hb hd hc (fun e ↦ hdb e.symm)).1 h1
      exact rle_trans _ _ _ h2 (join_rle _ _ _ (rle_join_left _ _)
        (rle_trans _ _ _ hdx (rle_join_right _ _)))
  · intro h
    rcases Classical.em (c ≼ x) with hcx | hcx
    · exact le_trans ((hK c hc).2 hcx) le_sup_right
    rcases Classical.em (c = b) with hcb | hcb
    · rw [hcb]; exact le_sup_left
    -- The line `c ⋎ b` meets `x` in an atom `d`.
    obtain ⟨d, hd, hdm⟩ := atom_le (intersection hc hb hcb h)
    have hdx : d ≼ x := rle_trans _ _ _ hdm (meet_rle_right _ _)
    have hdcb : d ≼ c ⋎ b := rle_trans _ _ _ hdm (meet_rle_left _ _)
    have hdb : d ≠ b := by
      intro e; apply hcx
      rw [e] at hdx
      exact rle_trans _ _ _ h (join_rle _ _ _ hdx (rle_refl _))
    have l := line_unique hd hb hc hb hdb hdcb (rle_join_right _ _)
    have hc2 : c ≼ b ⋎ d := by rw [join_comm' b d, l]; exact rle_join_left _ _
    exact le_trans ((U.point_line hb hd hc (fun e ↦ hdb e.symm)).2 hc2)
      (sup_le_sup_left ((hK d hd).2 hdx) _)

/-- **The sum of the points of a list** of atoms. -/
noncomputable def seqPoint : List α → Submodule U.Dᵐᵒᵖ U.Hom
  | [] => ⊥
  | a :: l => U.point a ⊔ seqPoint l

/-- **A finite element agrees with the sum of its points**: for atoms `a₁, …, aₙ`, an atom
`c` lies below `a₁ ⋎ … ⋎ aₙ` iff `point c ≤ point a₁ ⊔ … ⊔ point aₙ`. -/
theorem seq_agrees (l : List α) (hl : ∀ a ∈ l, IsLatAtom a) :
    U.Agrees (seqJoin l) (U.seqPoint l) := by
  induction l with
  | nil => exact U.agrees_zero
  | cons a l ih =>
    exact U.agrees_join (ih fun b hb ↦ hl b (List.mem_cons.2 (Or.inr hb)))
      (hl a (List.mem_cons.2 (Or.inl rfl)))

/-! ### All elements

For an arbitrary element `x` (possibly infinite), `flat x` is the subspace of `W` of the
vectors `w` such that `span {w}` is the point of an atom below `x` (together with 0). -/

/-- **The subspace of `x`**: `0` and the vectors `w` with `span {w} = point c` for an atom
`c ≼ x`. It is closed under addition since `span {w₁ + w₂}` lies in `point c₁ ⊔ point c₂`,
hence belongs to an atom below `c₁ ⋎ c₂ ≼ x` (`seq_agrees`). -/
def flat (x : α) : Submodule U.Dᵐᵒᵖ U.Hom where
  carrier :=
    {w | w = 0 ∨ ∃ c, IsLatAtom c ∧ c ≼ x ∧ U.point c = Submodule.span U.Dᵐᵒᵖ {w}}
  zero_mem' := Or.inl rfl
  add_mem' {w₁ w₂} h₁ h₂ := by
    rcases h₁ with rfl | ⟨c₁, hc₁, hc₁x, e₁⟩
    · rw [zero_add]; exact h₂
    rcases h₂ with rfl | ⟨c₂, hc₂, hc₂x, e₂⟩
    · rw [add_zero]; exact Or.inr ⟨c₁, hc₁, hc₁x, e₁⟩
    rcases eq_or_ne (w₁ + w₂) 0 with h0 | h0
    · exact Or.inl h0
    obtain ⟨c, hc, ec⟩ := U.point_surj (w₁ + w₂) h0
    have hl : ∀ a ∈ [c₁, c₂], IsLatAtom a := by simp [hc₁, hc₂]
    have hle : U.point c ≤ U.seqPoint [c₁, c₂] := by
      change U.point c ≤ U.point c₁ ⊔ (U.point c₂ ⊔ ⊥)
      rw [sup_bot_eq, ec, e₁, e₂, Submodule.span_singleton_le_iff_mem]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
        (Submodule.mem_span_singleton_self _)
    have hcx : c ≼ seqJoin [c₁, c₂] := (U.seq_agrees _ hl c hc).1 hle
    exact Or.inr ⟨c, hc, rle_trans _ _ _ hcx ((seqJoin_rle _ x).2 (by simp [hc₁x, hc₂x])), ec⟩
  smul_mem' t w h := by
    rcases eq_or_ne (t • w) 0 with h0 | h0
    · exact Or.inl h0
    rcases h with rfl | ⟨c, hc, hcx, e⟩
    · exact Or.inl (smul_zero t)
    have ht : t ≠ 0 := by rintro rfl; exact h0 (zero_smul _ w)
    refine Or.inr ⟨c, hc, hcx, ?_⟩
    rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 ht), e]

/-- **A point lies in `flat x` iff its atom lies below `x`.** -/
theorem point_le_flat {c x : α} (hc : IsLatAtom c) : U.point c ≤ U.flat x ↔ c ≼ x := by
  obtain ⟨v, hv, e⟩ := U.point_gen hc
  constructor
  · intro h
    rw [e, Submodule.span_singleton_le_iff_mem] at h
    rcases h with h0 | ⟨c', hc', hc'x, e'⟩
    · exact absurd h0 hv
    rwa [U.point_inj hc' hc (e'.trans e.symm)] at hc'x
  · intro h
    rw [e, Submodule.span_singleton_le_iff_mem]
    exact Or.inr ⟨c, hc, h, e⟩

/-- **The order is preserved and reflected**: `flat x ≤ flat y ↔ x ≼ y`. If `x ⋠ y`, an
atom `b ≼ x` with `b ⋠ y` (atomisticity) has its point in `flat x` but not in `flat y`. -/
theorem flat_le_iff (x y : α) : U.flat x ≤ U.flat y ↔ x ≼ y := by
  constructor
  · intro h
    apply Classical.byContradiction; intro hxy
    obtain ⟨b, hb, hbx, hby⟩ := AC.atomistic x y hxy
    exact hby ((U.point_le_flat hb).1 (le_trans ((U.point_le_flat hb).2 hbx) h))
  · intro h w hw
    rcases hw with h0 | ⟨c, hc, hcx, e⟩
    · exact Or.inl h0
    · exact Or.inr ⟨c, hc, rle_trans _ _ _ hcx h, e⟩

/-- For an atom `c`, `flat c` is the point of `c`. -/
theorem flat_atom {c : α} (hc : IsLatAtom c) : U.flat c = U.point c := by
  apply le_antisymm
  · intro w hw
    rcases hw with rfl | ⟨c', hc', hc'c, e⟩
    · exact Submodule.zero_mem _
    have h : c' = c := atom_le_atom hc hc' hc'c
    rw [← h, e]; exact Submodule.mem_span_singleton_self w
  · exact (U.point_le_flat hc).2 (rle_refl _)

/-- **Every one-dimensional subspace is `flat c` for an atom `c`.** Together with
`flat_le_iff` this makes `flat` a point system (`hpointSystem`). -/
theorem flat_all (w : U.Hom) (hw : w ≠ 0) :
    ∃ c, IsLatAtom c ∧ U.flat c = Submodule.span U.Dᵐᵒᵖ {w} := by
  obtain ⟨c, hc, e⟩ := U.point_surj w hw
  exact ⟨c, hc, by rw [U.flat_atom hc, e]⟩

end UnitPoint

end Space

end KreinLattice
