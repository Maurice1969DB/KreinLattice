import KreinLattice.Symmetry.Forward

/-!
# From the space to the lattice conditions

Let `c : α ≅ L(E)` with `E` finite-dimensional and `B.SplitForm P` for `P = c p`. Then `p`
satisfies (K), (T) and (M) (`symSplit_of_split`), and (C) when the scalars are commutative with
trivial involution (`commSym_of_split`).

For (T): in a plane `L ⊆ P` choose orthogonal pairs `e, f` and `v₁, v₂` of length `1`, with `e`
and `v₁` on the given points. The map `turn e f v₁ v₂`, sending `e ↦ v₁`, `f ↦ v₂` and fixing
`L′`, is an isometry of `E`, so it gives an automorphism of the lattice.

For (C): the rotations `e ↦ r e + s f`, `f ↦ −s e + r f` with `r² + s² = 1` commute.
-/

universe u

namespace KreinLattice.HForm

open RelLattice Module

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable {B : HForm D E}

/-! ### Isometries of a plane, extended by the identity -/

variable (B) in
/-- Two orthogonal vectors of length `1`. -/
structure UnitPair (e f : E) : Prop where
  ee : B e e = 1
  ff : B f f = 1
  ef : B e f = 0

variable (B) in
/-- The part of `x` orthogonal to the pair `e, f`. -/
def rest (e f x : E) : E := x - B x e • e - B x f • f

variable (B) in
/-- The linear map with `e ↦ v₁`, `f ↦ v₂` that fixes everything orthogonal to `e` and `f`. -/
def turn (e f v₁ v₂ : E) : E →ₗ[D] E where
  toFun x := B.rest e f x + B x e • v₁ + B x f • v₂
  map_add' x y := by simp only [rest, B.add_left, add_smul]; abel
  map_smul' a x := by
    simp only [rest, B.smul_left, mul_smul, smul_add, smul_sub, RingHom.id_apply]

/-- The value of `turn`. -/
theorem turn_apply (e f v₁ v₂ x : E) :
    B.turn e f v₁ v₂ x = B.rest e f x + B x e • v₁ + B x f • v₂ := rfl

/-- `rest x` is orthogonal to every vector of the plane `D·e + D·f`. -/
theorem rest_orth {e f : E} (h : B.UnitPair e f) (x : E) {v : E} (hv : v ∈ D ∙ e ⊔ D ∙ f) :
    B (B.rest e f x) v = 0 := by
  have hfe : B f e = 0 := B.orth_symm.1 h.ef
  obtain ⟨a, b, rfl⟩ := mem_two.1 hv
  simp [rest, B.add_right, B.smul_right, B.sub_left, B.smul_left, h.ee, h.ff, h.ef, hfe]

/-- For a unit pair `v₁, v₂` orthogonal to `r` and `r'`, the form on `r + a v₁ + b v₂` is a sum
of three terms. -/
theorem expand_pair {v₁ v₂ r r' : E} (h : B.UnitPair v₁ v₂) (h1 : B r v₁ = 0) (h2 : B r v₂ = 0)
    (h1' : B r' v₁ = 0) (h2' : B r' v₂ = 0) (a b a' b' : D) :
    B (r + a • v₁ + b • v₂) (r' + a' • v₁ + b' • v₂) =
      B r r' + a * star a' + b * star b' := by
  simp [B.add_left, B.add_right, B.smul_right, B.smul_left, h.ee, h.ff, h.ef,
    B.orth_symm.1 h.ef, h1, h2, B.orth_symm.1 h1', B.orth_symm.1 h2']

/-- **`turn` is an isometry** when both pairs are unit pairs and `v₁, v₂` lie in the plane of
`e, f`: before and after, the form has the value
`B (rest x) (rest y) + B x e · (B y e)* + B x f · (B y f)*`. -/
theorem turn_isometry {e f v₁ v₂ : E} (h : B.UnitPair e f) (h' : B.UnitPair v₁ v₂)
    (h₁ : v₁ ∈ D ∙ e ⊔ D ∙ f) (h₂ : v₂ ∈ D ∙ e ⊔ D ∙ f) (x y : E) :
    B (B.turn e f v₁ v₂ x) (B.turn e f v₁ v₂ y) = B x y := by
  have he : e ∈ D ∙ e ⊔ D ∙ f := Submodule.mem_sup_left (Submodule.mem_span_singleton_self e)
  have hf : f ∈ D ∙ e ⊔ D ∙ f := Submodule.mem_sup_right (Submodule.mem_span_singleton_self f)
  have dec : ∀ z : E, z = B.rest e f z + B z e • e + B z f • f := fun z ↦ by
    rw [rest]; abel
  rw [turn_apply, turn_apply, expand_pair h' (rest_orth h x h₁) (rest_orth h x h₂)
    (rest_orth h y h₁) (rest_orth h y h₂)]
  conv_rhs => rw [dec x, dec y]
  rw [expand_pair h (rest_orth h x he) (rest_orth h x hf) (rest_orth h y he) (rest_orth h y hf)]

/-- `turn` sends `e` to `v₁`. -/
theorem turn_e {e f v₁ v₂ : E} (h : B.UnitPair e f) : B.turn e f v₁ v₂ e = v₁ := by
  simp [turn_apply, rest, h.ee, h.ef]

/-- `turn` fixes vectors orthogonal to `e` and `f`. -/
theorem turn_fix {e f v₁ v₂ w : E} (h1 : B w e = 0) (h2 : B w f = 0) :
    B.turn e f v₁ v₂ w = w := by
  simp [turn_apply, rest, h1, h2]

variable {α : Type u} [RelLattice α] (c : Coordinatization α B) (hN : B.NonDegenerate)

include hN in
/-- In finite dimension an isometry gives an automorphism of the lattice. -/
theorem exists_aut [FiniteDimensional D E] {U : E →ₗ[D] E} (hU : ∀ x y, B (U x) (U y) = B x y) :
    ∃ g : LatIso α α, ∀ x, (c.f (g.g x)).val = (c.f x).val.map U := by
  have hinj : Function.Injective U := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact hN x fun y ↦ by rw [← hU, hx, B.zero_left]
  let V := LinearEquiv.ofInjectiveEndo U hinj
  have hV : B.IsIsometryUpTo V 1 := fun x y ↦ by
    rw [one_mul]; exact hU x y
  refine ⟨autOf c hN hV one_ne_zero, fun x ↦ ?_⟩
  rw [autOf_f]
  rfl

/-- The image of the point `D·v` is `D·(U v)`. -/
theorem aut_pt {U : E →ₗ[D] E} {g : LatIso α α}
    (hg : ∀ x, (c.f (g.g x)).val = (c.f x).val.map U) (v : E) :
    g.g (pt c hN v) = pt c hN (U v) := by
  apply val_inj c
  rw [hg, pt_val, pt_val, Submodule.map_span, Set.image_singleton]

include hN in
/-- The automorphism of `turn e f v₁ v₂` fixes every atom orthogonal to the plane. -/
theorem turn_fixes {e f v₁ v₂ : E} {l : α} (he : e ∈ (c.f l).val) (hf : f ∈ (c.f l).val)
    {g : LatIso α α} (hg : ∀ x, (c.f (g.g x)).val = (c.f x).val.map (B.turn e f v₁ v₂)) :
    FixesBelow g (l′) := by
  intro x hx hxl
  obtain ⟨w, -, rfl⟩ := atom_eq_pt c hN hx
  rw [pt_le, c.compl] at hxl
  rw [aut_pt c hN hg, turn_fix (B.orth_symm.1 (hxl e he)) (B.orth_symm.1 (hxl f hf))]

/-! ### Unit pairs in a plane -/

omit [StarRing D] in
/-- Exchange: in the plane of independent `u, v`, every `s ≠ 0` has a partner `v'` spanning the
same plane. -/
theorem exchange {u v s : E} (hu : u ≠ 0) (hvu : v ∉ D ∙ u) (hs : s ∈ D ∙ u ⊔ D ∙ v)
    (hs0 : s ≠ 0) :
    ∃ v' ∈ D ∙ u ⊔ D ∙ v, v' ∉ D ∙ s ∧ D ∙ s ⊔ D ∙ v' = D ∙ u ⊔ D ∙ v := by
  have huL : u ∈ D ∙ u ⊔ D ∙ v := Submodule.mem_sup_left (Submodule.mem_span_singleton_self u)
  have hvL : v ∈ D ∙ u ⊔ D ∙ v := Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
  have le : ∀ {x y : E}, x ∈ D ∙ u ⊔ D ∙ v → y ∈ D ∙ u ⊔ D ∙ v →
      D ∙ x ⊔ D ∙ y ≤ D ∙ u ⊔ D ∙ v := fun hx hy ↦
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
      ((Submodule.span_singleton_le_iff_mem _ _).2 hy)
  by_cases hsu : s ∈ D ∙ u
  · -- `s` lies on `D·u`: take `v`
    have hspan : D ∙ s = D ∙ u := by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hsu
      have ha : a ≠ 0 := by rintro rfl; exact hs0 (zero_smul _ _)
      exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ ha) u
    exact ⟨v, hvL, by rwa [hspan], by rw [hspan]⟩
  · -- otherwise take `u`
    refine ⟨u, huL, ?_, le_antisymm (le hs huL) (sup_le le_sup_right ?_)⟩
    · intro h
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
      have ha0 : a ≠ 0 := by rintro rfl; exact hu (by rw [← ha, zero_smul])
      exact hsu ((Submodule.smul_mem_iff _ ha0).1
        (by rw [ha]; exact Submodule.mem_span_singleton_self u))
    · obtain ⟨a, b, rfl⟩ := mem_two.1 hs
      have hb : b ≠ 0 := by
        rintro rfl
        exact hsu (by
          rw [zero_smul, add_zero]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
      rw [Submodule.span_singleton_le_iff_mem]
      refine mem_two.2 ⟨b⁻¹, -(b⁻¹ * a), ?_⟩
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul, neg_smul]
      abel

/-- Every point of a plane in `P` carries the first vector of a unit pair spanning the plane. -/
theorem pair_at {P : Submodule D E}
    (hP : ∀ v ∈ P, v ≠ 0 → ∃ r : D, B (r • v) (r • v) = 1) {u v s : E} (hu : u ∈ P) (hv : v ∈ P)
    (hu0 : u ≠ 0) (hvu : v ∉ D ∙ u) (hs : s ∈ D ∙ u ⊔ D ∙ v) (hs0 : s ≠ 0) :
    ∃ e f : E, B.UnitPair e f ∧ D ∙ e = D ∙ s ∧ D ∙ e ⊔ D ∙ f = D ∙ u ⊔ D ∙ v := by
  have hLP : D ∙ u ⊔ D ∙ v ≤ P := sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hu)
    ((Submodule.span_singleton_le_iff_mem _ _).2 hv)
  obtain ⟨v', hv', hn, e1⟩ := exchange hu0 hvu hs hs0
  obtain ⟨e, f, hee, hff, hef, h1, h2⟩ := exists_pair hP (hLP hs) (hLP hv') hs0 hn
  exact ⟨e, f, ⟨hee, hff, hef⟩, h1, h2.trans e1⟩

/-! ### The conditions on `p` -/

include hN in
/-- **(K), (T) and (M)** hold for `p` when the form splits along `P = c p` and `P` contains two
independent vectors. -/
theorem symSplit_of_split [FiniteDimensional D E] {p : α} (h : B.SplitForm (c.f p).val)
    {u₀ v₀ : E} (hu₀ : u₀ ∈ (c.f p).val) (hv₀ : v₀ ∈ (c.f p).val) (hu0 : u₀ ≠ 0)
    (hvu : v₀ ∉ D ∙ u₀) : SymSplit p where
  two := by
    have hv0 : v₀ ≠ 0 := by rintro rfl; exact hvu (Submodule.zero_mem _)
    exact ⟨_, _, pt_atom c hN hu0, pt_atom c hN hv0, (pt_le c hN).2 hu₀, (pt_le c hN).2 hv₀,
      pt_ne c hN hvu⟩
  aniso a ha hap hiso := by
    obtain ⟨v, hv0, rfl⟩ := atom_eq_pt c hN ha
    rw [pt_le, c.compl, pt_val] at hiso
    obtain ⟨r, hr⟩ := h.pos v ((pt_le c hN).1 hap) hv0
    rw [smul_smul', hiso v (Submodule.mem_span_singleton_self v), mul_zero, zero_mul] at hr
    exact zero_ne_one hr
  aniso' a ha hap hiso := by
    obtain ⟨v, hv0, rfl⟩ := atom_eq_pt c hN ha
    rw [pt_le, c.compl] at hap
    rw [pt_le, c.compl, pt_val] at hiso
    obtain ⟨r, hr⟩ := h.neg v hap hv0
    rw [smul_smul', hiso v (Submodule.mem_span_singleton_self v), mul_zero, zero_mul] at hr
    exact neg_ne_zero.2 one_ne_zero hr.symm
  trans a b ha hb hap hbp hab := by
    obtain ⟨u, hu0, rfl⟩ := atom_eq_pt c hN ha
    obtain ⟨v, hv0, rfl⟩ := atom_eq_pt c hN hb
    have hvu : v ∉ D ∙ u := by
      intro hm
      exact hab (atom_le_atom ha hb (by rwa [pt_le, pt_val])).symm
    rw [pt_le] at hap hbp
    refine ⟨{g | FixesBelow g ((pt c hN u ⋎ pt c hN v)′)}, fun g hg ↦ hg, ?_⟩
    intro x y hx hxl hy hyl
    obtain ⟨s, hs0, rfl⟩ := atom_eq_pt c hN hx
    obtain ⟨t, ht0, rfl⟩ := atom_eq_pt c hN hy
    rw [pt_le, line_val] at hxl hyl
    -- unit pairs with first vector on the two given points
    obtain ⟨e, f, hef, hes, hL⟩ := pair_at h.pos hap hbp hu0 hvu hxl hs0
    obtain ⟨v₁, v₂, hv, hvt, hL'⟩ := pair_at h.pos hap hbp hu0 hvu hyl ht0
    have h₁ : v₁ ∈ D ∙ e ⊔ D ∙ f :=
      hL.trans hL'.symm ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self v₁)
    have h₂ : v₂ ∈ D ∙ e ⊔ D ∙ f :=
      hL.trans hL'.symm ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₂)
    obtain ⟨g, hg⟩ := exists_aut c hN (turn_isometry hef hv h₁ h₂)
    refine ⟨g, turn_fixes c hN ?_ ?_ hg, ?_⟩
    · rw [line_val, ← hL]
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self e)
    · rw [line_val, ← hL]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self f)
    · have e1 : pt c hN s = pt c hN e := val_inj c (by rw [pt_val, pt_val, hes])
      rw [e1, aut_pt c hN hg, turn_e hef]
      exact val_inj c (by rw [pt_val, pt_val, hvt])
  iso := by
    obtain ⟨r, hr⟩ := h.pos u₀ hu₀ hu0
    have heP : r • u₀ ∈ (c.f p).val := Submodule.smul_mem _ r hu₀
    set e := r • u₀
    have he0 : e ≠ 0 := by intro h0; rw [h0, B.zero_left] at hr; exact zero_ne_one hr
    refine ⟨pt c hN e, pt_atom c hN he0, (pt_le c hN).2 heP, fun b hb hbp ↦ ?_⟩
    obtain ⟨f, hf0, rfl⟩ := atom_eq_pt c hN hb
    rw [pt_le, c.compl] at hbp
    obtain ⟨s, hs⟩ := h.neg f hbp hf0
    -- the isotropic vector `e + s f`
    have hef : B e (s • f) = 0 := Submodule.smul_mem _ s hbp e heP
    have hzz : B (e + s • f) (e + s • f) = 0 := by
      rw [B.add_left, B.add_right, B.add_right, hr, hs, hef, B.orth_symm.1 hef]; simp
    have hz0 : e + s • f ≠ 0 := by
      intro h0
      have h1 : B (e + s • f) e = 1 := by rw [B.add_left, hr, B.orth_symm.1 hef, add_zero]
      rw [h0, B.zero_left] at h1
      exact zero_ne_one h1
    refine ⟨pt c hN (e + s • f), pt_atom c hN hz0, ?_, ?_⟩
    · rw [pt_le, line_val]
      exact mem_two.2 ⟨1, s, by rw [one_smul]⟩
    · rw [pt_le, c.compl, pt_val]
      intro m hm
      obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hm
      rw [B.smul_left, hzz, mul_zero]

/-! ### Commuting rotations -/

section Rotations

variable (hc : ∀ x y : D, x * y = y * x) (hst : ∀ x : D, star x = x)

variable (B) in
/-- The rotation `e ↦ r e + s f`, `f ↦ −s e + r f`. -/
def rotation (e f : E) (r s : D) : E →ₗ[D] E :=
  B.turn e f (r • e + s • f) (-s • e + r • f)

include hst hc in
/-- The rotated pair is again a unit pair if `r² + s² = 1`. -/
theorem rotated_pair {e f : E} (h : B.UnitPair e f) {r s : D} (hrs : r * r + s * s = 1) :
    B.UnitPair (r • e + s • f) (-s • e + r • f) := by
  have hfe : B f e = 0 := B.orth_symm.1 h.ef
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, h.ee, h.ff, h.ef, hfe, hst,
      one_mul, mul_zero, zero_mul, add_zero, zero_add]
  · exact hrs
  · rw [neg_mul_neg, add_comm]; exact hrs
  · rw [mul_neg, hc s r, neg_add_cancel]

/-- The coordinates of a rotated vector: the part orthogonal to the plane is unchanged. -/
theorem rotation_apply (e f : E) (r s : D) (x : E) :
    B.rotation e f r s x =
      B.rest e f x + (B x e * r - B x f * s) • e + (B x e * s + B x f * r) • f := by
  rw [rotation, turn_apply]
  simp only [smul_add, smul_smul, sub_smul, add_smul, neg_smul, smul_neg]
  abel

include hc in
/-- **Rotations commute.** Both compositions have the same coordinates. -/
theorem rotation_comm {e f : E} (h : B.UnitPair e f) (r s r' s' : D) (x : E) :
    B.rotation e f r s (B.rotation e f r' s' x) =
      B.rotation e f r' s' (B.rotation e f r s x) := by
  have hfe : B f e = 0 := B.orth_symm.1 h.ef
  have he : e ∈ D ∙ e ⊔ D ∙ f := Submodule.mem_sup_left (Submodule.mem_span_singleton_self e)
  have hf : f ∈ D ∙ e ⊔ D ∙ f := Submodule.mem_sup_right (Submodule.mem_span_singleton_self f)
  -- the coordinates of `z = rest x + a e + b f`
  have h1 : ∀ a b : D, B (B.rest e f x + a • e + b • f) e = a := fun a b ↦ by
    simp [B.add_left, B.smul_left, rest_orth h x he, h.ee, hfe]
  have h2 : ∀ a b : D, B (B.rest e f x + a • e + b • f) f = b := fun a b ↦ by
    simp [B.add_left, B.smul_left, rest_orth h x hf, h.ff, h.ef]
  have h3 : ∀ a b : D, B.rest e f (B.rest e f x + a • e + b • f) = B.rest e f x := fun a b ↦ by
    rw [rest, h1, h2]; abel
  -- the scalars, computed in the field `D`
  have scal : ∀ p q r s r' s' : D,
      (p * r - q * s) * r' - (p * s + q * r) * s' = (p * r' - q * s') * r - (p * s' + q * r') * s
      ∧ (p * r - q * s) * s' + (p * s + q * r) * r' =
        (p * r' - q * s') * s + (p * s' + q * r') * r := by
    let _ : Field D := { ‹DivisionRing D› with mul_comm := hc }
    intro p q r s r' s'
    constructor <;> ring
  rw [B.rotation_apply e f r' s' x, B.rotation_apply e f r s x, rotation_apply, rotation_apply,
    h1, h1, h2, h2, h3, h3, (scal _ _ r' s' r s).1, (scal _ _ r' s' r s).2]

include hN hc hst in
/-- **(C)** holds for `p` when the scalars are commutative with trivial involution: on the line
`e ⋎ f` the rotations commute and act transitively. For unit vectors `a e + b f` and
`a' e + b' f` take `r = aa' + bb'` and `s = ab' − ba'`. -/
theorem commSym_of_split [FiniteDimensional D E] {p : α} (h : B.SplitForm (c.f p).val)
    {u₀ v₀ : E} (hu₀ : u₀ ∈ (c.f p).val) (hv₀ : v₀ ∈ (c.f p).val) (hu0 : u₀ ≠ 0)
    (hvu : v₀ ∉ D ∙ u₀) : CommSym p := by
  obtain ⟨e, f, hee, hff, hef, heu, hL⟩ := exists_pair h.pos hu₀ hv₀ hu0 hvu
  have hp : B.UnitPair e f := ⟨hee, hff, hef⟩
  have hLP : D ∙ e ⊔ D ∙ f ≤ (c.f p).val :=
    hL ▸ sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hu₀)
      ((Submodule.span_singleton_le_iff_mem _ _).2 hv₀)
  have he : e ∈ D ∙ e ⊔ D ∙ f := Submodule.mem_sup_left (Submodule.mem_span_singleton_self e)
  have hf : f ∈ D ∙ e ⊔ D ∙ f := Submodule.mem_sup_right (Submodule.mem_span_singleton_self f)
  have he0 : e ≠ 0 := by rintro rfl; rw [B.zero_left] at hee; exact zero_ne_one hee
  have hf0 : f ≠ 0 := by rintro rfl; rw [B.zero_left] at hff; exact zero_ne_one hff
  have hfe : f ∉ D ∙ e := by
    intro hm
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hm
    rw [B.smul_right, hee, one_mul, star_eq_zero] at hef
    exact hf0 (by rw [hef, zero_smul])
  refine ⟨pt c hN e, pt c hN f, pt_atom c hN he0, pt_atom c hN hf0, (pt_le c hN).2 (hLP he),
    (pt_le c hN).2 (hLP hf), pt_ne c hN hfe,
    {g | ∃ r s : D, ∀ x, (c.f (g.g x)).val = (c.f x).val.map (B.rotation e f r s)},
    ⟨?_, ?_⟩, ?_⟩
  · rintro g ⟨r, s, hg⟩
    exact turn_fixes c hN (by rwa [line_val]) (by rwa [line_val]) hg
  · intro x y hx hxl hy hyl
    obtain ⟨z, hz0, rfl⟩ := atom_eq_pt c hN hx
    obtain ⟨t, ht0, rfl⟩ := atom_eq_pt c hN hy
    rw [pt_le, line_val] at hxl hyl
    -- unit vectors on the two points
    have unit : ∀ z ∈ D ∙ e ⊔ D ∙ f, z ≠ 0 → ∃ a b : D, a * a + b * b = 1 ∧
        pt c hN z = pt c hN (a • e + b • f) := by
      intro z hz hz0
      obtain ⟨q, hq⟩ := h.pos z (hLP hz) hz0
      have hq0 : q ≠ 0 := by rintro rfl; rw [zero_smul, B.zero_left] at hq; exact zero_ne_one hq
      obtain ⟨a, b, hab⟩ := mem_two.1 (Submodule.smul_mem _ q hz)
      refine ⟨a, b, ?_, val_inj c ?_⟩
      · rw [hab] at hq
        simpa [B.add_left, B.add_right, B.smul_left, B.smul_right, hee, hff, hef,
          B.orth_symm.1 hef, hst] using hq
      · rw [pt_val, pt_val, ← hab, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hq0)]
    obtain ⟨a, b, hab, ez⟩ := unit z hxl hz0
    obtain ⟨a', b', hab', et⟩ := unit t hyl ht0
    have scal : ∀ a b a' b' : D, a * a + b * b = 1 → a' * a' + b' * b' = 1 →
        (a * a' + b * b') * (a * a' + b * b') + (a * b' - b * a') * (a * b' - b * a') = 1 ∧
        a * (a * a' + b * b') - b * (a * b' - b * a') = a' ∧
        a * (a * b' - b * a') + b * (a * a' + b * b') = b' := by
      let _ : Field D := { ‹DivisionRing D› with mul_comm := hc }
      intro a b a' b' h1 h2
      refine ⟨?_, ?_, ?_⟩
      · linear_combination (a' * a' + b' * b') * h1 + h2
      · linear_combination a' * h1
      · linear_combination b' * h1
    obtain ⟨s1, s2, s3⟩ := scal a b a' b' hab hab'
    have hpair := rotated_pair hc hst hp s1
    obtain ⟨g, hg⟩ := exists_aut c hN (turn_isometry hp hpair
      (mem_two.2 ⟨_, _, rfl⟩) (mem_two.2 ⟨_, _, rfl⟩))
    refine ⟨g, ⟨_, _, hg⟩, ?_⟩
    rw [ez, et, aut_pt c hN hg]
    congr 1
    have h1 : B (a • e + b • f) e = a := by
      simp [B.add_left, B.smul_left, hee, B.orth_symm.1 hef]
    have h2 : B (a • e + b • f) f = b := by simp [B.add_left, B.smul_left, hff, hef]
    have h3 := B.rotation_apply e f (a * a' + b * b') (a * b' - b * a') (a • e + b • f)
    rw [rest, h1, h2, s2, s3] at h3
    refine h3.trans ?_
    abel
  · rintro g ⟨r, s, hg⟩ g' ⟨r', s', hg'⟩ x
    apply val_inj c
    rw [hg, hg', hg', hg, ← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    ext y
    exact rotation_comm hc hp r s r' s' y

end Rotations

end KreinLattice.HForm
