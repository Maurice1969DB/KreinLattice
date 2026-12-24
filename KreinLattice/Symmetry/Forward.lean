import KreinLattice.Symmetry.Coordinates
import KreinLattice.Symmetry.Commute

/-!
# From the lattice conditions to the space

Let `c : α ≅ L(E)` be a coordinatization. An automorphism `g` of `α` that fixes every atom below
`l′` gives a linear isometry of `L = c l` (`exists_lift`, through `PointMap.exists_isometry`).
Hence the conditions on `p` become statements about `P = c p`:

* (K): `P` and `P′` are anisotropic, and `E = P ⊕ P′`;
* (T): every nonzero vector of `P` can be scaled to length `1` (`pos_of_trans`), and `D`
  satisfies `Pyt` (`pyt_of_pos`);
* (M): every nonzero vector of `P′` can be scaled to length `−1` (`neg_of_iso`);
* (C): `D` is commutative with trivial involution (`comm_of_commSym`).
-/

universe u

namespace KreinLattice.HForm

open RelLattice Module

variable {α : Type u} [RelLattice α]
variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable {B : HForm D E} (c : Coordinatization α B) (hN : B.NonDegenerate)

/-! ### Points -/

/-- The lattice element of the line `D·v`. -/
noncomputable def pt (v : E) : α := Classical.choose (c.surj (B.point hN v))

/-- The coordinates of `pt v` are `D·v`. -/
theorem pt_val (v : E) : (c.f (pt c hN v)).val = D ∙ v := by
  rw [pt, Classical.choose_spec (c.surj (B.point hN v))]; rfl

/-- Elements with the same coordinates are equal. -/
theorem val_inj {x y : α} (h : (c.f x).val = (c.f y).val) : x = y :=
  rle_antisymm _ _ ((c.rle_iff _ _).2 h.le) ((c.rle_iff _ _).2 h.ge)

/-- `pt v ≼ x` means `v ∈ c x`. -/
theorem pt_le {v : E} {x : α} : pt c hN v ≼ x ↔ v ∈ (c.f x).val := by
  rw [c.rle_iff, pt_val, Submodule.span_singleton_le_iff_mem]

/-- `pt v` is an atom for `v ≠ 0`. -/
theorem pt_atom {v : E} (hv : v ≠ 0) : IsLatAtom (pt c hN v) := by
  obtain ⟨x, hx, -, e⟩ := atom_of_vec hN c (q := pt c hN v)
    (pt_val c hN v ▸ Submodule.mem_span_singleton_self v) hv
  rwa [val_inj c (e.trans (pt_val c hN v).symm)] at hx

/-- Every atom is `pt v` for some `v ≠ 0`. -/
theorem atom_eq_pt {x : α} (hx : IsLatAtom x) : ∃ v : E, v ≠ 0 ∧ x = pt c hN v := by
  obtain ⟨v, hv, -, e⟩ := atom_vec c hN hx (rle_refl x)
  exact ⟨v, hv, val_inj c (e.trans (pt_val c hN v).symm)⟩

include hN in
/-- The join of finite-dimensional elements is the sum. -/
theorem join_val {x y : α} (hx : (c.f x).val.FG) (hy : (c.f y).val.FG) :
    (c.f (x ⋎ y)).val = (c.f x).val ⊔ (c.f y).val := by
  rw [c.f_join, B.finite_closed hN (hx.sup hy)]

/-- The line through two points is `D·u + D·v`. -/
theorem line_val (u v : E) :
    (c.f (pt c hN u ⋎ pt c hN v)).val = D ∙ u ⊔ D ∙ v := by
  rw [join_val c hN] <;> simp only [pt_val]
  all_goals exact Submodule.fg_span_singleton _

include hN in
/-- No isotropic atom below `q` means no isotropic vector in `c q`. -/
theorem aniso_of_atoms {q : α} (h : ∀ a, IsLatAtom a → a ≼ q → ¬ a ≼ a′) :
    ∀ v ∈ (c.f q).val, B v v = 0 → v = 0 := by
  intro v hv h0
  by_contra hv0
  refine h _ (pt_atom c hN hv0) ((pt_le c hN).2 hv) ?_
  rw [pt_le, c.compl, pt_val]
  intro m hm
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hm
  rw [B.smul_left, h0, mul_zero]

/-! ### Automorphisms as point maps -/

/-- The image of the line `D·v` under the automorphism `g`. -/
noncomputable def img (g : LatIso α α) (v : E) : Submodule D E := (c.f (g.g (pt c hN v))).val

/-- An automorphism preserves lines and orthogonality. -/
theorem img_pointMap (g : LatIso α α) : B.PointMap (img c hN g) where
  zero := by
    have h : pt c hN (0 : E) = 𝟎 := val_inj c (by rw [pt_val, c.f_bot hN]; simp)
    rw [img, h, g.g_bot, c.f_bot hN]
  point v hv := by
    obtain ⟨v', h0, -, e⟩ := atom_vec c hN (g.atom_iff.2 (pt_atom c hN hv)) (rle_refl _)
    exact ⟨v', h0, e⟩
  line u v w h := by
    have h1 : pt c hN u ≼ pt c hN v ⋎ pt c hN w := by rwa [pt_le, line_val]
    have h2 := (c.rle_iff _ _).1 ((g.rle_iff _ _).1 h1)
    have fg : ∀ x : E, (c.f (g.g (pt c hN x))).val.FG := by
      intro x
      rcases eq_or_ne x 0 with rfl | hx
      · have h : pt c hN (0 : E) = 𝟎 := val_inj c (by rw [pt_val, c.f_bot hN]; simp)
        rw [h, g.g_bot, c.f_bot hN]; exact Submodule.fg_bot
      · obtain ⟨x', -, -, e⟩ := atom_vec c hN (g.atom_iff.2 (pt_atom c hN hx)) (rle_refl _)
        rw [e]; exact Submodule.fg_span_singleton _
    rwa [g.g_join, join_val c hN (fg v) (fg w)] at h2
  inj u v h := by
    have h1 := (g.rle_iff _ _).2 ((c.rle_iff _ _).2 h)
    rwa [pt_le, pt_val] at h1
  orth u v h x hx y hy := by
    have h1 : pt c hN v ≼ (pt c hN u)′ := by
      rw [pt_le, c.compl, pt_val]
      intro m hm
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hm
      rw [B.smul_left, h, mul_zero]
    have h2 := (c.rle_iff _ _).1 ((g.rle_iff _ _).1 h1)
    rw [g.compl, c.compl] at h2
    exact h2 hy x hx

/-- `U` describes the automorphism `g` on `L`, with every `w ∈ L′` as a fixed gauge. -/
structure Lift (g : LatIso α α) (L : Submodule D E) (U : L →ₗ[D] L) : Prop where
  on : ∀ v : L, (c.f (g.g (pt c hN (v : E)))).val = D ∙ (U v : E)
  off : ∀ v : L, ∀ w ∈ B.perp L, w ≠ 0 →
    (c.f (g.g (pt c hN ((v : E) + w)))).val = D ∙ ((U v : E) + w)
  isom : ∀ u v : L, B (U u) (U v) = B u v

/-- **Automorphisms are linear on `L`.** If `g` fixes every atom below `l′`, then it is given on
`L = c l` by a linear isometry. -/
theorem exists_lift {l : α} (hC : IsCompl (c.f l).val (B.perp (c.f l).val)) {w₁ w₂ : E}
    (hw₁ : w₁ ∈ B.perp (c.f l).val) (hw₂ : w₂ ∈ B.perp (c.f l).val) (h₁ : w₁ ≠ 0)
    (h₂ : w₂ ∉ D ∙ w₁) {g : LatIso α α} (hg : FixesBelow g (l′)) :
    ∃ U, Lift c hN g (c.f l).val U := by
  have hLp : (c.f l).val = B.perp (B.perp (c.f l).val) := (c.f l).property.symm
  obtain ⟨U, h1, h2, h3⟩ := (img_pointMap c hN g).exists_isometry hC.inf_eq_bot hLp
    (fun w hw ↦ by
      rcases eq_or_ne w 0 with rfl | hw0
      · rw [(img_pointMap c hN g).zero]; simp
      · rw [img, hg _ (pt_atom c hN hw0) ((pt_le c hN).2 (by rwa [c.compl])), pt_val])
    hw₁ hw₂ h₁ h₂ (all_values hN hLp hC.sup_eq_top hw₁ hw₂ h₁ h₂)
  exact ⟨U, h1, h2, h3⟩

variable {c hN} in
/-- Commuting automorphisms have commuting lifts. -/
theorem Lift.comm {g h : LatIso α α} {L : Submodule D E} {U V : L →ₗ[D] L}
    (hU : Lift c hN g L U) (hV : Lift c hN h L V) (hL : L ⊓ B.perp L = ⊥)
    {w : E} (hw : w ∈ B.perp L) (hw0 : w ≠ 0)
    (hgh : ∀ x, g.g (h.g x) = h.g (g.g x)) (v : L) : U (V v) = V (U v) := by
  have e1 : h.g (pt c hN ((v : E) + w)) = pt c hN ((V v : E) + w) :=
    val_inj c ((hV.off v w hw hw0).trans (pt_val c hN _).symm)
  have e2 : g.g (pt c hN ((v : E) + w)) = pt c hN ((U v : E) + w) :=
    val_inj c ((hU.off v w hw hw0).trans (pt_val c hN _).symm)
  apply Subtype.ext
  refine gauge_unique hL (U (V v)).property (V (U v)).property hw hw0 ?_
  rw [← hU.off _ w hw hw0, ← hV.off _ w hw hw0, ← e1, ← e2, hgh]

/-! ### Room outside a line -/

include c hN in
/-- In dimension at least 4 the complement of a line contains two independent vectors. -/
theorem room [DimThree α] {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hC : IsCompl (D ∙ u ⊔ D ∙ v) (B.perp (D ∙ u ⊔ D ∙ v))) :
    ∃ w₁ ∈ B.perp (D ∙ u ⊔ D ∙ v), ∃ w₂ ∈ B.perp (D ∙ u ⊔ D ∙ v), w₁ ≠ 0 ∧ w₂ ∉ D ∙ w₁ := by
  -- a vector outside the span of `u, v, w`
  have three : ∀ w : E, w ≠ 0 → ∃ z : E, z ∉ D ∙ u ⊔ D ∙ v ⊔ D ∙ w := by
    intro w hw
    obtain ⟨q, hq, hn⟩ := DimThree.outside _ _ _ (pt_atom c hN hu) (pt_atom c hN hv)
      (pt_atom c hN hw)
    obtain ⟨z, -, rfl⟩ := atom_eq_pt c hN hq
    refine ⟨z, fun h ↦ hn ?_⟩
    rw [pt_le, join_val c hN, line_val, pt_val]
    · exact h
    · rw [line_val]; exact (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
    · rw [pt_val]; exact Submodule.fg_span_singleton _
  have dec : ∀ z : E, ∃ l ∈ D ∙ u ⊔ D ∙ v, ∃ w ∈ B.perp (D ∙ u ⊔ D ∙ v), l + w = z := fun z ↦
    Submodule.mem_sup.1 (hC.sup_eq_top ▸ Submodule.mem_top)
  obtain ⟨z, hz⟩ := three v hv
  obtain ⟨l, hl, w₁, hw₁, rfl⟩ := dec z
  have h₁ : w₁ ≠ 0 := by
    rintro rfl
    exact hz (Submodule.mem_sup_left (by rwa [add_zero]))
  obtain ⟨z', hz'⟩ := three w₁ h₁
  obtain ⟨l', hl', w₂, hw₂, rfl⟩ := dec z'
  exact ⟨w₁, hw₁, w₂, hw₂, h₁, fun h ↦ hz' (Submodule.add_mem_sup hl' h)⟩

/-- A line on which the form is anisotropic splits the space. -/
theorem line_compl {u v : E} {P : Submodule D E} (hN : B.NonDegenerate)
    (hP : ∀ x ∈ P, B x x = 0 → x = 0) (hu : u ∈ P) (hv : v ∈ P) :
    IsCompl (D ∙ u ⊔ D ∙ v) (B.perp (D ∙ u ⊔ D ∙ v)) := by
  refine compl_of_fg hN ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
    (inf_perp_of_aniso fun x hx ↦ hP x ?_)
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hu)
    ((Submodule.span_singleton_le_iff_mem _ _).2 hv) hx

/-! ### The conditions on `p` -/

section Conditions

variable [DimThree α] {p : α}

omit [DimThree α] in
/-- Points of independent vectors differ. -/
theorem pt_ne {u v : E} (h : v ∉ D ∙ u) : pt c hN u ≠ pt c hN v := by
  intro e
  apply h
  have := (pt_le c hN (v := v) (x := pt c hN u)).1 (e ▸ rle_refl _)
  rwa [pt_val] at this

include c hN in
/-- **(T) gives unit vectors.** If `u ∈ P` has length `1`, every nonzero `v ∈ P` can be scaled
to length `1`: the automorphism moving `D·u` to `D·v` is a linear isometry, so the image of `u`
has length `1` and lies on `D·v`. -/
theorem pos_of_trans (hS : SymSplit p) {u : E} (hu : u ∈ (c.f p).val) (hu1 : B u u = 1) :
    ∀ v ∈ (c.f p).val, v ≠ 0 → ∃ r : D, B (r • v) (r • v) = 1 := by
  intro v hv hv0
  have hu0 : u ≠ 0 := by rintro rfl; rw [B.zero_left] at hu1; exact zero_ne_one hu1
  by_cases hvu : v ∈ D ∙ u
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hvu
    have hr : r ≠ 0 := by rintro rfl; exact hv0 (zero_smul _ _)
    exact ⟨r⁻¹, by rwa [smul_smul, inv_mul_cancel₀ hr, one_smul]⟩
  · obtain ⟨S, hfix, htr⟩ := hS.trans _ _ (pt_atom c hN hu0) (pt_atom c hN hv0)
      ((pt_le c hN).2 hu) ((pt_le c hN).2 hv) (pt_ne c hN hvu)
    obtain ⟨g, hg, e⟩ := htr _ _ (pt_atom c hN hu0) (rle_join_left _ _) (pt_atom c hN hv0)
      (rle_join_right _ _)
    have hC := line_compl hN (aniso_of_atoms c hN hS.aniso) hu hv
    obtain ⟨w₁, hw₁, w₂, hw₂, h₁, h₂⟩ := room c hN hu0 hv0 hC
    rw [← line_val c hN] at hC hw₁ hw₂
    obtain ⟨U, hU⟩ := exists_lift c hN hC hw₁ hw₂ h₁ h₂ (hfix g hg)
    let u' : (c.f (pt c hN u ⋎ pt c hN v)).val :=
      ⟨u, (pt_le c hN).1 (rle_join_left _ _)⟩
    have h1 : D ∙ v = D ∙ (U u' : E) := by rw [← hU.on u', e, pt_val]
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
      (h1 ▸ Submodule.mem_span_singleton_self (U u' : E))
    exact ⟨r, by rw [hr, hU.isom]; exact hu1⟩

omit [DimThree α] in
/-- **(M) gives vectors of length `−1`.** For `f ∈ P′` the line through `u` and `f` contains an
isotropic vector `u + x f`, so `x f` has length `−1`. -/
theorem neg_of_iso (hP' : ∀ v ∈ B.perp (c.f p).val, B v v = 0 → v = 0) {u : E}
    (hu : u ∈ (c.f p).val) (hu1 : B u u = 1)
    (h : ∀ b, IsLatAtom b → b ≼ p′ → ∃ q, IsLatAtom q ∧ q ≼ pt c hN u ⋎ b ∧ q ≼ q′) :
    ∀ v ∈ B.perp (c.f p).val, v ≠ 0 → ∃ r : D, B (r • v) (r • v) = -1 := by
  intro v hv hv0
  obtain ⟨q, hq, hql, hqq⟩ := h _ (pt_atom c hN hv0) ((pt_le c hN).2 (by rwa [c.compl]))
  obtain ⟨z, hz0, rfl⟩ := atom_eq_pt c hN hq
  rw [pt_le, line_val] at hql
  rw [pt_le, c.compl, pt_val] at hqq
  have hzz : B z z = 0 := hqq z (Submodule.mem_span_singleton_self z)
  obtain ⟨s, t, rfl⟩ := mem_two.1 hql
  have huv : B u v = 0 := hv u hu
  -- `s ≠ 0`: otherwise `t • v` would be isotropic in `P′`
  have hs : s ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hzz hz0
    exact hz0 (hP' _ (Submodule.smul_mem _ _ hv) hzz)
  refine ⟨s⁻¹ * t, ?_⟩
  -- scale the isotropic vector to `u + x v`
  have h1 : B (u + (s⁻¹ * t) • v) (u + (s⁻¹ * t) • v) = 0 := by
    have e : u + (s⁻¹ * t) • v = s⁻¹ • (s • u + t • v) := by
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul]
    rw [e, smul_smul', hzz, mul_zero, zero_mul]
  have h2 : B u ((s⁻¹ * t) • v) = 0 := by rw [B.smul_right, huv, zero_mul]
  rw [B.add_left, B.add_right, B.add_right, hu1, h2, B.orth_symm.1 h2, add_zero, zero_add] at h1
  exact eq_neg_of_add_eq_zero_right h1

omit [RelLattice α] [DimThree α] in
/-- An orthogonal pair of length `1` in the plane of two independent vectors `u, v`, when all
nonzero vectors of `P` can be scaled to length `1`. -/
theorem exists_pair {P : Submodule D E}
    (hP : ∀ v ∈ P, v ≠ 0 → ∃ r : D, B (r • v) (r • v) = 1) {u v : E} (hu : u ∈ P) (hv : v ∈ P)
    (hu0 : u ≠ 0) (hvu : v ∉ D ∙ u) :
    ∃ e f : E, B e e = 1 ∧ B f f = 1 ∧ B e f = 0 ∧ D ∙ e = D ∙ u ∧
      D ∙ e ⊔ D ∙ f = D ∙ u ⊔ D ∙ v := by
  obtain ⟨r, hr⟩ := hP u hu hu0
  have hr0 : r ≠ 0 := by rintro rfl; rw [zero_smul, B.zero_left] at hr; exact zero_ne_one hr
  set e := r • u with he
  have hspan : D ∙ e = D ∙ u := Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hr0) u
  have heP : e ∈ P := P.smul_mem r hu
  -- the part of `v` orthogonal to `e`
  set f' := v - B v e • e with hf'
  have hf0 : f' ≠ 0 := by
    intro h
    apply hvu
    rw [← hspan, sub_eq_zero.1 h]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)
  obtain ⟨s, hs⟩ := hP f' (P.sub_mem hv (P.smul_mem _ heP)) hf0
  have hs0 : s ≠ 0 := by rintro rfl; rw [zero_smul, B.zero_left] at hs; exact zero_ne_one hs
  have hfe : B f' e = 0 := by rw [hf', B.sub_left, B.smul_left, hr, mul_one, sub_self]
  refine ⟨e, s • f', hr, hs, by rw [B.smul_right, B.orth_symm.1 hfe, zero_mul], hspan, ?_⟩
  rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hs0), ← hspan]
  apply le_antisymm
  · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)))
  · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    exact mem_two.2 ⟨B v e, 1, by rw [hf', one_smul]; abel⟩

omit [RelLattice α] [DimThree α] in
/-- **Unit vectors give `Pyt`.** For an orthogonal pair `e, f` of length `1`, the vector
`e + x f` has length `1 + x x*` and can be scaled to length `1`. -/
theorem pyt_of_pos {P : Submodule D E}
    (hP : ∀ v ∈ P, v ≠ 0 → ∃ r : D, B (r • v) (r • v) = 1) {e f : E} (he : e ∈ P) (hf : f ∈ P)
    (hee : B e e = 1) (hff : B f f = 1) (hef : B e f = 0) : Pyt D := by
  intro x
  have hfe : B f e = 0 := B.orth_symm.1 hef
  have hl : B (e + x • f) (e + x • f) = 1 + x * star x := by
    simp [B.add_left, B.add_right, B.smul_left, B.smul_right, hee, hff, hef, hfe]
  have h0 : e + x • f ≠ 0 := by
    intro h
    have h1 : B (e + x • f) e = 1 := by rw [B.add_left, B.smul_left, hee, hfe, mul_zero, add_zero]
    rw [h, B.zero_left] at h1
    exact zero_ne_one h1
  obtain ⟨r, hr⟩ := hP _ (P.add_mem he (P.smul_mem x hf)) h0
  have hr0 : r ≠ 0 := by rintro rfl; rw [zero_smul, B.zero_left] at hr; exact zero_ne_one hr
  refine ⟨r⁻¹, inv_ne_zero hr0, ?_⟩
  rw [smul_smul', hl] at hr
  -- `r (1 + xx*) r* = 1`
  calc 1 + x * star x = r⁻¹ * (r * (1 + x * star x) * star r) * star r⁻¹ := by
        rw [star_inv₀, mul_assoc r, inv_mul_cancel_left₀ hr0,
          mul_inv_cancel_right₀ (star_ne_zero.2 hr0)]
    _ = r⁻¹ * star r⁻¹ := by rw [hr, mul_one]

include c hN in
/-- **(C) gives commutative scalars.** The commuting automorphisms of one line below `p` lift to
commuting isometries of a plane, to which `comm_of_rotations` applies. -/
theorem comm_of_commSym (hS : SymSplit p) (hC : CommSym p)
    (hP : ∀ v ∈ (c.f p).val, v ≠ 0 → ∃ r : D, B (r • v) (r • v) = 1) :
    (∀ x y : D, x * y = y * x) ∧ ∀ x : D, star x = x := by
  obtain ⟨a, b, ha, hb, hap, hbp, hab, S, ⟨hfix, htr⟩, hcomm⟩ := hC
  obtain ⟨u, hu0, rfl⟩ := atom_eq_pt c hN ha
  obtain ⟨v, hv0, rfl⟩ := atom_eq_pt c hN hb
  rw [pt_le] at hap hbp
  have hvu : v ∉ D ∙ u := by
    intro h
    refine hab (atom_le_atom ha hb ?_).symm
    rwa [pt_le, pt_val]
  have hK := line_compl hN (aniso_of_atoms c hN hS.aniso) hap hbp
  obtain ⟨w₁, hw₁, w₂, hw₂, h₁, h₂⟩ := room c hN hu0 hv0 hK
  obtain ⟨e, f, hee, hff, hef, -, hL⟩ := exists_pair hP hap hbp hu0 hvu
  rw [← line_val c hN u v] at hK hw₁ hw₂ hL
  set l := pt c hN u ⋎ pt c hN v
  have he : e ∈ (c.f l).val := hL ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self e)
  have hf : f ∈ (c.f l).val := hL ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self f)
  have he0 : e ≠ 0 := by rintro rfl; rw [B.zero_left] at hee; exact zero_ne_one hee
  refine comm_of_rotations (L := (c.f l).val) (e := ⟨e, he⟩) (f := ⟨f, hf⟩) hee hff hef ?_
    {U | ∃ g ∈ S, Lift c hN g (c.f l).val U} ?_ ?_ ?_
  · intro x
    obtain ⟨s, t, h⟩ := mem_two.1 (hL.ge x.property)
    exact ⟨s, t, Subtype.ext h⟩
  · rintro U ⟨g, -, hU⟩
    exact hU.isom
  · rintro U ⟨g, hg, hU⟩ V ⟨h, hh, hV⟩ x
    exact hU.comm hV hK.inf_eq_bot hw₁ h₁ (hcomm g hg h hh) x
  · intro x hx
    have hx0 : (x : E) ≠ 0 := fun h ↦ hx (Subtype.ext h)
    obtain ⟨g, hg, e1⟩ := htr _ _ (pt_atom c hN he0) ((pt_le c hN).2 he) (pt_atom c hN hx0)
      ((pt_le c hN).2 x.property)
    obtain ⟨U, hU⟩ := exists_lift c hN hK hw₁ hw₂ h₁ h₂ (hfix g hg)
    refine ⟨U, ⟨g, hg, hU⟩, ?_⟩
    have h1 := hU.on ⟨e, he⟩
    rw [e1, pt_val] at h1
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
      (h1 ▸ Submodule.mem_span_singleton_self (U ⟨e, he⟩ : E) : (U ⟨e, he⟩ : E) ∈ D ∙ (x : E))
    exact ⟨r, Subtype.ext hr.symm⟩

end Conditions

include c hN in
/-- Finite height makes the space finite-dimensional. -/
theorem finite_of_height (hF : FiniteHeight α) : FiniteDimensional D E := by
  obtain ⟨l, hl, e⟩ := hF
  have h : ∀ l : List α, (∀ a ∈ l, IsLatAtom a) → (c.f (l.foldr (· ⋎ ·) 𝟎)).val.FG := by
    intro l
    induction l with
    | nil => intro _; rw [List.foldr_nil, c.f_bot hN]; exact Submodule.fg_bot
    | cons a l ih =>
      intro hl
      have h1 : (c.f a).val.FG := by
        obtain ⟨v, -, -, e⟩ := atom_vec c hN (hl a (by simp)) (rle_refl a)
        rw [e]; exact Submodule.fg_span_singleton v
      have h2 := ih fun b hb ↦ hl b (by simp [hb])
      rw [List.foldr_cons, join_val c hN h1 h2]
      exact h1.sup h2
  have h1 := h l hl
  rw [e, c.compl, c.f_bot hN] at h1
  refine ⟨?_⟩
  convert h1
  symm
  rw [eq_top_iff]
  intro y _ m hm
  rw [(Submodule.mem_bot D).1 hm, B.zero_left]

end KreinLattice.HForm
