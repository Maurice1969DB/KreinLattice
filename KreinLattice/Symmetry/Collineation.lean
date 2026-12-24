import KreinLattice.Converse.K1K3
import KreinLattice.Soler.PrestelBasic

/-!
# From a point map to a linear isometry

Let `E = L ⊕ W` with `W = L′`, and let `T` be a map on the points `D·v` of `E` that preserves
lines and orthogonality and fixes every point of `W`. Then `T` comes from a linear isometry `U`
of `L`, extended by the identity on `W` (`PointMap.exists_isometry`).

The general fundamental theorem of projective geometry is not needed, because `W` provides a
gauge: for `v ∈ L` and `0 ≠ w ∈ W` the image of `D·(v + w)` is `D·(v' + w)` for exactly one
`v' ∈ L`, and `v'` does not depend on `w`. Put `U v = v'`. Then
* `U (c • v) = c • U v`, by comparing `w` with `c⁻¹ • w`;
* `U (u + v) = U u + U v`, using two independent vectors of `W`;
* `B (U u) (U v) = B u v`: choose `w, w' ∈ W` with `B w w' = −B u v`. Then `u + w ⊥ v + w'`, so
  `U u + w ⊥ U v + w'`.
-/

namespace KreinLattice.HForm

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]

/-- A map on points that preserves lines and orthogonality; `T v` is the image of `D·v`. -/
structure PointMap (B : HForm D E) (T : E → Submodule D E) : Prop where
  zero : T 0 = ⊥
  point : ∀ v, v ≠ 0 → ∃ v', v' ≠ 0 ∧ T v = D ∙ v'
  line : ∀ u v w, u ∈ D ∙ v ⊔ D ∙ w → T u ≤ T v ⊔ T w
  inj : ∀ u v, T u ≤ T v → u ∈ D ∙ v
  orth : ∀ u v, B u v = 0 → ∀ x ∈ T u, ∀ y ∈ T v, B x y = 0

omit [StarRing D] in
/-- `L ⊕ W` is direct: components are unique. -/
theorem split_unique {L W : Submodule D E} (hLW : L ⊓ W = ⊥) {l l' w w' : E}
    (hl : l ∈ L) (hl' : l' ∈ L) (hw : w ∈ W) (hw' : w' ∈ W) (h : l + w = l' + w') :
    l = l' ∧ w = w' := by
  have h1 : l - l' = w' - w := by
    rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
  have h2 : l - l' ∈ L ⊓ W := ⟨L.sub_mem hl hl', h1 ▸ W.sub_mem hw' hw⟩
  rw [hLW, Submodule.mem_bot] at h2
  exact ⟨sub_eq_zero.1 h2, (sub_eq_zero.1 (h1 ▸ h2)).symm⟩

omit [StarRing D] in
/-- Membership in the span of two vectors. -/
theorem mem_two {u v w : E} : u ∈ D ∙ v ⊔ D ∙ w ↔ ∃ a b : D, u = a • v + b • w := by
  constructor
  · intro h
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))

omit [StarRing D] in
/-- `D·(v₁ + w) = D·(v₂ + w)` with `v₁, v₂ ∈ L` and `0 ≠ w ∈ W` gives `v₁ = v₂`. -/
theorem gauge_unique {L W : Submodule D E} (hLW : L ⊓ W = ⊥) {v₁ v₂ w : E}
    (h₁ : v₁ ∈ L) (h₂ : v₂ ∈ L) (hw : w ∈ W) (hw0 : w ≠ 0)
    (h : D ∙ (v₁ + w) = D ∙ (v₂ + w)) : v₁ = v₂ := by
  have hm : v₁ + w ∈ D ∙ (v₂ + w) := h ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
  rw [smul_add] at hc
  obtain ⟨e1, e2⟩ := split_unique hLW (L.smul_mem c h₂) h₁ (W.smul_mem c hw) hw hc
  have hc1 : c = 1 := by
    have : (c - 1) • w = 0 := by rw [sub_smul, one_smul, e2, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hw0)
  rw [← e1, hc1, one_smul]

namespace PointMap

variable {B : HForm D E} {T : E → Submodule D E} (hT : B.PointMap T)
variable {L W : Submodule D E} (hLW : L ⊓ W = ⊥) (hLp : L = B.perp W)
  (hfix : ∀ w ∈ W, T w = D ∙ w)

include hT in
/-- The image depends only on the point: `T (c • v) = T v` for `c ≠ 0`. -/
theorem smul_eq {c : D} (hc : c ≠ 0) (v : E) : T (c • v) = T v := by
  apply le_antisymm
  · have := hT.line (c • v) v v (Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)))
    rwa [sup_idem] at this
  · have := hT.line v (c • v) (c • v) (Submodule.mem_sup_left
      (Submodule.mem_span_singleton.2 ⟨c⁻¹, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩))
    rwa [sup_idem] at this

include hT hLp hfix in
/-- Points of `L` go to points of `L`, because `L` consists of the vectors orthogonal to the
fixed points. -/
theorem image_mem {v x : E} (hv : v ∈ L) (hx : x ∈ T v) : x ∈ L := by
  rw [hLp] at hv ⊢
  intro w hw
  exact hT.orth w v (hv w hw) w (hfix w hw ▸ Submodule.mem_span_singleton_self w) x hx

include hT hLW hLp hfix in
/-- The gauge: `T (v + w) = D·(v' + w)`, and `v'` spans `T v`. -/
theorem gauge_exists {v w : E} (hv : v ∈ L) (hw : w ∈ W) (hw0 : w ≠ 0) :
    ∃ v' ∈ L, T (v + w) = D ∙ (v' + w) ∧ T v = D ∙ v' := by
  rcases eq_or_ne v 0 with rfl | hv0
  · exact ⟨0, L.zero_mem, by rw [zero_add, hfix w hw], by simp [hT.zero]⟩
  obtain ⟨v₀, hv₀, e₀⟩ := hT.point v hv0
  have hv₀L : v₀ ∈ L := hT.image_mem hLp hfix hv (e₀ ▸ Submodule.mem_span_singleton_self v₀)
  have hne : v + w ≠ 0 := fun h ↦ hw0
    (split_unique hLW hv L.zero_mem hw W.zero_mem (by rw [h, add_zero])).2
  obtain ⟨z, hz0, ez⟩ := hT.point (v + w) hne
  have hz : z ∈ D ∙ v₀ ⊔ D ∙ w := by
    rw [← e₀, ← hfix w hw]
    exact hT.line _ v w (Submodule.add_mem_sup (Submodule.mem_span_singleton_self v)
      (Submodule.mem_span_singleton_self w)) (ez ▸ Submodule.mem_span_singleton_self z)
  obtain ⟨a, b, rfl⟩ := mem_two.1 hz
  -- `b ≠ 0`: otherwise `v + w` would lie on `D·v`
  have hb : b ≠ 0 := by
    rintro rfl
    have h1 : v + w ∈ D ∙ v := hT.inj _ _ (by
      rw [ez, e₀, Submodule.span_singleton_le_iff_mem, zero_smul, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
    exact hw0 (split_unique hLW hv (L.smul_mem c hv) hw W.zero_mem (by rw [hc, add_zero])).2
  -- `a ≠ 0`: otherwise `v + w` would lie on `D·w`
  have ha : a ≠ 0 := by
    rintro rfl
    have h1 : v + w ∈ D ∙ w := hT.inj _ _ (by
      rw [ez, hfix w hw, Submodule.span_singleton_le_iff_mem, zero_smul, zero_add]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
    exact hv0 (split_unique hLW hv L.zero_mem hw (W.smul_mem c hw) (by rw [hc, zero_add])).1
  refine ⟨(b⁻¹ * a) • v₀, L.smul_mem _ hv₀L, ?_, ?_⟩
  · have : (b⁻¹ * a) • v₀ + w = b⁻¹ • (a • v₀ + b • w) := by
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul]
    rw [ez, this, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hb))]
  · rw [e₀, Submodule.span_singleton_smul_eq
      (IsUnit.mk0 _ (mul_ne_zero (inv_ne_zero hb) ha))]

include hT hLW hLp hfix in
/-- The vector `v'` is the same for two independent gauge vectors `w₀, w`. -/
theorem gauge_change {v v' w₀ w : E} (hv : v ∈ L) (hv' : v' ∈ L) (hw₀ : w₀ ∈ W) (hw₀0 : w₀ ≠ 0)
    (hw : w ∈ W) (hi : w ∉ D ∙ w₀) (h : T (v + w₀) = D ∙ (v' + w₀)) :
    T (v + w) = D ∙ (v' + w) := by
  have hw0 : w ≠ 0 := by rintro rfl; exact hi (Submodule.zero_mem _)
  obtain ⟨v'', hv'', e, -⟩ := hT.gauge_exists hLW hLp hfix hv hw hw0
  have hm : v'' + w ∈ D ∙ (v' + w₀) ⊔ D ∙ (w - w₀) := by
    rw [← h, ← hfix (w - w₀) (W.sub_mem hw hw₀)]
    refine hT.line (v + w) _ _ ?_ (e ▸ Submodule.mem_span_singleton_self _)
    have : v + w = (v + w₀) + (w - w₀) := by abel
    rw [this]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
      (Submodule.mem_span_singleton_self _)
  obtain ⟨a, b, hab⟩ := mem_two.1 hm
  obtain ⟨e1, e2⟩ := split_unique hLW hv'' (L.smul_mem a hv') hw
    (W.add_mem (W.smul_mem a hw₀) (W.smul_mem b (W.sub_mem hw hw₀)))
    (show v'' + w = a • v' + (a • w₀ + b • (w - w₀)) by rw [hab, smul_add]; abel)
  -- `w = a w₀ + b (w − w₀)` with `w ∉ D·w₀` gives `b = 1` and `a = 1`
  have e3 : (1 - b) • w = (a - b) • w₀ := by
    have : w - b • w = a • w₀ - b • w₀ := by
      nth_rewrite 1 [e2]; rw [smul_sub]; abel
    rw [sub_smul, sub_smul, one_smul, this]
  have hb : b = 1 := by
    by_contra hb
    have h1 : 1 - b ≠ 0 := fun h0 ↦ hb (sub_eq_zero.1 h0).symm
    apply hi
    refine Submodule.mem_span_singleton.2 ⟨(1 - b)⁻¹ * (a - b), ?_⟩
    rw [mul_smul, ← e3, smul_smul, inv_mul_cancel₀ h1, one_smul]
  subst hb
  have ha : a = 1 := by
    rw [sub_self, zero_smul] at e3
    exact sub_eq_zero.1 ((smul_eq_zero.1 e3.symm).resolve_right hw₀0)
  rw [e, e1, ha, one_smul]

include hT hLW hLp hfix in
/-- One `v'` serves every gauge vector `w ≠ 0`, if `W` contains two independent vectors. -/
theorem gauge_all {w₁ w₂ : E} (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W) (h₁ : w₁ ≠ 0) (h₂ : w₂ ∉ D ∙ w₁)
    {v : E} (hv : v ∈ L) :
    ∃ v' ∈ L, T v = D ∙ v' ∧ ∀ w ∈ W, w ≠ 0 → T (v + w) = D ∙ (v' + w) := by
  obtain ⟨v', hv', e, e'⟩ := hT.gauge_exists hLW hLp hfix hv hw₁ h₁
  refine ⟨v', hv', e', fun w hw hw0 ↦ ?_⟩
  by_cases hi : w ∈ D ∙ w₁
  · -- `w` lies on `D·w₁`: go through `w₂`
    have h₂0 : w₂ ≠ 0 := by rintro rfl; exact h₂ (Submodule.zero_mem _)
    have hi2 : w ∉ D ∙ w₂ := by
      intro h
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
      have ha : a ≠ 0 := by rintro rfl; exact hw0 (zero_smul _ _)
      exact h₂ ((Submodule.smul_mem_iff _ ha).1 hi)
    exact hT.gauge_change hLW hLp hfix hv hv' hw₂ h₂0 hw hi2
      (hT.gauge_change hLW hLp hfix hv hv' hw₁ h₁ hw₂ h₂ e)
  · exact hT.gauge_change hLW hLp hfix hv hv' hw₁ h₁ hw hi e

include hT hLW hLp hfix in
/-- **From a point map to a linear isometry.** Let `E = L ⊕ W`, `L = W′`, with two independent
vectors in `W`, and suppose every scalar is a value `B w w'` of nonzero `w, w' ∈ W`. A point map
that fixes the points of `W` is given on `L` by a linear isometry `U`, and
`T (v + w) = D·(U v + w)`. -/
theorem exists_isometry {w₁ w₂ : E} (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W) (h₁ : w₁ ≠ 0)
    (h₂ : w₂ ∉ D ∙ w₁)
    (hval : ∀ t : D, ∃ w ∈ W, ∃ w' ∈ W, w ≠ 0 ∧ w' ≠ 0 ∧ B w w' = t) :
    ∃ U : L →ₗ[D] L, (∀ v : L, T v = D ∙ (U v : E)) ∧
      (∀ v : L, ∀ w ∈ W, w ≠ 0 → T (v + w) = D ∙ ((U v : E) + w)) ∧
      ∀ u v : L, B (U u) (U v) = B u v := by
  choose U hUL hUp hU using fun v : L ↦ hT.gauge_all hLW hLp hfix hw₁ hw₂ h₁ h₂ v.property
  -- `U v` is determined by any single gauge vector
  have huniq : ∀ (v : L) (x w : E), x ∈ L → w ∈ W → w ≠ 0 → T (v + w) = D ∙ (x + w) →
      U v = x := fun v x w hx hw hw0 h ↦
    gauge_unique hLW (hUL v) hx hw hw0 ((hU v w hw hw0).symm.trans h)
  have h₂0 : w₂ ≠ 0 := by rintro rfl; exact h₂ (Submodule.zero_mem _)
  -- additive: compare with the independent vectors `w₁, w₂`
  have hadd : ∀ u v : L, U (u + v) = U u + U v := by
    intro u v
    have h12 : w₁ + w₂ ≠ 0 := by
      intro h
      apply h₂
      rw [eq_neg_of_add_eq_zero_right h]
      exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
    have hm : U (u + v) + (w₁ + w₂) ∈ D ∙ (U u + w₁) ⊔ D ∙ (U v + w₂) := by
      rw [← hU u w₁ hw₁ h₁, ← hU v w₂ hw₂ h₂0]
      refine hT.line (((u + v : L) : E) + (w₁ + w₂)) _ _ ?_
        (hU (u + v) _ (W.add_mem hw₁ hw₂) h12 ▸ Submodule.mem_span_singleton_self _)
      have : ((u + v : L) : E) + (w₁ + w₂) = (u + w₁) + (v + w₂) := by
        rw [Submodule.coe_add]; abel
      rw [this]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
        (Submodule.mem_span_singleton_self _)
    obtain ⟨a, b, hab⟩ := mem_two.1 hm
    obtain ⟨e1, e2⟩ := split_unique hLW (hUL (u + v))
      (L.add_mem (L.smul_mem a (hUL u)) (L.smul_mem b (hUL v)))
      (W.add_mem hw₁ hw₂) (W.add_mem (W.smul_mem a hw₁) (W.smul_mem b hw₂))
      (show U (u + v) + (w₁ + w₂) = (a • U u + b • U v) + (a • w₁ + b • w₂) by
        rw [hab, smul_add, smul_add]; abel)
    -- `w₁ + w₂ = a w₁ + b w₂`, so `a = b = 1`
    have e3 : (1 - b) • w₂ = (a - 1) • w₁ := by
      rw [sub_smul, sub_smul, one_smul, one_smul, sub_eq_sub_iff_add_eq_add, add_comm w₂, e2]
    have hb : 1 - b = 0 := by
      by_contra hb
      exact h₂ ((Submodule.smul_mem_iff _ hb).1
        (e3 ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    have ha : a - 1 = 0 := by
      rw [hb, zero_smul] at e3
      exact (smul_eq_zero.1 e3.symm).resolve_right h₁
    rw [e1, sub_eq_zero.1 ha, ← sub_eq_zero.1 hb, one_smul, one_smul]
  -- homogeneous: compare `w₁` with `c⁻¹ • w₁`
  have hsmul : ∀ (c : D) (v : L), U (c • v) = c • U v := by
    intro c v
    rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul, zero_smul]
      exact huniq 0 0 w₁ L.zero_mem hw₁ h₁ (by rw [Submodule.coe_zero, zero_add, hfix w₁ hw₁])
    · refine huniq _ _ w₁ (L.smul_mem c (hUL v)) hw₁ h₁ ?_
      have e : ∀ x : E, c • x + w₁ = c • (x + c⁻¹ • w₁) := fun x ↦ by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul]
      rw [Submodule.coe_smul, e, e, hT.smul_eq hc, hU v _ (W.smul_mem _ hw₁)
        (smul_ne_zero (inv_ne_zero hc) h₁), Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc)]
  -- `L ⊥ W`, in both orders
  have hperp : ∀ l ∈ L, ∀ w ∈ W, B l w = 0 ∧ B w l = 0 := by
    intro l hl w hw
    rw [hLp] at hl
    exact ⟨B.orth_symm.1 (hl w hw), hl w hw⟩
  refine ⟨⟨⟨fun v ↦ ⟨U v, hUL v⟩, fun u v ↦ Subtype.ext (hadd u v)⟩,
    fun c v ↦ Subtype.ext (hsmul c v)⟩, hUp, hU, fun u v ↦ ?_⟩
  change B (U u) (U v) = B u v
  -- isometry: `u + w ⊥ v + w'` with `B w w' = −B u v`
  obtain ⟨w, hw, w', hw', hw0, hw0', e⟩ := hval (-(B u v))
  have expand : ∀ x ∈ L, ∀ y ∈ L, B (x + w) (y + w') = B x y + B w w' := by
    intro x hx y hy
    rw [B.add_left, B.add_right, B.add_right, (hperp x hx w' hw').1, (hperp y hy w hw).2,
      add_zero, zero_add]
  have h0 : B (u + w) (v + w') = 0 := by
    rw [expand u u.property v v.property, e, add_neg_cancel]
  have h1 := hT.orth _ _ h0 (U u + w)
    (hU u w hw hw0 ▸ Submodule.mem_span_singleton_self _) (U v + w')
    (hU v w' hw' hw0' ▸ Submodule.mem_span_singleton_self _)
  rw [expand _ (hUL u) _ (hUL v), e] at h1
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h1)

end PointMap

/-- If `W ⊥ L`, `E = L + W`, the form is non-degenerate and `W` contains two independent
vectors, then every scalar is a value `B w w'` with nonzero `w, w' ∈ W`. -/
theorem all_values {B : HForm D E} (hN : B.NonDegenerate) {L W : Submodule D E}
    (hLp : L = B.perp W) (hsup : L ⊔ W = ⊤) {w₁ w₂ : E} (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W)
    (h₁ : w₁ ≠ 0) (h₂ : w₂ ∉ D ∙ w₁) (t : D) :
    ∃ w ∈ W, ∃ w' ∈ W, w ≠ 0 ∧ w' ≠ 0 ∧ B w w' = t := by
  -- some `y ∈ W` has `B y w₁ ≠ 0`
  have hy : ∃ y ∈ W, B y w₁ ≠ 0 := by
    by_contra! hcon
    apply h₁
    apply hN
    intro z
    obtain ⟨l, hl, w, hw, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : z ∈ L ⊔ W)
    rw [hLp] at hl
    rw [B.add_right, hl w₁ hw₁, B.orth_symm.1 (hcon w hw), add_zero]
  rcases eq_or_ne t 0 with rfl | ht
  · -- an orthogonal pair
    by_cases h11 : B w₁ w₁ = 0
    · exact ⟨w₁, hw₁, w₁, hw₁, h₁, h₁, h11⟩
    · refine ⟨w₂ - (B w₂ w₁ * (B w₁ w₁)⁻¹) • w₁, W.sub_mem hw₂ (W.smul_mem _ hw₁), w₁, hw₁,
        ?_, h₁, ?_⟩
      · intro h
        exact h₂ (sub_eq_zero.1 h ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      · rw [B.sub_left, B.smul_left, mul_assoc, inv_mul_cancel₀ h11, mul_one, sub_self]
  · obtain ⟨y, hyW, hy0⟩ := hy
    have hy1 : y ≠ 0 := by rintro rfl; exact hy0 (B.zero_left _)
    exact ⟨(t * (B y w₁)⁻¹) • y, W.smul_mem _ hyW, w₁, hw₁,
      smul_ne_zero (mul_ne_zero ht (inv_ne_zero hy0)) hy1, h₁,
      by rw [B.smul_left, mul_assoc, inv_mul_cancel₀ hy0, mul_one]⟩

end KreinLattice.HForm
