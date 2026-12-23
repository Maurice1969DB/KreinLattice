import KreinLattice.Holland.Polarity

/-!
# Holland 3.6: functionals

A *functional* is a linear map `f : E →ₗ[D] D`. A hyperplane is exactly the kernel of a
nonzero functional, so the polarity assigns to each point `D·w` a functional with kernel
`pol (D·w)`. This is the first step of the proof of Holland's Theorem 3.6 (Bull. AMS 32
(1995)); the next steps are an additive choice of these functionals (`Holland/Addition`,
`Holland/Semilinear`), the anti-automorphism `θ` and the reflexive form `B₀`
(`Holland/Reflexive`) and the Birkhoff–von Neumann rescaling (`Holland/Birkhoff`).

* `hyperplane_ker`: a hyperplane `M` is `ker f` with `f v = 1` for a chosen `v ∉ M`;
* `ker_le`: `ker g ⊆ ker h → h = g·c`;
* `ker_two`: `ker f ∩ ker g ⊆ ker h → h = f·a + g·b`;
* for a point system: `g_meet`, `le_g_hull`, `hull_sup`, `pol_sup`
  (`pol (L ⊔ M) = pol L ⊓ pol M`);
* `functional`: for each point `D·w` a functional with kernel `pol (D·w)`.
-/

namespace KreinLattice

open RelLattice

universe w

namespace HForm

variable {D E : Type*} [DivisionRing D] [AddCommGroup E] [Module D E]

/-! ### Functionals and their kernels -/

/-- A hyperplane is the kernel of a functional: for `v ∉ M` there is `f` with `ker f = M` and
`f v = 1`, namely the coefficient of `v` in the decomposition `E = D·v ⊕ M`. -/
theorem hyperplane_ker {M : Submodule D E} (hM : IsHyperplane M) {v : E} (hv : v ∉ M) :
    ∃ f : E →ₗ[D] D, LinearMap.ker f = M ∧ f v = 1 := by
  have hv0 : v ≠ 0 := by rintro rfl; exact hv M.zero_mem
  -- `a ↦ a • v` is injective
  have hinj : Function.Injective (LinearMap.toSpanSingleton D E v) := by
    intro a b h
    simp only [LinearMap.toSpanSingleton_apply] at h
    exact smul_left_injective D hv0 h
  -- `D·v` and `M` are complementary
  have hc : IsCompl (LinearMap.range (LinearMap.toSpanSingleton D E v)) M := by
    rw [LinearMap.range_toSpanSingleton]
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hxM
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      by_contra h
      have ha : a ≠ 0 := by rintro rfl; exact h (zero_smul _ _)
      apply hv
      have := M.smul_mem a⁻¹ hxM
      rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
    · rw [codisjoint_iff, sup_comm, hM.2 v hv]
  refine ⟨LinearMap.linearProjOfIsCompl M _ hinj hc,
    LinearMap.ker_linearProjOfIsCompl _ _ _ _, ?_⟩
  simpa using LinearMap.linearProjOfIsCompl_apply_left M _ hinj hc 1

/-- If `ker g ⊆ ker h`, then `h x = g x * c` for some `c`: choose `v` with `g v ≠ 0` and
`c = (g v)⁻¹ * h v`; then `x − (g x (g v)⁻¹) • v ∈ ker g ⊆ ker h`. -/
theorem ker_le (g h : E →ₗ[D] D) (hk : LinearMap.ker g ≤ LinearMap.ker h) :
    ∃ c : D, ∀ x, h x = g x * c := by
  by_cases hg : ∀ x, g x = 0
  · -- `g = 0`, so `h = 0`
    exact ⟨0, fun x ↦ by rw [mul_zero]; exact hk (hg x)⟩
  push Not at hg
  obtain ⟨v, hv⟩ := hg
  refine ⟨(g v)⁻¹ * h v, fun x ↦ ?_⟩
  -- `x − (g x (g v)⁻¹) • v ∈ ker g`
  have hy : x - (g x * (g v)⁻¹) • v ∈ LinearMap.ker g := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc,
      inv_mul_cancel₀ hv, mul_one, sub_self]
  have h0 := hk hy
  rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
  rw [h0, mul_assoc]

/-- If `ker f ∩ ker g ⊆ ker h`, then `h = f·a + g·b`. Choose `v` with `f v ≠ 0` (otherwise
use `ker_le`) and remove the `f`-part: `g₁ x = g x − f x (f v)⁻¹ g v`, similarly `h₁`. Then
`ker g₁ ⊆ ker h₁`, so `h₁ = g₁·b` by `ker_le`. -/
theorem ker_two (f g h : E →ₗ[D] D)
    (hk : LinearMap.ker f ⊓ LinearMap.ker g ≤ LinearMap.ker h) :
    ∃ a b : D, ∀ x, h x = f x * a + g x * b := by
  by_cases hf : ∀ x, f x = 0
  · -- `f = 0`, so `ker g ⊆ ker h`
    have hk' : LinearMap.ker g ≤ LinearMap.ker h := fun x hx ↦
      hk ⟨LinearMap.mem_ker.2 (hf x), hx⟩
    obtain ⟨b, hb⟩ := ker_le g h hk'
    exact ⟨0, b, fun x ↦ by rw [hb, hf x, zero_mul, zero_add]⟩
  push Not at hf
  obtain ⟨v, hv⟩ := hf
  -- remove the `f`-parts
  let g₁ : E →ₗ[D] D := g - (LinearMap.toSpanSingleton D D ((f v)⁻¹ * g v)) ∘ₗ f
  let h₁ : E →ₗ[D] D := h - (LinearMap.toSpanSingleton D D ((f v)⁻¹ * h v)) ∘ₗ f
  have hg₁ : ∀ x, g₁ x = g x - f x * ((f v)⁻¹ * g v) := fun x ↦ by
    simp [g₁, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hh₁ : ∀ x, h₁ x = h x - f x * ((f v)⁻¹ * h v) := fun x ↦ by
    simp [h₁, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  -- the projection `x − (f x (f v)⁻¹) • v` lies in `ker f`
  have hproj : ∀ x, f (x - (f x * (f v)⁻¹) • v) = 0 := fun x ↦ by
    rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one, sub_self]
  have hgp : ∀ x, g (x - (f x * (f v)⁻¹) • v) = g₁ x := fun x ↦ by
    rw [hg₁, map_sub, map_smul, smul_eq_mul, mul_assoc]
  have hhp : ∀ x, h (x - (f x * (f v)⁻¹) • v) = h₁ x := fun x ↦ by
    rw [hh₁, map_sub, map_smul, smul_eq_mul, mul_assoc]
  have hk₁ : LinearMap.ker g₁ ≤ LinearMap.ker h₁ := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← hhp]
    exact hk ⟨LinearMap.mem_ker.2 (hproj x), LinearMap.mem_ker.2 (by rw [hgp]; exact hx)⟩
  obtain ⟨b, hb⟩ := ker_le g₁ h₁ hk₁
  refine ⟨(f v)⁻¹ * h v - (f v)⁻¹ * g v * b, b, fun x ↦ ?_⟩
  have e := hb x
  rw [hg₁, hh₁, sub_eq_iff_eq_add] at e
  rw [e, sub_mul, mul_sub, mul_assoc (f x) ((f v)⁻¹ * g v) b]
  abel

namespace PointSystem

variable {α : Type w} [RelLattice α] (G : PointSystem α D E)

/-- `g` is monotone. -/
theorem g_mono {x y : α} (h : x ≼ y) : G.g x ≤ G.g y := (G.rle_iff x y).1 h

/-- `g (x ⋏ y) = g x ⊓ g y`: a vector `w ≠ 0` in both gives an atom below `x` and `y`. -/
theorem g_meet (x y : α) : G.g (x ⋏ y) = G.g x ⊓ G.g y := by
  apply le_antisymm (le_inf (G.g_mono (meet_rle_left x y)) (G.g_mono (meet_rle_right x y)))
  intro w ⟨hwx, hwy⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · exact Submodule.zero_mem _
  obtain ⟨c, _, e⟩ := G.all w hw0
  have hcx : c ≼ x := (G.rle_iff c x).2 (by rw [e, Submodule.span_singleton_le_iff_mem]; exact hwx)
  have hcy : c ≼ y := (G.rle_iff c y).2 (by rw [e, Submodule.span_singleton_le_iff_mem]; exact hwy)
  have h := G.g_mono (rle_meet _ _ _ hcx hcy)
  rwa [e, Submodule.span_singleton_le_iff_mem] at h

/-- `L ≤ g (hull L)`: every vector of `L` lies in a point below `hull L`. -/
theorem le_g_hull (L : Submodule D E) : L ≤ G.g (G.hull L) := by
  intro w hw
  rcases eq_or_ne w 0 with rfl | hw0
  · exact Submodule.zero_mem _
  obtain ⟨c, hc, e⟩ := G.all w hw0
  have h1 : G.g c ≤ L := by rw [e, Submodule.span_singleton_le_iff_mem]; exact hw
  have h2 := G.g_mono (G.hull_ub hc h1)
  rwa [e, Submodule.span_singleton_le_iff_mem] at h2

/-- `hull` is monotone. -/
theorem hull_mono {L M : Submodule D E} (h : L ≤ M) : G.hull L ≼ G.hull M :=
  G.hull_lub fun _ hc hcL ↦ G.hull_ub hc (le_trans hcL h)

/-- The hull of a sum is the join of the hulls. -/
theorem hull_sup (L M : Submodule D E) : G.hull (L ⊔ M) = G.hull L ⋎ G.hull M := by
  apply rle_antisymm
  · apply G.hull_lub
    intro c _ hc
    apply (G.rle_iff _ _).2
    calc G.g c ≤ L ⊔ M := hc
      _ ≤ G.g (G.hull L) ⊔ G.g (G.hull M) := sup_le_sup (G.le_g_hull L) (G.le_g_hull M)
      _ ≤ G.g (G.hull L ⋎ G.hull M) :=
          sup_le (G.g_mono (rle_join_left _ _)) (G.g_mono (rle_join_right _ _))
  · exact join_rle _ _ _ (G.hull_mono le_sup_left) (G.hull_mono le_sup_right)

/-- The polar of a sum is the intersection of the polars. -/
theorem pol_sup (L M : Submodule D E) : G.pol (L ⊔ M) = G.pol L ⊓ G.pol M := by
  rw [pol, pol, pol, G.hull_sup, compl_join, G.g_meet]

/-- For `w ≠ 0` there is a functional `f` with `ker f = pol (D·w)` and `f v = 1` for some `v`,
since `pol (D·w)` is a hyperplane. -/
theorem functional [AC α] (hjoin : ∀ x d : α, IsLatAtom d → G.g (x ⋎ d) = G.g x ⊔ G.g d)
    {w : E} (hw : w ≠ 0) :
    ∃ f : E →ₗ[D] D, LinearMap.ker f = G.pol (D ∙ w) ∧ ∃ v, f v = 1 := by
  have hH := G.pol_span_isHyperplane hjoin hw
  obtain ⟨v, -, hv⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.2 hH.1)
  obtain ⟨f, hf, hfv⟩ := hyperplane_ker hH hv
  exact ⟨f, hf, v, hfv⟩

end PointSystem

end HForm

end KreinLattice
