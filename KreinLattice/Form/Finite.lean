import KreinLattice.Form.Basic

/-!
# Closed plus finite-dimensional is closed

If `M` is closed (`M′′ = M`) and `F` is finitely generated, then `M ⊔ F` is closed
(Holland 1995, §1). This is used for the covering law and for Step 1.

For `F = K ∙ v`: if `v` is orthogonal to all of `M′`, then `v ∈ M′′ = M`. Otherwise pick
`w ∈ M′` with `B v w = 1`; every `y ∈ M′` splits as `(y - (B v y) • w) + (B v y) • w` with the
first part in `(M ⊔ K ∙ v)′`. So a vector `z ∈ (M ⊔ K ∙ v)′′` minus a suitable multiple of `v`
is orthogonal to `M′` and lies in `M`. Finding that multiple `c` with `I c = B z w` requires
`I` to be surjective (automatic for an involution).
-/

namespace KreinLattice.Form

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {I : K →+* K}
variable {B : E →ₛₗ[I] E →ₗ[K] K}

/-- If `y ∈ M′` and `B v y = 0`, then `y ∈ (M ⊔ K ∙ v)′`. -/
theorem mem_perp_sup_span {M : Submodule K E} {v y : E}
    (hy : y ∈ perp B M) (hv : B v y = 0) : y ∈ perp B (M ⊔ K ∙ v) := by
  rw [Submodule.mem_orthogonalBilin]
  intro n hn
  obtain ⟨m, hm, s, hs, rfl⟩ := Submodule.mem_sup.mp hn
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hs
  change B (m + a • v) y = 0
  simp [(Submodule.mem_orthogonalBilin.mp hy) m hm, hv]

/-- If `M` is closed, then so is `M ⊔ K ∙ v` (Holland 1995, §1). -/
theorem sup_span_closed (hR : B.IsRefl) (hI : Function.Surjective I)
    {M : Submodule K E} (hM : perp B (perp B M) = M) (v : E) :
    perp B (perp B (M ⊔ K ∙ v)) = M ⊔ K ∙ v := by
  apply le_antisymm _ (le_perp_perp hR _)
  intro z hz
  by_cases h : ∀ y ∈ perp B M, B v y = 0
  · -- `v ⊥ M′`, so `v ∈ M′′ = M`.
    have hvM : v ∈ M := by
      rw [← hM, Submodule.mem_orthogonalBilin]
      intro y hy
      exact hR _ _ (h y hy)
    rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem v M).mpr hvM)] at hz ⊢
    rwa [hM] at hz
  · -- Some `w0 ∈ M′` has `B v w0 ≠ 0`; rescale it to `w` with `B v w = 1`.
    push Not at h
    obtain ⟨w0, hw0, hvw0⟩ := h
    set w := (B v w0)⁻¹ • w0 with hw_def
    have hw : w ∈ perp B M := Submodule.smul_mem _ _ hw0
    have hvw : B v w = 1 := by
      rw [hw_def, LinearMap.map_smul, smul_eq_mul, inv_mul_cancel₀ hvw0]
    -- Choose `c` with `I c = B z w`; then `z - c • v ∈ M′′ = M`.
    obtain ⟨c, hc⟩ := hI (B z w)
    have hrest : z - c • v ∈ M := by
      rw [← hM, Submodule.mem_orthogonalBilin]
      intro y hy
      apply hR
      -- `y - (B v y) • w ∈ (M ⊔ K ∙ v)′`, so `B z y = (B v y) * B z w`.
      have hy' : y - (B v y) • w ∈ perp B (M ⊔ K ∙ v) := by
        apply mem_perp_sup_span
        · exact Submodule.sub_mem _ hy (Submodule.smul_mem _ _ hw)
        · simp [hvw]
      have hzy : B z (y - (B v y) • w) = 0 :=
        hR _ _ ((Submodule.mem_orthogonalBilin.mp hz) _ hy')
      simp only [map_sub, LinearMap.map_smul, smul_eq_mul] at hzy
      change B (z - c • v) y = 0
      simp only [map_sub, LinearMap.map_smulₛₗ, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hc]
      linear_combination hzy
    rw [show z = (z - c • v) + c • v by abel]
    exact Submodule.add_mem_sup hrest
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

/-- **Closed plus finite-dimensional is closed** (Holland 1995, §1): if `M` is closed and `F`
is finitely generated, then `M ⊔ F` is closed. Induction on the generators of `F`. -/
theorem sup_finite_closed (hR : B.IsRefl) (hI : Function.Surjective I)
    {M : Submodule K E} (hM : perp B (perp B M) = M)
    {F : Submodule K E} (hF : F.FG) :
    perp B (perp B (M ⊔ F)) = M ⊔ F := by
  revert M
  refine Submodule.fg_induction
    (motive := fun F _ ↦ ∀ {M : Submodule K E}, perp B (perp B M) = M →
      perp B (perp B (M ⊔ F)) = M ⊔ F) ?_ ?_ F hF
  · exact fun v M hM ↦ sup_span_closed hR hI hM v
  · -- `M ⊔ (F₁ ⊔ F₂) = (M ⊔ F₁) ⊔ F₂`
    intro F₁ F₂ _ _ h₁ h₂ M hM
    rw [← sup_assoc]
    exact h₂ (h₁ hM)

/-- For a non-degenerate form every finite-dimensional subspace is closed (take `M = ⊥`). -/
theorem finite_closed (hR : B.IsRefl) (hI : Function.Surjective I)
    (hN : LinearMap.ker B = ⊥) {F : Submodule K E} (hF : F.FG) :
    perp B (perp B F) = F := by
  have h0 : perp B (perp B (⊥ : Submodule K E)) = ⊥ := by
    unfold perp
    rw [Submodule.orthogonalBilin_bot, Submodule.orthogonalBilin_top_eq_ker]
    exact hR.ker_flip_eq_bot hN
  simpa using sup_finite_closed hR hI h0 hF

end KreinLattice.Form
