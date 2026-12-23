import KreinLattice.Form.HForm

/-!
# Closed plus finite-dimensional is closed

Holland (1995), §1, over a division ring with involution (so also over ℍ); the commutative
version is `Form.Finite`. Conventions of `HForm`: `B(a·x, y) = a·B(x, y)` and
`B(x, a·y) = B(x, y)·a*`.

The key step `sup_span_closed` adds one vector `v` to a closed `M`. If `v ⊥ M′` then
`v ∈ M′′ = M`. Otherwise pick `w ∈ M′` with `B(v, w) = 1`. For `y ∈ M′` the vector
`y − B(v, y)*·w` lies in `(M + D·v)′`, so any `z ∈ (M + D·v)′′` satisfies
`B(z, y) = B(z, w)·B(v, y)`; hence `z − B(z, w)·v ⊥ M′`, i.e. `z − B(z, w)·v ∈ M`.
-/

namespace KreinLattice.HForm

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable (B : HForm D E)

/-- If `y ∈ M′` and `B(v, y) = 0`, then `y ∈ (M + D·v)′`. -/
theorem mem_perp_sup_span {M : Submodule D E} {v y : E} (hy : y ∈ B.perp M) (hv : B v y = 0) :
    y ∈ B.perp (M ⊔ D ∙ v) := by
  intro n hn
  obtain ⟨m, hm, s, hs, rfl⟩ := Submodule.mem_sup.mp hn
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hs
  rw [B.add_left, B.smul_left, hy m hm, hv, mul_zero, add_zero]

/-- If `M` is closed, so is `M + D·v`. -/
theorem sup_span_closed {M : Submodule D E} (hM : B.perp (B.perp M) = M) (v : E) :
    B.perp (B.perp (M ⊔ D ∙ v)) = M ⊔ D ∙ v := by
  apply le_antisymm _ (B.le_perp_perp _)
  intro z hz
  by_cases h : ∀ y ∈ B.perp M, B v y = 0
  · -- Case 1: `v ⊥ M′`, so `v ∈ M′′ = M` and `M + D·v = M`.
    have hvM : v ∈ M := by
      rw [← hM]
      exact fun y hy ↦ (B.orth_symm).mp (h y hy)
    rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem v M).mpr hvM)] at hz ⊢
    rwa [hM] at hz
  · -- Case 2: some `w₀ ∈ M′` has `B(v, w₀) ≠ 0`; rescale to `w` with `B(v, w) = 1`.
    push Not at h
    obtain ⟨w0, hw0, hvw0⟩ := h
    set w := star (B v w0)⁻¹ • w0 with hw_def
    have hw : w ∈ B.perp M := Submodule.smul_mem _ _ hw0
    have hvw : B v w = 1 := by
      rw [hw_def, B.smul_right, star_star, mul_inv_cancel₀ hvw0]
    set c := B z w
    have hrest : z - c • v ∈ M := by
      rw [← hM]
      intro y hy
      apply (B.orth_symm).mp
      -- `y − B(v, y)*·w ∈ (M + D·v)′` ...
      have hy' : y - star (B v y) • w ∈ B.perp (M ⊔ D ∙ v) := by
        apply B.mem_perp_sup_span
        · exact Submodule.sub_mem _ hy (Submodule.smul_mem _ _ hw)
        · rw [sub_eq_add_neg, ← neg_smul, B.add_right, B.smul_right, hvw, star_neg,
            star_star, one_mul, add_neg_cancel]
      -- ... so `B(z, y) = B(z, w)·B(v, y)`, i.e. `B(z − c·v, y) = 0`.
      have hzy : B z (y - star (B v y) • w) = 0 := (B.orth_symm).mp (hz _ hy')
      rw [sub_eq_add_neg, ← neg_smul, B.add_right, B.smul_right, star_neg, star_star,
        mul_neg] at hzy
      rwa [sub_eq_add_neg, ← neg_smul, B.add_left, B.smul_left, neg_mul]
    -- `z = (z − c·v) + c·v ∈ M + D·v`.
    rw [show z = (z - c • v) + c • v by abel]
    exact Submodule.add_mem_sup hrest
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

/-- Closed plus finite-dimensional is closed: induction on the generators of `F`, using
`sup_span_closed`. -/
theorem sup_finite_closed {M : Submodule D E} (hM : B.perp (B.perp M) = M)
    {F : Submodule D E} (hF : F.FG) : B.perp (B.perp (M ⊔ F)) = M ⊔ F := by
  revert M
  refine Submodule.fg_induction
    (motive := fun F _ ↦ ∀ {M : Submodule D E}, B.perp (B.perp M) = M →
      B.perp (B.perp (M ⊔ F)) = M ⊔ F) ?_ ?_ F hF
  · intro v M hM
    exact B.sup_span_closed hM v
  · intro F₁ F₂ _ _ h₁ h₂ M hM
    rw [← sup_assoc]
    exact h₂ (h₁ hM)

/-- For a non-degenerate form every finite-dimensional subspace is closed (take `M = {0}`). -/
theorem finite_closed (hN : B.NonDegenerate) {F : Submodule D E} (hF : F.FG) :
    B.perp (B.perp F) = F := by
  simpa using B.sup_finite_closed (B.bot_closed hN) hF

end KreinLattice.HForm
