import Mathlib

/-!
# Amemiya–Araki, part 1: the shift lemma

This series of files proves that an orthomodular inner product space `S` over `ℝ` or `ℂ` is
complete (I. Amemiya and H. Araki, Publ. RIMS 2 (1966) 423–427). This discharges the hypotheses
`AmemiyaAraki` and `SolerComplete`.

Prestel (1995, §2, step 3) refers to Maeda–Maeda (Theorem 34.9) and sketches a proof in the
completion `Ŝ`, but does not carry out the continuity argument. We follow a different route:

1. **Shift lemma** (this file). If `u` and `v` are orthonormal in `S` and mutually orthogonal,
   and `Σ ηₖ uₖ` (in `Ŝ`) lies in `S`, then so does `Σ ηₖ vₖ`.
2. **Rotation lemma** (`Rotate`): every `y ∈ S` is `Σ ηₖ uₖ` for an orthonormal sequence `u`
   in `S`, with prescribed coefficients satisfying `Σ |ηₖ|² = ‖y‖²`.
3. **Gram–Schmidt** (`Gram`): a vector `x ∈ Ŝ \ S` is `Σ ξₖ vₖ` with `v` orthonormal in `S`.
4. **Conclusion** (`Complete`): take `u`, `y` for `ηₖ = ξₖ`; the shift lemma gives `x ∈ S`.

Proof of the shift lemma: `pₖ = uₖ + vₖ` and `qₖ = uₖ − vₖ` are orthogonal. Let
`A = {q}ᗮ` in `S`; orthomodularity splits `y = y₁ + y₂` with `y₁ ∈ A`, `y₂ ∈ Aᗮ`. In `Ŝ`,
`y + X = Σ ηₖ pₖ` (where `X = Σ ηₖ vₖ`) with all `pₖ ∈ A`, and `y − X = Σ ηₖ qₖ` is orthogonal
to `A`. Then `w = 2y₁ − (y + X) = (y − X) − 2y₂` is orthogonal to itself, so `w = 0` and
`X = 2y₁ − y ∈ S`.
-/

namespace KreinLattice.Amemiya

open UniformSpace (Completion)
open UniformSpace.Completion

variable {𝕜 S : Type*} [RCLike 𝕜] [NormedAddCommGroup S] [InnerProductSpace 𝕜 S]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

variable (𝕜 S) in
/-- An inner product space is **orthomodular** (Prestel 2.1) if every closed subspace `X`
(`Xᗮᗮ = X`) satisfies `X ⊔ Xᗮ = ⊤`. -/
def OMSpace : Prop := ∀ X : Submodule 𝕜 S, Xᗮᗮ = X → X ⊔ Xᗮ = ⊤

/-- In an orthomodular space every `y` splits as `y₁ + y₂` with `y₁ ∈ Tᗮ` and `y₂ ∈ Tᗮᗮ`,
since `Tᗮ` is closed. -/
theorem split_om (hOM : OMSpace 𝕜 S) (T : Submodule 𝕜 S) (y : S) :
    ∃ y1 ∈ Tᗮ, ∃ y2 ∈ Tᗮᗮ, y = y1 + y2 := by
  have hy : y ∈ Tᗮ ⊔ Tᗮᗮ := by
    rw [hOM Tᗮ (Submodule.triorthogonal_eq_orthogonal (K := T))]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hy
  exact ⟨a, ha, b, hb, hab.symm⟩

/-- A vector orthogonal to every `f j` is orthogonal to the span of `f`. -/
theorem mem_perp_span_seq {f : ℕ → S} {w : S} (h : ∀ j, ⟪f j, w⟫ = 0) :
    w ∈ (Submodule.span 𝕜 (Set.range f))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h j
  | zero => exact inner_zero_left w
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- **Shift lemma, core.** As `shift`, but with the subspace `A` and the splitting
`y = y₁ + y₂` given: all `uₖ + vₖ` lie in `A`, all `uₖ − vₖ` are orthogonal to `A`, `y₁ ∈ A`
and `y₂ ⊥ A`. (Over `ℍ`, `A` is the `ℍ`-complement and orthomodularity gives the splitting.) -/
theorem shift_alg {u v : ℕ → S} (hv : Orthonormal 𝕜 v) {η : ℕ → 𝕜}
    (hη : Summable fun k ↦ ‖η k‖ ^ 2) {y : S}
    (hy : HasSum (fun k ↦ η k • (u k : Completion S)) (y : Completion S))
    (A : Submodule 𝕜 S) (hpA : ∀ k, u k + v k ∈ A) (hqA : ∀ m ∈ A, ∀ k, ⟪m, u k - v k⟫ = 0)
    {y1 y2 : S} (hy1 : y1 ∈ A) (hy2 : ∀ m ∈ A, ⟪m, y2⟫ = 0) (hyy : y = y1 + y2) :
    ∃ z : S, HasSum (fun k ↦ η k • (v k : Completion S)) (z : Completion S) := by
  -- `X = Σ ηₖ vₖ` exists in the completion
  have hv' : Orthonormal 𝕜 (fun k ↦ (v k : Completion S)) := by
    have := hv.comp_linearIsometry (toComplₗᵢ (𝕜 := 𝕜) (E := S))
    simpa [Function.comp_def, coe_toComplₗᵢ] using this
  have hsum : Summable fun k ↦ η k • (v k : Completion S) := by
    have := (hv'.orthogonalFamily.summable_iff_norm_sq_summable η).2 hη
    simpa using this
  obtain ⟨X, hX⟩ := hsum
  -- in `Ŝ`: `y + X = Σ ηₖ (uₖ + vₖ)` and `y − X = Σ ηₖ (uₖ − vₖ)`
  have ha2 : HasSum (fun k ↦ η k • ((u k + v k : S) : Completion S))
      ((y : Completion S) + X) := by
    convert hy.add hX using 1
    funext k
    rw [coe_add, smul_add]
  have hb2 : HasSum (fun k ↦ η k • ((u k - v k : S) : Completion S))
      ((y : Completion S) - X) := by
    convert hy.sub hX using 1
    funext k
    rw [coe_sub, smul_sub]
  -- `w = 2y₁ − (y + X) = (y − X) − 2y₂`
  obtain ⟨w, hw⟩ : ∃ w : Completion S,
      w = ((y1 + y1 : S) : Completion S) - ((y : Completion S) + X) := ⟨_, rfl⟩
  have hw' : w = ((y : Completion S) - X) - ((y2 + y2 : S) : Completion S) := by
    rw [hw, hyy, coe_add, coe_add, coe_add]
    abel
  -- `w` is orthogonal to the image of `A`
  have hperp : ∀ m ∈ A, ⟪(m : Completion S), w⟫ = 0 := fun m hm ↦ by
    have h0 : ⟪(m : Completion S), (y : Completion S) - X⟫ = 0 := by
      have hs := (innerSL 𝕜 (m : Completion S)).hasSum hb2
      simp only [innerSL_apply_apply, inner_smul_right, inner_coe, hqA m hm, mul_zero] at hs
      exact hs.unique hasSum_zero
    rw [hw', inner_sub_right, h0, inner_coe, inner_add_right, hy2 m hm, add_zero, sub_zero]
  -- hence `w ⊥ w`
  have hww : ⟪w, w⟫ = 0 := by
    have h1 : ⟪w, (y : Completion S) + X⟫ = 0 := by
      have hs := (innerSL 𝕜 w).hasSum ha2
      simp only [innerSL_apply_apply, inner_smul_right,
        inner_eq_zero_symm.1 (hperp _ (hpA _)), mul_zero] at hs
      exact hs.unique hasSum_zero
    have h2 : ⟪((y1 + y1 : S) : Completion S), w⟫ = 0 := hperp _ (A.add_mem hy1 hy1)
    nth_rewrite 1 [hw]
    rw [inner_sub_left, h2, inner_eq_zero_symm.1 h1, sub_zero]
  have hw0 : w = 0 := inner_self_eq_zero.1 hww
  -- `X = 2y₁ − y`
  have hX' : ((y1 + y1 : S) : Completion S) = (y : Completion S) + X := by
    rw [hw] at hw0; exact sub_eq_zero.1 hw0
  refine ⟨y1 + y1 - y, ?_⟩
  rw [coe_sub, hX', add_sub_cancel_left]
  exact hX

/-- **Shift lemma.** Let `u`, `v` be orthonormal and mutually orthogonal, and `Σ |ηₖ|² < ∞`.
If `Σ ηₖ uₖ` (in the completion) is a vector `y` of `S`, then so is `Σ ηₖ vₖ`. -/
theorem shift (hOM : OMSpace 𝕜 S) {u v : ℕ → S} (hu : Orthonormal 𝕜 u)
    (hv : Orthonormal 𝕜 v) (huv : ∀ i j, ⟪u i, v j⟫ = 0) {η : ℕ → 𝕜}
    (hη : Summable fun k ↦ ‖η k‖ ^ 2) {y : S}
    (hy : HasSum (fun k ↦ η k • (u k : Completion S)) (y : Completion S)) :
    ∃ z : S, HasSum (fun k ↦ η k • (v k : Completion S)) (z : Completion S) := by
  -- `pₖ = uₖ + vₖ` and `qₖ = uₖ − vₖ` are orthogonal
  have hqp : ∀ j k, ⟪u j - v j, u k + v k⟫ = 0 := fun j k ↦ by
    simp only [inner_sub_left, inner_add_right, huv, inner_eq_zero_symm.1 (huv k j),
      orthonormal_iff_ite.1 hu, orthonormal_iff_ite.1 hv]
    ring
  -- `A = {q}ᗮ` contains all `pₖ`
  set A := (Submodule.span 𝕜 (Set.range fun k ↦ u k - v k))ᗮ
  have hpA : ∀ k, u k + v k ∈ A := fun k ↦ mem_perp_span_seq fun j ↦ hqp j k
  have hqA : ∀ m ∈ A, ∀ k, ⟪m, u k - v k⟫ = 0 := fun m hm k ↦
    inner_eq_zero_symm.1
      ((Submodule.mem_orthogonal _ _).1 hm _ (Submodule.subset_span ⟨k, rfl⟩))
  -- orthomodularity: `y = y₁ + y₂` with `y₁ ∈ A`, `y₂ ∈ Aᗮ`
  obtain ⟨y1, hy1, y2, hy2, hyy⟩ :=
    split_om hOM (Submodule.span 𝕜 (Set.range fun k ↦ u k - v k)) y
  exact shift_alg hv hη hy A hpA hqA hy1 (fun m hm ↦ (Submodule.mem_orthogonal _ _).1 hy2 m hm)
    hyy

end KreinLattice.Amemiya
