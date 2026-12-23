import KreinLattice.Form.Standard
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Definite subspaces as inner product spaces; `P` and `P′` are complete

A subspace `Q` that is definite with sign `σ = ±1` becomes a Mathlib inner product space
`HilbertPart B Q σ hH hd` with `⟪x, y⟫ = σ B(x, y)`. With it:

* `complete_of_completeSpace`, `complete_of_complete`: `Complete B Q σ` is Mathlib's
  `CompleteSpace`;
* `complete_finite`: a finite-dimensional `Q` is complete;
* `soler_seq_infinite`: if `Q` is infinite-dimensional, Gram–Schmidt gives an orthogonal
  sequence with `B(eₙ, eₙ) = σ`, a Solèr sequence;
* `complete_of_soler`, `step5_complete`: given Solèr's theorem (`SolerComplete`), `P` and `P′`
  are definite and complete (the proof of Theorem 5.1 of the paper: "Gram–Schmidt plus Solèr").

Over `ℝ` or `ℂ` the Solèr sequence from K3 is not needed here; it only determines the field.
`SolerComplete` is proved in `KreinLattice.Amemiya.Bridge` (`Form.soler_complete`).

Solèr's theorem (Solèr 1995; Holland 1995, Theorem 1.3 and the remark after it): an
orthomodular space with an infinite orthogonal sequence of vectors of equal length is, for the
form or its negative, a Hilbert space over `ℝ`, `ℂ` or `ℍ`.
-/

namespace KreinLattice.Form

section Field

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {I : K →+* K}
variable {B : E →ₛₗ[I] E →ₗ[K] K}

variable (B) in
/-- A **Solèr sequence** in `Q`: nonzero, pairwise orthogonal vectors `eₙ ∈ Q` of equal length
`B(eₙ, eₙ) = B(e₀, e₀)`. -/
def SolerSeqVec (Q : Submodule K E) (e : ℕ → E) : Prop :=
  (∀ n, e n ∈ Q ∧ e n ≠ 0) ∧ (∀ i j, i ≠ j → B (e i) (e j) = 0) ∧
    ∀ n, B (e n) (e n) = B (e 0) (e 0)

variable (B) in
/-- `Q` is **orthomodular**: every `♯`-closed `X ≤ Q` (`X^♯♯ = X`, `X^♯ = Q ⊓ X′`) has a
complement `X + X^♯ = Q` (the hypothesis of `AmemiyaAraki`). -/
def OrthomodularIn (Q : Submodule K E) : Prop :=
  ∀ X ≤ Q, Q ⊓ perp B (Q ⊓ perp B X) = X → X ⊔ (Q ⊓ perp B X) = Q

end Field

section Complete

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable {B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜}

variable (B) in
/-- **Solèr's theorem, completeness part**, as a statement: over `ℝ` or `ℂ`, a definite (sign
`σ`) orthomodular `Q` with a Solèr sequence is complete for `σ • B`. Over `ℝ` and `ℂ` this also
follows from `AmemiyaAraki`, without the sequence; Solèr's real content is the field
(`HForm.SolerField`). -/
def SolerComplete : Prop :=
  ∀ (Q : Submodule 𝕜 E) (σ : ℝ), (σ = 1 ∨ σ = -1) → DefiniteWith B Q σ →
    OrthomodularIn B Q → (∃ e, SolerSeqVec B Q e) → Complete B Q σ

end Complete

/-! ### The inner product space of a definite subspace -/

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable {B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜}

open RCLike

variable (B) in
/-- A copy of `Q` carrying the data (`B` hermitian, `Q` definite with sign `σ`) needed to put
the inner product `σ B` on it. -/
@[nolint unusedArguments]
def HilbertPart (Q : Submodule 𝕜 E) (σ : ℝ) (_hH : B.IsSymm) (_hd : DefiniteWith B Q σ) :
    Type _ := Q

namespace HilbertPart

variable {Q : Submodule 𝕜 E} {σ : ℝ} {hH : B.IsSymm} {hd : DefiniteWith B Q σ}

instance : AddCommGroup (HilbertPart B Q σ hH hd) := inferInstanceAs (AddCommGroup Q)
instance : Module 𝕜 (HilbertPart B Q σ hH hd) := inferInstanceAs (Module 𝕜 Q)

/-- The underlying vector in `E`. -/
def vec (x : HilbertPart B Q σ hH hd) : E := (show Q from x).val

/-- An element of `Q` as an element of `HilbertPart`. -/
def ofV (x : Q) : HilbertPart B Q σ hH hd := x

/-- The underlying vector lies in `Q`. -/
theorem vec_mem (x : HilbertPart B Q σ hH hd) : x.vec ∈ Q := (show Q from x).property

@[simp] theorem vec_add (x y : HilbertPart B Q σ hH hd) : (x + y).vec = x.vec + y.vec := rfl
@[simp] theorem vec_sub (x y : HilbertPart B Q σ hH hd) : (x - y).vec = x.vec - y.vec := rfl
@[simp] theorem vec_smul (r : 𝕜) (x : HilbertPart B Q σ hH hd) :
    (r • x).vec = r • x.vec := rfl
@[simp] theorem vec_of (x : Q) : (ofV x : HilbertPart B Q σ hH hd).vec = x := rfl

theorem vec_eq_zero {x : HilbertPart B Q σ hH hd} : x.vec = 0 ↔ x = 0 :=
  Submodule.coe_eq_zero (x := (show Q from x))

/-- The inner product `⟪x, y⟫ = σ B(x, y)`. -/
instance core : InnerProductSpace.Core 𝕜 (HilbertPart B Q σ hH hd) where
  inner x y := (σ : 𝕜) * B x.vec y.vec
  conj_inner_symm x y := by
    simp only [map_mul, conj_ofReal, hH.eq y.vec x.vec]
  re_inner_nonneg x := by
    rw [re_ofReal_mul]
    exact nonneg hd x.vec_mem
  add_left x y z := by
    simp only [vec_add, map_add, LinearMap.add_apply, mul_add]
  smul_left x y r := by
    simp only [vec_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
    ring
  definite x h := by
    by_contra hx
    have hpos := hd x.vec x.vec_mem (fun h0 ↦ hx (vec_eq_zero.mp h0))
    have h2 := congrArg re h
    rw [re_ofReal_mul, map_zero] at h2
    linarith

noncomputable instance : NormedAddCommGroup (HilbertPart B Q σ hH hd) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := 𝕜)

noncomputable instance : InnerProductSpace 𝕜 (HilbertPart B Q σ hH hd) :=
  InnerProductSpace.ofCore _

/-- The inner product is `σ B`. -/
theorem inner_eq (x y : HilbertPart B Q σ hH hd) :
    inner 𝕜 x y = (σ : 𝕜) * B x.vec y.vec := rfl

/-- `‖x‖² = σ Re B(x, x)`. -/
theorem norm_sq (x : HilbertPart B Q σ hH hd) : ‖x‖ ^ 2 = σ * re (B x.vec x.vec) := by
  rw [@norm_sq_eq_re_inner 𝕜, inner_eq, re_ofReal_mul]

/-- `‖x‖ < ε ↔ σ Re B(x, x) < ε²`. -/
theorem norm_lt_iff {x : HilbertPart B Q σ hH hd} {ε : ℝ} (hε : 0 < ε) :
    ‖x‖ < ε ↔ σ * re (B x.vec x.vec) < ε ^ 2 := by
  rw [← norm_sq]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg x) hε.le two_ne_zero).symm

end HilbertPart

open HilbertPart

/-- If `HilbertPart` is a `CompleteSpace`, then `Q` is `Complete`. -/
theorem complete_of_completeSpace {Q : Submodule 𝕜 E} {σ : ℝ} (hH : B.IsSymm)
    (hd : DefiniteWith B Q σ) [CompleteSpace (HilbertPart B Q σ hH hd)] : Complete B Q σ := by
  intro x hx hcauchy
  let z : ℕ → HilbertPart B Q σ hH hd := fun n ↦ ofV ⟨x n, hx n⟩
  -- Cauchy: use `ε²` in the hypothesis
  have hz : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε ^ 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, norm_lt_iff hε]
    exact hN m hm n hn
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hz
  refine ⟨v.vec, v.vec_mem, fun ε hε ↦ ?_⟩
  rw [Metric.tendsto_atTop] at hv
  -- distance `√ε` gives `σ B(xₙ - v, xₙ - v) < ε`
  obtain ⟨N, hN⟩ := hv (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h := hN n hn
  rwa [dist_eq_norm, norm_lt_iff (Real.sqrt_pos.mpr hε), Real.sq_sqrt hε.le] at h

/-- If `Q` is `Complete`, then `HilbertPart` is a `CompleteSpace`. -/
theorem complete_of_complete {Q : Submodule 𝕜 E} {σ : ℝ} (hH : B.IsSymm)
    (hd : DefiniteWith B Q σ) (hv : Complete B Q σ) :
    CompleteSpace (HilbertPart B Q σ hH hd) := by
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro u hu
  rw [Metric.cauchySeq_iff] at hu
  -- the Cauchy condition with distance `√ε`
  obtain ⟨v, hvQ, hlim⟩ := hv (fun n ↦ (u n).vec) (fun n ↦ (u n).vec_mem) (by
    intro ε hε
    obtain ⟨N, hN⟩ := hu (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h := hN m hm n hn
    rwa [dist_eq_norm, norm_lt_iff (Real.sqrt_pos.mpr hε), Real.sq_sqrt hε.le] at h)
  refine ⟨ofV ⟨v, hvQ⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hlim (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_lt_iff hε]
  exact hN n hn

/-- A finite-dimensional definite `Q` is complete. -/
theorem complete_finite {Q : Submodule 𝕜 E} {σ : ℝ} (hH : B.IsSymm) (hd : DefiniteWith B Q σ)
    [FiniteDimensional 𝕜 Q] : Complete B Q σ := by
  have : FiniteDimensional 𝕜 (HilbertPart B Q σ hH hd) :=
    inferInstanceAs (FiniteDimensional 𝕜 Q)
  have : CompleteSpace (HilbertPart B Q σ hH hd) := FiniteDimensional.completeSpace 𝕜 _
  exact complete_of_completeSpace hH hd

/-- **Gram–Schmidt gives a Solèr sequence.** If `Q` is infinite-dimensional and definite with
sign `σ = ±1`, orthonormalizing a sequence of basis vectors gives `eₙ` with
`σ B(eₙ, eₙ) = ‖eₙ‖² = 1`, i.e. `B(eₙ, eₙ) = σ`. -/
theorem soler_seq_infinite {Q : Submodule 𝕜 E} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hH : B.IsSymm) (hd : DefiniteWith B Q σ) (hinf : ¬ FiniteDimensional 𝕜 Q) :
    ∃ e, SolerSeqVec B Q e := by
  let V := HilbertPart B Q σ hH hd
  -- an infinite basis, and a linearly independent sequence of basis vectors
  let b := Module.Basis.ofVectorSpace 𝕜 V
  have : Infinite (Module.Basis.ofVectorSpaceIndex 𝕜 V) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact hinf (Module.Finite.of_basis b)
  let f : ℕ → V := fun n ↦ b (Infinite.natEmbedding _ n)
  have hf : LinearIndependent 𝕜 f :=
    b.linearIndependent.comp _ (Infinite.natEmbedding _).injective
  have hon := InnerProductSpace.gramSchmidtNormed_orthonormal hf
  set g := InnerProductSpace.gramSchmidtNormed 𝕜 f
  -- `B(gₙ, gₙ) = σ`, from `σ B(gₙ, gₙ) = ‖gₙ‖² = 1`
  have hσσ : (σ : 𝕜) * σ = 1 := by
    rcases hσ with rfl | rfl <;> simp
  have hlen : ∀ n, B (g n).vec (g n).vec = σ := by
    intro n
    have h1 : inner 𝕜 (g n) (g n) = (1 : 𝕜) := by
      rw [inner_self_eq_norm_sq_to_K, hon.1 n]
      simp
    rw [inner_eq] at h1
    calc B (g n).vec (g n).vec = (σ : 𝕜) * σ * B (g n).vec (g n).vec := by rw [hσσ, one_mul]
      _ = σ := by rw [mul_assoc, h1, mul_one]
  refine ⟨fun n ↦ (g n).vec, fun n ↦ ⟨(g n).vec_mem, ?_⟩, fun i j hij ↦ ?_, fun n ↦ ?_⟩
  · -- `gₙ ≠ 0`, it has norm `1`
    intro h0
    have := hon.1 n
    rw [vec_eq_zero.mp h0, norm_zero] at this
    exact zero_ne_one this
  · -- orthogonal: `σ B(gᵢ, gⱼ) = ⟪gᵢ, gⱼ⟫ = 0` and `σ ≠ 0`
    have h : inner 𝕜 (g i) (g j) = 0 := hon.2 hij
    rw [inner_eq] at h
    have hσ0 : (σ : 𝕜) ≠ 0 := by rcases hσ with rfl | rfl <;> simp
    exact (mul_eq_zero.mp h).resolve_left hσ0
  · change B (g n).vec (g n).vec = B (g 0).vec (g 0).vec
    rw [hlen n, hlen 0]

/-- **A definite orthomodular `Q` is complete** (Gram–Schmidt plus Solèr): trivially if
finite-dimensional, otherwise by `soler_seq_infinite` and Solèr's theorem `hS`. -/
theorem complete_of_soler (hH : B.IsSymm) (hS : SolerComplete B) {Q : Submodule 𝕜 E}
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hd : DefiniteWith B Q σ) (hOM : OrthomodularIn B Q) :
    Complete B Q σ := by
  by_cases hfin : FiniteDimensional 𝕜 Q
  · exact complete_finite hH hd
  · exact hS Q σ hσ hd hOM (soler_seq_infinite hσ hH hd hfin)

/-- **`P` and `P′` are definite and complete** (the proof of Theorem 5.1 of the paper). For `B`
hermitian and
non-degenerate over `ℝ` or `ℂ` and `P` closed with K1 and K2, there are signs `σ, τ = ±1` with
`P` definite and complete for `σ • B` and `P′` for `τ • B`. Uses Solèr's theorem `hS`. -/
theorem step5_complete (hH : B.IsSymm) (hN : LinearMap.ker B = ⊥)
    {P : Submodule 𝕜 E} (hP : perp B (perp B P) = P) (hK1 : P ⊓ perp B P = ⊥)
    (hOML : OMLin B P) (hOML' : OMLin B (perp B P)) (hS : SolerComplete B) :
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ DefiniteWith B P σ ∧ Complete B P σ) ∧
    (∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ DefiniteWith B (perp B P) τ ∧
      Complete B (perp B P) τ) := by
  have hR := hH.isRefl
  -- K1 for `P′`
  have hK1' : perp B P ⊓ perp B (perp B P) = ⊥ := by
    rw [hP, inf_comm, hK1]
  -- the signs, then completeness via Step 1 (`X + X^♯ = Q`)
  obtain ⟨hdefP, hdefP'⟩ := step5_definite_rc hH hN hP hK1 hOML hOML'
  obtain ⟨σ, hσ, hσP⟩ := sign hdefP
  obtain ⟨τ, hτ, hτP'⟩ := sign hdefP'
  have hOM := complement_inside hR conj_surjective_rc hP hK1 hOML
  have hOM' := complement_inside hR conj_surjective_rc (perp_perp_perp hR P) hK1' hOML'
  exact ⟨⟨σ, hσ, hσP, complete_of_soler hH hS hσ hσP hOM⟩,
    ⟨τ, hτ, hτP', complete_of_soler hH hS hτ hτP' hOM'⟩⟩

end KreinLattice.Form
