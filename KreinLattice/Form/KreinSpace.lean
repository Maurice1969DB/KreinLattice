import KreinLattice.Form.Step5RC

/-!
# Krein spaces over `ℝ` and `ℂ`, and the Amemiya–Araki hypothesis

For a vector space `E` over `𝕜 = ℝ` or `ℂ` with a non-degenerate hermitian form `B`:

* `Complete` and `DefiniteWith`: completeness and definiteness of a subspace for `σ • B`;
* `KreinSpace`: `E = P ⊕ P′` with `P` and `P′` each a Hilbert space for `B` or `-B`;
* `AmemiyaAraki`: the theorem of Amemiya and Araki (1966), as a hypothesis;
* `closed_of_sharp`, `complement_inside`: below an ordinary `P`, the closed subspaces of `E`
  are the `♯`-closed subspaces of `P`, and each has a complement `X + X^♯ = P`.
-/

namespace KreinLattice.Form

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable {B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜}

open RCLike

variable (B) in
/-- **Completeness** of `Q` for the norm `√(σ Re B(v, v))` (`σ = ±1`): every Cauchy sequence
in `Q` converges in `Q`. Stated with squared distances, which is equivalent. -/
def Complete (Q : Submodule 𝕜 E) (σ : ℝ) : Prop :=
  ∀ x : ℕ → E, (∀ n, x n ∈ Q) →
    (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, σ * re (B (x m - x n) (x m - x n)) < ε) →
    ∃ v ∈ Q, ∀ ε > 0, ∃ N, ∀ n ≥ N, σ * re (B (x n - v) (x n - v)) < ε

variable (B) in
/-- `Q` is **definite with sign `σ`**: `0 < σ Re B(v, v)` for every nonzero `v ∈ Q`. -/
def DefiniteWith (Q : Submodule 𝕜 E) (σ : ℝ) : Prop :=
  ∀ v ∈ Q, v ≠ 0 → 0 < σ * re (B v v)

variable (B) in
/-- **Krein space.** `E` with the hermitian non-degenerate form `B` is a Krein space if
`E = P ⊕ P′` with `P` a Hilbert space for `σ • B` and `P′` one for `τ • B` (`σ, τ = ±1`).

The usual definition requires `σ = 1`, `τ = -1`; with equal signs `E` is itself a Hilbert space
(a Krein space with zero negative part). The two definitions agree by
`KreinLattice.Form.krein_standard`. -/
structure KreinSpace : Prop where
  hermitian : B.IsSymm
  nonDegenerate : LinearMap.ker B = ⊥
  decomposition : ∃ (P : Submodule 𝕜 E) (σ τ : ℝ),
    (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
    IsCompl P (perp B P) ∧
    DefiniteWith B P σ ∧ Complete B P σ ∧
    DefiniteWith B (perp B P) τ ∧ Complete B (perp B P) τ

variable (B) in
/-- **The theorem of Amemiya and Araki**, as a statement: an inner product space `Q` (inner
product `σ • B`, `σ = ±1`) in which every `♯`-closed subspace `X` has a complement
`X + X^♯ = Q` (with `X^♯ = Q ⊓ X′`) is complete.

I. Amemiya and H. Araki, *A remark on Piron's paper*, Publ. RIMS 2 (1966) 423–427, for `ℂ`;
by Holland (Bull. AMS 32 (1995), §1) the method works equally over `ℝ` and `ℍ`, see
F. and S. Maeda, *Theory of Symmetric Lattices* (1970), Theorem 34.9.
It is proved in `KreinLattice.Amemiya.Bridge`. -/
def AmemiyaAraki : Prop :=
  ∀ (Q : Submodule 𝕜 E) (σ : ℝ), (σ = 1 ∨ σ = -1) → DefiniteWith B Q σ →
    (∀ X ≤ Q, Q ⊓ perp B (Q ⊓ perp B X) = X → X ⊔ (Q ⊓ perp B X) = Q) →
    Complete B Q σ

/-- "Positive or negative definite" as definiteness with a sign `σ = ±1`. -/
theorem sign {Q : Submodule 𝕜 E}
    (h : (∀ v ∈ Q, v ≠ 0 → 0 < re (B v v)) ∨ (∀ v ∈ Q, v ≠ 0 → re (B v v) < 0)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ DefiniteWith B Q σ := by
  rcases h with hpos | hneg
  · exact ⟨1, Or.inl rfl, fun v hv hv0 ↦ by simpa using hpos v hv hv0⟩
  · exact ⟨-1, Or.inr rfl, fun v hv hv0 ↦ by simpa using hneg v hv hv0⟩

section Field

variable {K F : Type*} [Field K] [AddCommGroup F] [Module K F] {I : K →+* K}
variable {C : F →ₛₗ[I] F →ₗ[K] K}

/-- If `P` is closed and `X ≤ P` is `♯`-closed (`X^♯♯ = X`, with `X^♯ = P ⊓ X′`), then `X`
is closed in `E`, since `X = P ⊓ (X^♯)′`. -/
theorem closed_of_sharp (hR : C.IsRefl) {P X : Submodule K F}
    (hP : perp C (perp C P) = P) (hX : P ⊓ perp C (P ⊓ perp C X) = X) :
    perp C (perp C X) = X := by
  rw [← hX]
  exact meet_perp_closed hR hP _

/-- Below an ordinary `P` every `♯`-closed `X` has a complement `X + X^♯ = P`: the hypothesis
of Amemiya–Araki. -/
theorem complement_inside (hR : C.IsRefl) (hI : Function.Surjective I)
    {P : Submodule K F} (hP : perp C (perp C P) = P) (hK1 : P ⊓ perp C P = ⊥)
    (hOML : OMLin C P) :
    ∀ X ≤ P, P ⊓ perp C (P ⊓ perp C X) = X → X ⊔ (P ⊓ perp C X) = P := by
  exact fun X hXP hX ↦ sum_eq_P hR hI hP hK1 hOML (closed_of_sharp hR hP hX) hXP

end Field

end KreinLattice.Form
