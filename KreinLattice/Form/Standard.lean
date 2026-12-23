import KreinLattice.Form.KreinSpace

/-!
# `KreinSpace` agrees with the usual definition of a Krein space

`KreinSpace` lets `P` and `P′` each have their own sign. The usual definition `KreinSpaceStd`
asks for a positive part `E₊` and a negative part `E₋ = E₊′`. We show that every `KreinSpace`
is a `KreinSpaceStd` (`krein_standard`), over `𝕜 = ℝ` or `ℂ`:

* signs `(+, -)`: take `E₊ = P`;
* signs `(-, +)`: take `E₊ = P′`, using `P′′ = P` (`closed_of_compl`);
* equal signs: all of `E` is definite and complete (`whole_definite_complete`), so
  `E₊ = E` or `E₊ = 0`.

The tool is Pythagoras: `B(a + b, a + b) = B(a, a) + B(b, b)` for `a ∈ P`, `b ∈ P′`.
-/

namespace KreinLattice.Form

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable {B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜}

open RCLike

/-- **Pythagoras**: for `a ∈ P` and `b ∈ P′`, `Re B(a+b, a+b) = Re B(a,a) + Re B(b,b)`. -/
theorem pythagoras (hR : B.IsRefl) {P : Submodule 𝕜 E} {a b : E}
    (ha : a ∈ P) (hb : b ∈ perp B P) :
    re (B (a + b) (a + b)) = re (B a a) + re (B b b) := by
  have h1 : B a b = 0 := (Submodule.mem_orthogonalBilin.mp hb) a ha
  have h2 : B b a = 0 := hR _ _ h1
  simp only [map_add, LinearMap.add_apply, h1, h2, add_zero, zero_add]

/-- Definite with sign `σ` gives `0 ≤ σ Re B(v, v)` for all `v ∈ Q`, including `v = 0`. -/
theorem nonneg {Q : Submodule 𝕜 E} {σ : ℝ} (hd : DefiniteWith B Q σ)
    {v : E} (hv : v ∈ Q) : 0 ≤ σ * re (B v v) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · exact (hd v hv hv0).le

/-- The zero subspace is definite with any sign. -/
theorem bot_definite (σ : ℝ) : DefiniteWith B ⊥ σ :=
  fun _ hv hv0 ↦ absurd ((Submodule.mem_bot 𝕜).mp hv) hv0

/-- The zero subspace is complete. -/
theorem bot_complete (σ : ℝ) : Complete B ⊥ σ := by
  intro x hx _
  refine ⟨0, Submodule.zero_mem _, fun ε hε ↦ ⟨0, fun n _ ↦ ?_⟩⟩
  rw [(Submodule.mem_bot 𝕜).mp (hx n)]
  simpa using hε

/-- **Equal signs.** If `E = P ⊕ P′` and `P`, `P′` are both definite and complete with the same
sign `σ`, then so is `E`. By Pythagoras a Cauchy sequence in `E` splits into Cauchy sequences
in `P` and in `P′`; the sum of their limits is the limit. -/
theorem whole_definite_complete (hR : B.IsRefl) {P : Submodule 𝕜 E} {σ : ℝ}
    (hC : IsCompl P (perp B P))
    (hd1 : DefiniteWith B P σ) (hd2 : DefiniteWith B (perp B P) σ)
    (hv1 : Complete B P σ) (hv2 : Complete B (perp B P) σ) :
    DefiniteWith B ⊤ σ ∧ Complete B ⊤ σ := by
  have hdec : ∀ x : E, ∃ a ∈ P, ∃ b ∈ perp B P, a + b = x := fun x ↦
    Submodule.mem_sup.mp (by rw [hC.sup_eq_top]; exact Submodule.mem_top)
  have hsplit : ∀ a ∈ P, ∀ b ∈ perp B P,
      σ * re (B (a + b) (a + b)) = σ * re (B a a) + σ * re (B b b) := by
    intro a ha b hb
    rw [pythagoras hR ha hb, mul_add]
  constructor
  · -- definite: `a ≠ 0` or `b ≠ 0`
    intro v _ hv0
    obtain ⟨a, ha, b, hb, rfl⟩ := hdec v
    rw [hsplit a ha b hb]
    by_cases ha0 : a = 0
    · have hb0 : b ≠ 0 := by rintro rfl; exact hv0 (by rw [ha0, add_zero])
      linarith [nonneg hd1 ha, hd2 b hb hb0]
    · linarith [hd1 a ha ha0, nonneg hd2 hb]
  · -- complete: split `x n = p n + q n` with `p n ∈ P`, `q n ∈ P′`
    intro x _ hcauchy
    choose p hp q hq hpq using fun n ↦ hdec (x n)
    have hdiff : ∀ m n, x m - x n = (p m - p n) + (q m - q n) := by
      intro m n; rw [← hpq m, ← hpq n]; abel
    -- `p` and `q` are Cauchy sequences
    have hcp : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        σ * re (B (p m - p n) (p m - p n)) < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h := hN m hm n hn
      rw [hdiff, hsplit _ (P.sub_mem (hp m) (hp n)) _
        ((perp B P).sub_mem (hq m) (hq n))] at h
      linarith [nonneg hd2 ((perp B P).sub_mem (hq m) (hq n))]
    have hcq : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        σ * re (B (q m - q n) (q m - q n)) < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h := hN m hm n hn
      rw [hdiff, hsplit _ (P.sub_mem (hp m) (hp n)) _
        ((perp B P).sub_mem (hq m) (hq n))] at h
      linarith [nonneg hd1 (P.sub_mem (hp m) (hp n))]
    -- the limit of `x` is the sum of the limits `a` and `b`
    obtain ⟨a, ha, hlima⟩ := hv1 p hp hcp
    obtain ⟨b, hb, hlimb⟩ := hv2 q hq hcq
    refine ⟨a + b, Submodule.mem_top, fun ε hε ↦ ?_⟩
    obtain ⟨N1, hN1⟩ := hlima (ε / 2) (half_pos hε)
    obtain ⟨N2, hN2⟩ := hlimb (ε / 2) (half_pos hε)
    refine ⟨max N1 N2, fun n hn ↦ ?_⟩
    have hx : x n - (a + b) = (p n - a) + (q n - b) := by rw [← hpq n]; abel
    rw [hx, hsplit _ (P.sub_mem (hp n) ha) _ ((perp B P).sub_mem (hq n) hb)]
    linarith [hN1 n (le_of_max_le_left hn), hN2 n (le_of_max_le_right hn)]

/-- If `E = P ⊕ P′` and `P′` is definite (with any sign), then `P′′ = P`: a vector in
`P′ ⊓ P′′` is orthogonal to itself, hence `0`. -/
theorem closed_of_compl (hR : B.IsRefl) {P : Submodule 𝕜 E} {τ : ℝ}
    (hC : IsCompl P (perp B P)) (hd : DefiniteWith B (perp B P) τ) :
    perp B (perp B P) = P := by
  apply le_antisymm _ (le_perp_perp hR P)
  intro x hx
  have hxs : x ∈ P ⊔ perp B P := by rw [hC.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hxs
  -- `b = x - a ∈ P′′ ⊓ P′`, so `B b b = 0` and `b = 0`
  have hb2 : b ∈ perp B (perp B P) := by
    simpa using (perp B (perp B P)).sub_mem hx (le_perp_perp hR P ha)
  have hbb : B b b = 0 := (Submodule.mem_orthogonalBilin.mp hb2) b hb
  have hb0 : b = 0 := by
    by_contra hb0
    simpa [hbb] using hd b hb hb0
  rwa [hb0, add_zero]

variable (B) in
/-- **Krein space, usual definition**: `E = E₊ ⊕ E₊′` with `E₊` positive definite and complete,
and `E₊′` negative definite and complete (for `-B`). -/
structure KreinSpaceStd : Prop where
  hermitian : B.IsSymm
  nonDegenerate : LinearMap.ker B = ⊥
  decomposition : ∃ Epos : Submodule 𝕜 E,
    IsCompl Epos (perp B Epos) ∧
    DefiniteWith B Epos 1 ∧ Complete B Epos 1 ∧
    DefiniteWith B (perp B Epos) (-1) ∧ Complete B (perp B Epos) (-1)

/-- Every `KreinSpace` (free signs) is a Krein space in the usual sense. -/
theorem krein_standard (k : KreinSpace B) : KreinSpaceStd B := by
  obtain ⟨hH, hN, P, σ, τ, hσ, hτ, hC, hdP, hvP, hdQ, hvQ⟩ := k
  have hR := hH.isRefl
  -- `E′ = 0` (non-degenerate) and `0′ = E`
  have hTop : perp B (⊤ : Submodule 𝕜 E) = ⊥ := by
    unfold perp
    rw [Submodule.orthogonalBilin_top_eq_ker]
    exact hR.ker_flip_eq_bot hN
  have hBot : perp B (⊥ : Submodule 𝕜 E) = ⊤ := Submodule.orthogonalBilin_bot
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
  · -- `(+, +)`: `E₊ = E`, `E₋ = 0`
    obtain ⟨hdT, hvT⟩ := whole_definite_complete hR hC hdP hdQ hvP hvQ
    refine ⟨hH, hN, ⊤, ?_, hdT, hvT, ?_, ?_⟩ <;> rw [hTop]
    · exact isCompl_top_bot
    · exact bot_definite _
    · exact bot_complete _
  · -- `(+, -)`: `E₊ = P`
    exact ⟨hH, hN, P, hC, hdP, hvP, hdQ, hvQ⟩
  · -- `(-, +)`: `E₊ = P′`, using `P′′ = P`
    have hPg := closed_of_compl hR hC hdQ
    refine ⟨hH, hN, perp B P, ?_, hdQ, hvQ, ?_, ?_⟩ <;> rw [hPg]
    · exact hC.symm
    · exact hdP
    · exact hvP
  · -- `(-, -)`: `E₊ = 0`, `E₋ = E`
    obtain ⟨hdT, hvT⟩ := whole_definite_complete hR hC hdP hdQ hvP hvQ
    refine ⟨hH, hN, ⊥, ?_, bot_definite _, bot_complete _, ?_, ?_⟩ <;> rw [hBot]
    · exact isCompl_bot_top
    · exact hdT
    · exact hvT

end KreinLattice.Form
