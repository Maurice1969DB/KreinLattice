/-
Copyright (c) 2026 M. P. van Loon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KreinLattice.Dynamics.FiniteDistance
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A positive element at infinite distance

Not in the paper. Proposition 6.8 of the paper (`oml_iff_bounded`) says: for a closed positive
`L` with negative `L′`, the orthomodular law below `L` and `L′` holds iff `L` is *uniformly*
positive. This file shows that the condition can fail: in the Krein space `ℓ² ⊕ ℓ²` there is a
closed positive `L` with negative `L′`, with `L ⊓ L′ = 0` and `L ⊔ L′` dense, for which the
orthomodular law below `L` fails and `L + L′` is not the whole space
(`exists_positive_not_oml`). So (K1) does not imply (K2), not even for a positive element.

## The construction

Let `F` be a real Hilbert space and `E = F × F` with the form
`B((x₁, x₂), (y₁, y₂)) = ⟪x₁, y₁⟫ − ⟪x₂, y₂⟫` (`splitForm`). The positive part is `P = F × 0`.

Let `T : F → F` be linear and self-adjoint with `⟪T x, T x⟫ < ⟪x, x⟫` for `x ≠ 0`. Its graph
`L = {(u, T u)}` is closed (`perp_perp_graph`) and positive (`graph_pos`), and
`L′ = {(T v, v)}` (`mem_perp_graph`) is negative (`perp_graph_neg`). For `a = (u, T u)`:

  `B(a, a) = ⟪u, u⟫ − ⟪T u, T u⟫`   and   `⟪a, a⟫_J = ⟪u, u⟫ + ⟪T u, T u⟫`

(`formJ_graph`). So `L` is uniformly positive iff `T` stays a fixed factor away from norm one.
If it does not (`graph_not_bounded`), Proposition 6.8 gives that `L + L′ ≠ E` and that the
orthomodular law below `L` fails (`graph_not_isCompl`, `graph_not_oml`).

The example is `F = ℓ²(ℕ)` and `T` the diagonal map with entries `τ n = 1 − 1/(n + 1)`
(`diag`): every entry is below one, but the entries tend to one. In vectors: `L` is spanned by
`aₙ = eₙ + τ n • fₙ`, which approach the light cone.
-/

namespace KreinLattice.Dynamics

open Submodule KreinLattice.Form

section Graph

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The form `⟪x₁, y₁⟫ − ⟪x₂, y₂⟫` on `F × F`: plus on the first summand, minus on the
second. -/
noncomputable def splitForm : (F × F) →ₗ⋆[ℝ] (F × F) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℝ) (RingHom.id ℝ)
    (fun x y ↦ inner ℝ x.1 y.1 - inner ℝ x.2 y.2)
    (fun x x' y ↦ by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
    (fun c x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, conj_trivial, smul_eq_mul]
      ring)
    (fun x y y' ↦ by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
    (fun c x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, RingHom.id_apply,
        smul_eq_mul]
      ring)

variable {F}

/-- The defining formula of `splitForm`. -/
theorem splitForm_apply (x y : F × F) :
    splitForm F x y = inner ℝ x.1 y.1 - inner ℝ x.2 y.2 := rfl

/-- On a vector with second component zero, the form is `⟪v₁, v₁⟫`. -/
theorem splitForm_fst {v : F × F} (h : v.2 = 0) : splitForm F v v = inner ℝ v.1 v.1 := by
  rw [splitForm_apply, h, inner_zero_left, sub_zero]

/-- On a vector with first component zero, the form is `−⟪v₂, v₂⟫`. -/
theorem splitForm_snd {v : F × F} (h : v.1 = 0) : splitForm F v v = -inner ℝ v.2 v.2 := by
  rw [splitForm_apply, h, inner_zero_left, zero_sub]

/-- The form is hermitian (here: symmetric). -/
theorem splitForm_isSymm : (splitForm F).IsSymm :=
  ⟨fun x y ↦ by
    simp only [splitForm_apply, conj_trivial]
    rw [real_inner_comm x.1, real_inner_comm x.2]⟩

/-- The positive part `F × 0`. -/
abbrev posPart (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    Submodule ℝ (F × F) := Submodule.prod ⊤ ⊥

/-- The orthogonal of `F × 0` is `0 × F`. -/
theorem perp_posPart : perp (splitForm F) (posPart F) = Submodule.prod ⊥ ⊤ := by
  ext y
  simp only [mem_orthogonalBilin, splitForm_apply, Submodule.mem_prod,
    mem_top, mem_bot, true_and, and_true]
  constructor
  · -- take `x = (y₁, 0)`: then `⟪y₁, y₁⟫ = 0`
    intro h
    have h1 := h (y.1, 0) rfl
    simp only [inner_zero_left, sub_zero] at h1
    exact inner_self_eq_zero.mp h1
  · intro hy x hx
    rw [hy, hx, inner_zero_left, inner_zero_right, sub_zero]

/-- `F × F = (F × 0) ⊕ (0 × F)`. -/
theorem isCompl_posPart : IsCompl (posPart F) (perp (splitForm F) (posPart F)) := by
  rw [perp_posPart]
  constructor
  · rw [disjoint_iff, Submodule.prod_inf_prod, top_inf_eq, bot_inf_eq, Submodule.prod_bot]
  · rw [codisjoint_iff, Submodule.prod_sup_prod, top_sup_eq, bot_sup_eq, Submodule.prod_top]

/-- The form is positive on `F × 0`. -/
theorem posPart_pos : DefiniteWith (splitForm F) (posPart F) 1 := by
  intro v hv hv0
  obtain ⟨-, h2⟩ := Submodule.mem_prod.mp hv
  have h2' : v.2 = 0 := h2
  have h1 : v.1 ≠ 0 := fun h ↦ hv0 (Prod.ext h h2')
  rw [one_mul, RCLike.re_to_real, splitForm_apply, h2', inner_zero_left, sub_zero]
  exact real_inner_self_pos.mpr h1

/-- The form is negative on `0 × F`. -/
theorem negPart_neg : DefiniteWith (splitForm F) (perp (splitForm F) (posPart F)) (-1) := by
  rw [perp_posPart]
  intro v hv hv0
  obtain ⟨h1, -⟩ := Submodule.mem_prod.mp hv
  have h1' : v.1 = 0 := h1
  have h2 : v.2 ≠ 0 := fun h ↦ hv0 (Prod.ext h1' h)
  rw [RCLike.re_to_real, splitForm_apply, h1', inner_zero_left, zero_sub]
  have := real_inner_self_pos.mpr h2
  linarith

/-- In a complete space, a sequence that is Cauchy for the squared distance converges for the
squared distance. -/
theorem exists_limit_sq [CompleteSpace F] (u : ℕ → F)
    (hc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, inner ℝ (u m - u n) (u m - u n) < ε) :
    ∃ v : F, ∀ ε > 0, ∃ N, ∀ n ≥ N, inner ℝ (u n - v) (u n - v) < ε := by
  -- Cauchy for the squared distance gives Cauchy for the norm
  have hcs : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc (ε ^ 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h := hN m hm n hn
    rw [real_inner_self_eq_norm_sq] at h
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨v, fun ε hε ↦ ?_⟩
  rw [Metric.tendsto_atTop] at hv
  obtain ⟨N, hN⟩ := hv (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h := hN n hn
  rw [dist_eq_norm] at h
  rw [real_inner_self_eq_norm_sq]
  calc ‖u n - v‖ ^ 2 < Real.sqrt ε ^ 2 := by gcongr
    _ = ε := Real.sq_sqrt hε.le

/-- `F × 0` is complete for the form. -/
theorem posPart_complete [CompleteSpace F] : Complete (splitForm F) (posPart F) 1 := by
  intro x hx hc
  have hx2 : ∀ n, (x n).2 = 0 := fun n ↦ (Submodule.mem_prod.mp (hx n)).2
  -- the first components form a Cauchy sequence in `F`
  obtain ⟨v, hv⟩ := exists_limit_sq (fun n ↦ (x n).1) (fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h := hN m hm n hn
    rwa [one_mul, RCLike.re_to_real, splitForm_fst (by rw [Prod.snd_sub, hx2, hx2, sub_self])]
      at h)
  refine ⟨(v, 0), Submodule.mem_prod.mpr ⟨mem_top, rfl⟩, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hv ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [one_mul, RCLike.re_to_real, splitForm_fst (by rw [Prod.snd_sub, hx2, sub_self])]
  exact hN n hn

/-- `0 × F` is complete for minus the form. -/
theorem negPart_complete [CompleteSpace F] :
    Complete (splitForm F) (perp (splitForm F) (posPart F)) (-1) := by
  rw [perp_posPart]
  intro x hx hc
  have hx1 : ∀ n, (x n).1 = 0 := fun n ↦ (Submodule.mem_prod.mp (hx n)).1
  -- the second components form a Cauchy sequence in `F`
  obtain ⟨v, hv⟩ := exists_limit_sq (fun n ↦ (x n).2) (fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h := hN m hm n hn
    rwa [RCLike.re_to_real, splitForm_snd (by rw [Prod.fst_sub, hx1, hx1, sub_self]),
      neg_mul_neg, one_mul] at h)
  refine ⟨(0, v), Submodule.mem_prod.mpr ⟨rfl, mem_top⟩, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hv ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [RCLike.re_to_real, splitForm_snd (by rw [Prod.fst_sub, hx1, sub_self]), neg_mul_neg,
    one_mul]
  exact hN n hn

/-! ### The graph of a self-adjoint strict contraction -/

variable (T : F →ₗ[ℝ] F) (hT : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
  (hlt : ∀ x, x ≠ 0 → inner ℝ (T x) (T x) < inner ℝ x x)

include hT in
/-- The orthogonal of the graph `{(u, T u)}` is the mirrored graph `{(T v, v)}`. -/
theorem mem_perp_graph (y : F × F) : y ∈ perp (splitForm F) T.graph ↔ y.1 = T y.2 := by
  simp only [mem_orthogonalBilin, splitForm_apply]
  constructor
  · -- take `x = (u, T u)` with `u = y₁ − T y₂`
    intro h
    have h1 := h (y.1 - T y.2, T (y.1 - T y.2)) ((LinearMap.mem_graph_iff _ _).mpr rfl)
    rw [hT, ← inner_sub_right] at h1
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h1)
  · intro hy x hx
    rw [(LinearMap.mem_graph_iff _ _).mp hx, hy, hT, sub_self]

include hT in
/-- The graph is closed: `L′′ = L`. -/
theorem perp_perp_graph : perp (splitForm F) (perp (splitForm F) T.graph) = T.graph := by
  ext z
  rw [LinearMap.mem_graph_iff]
  simp only [mem_orthogonalBilin, splitForm_apply]
  constructor
  · -- take `y = (T v, v)` with `v = T z₁ − z₂`
    intro h
    have h1 := h (T (T z.1 - z.2), T z.1 - z.2) ((mem_perp_graph T hT _).mpr rfl)
    rw [hT, ← inner_sub_right] at h1
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp h1)).symm
  · intro hz y hy
    rw [(mem_perp_graph T hT y).mp hy, hz, hT, sub_self]

include hlt in
/-- The graph is positive. -/
theorem graph_pos : DefiniteWith (splitForm F) T.graph 1 := by
  intro v hv hv0
  have h2 : v.2 = T v.1 := (LinearMap.mem_graph_iff _ _).mp hv
  have h1 : v.1 ≠ 0 := fun h ↦ hv0 (Prod.ext h (by rw [h2, h, map_zero]; rfl))
  rw [one_mul, RCLike.re_to_real, splitForm_apply, h2]
  exact sub_pos.mpr (hlt _ h1)

include hT hlt in
/-- The orthogonal of the graph is negative. -/
theorem perp_graph_neg : DefiniteWith (splitForm F) (perp (splitForm F) T.graph) (-1) := by
  intro v hv hv0
  have h1 : v.1 = T v.2 := (mem_perp_graph T hT v).mp hv
  have h2 : v.2 ≠ 0 := fun h ↦ hv0 (Prod.ext (by rw [h1, h, map_zero]; rfl) h)
  rw [RCLike.re_to_real, splitForm_apply, h1]
  have := hlt _ h2
  linarith

/-- On the graph, the inner product of `J` is `⟪u, u⟫ + ⟪T u, T u⟫`: `J` changes the sign of
the second component. -/
theorem formJ_graph (u : F) :
    formJ (isCompl_posPart (F := F)) 1 (-1) (u, T u) (u, T u) =
      inner ℝ u u + inner ℝ (T u) (T u) := by
  have hP : ((u, 0) : F × F) ∈ posPart F := Submodule.mem_prod.mpr ⟨mem_top, rfl⟩
  have hQ : ((0, T u) : F × F) ∈ perp (splitForm F) (posPart F) := by
    rw [perp_posPart]
    exact Submodule.mem_prod.mpr ⟨rfl, mem_top⟩
  -- split `(u, T u) = (u, 0) + (0, T u)` and apply `J` to both parts
  have hsum : ((u, T u) : F × F) = (u, 0) + (0, T u) := by simp
  have hJ : jOp (isCompl_posPart (F := F)) 1 (-1) (u, T u) = (u, -T u) := by
    rw [hsum, map_add, jOp_P _ _ _ hP, jOp_P' _ _ _ hQ]
    simp
  rw [formJ_apply, hJ, splitForm_apply]
  simp only [inner_neg_left]
  ring

/-- If `T` comes arbitrarily close to norm one, the graph is not uniformly positive. -/
theorem graph_not_bounded
    (hunb : ∀ C : ℝ, ∃ x : F, C * (inner ℝ x x - inner ℝ (T x) (T x)) <
      inner ℝ x x + inner ℝ (T x) (T x)) :
    ¬ ∃ C : ℝ, ∀ a ∈ T.graph,
      RCLike.re (formJ (isCompl_posPart (F := F)) 1 (-1) a a) ≤
        C * RCLike.re (splitForm F a a) := by
  rintro ⟨C, hb⟩
  obtain ⟨x, hx⟩ := hunb C
  have h := hb (x, T x) ((LinearMap.mem_graph_iff _ _).mpr rfl)
  rw [formJ_graph, RCLike.re_to_real, RCLike.re_to_real, splitForm_apply] at h
  exact absurd h (not_le.mpr hx)

variable [CompleteSpace F]

include hT hlt in
/-- Then `L + L′` is not the whole space. -/
theorem graph_not_isCompl
    (hunb : ∀ C : ℝ, ∃ x : F, C * (inner ℝ x x - inner ℝ (T x) (T x)) <
      inner ℝ x x + inner ℝ (T x) (T x)) :
    ¬ IsCompl T.graph (perp (splitForm F) T.graph) := fun hCL ↦
  graph_not_bounded T hunb
    (bounded_of_isCompl splitForm_isSymm isCompl_posPart posPart_pos posPart_complete
      negPart_neg negPart_complete (perp_perp_graph T hT) (graph_pos T hlt) hCL)

include hT hlt in
/-- And the orthomodular law below `L` fails: by Lemma 5.4 of the paper the law would give
`L + L′ = E`. -/
theorem graph_not_oml
    (hunb : ∀ C : ℝ, ∃ x : F, C * (inner ℝ x x - inner ℝ (T x) (T x)) <
      inner ℝ x x + inner ℝ (T x) (T x)) :
    ¬ OMLin (splitForm F) T.graph := by
  intro hOML
  -- K1: a vector in `L ⊓ L′` has `B(v, v) = 0`, and `L` is positive
  have hK1 : T.graph ⊓ perp (splitForm F) T.graph = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
    obtain ⟨hvL, hvP⟩ := mem_inf.mp hv
    by_contra hv0
    have hpos := graph_pos T hlt v hvL hv0
    have h0 : splitForm F v v = 0 := mem_orthogonalBilin.mp hvP v hvL
    rw [h0, map_zero, mul_zero] at hpos
    exact lt_irrefl _ hpos
  exact graph_not_isCompl T hT hlt hunb
    (step2 splitForm_isSymm.isRefl conj_surjective_rc (perp_perp_graph T hT) hK1 hOML)

end Graph

/-! ### The example on `ℓ²(ℕ)` -/

section Example

/-- The real Hilbert space `ℓ²(ℕ)`. -/
abbrev L2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The diagonal entries `τ n = 1 − 1/(n + 1)`: below one, tending to one. -/
noncomputable def tau (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)

theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := by
  unfold tau
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [sub_nonneg, div_le_one h]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem tau_lt_one (n : ℕ) : tau n < 1 := by
  unfold tau
  have h : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- The diagonal map `(u n) ↦ (τ n * u n)` on `ℓ²(ℕ)`. -/
noncomputable def diag : L2 →ₗ[ℝ] L2 where
  toFun u := ⟨fun n ↦ tau n * u n, (lp.memℓp u).mono' fun n ↦ by
    rw [norm_mul, Real.norm_of_nonneg (tau_nonneg n)]
    exact mul_le_of_le_one_left (norm_nonneg _) (tau_lt_one n).le⟩
  map_add' u v := by
    ext n
    change tau n * (u n + v n) = tau n * u n + tau n * v n
    ring
  map_smul' c u := by
    ext n
    change tau n * (c * u n) = c * (tau n * u n)
    ring

/-- The defining formula of `diag`. -/
theorem diag_apply (u : L2) (n : ℕ) : diag u n = tau n * u n := rfl

/-- `diag` is self-adjoint. -/
theorem diag_selfAdjoint (x y : L2) : inner ℝ (diag x) y = inner ℝ x (diag y) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [diag_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- `diag` is a strict contraction: one entry is strictly smaller, no entry is larger. -/
theorem diag_lt (x : L2) (hx : x ≠ 0) : inner ℝ (diag x) (diag x) < inner ℝ x x := by
  -- a nonzero sequence has a nonzero entry
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    refine hx (lp.ext (funext fun i ↦ ?_))
    by_contra hi
    exact h ⟨i, hi⟩
  have hsq : ∀ n, tau n ^ 2 ≤ 1 := fun n ↦ by
    have h0 := tau_nonneg n
    have h1 := tau_lt_one n
    nlinarith
  refine hasSum_lt (i := i) (fun n ↦ ?_) ?_ (lp.hasSum_inner (diag x) (diag x))
    (lp.hasSum_inner x x)
  · -- entry by entry: `τ² xₙ² ≤ xₙ²`
    simp only [diag_apply, RCLike.inner_apply, conj_trivial]
    nlinarith [hsq n, mul_self_nonneg (x n)]
  · -- strictly at the entry `i`
    simp only [diag_apply, RCLike.inner_apply, conj_trivial]
    have h0 := tau_nonneg i
    have h1 := tau_lt_one i
    have hpos : 0 < x i * x i := mul_self_pos.mpr hi
    have hτ : tau i ^ 2 < 1 := by nlinarith
    nlinarith [mul_pos hpos (sub_pos.mpr hτ)]

/-- The `n`-th basis vector of `ℓ²(ℕ)`. -/
noncomputable def unitVec (n : ℕ) : L2 := lp.single 2 n (1 : ℝ)

/-- On the `n`-th basis vector, `diag` is multiplication by `τ n`. -/
theorem diag_unitVec (n : ℕ) : diag (unitVec n) = tau n • unitVec n := by
  ext i
  change tau i * unitVec n i = tau n * unitVec n i
  by_cases h : i = n
  · rw [h]
  · unfold unitVec
    rw [lp.single_apply_ne _ _ _ h, mul_zero, mul_zero]

/-- `diag` comes arbitrarily close to norm one: on the `n`-th basis vector the two sides are
`C (1 − τ²)` and `1 + τ²`, and `1 − τ² ≤ 2/(n + 1)`. -/
theorem diag_unbounded (C : ℝ) :
    ∃ x : L2, C * (inner ℝ x x - inner ℝ (diag x) (diag x)) <
      inner ℝ x x + inner ℝ (diag x) (diag x) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C)
  refine ⟨unitVec n, ?_⟩
  have he : inner ℝ (unitVec n) (unitVec n) = (1 : ℝ) := by
    unfold unitVec
    rw [lp.inner_single_left, lp.single_apply_self]
    simp
  rw [diag_unitVec, real_inner_smul_left, real_inner_smul_right, he]
  -- write `s = 1/(n + 1)`, so `τ = 1 − s` with `0 < s ≤ 1` and `2 C s < 2`
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set s : ℝ := 1 / ((n : ℝ) + 1) with hs
  have hτ : tau n = 1 - s := rfl
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one hn1]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hCs : 2 * C * s < 1 := by
    have h1 : s * ((n : ℝ) + 1) = 1 := by rw [hs]; field_simp
    nlinarith
  rw [hτ]
  -- the left side is `C s (2 − s)`, the right side is at least `1`
  have hl : C * (1 - (1 - s) * ((1 - s) * 1)) = C * s * (2 - s) := by ring
  have hr : (1 : ℝ) ≤ 1 + (1 - s) * ((1 - s) * 1) := by nlinarith [mul_self_nonneg (1 - s)]
  rw [hl]
  refine lt_of_lt_of_le ?_ hr
  rcases le_or_gt C 0 with hC | hC
  · -- `C ≤ 0`: the left side is not positive
    have : C * s * (2 - s) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC hs0.le) (by linarith)
    linarith
  · -- `C > 0`: `C s (2 − s) ≤ 2 C s < 1`
    have : C * s * (2 - s) ≤ C * s * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos hC hs0).le
    linarith

/-- **(K1) does not imply (K2), not even for a positive element.** In the Krein space
`ℓ² ⊕ ℓ²` (form `B`, positive part `P`) there is a subspace `L` that is closed (`L′′ = L`) and
positive, with `L′` negative, `L ⊓ L′ = 0` and `L ⊔ L′` dense (`(L ⊔ L′)′′ = E`), such that
`L + L′` is not the whole space and the orthomodular law below `L` fails. By Proposition 6.8 of
the paper this is the same as: `L` is not uniformly positive, or: the C-operator of `L` is not
bounded. -/
theorem exists_positive_not_oml :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (B : E →ₗ⋆[ℝ] E →ₗ[ℝ] ℝ)
      (P L : Submodule ℝ E),
      -- `E = P ⊕ P′` is a Krein space
      B.IsSymm ∧ IsCompl P (perp B P) ∧
      DefiniteWith B P 1 ∧ Complete B P 1 ∧
      DefiniteWith B (perp B P) (-1) ∧ Complete B (perp B P) (-1) ∧
      -- `L` is closed and positive, `L′` is negative, and (K1) holds
      perp B (perp B L) = L ∧ DefiniteWith B L 1 ∧ DefiniteWith B (perp B L) (-1) ∧
      L ⊓ perp B L = ⊥ ∧ perp B (perp B (L ⊔ perp B L)) = ⊤ ∧
      -- but `L + L′` is not everything, and (K2) fails
      ¬ IsCompl L (perp B L) ∧ ¬ OMLin B L := by
  have hc := perp_perp_graph diag diag_selfAdjoint
  have hpos := graph_pos diag diag_lt
  -- K1: a vector in `L ⊓ L′` has `B(v, v) = 0`, and `L` is positive
  have hK1 : diag.graph ⊓ perp (splitForm L2) diag.graph = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
    obtain ⟨hvL, hvP⟩ := mem_inf.mp hv
    by_contra hv0
    have h := hpos v hvL hv0
    have h0 : splitForm L2 v v = 0 := mem_orthogonalBilin.mp hvP v hvL
    rw [h0, map_zero, mul_zero] at h
    exact lt_irrefl _ h
  refine ⟨L2 × L2, inferInstance, inferInstance, splitForm L2, posPart L2, diag.graph,
    splitForm_isSymm, isCompl_posPart, posPart_pos, posPart_complete, negPart_neg,
    negPart_complete, hc, hpos, perp_graph_neg diag diag_selfAdjoint diag_lt, hK1, ?_,
    graph_not_isCompl diag diag_selfAdjoint diag_lt diag_unbounded,
    graph_not_oml diag diag_selfAdjoint diag_lt diag_unbounded⟩
  -- `(L ⊔ L′)′ = L′ ⊓ L′′ = L′ ⊓ L = 0`, and `0′ = E`
  rw [perp_sup, hc, inf_comm, hK1]
  ext y
  simp

end Example

end KreinLattice.Dynamics
