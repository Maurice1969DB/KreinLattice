import KreinLattice.Form.HStep5

/-!
# Completeness and Gram–Schmidt over ℍ

Mathlib has no inner product spaces over ℍ. A quaternionic space is also a real space, and on
a definite `Q` with sign `σ` the real inner product `⟨x, y⟩ := σ·Re B(x, y)` has the norm
`‖x‖² = σ·B(x, x)`. Completeness depends only on the norm, so Mathlib's real theory applies
(`HPart`, `complete_of_completeSpace`, `complete_of_complete`, `complete_finite`).

Gram–Schmidt over ℍ (`soler_seq_infinite`): the real inner product sees less than `B`, but a
vector `w` that is really orthogonal to an `ℍ`-subspace `S` is orthogonal for `B`
(`orth_of_real`): with `c = B(w, x)` one has `c·x ∈ S` and `Re B(w, c·x) = |c|²`. So with
`Sₙ = span_ℍ {f₀, …, fₙ₋₁}` and `wₙ = fₙ − (real orthogonal projection of fₙ on Sₙ)`, the
`wₙ` are mutually orthogonal for `B`, and rescaling by reals gives `B(eₙ, eₙ) = σ`.

Finally, from the hypothesis `SolerComplete` (Solèr's theorem over ℍ), Step 4 over ℍ:
`P` and `P′` are each definite and complete (`step5_complete`).
-/

namespace KreinLattice.HForm

open Quaternion

/-! ### Over any division ring with involution -/

section General

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable (B : HForm D E)

/-- A Solèr sequence in vectors: nonzero, mutually orthogonal `eₙ ∈ Q` with equal
`B(eₙ, eₙ)`. -/
def SolerSeqVec (Q : Submodule D E) (e : ℕ → E) : Prop :=
  (∀ n, e n ∈ Q ∧ e n ≠ 0) ∧ (∀ i j, i ≠ j → B (e i) (e j) = 0) ∧
    ∀ n, B (e n) (e n) = B (e 0) (e 0)

/-- `Q` is orthomodular: every `♯`-closed `X ≤ Q` satisfies `X + X^♯ = Q`, where
`X^♯ = Q ∩ X′`. -/
def OrthomodularIn (Q : Submodule D E) : Prop :=
  ∀ X ≤ Q, Q ⊓ B.perp (Q ⊓ B.perp X) = X → X ⊔ (Q ⊓ B.perp X) = Q

/-- An ordinary `P` is orthomodular: a `♯`-closed `X` is closed in `E`
(`X = P ∩ (X^♯)′`), so Step 1 (`sum_eq_P`) applies. -/
theorem complement_inside {P : Submodule D E} (hP : B.perp (B.perp P) = P)
    (hK1 : P ⊓ B.perp P = ⊥) (hOML : B.OMLin P) : B.OrthomodularIn P := by
  intro X hXP hX
  have hXc : B.perp (B.perp X) = X := by
    rw [← hX]
    exact B.meet_perp_closed hP _
  exact B.sum_eq_P hP hK1 hOML hXc hXP

end General

variable {E : Type*} [AddCommGroup E] [Module ℍ E] (B : HForm ℍ E)

/-! ### Definitions over ℍ -/

/-- `Q` is definite with sign `σ`: `σ·Re B(v, v) > 0` for every `v ≠ 0` in `Q`. -/
def DefiniteWith (Q : Submodule ℍ E) (σ : ℝ) : Prop :=
  ∀ v ∈ Q, v ≠ 0 → 0 < σ * (B v v).re

/-- `Q` is complete for `σ·B`: every Cauchy sequence in `Q` (for `σ·B(x − y, x − y)`) has a
limit in `Q`. -/
def Complete (Q : Submodule ℍ E) (σ : ℝ) : Prop :=
  ∀ x : ℕ → E, (∀ n, x n ∈ Q) →
    (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, σ * (B (x m - x n) (x m - x n)).re < ε) →
    ∃ v ∈ Q, ∀ ε > 0, ∃ N, ∀ n ≥ N, σ * (B (x n - v) (x n - v)).re < ε

/-- Solèr's theorem over ℍ, as a hypothesis: a definite orthomodular space with a Solèr
sequence is a Hilbert space, hence complete. M. P. Solèr, Comm. Algebra 23 (1995) 219–243;
Holland, Bull. AMS 32 (1995), Theorem 1.3 and the remark after it. -/
def SolerComplete : Prop :=
  ∀ (Q : Submodule ℍ E) (σ : ℝ), (σ = 1 ∨ σ = -1) → B.DefiniteWith Q σ →
    B.OrthomodularIn Q → (∃ e, B.SolerSeqVec Q e) → B.Complete Q σ

/-- The sign `σ = ±1` of a positive or negative definite `Q`. -/
theorem sign {Q : Submodule ℍ E}
    (h : (∀ v ∈ Q, v ≠ 0 → 0 < (B v v).re) ∨ (∀ v ∈ Q, v ≠ 0 → (B v v).re < 0)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ B.DefiniteWith Q σ := by
  rcases h with hpos | hneg
  · exact ⟨1, Or.inl rfl, fun v hv hv0 ↦ by simpa using hpos v hv hv0⟩
  · exact ⟨-1, Or.inr rfl, fun v hv hv0 ↦ by simpa using hneg v hv hv0⟩

/-- On a definite `Q`, `σ·Re B(v, v) ≥ 0` (also for `v = 0`). -/
theorem nonneg {Q : Submodule ℍ E} {σ : ℝ} (hd : B.DefiniteWith Q σ) {v : E}
    (hv : v ∈ Q) : 0 ≤ σ * (B v v).re := by
  by_cases h0 : v = 0
  · rw [h0, B.zero_left, Quaternion.re_zero, mul_zero]
  · exact (hd v hv h0).le

/-! ### `Q` as a real inner product space -/

/-- `Q` as a real inner product space: a type synonym of `Q` carrying the inner product
`σ·Re B`. -/
def HPart (Q : Submodule ℍ E) (σ : ℝ) (_hd : B.DefiniteWith Q σ) : Type _ := Q

namespace HPart

variable {B} {Q : Submodule ℍ E} {σ : ℝ} {hd : B.DefiniteWith Q σ}

instance : AddCommGroup (HPart B Q σ hd) := inferInstanceAs (AddCommGroup Q)
instance : Module ℍ (HPart B Q σ hd) := inferInstanceAs (Module ℍ Q)
/-- Real scalars act as the corresponding quaternions. -/
instance : Module ℝ (HPart B Q σ hd) := Module.compHom _ (algebraMap ℝ ℍ)
instance : IsScalarTower ℝ ℍ (HPart B Q σ hd) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- The underlying vector in `E`. -/
def vec (x : HPart B Q σ hd) : E := (show Q from x).val

/-- An element of `Q` as an element of `HPart`. -/
def ofV (x : Q) : HPart B Q σ hd := x

/-- The underlying vector lies in `Q`. -/
theorem vec_mem (x : HPart B Q σ hd) : x.vec ∈ Q := (show Q from x).property

@[simp] theorem vec_add (x y : HPart B Q σ hd) : (x + y).vec = x.vec + y.vec := rfl
@[simp] theorem vec_sub (x y : HPart B Q σ hd) : (x - y).vec = x.vec - y.vec := rfl
@[simp] theorem vec_smul (q : ℍ) (x : HPart B Q σ hd) : (q • x).vec = q • x.vec := rfl
@[simp] theorem vec_rsmul (r : ℝ) (x : HPart B Q σ hd) : (r • x).vec = (r : ℍ) • x.vec := rfl
@[simp] theorem vec_of (x : Q) : (ofV x : HPart B Q σ hd).vec = x := rfl

/-- `x.vec = 0` iff `x = 0`. -/
theorem vec_eq_zero {x : HPart B Q σ hd} : x.vec = 0 ↔ x = 0 :=
  Submodule.coe_eq_zero (x := (show Q from x))

/-- The real inner product `⟨x, y⟩ = σ·Re B(x, y)`. -/
instance core : InnerProductSpace.Core ℝ (HPart B Q σ hd) where
  inner x y := σ * (B x.vec y.vec).re
  conj_inner_symm x y := by
    rw [conj_trivial, B.herm' x.vec y.vec, Quaternion.re_star]
  re_inner_nonneg x := by
    rw [RCLike.re_to_real]
    exact B.nonneg hd x.vec_mem
  add_left x y z := by
    change σ * (B (x.vec + y.vec) z.vec).re = σ * (B x.vec z.vec).re + σ * (B y.vec z.vec).re
    rw [B.add_left, Quaternion.re_add, mul_add]
  smul_left x y r := by
    change σ * (B ((r : ℍ) • x.vec) y.vec).re = starRingEnd ℝ r * (σ * (B x.vec y.vec).re)
    rw [B.smul_left, Quaternion.coe_mul_eq_smul, Quaternion.re_smul, smul_eq_mul, conj_trivial]
    ring
  definite x h := by
    by_contra hx
    have hpos := hd x.vec x.vec_mem (fun h0 ↦ hx (vec_eq_zero.mp h0))
    change σ * (B x.vec x.vec).re = 0 at h
    linarith

noncomputable instance : NormedAddCommGroup (HPart B Q σ hd) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

noncomputable instance : InnerProductSpace ℝ (HPart B Q σ hd) :=
  InnerProductSpace.ofCore _

/-- The inner product is `σ·Re B`. -/
theorem inner_eq (x y : HPart B Q σ hd) : inner ℝ x y = σ * (B x.vec y.vec).re := rfl

/-- `‖x‖² = σ·Re B(x, x)`. -/
theorem norm_sq (x : HPart B Q σ hd) : ‖x‖ ^ 2 = σ * (B x.vec x.vec).re := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]

/-- `‖x‖ < ε` iff `σ·Re B(x, x) < ε²`. -/
theorem norm_lt_iff {x : HPart B Q σ hd} {ε : ℝ} (hε : 0 < ε) :
    ‖x‖ < ε ↔ σ * (B x.vec x.vec).re < ε ^ 2 := by
  rw [← norm_sq]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg x) hε.le two_ne_zero).symm

/-- Real orthogonality to an `ℍ`-subspace `S` implies `B`-orthogonality: with `c = B(w, x)`,
`c·x ∈ S` and `0 = Re B(w, c·x) = Re (c·c*) = |c|²`. -/
theorem orth_of_real (hσ : σ ≠ 0) {S : Submodule ℍ (HPart B Q σ hd)}
    {w : HPart B Q σ hd} (hw : ∀ x ∈ S, inner ℝ w x = 0) {x : HPart B Q σ hd} (hx : x ∈ S) :
    B w.vec x.vec = 0 := by
  set c := B w.vec x.vec with hc
  have h := hw (c • x) (S.smul_mem c hx)
  rw [inner_eq, vec_smul, B.smul_right, ← hc, Quaternion.self_mul_star,
    Quaternion.re_coe] at h
  exact Quaternion.normSq_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hσ)

end HPart

open HPart

/-! ### Completeness -/

/-- If `HPart` is a `CompleteSpace`, then `Q` is complete in the sense of `Complete`. -/
theorem complete_of_completeSpace {Q : Submodule ℍ E} {σ : ℝ} (hd : B.DefiniteWith Q σ)
    [CompleteSpace (HPart B Q σ hd)] : B.Complete Q σ := by
  intro x hx hcauchy
  let z : ℕ → HPart B Q σ hd := fun n ↦ ofV ⟨x n, hx n⟩
  -- a Cauchy sequence: use `ε²` in the hypothesis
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
  obtain ⟨N, hN⟩ := hv (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h := hN n hn
  rwa [dist_eq_norm, norm_lt_iff (Real.sqrt_pos.mpr hε), Real.sq_sqrt hε.le] at h

/-- Conversely, `Complete` makes `HPart` a `CompleteSpace`. -/
theorem complete_of_complete {Q : Submodule ℍ E} {σ : ℝ} (hd : B.DefiniteWith Q σ)
    (hv : B.Complete Q σ) : CompleteSpace (HPart B Q σ hd) := by
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro u hu
  rw [Metric.cauchySeq_iff] at hu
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

/-- A finite-dimensional `Q` is complete: it is finite-dimensional over ℝ as well. -/
theorem complete_finite {Q : Submodule ℍ E} {σ : ℝ} (hd : B.DefiniteWith Q σ)
    [FiniteDimensional ℍ Q] : B.Complete Q σ := by
  have : Module.Finite ℍ (HPart B Q σ hd) := inferInstanceAs (Module.Finite ℍ Q)
  have : FiniteDimensional ℝ (HPart B Q σ hd) := Module.Finite.trans ℍ _
  have : CompleteSpace (HPart B Q σ hd) := FiniteDimensional.completeSpace ℝ _
  exact B.complete_of_completeSpace hd

/-! ### Gram–Schmidt over ℍ -/

/-- Gram–Schmidt over ℍ: an infinite-dimensional `Q`, definite with sign `σ = ±1`, contains a
Solèr sequence with `B(eₙ, eₙ) = σ`. Take `f₀, f₁, …` linearly independent over ℍ,
`Sₙ = span_ℍ {f₀, …, fₙ₋₁}`, `wₙ = fₙ − pₙ` with `pₙ` the real orthogonal projection of `fₙ`
on `Sₙ`, and `eₙ = wₙ / ‖wₙ‖`. -/
theorem soler_seq_infinite {Q : Submodule ℍ E} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hd : B.DefiniteWith Q σ) (hinf : ¬ FiniteDimensional ℍ Q) : ∃ e, B.SolerSeqVec Q e := by
  let V := HPart B Q σ hd
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  -- a basis of `V` over ℍ, which is infinite
  let b := Module.Basis.ofVectorSpace ℍ V
  have : Infinite (Module.Basis.ofVectorSpaceIndex ℍ V) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact hinf (Module.Finite.of_basis b)
  -- an injective sequence of basis vectors
  let f : ℕ → V := fun n ↦ b (Infinite.natEmbedding _ n)
  have hf : LinearIndependent ℍ f :=
    b.linearIndependent.comp _ (Infinite.natEmbedding _).injective
  -- `Sₙ = span_ℍ {f₀, …, fₙ₋₁}`, and `Kₙ` the same subspace over ℝ
  let S : ℕ → Submodule ℍ V := fun n ↦ Submodule.span ℍ (f '' Set.Iio n)
  let K : ℕ → Submodule ℝ V := fun n ↦ (S n).restrictScalars ℝ
  have hS_mono : ∀ {k n}, k ≤ n → S k ≤ S n := fun hkn ↦
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hkn))
  have hK : ∀ n, FiniteDimensional ℝ (K n) := fun n ↦
    Module.Finite.iff_fg.mpr
      ((Submodule.fg_span ((Set.finite_Iio n).image f)).restrictScalars (R := ℝ))
  -- the orthogonal projection `pₙ` of `fₙ` on `Kₙ`
  have hproj : ∀ n, ∃ p ∈ K n, ∀ x ∈ K n, inner ℝ (f n - p) x = 0 := by
    intro n
    have := hK n
    exact ⟨(K n).starProjection (f n), (K n).starProjection_apply_mem _,
      fun x hx ↦ Submodule.starProjection_inner_eq_zero (K := K n) (f n) x hx⟩
  choose p hpK hpO using hproj
  let w : ℕ → V := fun n ↦ f n - p n
  -- `wₙ` is `B`-orthogonal to `Sₙ`
  have hwO : ∀ n, ∀ x ∈ S n, B (w n).vec x.vec = 0 := fun n x hx ↦
    orth_of_real hσ0 (fun y hy ↦ hpO n y hy) hx
  -- `wₖ ∈ Sₙ` for `k < n`
  have hwS : ∀ {k n}, k < n → w k ∈ S n := by
    intro k n hkn
    refine (S n).sub_mem (Submodule.subset_span ⟨k, hkn, rfl⟩) ?_
    exact hS_mono hkn.le (hpK k)
  -- `wₙ ≠ 0`, otherwise `fₙ ∈ Sₙ`
  have hw0 : ∀ n, w n ≠ 0 := by
    intro n h0
    have hfn : f n ∈ S n := by
      rw [sub_eq_zero.mp h0]
      exact hpK n
    exact hf.notMem_span_image (s := Set.Iio n) (lt_irrefl n) hfn
  -- normalize: `eₙ = ‖wₙ‖⁻¹ • wₙ`
  let e : ℕ → V := fun n ↦ (‖w n‖⁻¹ : ℝ) • w n
  have he1 : ∀ n, ‖e n‖ = 1 := by
    intro n
    change ‖(‖w n‖⁻¹ : ℝ) • w n‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw0 n))]
  have heS : ∀ {k n}, k < n → e k ∈ S n := fun hkn ↦
    (S _).smul_mem ((‖w _‖⁻¹ : ℝ) : ℍ) (hwS hkn)
  -- orthogonality for `k < n`: `B(eₙ, eₖ) = ‖wₙ‖⁻¹·B(wₙ, eₖ) = 0`
  have horth : ∀ {k n}, k < n → B (e n).vec (e k).vec = 0 := by
    intro k n hkn
    change B (((‖w n‖⁻¹ : ℝ) : ℍ) • (w n).vec) (e k).vec = 0
    rw [B.smul_left, hwO n (e k) (heS hkn), mul_zero]
  -- length: `B(eₙ, eₙ) = σ`, from `σ·Re B(eₙ, eₙ) = ‖eₙ‖² = 1`
  have hlen : ∀ n, B (e n).vec (e n).vec = (σ : ℍ) := by
    intro n
    have h1 := norm_sq (e n)
    rw [he1 n, one_pow] at h1
    have hre : (B (e n).vec (e n).vec).re = σ := by
      rcases hσ with rfl | rfl <;> linarith
    rw [B.real, hre]
  refine ⟨fun n ↦ (e n).vec, fun n ↦ ⟨(e n).vec_mem, ?_⟩, fun i j hij ↦ ?_, fun n ↦ ?_⟩
  · intro h0
    have := he1 n
    rw [vec_eq_zero.mp h0, norm_zero] at this
    exact zero_ne_one this
  · rcases lt_or_gt_of_ne hij with h | h
    · exact (B.orth_symm).mp (horth h)
    · exact horth h
  · change B (e n).vec (e n).vec = B (e 0).vec (e 0).vec
    rw [hlen n, hlen 0]

/-! ### Step 4 over ℍ: `P` and `P′` are complete -/

/-- A definite orthomodular `Q` is complete: trivially if finite-dimensional; otherwise
Gram–Schmidt gives a Solèr sequence and Solèr's theorem (`hS`) applies. -/
theorem complete_of_soler (hS : B.SolerComplete) {Q : Submodule ℍ E} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hd : B.DefiniteWith Q σ) (hOM : B.OrthomodularIn Q) :
    B.Complete Q σ := by
  by_cases hfin : FiniteDimensional ℍ Q
  · exact B.complete_finite hd
  · exact hS Q σ hσ hd hOM (B.soler_seq_infinite hσ hd hfin)

/-- Step 4 over ℍ: for a non-degenerate `B` and a closed `P` with K1 and K2 there are signs
`σ, τ = ±1` such that `P` is definite and complete for `σ·B` and `P′` for `τ·B`, given
Solèr's theorem (`hS`). -/
theorem step5_complete (hN : B.NonDegenerate) {P : Submodule ℍ E}
    (hP : B.perp (B.perp P) = P) (hK1 : P ⊓ B.perp P = ⊥)
    (hOML : B.OMLin P) (hOML' : B.OMLin (B.perp P)) (hS : B.SolerComplete) :
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ B.DefiniteWith P σ ∧ B.Complete P σ) ∧
    (∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ B.DefiniteWith (B.perp P) τ ∧ B.Complete (B.perp P) τ) := by
  have hK1' : B.perp P ⊓ B.perp (B.perp P) = ⊥ := by rw [hP, inf_comm, hK1]
  -- the signs
  obtain ⟨hdefP, hdefP'⟩ := B.step5_definite hN hP hK1 hOML hOML'
  obtain ⟨σ, hσ, hσP⟩ := B.sign hdefP
  obtain ⟨τ, hτ, hτP'⟩ := B.sign hdefP'
  -- `P` and `P′` are orthomodular by Step 1
  have hOM := B.complement_inside hP hK1 hOML
  have hOM' := B.complement_inside (B.perp_perp_perp P) hK1' hOML'
  exact ⟨⟨σ, hσ, hσP, B.complete_of_soler hS hσ hσP hOM⟩,
    ⟨τ, hτ, hτP', B.complete_of_soler hS hτ hτP' hOM'⟩⟩

end KreinLattice.HForm
