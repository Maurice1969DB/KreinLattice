import KreinLattice.Amemiya.Rotate

/-!
# Amemiya–Araki, part 3: a vector of the completion as a series in `S`

If `x ∈ Ŝ` does not lie in `S`, there is an orthonormal sequence `eₖ` in `S` with
`x = Σ ⟨eₖ, x⟩ eₖ` and all `⟨eₖ, x⟩ ≠ 0` (`gram`).

The `eₖ` are chosen greedily. After `e₀, …, eₘ₋₁` the remainder
`rₘ = x − Σ_{k<m} ⟨eₖ, x⟩ eₖ` is nonzero (otherwise `x ∈ S`). Choose a unit vector `eₘ ∈ S`
orthogonal to the previous ones with `|⟨eₘ, x⟩| ≥ ‖rₘ‖/2` (`pick`: a vector of `S` close to `rₘ`,
minus its projection, normalized). Then `‖rₘ₊₁‖² = ‖rₘ‖² − |⟨eₘ, x⟩|² ≤ ¾ ‖rₘ‖²`, so `rₘ → 0`.

(Mathlib's Gram–Schmidt process allows zero vectors; the greedy choice avoids them.)
-/

namespace KreinLattice.Amemiya

open UniformSpace (Completion)
open UniformSpace.Completion
open Filter Topology

variable {𝕜 : Type*} [RCLike 𝕜]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

section Proj

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

variable (𝕜) in
/-- `g` is orthonormal on the first `m` indices. -/
def OrthoComplete (g : ℕ → F) (m : ℕ) : Prop :=
  ∀ i < m, ∀ j < m, ⟪g i, g j⟫ = if i = j then (1 : 𝕜) else 0

/-- `w − Pw` is orthogonal to `g₀, …, gₘ₋₁`, where `P` is the projection onto their span. -/
theorem proj_perp {g : ℕ → F} {m : ℕ} (hg : OrthoComplete 𝕜 g m) (w : F) :
    ∀ k < m, ⟪g k, w - ∑ j ∈ Finset.range m, ⟪g j, w⟫ • g j⟫ = 0 := by
  intro k hk
  rw [inner_sub_right, inner_sum]
  simp only [inner_smul_right]
  rw [Finset.sum_eq_single k]
  · rw [hg k hk k hk, ite_eq_left rfl, mul_one, sub_self]
  · intro j hj hjk
    rw [hg k hk j (Finset.mem_range.1 hj), ite_eq_right (Ne.symm hjk), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 hk) h

/-- Finite Bessel inequality: `‖w − Pw‖ ≤ ‖w‖`. -/
theorem proj_le {g : ℕ → F} {m : ℕ} (hg : OrthoComplete 𝕜 g m) (w : F) :
    ‖w - ∑ j ∈ Finset.range m, ⟪g j, w⟫ • g j‖ ≤ ‖w‖ := by
  set P := ∑ j ∈ Finset.range m, ⟪g j, w⟫ • g j with hP
  have h0 : ⟪w - P, P⟫ = 0 := by
    rw [hP, inner_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [inner_smul_right, inner_eq_zero_symm.1 (proj_perp hg w j (Finset.mem_range.1 hj)),
      mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (w - P) P h0
  rw [sub_add_cancel] at h
  nlinarith [norm_nonneg (w - P), norm_nonneg P, norm_nonneg w]

end Proj

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace 𝕜 S]

/-- **The choice step.** If `f` is orthonormal on the first `m` indices and the remainder
`r = x − Σ_{k<m} ⟨fₖ, x⟩ fₖ` is nonzero, there is a unit vector `e ∈ S` orthogonal to
`f₀, …, fₘ₋₁` with `‖r‖ ≤ 2 |⟨e, x⟩|`. -/
theorem pick {m : ℕ} {f : ℕ → S} (hf : OrthoComplete 𝕜 f m) {x : Completion S}
    (hr : x - ∑ k ∈ Finset.range m, ⟪(f k : Completion S), x⟫ • (f k : Completion S) ≠ 0) :
    ∃ e : S, ‖e‖ = 1 ∧ (∀ k < m, ⟪f k, e⟫ = 0) ∧
      ‖x - ∑ k ∈ Finset.range m, ⟪(f k : Completion S), x⟫ • (f k : Completion S)‖ ≤
        2 * ‖⟪(e : Completion S), x⟫‖ := by
  set r := x - ∑ k ∈ Finset.range m, ⟪(f k : Completion S), x⟫ • (f k : Completion S)
    with hrdef
  have hf' : OrthoComplete 𝕜 (fun k ↦ (f k : Completion S)) m := fun i hi j hj ↦ by
    rw [inner_coe]; exact hf i hi j hj
  have hrperp : ∀ k < m, ⟪(f k : Completion S), r⟫ = 0 := proj_perp hf' x
  have hr0 : 0 < ‖r‖ := norm_pos_iff.2 hr
  -- `s ∈ S` close to `r`
  obtain ⟨s, hs⟩ := denseRange_coe.exists_dist_lt r (by positivity : 0 < ‖r‖ / 4)
  rw [dist_eq_norm, norm_sub_rev] at hs
  -- `s′ = s` minus its projection; `t = s′` in `Ŝ`
  obtain ⟨s', hs'⟩ : ∃ s' : S, s' = s - ∑ j ∈ Finset.range m, ⟪f j, s⟫ • f j := ⟨_, rfl⟩
  have hs'perp : ∀ k < m, ⟪f k, s'⟫ = 0 := by rw [hs']; exact proj_perp hf s
  have ht : (s' : Completion S) - r = ((s : Completion S) - r) -
      ∑ j ∈ Finset.range m, ⟪(f j : Completion S), (s : Completion S) - r⟫ •
        (f j : Completion S) := by
    have e1 : ∀ j ∈ Finset.range m,
        ⟪(f j : Completion S), (s : Completion S) - r⟫ • (f j : Completion S) =
          ((⟪f j, s⟫ • f j : S) : Completion S) := fun j hj ↦ by
      rw [inner_sub_right, hrperp j (Finset.mem_range.1 hj), sub_zero, inner_coe, coe_smul]
    rw [Finset.sum_congr rfl e1, ← coe_sum (fun j ↦ ⟪f j, s⟫ • f j), hs', coe_sub]
    abel
  have htr : ‖(s' : Completion S) - r‖ < ‖r‖ / 4 := by
    rw [ht]; exact (proj_le hf' _).trans_lt hs
  set t := (s' : Completion S) with htd
  have ht1 : ‖r‖ * 3 / 4 < ‖t‖ := by
    have h1 := norm_sub_norm_le r t
    have h2 : ‖r - t‖ = ‖t - r‖ := norm_sub_rev r t
    linarith
  have ht2 : ‖t‖ ≤ ‖r‖ * 5 / 4 := by
    have := norm_sub_norm_le t r
    linarith
  have htpos : 0 < ‖t‖ := by linarith
  -- `|⟨t, r⟩| ≥ ¾ ‖r‖²`
  have hinner : ‖r‖ ^ 2 * 3 / 4 ≤ ‖⟪t, r⟫‖ := by
    have h1 : ⟪t, r⟫ = ⟪r, r⟫ + ⟪t - r, r⟫ := by rw [inner_sub_left t r r, add_sub_cancel]
    have h2 : ‖⟪r, r⟫‖ = ‖r‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
    have h3 : ‖⟪t - r, r⟫‖ ≤ ‖t - r‖ * ‖r‖ := norm_inner_le_norm _ _
    have h4 := norm_sub_le (⟪r, r⟫ + ⟪t - r, r⟫) ⟪t - r, r⟫
    rw [add_sub_cancel_right, h2] at h4
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_right htr.le (norm_nonneg r)]
  -- `⟨t, x⟩ = ⟨t, r⟩`, since `t` is orthogonal to the `fₖ`
  have htx : ⟪t, x⟫ = ⟪t, r⟫ := by
    have : ⟪t, x - r⟫ = 0 := by
      rw [hrdef, sub_sub_cancel, inner_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [inner_smul_right, htd, inner_coe,
        inner_eq_zero_symm.1 (hs'perp k (Finset.mem_range.1 hk)), mul_zero]
    rw [inner_sub_right, sub_eq_zero] at this
    exact this
  have hs'n : ‖s'‖ = ‖t‖ := (norm_coe s').symm
  refine ⟨((‖s'‖ : 𝕜))⁻¹ • s', ?_, fun k hk ↦ ?_, ?_⟩
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
      inv_mul_cancel₀ (by rw [hs'n]; exact htpos.ne')]
  · rw [inner_smul_right, hs'perp k hk, mul_zero]
  · rw [coe_smul, inner_smul_left, map_inv₀, RCLike.conj_ofReal, ← htd, htx, norm_mul, norm_inv,
      RCLike.norm_ofReal, abs_norm, hs'n,
      show 2 * (‖t‖⁻¹ * ‖⟪t, r⟫‖) = (2 * ‖⟪t, r⟫‖) / ‖t‖ by ring, le_div_iff₀ htpos]
    nlinarith

/-! ### The remainder -/

variable (𝕜) in
/-- The remainder after `n` steps along `g`: `rₙ = x − Σ_{k<n} ⟨gₖ, x⟩ gₖ`. -/
noncomputable def rest (g : ℕ → S) (x : Completion S) (n : ℕ) : Completion S :=
  x - ∑ k ∈ Finset.range n, ⟪(g k : Completion S), x⟫ • (g k : Completion S)

/-- If `x ∉ S`, no remainder vanishes. -/
theorem rest_ne {x : Completion S} (hx : ∀ s : S, (s : Completion S) ≠ x) (g : ℕ → S)
    (n : ℕ) : rest 𝕜 g x n ≠ 0 := by
  intro h
  apply hx (∑ k ∈ Finset.range n, ⟪(g k : Completion S), x⟫ • g k)
  rw [coe_sum]
  simp only [coe_smul]
  exact (sub_eq_zero.1 h).symm

/-- Pythagoras for one step: `‖rₙ₊₁‖² = ‖rₙ‖² − |⟨gₙ, x⟩|²` for orthonormal `g`. -/
theorem rest_step {g : ℕ → S} (hg : Orthonormal 𝕜 g) (x : Completion S) (n : ℕ) :
    ‖rest 𝕜 g x (n + 1)‖ ^ 2 = ‖rest 𝕜 g x n‖ ^ 2 - ‖⟪(g n : Completion S), x⟫‖ ^ 2 := by
  have hON' := orthonormal_coe hg
  set ξ := ⟪(g n : Completion S), x⟫ with hξ
  have her : ⟪(g n : Completion S), rest 𝕜 g x n⟫ = ξ := by
    rw [rest, inner_sub_right, inner_sum]
    rw [Finset.sum_eq_zero fun k hk ↦ by
      rw [inner_smul_right, inner_coe, orthonormal_iff_ite.1 hg n k,
        ite_eq_right (Finset.mem_range.1 hk).ne', mul_zero], sub_zero]
  have hstep : rest 𝕜 g x (n + 1) = rest 𝕜 g x n - ξ • (g n : Completion S) := by
    simp only [rest, Finset.sum_range_succ]; abel
  rw [hstep, @norm_sub_sq 𝕜, inner_smul_right, ← inner_conj_symm, her, RCLike.mul_conj,
    norm_smul, hON'.1 n, mul_one]
  simp only [← RCLike.ofReal_pow, RCLike.ofReal_re]
  ring

/-- If the remainders tend to `0`, then `x = Σ ⟨gₖ, x⟩ gₖ` (for orthonormal `g`). -/
theorem sum_of_rest {g : ℕ → S} (hg : Orthonormal 𝕜 g) {x : Completion S}
    (h : Tendsto (fun n ↦ ‖rest 𝕜 g x n‖) atTop (𝓝 0)) :
    HasSum (fun k ↦ ⟪(g k : Completion S), x⟫ • (g k : Completion S)) x := by
  have hON' := orthonormal_coe hg
  have hlim : Tendsto (fun m ↦ ∑ k ∈ Finset.range m,
      ⟪(g k : Completion S), x⟫ • (g k : Completion S)) atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have e1 : ∀ m, ‖∑ k ∈ Finset.range m, ⟪(g k : Completion S), x⟫ • (g k : Completion S)
        - x‖ = ‖rest 𝕜 g x m‖ := fun m ↦ by rw [rest, norm_sub_rev]
    simp_rw [e1]
    exact h
  have hsm : Summable fun k ↦ ⟪(g k : Completion S), x⟫ • (g k : Completion S) := by
    have := (hON'.orthogonalFamily.summable_iff_norm_sq_summable
      (fun k ↦ ⟪(g k : Completion S), x⟫)).2 (hON'.inner_products_summable x)
    simpa using this
  have h' := hsm.hasSum
  rwa [tendsto_nhds_unique hsm.hasSum.tendsto_sum_nat hlim] at h'

/-- **`x` as a series.** If `x ∈ Ŝ` does not lie in `S`, there is an orthonormal sequence `e`
in `S` with `x = Σ ⟨eₖ, x⟩ eₖ` and all `⟨eₖ, x⟩ ≠ 0`. -/
theorem gram {x : Completion S} (hx : ∀ s : S, (s : Completion S) ≠ x) :
    ∃ e : ℕ → S, Orthonormal 𝕜 e ∧ (∀ k, ⟪(e k : Completion S), x⟫ ≠ 0) ∧
      HasSum (fun k ↦ ⟪(e k : Completion S), x⟫ • (e k : Completion S)) x := by
  classical
  have hR : ∀ (m : ℕ) (f : ℕ → S), rest 𝕜 f x m ≠ 0 := fun m f ↦ rest_ne (𝕜 := 𝕜) hx f m
  -- the choice, and the families `F m` (the first `m` chosen vectors)
  let pickF : ℕ → (ℕ → S) → S := fun m f ↦
    if h : OrthoComplete 𝕜 f m then Classical.choose (pick h (hR m f)) else 0
  have hpickF : ∀ m f, OrthoComplete 𝕜 f m → ‖pickF m f‖ = 1 ∧ (∀ k < m, ⟪f k, pickF m f⟫ = 0) ∧
      ‖x - ∑ k ∈ Finset.range m, ⟪(f k : Completion S), x⟫ • (f k : Completion S)‖ ≤
        2 * ‖⟪(pickF m f : Completion S), x⟫‖ := fun m f h ↦ by
    have hd : pickF m f = Classical.choose (pick h (hR m f)) := dite_eq_left_of_eq_true (eq_true h)
    rw [hd]; exact Classical.choose_spec (pick h (hR m f))
  obtain ⟨F, hF0, hFs⟩ : ∃ F : ℕ → ℕ → S, F 0 = (fun _ ↦ 0) ∧
      ∀ m, F (m + 1) = Function.update (F m) m (pickF m (F m)) :=
    ⟨fun m ↦ Nat.rec (fun _ ↦ 0) (fun m Fm ↦ Function.update Fm m (pickF m Fm)) m,
      rfl, fun _ ↦ rfl⟩
  have hstab : ∀ m k, k < m → F (m + 1) k = F m k := fun m k hk ↦ by
    rw [hFs, Function.update_of_ne hk.ne]
  have hnew : ∀ m, F (m + 1) m = pickF m (F m) := fun m ↦ by
    rw [hFs, Function.update_self]
  -- `F m` is orthonormal on the first `m` indices
  have hinv : ∀ m, OrthoComplete 𝕜 (F m) m := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      obtain ⟨h1, hp, -⟩ := hpickF m (F m) ih
      have hval : ∀ i, i < m + 1 → i < m ∧ F (m + 1) i = F m i ∨ i = m := fun i hi ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact Or.inl ⟨h, hstab m i h⟩
        · exact Or.inr h
      have hee : ⟪pickF m (F m), pickF m (F m)⟫ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, h1]; simp
      intro i hi j hj
      rcases hval i hi with ⟨hi', ei⟩ | rfl <;> rcases hval j hj with ⟨hj', ej⟩ | rfl
      · rw [ei, ej]; exact ih i hi' j hj'
      · rw [ei, hnew, hp i hi', ite_eq_right hi'.ne]
      · rw [ej, hnew, inner_eq_zero_symm.1 (hp j hj'), ite_eq_right hj'.ne']
      · rw [hnew, hee, ite_eq_left rfl]
  -- the sequence `e`
  obtain ⟨e, he⟩ : ∃ e : ℕ → S, ∀ k, e k = F (k + 1) k := ⟨_, fun _ ↦ rfl⟩
  have hFe : ∀ m k, k < m → F m k = e k := by
    intro m
    induction m with
    | zero => intro k hk; omega
    | succ m ih =>
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      · rw [hstab m k h, ih k h]
      · rw [he]
  have hek : ∀ k, e k = pickF k (F k) := fun k ↦ by rw [he, hnew]
  have hON : Orthonormal 𝕜 e := by
    rw [orthonormal_iff_ite]
    intro i j
    have h := hinv (max i j + 1) i (by omega) j (by omega)
    rwa [hFe _ i (by omega), hFe _ j (by omega)] at h
  -- the remainders `rₘ = x − Σ_{k<m} ξₖ eₖ`
  set ξ : ℕ → 𝕜 := fun k ↦ ⟪(e k : Completion S), x⟫
  have hrF : ∀ m, rest 𝕜 e x m = rest 𝕜 (F m) x m := fun m ↦ by
    unfold rest
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hFe m k (Finset.mem_range.1 hk)]
  have hrsmall : ∀ m, ‖rest 𝕜 e x m‖ ≤ 2 * ‖ξ m‖ := fun m ↦ by
    rw [hrF]
    change _ ≤ 2 * ‖⟪(e m : Completion S), x⟫‖
    rw [hek m]; exact (hpickF m (F m) (hinv m)).2.2
  -- `‖rₘ₊₁‖² = ‖rₘ‖² − |ξₘ|² ≤ ¾ ‖rₘ‖²`, hence `rₘ → 0`
  have hshrink : ∀ m, ‖rest 𝕜 e x (m + 1)‖ ^ 2 ≤ 3 / 4 * ‖rest 𝕜 e x m‖ ^ 2 := fun m ↦ by
    have := hrsmall m
    nlinarith [rest_step hON x m, norm_nonneg (rest 𝕜 e x m), norm_nonneg (ξ m)]
  have hgeom : ∀ m, ‖rest 𝕜 e x m‖ ^ 2 ≤ (3 / 4) ^ m * ‖x‖ ^ 2 := by
    intro m
    induction m with
    | zero => simp [rest]
    | succ m ih =>
      rw [pow_succ (3 / 4 : ℝ) m]
      nlinarith [hshrink m]
  have hrlim : Tendsto (fun m ↦ ‖rest 𝕜 e x m‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ (3 / 4 : ℝ) ^ m * ‖x‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num)).mul_const (‖x‖ ^ 2)
    have hsq : Tendsto (fun m ↦ ‖rest 𝕜 e x m‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun m ↦ by positivity) hgeom h0
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
  refine ⟨e, hON, fun k h ↦ rest_ne (𝕜 := 𝕜) hx e k ?_, sum_of_rest hON hrlim⟩
  have := hrsmall k
  rw [show ξ k = 0 from h, norm_zero, mul_zero] at this
  exact norm_le_zero_iff.1 this

end KreinLattice.Amemiya
