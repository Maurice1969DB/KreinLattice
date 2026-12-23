import KreinLattice.Amemiya.Shift

/-!
# Amemiya–Araki, part 2: the rotation lemma

Given `y ∈ S`, positive `ηₖ` with `Σ ηₖ² = ‖y‖²`, and an orthonormal sequence `zₖ` orthogonal
to `y`, there is an orthonormal sequence `uₖ` in `span {y, z₀, z₁, …}` with `y = Σ ηₖ uₖ`
(the sum taken in the completion `Ŝ`).

Construction: with tails `ρₙ = √(Σ_{k≥n} ηₖ²)` we have `ρ₀ = ‖y‖` and
`ρₙ² = ηₙ² + ρₙ₊₁²`. With `c = ηₙ/ρₙ` and `s = ρₙ₊₁/ρₙ` (so `c² + s² = 1`) we rotate in the
plane of `gₙ` and `zₙ`:

  `g₀ = y/‖y‖`,  `uₙ = c gₙ + s zₙ`,  `gₙ₊₁ = s gₙ − c zₙ`.

The `gₙ` are unit vectors orthogonal to `zⱼ` (`j ≥ n`), the `uₙ` are orthonormal, and
`y = Σ_{k<n} ηₖ uₖ + ρₙ gₙ`. Since `ρₙ → 0`, `y = Σ ηₖ uₖ`.
-/

namespace KreinLattice.Amemiya

open UniformSpace (Completion)
open UniformSpace.Completion
open Filter Topology

variable {𝕜 S : Type*} [RCLike 𝕜] [NormedAddCommGroup S] [InnerProductSpace 𝕜 S]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- The embedding into the completion commutes with finite sums. -/
theorem coe_sum (f : ℕ → S) (n : ℕ) :
    ((∑ k ∈ Finset.range n, f k : S) : Completion S) =
      ∑ k ∈ Finset.range n, (f k : Completion S) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, Finset.sum_range_zero, coe_zero]
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, coe_add, ih]

/-- An orthonormal sequence stays orthonormal in the completion. -/
theorem orthonormal_coe {u : ℕ → S} (hu : Orthonormal 𝕜 u) :
    Orthonormal 𝕜 (fun k ↦ (u k : Completion S)) := by
  have := hu.comp_linearIsometry (toComplₗᵢ (𝕜 := 𝕜) (E := S))
  simpa [Function.comp_def, coe_toComplₗᵢ] using this

/-- **Rotation lemma.** If all `ηₖ > 0`, `Σ ηₖ² = ‖y‖²` and `z` is orthonormal and orthogonal
to `y`, then `y = Σ ηₖ uₖ` for an orthonormal sequence `u` in `span {y, z}`. -/
theorem rotate {y : S} {η : ℕ → ℝ} (hpos : ∀ k, 0 < η k)
    (hs : HasSum (fun k ↦ η k ^ 2) (‖y‖ ^ 2)) {z : ℕ → S} (hz : Orthonormal 𝕜 z)
    (hzy : ∀ k, ⟪z k, y⟫ = 0) :
    ∃ u : ℕ → S, Orthonormal 𝕜 u ∧
      (∀ k, u k ∈ Submodule.span 𝕜 (insert y (Set.range z))) ∧
      HasSum (fun k ↦ (η k : 𝕜) • (u k : Completion S)) (y : Completion S) := by
  /- The tails `ρₙ`. -/
  have hsum : Summable (fun k ↦ η k ^ 2) := hs.summable
  have hsumn : ∀ n, Summable (fun k ↦ η (k + n) ^ 2) := fun n ↦
    (summable_nat_add_iff n).2 hsum
  have htpos : ∀ n, 0 < ∑' k, η (k + n) ^ 2 := fun n ↦
    (hsumn n).tsum_pos (fun k ↦ sq_nonneg _) 0 (pow_pos (hpos _) 2)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ρ = fun n ↦ Real.sqrt (∑' k, η (k + n) ^ 2) := ⟨_, rfl⟩
  have hρpos : ∀ n, 0 < ρ n := fun n ↦ by rw [hρ]; exact Real.sqrt_pos.2 (htpos n)
  have hρ2 : ∀ n, ρ n ^ 2 = ∑' k, η (k + n) ^ 2 := fun n ↦ by
    rw [hρ]; exact Real.sq_sqrt (htpos n).le
  have hrec : ∀ n, ρ n ^ 2 = η n ^ 2 + ρ (n + 1) ^ 2 := fun n ↦ by
    rw [hρ2, hρ2, (hsumn n).tsum_eq_zero_add, zero_add]
    congr 1
    exact tsum_congr fun k ↦ by rw [show k + 1 + n = k + (n + 1) by omega]
  have hρ0 : ρ 0 = ‖y‖ := by
    rw [hρ]
    change Real.sqrt (∑' k, η (k + 0) ^ 2) = ‖y‖
    simp only [add_zero]
    rw [hs.tsum_eq, Real.sqrt_sq (norm_nonneg y)]
  have hρlim : Tendsto ρ atTop (𝓝 0) := by
    rw [hρ]
    have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_sum_nat_add fun k ↦ η k ^ 2)
    simpa [Function.comp_def, Real.sqrt_zero] using this
  /- The rotation angles: `c = ηₙ/ρₙ`, `s = ρₙ₊₁/ρₙ`. -/
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun n ↦ η n / ρ n := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s : ℕ → ℝ, s = fun n ↦ ρ (n + 1) / ρ n := ⟨_, rfl⟩
  have hcs : ∀ n, ((c n : ℝ) : 𝕜) ^ 2 + ((s n : ℝ) : 𝕜) ^ 2 = 1 := fun n ↦ by
    have h0 := (hρpos n).ne'
    have : c n ^ 2 + s n ^ 2 = 1 := by
      rw [hc, hsd]; field_simp; nlinarith [hrec n]
    exact_mod_cast this
  have hk1 : ∀ n, ((η n : ℝ) : 𝕜) * c n + (ρ (n + 1) : 𝕜) * s n = ρ n := fun n ↦ by
    have h0 := (hρpos n).ne'
    have : η n * c n + ρ (n + 1) * s n = ρ n := by
      rw [hc, hsd]; field_simp; nlinarith [hrec n]
    exact_mod_cast this
  have hk2 : ∀ n, ((η n : ℝ) : 𝕜) * s n = (ρ (n + 1) : 𝕜) * c n := fun n ↦ by
    have : η n * s n = ρ (n + 1) * c n := by rw [hc, hsd]; ring
    exact_mod_cast this
  /- The sequences `g` and `u`. -/
  obtain ⟨g, hg0, hgs⟩ : ∃ g : ℕ → S, g 0 = ((ρ 0 : 𝕜))⁻¹ • y ∧
      ∀ n, g (n + 1) = (s n : 𝕜) • g n - (c n : 𝕜) • z n :=
    ⟨fun n ↦ Nat.rec (((ρ 0 : 𝕜))⁻¹ • y) (fun n gn ↦ (s n : 𝕜) • gn - (c n : 𝕜) • z n) n,
      rfl, fun _ ↦ rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → S, ∀ n, u n = (c n : 𝕜) • g n + (s n : 𝕜) • z n :=
    ⟨_, fun _ ↦ rfl⟩
  have hzz : ∀ i j, ⟪z i, z j⟫ = if i = j then 1 else 0 := orthonormal_iff_ite.1 hz
  have hyz : ∀ j, ⟪y, z j⟫ = 0 := fun j ↦ inner_eq_zero_symm.1 (hzy j)
  -- `gₙ ⊥ zⱼ` for `j ≥ n`
  have hgz : ∀ n j, n ≤ j → ⟪g n, z j⟫ = 0 := by
    intro n
    induction n with
    | zero => intro j _; rw [hg0, inner_smul_left, hyz, mul_zero]
    | succ n ih =>
      intro j hj
      rw [hgs, inner_sub_left, inner_smul_left, inner_smul_left, ih j (by omega), hzz,
        ite_eq_right (by omega), mul_zero, mul_zero, sub_zero]
  -- `‖gₙ‖ = 1`
  have hgg : ∀ n, ⟪g n, g n⟫ = 1 := by
    intro n
    induction n with
    | zero =>
      have hy0 : (‖y‖ : 𝕜) ≠ 0 := by rw [← hρ0]; exact_mod_cast (hρpos 0).ne'
      rw [hg0, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hρ0, map_inv₀,
        RCLike.conj_ofReal]
      field_simp
    | succ n ih =>
      rw [hgs]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_ofReal, ih, hgz n n le_rfl, inner_eq_zero_symm.1 (hgz n n le_rfl), hzz,
        ite_true]
      linear_combination hcs n
  -- `uₙ ⊥ zⱼ` for `j > n`
  have huz : ∀ n j, n < j → ⟪u n, z j⟫ = 0 := fun n j hj ↦ by
    rw [hu, inner_add_left, inner_smul_left, inner_smul_left, hgz n j hj.le, hzz,
      ite_eq_right hj.ne, mul_zero, mul_zero, add_zero]
  -- `uₙ ⊥ gₘ` for `m > n`
  have hug : ∀ n m, n + 1 ≤ m → ⟪u n, g m⟫ = 0 := by
    intro n m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rw [hu, hgs]
      simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_ofReal, hgg, hgz n n le_rfl, inner_eq_zero_symm.1 (hgz n n le_rfl), hzz,
        ite_true]
      ring
    | succ m hm ih =>
      rw [hgs, inner_sub_right, inner_smul_right, inner_smul_right, ih, huz n m (by omega),
        mul_zero, mul_zero, sub_zero]
  -- `u` is orthonormal
  have hlt : ∀ i j, i < j → ⟪u i, u j⟫ = 0 := fun i j hij ↦ by
    rw [hu j, inner_add_right, inner_smul_right, inner_smul_right, hug i j hij,
      huz i j hij, mul_zero, mul_zero, add_zero]
  have huu : Orthonormal 𝕜 u := by
    rw [orthonormal_iff_ite]
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [ite_eq_right hij.ne, hlt i j hij]
    · rw [ite_eq_left rfl, hu]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_ofReal, hgg, hgz i i le_rfl, inner_eq_zero_symm.1 (hgz i i le_rfl), hzz,
        ite_true]
      linear_combination hcs i
    · rw [ite_eq_right hij.ne', inner_eq_zero_symm.1 (hlt j i hij)]
  /- Everything lies in `span {y, z}`. -/
  set V := Submodule.span 𝕜 (insert y (Set.range z))
  have hyV : y ∈ V := Submodule.subset_span (Set.mem_insert _ _)
  have hzV : ∀ k, z k ∈ V := fun k ↦ Submodule.subset_span (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
  have hgV : ∀ n, g n ∈ V := by
    intro n
    induction n with
    | zero => rw [hg0]; exact V.smul_mem _ hyV
    | succ n ih => rw [hgs]; exact V.sub_mem (V.smul_mem _ ih) (V.smul_mem _ (hzV n))
  have huV : ∀ n, u n ∈ V := fun n ↦ by
    rw [hu]; exact V.add_mem (V.smul_mem _ (hgV n)) (V.smul_mem _ (hzV n))
  /- Partial sums: `y = Σ_{k<n} ηₖ uₖ + ρₙ gₙ`. -/
  have hpart : ∀ n, ∑ k ∈ Finset.range n, (η k : 𝕜) • u k = y - (ρ n : 𝕜) • g n := by
    intro n
    induction n with
    | zero =>
      rw [Finset.sum_range_zero, hg0, smul_smul,
        mul_inv_cancel₀ (by exact_mod_cast (hρpos 0).ne'), one_smul, sub_self]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hgs, hu]
      simp only [smul_add, smul_sub, smul_smul]
      rw [hk2, ← hk1, add_smul]
      abel
  have hgnorm : ∀ n, ‖g n‖ = 1 := fun n ↦ by
    have h := hgg n
    rw [inner_self_eq_norm_sq_to_K] at h
    have h2 : ‖g n‖ ^ 2 = 1 := by exact_mod_cast h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  have hlim : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (η k : 𝕜) • u k) atTop (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have e : ∀ n, ‖∑ k ∈ Finset.range n, (η k : 𝕜) • u k - y‖ = ρ n := fun n ↦ by
      rw [hpart, sub_sub_cancel_left, norm_neg, norm_smul, hgnorm, mul_one,
        RCLike.norm_ofReal, abs_of_pos (hρpos n)]
    simp_rw [e]
    exact hρlim
  /- In the completion the series is summable, with sum `y`. -/
  have hlim' : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (η k : 𝕜) • (u k : Completion S))
      atTop (𝓝 (y : Completion S)) := by
    have := ((continuous_coe S).tendsto y).comp hlim
    convert this using 1
    funext n
    rw [Function.comp_apply, coe_sum]
    simp only [coe_smul]
  have hsm : Summable fun k ↦ (η k : 𝕜) • (u k : Completion S) := by
    have := ((orthonormal_coe huu).orthogonalFamily.summable_iff_norm_sq_summable
      (fun k ↦ (η k : 𝕜))).2 (by simpa [RCLike.norm_ofReal, sq_abs] using hsum)
    simpa using this
  refine ⟨u, huu, huV, ?_⟩
  have h := hsm.hasSum
  rwa [tendsto_nhds_unique hsm.hasSum.tendsto_sum_nat hlim'] at h

end KreinLattice.Amemiya
