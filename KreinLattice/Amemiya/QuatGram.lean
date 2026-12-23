import KreinLattice.Amemiya.Quat

/-!
# Amemiya–Araki over the quaternions, part 2: Gram–Schmidt in blocks of four

To an `ℍ`-orthonormal sequence `e` belongs the real orthonormal sequence
`g₄ₖ₊ₐ = βₐ eₖ` with `β = 1, i, j, k` (`block`). The `eₖ` are chosen greedily as in `gram`:
`eₘ` is a unit vector (really) orthogonal to the `4m` previous `g`'s, which is exactly
`ℍ`-orthogonality to `e₀, …, eₘ₋₁`. Per block the squared remainder shrinks by a factor `¾`;
within a block it does not grow.

Block `k` sums to `Σₐ ξ₄ₖ₊ₐ βₐ eₖ = cₖ eₖ` with `cₖ ∈ ℍ`. Absorbing the phase,
`vₖ = (cₖ/|cₖ|) eₖ` and `ηₖ = |cₖ| > 0` give `x = Σ ηₖ vₖ` (`gram_H`). The rest is as over
`ℂ`: even and odd halves, `core_H`, and completeness (`complete_H`).
-/

namespace KreinLattice.Amemiya

open UniformSpace (Completion)
open UniformSpace.Completion
open Quaternion Filter Topology

/-- The four units `1, i, j, k` of `ℍ` (`k` for all indices `≥ 3`). -/
def unitQ : ℕ → ℍ
  | 0 => 1
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | _ => ⟨0, 0, 0, 1⟩

/-- The units are orthonormal: `Re(βₐ βᵦ*) = δₐᵦ`. -/
theorem unitQ_re {a b : ℕ} (ha : a < 4) (hb : b < 4) :
    (unitQ a * star (unitQ b)).re = if a = b then 1 else 0 := by
  interval_cases a <;> interval_cases b <;> simp [unitQ]

/-- If `Re(β q) = 0` for all four units `β`, then `q = 0`. -/
theorem unitQ_zero {q : ℍ} (h : ∀ a < 4, (unitQ a * q).re = 0) : q = 0 := by
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  simp [unitQ] at h0 h1 h2 h3
  ext <;> simp [h0, h1, h2, h3]

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [Module ℍ S]
  [IsScalarTower ℝ ℍ S] {C : HForm ℍ S}

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- The block sequence of `e`: `g₄ₖ₊ₐ = βₐ eₖ`. -/
def block (e : ℕ → S) (n : ℕ) : S := unitQ (n % 4) • e (n / 4)

omit [IsScalarTower ℝ ℍ S] in
/-- If `e` is `ℍ`-orthonormal on the first `m` indices, its block sequence is orthonormal on
the first `4m`. -/
theorem block_ortho (hre : ∀ x y : S, ⟪x, y⟫ = (C x y).re) {e : ℕ → S} {m : ℕ}
    (he : ∀ i < m, ∀ j < m, C (e i) (e j) = if i = j then 1 else 0) :
    OrthoComplete ℝ (block e) (4 * m) := by
  intro a ha b hb
  rw [hre, block, block, C.smul_left, C.smul_right, he (a / 4) (by omega) (b / 4) (by omega)]
  by_cases hq : a / 4 = b / 4
  · rw [ite_eq_left hq, one_mul, unitQ_re (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [ite_eq_right hq, zero_mul, mul_zero, Quaternion.re_zero, ite_eq_right (by omega)]

omit [IsScalarTower ℝ ℍ S] in
/-- The block sequence of an `ℍ`-orthonormal sequence is orthonormal. -/
theorem block_real (hre : ∀ x y : S, ⟪x, y⟫ = (C x y).re) {e : ℕ → S} (he : HON C e) :
    Orthonormal ℝ (block e) := by
  rw [orthonormal_iff_ite]
  intro a b
  exact block_ortho (m := max a b + 1) hre (fun i _ j _ ↦ he i j) a (by omega) b (by omega)

omit [InnerProductSpace ℝ S] [IsScalarTower ℝ ℍ S] in
/-- A subsequence of an `ℍ`-orthonormal sequence is `ℍ`-orthonormal. -/
theorem HON.comp {v : ℕ → S} (hv : HON C v) {σ : ℕ → ℕ} (hσ : Function.Injective σ) :
    HON C (fun k ↦ v (σ k)) := fun i j ↦ by
  change C (v (σ i)) (v (σ j)) = _
  rw [hv (σ i) (σ j)]
  exact if_congr hσ.eq_iff rfl rfl

omit [IsScalarTower ℝ ℍ S] in
/-- **Choice step over `ℍ`.** If a unit vector `e` is (really) orthogonal to the first `4m`
terms of the block sequence of `f`, then `C(fₖ, e) = 0` for `k < m` and `C(e, e) = 1`. -/
theorem pick_H (hre : ∀ x y : S, ⟪x, y⟫ = (C x y).re) {f : ℕ → S} {m : ℕ} {e : S}
    (h1 : ‖e‖ = 1) (hp : ∀ n < 4 * m, ⟪block f n, e⟫ = 0) :
    (∀ k < m, C (f k) e = 0) ∧ C e e = 1 := by
  refine ⟨fun k hk ↦ unitQ_zero fun a ha ↦ ?_, ?_⟩
  · have h := hp (4 * k + a) (by omega)
    rw [hre, block, show (4 * k + a) % 4 = a by omega, show (4 * k + a) / 4 = k by omega,
      C.smul_left] at h
    exact h
  · have hs : star (C e e) = C e e := (C.herm' e e).symm
    rw [star_eq_self.1 hs, ← hre, real_inner_self_eq_norm_sq, h1, one_pow, Quaternion.coe_one]

/-- **Gram–Schmidt over `ℍ`.** If `x ∈ Ŝ` does not lie in `S`, then `x = Σ ηₖ vₖ` with `v`
`ℍ`-orthonormal in `S`, all `ηₖ > 0` and `Σ ηₖ² < ∞`. -/
theorem gram_H (hre : ∀ x y : S, ⟪x, y⟫ = (C x y).re) {x : Completion S}
    (hx : ∀ s : S, (s : Completion S) ≠ x) :
    ∃ (v : ℕ → S) (η : ℕ → ℝ), HON C v ∧ (∀ m, 0 < η m) ∧ (Summable fun m ↦ η m ^ 2) ∧
      HasSum (fun m ↦ η m • (v m : Completion S)) x := by
  classical
  -- the choice: a unit vector orthogonal to the block sequence of `f`
  let pickF : ℕ → (ℕ → S) → S := fun m f ↦
    if h : OrthoComplete ℝ (block f) (4 * m) then
      Classical.choose (pick h (rest_ne hx (block f) (4 * m)))
    else 0
  have hpickF : ∀ m f, OrthoComplete ℝ (block f) (4 * m) → ‖pickF m f‖ = 1 ∧
      (∀ n < 4 * m, ⟪block f n, pickF m f⟫ = 0) ∧
      ‖rest ℝ (block f) x (4 * m)‖ ≤ 2 * ‖⟪(pickF m f : Completion S), x⟫‖ := fun m f h ↦ by
    have hd : pickF m f = Classical.choose (pick h (rest_ne hx (block f) (4 * m))) :=
      dite_eq_left_of_eq_true (eq_true h)
    rw [hd]; exact Classical.choose_spec (pick h (rest_ne hx (block f) (4 * m)))
  -- the families `F m` (the first `m` chosen vectors)
  obtain ⟨F, -, hFs⟩ : ∃ F : ℕ → ℕ → S, F 0 = (fun _ ↦ 0) ∧
      ∀ m, F (m + 1) = Function.update (F m) m (pickF m (F m)) :=
    ⟨fun m ↦ Nat.rec (fun _ ↦ 0) (fun m Fm ↦ Function.update Fm m (pickF m Fm)) m,
      rfl, fun _ ↦ rfl⟩
  have hstab : ∀ m k, k < m → F (m + 1) k = F m k := fun m k hk ↦ by
    rw [hFs, Function.update_of_ne hk.ne]
  have hnew : ∀ m, F (m + 1) m = pickF m (F m) := fun m ↦ by
    rw [hFs, Function.update_self]
  -- `F m` is `ℍ`-orthonormal on the first `m` indices
  have hinv : ∀ m, ∀ i < m, ∀ j < m, C (F m i) (F m j) = if i = j then 1 else 0 := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      obtain ⟨h1, hp, -⟩ := hpickF m (F m) (block_ortho hre ih)
      obtain ⟨hpH, hee⟩ := pick_H hre h1 hp
      have hval : ∀ i, i < m + 1 → i < m ∧ F (m + 1) i = F m i ∨ i = m := fun i hi ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact Or.inl ⟨h, hstab m i h⟩
        · exact Or.inr h
      intro i hi j hj
      rcases hval i hi with ⟨hi', ei⟩ | rfl <;> rcases hval j hj with ⟨hj', ej⟩ | rfl
      · rw [ei, ej]; exact ih i hi' j hj'
      · rw [ei, hnew, hpH i hi', ite_eq_right hi'.ne]
      · rw [ej, hnew, C.herm', hpH j hj', star_zero, ite_eq_right hj'.ne']
      · rw [hnew, hee, ite_eq_left rfl]
  -- the sequence `e` and its block sequence `g`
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
  have heH : HON C e := fun i j ↦ by
    have h := hinv (max i j + 1) i (by omega) j (by omega)
    rwa [hFe _ i (by omega), hFe _ j (by omega)] at h
  set g := block e with hg
  have hgON : Orthonormal ℝ g := block_real hre heH
  set ξ : ℕ → ℝ := fun n ↦ ⟪(g n : Completion S), x⟫ with hξ
  set r := rest ℝ g x with hr
  -- the remainder after `m` blocks is small compared to `ξ₄ₘ`
  have hrsmall : ∀ m, ‖r (4 * m)‖ ≤ 2 * ‖ξ (4 * m)‖ := fun m ↦ by
    have h := (hpickF m (F m) (block_ortho hre (hinv m))).2.2
    have hb : ∀ n < 4 * m, block (F m) n = g n := fun n hn ↦ by
      rw [hg, block, block, hFe m _ (by omega)]
    have hrF : rest ℝ (block (F m)) x (4 * m) = r (4 * m) := by
      rw [hr, rest, rest]
      congr 1
      exact Finset.sum_congr rfl fun n hn ↦ by rw [hb n (Finset.mem_range.1 hn)]
    have hg4 : g (4 * m) = e m := by
      rw [hg, block, show 4 * m % 4 = 0 by omega, show 4 * m / 4 = m by omega]
      simp [unitQ]
    rw [hrF, ← hek] at h
    rw [hξ]
    simp only [hg4]
    exact h
  -- the remainder never grows, and shrinks by `¾` per block
  have hmono : ∀ n k, n ≤ k → ‖r k‖ ^ 2 ≤ ‖r n‖ ^ 2 := by
    intro n k hnk
    induction k, hnk using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      have := rest_step hgON x k
      rw [← hr] at this
      nlinarith [sq_nonneg ‖⟪(g k : Completion S), x⟫‖]
  have hshrink : ∀ m, ‖r (4 * (m + 1))‖ ^ 2 ≤ 3 / 4 * ‖r (4 * m)‖ ^ 2 := fun m ↦ by
    have h1 := rest_step hgON x (4 * m)
    rw [← hr] at h1
    have h2 := hrsmall m
    have h3 := hmono (4 * m + 1) (4 * (m + 1)) (by omega)
    have h4 : ‖r (4 * m)‖ ^ 2 ≤ 4 * ‖ξ (4 * m)‖ ^ 2 := by
      nlinarith [norm_nonneg (r (4 * m)), norm_nonneg (ξ (4 * m))]
    change ‖r (4 * m + 1)‖ ^ 2 = ‖r (4 * m)‖ ^ 2 - ‖ξ (4 * m)‖ ^ 2 at h1
    nlinarith
  have hr0 : r 0 = x := by simp [hr, rest]
  have hgeom : ∀ m, ‖r (4 * m)‖ ^ 2 ≤ (3 / 4) ^ m * ‖x‖ ^ 2 := by
    intro m
    induction m with
    | zero => simp [hr0]
    | succ m ih =>
      rw [pow_succ (3 / 4 : ℝ) m]
      nlinarith [hshrink m]
  have hrlim : Tendsto (fun n ↦ ‖r n‖) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ n / 4) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨4 * b, fun n hn ↦ by omega⟩
    have h0 : Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) ^ (n / 4) * ‖x‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num)).comp hdiv).mul_const (‖x‖ ^ 2)
    have hsq : Tendsto (fun n ↦ ‖r n‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ by positivity)
        (fun n ↦ (hmono (4 * (n / 4)) n (by omega)).trans (hgeom (n / 4))) h0
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
  have hsum : HasSum (fun n ↦ ξ n • (g n : Completion S)) x := sum_of_rest hgON hrlim
  -- the blocks: `cₘ = ξ₄ₘ + ξ₄ₘ₊₁ i + ξ₄ₘ₊₂ j + ξ₄ₘ₊₃ k`
  set c : ℕ → ℍ := fun m ↦ ⟨ξ (4 * m), ξ (4 * m + 1), ξ (4 * m + 2), ξ (4 * m + 3)⟩ with hc
  have hblock : ∀ m, ∑ a ∈ Finset.range 4, ξ (4 * m + a) • g (4 * m + a) = c m • e m := by
    intro m
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hg, block,
      show (4 * m + 0) % 4 = 0 by omega, show (4 * m + 0) / 4 = m by omega,
      show (4 * m + 1) % 4 = 1 by omega, show (4 * m + 1) / 4 = m by omega,
      show (4 * m + 2) % 4 = 2 by omega, show (4 * m + 2) / 4 = m by omega,
      show (4 * m + 3) % 4 = 3 by omega, show (4 * m + 3) / 4 = m by omega,
      real_smul _ (unitQ _ • e m), smul_smul, ← add_smul]
    congr 1
    ext <;> simp [unitQ, hc]
  -- `cₘ ≠ 0`, since its real part `ξ₄ₘ` is nonzero
  have hξ0 : ∀ m, ξ (4 * m) ≠ 0 := fun m h ↦ by
    have := hrsmall m
    rw [h, norm_zero, mul_zero] at this
    exact rest_ne hx g (4 * m) (norm_le_zero_iff.1 this)
  have hcpos : ∀ m, 0 < ‖c m‖ := fun m ↦ norm_pos_iff.2 fun h ↦
    hξ0 m (by have := congrArg (fun q : ℍ ↦ q.re) h; simpa [hc] using this)
  -- `vₘ = (cₘ/|cₘ|) eₘ` and `ηₘ = |cₘ|`
  set d : ℕ → ℍ := fun m ↦ (‖c m‖⁻¹ : ℝ) • c m with hd
  have hdn : ∀ m, ‖d m‖ = 1 := fun m ↦ by
    rw [hd, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (hcpos m).ne']
  have hdd : ∀ m, d m * star (d m) = 1 := fun m ↦ by
    rw [self_mul_star, normSq_eq_norm_mul_self, hdn, mul_one, Quaternion.coe_one]
  have hvH : HON C (fun m ↦ d m • e m) := fun i j ↦ by
    simp only [C.smul_left, C.smul_right, heH i j]
    split_ifs with h
    · subst h; rw [one_mul, hdd]
    · rw [zero_mul, mul_zero]
  -- `Σ ηₘ² < ∞`, since `ηₘ² = ξ₄ₘ² + … + ξ₄ₘ₊₃²`
  have hc2 : Summable fun m ↦ ‖c m‖ ^ 2 := by
    have hξs : Summable fun n ↦ ξ n ^ 2 := by
      have := (orthonormal_coe hgON).inner_products_summable x
      simpa [Real.norm_eq_abs, sq_abs] using this
    have hk : ∀ a : ℕ, Summable fun m ↦ ξ (4 * m + a) ^ 2 := fun a ↦
      hξs.comp_injective (i := fun m ↦ 4 * m + a) fun p q (h : 4 * p + a = 4 * q + a) ↦ by
        omega
    have heq : ∀ m, ‖c m‖ ^ 2 = ξ (4 * m) ^ 2 + ξ (4 * m + 1) ^ 2 + ξ (4 * m + 2) ^ 2 +
        ξ (4 * m + 3) ^ 2 := fun m ↦ by
      rw [sq, ← normSq_eq_norm_mul_self, normSq_def']
    simp_rw [heq]
    simpa using (((hk 0).add (hk 1)).add (hk 2)).add (hk 3)
  refine ⟨fun m ↦ d m • e m, fun m ↦ ‖c m‖, hvH, hcpos, hc2, ?_⟩
  · -- `x = Σ ηₘ vₘ`: the partial sums over blocks are partial sums of `Σ ξₙ gₙ`
    have hterm : ∀ m, ‖c m‖ • ((d m • e m : S) : Completion S) =
        ∑ a ∈ Finset.range 4, ξ (4 * m + a) • (g (4 * m + a) : Completion S) := fun m ↦ by
      rw [← UniformSpace.Completion.coe_smul, ← smul_assoc]
      simp only [hd, smul_smul, mul_inv_cancel₀ (hcpos m).ne', one_smul]
      rw [← hblock, coe_sum]
      simp only [UniformSpace.Completion.coe_smul]
    have hpart : ∀ M, ∑ m ∈ Finset.range M, ‖c m‖ • ((d m • e m : S) : Completion S) =
        ∑ n ∈ Finset.range (4 * M), ξ n • (g n : Completion S) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, hterm, show 4 * (M + 1) = 4 * M + 4 by ring,
          Finset.sum_range_add]
    have hvON' := orthonormal_coe (hvH.real hre)
    have hsm : Summable fun m ↦ ‖c m‖ • ((d m • e m : S) : Completion S) := by
      have := (hvON'.orthogonalFamily.summable_iff_norm_sq_summable (fun m ↦ ‖c m‖)).2
        (by simpa using hc2)
      simpa using this
    have hlim1 := hsm.hasSum.tendsto_sum_nat
    have hlim2 : Tendsto (fun M ↦ ∑ m ∈ Finset.range M,
        ‖c m‖ • ((d m • e m : S) : Completion S)) atTop (𝓝 x) := by
      simp_rw [hpart]
      exact hsum.tendsto_sum_nat.comp
        (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
    have h' := hsm.hasSum
    rwa [tendsto_nhds_unique hlim1 hlim2] at h'

/-- If `C` is orthomodular, every vector of the completion `Ŝ` lies in `S`. -/
theorem in_S_H (hre : ∀ x y : S, ⟪x, y⟫ = (C x y).re) (hO : C.Orthomodular)
    (x : Completion S) : ∃ s : S, (s : Completion S) = x := by
  by_contra hx
  push Not at hx
  obtain ⟨v, η, hv, hpos, hs, hsum⟩ := gram_H hre hx
  have hinj0 : Function.Injective fun k : ℕ ↦ 2 * k := fun a b (h : 2 * a = 2 * b) ↦ by omega
  have hinj1 : Function.Injective fun k : ℕ ↦ 2 * k + 1 :=
    fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
  have hcross : ∀ i j, C (v (2 * i)) (v (2 * j + 1)) = 0 := fun i j ↦ by
    rw [hv (2 * i) (2 * j + 1), ite_eq_right (by omega)]
  -- the even and the odd half lie in `S`
  obtain ⟨s0, hs0⟩ := core_H hre hO (hv.comp hinj0) (hv.comp hinj1) hcross
    (η := fun k ↦ η (2 * k)) (fun k ↦ hpos _) (hs.comp_injective hinj0)
  obtain ⟨s1, hs1⟩ := core_H hre hO (hv.comp hinj1) (hv.comp hinj0)
    (fun i j ↦ by rw [C.herm', hcross, star_zero])
    (η := fun k ↦ η (2 * k + 1)) (fun k ↦ hpos _) (hs.comp_injective hinj1)
  -- hence `x = s0 + s1`
  have h := HasSum.even_add_odd (f := fun k ↦ η k • (v k : Completion S)) hs0 hs1
  apply hx (s0 + s1)
  rw [UniformSpace.Completion.coe_add]
  exact h.unique hsum

/-- **Amemiya–Araki over `ℍ`.** An orthomodular quaternionic inner product space is
complete. -/
theorem complete_H (hre : ∀ x y : S, ⟪x, y⟫ = (C x y).re) (hO : C.Orthomodular) :
    CompleteSpace S := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro a ha
  have ha' : CauchySeq fun n ↦ (a n : Completion S) :=
    (uniformContinuous_coe S).comp_cauchySeq ha
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ha'
  obtain ⟨s, rfl⟩ := in_S_H hre hO x
  refine ⟨s, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  simpa only [UniformSpace.Completion.dist_eq] using hx

end KreinLattice.Amemiya
