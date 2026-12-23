import KreinLattice.Amemiya.Gram

/-!
# Amemiya–Araki, part 4: an orthomodular inner product space is complete

1. `core`: if `v` and `w` are orthonormal and mutually orthogonal, all `ξₖ ≠ 0` and
   `Σ |ξₖ|² < ∞`, then `Σ ξₖ vₖ` lies in `S`. Absorb the phase of `ξₖ` into `vₖ`
   (`ηₖ = |ξₖ| > 0`), take `y = √(Σ ηₖ²) w₀` and `zₖ = wₖ₊₁`. The rotation lemma gives
   `y = Σ ηₖ uₖ` with `u` in `span {w}`, so `u ⊥ v`; the shift lemma gives `Σ ηₖ vₖ ∈ S`.
2. `in_S`: every `x ∈ Ŝ` lies in `S`. Otherwise `gram` gives `x = Σ ξₖ eₖ` with all `ξₖ ≠ 0`.
   Split into even and odd indices: each half uses the other as auxiliary sequence, so both
   halves lie in `S` by `core`, hence so does `x`.
3. `complete_om`: `S` is complete, since a Cauchy sequence has a limit in `Ŝ`, which lies in `S`.
-/

namespace KreinLattice.Amemiya

open UniformSpace (Completion)
open UniformSpace.Completion
open Filter Topology

variable {𝕜 : Type*} [RCLike 𝕜]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace 𝕜 S]

/-- `Σ ξₖ vₖ` lies in `S` if there is a second orthonormal sequence `w` orthogonal to `v`,
all `ξₖ ≠ 0` and `Σ |ξₖ|² < ∞`. -/
theorem core (hOM : OMSpace 𝕜 S) {v w : ℕ → S} (hv : Orthonormal 𝕜 v)
    (hw : Orthonormal 𝕜 w) (hvw : ∀ i j, ⟪v i, w j⟫ = 0) {ξ : ℕ → 𝕜}
    (hξ0 : ∀ k, ξ k ≠ 0) (hξs : Summable fun k ↦ ‖ξ k‖ ^ 2) :
    ∃ s : S, HasSum (fun k ↦ ξ k • (v k : Completion S)) (s : Completion S) := by
  -- `ηₖ = |ξₖ|` and `v′ₖ = (ξₖ/|ξₖ|) vₖ`
  have hn0 : ∀ k, (‖ξ k‖ : 𝕜) ≠ 0 := fun k ↦ by
    exact_mod_cast (norm_pos_iff.2 (hξ0 k)).ne'
  obtain ⟨v', hv'⟩ : ∃ v' : ℕ → S, ∀ k, v' k = (ξ k / ‖ξ k‖) • v k := ⟨_, fun _ ↦ rfl⟩
  have hphase : ∀ k, starRingEnd 𝕜 (ξ k / ‖ξ k‖) * (ξ k / ‖ξ k‖) = 1 := fun k ↦ by
    rw [map_div₀, RCLike.conj_ofReal, div_mul_div_comm, RCLike.conj_mul, div_eq_one_iff_eq]
    · ring
    · exact mul_ne_zero (hn0 k) (hn0 k)
  have hv'on : Orthonormal 𝕜 v' := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hv', hv', inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 hv]
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl, mul_one, hphase]
    · rw [ite_eq_right h, mul_zero, mul_zero]
  have hterm : ∀ k, ξ k • (v k : Completion S) = ((‖ξ k‖ : ℝ) : 𝕜) • (v' k : Completion S) :=
    fun k ↦ by rw [hv', coe_smul, smul_smul, mul_div_cancel₀ _ (hn0 k)]
  -- `y = √L w₀` with `L = Σ ηₖ²`, and `zₖ = wₖ₊₁`
  set L := ∑' k, ‖ξ k‖ ^ 2
  have hLpos : 0 < L := hξs.tsum_pos (fun k ↦ sq_nonneg _) 0 (pow_pos (norm_pos_iff.2 (hξ0 0)) 2)
  obtain ⟨y, hy⟩ : ∃ y : S, y = ((Real.sqrt L : ℝ) : 𝕜) • w 0 := ⟨_, rfl⟩
  have hyn : ‖y‖ ^ 2 = L := by
    rw [hy, norm_smul, hw.1 0, mul_one, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hLpos.le]
  have hz : Orthonormal 𝕜 (fun k ↦ w (k + 1)) :=
    hw.comp (fun k ↦ k + 1) (fun a b h ↦ by simpa using h)
  have hzy : ∀ k, ⟪w (k + 1), y⟫ = 0 := fun k ↦ by
    rw [hy, inner_smul_right, orthonormal_iff_ite.1 hw, ite_eq_right (by omega), mul_zero]
  obtain ⟨u, hu, huspan, husum⟩ := rotate (𝕜 := 𝕜) (η := fun k ↦ ‖ξ k‖)
    (fun k ↦ norm_pos_iff.2 (hξ0 k)) (by rw [hyn]; exact hξs.hasSum) hz hzy
  -- `u ⊥ v′`: everything in `span {y, z}` is orthogonal to `v′ⱼ`
  have huv : ∀ i j, ⟪u i, v' j⟫ = 0 := fun i j ↦ by
    have hle : Submodule.span 𝕜 (insert y (Set.range fun k ↦ w (k + 1))) ≤
        (𝕜 ∙ v' j)ᗮ := by
      rw [Submodule.span_le]
      rintro a ha
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      rcases ha with rfl | ⟨k, rfl⟩
      · rw [hy, inner_smul_right, hv', inner_smul_left, hvw, mul_zero, mul_zero]
      · rw [hv', inner_smul_left, hvw, mul_zero]
    exact inner_eq_zero_symm.1
      ((Submodule.mem_orthogonal_singleton_iff_inner_right).1 (hle (huspan i)))
  -- the shift lemma
  obtain ⟨s, hs⟩ := shift hOM hu hv'on huv (η := fun k ↦ ((‖ξ k‖ : ℝ) : 𝕜))
    (by simpa [RCLike.norm_ofReal] using hξs) husum
  exact ⟨s, by simpa only [hterm] using hs⟩

/-- If `S` is orthomodular, every vector of the completion `Ŝ` lies in `S`. -/
theorem in_S (hOM : OMSpace 𝕜 S) (x : Completion S) : ∃ s : S, (s : Completion S) = x := by
  by_contra hx
  push Not at hx
  obtain ⟨e, hON, hne, hsum⟩ := gram (𝕜 := 𝕜) hx
  have hON' := orthonormal_coe hON
  have hbes : Summable fun k ↦ ‖⟪(e k : Completion S), x⟫‖ ^ 2 := hON'.inner_products_summable x
  have hinj0 : Function.Injective fun k : ℕ ↦ 2 * k := fun a b (h : 2 * a = 2 * b) ↦ by omega
  have hinj1 : Function.Injective fun k : ℕ ↦ 2 * k + 1 :=
    fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
  have hev : Orthonormal 𝕜 (fun k ↦ e (2 * k)) := hON.comp _ hinj0
  have hod : Orthonormal 𝕜 (fun k ↦ e (2 * k + 1)) := hON.comp _ hinj1
  have hcross : ∀ i j, ⟪e (2 * i), e (2 * j + 1)⟫ = 0 := fun i j ↦ by
    rw [orthonormal_iff_ite.1 hON, ite_eq_right (by omega)]
  -- the even and the odd half lie in `S`
  obtain ⟨s0, hs0⟩ := core hOM hev hod hcross (ξ := fun k ↦ ⟪(e (2 * k) : Completion S), x⟫)
    (fun k ↦ hne _) (hbes.comp_injective hinj0)
  obtain ⟨s1, hs1⟩ := core hOM hod hev (fun i j ↦ inner_eq_zero_symm.1 (hcross j i))
    (ξ := fun k ↦ ⟪(e (2 * k + 1) : Completion S), x⟫) (fun k ↦ hne _)
    (hbes.comp_injective hinj1)
  -- hence `x = s0 + s1`
  have h := HasSum.even_add_odd
    (f := fun k ↦ ⟪(e k : Completion S), x⟫ • (e k : Completion S)) hs0 hs1
  apply hx (s0 + s1)
  rw [coe_add]
  exact h.unique hsum

/-- **Amemiya–Araki.** An orthomodular inner product space over `ℝ` or `ℂ` is complete. -/
theorem complete_om (hOM : OMSpace 𝕜 S) : CompleteSpace S := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro a ha
  -- the limit in `Ŝ`
  have ha' : CauchySeq fun n ↦ (a n : Completion S) :=
    (uniformContinuous_coe S).comp_cauchySeq ha
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ha'
  obtain ⟨s, rfl⟩ := in_S hOM x
  refine ⟨s, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  simpa only [UniformSpace.Completion.dist_eq] using hx

end KreinLattice.Amemiya
