import KreinLattice.Form.Step2

/-!
# `P` and `P′` are definite, over `ℝ` and `ℂ`

Below an ordinary `P` there are no isotropic vectors (`anisotropic`, any field). Over
`𝕜 = ℝ` or `ℂ` (`RCLike 𝕜`), an anisotropic subspace is positive or negative definite: the
real quadratic function `t ↦ Re B(w + t u, w + t u)` would otherwise have a root. Hence `P`
and `P′` are each definite (`step5_definite_rc`, Lemma 5.5 of the paper).
The quaternionic case is treated in `KreinLattice.Form.HStep5`.
-/

namespace KreinLattice.Form

/-! ### No isotropic vectors below `P` (any field) -/

section Field

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {I : K →+* K}
variable {B : E →ₛₗ[I] E →ₗ[K] K}

/-- **No isotropic vectors below an ordinary `P`**: `v ∈ P` and `B v v = 0` imply `v = 0`.
Apply `inf_perp_eq_bot` to `X = K ∙ v`, which is closed by `finite_closed`. -/
theorem anisotropic (hR : B.IsRefl) (hI : Function.Surjective I) (hN : LinearMap.ker B = ⊥)
    {P : Submodule K E} (hP : perp B (perp B P) = P) (hK1 : P ⊓ perp B P = ⊥)
    (hOML : OMLin B P) {v : E} (hv : v ∈ P) (hvv : B v v = 0) : v = 0 := by
  have hX : perp B (perp B (K ∙ v)) = K ∙ v :=
    finite_closed hR hI hN (Submodule.fg_span_singleton v)
  have hXP : K ∙ v ≤ P := (Submodule.span_singleton_le_iff_mem v P).mpr hv
  have hmem : v ∈ (K ∙ v) ⊓ perp B (K ∙ v) :=
    ⟨Submodule.mem_span_singleton_self v, mem_perp_span.mpr hvv⟩
  rw [inf_perp_eq_bot hR hP hK1 hOML hX hXP] at hmem
  exact (Submodule.mem_bot K).mp hmem

end Field

/-! ### Definiteness over `ℝ` and `ℂ` -/

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable {B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜}

open RCLike

/-- For a hermitian form, `B v v` is real. -/
theorem im_self_eq_zero_rc (hH : B.IsSymm) (v : E) : im (B v v) = 0 := by
  have := congrArg im (hH.eq v v)  -- `conj (B v v) = B v v`
  rw [conj_im] at this
  linarith

/-- For real `t`, `Re B(x + t y, x + t y) = Re B(x,x) + 2t Re B(x,y) + t² Re B(y,y)`. -/
theorem re_expand_rc (hH : B.IsSymm) (x y : E) (t : ℝ) :
    re (B (x + (t : 𝕜) • y) (x + (t : 𝕜) • y))
      = re (B x x) + 2 * t * re (B x y) + t * t * re (B y y) := by
  have h := hH.eq x y  -- `conj (B x y) = B y x`
  simp only [map_add, LinearMap.map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, ← h, conj_ofReal, RingHom.id_apply, mul_re, ofReal_re, ofReal_im,
    conj_re, zero_mul, sub_zero]
  ring

/-- **Anisotropic implies definite.** A subspace `P` without isotropic vectors is positive or
negative definite: between a positive and a negative vector lies an isotropic one. -/
theorem definite_of_anisotropic_rc (hH : B.IsSymm) {P : Submodule 𝕜 E}
    (hA : ∀ v ∈ P, B v v = 0 → v = 0) :
    (∀ v ∈ P, v ≠ 0 → 0 < re (B v v)) ∨ (∀ v ∈ P, v ≠ 0 → re (B v v) < 0) := by
  -- `Re B(v,v) ≠ 0` for `v ≠ 0` in `P`, since `B v v` is real
  have hre : ∀ v ∈ P, v ≠ 0 → re (B v v) ≠ 0 := by
    intro v hv hv0 h0
    apply hv0
    apply hA v hv
    exact RCLike.ext (by rw [h0, map_zero]) (by rw [im_self_eq_zero_rc hH v, map_zero])
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨hpos, hneg⟩ := hnot
  push Not at hpos hneg
  -- `u` is negative, `w` is positive
  obtain ⟨u, huP, hu0, hu⟩ := hpos
  obtain ⟨w, hwP, hw0, hw⟩ := hneg
  have hu' : re (B u u) < 0 := lt_of_le_of_ne hu (hre u huP hu0)
  have hw' : 0 < re (B w w) := lt_of_le_of_ne hw (hre w hwP hw0).symm
  -- `c + b t + a t²` has a real root `t`, since `a < 0 < c`
  set a := re (B u u)
  set b := 2 * re (B w u)
  set c := re (B w w)
  have hdisc : ∃ s, discrim a b c = s * s := by
    refine ⟨Real.sqrt (discrim a b c), (Real.mul_self_sqrt ?_).symm⟩
    rw [discrim]
    nlinarith [sq_nonneg b]
  obtain ⟨t, ht⟩ := exists_quadratic_eq_zero hu'.ne hdisc
  -- so `v := w + t u` is isotropic, hence `0`; then `w = -t u` and `B(w,w) = t² B(u,u) ≤ 0`
  have hv0 : w + (t : 𝕜) • u = 0 := by
    by_contra hv0
    refine hre _ (P.add_mem hwP (P.smul_mem _ huP)) hv0 ?_
    rw [re_expand_rc hH]
    linear_combination ht
  have hw_eq : w = 0 + ((-t : ℝ) : 𝕜) • u := by
    rw [zero_add, ofReal_neg, neg_smul, eq_neg_iff_add_eq_zero]
    exact hv0
  have hc : c = t * t * a := by
    change re (B w w) = _
    rw [hw_eq, re_expand_rc hH]
    simp only [map_zero, LinearMap.zero_apply]
    ring
  nlinarith [mul_self_nonneg t]

/-- Conjugation is surjective (it is an involution). -/
theorem conj_surjective_rc : Function.Surjective (starRingEnd 𝕜) :=
  fun z ↦ ⟨starRingEnd 𝕜 z, conj_conj z⟩

/-- **`P` and `P′` are each definite** (Lemma 5.5 of the paper). Let `B` be a
non-degenerate hermitian form over `ℝ` or `ℂ` and `P` closed with `P ⊓ P′ = 0` (K1) and the
orthomodular law below `P` and below `P′` (K2). Then `B` is definite on `P` and on `P′`. -/
theorem step5_definite_rc (hH : B.IsSymm) (hN : LinearMap.ker B = ⊥)
    {P : Submodule 𝕜 E} (hP : perp B (perp B P) = P) (hK1 : P ⊓ perp B P = ⊥)
    (hOML : OMLin B P) (hOML' : OMLin B (perp B P)) :
    ((∀ v ∈ P, v ≠ 0 → 0 < re (B v v)) ∨ (∀ v ∈ P, v ≠ 0 → re (B v v) < 0)) ∧
    ((∀ v ∈ perp B P, v ≠ 0 → 0 < re (B v v)) ∨
      (∀ v ∈ perp B P, v ≠ 0 → re (B v v) < 0)) := by
  have hR := hH.isRefl
  -- K1 for `P′`: `P′ ⊓ P′′ = P′ ⊓ P = 0`
  have hK1' : perp B P ⊓ perp B (perp B P) = ⊥ := by
    rw [hP, inf_comm, hK1]
  constructor
  · exact definite_of_anisotropic_rc hH fun v hv hvv ↦
      anisotropic hR conj_surjective_rc hN hP hK1 hOML hv hvv
  · exact definite_of_anisotropic_rc hH fun v hv hvv ↦
      anisotropic hR conj_surjective_rc hN (perp_perp_perp hR P) hK1' hOML' hv hvv

end KreinLattice.Form
