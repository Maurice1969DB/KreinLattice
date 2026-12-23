import KreinLattice.Form.Step1

/-!
# `E = P ⊕ P′`

Let `P` be closed with `P ⊓ P′ = 0` (K1) and the orthomodular law below `P` (K2). Then every
`x ∈ E` is `p + q` with `p ∈ P` and `q ∈ P′`, so `P` and `P′` are complements (`step2`).
This is Lemma 5.4(3) of the paper.

Let `Z := (K ∙ x)′ ⊓ P`. If `Z = P` then `x ∈ P′`. Otherwise Step 1 for `Z` gives some
`h ∈ Z^♯` with `B x h ≠ 0`; every `y ∈ P` splits as `(y - t • h) + t • h` with `y - t • h ∈ Z`,
so `x` minus a suitable multiple of `h` is orthogonal to `P`. (In the paper: `Z` has
codimension `0` or `1` in `P`.)
-/

namespace KreinLattice.Form

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {I : K →+* K}
variable {B : E →ₛₗ[I] E →ₗ[K] K}

/-- `m ∈ (K ∙ x)′` iff `B x m = 0`. -/
theorem mem_perp_span {x m : E} : m ∈ perp B (K ∙ x) ↔ B x m = 0 := by
  refine ⟨fun h ↦ (Submodule.mem_orthogonalBilin.mp h) x (Submodule.mem_span_singleton_self x),
    fun h ↦ Submodule.mem_orthogonalBilin.mpr fun n hn ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hn
  change B (a • x) m = 0
  simp [h]

/-- `P ⊔ P′ = ⊤`, using Step 1 (`sum_eq_P`) for `Z = (K ∙ x)′ ⊓ P`. -/
theorem sum_eq_top (hR : B.IsRefl) (hI : Function.Surjective I) {P : Submodule K E}
    (hP : perp B (perp B P) = P) (hK1 : P ⊓ perp B P = ⊥) (hOML : OMLin B P) :
    P ⊔ perp B P = ⊤ := by
  rw [eq_top_iff]
  intro x _
  by_cases hZ : P ≤ perp B (K ∙ x)
  · -- `x ⊥ P`, so `x ∈ P′`
    apply Submodule.mem_sup_right
    rw [Submodule.mem_orthogonalBilin]
    intro y hy
    exact hR _ _ (mem_perp_span.mp (hZ hy))
  · -- some `u ∈ P` has `B x u ≠ 0`
    obtain ⟨u, huP, huZ⟩ := not_le_iff_exists_mem_notMem.mp hZ
    set Z := P ⊓ perp B (K ∙ x)
    have hZg : perp B (perp B Z) = Z := meet_perp_closed hR hP _
    -- Step 1 for `Z`: `u = z + h` with `z ∈ Z` and `h ∈ Z^♯ = P ⊓ Z′`
    rw [← sum_eq_P hR hI hP hK1 hOML hZg inf_le_left] at huP
    obtain ⟨z, hz, h, hh, rfl⟩ := Submodule.mem_sup.mp huP
    have hhP : h ∈ P := (Submodule.mem_inf.mp hh).1
    have hhZ : h ∈ perp B Z := (Submodule.mem_inf.mp hh).2
    -- `B x h ≠ 0`, otherwise `u = z + h ∈ Z`
    have hxh : B x h ≠ 0 := by
      intro h0
      apply huZ
      have hxz : B x z = 0 := mem_perp_span.mp (Submodule.mem_inf.mp hz).2
      exact mem_perp_span.mpr (by rw [map_add, hxz, h0, add_zero])
    -- for `y ∈ P`: `y - t • h ∈ Z` with `t = B x y / B x h`, hence `B h y = t * B h h`
    have hsplit : ∀ y ∈ P, B h y = (B x y / B x h) * B h h := by
      intro y hy
      set t := B x y / B x h with ht
      have hyZ : y - t • h ∈ Z := by
        refine ⟨P.sub_mem hy (P.smul_mem t hhP), mem_perp_span.mpr ?_⟩
        rw [map_sub, LinearMap.map_smul, smul_eq_mul, ht, div_mul_cancel₀ _ hxh, sub_self]
      have h0 : B h (y - t • h) = 0 :=
        hR _ _ ((Submodule.mem_orthogonalBilin.mp hhZ) _ hyZ)
      rwa [map_sub, LinearMap.map_smul, smul_eq_mul, sub_eq_zero] at h0
    -- `B h h ≠ 0`, otherwise `h ∈ P ⊓ P′ = 0`
    have hhh : B h h ≠ 0 := by
      intro h0
      have hPP : h ∈ P ⊓ perp B P := by
        refine ⟨hhP, Submodule.mem_orthogonalBilin.mpr fun y hy ↦ hR _ _ ?_⟩
        rw [hsplit y hy, h0, mul_zero]
      rw [hK1] at hPP
      apply hxh
      rw [(Submodule.mem_bot K).mp hPP, map_zero]
    -- with `I c = B x h / B h h`, `x - c • h ⊥ P`
    obtain ⟨c, hc⟩ := hI (B x h / B h h)
    have hq : x - c • h ∈ perp B P := by
      rw [Submodule.mem_orthogonalBilin]
      intro y hy
      apply hR
      change B (x - c • h) y = 0
      simp only [map_sub, LinearMap.map_smulₛₗ, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hc]
      have heq : B x h / B h h * B h y = B x y := by
        rw [hsplit y hy]
        field_simp
      rw [heq, sub_self]
    rw [show x = c • h + (x - c • h) by abel]
    exact Submodule.add_mem_sup (P.smul_mem c hhP) hq

/-- **Step 2: `E = P ⊕ P′`.** `P` and `P′` are complements: they meet in `0` (K1) and span `E`
(`sum_eq_top`). -/
theorem step2 (hR : B.IsRefl) (hI : Function.Surjective I) {P : Submodule K E}
    (hP : perp B (perp B P) = P) (hK1 : P ⊓ perp B P = ⊥) (hOML : OMLin B P) :
    IsCompl P (perp B P) :=
  IsCompl.of_eq hK1 (sum_eq_top hR hI hP hK1 hOML)

end KreinLattice.Form
