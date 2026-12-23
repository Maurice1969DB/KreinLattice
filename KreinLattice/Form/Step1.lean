import KreinLattice.Form.Finite

/-!
# `X + X^♯ = P` below an ordinary `P`

Let `B` be reflexive and non-degenerate and let `P` be a closed subspace that is *ordinary*:
(K1) `P ⊓ P′ = 0`, and (K2) the orthomodular law holds below `P` in the lattice of closed
subspaces. For closed `X ≤ P` put `X^♯ := X′ ⊓ P`. We prove:

* `inf_perp_eq_bot`: `X ⊓ X′ = 0`, so there are no isotropic vectors below `P`;
* `sum_eq_P`: `X + X^♯ = P`, for the plain sum (not its closure).

This is Lemma 5.4(2) of the paper. It uses the orthomodular law, K1 and `sup_span_closed`.
-/

namespace KreinLattice.Form

open KreinLattice

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {I : K →+* K}
variable {B : E →ₛₗ[I] E →ₗ[K] K}

variable (B) in
/-- The orthomodular law below `P`, stated for subspaces: for closed `X ≤ Y ≤ P`, the closure
`(X ⊔ (Y ⊓ X′))′′` is `Y` (the lattice join is the closure of the sum). -/
def OMLin (P : Submodule K E) : Prop :=
  ∀ X Y : Submodule K E, perp B (perp B X) = X → perp B (perp B Y) = Y →
    X ≤ Y → Y ≤ P → perp B (perp B (X ⊔ (Y ⊓ perp B X))) = Y

/-- The intersection of a closed `M` with a complement `N′` is closed. -/
theorem meet_perp_closed (hR : B.IsRefl) {M : Submodule K E}
    (hM : perp B (perp B M) = M) (N : Submodule K E) :
    perp B (perp B (M ⊓ perp B N)) = M ⊓ perp B N :=
  inf_closed hR ⟨M, hM⟩ (asClosed hR N)

/-- **No isotropic vectors below `P`**: for closed `X ≤ P`, `X ⊓ X′ = 0`.

With `W := X ⊓ X′` we have `W ≤ W′`, so the orthomodular law for `W ≤ P` gives `P ⊓ W′ = P`.
Hence `W ≤ W′′ ≤ P′`, and `W ≤ P ⊓ P′ = 0`. -/
theorem inf_perp_eq_bot (hR : B.IsRefl) {P : Submodule K E}
    (hP : perp B (perp B P) = P) (hK1 : P ⊓ perp B P = ⊥) (hOML : OMLin B P)
    {X : Submodule K E} (hX : perp B (perp B X) = X) (hXP : X ≤ P) :
    X ⊓ perp B X = ⊥ := by
  set W := X ⊓ perp B X
  have hW : perp B (perp B W) = W := meet_perp_closed hR hX X
  have hWW : W ≤ perp B W := le_trans inf_le_right (perp_anti B inf_le_left)
  have hWP : W ≤ P := le_trans inf_le_left hXP
  -- orthomodular law for `W ≤ P`; it reduces to `P ⊓ W′ = P`
  have h := hOML W P hW hP hWP le_rfl
  rw [sup_eq_right.mpr (le_inf hWP hWW), meet_perp_closed hR hP W] at h
  have hPW : P ≤ perp B W := by rw [← h]; exact inf_le_right
  have hWP' : W ≤ perp B P := le_trans (le_perp_perp hR W) (perp_anti B hPW)
  rw [eq_bot_iff, ← hK1]
  exact le_inf hWP hWP'

/-- **Step 1: `X + X^♯ = P`** for closed `X ≤ P`.

For `z ∈ P` let `Y := X ⊔ K ∙ z`, closed by `sup_span_closed`. If `Y ⊓ X′ = 0`, the
orthomodular law gives `Y = X`, so `z ∈ X`. Otherwise take `w = x + a • z ≠ 0` in `Y ⊓ X′`;
`a ≠ 0` by `inf_perp_eq_bot`, and `z = a⁻¹ • w - a⁻¹ • x` with `w ∈ X^♯`. -/
theorem sum_eq_P (hR : B.IsRefl) (hI : Function.Surjective I) {P : Submodule K E}
    (hP : perp B (perp B P) = P) (hK1 : P ⊓ perp B P = ⊥) (hOML : OMLin B P)
    {X : Submodule K E} (hX : perp B (perp B X) = X) (hXP : X ≤ P) :
    X ⊔ (P ⊓ perp B X) = P := by
  apply le_antisymm (sup_le hXP inf_le_left)
  intro z hz
  set Y := X ⊔ K ∙ z
  have hY : perp B (perp B Y) = Y := sup_span_closed hR hI hX z
  have hYP : Y ≤ P := sup_le hXP ((Submodule.span_singleton_le_iff_mem z P).mpr hz)
  by_cases h : Y ⊓ perp B X = ⊥
  · -- the orthomodular law gives `Y = X′′ = X`, so `z ∈ X`
    have hOm := hOML X Y hX hY le_sup_left hYP
    rw [h, sup_bot_eq, hX] at hOm
    refine Submodule.mem_sup_left ?_
    rw [hOm]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)
  · -- some `w = x + a • z ≠ 0` lies in `Y ⊓ X′`
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨x, hx, s, hs, hxs⟩ := Submodule.mem_sup.mp (Submodule.mem_inf.mp hw).1
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hs
    -- `a ≠ 0`, otherwise `w = x ∈ X ⊓ X′ = 0`
    have ha : a ≠ 0 := by
      rintro rfl
      apply hw0
      have hwX : w ∈ X := by rw [← hxs]; simpa using hx
      have hwXX : w ∈ X ⊓ perp B X := ⟨hwX, (Submodule.mem_inf.mp hw).2⟩
      rwa [inf_perp_eq_bot hR hP hK1 hOML hX hXP] at hwXX
    have hwH : w ∈ P ⊓ perp B X :=
      ⟨hYP (Submodule.mem_inf.mp hw).1, (Submodule.mem_inf.mp hw).2⟩
    have hz' : z = (-a⁻¹) • x + a⁻¹ • w := by
      rw [← hxs, smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul, neg_smul]
      abel
    rw [hz']
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hwH)

end KreinLattice.Form
