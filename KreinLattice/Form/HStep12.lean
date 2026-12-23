import KreinLattice.Form.HFinite

/-!
# Ordinary elements over a division ring

Lemma 5.4 of the paper for a hermitian form over a division ring with involution (so also
over ℍ); the commutative version is `Form.Step1`, `Form.Step2`.

* `OMLin`: the orthomodular law below `P`;
* `inf_perp_eq_bot`: for closed `X ≤ P`, `X ∩ X′ = 0`;
* `sum_eq_P` (Step 1): `X + X^♯ = P` with `X^♯ = P ∩ X′`;
* `sum_eq_top`, `step2` (Step 2): `E = P ⊕ P′`.

Step 1 does not depend on the order of multiplication; Step 2 does. Over a field one takes
`t = B(x,y)/B(x,h)`; here `t = (B(x,h)⁻¹·B(x,y))*`, so that `B(x, y − t·h) = 0`. This gives
`B(h, y) = B(h,h)·B(x,h)⁻¹·B(x,y)`, and with `c = B(x,h)·B(h,h)⁻¹` the vector `x − c·h` is
orthogonal to `P`.
-/

namespace KreinLattice.HForm

open KreinLattice

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable (B : HForm D E)

/-- The orthomodular law below `P`: for closed `X ≤ Y ≤ P` the closure of `X + (Y ∩ X′)`
is `Y`. -/
def OMLin (P : Submodule D E) : Prop :=
  ∀ X Y : Submodule D E, B.perp (B.perp X) = X → B.perp (B.perp Y) = Y →
    X ≤ Y → Y ≤ P → B.perp (B.perp (X ⊔ (Y ⊓ B.perp X))) = Y

/-- `M ∩ N′` is closed when `M` is. -/
theorem meet_perp_closed {M : Submodule D E} (hM : B.perp (B.perp M) = M)
    (N : Submodule D E) : B.perp (B.perp (M ⊓ B.perp N)) = M ⊓ B.perp N :=
  B.inf_closed ⟨M, hM⟩ (B.asClosed N)

/-- No isotropic part below `P`: for closed `X ≤ P`, `X ∩ X′ = 0` (as `Form.inf_perp_eq_bot`). -/
theorem inf_perp_eq_bot {P : Submodule D E} (hP : B.perp (B.perp P) = P)
    (hK1 : P ⊓ B.perp P = ⊥) (hOML : B.OMLin P) {X : Submodule D E}
    (hX : B.perp (B.perp X) = X) (hXP : X ≤ P) : X ⊓ B.perp X = ⊥ := by
  set W := X ⊓ B.perp X
  have hW : B.perp (B.perp W) = W := B.meet_perp_closed hX X
  have hWW : W ≤ B.perp W := le_trans inf_le_right (B.perp_anti inf_le_left)
  have hWP : W ≤ P := le_trans inf_le_left hXP
  have h := hOML W P hW hP hWP le_rfl
  rw [sup_eq_right.mpr (le_inf hWP hWW), B.meet_perp_closed hP W] at h
  have hPW : P ≤ B.perp W := by rw [← h]; exact inf_le_right
  have hWP' : W ≤ B.perp P := le_trans (B.le_perp_perp W) (B.perp_anti hPW)
  rw [eq_bot_iff, ← hK1]
  exact le_inf hWP hWP'

/-- Step 1: `X + X^♯ = P`. For `z ∈ P` put `Y = X + D·z` (closed by `sup_span_closed`). If
`Y ∩ X′ = 0` then `Y = X`; otherwise some `w = x + a·z ≠ 0` lies in `Y ∩ X′` with `a ≠ 0`,
and `z = a⁻¹·w − a⁻¹·x`. -/
theorem sum_eq_P {P : Submodule D E} (hP : B.perp (B.perp P) = P)
    (hK1 : P ⊓ B.perp P = ⊥) (hOML : B.OMLin P) {X : Submodule D E}
    (hX : B.perp (B.perp X) = X) (hXP : X ≤ P) : X ⊔ (P ⊓ B.perp X) = P := by
  apply le_antisymm (sup_le hXP inf_le_left)
  intro z hz
  set Y := X ⊔ D ∙ z
  have hY : B.perp (B.perp Y) = Y := B.sup_span_closed hX z
  have hYP : Y ≤ P := sup_le hXP ((Submodule.span_singleton_le_iff_mem z P).mpr hz)
  by_cases h : Y ⊓ B.perp X = ⊥
  · -- Case 1: `Y = X`, so `z ∈ X`.
    have hOm := hOML X Y hX hY le_sup_left hYP
    rw [h, sup_bot_eq, hX] at hOm
    refine Submodule.mem_sup_left ?_
    rw [hOm]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)
  · -- Case 2: some `w = x + a·z ≠ 0` lies in `Y ∩ X′`.
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨x, hx, s, hs, hxs⟩ := Submodule.mem_sup.mp (Submodule.mem_inf.mp hw).1
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hs
    have ha : a ≠ 0 := by
      -- otherwise `w ∈ X ∩ X′ = 0`
      rintro rfl
      have hwXX : w ∈ X ⊓ B.perp X := ⟨by rw [← hxs]; simpa using hx, (Submodule.mem_inf.mp hw).2⟩
      rw [B.inf_perp_eq_bot hP hK1 hOML hX hXP] at hwXX
      exact hw0 hwXX
    have hwH : w ∈ P ⊓ B.perp X :=
      ⟨hYP (Submodule.mem_inf.mp hw).1, (Submodule.mem_inf.mp hw).2⟩
    have hz' : z = (-a⁻¹) • x + a⁻¹ • w := by
      rw [← hxs, smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul, neg_smul]
      abel
    rw [hz']
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hwH)

/-- `m ∈ (D·x)′` iff `B(x, m) = 0`. -/
theorem mem_perp_span {x m : E} : m ∈ B.perp (D ∙ x) ↔ B x m = 0 := by
  refine ⟨fun h ↦ h x (Submodule.mem_span_singleton_self x), fun h n hn ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hn
  rw [B.smul_left, h, mul_zero]

/-- `B(x, y − t·h) = B(x, y) − B(x, h)·t*`. -/
theorem sub_smul_right (x y h : E) (t : D) : B x (y - t • h) = B x y - B x h * star t := by
  rw [sub_eq_add_neg, ← neg_smul, B.add_right, B.smul_right, star_neg, mul_neg,
    ← sub_eq_add_neg]

/-- Step 2, the sum: `P + P′ = E`. -/
theorem sum_eq_top {P : Submodule D E} (hP : B.perp (B.perp P) = P)
    (hK1 : P ⊓ B.perp P = ⊥) (hOML : B.OMLin P) : P ⊔ B.perp P = ⊤ := by
  rw [eq_top_iff]
  intro x _
  by_cases hZ : P ≤ B.perp (D ∙ x)
  · -- Case 1: `x ⊥ P`, so `x ∈ P′`.
    apply Submodule.mem_sup_right
    intro y hy
    exact (B.orth_symm).mp ((B.mem_perp_span).mp (hZ hy))
  · -- Case 2: some `u ∈ P` has `B(x, u) ≠ 0`.
    obtain ⟨u, huP, huZ⟩ := not_le_iff_exists_mem_notMem.mp hZ
    set Z := P ⊓ B.perp (D ∙ x)
    have hZg : B.perp (B.perp Z) = Z := B.meet_perp_closed hP _
    -- Step 1 for `Z`: `u = z + h` with `z ∈ Z` and `h ∈ P ∩ Z′`.
    rw [← B.sum_eq_P hP hK1 hOML hZg inf_le_left] at huP
    obtain ⟨z, hz, h, hh, rfl⟩ := Submodule.mem_sup.mp huP
    have hhP : h ∈ P := (Submodule.mem_inf.mp hh).1
    have hhZ : h ∈ B.perp Z := (Submodule.mem_inf.mp hh).2
    have hxh : B x h ≠ 0 := by
      intro h0
      apply huZ
      have hxz : B x z = 0 := (B.mem_perp_span).mp (Submodule.mem_inf.mp hz).2
      exact (B.mem_perp_span).mpr (by rw [B.add_right, hxz, h0, add_zero])
    -- `B(h, y) = B(h,h)·B(x,h)⁻¹·B(x,y)` for `y ∈ P`.
    have hsplit : ∀ y ∈ P, B h y = B h h * ((B x h)⁻¹ * B x y) := by
      intro y hy
      set t := star ((B x h)⁻¹ * B x y) with ht
      have hyZ : y - t • h ∈ Z := by
        refine ⟨P.sub_mem hy (P.smul_mem t hhP), (B.mem_perp_span).mpr ?_⟩
        rw [B.sub_smul_right, ht, star_star, mul_inv_cancel_left₀ hxh, sub_self]
      have h0 : B h (y - t • h) = 0 := (B.orth_symm).mp (hhZ _ hyZ)
      rwa [B.sub_smul_right, ht, star_star, sub_eq_zero] at h0
    -- `B(h, h) ≠ 0`, otherwise `h ∈ P ∩ P′ = 0`.
    have hhh : B h h ≠ 0 := by
      intro h0
      have hPP : h ∈ P ⊓ B.perp P := by
        refine ⟨hhP, fun y hy ↦ (B.orth_symm).mp ?_⟩
        rw [hsplit y hy, h0, zero_mul]
      rw [hK1] at hPP
      apply hxh
      rw [(Submodule.mem_bot D).mp hPP, B.zero_right]
    -- With `c = B(x,h)·B(h,h)⁻¹`, `x − c·h ⊥ P`.
    set c := B x h * (B h h)⁻¹ with hc
    have hq : x - c • h ∈ B.perp P := by
      intro y hy
      apply (B.orth_symm).mp
      rw [sub_eq_add_neg, ← neg_smul, B.add_left, B.smul_left, hsplit y hy, neg_mul, hc,
        mul_assoc, inv_mul_cancel_left₀ hhh, mul_inv_cancel_left₀ hxh, add_neg_cancel]
    rw [show x = c • h + (x - c • h) by abel]
    exact Submodule.add_mem_sup (P.smul_mem c hhP) hq

/-- Step 2: `E = P ⊕ P′`. -/
theorem step2 {P : Submodule D E} (hP : B.perp (B.perp P) = P)
    (hK1 : P ⊓ B.perp P = ⊥) (hOML : B.OMLin P) : IsCompl P (B.perp P) :=
  IsCompl.of_eq hK1 (B.sum_eq_top hP hK1 hOML)

end KreinLattice.HForm
