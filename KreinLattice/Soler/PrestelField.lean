import KreinLattice.Soler.PrestelDedekind

/-!
# Prestel: the real line in D and a square root of −1

Ingredients for identifying D, assuming all symmetric scalars are central
(`SymCentral D`). From F ≅ ℝ (`isoR`):

1. ι : ℝ → D, the embedding through F (`iota`); its image consists exactly of the
   symmetric scalars (`iota_surj`).
2. `normalize_unit`: for skew y ≠ 0 (y* = −y), y·y* = −y² is a nonzero length, hence
   positive; with s = √(y·y*) we get (y/s)² = −1.
3. `sqrt_neg_one`: if * is not the identity, take y = d − d* for some d with d* ≠ d; this
   gives j with j² = −1 and j* = −j.

Prestel states the conclusion in one sentence ("[K : F] ≤ 2"); the identification of D
with ℝ, ℂ or ℍ is carried out in `KreinLattice.Soler.CentralField`.
-/

namespace KreinLattice

namespace HForm

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable [Fact (SymCentral D)] {B : HForm D E}

namespace Prestel33

variable (A : Prestel33 B)

/-- `value` as a ring homomorphism F → D. -/
def valueHom : Fsym A →+* D where
  toFun := value
  map_one' := value_one
  map_mul' := value_mul
  map_zero' := value_zero
  map_add' := value_add

/-- **The embedding ι : ℝ → D**, through F ≅ ℝ. -/
noncomputable def iota : ℝ →+* D := (valueHom A).comp (isoR A).symm.toRingHom

omit [Fact (SymCentral D)] in
/-- ι(t) is symmetric. -/
theorem iota_star (t : ℝ) : star (iota A t) = iota A t := value_star _

omit [Fact (SymCentral D)] in
/-- ι(t) is central. -/
theorem iota_central (t : ℝ) (x : D) : Commute x (iota A t) := value_central _ x

/-- **Every symmetric scalar d is ι(t)**, with t = φ(d). -/
theorem iota_surj {d : D} (hd : star d = d) : iota A (isoR A (mkS d hd)) = d := by
  change value ((isoR A).symm (isoR A (mkS d hd))) = d
  rw [RingEquiv.symm_apply_apply, value_mkS]

/-- φ is nonnegative on lengths: if d ∈ P, then φ(d) ≥ 0. -/
theorem isoR_nonneg {d : D} (hd : d ∈ B.Lengths) :
    0 ≤ isoR A (mkS d (length_symm hd)) := by
  have h0 : (0 : Fsym A) ≤ mkS d (length_symm hd) := by
    rw [le_iff, value_mkS, value_zero, sub_zero]; exact hd
  have := toRHom_mono A h0
  rwa [map_zero] at this

omit [Fact (SymCentral D)] in
/-- If y is skew (y* = −y) and s is symmetric and central, then y/s is skew. -/
theorem normalize_star {y s : D} (hy : star y = -y) (hs : star s = s)
    (hsc : ∀ x : D, Commute x s) : star (y * s⁻¹) = -(y * s⁻¹) := by
  rw [star_mul, star_inv₀, hs, hy, mul_neg, ← ((hsc y).inv_right₀).eq]

include A in
/-- **Normalization.** For skew y ≠ 0 (y* = −y) there is a symmetric s ≠ 0 with
(y/s)² = −1, namely s = ι(√(y·y*)); y·y* = −y² is a nonzero length, hence positive. -/
theorem normalize_unit {y : D} (hy : star y = -y) (hy0 : y ≠ 0) :
    ∃ s : D, star s = s ∧ s ≠ 0 ∧ y * s⁻¹ * (y * s⁻¹) = -1 := by
  -- q = y·y* ∈ P and q = −y²
  have hqP : y * star y ∈ B.Lengths := by
    have := length_smul A.one_length y
    rwa [mul_one] at this
  have hq : y * star y = -(y * y) := by rw [hy, mul_neg]
  -- s = √q, through ι
  set t := isoR A (mkS (y * star y) (length_symm hqP))
  have ht : 0 ≤ t := A.isoR_nonneg hqP
  obtain ⟨s, hs⟩ : ∃ s : D, s = iota A (Real.sqrt t) := ⟨_, rfl⟩
  have hss : s * s = -(y * y) := by
    rw [hs, ← map_mul, Real.mul_self_sqrt ht, iota_surj, hq]
  have hs0 : s ≠ 0 := fun h ↦ hy0 (by
    rw [h, mul_zero, zero_eq_neg] at hss
    exact mul_self_eq_zero.1 hss)
  have hsst : star s = s := by rw [hs]; exact iota_star A _
  have hsc : ∀ x : D, Commute x s := fun x ↦ (Fact.out (p := SymCentral D)) s hsst x
  refine ⟨s, hsst, hs0, ?_⟩
  -- (y/s)(y/s) = y²/s², since s is central
  calc y * s⁻¹ * (y * s⁻¹) = (y * y) * (s * s)⁻¹ := by
        rw [mul_inv_rev]
        simp only [mul_assoc]
        rw [← mul_assoc s⁻¹ y s⁻¹, ← ((hsc y).inv_right₀).eq, mul_assoc]
    _ = -1 := by rw [hss, inv_neg, mul_neg, mul_inv_cancel₀ (mul_ne_zero hy0 hy0)]

include A in
/-- **A square root of −1**: if * is not the identity, there is j ∈ D with j² = −1 and
j* = −j. Normalize d − d*. -/
theorem sqrt_neg_one (h : ∃ d : D, star d ≠ d) :
    ∃ j : D, j * j = -1 ∧ star j = -j := by
  obtain ⟨d, hd⟩ := h
  have his : star (d - star d) = -(d - star d) := by rw [star_sub, star_star, neg_sub]
  have hi0 : d - star d ≠ 0 := sub_ne_zero.2 (Ne.symm hd)
  obtain ⟨s, hss, -, hj⟩ := A.normalize_unit his hi0
  exact ⟨_, hj, normalize_star his hss fun x ↦ (Fact.out (p := SymCentral D)) s hss x⟩

end Prestel33

end HForm

end KreinLattice
