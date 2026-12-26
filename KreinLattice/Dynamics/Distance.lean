import KreinLattice.Dynamics.Trichotomy
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# The distance between two splitting atoms

Let `E` be a complex vector space with a hermitian form `B` that has **one positive direction**:
every nonzero vector orthogonal to a positive vector is negative (`OnePlus`). Then a positive
atom `ℂ x` is a splitting element (`E = ℂ x ⊕ x′`, with `x′` negative), and the positive atoms
are the points of a hyperbolic space. This file defines the distance between two of them and
proves that it is a distance.

For positive vectors `x`, `y` put

  `coshHalf B x y = |B(x, y)| / √(B(x, x) B(y, y))`,
  `splitDist B x y = 2 arcosh (coshHalf B x y)`.

In a Hilbert space the first number is the cosine of the angle between `x` and `y`, at most one,
and its square is the transition probability. Here it is at least one.

## Main results

* `coshHalf_smul_left`, `coshHalf_smul_right`: the number depends only on the atoms `ℂ x`, `ℂ y`.
* `coshHalf_isometry`: a motion preserves it.
* `one_le_coshHalf` (**reversed Cauchy–Schwarz**): `B(x, x) B(y, y) ≤ |B(x, y)|²`.
* `splitDist_eq_zero_iff`: the distance is zero iff `y` lies on the atom `ℂ x`.
* `splitDist_comm`, `splitDist_nonneg`, `splitDist_triangle`: symmetry, sign, triangle inequality.

## Proof

For the reversed Cauchy–Schwarz inequality: `w = B(x, x) y − B(x, y) x` is orthogonal to `x`, so
`B(w, w) ≤ 0`, and `B(w, w) = B(x, x) (B(x, x) B(y, y) − |B(x, y)|²)`. For the triangle
inequality: project `x` and `z` on `y′`, where minus the form is positive, and use the ordinary
Cauchy–Schwarz inequality there. This gives
`cosh(d(x,z)/2) ≤ cosh(d(x,y)/2) cosh(d(y,z)/2) + sinh(d(x,y)/2) sinh(d(y,z)/2)`.
-/

namespace KreinLattice.Dynamics

open scoped ComplexConjugate

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable {B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ}

/-! ### Definitions -/

variable (B) in
/-- **One positive direction**: a nonzero vector orthogonal to a positive vector is negative.
So every positive atom is a splitting element. -/
def OnePlus : Prop :=
  ∀ y w : E, 0 < (B y y).re → B y w = 0 → w ≠ 0 → (B w w).re < 0

variable (B) in
/-- `|B(x, y)| / √(B(x, x) B(y, y))`: the hyperbolic cosine of half the distance between the
positive atoms `ℂ x` and `ℂ y`. -/
noncomputable def coshHalf (x y : E) : ℝ := ‖B x y‖ / √((B x x).re * (B y y).re)

variable (B) in
/-- The distance between the positive atoms `ℂ x` and `ℂ y`. -/
noncomputable def splitDist (x y : E) : ℝ := 2 * Real.arcosh (coshHalf B x y)

/-! ### Computing with a hermitian form -/

/-- `B(x, x)` is real. -/
theorem self_real (hH : B.IsSymm) (x : E) : B x x = ((B x x).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (hH.eq x x)).symm

/-- `B(x, y) B(y, x) = |B(x, y)|²`. -/
theorem mul_swap (hH : B.IsSymm) (x y : E) : B x y * B y x = (‖B x y‖ : ℂ) ^ 2 := by
  rw [← hH.eq x y, Complex.mul_conj']

/-- `|B(y, x)| = |B(x, y)|`. -/
theorem norm_swap (hH : B.IsSymm) (x y : E) : ‖B y x‖ = ‖B x y‖ := by
  rw [← hH.eq x y, RCLike.norm_conj]

/-- The form on two combinations of two vectors, written out. -/
theorem expand (a b c d : ℂ) (x y x' y' : E) :
    B (a • x + b • y) (c • x' + d • y') =
      conj a * c * B x x' + conj a * d * B x y' + conj b * c * B y x' + conj b * d * B y y' := by
  simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
    map_smul, smul_eq_mul]
  ring

/-! ### The number depends only on the atoms, and motions preserve it -/

/-- Symmetry of `coshHalf`. -/
theorem coshHalf_comm (hH : B.IsSymm) (x y : E) : coshHalf B x y = coshHalf B y x := by
  unfold coshHalf
  rw [norm_swap hH y x, mul_comm]

/-- `coshHalf` does not change if the first vector is replaced by a nonzero multiple. -/
theorem coshHalf_smul_left (hH : B.IsSymm) {c : ℂ} (hc : c ≠ 0) (x y : E) :
    coshHalf B (c • x) y = coshHalf B x y := by
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h1 : ‖B (c • x) y‖ = ‖c‖ * ‖B x y‖ := by
    rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, norm_mul]
    simp
  have h2 : (B (c • x) (c • x)).re = ‖c‖ ^ 2 * (B x x).re := by
    have e : B (c • x) (c • x) = ((‖c‖ ^ 2 * (B x x).re : ℝ) : ℂ) := by
      simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul]
      rw [self_real hH x]
      push_cast
      linear_combination ((B x x).re : ℂ) * Complex.conj_mul' c
    rw [e, Complex.ofReal_re]
  unfold coshHalf
  rw [h1, h2, mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq hc'.le,
    mul_div_mul_left _ _ hc'.ne']

/-- `coshHalf` does not change if the second vector is replaced by a nonzero multiple. -/
theorem coshHalf_smul_right (hH : B.IsSymm) {c : ℂ} (hc : c ≠ 0) (x y : E) :
    coshHalf B x (c • y) = coshHalf B x y := by
  rw [coshHalf_comm hH, coshHalf_smul_left hH hc, coshHalf_comm hH]

/-- A motion preserves `coshHalf`. -/
theorem coshHalf_isometry {U : E →ₗ[ℂ] E} (hU : IsIsometry B U) (x y : E) :
    coshHalf B (U x) (U y) = coshHalf B x y := by
  unfold coshHalf
  rw [hU x y, hU x x, hU y y]

/-- A motion preserves the distance. -/
theorem splitDist_isometry {U : E →ₗ[ℂ] E} (hU : IsIsometry B U) (x y : E) :
    splitDist B (U x) (U y) = splitDist B x y := by
  unfold splitDist
  rw [coshHalf_isometry hU]

/-! ### The reversed Cauchy–Schwarz inequality -/

/-- The vector `w = X y − B(x, y) x` is orthogonal to `x`, and
`B(w, w) = X (X N − |B(x, y)|²)`, where `X = B(x, x)` and `N = B(y, y)`. -/
theorem residue (hH : B.IsSymm) {x y : E} {X N : ℝ} (hX : B x x = X) (hN : B y y = N) :
    B x ((X : ℂ) • y + (-(B x y)) • x) = 0 ∧
    B ((X : ℂ) • y + (-(B x y)) • x) ((X : ℂ) • y + (-(B x y)) • x) =
      ((X * (X * N - ‖B x y‖ ^ 2) : ℝ) : ℂ) := by
  have hc := mul_swap hH x y
  constructor
  · simp only [map_add, map_smul, smul_eq_mul, hX]
    ring
  · rw [expand, map_neg, hH.eq x y, Complex.conj_ofReal, hX, hN]
    push_cast
    linear_combination (-(X : ℂ)) * hc

/-- **Reversed Cauchy–Schwarz**, with the case of equality. -/
theorem reverse_cs (hH : B.IsSymm) (hP : OnePlus B) {x y : E} {X N : ℝ} (hX : B x x = X)
    (hN : B y y = N) (hX0 : 0 < X) :
    X * N ≤ ‖B x y‖ ^ 2 ∧ (X * N = ‖B x y‖ ^ 2 → ∃ c : ℂ, y = c • x) := by
  obtain ⟨hxw, hww⟩ := residue hH hX hN
  have hxpos : 0 < (B x x).re := by rw [hX, Complex.ofReal_re]; exact hX0
  constructor
  · -- `B(w, w) ≤ 0`, and `X > 0`
    by_contra h
    push Not at h
    have hpos : 0 < X * (X * N - ‖B x y‖ ^ 2) := mul_pos hX0 (sub_pos.mpr h)
    by_cases hw : (X : ℂ) • y + (-(B x y)) • x = 0
    · rw [hw, map_zero] at hww
      have : X * (X * N - ‖B x y‖ ^ 2) = 0 := by exact_mod_cast hww.symm
      linarith
    · have := hP x _ hxpos hxw hw
      rw [hww, Complex.ofReal_re] at this
      linarith
  · -- equality: `B(w, w) = 0`, so `w = 0`
    intro he
    have hw : (X : ℂ) • y + (-(B x y)) • x = 0 := by
      by_contra hw
      have := hP x _ hxpos hxw hw
      rw [hww, Complex.ofReal_re, he, sub_self, mul_zero] at this
      exact lt_irrefl _ this
    have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
    refine ⟨(X : ℂ)⁻¹ * B x y, ?_⟩
    have h1 : (X : ℂ) • y = B x y • x := by
      rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at hw
      exact hw
    rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hXc, one_smul]

/-- For positive `x` and `y`: `coshHalf B x y ≥ 1`. -/
theorem one_le_coshHalf (hH : B.IsSymm) (hP : OnePlus B) {x y : E} (hx : 0 < (B x x).re)
    (hy : 0 < (B y y).re) : 1 ≤ coshHalf B x y := by
  have h := (reverse_cs hH hP (self_real hH x) (self_real hH y) hx).1
  unfold coshHalf
  rw [one_le_div (Real.sqrt_pos.mpr (mul_pos hx hy))]
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, h⟩

/-- For positive `x` and `y`: `coshHalf B x y = 1` iff `y` lies on the atom `ℂ x`. -/
theorem coshHalf_eq_one_iff (hH : B.IsSymm) (hP : OnePlus B) {x y : E} (hx : 0 < (B x x).re)
    (hy : 0 < (B y y).re) : coshHalf B x y = 1 ↔ ∃ c : ℂ, y = c • x := by
  have hpos := mul_pos hx hy
  constructor
  · intro h
    refine (reverse_cs hH hP (self_real hH x) (self_real hH y) hx).2 ?_
    unfold coshHalf at h
    rw [div_eq_one_iff_eq (Real.sqrt_pos.mpr hpos).ne'] at h
    rw [h, Real.sq_sqrt hpos.le]
  · rintro ⟨c, rfl⟩
    have hc : c ≠ 0 := by
      rintro rfl
      rw [zero_smul, map_zero] at hy
      simp at hy
    rw [coshHalf_smul_right hH hc]
    unfold coshHalf
    have e : ‖B x x‖ = (B x x).re := by
      rw [self_real hH x, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs,
        abs_of_pos hx]
    rw [e, ← sq, Real.sqrt_sq hx.le, div_self hx.ne']

/-! ### The triangle inequality -/

/-- **Cauchy–Schwarz on `y′`**, where the form is negative: `|B(u, v)|² ≤ B(u, u) B(v, v)` for
`u`, `v` orthogonal to a positive `y`. -/
theorem cs_neg (hH : B.IsSymm) (hP : OnePlus B) {y u v : E} (hy : 0 < (B y y).re)
    (hu : B y u = 0) (hv : B y v = 0) {a b : ℝ} (ha : B u u = a) (hb : B v v = b) :
    ‖B u v‖ ^ 2 ≤ a * b := by
  have hc := mul_swap hH u v
  by_cases hv0 : v = 0
  · subst hv0
    have hb0 : b = 0 := by
      rw [map_zero] at hb
      exact_mod_cast hb.symm
    rw [map_zero, norm_zero, hb0]
    simp
  · have hbneg : b < 0 := by
      have := hP y v hy hv hv0
      rwa [hb, Complex.ofReal_re] at this
    -- `w = b u − B(v, u) v` is orthogonal to `y`, and `B(w, w) = b (a b − |B(u, v)|²)`
    have hyw : B y ((b : ℂ) • u + (-(B v u)) • v) = 0 := by
      simp only [map_add, map_smul, smul_eq_mul, hu, hv]
      ring
    have hww : B ((b : ℂ) • u + (-(B v u)) • v) ((b : ℂ) • u + (-(B v u)) • v) =
        ((b * (a * b - ‖B u v‖ ^ 2) : ℝ) : ℂ) := by
      rw [expand, map_neg, hH.eq v u, Complex.conj_ofReal, ha, hb]
      push_cast
      linear_combination (-(b : ℂ)) * hc
    have hle : b * (a * b - ‖B u v‖ ^ 2) ≤ 0 := by
      by_cases hw : (b : ℂ) • u + (-(B v u)) • v = 0
      · rw [hw, map_zero] at hww
        have : b * (a * b - ‖B u v‖ ^ 2) = 0 := by exact_mod_cast hww.symm
        exact this.le
      · have := hP y _ hy hyw hw
        rw [hww, Complex.ofReal_re] at this
        exact this.le
    by_contra h
    push Not at h
    have := mul_pos_of_neg_of_neg hbneg (sub_neg.mpr h)
    linarith

/-- The core of the triangle inequality, without square roots:
`|N B(x, z) − B(x, y) B(y, z)|² ≤ (|B(x, y)|² − X N) (|B(y, z)|² − N Z)`. -/
theorem triangle_core (hH : B.IsSymm) (hP : OnePlus B) {x y z : E} {X N Z : ℝ}
    (hX : B x x = X) (hN : B y y = N) (hZ : B z z = Z) (hN0 : 0 < N) :
    ‖(N : ℂ) * B x z - B x y * B y z‖ ^ 2 ≤
      (‖B x y‖ ^ 2 - X * N) * (‖B y z‖ ^ 2 - N * Z) := by
  have hy : 0 < (B y y).re := by rw [hN, Complex.ofReal_re]; exact hN0
  have hc1 := mul_swap hH x y
  have hc2 := mul_swap hH y z
  -- the parts of `x` and `z` orthogonal to `y`, multiplied by `N`
  have hu : B y ((N : ℂ) • x + (-(B y x)) • y) = 0 := by
    simp only [map_add, map_smul, smul_eq_mul, hN]
    ring
  have hv : B y ((N : ℂ) • z + (-(B y z)) • y) = 0 := by
    simp only [map_add, map_smul, smul_eq_mul, hN]
    ring
  have huu : B ((N : ℂ) • x + (-(B y x)) • y) ((N : ℂ) • x + (-(B y x)) • y) =
      ((N * (N * X - ‖B x y‖ ^ 2) : ℝ) : ℂ) := by
    rw [expand, map_neg, hH.eq y x, Complex.conj_ofReal, hX, hN]
    push_cast
    linear_combination (-(N : ℂ)) * hc1
  have hvv : B ((N : ℂ) • z + (-(B y z)) • y) ((N : ℂ) • z + (-(B y z)) • y) =
      ((N * (N * Z - ‖B y z‖ ^ 2) : ℝ) : ℂ) := by
    rw [expand, map_neg, hH.eq y z, Complex.conj_ofReal, hZ, hN]
    push_cast
    linear_combination (-(N : ℂ)) * hc2
  have huv : B ((N : ℂ) • x + (-(B y x)) • y) ((N : ℂ) • z + (-(B y z)) • y) =
      (N : ℂ) * ((N : ℂ) * B x z - B x y * B y z) := by
    rw [expand, map_neg, hH.eq y x, Complex.conj_ofReal, hN]
    ring
  have h := cs_neg hH hP hy hu hv huu hvv
  rw [huv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN0, mul_pow] at h
  have hN2 : 0 < N ^ 2 := pow_pos hN0 2
  refine le_of_mul_le_mul_left ?_ hN2
  calc N ^ 2 * ‖(N : ℂ) * B x z - B x y * B y z‖ ^ 2
      ≤ N * (N * X - ‖B x y‖ ^ 2) * (N * (N * Z - ‖B y z‖ ^ 2)) := h
    _ = N ^ 2 * ((‖B x y‖ ^ 2 - X * N) * (‖B y z‖ ^ 2 - N * Z)) := by ring

/-- The triangle inequality for `coshHalf`: with `a = cosh(d(x,y)/2)`, `b = cosh(d(y,z)/2)`,
`cosh(d(x,z)/2) ≤ a b + √(a² − 1) √(b² − 1)`. -/
theorem coshHalf_triangle (hH : B.IsSymm) (hP : OnePlus B) {x y z : E} (hx : 0 < (B x x).re)
    (hy : 0 < (B y y).re) (hz : 0 < (B z z).re) :
    coshHalf B x z ≤ coshHalf B x y * coshHalf B y z +
      √(coshHalf B x y ^ 2 - 1) * √(coshHalf B y z ^ 2 - 1) := by
  have hX := self_real hH x
  have hN := self_real hH y
  have hZ := self_real hH z
  have hA : 0 ≤ ‖B x y‖ ^ 2 - (B x x).re * (B y y).re :=
    sub_nonneg.mpr (reverse_cs hH hP hX hN hx).1
  have hC : 0 ≤ ‖B y z‖ ^ 2 - (B y y).re * (B z z).re :=
    sub_nonneg.mpr (reverse_cs hH hP hN hZ hy).1
  -- step 1: `N |B(x, z)| ≤ |B(x, y)| |B(y, z)| + √A √C`
  have hcore := triangle_core hH hP hX hN hZ hy
  have h1 : ‖((B y y).re : ℂ) * B x z - B x y * B y z‖ ≤
      √(‖B x y‖ ^ 2 - (B x x).re * (B y y).re) * √(‖B y z‖ ^ 2 - (B y y).re * (B z z).re) := by
    rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le hcore
  have h2 : (B y y).re * ‖B x z‖ ≤ ‖B x y‖ * ‖B y z‖ +
      √(‖B x y‖ ^ 2 - (B x x).re * (B y y).re) * √(‖B y z‖ ^ 2 - (B y y).re * (B z z).re) := by
    have e : (B y y).re * ‖B x z‖ = ‖((B y y).re : ℂ) * B x z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
    have t := norm_sub_norm_le (((B y y).re : ℂ) * B x z) (B x y * B y z)
    rw [norm_mul (B x y)] at t
    rw [e]
    linarith
  -- step 2: divide by the square roots
  have hXN := mul_pos hx hy
  have hNZ := mul_pos hy hz
  have hXZ := mul_pos hx hz
  have sXN := Real.sqrt_pos.mpr hXN
  have sNZ := Real.sqrt_pos.mpr hNZ
  have sXZ := Real.sqrt_pos.mpr hXZ
  have e1 : √(coshHalf B x y ^ 2 - 1) =
      √(‖B x y‖ ^ 2 - (B x x).re * (B y y).re) / √((B x x).re * (B y y).re) := by
    rw [← Real.sqrt_div hA]
    congr 1
    unfold coshHalf
    rw [div_pow, Real.sq_sqrt hXN.le]
    field_simp
  have e2 : √(coshHalf B y z ^ 2 - 1) =
      √(‖B y z‖ ^ 2 - (B y y).re * (B z z).re) / √((B y y).re * (B z z).re) := by
    rw [← Real.sqrt_div hC]
    congr 1
    unfold coshHalf
    rw [div_pow, Real.sq_sqrt hNZ.le]
    field_simp
  have hs : √((B x x).re * (B y y).re) * √((B y y).re * (B z z).re) =
      (B y y).re * √((B x x).re * (B z z).re) := by
    rw [← Real.sqrt_mul hXN.le,
      show (B x x).re * (B y y).re * ((B y y).re * (B z z).re) =
        (B y y).re ^ 2 * ((B x x).re * (B z z).re) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hy.le]
  rw [e1, e2]
  unfold coshHalf
  rw [div_mul_div_comm, div_mul_div_comm, ← add_div, hs, div_le_div_iff₀ sXZ (mul_pos hy sXZ)]
  nlinarith [mul_le_mul_of_nonneg_right h2 sXZ.le]

/-! ### The distance -/

/-- The distance is symmetric. -/
theorem splitDist_comm (hH : B.IsSymm) (x y : E) : splitDist B x y = splitDist B y x := by
  unfold splitDist
  rw [coshHalf_comm hH]

/-- The distance between positive atoms is not negative. -/
theorem splitDist_nonneg (hH : B.IsSymm) (hP : OnePlus B) {x y : E} (hx : 0 < (B x x).re)
    (hy : 0 < (B y y).re) : 0 ≤ splitDist B x y :=
  mul_nonneg zero_le_two (Real.arcosh_nonneg (one_le_coshHalf hH hP hx hy))

/-- The distance is zero iff the two vectors span the same atom. -/
theorem splitDist_eq_zero_iff (hH : B.IsSymm) (hP : OnePlus B) {x y : E} (hx : 0 < (B x x).re)
    (hy : 0 < (B y y).re) : splitDist B x y = 0 ↔ ∃ c : ℂ, y = c • x := by
  unfold splitDist
  rw [mul_eq_zero, or_iff_right two_ne_zero,
    Real.arcosh_eq_zero_iff (one_le_coshHalf hH hP hx hy), coshHalf_eq_one_iff hH hP hx hy]

/-- **The triangle inequality** for the distance between positive atoms. -/
theorem splitDist_triangle (hH : B.IsSymm) (hP : OnePlus B) {x y z : E} (hx : 0 < (B x x).re)
    (hy : 0 < (B y y).re) (hz : 0 < (B z z).re) :
    splitDist B x z ≤ splitDist B x y + splitDist B y z := by
  have ha := one_le_coshHalf hH hP hx hy
  have hb := one_le_coshHalf hH hP hy hz
  have hc := one_le_coshHalf hH hP hx hz
  have hα := Real.arcosh_nonneg ha
  have hβ := Real.arcosh_nonneg hb
  -- `cosh(α + β) = a b + √(a² − 1) √(b² − 1)`
  have hsum : Real.cosh (Real.arcosh (coshHalf B x y) + Real.arcosh (coshHalf B y z)) =
      coshHalf B x y * coshHalf B y z +
        √(coshHalf B x y ^ 2 - 1) * √(coshHalf B y z ^ 2 - 1) := by
    rw [Real.cosh_add, Real.cosh_arcosh ha, Real.cosh_arcosh hb, Real.sinh_arcosh ha,
      Real.sinh_arcosh hb]
  have hle : Real.arcosh (coshHalf B x z) ≤
      Real.arcosh (coshHalf B x y) + Real.arcosh (coshHalf B y z) := by
    rw [← Real.arcosh_cosh (add_nonneg hα hβ),
      Real.arcosh_le_arcosh (lt_of_lt_of_le one_pos hc) (Real.cosh_pos _), hsum]
    exact coshHalf_triangle hH hP hx hy hz
  unfold splitDist
  linarith

end KreinLattice.Dynamics
