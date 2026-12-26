import KreinLattice.Dynamics.Distance

/-!
# The cross ratio of two splitting atoms and their complements

The smallest example: `ℂ²` with the form `B(x, y) = x₁* y₁ − x₂* y₂` (`plane`). Its lattice has
height two; the atoms are the points of a projective line. The complement of the atom `ℂ x` is
the atom `ℂ x^⊥` with `x^⊥ = (x₂*, x₁*)` (`perpVec`). In the coordinate `z` of the atom
`ℂ (1, z)` this is the reflection `z ↦ 1 / z*` in the unit circle.

Four atoms on a line have a cross ratio (`crossRatio`). This file proves that the cross ratio
of two atoms and their complements is read off from the form:

  `(p, q; p′, q′) = B(x, x) B(y, y) / |B(x, y)|² = 1 / cosh² (d / 2)`,

with `d` the distance of `Distance.lean`. So the distance between two splitting atoms is
determined by the lattice with `′`: by the four atoms `p`, `q`, `p′`, `q′` on the line.

## Main results

* `plane_isSymm`, `plane_onePlus`: the form is hermitian and has one positive direction.
* `plane_perpVec`, `perpVec_coord`: `x^⊥` is orthogonal to `x`; in coordinates `z′ = 1 / z*`.
* `crossRatio_smul`: the cross ratio depends only on the four atoms.
* `crossRatio_coord`: for `ℂ (1, a)`, … it is the usual `(c − a)(d − b) / ((d − a)(c − b))`.
* `crossRatio_perp`: `(p, q; p′, q′) = B(x, x) B(y, y) / (B(x, y) B(y, x))`.
* `crossRatio_eq_coshHalf`: for positive `x`, `y` this is `1 / coshHalf² `.
* `crossRatio_disc`: for `x = (1, z₁)`, `y = (1, z₂)` it is
  `(1 − |z₁|²)(1 − |z₂|²) / |1 − z₁* z₂|²`.
-/

namespace KreinLattice.Dynamics

open scoped ComplexConjugate

/-! ### The form on `ℂ²` -/

/-- The form `B(x, y) = x₁* y₁ − x₂* y₂` on `ℂ²`: one positive and one negative direction. -/
noncomputable def plane : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun x y ↦ conj (x 0) * y 0 - conj (x 1) * y 1)
    (fun x x' y ↦ by simp only [Pi.add_apply, map_add]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring)
    (fun x y y' ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

theorem plane_apply (x y : Fin 2 → ℂ) :
    plane x y = conj (x 0) * y 0 - conj (x 1) * y 1 := rfl

/-- The form is hermitian. -/
theorem plane_isSymm : plane.IsSymm :=
  ⟨fun x y ↦ by
    simp only [plane_apply, map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring⟩

/-- `B(x, x) = |x₁|² − |x₂|²`. -/
theorem plane_self (x : Fin 2 → ℂ) : plane x x = ((‖x 0‖ ^ 2 - ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
  rw [plane_apply, Complex.conj_mul', Complex.conj_mul']
  push_cast
  rfl

/-- The form has one positive direction: a nonzero vector orthogonal to a positive vector is
negative. -/
theorem plane_onePlus : OnePlus plane := by
  intro y w hy hyw hw
  rw [plane_self, Complex.ofReal_re] at hy ⊢
  -- `|y₁| |w₁| = |y₂| |w₂|`
  have hn : ‖y 0‖ * ‖w 0‖ = ‖y 1‖ * ‖w 1‖ := by
    rw [plane_apply, sub_eq_zero] at hyw
    have := congrArg norm hyw
    rwa [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj] at this
  have hab : ‖y 1‖ < ‖y 0‖ := by nlinarith [norm_nonneg (y 0), norm_nonneg (y 1)]
  by_contra h
  -- otherwise `|w₂| ≤ |w₁|`, and then both are zero
  have hcd : ‖w 1‖ ≤ ‖w 0‖ := by nlinarith [norm_nonneg (w 0), norm_nonneg (w 1)]
  have hd : ‖w 1‖ = 0 := by
    have h1 : ‖y 0‖ * ‖w 1‖ ≤ ‖y 1‖ * ‖w 1‖ :=
      hn ▸ mul_le_mul_of_nonneg_left hcd (norm_nonneg _)
    nlinarith [norm_nonneg (w 1), norm_nonneg (y 1)]
  have hc : ‖w 0‖ = 0 := by
    rw [hd, mul_zero] at hn
    rcases mul_eq_zero.mp hn with h0 | h0
    · rw [h0] at hab
      exact absurd hab (not_lt.mpr (norm_nonneg _))
    · exact h0
  refine hw (funext fun i ↦ ?_)
  fin_cases i
  · exact norm_eq_zero.mp hc
  · exact norm_eq_zero.mp hd

/-! ### The complement of an atom -/

/-- `x^⊥ = (x₂*, x₁*)`: a vector that spans the complement of the atom `ℂ x`. -/
noncomputable def perpVec (x : Fin 2 → ℂ) : Fin 2 → ℂ := ![conj (x 1), conj (x 0)]

/-- `x^⊥` is orthogonal to `x`. -/
theorem plane_perpVec (x : Fin 2 → ℂ) : plane x (perpVec x) = 0 := by
  simp only [plane_apply, perpVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `x^⊥` is not zero if `x` is not zero. -/
theorem perpVec_ne_zero {x : Fin 2 → ℂ} (hx : x ≠ 0) : perpVec x ≠ 0 := by
  intro h
  refine hx (funext fun i ↦ ?_)
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [perpVec, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
    map_eq_zero] at h0 h1
  fin_cases i
  · exact h1
  · exact h0

/-- In the coordinate `z` of the atom `ℂ (1, z)` the complement is `z′ = 1 / z*`: the
reflection in the unit circle. -/
theorem perpVec_coord {z : ℂ} (hz : z ≠ 0) :
    perpVec ![1, z] = conj z • ![1, (conj z)⁻¹] := by
  have hz' : conj z ≠ 0 := (map_ne_zero _).mpr hz
  funext i
  fin_cases i
  · simp [perpVec]
  · simp [perpVec, hz']

/-! ### The cross ratio -/

/-- The determinant of two vectors of `ℂ²`. It is zero iff they span the same atom. -/
def det2 (x y : Fin 2 → ℂ) : ℂ := x 0 * y 1 - x 1 * y 0

/-- The **cross ratio** of the four atoms spanned by `a`, `b`, `c`, `d`. -/
noncomputable def crossRatio (a b c d : Fin 2 → ℂ) : ℂ :=
  det2 a c * det2 b d / (det2 a d * det2 b c)

theorem det2_smul_left (s : ℂ) (x y : Fin 2 → ℂ) : det2 (s • x) y = s * det2 x y := by
  simp only [det2, Pi.smul_apply, smul_eq_mul]
  ring

theorem det2_smul_right (s : ℂ) (x y : Fin 2 → ℂ) : det2 x (s • y) = s * det2 x y := by
  simp only [det2, Pi.smul_apply, smul_eq_mul]
  ring

/-- The cross ratio depends only on the four atoms, not on the vectors that span them. -/
theorem crossRatio_smul {s t u v : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (a b c d : Fin 2 → ℂ) :
    crossRatio (s • a) (t • b) (u • c) (v • d) = crossRatio a b c d := by
  unfold crossRatio
  simp only [det2_smul_left, det2_smul_right]
  have h : s * t * u * v ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hs ht) hu) hv
  rw [eq_comm, ← mul_div_mul_left _ _ h]
  congr 1 <;> ring

/-- For the atoms with coordinates `a`, `b`, `c`, `d` this is the usual cross ratio. -/
theorem crossRatio_coord (a b c d : ℂ) :
    crossRatio ![1, a] ![1, b] ![1, c] ![1, d] = (c - a) * (d - b) / ((d - a) * (c - b)) := by
  simp [crossRatio, det2]

/-- `det(x, y^⊥) = B(y, x)`. -/
theorem det2_perpVec (x y : Fin 2 → ℂ) : det2 x (perpVec y) = plane y x := by
  simp only [det2, perpVec, plane_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **The cross ratio of two atoms and their complements**, in terms of the form:
`(p, q; p′, q′) = B(x, x) B(y, y) / (B(x, y) B(y, x))`. -/
theorem crossRatio_perp (x y : Fin 2 → ℂ) :
    crossRatio x y (perpVec x) (perpVec y) = plane x x * plane y y / (plane x y * plane y x) := by
  unfold crossRatio
  rw [det2_perpVec, det2_perpVec, det2_perpVec, det2_perpVec, mul_comm (plane y x)]

/-- **The cross ratio gives the distance**: for positive `x`, `y`,
`(p, q; p′, q′) = 1 / cosh² (d / 2)`. -/
theorem crossRatio_eq_coshHalf {x y : Fin 2 → ℂ} (hx : 0 < (plane x x).re)
    (hy : 0 < (plane y y).re) :
    crossRatio x y (perpVec x) (perpVec y) = ((1 / coshHalf plane x y ^ 2 : ℝ) : ℂ) := by
  rw [crossRatio_perp, mul_swap plane_isSymm, self_real plane_isSymm x,
    self_real plane_isSymm y]
  unfold coshHalf
  rw [div_pow, Real.sq_sqrt (mul_pos hx hy).le, one_div_div]
  push_cast
  rfl

/-- In coordinates: for `x = (1, z₁)` and `y = (1, z₂)`,
`(p, q; p′, q′) = (1 − |z₁|²)(1 − |z₂|²) / |1 − z₁* z₂|²`. -/
theorem crossRatio_disc (z₁ z₂ : ℂ) :
    crossRatio ![1, z₁] ![1, z₂] (perpVec ![1, z₁]) (perpVec ![1, z₂]) =
      (((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) / ‖1 - conj z₁ * z₂‖ ^ 2 : ℝ) : ℂ) := by
  have e : plane ![1, z₁] ![1, z₂] = 1 - conj z₁ * z₂ := by
    simp [plane_apply]
  rw [crossRatio_perp, mul_swap plane_isSymm, plane_self, plane_self, e]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_one, one_pow]
  push_cast
  rfl

/-- The distance between the atoms with coordinates `z₁`, `z₂` in the unit disc:
`cosh² (d / 2) = |1 − z₁* z₂|² / ((1 − |z₁|²)(1 − |z₂|²))`. -/
theorem coshHalf_disc {z₁ z₂ : ℂ} (h₁ : ‖z₁‖ < 1) (h₂ : ‖z₂‖ < 1) :
    coshHalf plane ![1, z₁] ![1, z₂] ^ 2 =
      ‖1 - conj z₁ * z₂‖ ^ 2 / ((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2)) := by
  have e : plane ![1, z₁] ![1, z₂] = 1 - conj z₁ * z₂ := by
    simp [plane_apply]
  have p₁ : 0 < 1 - ‖z₁‖ ^ 2 := by nlinarith [norm_nonneg z₁]
  have p₂ : 0 < 1 - ‖z₂‖ ^ 2 := by nlinarith [norm_nonneg z₂]
  unfold coshHalf
  rw [div_pow, e, plane_self, plane_self, Complex.ofReal_re, Complex.ofReal_re]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_one, one_pow]
  rw [Real.sq_sqrt (mul_pos p₁ p₂).le]

end KreinLattice.Dynamics
