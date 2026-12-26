import KreinLattice.Dynamics.CrossRatio

/-!
# The coupling is the hyperbolic tangent of the distance

The example of a motion in the smallest Krein lattice: `ℂ²` with the form `plane` and

  `H = ( 1  g ; −g  −1 )`,   `g` real.

`H` is self-adjoint for the form, so `exp(−itH)` is a motion, and an eigenvector of `H` spans a
fixed atom. For `g = 0` the fixed splitting atom is `p₀ = ℂ (1, 0)`. For `0 ≤ g < 1` there is
still a fixed splitting atom `p`; it has moved away from `p₀` over a distance `d` with

  `g = tanh d`.

So the coupling `g` is the hyperbolic tangent of the distance over which the splitting atom has
moved. At `g = 1` the distance is infinite.

## Main results

* `ham_selfAdjoint`: `B(Hx, y) = B(x, Hy)`.
* `ham_fixedVec`, `fixedVec_pos`: for `0 ≤ g < 1` the vector `(1, −g / (1 + √(1 − g²)))` is a
  positive eigenvector, with eigenvalue `√(1 − g²)`.
* `tanh_splitDist_fixedVec`: `tanh d = g`, with `d` the distance from `p₀` to this atom.
* `ham_bogVec`, `splitDist_bogVec`: with `g = tanh 2r` the eigenvector is `(cosh r, −sinh r)`
  (the Bogoliubov transformation with squeezing parameter `r`), the eigenvalue is `1 / cosh 2r`
  and the distance is `2r`.
-/

namespace KreinLattice.Dynamics

open scoped ComplexConjugate

/-! ### The Hamiltonian -/

/-- `H = ( 1  g ; −g  −1 )` on `ℂ²`. -/
noncomputable def ham (g : ℝ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun x := ![x 0 + g * x 1, -(g * x 0) - x 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

theorem ham_apply (g : ℝ) (x : Fin 2 → ℂ) :
    ham g x = ![x 0 + g * x 1, -(g * x 0) - x 1] := rfl

/-- `H` is self-adjoint for the form: `B(Hx, y) = B(x, Hy)`. -/
theorem ham_selfAdjoint (g : ℝ) (x y : Fin 2 → ℂ) : plane (ham g x) y = plane x (ham g y) := by
  simp only [plane_apply, ham_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add,
    map_sub, map_neg, map_mul, Complex.conj_ofReal]
  ring

/-- The vector `(1, 0)`: it spans the fixed splitting atom `p₀` for `g = 0`. -/
def baseVec : Fin 2 → ℂ := ![1, 0]

theorem ham_baseVec : ham 0 baseVec = baseVec := by
  ext i
  fin_cases i <;> simp [ham_apply, baseVec]

/-! ### The fixed splitting atom for `0 ≤ g < 1` -/

/-- The coordinate `z = −g / (1 + √(1 − g²))` of the fixed splitting atom. -/
noncomputable def fixedCoord (g : ℝ) : ℝ := -g / (1 + √(1 - g ^ 2))

/-- The vector `(1, z)` that spans the fixed splitting atom. -/
noncomputable def fixedVec (g : ℝ) : Fin 2 → ℂ := ![1, (fixedCoord g : ℂ)]

/-- `√(1 − g²) > 0` and its square, for `0 ≤ g < 1`. -/
theorem sqrt_facts {g : ℝ} (h0 : 0 ≤ g) (h1 : g < 1) :
    0 < √(1 - g ^ 2) ∧ √(1 - g ^ 2) ^ 2 = 1 - g ^ 2 := by
  have hpos : 0 < 1 - g ^ 2 := by nlinarith
  exact ⟨Real.sqrt_pos.mpr hpos, Real.sq_sqrt hpos.le⟩

/-- `(1, z)` is an eigenvector of `H` with eigenvalue `√(1 − g²)`: it spans a fixed atom. -/
theorem ham_fixedVec {g : ℝ} (h0 : 0 ≤ g) (h1 : g < 1) :
    ham g (fixedVec g) = ((√(1 - g ^ 2) : ℝ) : ℂ) • fixedVec g := by
  obtain ⟨hs, hs2⟩ := sqrt_facts h0 h1
  have hne : 1 + √(1 - g ^ 2) ≠ 0 := by positivity
  have e0 : 1 + g * fixedCoord g = √(1 - g ^ 2) := by
    unfold fixedCoord
    field_simp
    linear_combination -hs2
  have e1 : -(g * 1) - fixedCoord g = √(1 - g ^ 2) * fixedCoord g := by
    unfold fixedCoord
    field_simp
    ring
  ext i
  fin_cases i
  · simp only [ham_apply, fixedVec, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, mul_one]
    exact_mod_cast e0
  · simp only [ham_apply, fixedVec, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul]
    exact_mod_cast e1

/-- `z² < 1`: the fixed atom lies inside the unit circle. -/
theorem fixedCoord_sq_lt {g : ℝ} (h0 : 0 ≤ g) (h1 : g < 1) : fixedCoord g ^ 2 < 1 := by
  obtain ⟨hs, hs2⟩ := sqrt_facts h0 h1
  have hne : 0 < 1 + √(1 - g ^ 2) := by positivity
  unfold fixedCoord
  rw [div_pow, div_lt_one (pow_pos hne 2)]
  nlinarith

/-- The fixed atom is positive, so it is a splitting atom. -/
theorem fixedVec_pos {g : ℝ} (h0 : 0 ≤ g) (h1 : g < 1) :
    0 < (plane (fixedVec g) (fixedVec g)).re := by
  have h := fixedCoord_sq_lt h0 h1
  rw [plane_self, Complex.ofReal_re]
  simp only [fixedVec, Matrix.cons_val_zero, Matrix.cons_val_one, norm_one, one_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith

/-- `tanh (2 arcosh c) = 2 c √(c² − 1) / (2c² − 1)`. -/
theorem tanh_two_arcosh {c : ℝ} (hc : 1 ≤ c) :
    Real.tanh (2 * Real.arcosh c) = 2 * c * √(c ^ 2 - 1) / (2 * c ^ 2 - 1) := by
  have hnn : 0 ≤ c ^ 2 - 1 := by nlinarith
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul, Real.cosh_two_mul, Real.cosh_arcosh hc,
    Real.sinh_arcosh hc, Real.sq_sqrt hnn]
  congr 1 <;> ring

/-- **The coupling is the hyperbolic tangent of the distance**: `tanh d = g`, where `d` is the
distance between `p₀ = ℂ (1, 0)` and the fixed splitting atom of `H`. -/
theorem tanh_splitDist_fixedVec {g : ℝ} (h0 : 0 ≤ g) (h1 : g < 1) :
    Real.tanh (splitDist plane baseVec (fixedVec g)) = g := by
  obtain ⟨hs, hs2⟩ := sqrt_facts h0 h1
  have hzlt := fixedCoord_sq_lt h0 h1
  have hw : 0 < 1 - fixedCoord g ^ 2 := by linarith
  -- `cosh² (d/2) = 1 / (1 − z²)`
  have hc2 : coshHalf plane baseVec (fixedVec g) ^ 2 = 1 / (1 - fixedCoord g ^ 2) := by
    have hn : ‖(fixedCoord g : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (sq_lt_one_iff_abs_lt_one _).mp hzlt
    have := coshHalf_disc (z₁ := 0) (z₂ := (fixedCoord g : ℂ)) (by simp) hn
    simpa [baseVec, fixedVec, Complex.norm_real] using this
  have hbase : 0 < (plane baseVec baseVec).re := by
    rw [plane_self, Complex.ofReal_re]
    simp [baseVec]
  have hc1 := one_le_coshHalf plane_isSymm plane_onePlus hbase (fixedVec_pos h0 h1)
  -- `√(c² − 1) = −z c`
  have hz0 : fixedCoord g ≤ 0 := by
    unfold fixedCoord
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h0) (by positivity)
  have hsq : √(coshHalf plane baseVec (fixedVec g) ^ 2 - 1) =
      -fixedCoord g * coshHalf plane baseVec (fixedVec g) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by nlinarith) (by nlinarith)]
    have : coshHalf plane baseVec (fixedVec g) ^ 2 * (1 - fixedCoord g ^ 2) = 1 := by
      rw [hc2, one_div, inv_mul_cancel₀ hw.ne']
    nlinarith
  unfold splitDist
  rw [tanh_two_arcosh hc1, hsq]
  -- now everything is in `c² = 1 / (1 − z²)` and `z = −g / (1 + s)`
  have e : 2 * coshHalf plane baseVec (fixedVec g) *
      (-fixedCoord g * coshHalf plane baseVec (fixedVec g)) =
      -2 * fixedCoord g * coshHalf plane baseVec (fixedVec g) ^ 2 := by ring
  rw [e, hc2]
  have hne : 1 + √(1 - g ^ 2) ≠ 0 := by positivity
  have hz : fixedCoord g * (1 + √(1 - g ^ 2)) = -g := by
    unfold fixedCoord
    field_simp
  have hden : 2 * (1 / (1 - fixedCoord g ^ 2)) - 1 ≠ 0 := by
    have : 2 * (1 / (1 - fixedCoord g ^ 2)) - 1 =
        (1 + fixedCoord g ^ 2) / (1 - fixedCoord g ^ 2) := by
      field_simp
      ring
    rw [this]
    positivity
  rw [div_eq_iff hden]
  field_simp
  -- `−2z = g (1 + z²)`
  have key : fixedCoord g ^ 2 * (1 + √(1 - g ^ 2)) ^ 2 = g ^ 2 := by
    rw [← mul_pow, hz]
    ring
  have h2 : (1 + √(1 - g ^ 2)) ^ 2 = 2 * (1 + √(1 - g ^ 2)) - g ^ 2 := by
    linear_combination hs2
  have hpos : 0 < 1 + √(1 - g ^ 2) := by positivity
  have : (-2 * fixedCoord g - g * (1 + fixedCoord g ^ 2)) * (1 + √(1 - g ^ 2)) ^ 2 = 0 := by
    have e1 : -2 * fixedCoord g * (1 + √(1 - g ^ 2)) ^ 2 =
        2 * g * (1 + √(1 - g ^ 2)) := by
      linear_combination (-2 * (1 + √(1 - g ^ 2))) * hz
    have e2 : g * (1 + fixedCoord g ^ 2) * (1 + √(1 - g ^ 2)) ^ 2 =
        g * ((1 + √(1 - g ^ 2)) ^ 2 + g ^ 2) := by
      linear_combination g * key
    rw [sub_mul, e1, e2, h2]
    ring
  have h3 := (mul_eq_zero.mp this).resolve_right (pow_pos hpos 2).ne'
  linarith

/-! ### The same in the squeezing parameter -/

/-- The vector `(cosh r, −sinh r)`: the Bogoliubov transformation with squeezing parameter `r`. -/
noncomputable def bogVec (r : ℝ) : Fin 2 → ℂ := ![(Real.cosh r : ℂ), ((-Real.sinh r : ℝ) : ℂ)]

/-- With `g = tanh 2r` the vector `(cosh r, −sinh r)` is an eigenvector of `H`, with eigenvalue
`1 / cosh 2r`. -/
theorem ham_bogVec (r : ℝ) :
    ham (Real.tanh (2 * r)) (bogVec r) = ((1 / Real.cosh (2 * r) : ℝ) : ℂ) • bogVec r := by
  have hc : Real.cosh (2 * r) ≠ 0 := (Real.cosh_pos _).ne'
  have a1 : Real.cosh (2 * r) * Real.cosh r - Real.sinh (2 * r) * Real.sinh r = Real.cosh r := by
    have := Real.cosh_sub (2 * r) r
    rw [show 2 * r - r = r by ring] at this
    linarith
  have a2 : Real.sinh (2 * r) * Real.cosh r - Real.cosh (2 * r) * Real.sinh r = Real.sinh r := by
    have := Real.sinh_sub (2 * r) r
    rw [show 2 * r - r = r by ring] at this
    linarith
  have e0 : Real.cosh r + Real.tanh (2 * r) * -Real.sinh r =
      1 / Real.cosh (2 * r) * Real.cosh r := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination a1
  have e1 : -(Real.tanh (2 * r) * Real.cosh r) - -Real.sinh r =
      1 / Real.cosh (2 * r) * -Real.sinh r := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination -a2
  ext i
  fin_cases i
  · simp only [ham_apply, bogVec, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul]
    exact_mod_cast e0
  · simp only [ham_apply, bogVec, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul]
    exact_mod_cast e1

/-- `(cosh r, −sinh r)` has length one. -/
theorem plane_bogVec (r : ℝ) : plane (bogVec r) (bogVec r) = 1 := by
  rw [plane_self]
  simp only [bogVec, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  have := Real.cosh_sq r
  have h : Real.cosh r ^ 2 - (-Real.sinh r) ^ 2 = 1 := by rw [this]; ring
  exact_mod_cast h

/-- The distance from `p₀` to the atom of `(cosh r, −sinh r)` is `2r`. -/
theorem splitDist_bogVec {r : ℝ} (hr : 0 ≤ r) : splitDist plane baseVec (bogVec r) = 2 * r := by
  have hb : plane baseVec baseVec = 1 := by
    rw [plane_self]
    simp [baseVec]
  have hx : plane baseVec (bogVec r) = (Real.cosh r : ℂ) := by
    simp [plane_apply, baseVec, bogVec]
  unfold splitDist coshHalf
  rw [hb, plane_bogVec, hx, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos r)]
  simp [Real.arcosh_cosh hr]

/-- With `g = tanh 2r`: the coupling is the hyperbolic tangent of the distance. -/
theorem tanh_splitDist_bogVec {r : ℝ} (hr : 0 ≤ r) :
    Real.tanh (splitDist plane baseVec (bogVec r)) = Real.tanh (2 * r) := by
  rw [splitDist_bogVec hr]

end KreinLattice.Dynamics
