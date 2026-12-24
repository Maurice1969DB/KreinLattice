import KreinLattice.Symmetry.Theorem

/-!
# Example: Minkowski space

The conditions of `symmetry_theorem_comm` do occur: the subspaces of `ℝ⁴` with the form
`x₁y₁ + x₂y₂ + x₃y₃ − x₄y₄` satisfy all of them, with `p` the span of the first three basis
vectors (`minkowski_example`).
-/

namespace KreinLattice

open HForm Module RelLattice

/-- The Minkowski form on `ℝ³ ⊕ ℝ`. -/
noncomputable def minkowski : HForm ℝ (Fin 3 ⊕ Fin 1 → ℝ) where
  toFun x y := ∑ i, x i * sgn i * y i
  add_left x x' y := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  smul_left a x y := by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  herm x y := by
    simp only [star_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The standard basis has lengths `1, 1, 1, −1` and is orthogonal. -/
theorem minkowski_basis : minkowski.SignedBasis (Pi.basisFun ℝ (Fin 3 ⊕ Fin 1)) := by
  intro i j
  change ∑ k, _ * sgn k * _ = _
  by_cases h : i = j
  · subst h; simp [Pi.single_apply]
  · simp [Pi.single_apply, h, Ne.symm h]

/-- **The conditions occur**: the lattice of subspaces of Minkowski space satisfies all
conditions of `symmetry_theorem_comm`. -/
theorem minkowski_example : ∃ (α : Type) (_ : RelLattice α) (p : α),
    FiniteFrame α ∧ SymSplit p ∧ CommSym p := by
  have hN := minkowski_basis.nonDegenerate
  let _ := minkowski.relLattice hN
  -- the lattice is its own coordinatization
  let c : Coordinatization minkowski.Closed minkowski :=
    ⟨id, Function.surjective_id, fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩
  let p : minkowski.Closed :=
    ⟨Submodule.span ℝ (Set.range (Pi.basisFun ℝ (Fin 3 ⊕ Fin 1) ∘ Sum.inl)),
      minkowski.finite_closed hN (Submodule.fg_span (Set.finite_range _))⟩
  refine ⟨minkowski.Closed, _, p, (symmetry_theorem_comm p).2 ⟨ℝ, _, _, _, _, _, minkowski, c,
    ⟨?_, 3, 1, Pi.basisFun ℝ _, by norm_num, by norm_num, minkowski_basis, rfl⟩,
    mul_comm, star_trivial⟩⟩
  -- `Pyt ℝ`: take `y = √(1 + x²)`
  intro x
  have h : (0 : ℝ) < 1 + x * x := by nlinarith [mul_self_nonneg x]
  exact ⟨√(1 + x * x), (Real.sqrt_pos.2 h).ne', by
    rw [star_trivial, star_trivial, Real.mul_self_sqrt h.le]⟩

end KreinLattice
