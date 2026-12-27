/-
Copyright (c) 2026 M. P. van Loon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KreinLattice.Main.Hilbert
import KreinLattice.Converse.Atoms
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The models exist

The main theorem is an equivalence, so it says nothing if neither side can hold. This file
shows that both sides do hold.

* `kreinModel_of_symmetry`: a complete real inner product space `F` of infinite dimension
  with a self-adjoint involution `J` gives a Krein model, for the lattice of closed subspaces
  of the form `(x, y) ↦ ⟪J x, y⟫`.
* `exists_kreinLattice`: there is a relative lattice with (A), (I) and (K1)–(K3) that has an
  isotropic atom. The example is `ℓ²(ℕ)` with `J` the reflection that sends the first basis
  vector `e` to `-e`; the isotropic atom is the line through `e + f`, with `f` the second
  basis vector.
-/

universe w

namespace KreinLattice

open RelLattice HForm

section Model

variable (F : Type w) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The inner product of a real inner product space, as a hermitian form. -/
noncomputable def innerForm : HForm ℝ F where
  toFun x y := inner ℝ x y
  add_left x x' y := inner_add_left x x' y
  smul_left a x y := by simp [inner_smul_left]
  herm x y := by simp [real_inner_comm]

/-- The defining formula of `innerForm`. -/
theorem innerForm_apply (x y : F) : innerForm F x y = inner ℝ x y := rfl

/-- The inner product is non-degenerate. -/
theorem innerForm_nonDegenerate : (innerForm F).NonDegenerate := fun x h ↦
  inner_self_eq_zero.mp (h x)

/-- The inner product is positive definite. -/
theorem innerForm_definite : Form.DefiniteWith (toLin (innerForm F)) ⊤ 1 := by
  intro v _ hv
  have h : (0 : ℝ) < inner ℝ v v := real_inner_self_pos.mpr hv
  simpa [toLin, innerForm_apply] using h

/-- The value of the form on `(v, v)` is the square of the norm. -/
theorem innerForm_self (v : F) : toLin (innerForm F) v v = ‖v‖ ^ 2 := by
  change inner ℝ v v = _
  exact real_inner_self_eq_norm_sq v

/-- A complete inner product space is complete in the sense of `Form.Complete`: a sequence
that is Cauchy for the squared distance is Cauchy for the norm, and its limit is the limit for
the squared distance. -/
theorem innerForm_complete [CompleteSpace F] : Form.Complete (toLin (innerForm F)) ⊤ 1 := by
  intro x _ hc
  -- Cauchy for the squared distance gives Cauchy for the norm
  have hcs : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc (ε ^ 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h := hN m hm n hn
    rw [one_mul, innerForm_self] at h
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨v, Submodule.mem_top, fun ε hε ↦ ?_⟩
  rw [Metric.tendsto_atTop] at hv
  obtain ⟨N, hN⟩ := hv (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h := hN n hn
  rw [dist_eq_norm] at h
  rw [one_mul, innerForm_self]
  calc ‖x n - v‖ ^ 2 < Real.sqrt ε ^ 2 := by gcongr
    _ = ε := Real.sq_sqrt hε.le

variable {F}
variable (J : F →ₗ[ℝ] F) (hJ : ∀ x y, inner ℝ (J x) y = inner ℝ x (J y))
  (hJJ : ∀ x, J (J x) = x)

/-- The indefinite form `(x, y) ↦ ⟪J x, y⟫` of a self-adjoint involution `J`. -/
noncomputable abbrev symForm : HForm ℝ F := (innerForm F).twist J hJ

include hJJ in
/-- The form of a self-adjoint involution is non-degenerate. -/
theorem symForm_nonDegenerate : (symForm J hJ).NonDegenerate :=
  twist_nonDegenerate hJ hJJ (innerForm_nonDegenerate F)

/-- **The models exist.** Let `F` be a complete real inner product space of infinite dimension
and `J` a self-adjoint involution of `F`. Then the lattice of closed subspaces of the form
`⟪J x, y⟫` has a Krein model: it satisfies statement (ii) of Theorem 5.1 of the paper. With
`J = id` this is the lattice of the Hilbert space `F` itself. -/
theorem kreinModel_of_symmetry [CompleteSpace F] (hinf : ¬ FiniteDimensional ℝ F) :
    letI := (symForm J hJ).relLattice (symForm_nonDegenerate J hJ hJJ)
    KreinModelRC ℝ (symForm J hJ).Closed := by
  let _ := (symForm J hJ).relLattice (symForm_nonDegenerate J hJ hJJ)
  -- by Corollary 5.8 it is enough to give the Hilbert model with `J`
  rw [kreinModelRC_iff]
  -- the lattice is coordinatized by its own form: the identity map
  have c : Coordinatization (symForm J hJ).Closed (symForm J hJ) :=
    ⟨id, Function.surjective_id, fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩
  exact ⟨F, inferInstance, inferInstance, innerForm F, J, innerForm_definite F,
    innerForm_complete F, hJ, hJJ, hinf,
    ⟨c.toJ (perp_twist hJ) (closed_twist hJ hJJ)⟩⟩

end Model

section Example

/-- The real Hilbert space `ℓ²(ℕ)`. -/
abbrev L2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The `n`-th basis vector of `ℓ²(ℕ)`. -/
noncomputable def basisVec (n : ℕ) : L2 := lp.single 2 n (1 : ℝ)

/-- The basis vectors are orthonormal. -/
theorem inner_basisVec (m n : ℕ) :
    inner ℝ (basisVec m) (basisVec n) = if m = n then (1 : ℝ) else 0 := by
  unfold basisVec
  rw [lp.inner_single_left]
  by_cases h : m = n
  · subst h; simp
  · rw [lp.single_apply_ne _ _ _ h]; simp [h]

/-- `ℓ²(ℕ)` has infinite dimension: the basis vectors are linearly independent. -/
theorem l2_infinite : ¬ FiniteDimensional ℝ L2 := by
  intro hfin
  have ho : Orthonormal ℝ basisVec := by
    rw [orthonormal_iff_ite]
    exact inner_basisVec
  -- in a finite-dimensional space a linearly independent family is finite
  have : Finite ℕ := ho.linearIndependent.finite
  exact not_finite ℕ

/-- The basis vectors have norm one. -/
theorem norm_basisVec (n : ℕ) : ‖basisVec n‖ = 1 := by
  unfold basisVec
  rw [lp.norm_single (by norm_num)]
  simp

/-- The reflection of `ℓ²(ℕ)` that sends the first basis vector `e` to `-e` and fixes every
vector orthogonal to `e`. -/
noncomputable def reflect : L2 →ₗ[ℝ] L2 :=
  ((ℝ ∙ basisVec 0)ᗮ.reflection).toLinearEquiv.toLinearMap

theorem reflect_reflect (x : L2) : reflect (reflect x) = x :=
  Submodule.reflection_reflection _ x

/-- The reflection is self-adjoint: it is an isometry and its own inverse. -/
theorem reflect_selfAdjoint (x y : L2) : inner ℝ (reflect x) y = inner ℝ x (reflect y) := by
  have h := ((ℝ ∙ basisVec 0)ᗮ.reflection).inner_map_map x (reflect y)
  rw [← h]
  congr 1
  exact (reflect_reflect y).symm

theorem reflect_e : reflect (basisVec 0) = -basisVec 0 :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg _

theorem reflect_f : reflect (basisVec 1) = basisVec 1 := by
  refine Submodule.reflection_mem_subspace_eq_self ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_basisVec]
  simp

/-- The form `⟪J x, y⟫` on `ℓ²(ℕ)`, with `J` the reflection: negative on `e`, positive on the
vectors orthogonal to `e`. -/
noncomputable abbrev exForm : HForm ℝ L2 := symForm reflect reflect_selfAdjoint

theorem exForm_nonDegenerate : exForm.NonDegenerate :=
  symForm_nonDegenerate reflect reflect_selfAdjoint reflect_reflect

/-- The vector `e + f` is isotropic: `⟪J(e + f), e + f⟫ = ⟪-e + f, e + f⟫ = -1 + 1 = 0`. -/
theorem exForm_isotropic : exForm (basisVec 0 + basisVec 1) (basisVec 0 + basisVec 1) = 0 := by
  change inner ℝ (reflect (basisVec 0 + basisVec 1)) (basisVec 0 + basisVec 1) = 0
  rw [map_add, reflect_e, reflect_f]
  simp [inner_add_left, inner_add_right, inner_neg_left, inner_basisVec, norm_basisVec]

/-- The vector `e + f` is not zero: its inner product with `e` is `1`. -/
theorem e_add_f_ne_zero : basisVec 0 + basisVec 1 ≠ 0 := by
  intro h
  have h1 : inner ℝ (basisVec 0) (basisVec 0 + basisVec 1) = (1 : ℝ) := by
    simp [inner_add_right, inner_basisVec, norm_basisVec]
  rw [h, inner_zero_right] at h1
  exact zero_ne_one h1

/-- **A Krein lattice with an isotropic atom exists.** The lattice of closed subspaces of
`ℓ²(ℕ)` with the form `⟪J x, y⟫`, `J` the reflection in the first basis vector, satisfies (A),
(I) and (K1)–(K3), and the line through `e + f` is an atom below its own orthogonal. So
statement (i) of Theorem 5.1 of the paper can hold in a lattice that is not orthomodular. -/
theorem exists_kreinLattice :
    ∃ (α : Type) (_ : RelLattice α), AC α ∧ ThirdAtom α ∧ Nonempty (KreinLatticeK3 α) ∧
      ∃ a : α, IsLatAtom a ∧ a ≼ a′ := by
  let _ : RelLattice exForm.Closed := exForm.relLattice exForm_nonDegenerate
  -- the Krein model, and with the main theorem the lattice axioms
  have hm : KreinModelRC ℝ exForm.Closed :=
    kreinModel_of_symmetry reflect reflect_selfAdjoint reflect_reflect l2_infinite
  obtain ⟨hac, hthird, hk⟩ := (krein_theorem exForm.Closed).2 (Or.inl hm)
  refine ⟨exForm.Closed, inferInstance, hac, hthird, hk,
    exForm.point exForm_nonDegenerate (basisVec 0 + basisVec 1),
    exForm.point_atom exForm_nonDegenerate e_add_f_ne_zero, ?_⟩
  -- the line through `e + f` lies in its own orthogonal space
  change (ℝ ∙ (basisVec 0 + basisVec 1)) ≤ exForm.perp (ℝ ∙ (basisVec 0 + basisVec 1))
  rw [Submodule.span_singleton_le_iff_mem, mem_perp_span]
  exact exForm_isotropic

end Example

end KreinLattice
