import KreinLattice.Form.HStep12

/-!
# Definiteness of `P` and `P′` over ℍ

Lemma 5.5 of the paper over the quaternions: `P` and `P′` are each definite.

* `anisotropic` (any division ring with involution): below an ordinary `P` there is no
  `v ≠ 0` with `B(v, v) = 0`; apply `inf_perp_eq_bot` to `X = D·v`.
* `real`: over ℍ, `B(v, v)` is real, since it equals its own conjugate.
* `re_expand`: for real `t`,
  `Re B(x + t·y, x + t·y) = Re B(x,x) + 2t·Re B(x,y) + t²·Re B(y,y)`;
  real scalars are central in ℍ and `Re B(y,x) = Re B(x,y)`.
* `definite_of_anisotropic`: between a positive and a negative vector lies an isotropic one
  (a real quadratic with a root).
* `step5_definite`: `P` and `P′` are each definite.
-/

namespace KreinLattice.HForm

open KreinLattice

/-! ### Anisotropy over any division ring -/

section General

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable (B : HForm D E)

/-- No isotropic vectors below an ordinary `P` (closed, K1, orthomodular law): `D·v` is closed
(finite-dimensional) and `v ∈ D·v ∩ (D·v)′ = 0`. -/
theorem anisotropic (hN : B.NonDegenerate) {P : Submodule D E} (hP : B.perp (B.perp P) = P)
    (hK1 : P ⊓ B.perp P = ⊥) (hOML : B.OMLin P) {v : E} (hv : v ∈ P) (hvv : B v v = 0) :
    v = 0 := by
  have hX : B.perp (B.perp (D ∙ v)) = D ∙ v :=
    B.finite_closed hN (Submodule.fg_span_singleton v)
  have hXP : D ∙ v ≤ P := (Submodule.span_singleton_le_iff_mem v P).mpr hv
  have hmem : v ∈ (D ∙ v) ⊓ B.perp (D ∙ v) :=
    ⟨Submodule.mem_span_singleton_self v, (B.mem_perp_span).mpr hvv⟩
  rw [B.inf_perp_eq_bot hP hK1 hOML hX hXP] at hmem
  exact (Submodule.mem_bot D).mp hmem

end General

/-! ### Definiteness over ℍ -/

open Quaternion

variable {E : Type*} [AddCommGroup E] [Module ℍ E] (B : HForm ℍ E)

/-- `B(v, v)` is real: it equals its own conjugate. -/
theorem real (v : E) : B v v = ((B v v).re : ℍ) :=
  Quaternion.star_eq_self.mp (B.herm v v).symm

/-- For real `t`, `Re B(x + t·y, x + t·y) = Re B(x,x) + 2t·Re B(x,y) + t²·Re B(y,y)`. -/
theorem re_expand (x y : E) (t : ℝ) :
    (B (x + (t : ℍ) • y) (x + (t : ℍ) • y)).re
      = (B x x).re + 2 * t * (B x y).re + t * t * (B y y).re := by
  -- `Re B(y, x) = Re B(x, y)* = Re B(x, y)`
  have hyx : (B y x).re = (B x y).re := by rw [B.herm' x y, Quaternion.re_star]
  rw [B.add_left, B.add_right, B.add_right, B.smul_left, B.smul_left, B.smul_right,
    B.smul_right, Quaternion.star_coe]
  -- a real scalar commutes: `t·q = q·t = t • q`
  simp only [Quaternion.re_add, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul,
    Quaternion.re_smul, smul_eq_mul, hyx]
  ring

/-- Over ℍ an anisotropic subspace is positive or negative definite: between a positive `w`
and a negative `u` the line `w + t·u` (`t` real) contains an isotropic vector. -/
theorem definite_of_anisotropic {P : Submodule ℍ E} (hA : ∀ v ∈ P, B v v = 0 → v = 0) :
    (∀ v ∈ P, v ≠ 0 → 0 < (B v v).re) ∨ (∀ v ∈ P, v ≠ 0 → (B v v).re < 0) := by
  -- for `v ≠ 0` in `P`, `Re B(v, v) ≠ 0` since `B(v, v)` is real
  have hre : ∀ v ∈ P, v ≠ 0 → (B v v).re ≠ 0 := fun v hv hv0 h0 ↦
    hv0 (hA v hv (by rw [B.real v, h0, Quaternion.coe_zero]))
  by_contra hnot
  obtain ⟨hpos, hneg⟩ := not_or.mp hnot
  push Not at hpos hneg
  obtain ⟨u, huP, hu0, hu⟩ := hpos
  obtain ⟨w, hwP, hw0, hw⟩ := hneg
  have hu' : (B u u).re < 0 := lt_of_le_of_ne hu (hre u huP hu0)
  have hw' : 0 < (B w w).re := lt_of_le_of_ne hw (hre w hwP hw0).symm
  -- the quadratic `c + b·t + a·t²` has a real root
  set a := (B u u).re
  set b := 2 * (B w u).re
  set c := (B w w).re
  have hdisc : ∃ s, discrim a b c = s * s := by
    refine ⟨Real.sqrt (discrim a b c), (Real.mul_self_sqrt ?_).symm⟩
    rw [discrim]
    nlinarith [sq_nonneg b]
  obtain ⟨t, ht⟩ := exists_quadratic_eq_zero hu'.ne hdisc
  -- `v := w + t·u` is isotropic ...
  have hvre : (B (w + (t : ℍ) • u) (w + (t : ℍ) • u)).re = 0 := by
    rw [B.re_expand]
    linear_combination ht
  have hv0 : w + (t : ℍ) • u = 0 := by
    by_contra hv0
    exact hre _ (P.add_mem hwP (P.smul_mem _ huP)) hv0 hvre
  -- ... so `w = (−t)·u` and `B(w, w) = t²·B(u, u) ≤ 0`
  have hw_eq : w = 0 + ((-t : ℝ) : ℍ) • u := by
    rwa [zero_add, Quaternion.coe_neg, neg_smul, eq_neg_iff_add_eq_zero]
  have hc : c = t * t * a := by
    change (B w w).re = _
    rw [hw_eq, B.re_expand, B.zero_left, B.zero_left, Quaternion.re_zero]
    ring
  nlinarith [mul_self_nonneg t]

/-- Step 4, first half, over ℍ: for a non-degenerate form and a closed `P` with K1 and the
orthomodular law below `P` and `P′` (K2), `P` and `P′` are each definite. -/
theorem step5_definite (hN : B.NonDegenerate) {P : Submodule ℍ E}
    (hP : B.perp (B.perp P) = P) (hK1 : P ⊓ B.perp P = ⊥)
    (hOML : B.OMLin P) (hOML' : B.OMLin (B.perp P)) :
    ((∀ v ∈ P, v ≠ 0 → 0 < (B v v).re) ∨ (∀ v ∈ P, v ≠ 0 → (B v v).re < 0)) ∧
    ((∀ v ∈ B.perp P, v ≠ 0 → 0 < (B v v).re) ∨
      (∀ v ∈ B.perp P, v ≠ 0 → (B v v).re < 0)) := by
  -- K1 for `P′`: `P′ ∩ P′′ = P′ ∩ P = 0`
  have hK1' : B.perp P ⊓ B.perp (B.perp P) = ⊥ := by rw [hP, inf_comm, hK1]
  exact ⟨B.definite_of_anisotropic fun v hv hvv ↦ B.anisotropic hN hP hK1 hOML hv hvv,
    B.definite_of_anisotropic fun v hv hvv ↦
      B.anisotropic hN (B.perp_perp_perp P) hK1' hOML' hv hvv⟩

end KreinLattice.HForm
