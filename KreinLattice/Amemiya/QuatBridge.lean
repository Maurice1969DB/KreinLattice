import KreinLattice.Amemiya.QuatGram
import KreinLattice.Soler.PrestelBridge

/-!
# Amemiya–Araki over the quaternions, part 3: the hypothesis `SolerComplete` over `ℍ`

A definite subspace `Q` with sign `σ = ±1` is a real inner product space (`HPart`, with
`⟨x, y⟩ = σ Re B(x, y)`). On it we put the quaternionic form `C(x, y) = σ B(x, y)` (`formQ`),
so that `⟨x, y⟩ = Re C(x, y)`. Orthogonality for `C` is orthogonality for `B`, and `C` is
orthomodular when `Q` is orthomodular within itself (Prestel 2.3, as in
`restrict_orthomodular`). Then `complete_H` gives completeness.
-/

namespace KreinLattice.HForm

open Quaternion

variable {E : Type*} [AddCommGroup E] [Module ℍ E] {B : HForm ℍ E} {Q : Submodule ℍ E}
  {σ : ℝ} {hd : B.DefiniteWith Q σ}

/-- The quaternionic form `C(x, y) = σ B(x, y)` on the Hilbert part of `Q`. -/
def formQ : HForm ℍ (HPart B Q σ hd) where
  toFun x y := (σ : ℍ) * B x.vec y.vec
  add_left x x' y := by rw [HPart.vec_add, B.add_left, mul_add]
  smul_left a x y := by
    rw [HPart.vec_smul, B.smul_left, ← mul_assoc, ← mul_assoc, coe_commutes]
  herm x y := by
    rw [star_mul, star_coe, ← B.herm', coe_commutes]

/-- Unfolding `formQ`. -/
theorem formQ_apply (x y : HPart B Q σ hd) : formQ x y = (σ : ℍ) * B x.vec y.vec := rfl

/-- The real inner product is the real part of `C`. -/
theorem inner_formQ (x y : HPart B Q σ hd) : inner ℝ x y = (formQ x y).re := by
  rw [HPart.inner_eq, formQ_apply, Quaternion.re_mul]
  simp

/-- `vec` as an `ℍ`-linear map from the Hilbert part to `E`. -/
def vecQ : HPart B Q σ hd →ₗ[ℍ] E where
  toFun := HPart.vec
  map_add' := HPart.vec_add
  map_smul' := HPart.vec_smul

/-- `C` is orthomodular if `Q` is orthomodular within itself. As in `restrict_orthomodular`:
split in `E` with Prestel 2.3 and pull back to the Hilbert part. -/
theorem formQ_orthomodular (hσ : σ ≠ 0) (hOM : B.OrthomodularIn Q) :
    (formQ (hd := hd)).Orthomodular := by
  set C := formQ (B := B) (Q := Q) (σ := σ) (hd := hd) with hCdef
  -- Prestel 2.3 within `Q`
  have hom : ∀ U ≤ Q, Q ⊓ B.perp U ⊔ Q ⊓ B.perp (Q ⊓ B.perp U) = Q :=
    fun U hU ↦ hOM _ inf_le_left (sharp_three hU)
  -- orthogonality for `C` is orthogonality for `B` (`σ ≠ 0`)
  have hσq : (σ : ℍ) ≠ 0 := fun h ↦ hσ (Quaternion.coe_injective (h.trans Quaternion.coe_zero.symm))
  have hC : ∀ x y : HPart B Q σ hd, C x y = 0 ↔ B x.vec y.vec = 0 := fun x y ↦ by
    rw [hCdef, formQ_apply, mul_eq_zero, or_iff_right hσq]
  intro U'
  set U := U'.map vecQ
  have hUQ : U ≤ Q := by rintro _ ⟨u, -, rfl⟩; exact HPart.vec_mem u
  constructor
  · -- disjoint: `v` in both has `B(v, v) = 0`, so `v = 0` by definiteness
    refine Submodule.disjoint_def.2 fun v h1 h2 ↦ ?_
    have hvv := (hC v v).1 ((C.mem_perp).1 h2 v h1)
    by_contra h0
    have := hd v.vec (HPart.vec_mem v) (fun h ↦ h0 (HPart.vec_eq_zero.1 h))
    rw [hvv, Quaternion.re_zero, mul_zero] at this
    exact lt_irrefl 0 this
  · -- codisjoint: split `v.vec` in `E` and pull back
    refine codisjoint_iff.2 (eq_top_iff.2 fun v _ ↦ ?_)
    have hv : v.vec ∈ Q ⊓ B.perp U ⊔ Q ⊓ B.perp (Q ⊓ B.perp U) := by
      rw [hom U hUQ]; exact HPart.vec_mem v
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hv
    have hv' : HPart.ofV ⟨a, ha.1⟩ + HPart.ofV ⟨b, hb.1⟩ = v := by
      refine (sub_eq_zero.1 (HPart.vec_eq_zero.1 ?_)).symm
      simp [hab]
    refine Submodule.mem_sup.2 ⟨_, ?_, _, ?_, hv'⟩
    · exact (C.mem_perp).2 fun u hu ↦ (hC _ _).2 ((B.mem_perp).1 ha.2 u.vec ⟨u, hu, rfl⟩)
    · refine (C.mem_perp).2 fun m hm ↦ (hC _ _).2 ((B.mem_perp).1 hb.2 m.vec ?_)
      refine ⟨HPart.vec_mem m, (B.mem_perp).2 ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact (hC u m).1 ((C.mem_perp).1 hm u hu)

/-- **Amemiya–Araki over `ℍ`.** A definite subspace that is orthomodular within itself is
complete. -/
theorem amemiya_araki_ℍ {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hd : B.DefiniteWith Q σ)
    (hOM : B.OrthomodularIn Q) : B.Complete Q σ := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have : CompleteSpace (HPart B Q σ hd) :=
    Amemiya.complete_H inner_formQ (formQ_orthomodular hσ0 hOM)
  exact B.complete_of_completeSpace hd

/-- The hypothesis `SolerComplete` holds over `ℍ`; the Solèr sequence is not needed. -/
theorem soler_complete_ℍ (B : HForm ℍ E) : B.SolerComplete :=
  fun _ _ hσ hd hOM _ ↦ amemiya_araki_ℍ hσ hd hOM

end KreinLattice.HForm
