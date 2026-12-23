import KreinLattice.Amemiya.Bridge
import KreinLattice.Soler.PrestelBridge
import KreinLattice.Amemiya.QuatBridge
import KreinLattice.Soler.CentralField
import KreinLattice.Soler.Lemma6

/-!
# Solèr's theorem without extra hypotheses: case B does not occur

Lemma 6 (`Prestel33.symCentral`) proves case A (`SymCentral`: all symmetric scalars are central)
as soon as there is a `Prestel33`, and Solèr's situation provides one:
* `symCentral_on`: an orthomodular Q with Q ⊓ Q′ = 0 and an orthonormal sequence give a
  `Prestel33` on the closure of the sequence (`prestel33OfClosure`), so case A holds;
* `symCentral_back`: if case A holds for the rescaled involution ρ ↦ λρ*λ⁻¹, it holds for *;
* `soler_field_proved`: Solèr's theorem in the form of Holland 1995, Theorem 1.3 and the remark
  after it (equal lengths), with no hypothesis on D;
* `main_theorem_proved`: the coordinatization theorem for Krein lattices (via Holland 3.6,
  Solèr and Amemiya–Araki), with no hypotheses from the literature.
-/

universe w

namespace KreinLattice

namespace HForm

section Proved

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]

/-- **Case A holds in Solèr's situation.** Given an orthomodular Q with Q ⊓ Q′ = 0 and an
orthonormal sequence in Q, the closure of the sequence carries a `Prestel33`, so by Lemma 6
all symmetric scalars are central. -/
theorem symCentral_on (B : HForm D E) {Q : Submodule D E} (hK : Q ⊓ B.perp Q = ⊥)
    (hOM : B.OrthomodularIn Q) {e : ℕ → E} (he : B.SolerSeqVec Q e)
    (he1 : B (e 0) (e 0) = 1) : SymCentral D :=
  (prestel33OfClosure B hK hOM he he1).symCentral

/-- **Back from the rescaled involution.** If case A holds for ρ ↦ λρ*λ⁻¹, it holds for *:
λ is symmetric for the new involution, hence central, and then the two involutions agree. -/
theorem symCentral_back {l : D} (hl : star l = l) (hl0 : l ≠ 0)
    (h : @SymCentral D _ (rescaleStar hl hl0)) : SymCentral D := by
  -- λ is symmetric for the new involution, hence central
  have hlc : ∀ y : D, Commute y l := h l (show l * star l * l⁻¹ = l by
    rw [hl, mul_inv_cancel_right₀ hl0])
  intro c hc x
  apply h c
  change l * star c * l⁻¹ = c
  rw [hc, ← (hlc c).eq, mul_inv_cancel_right₀ hl0]

/-- **Solèr's theorem with equal lengths** (the remark after Holland 1995, Thm 1.3). Rescaling
by λ = ⟨e₀, e₀⟩ makes the sequence orthonormal, so `symCentral_on` gives case A for the
rescaled involution; `symCentral_back` gives case A for *, and `soler_field_central` applies. -/
theorem soler_field_proved (B : HForm D E) : B.SolerField := by
  rintro Q hK hOM ⟨e, he⟩
  have hl0 : B (e 0) (e 0) ≠ 0 := fun h ↦ (he.1 0).2 (B.anisotropic_in hK hOM (he.1 0).1 h)
  have hl : star (B (e 0) (e 0)) = B (e 0) (e 0) := (B.herm' _ _).symm
  set l := B (e 0) (e 0)
  have hperp := rescale_perp (B := B) hl hl0
  -- case A for the rescaled form, for which e is orthonormal
  have hS' : @SymCentral D _ (rescaleStar hl hl0) :=
    @symCentral_on D E _ (rescaleStar hl hl0) _ _ (rescaleForm B hl hl0) Q
      (by rw [hperp]; exact hK)
      (by
        intro X hX h
        simp only [hperp] at h ⊢
        exact hOM X hX h)
      e
      ⟨he.1, fun i j hij ↦ by
          change B (e i) (e j) * l⁻¹ = 0
          rw [he.2.1 i j hij, zero_mul],
        fun n ↦ by
          change B (e n) (e n) * l⁻¹ = B (e 0) (e 0) * l⁻¹
          rw [he.2.2 n]⟩
      (by change B (e 0) (e 0) * l⁻¹ = 1; exact mul_inv_cancel₀ hl0)
  exact soler_field_central (symCentral_back hl hl0 hS') B Q hK hOM ⟨e, he⟩

end Proved

end HForm

open RelLattice Quaternion

/-- **The main theorem.** For a Krein lattice with K3 there are an involution on Dᵐᵒᵖ and a
non-degenerate hermitian form B inducing ′ (Holland 3.6), and an isomorphism φ from Dᵐᵒᵖ to ℝ,
ℂ or ℍ such that the transported form φ ∘ B gives a Krein space. No hypotheses from the
literature remain (Solèr: `soler_field_proved`). -/
theorem main_theorem_proved {α : Type w} [RelLattice α] [AC α] [ThirdAtom α]
    [DimThree α] (Kt : KreinLatticeK3 α) {b : α} (hb : IsLatAtom b) :
    ∃ (_s : StarRing (Kt.toKreinLattice.unitPoint hb).Dᵐᵒᵖ)
      (B : HForm (Kt.toKreinLattice.unitPoint hb).Dᵐᵒᵖ (Kt.toKreinLattice.unitPoint hb).Hom),
      B.NonDegenerate ∧ (Kt.toKreinLattice.unitPoint hb).hpointSystem.PolarVia B ∧
        ((∃ (φ : (Kt.toKreinLattice.unitPoint hb).Dᵐᵒᵖ ≃+* ℝ)
              (hφ : ∀ c, φ (star c) = star (φ c)),
            Space.UnitPoint.ConclusionRC (α := α) (HForm.formOver φ B hφ)) ∨
          (∃ (φ : (Kt.toKreinLattice.unitPoint hb).Dᵐᵒᵖ ≃+* ℂ)
              (hφ : ∀ c, φ (star c) = star (φ c)),
            Space.UnitPoint.ConclusionRC (α := α) (HForm.formOver φ B hφ)) ∨
          (∃ (φ : (Kt.toKreinLattice.unitPoint hb).Dᵐᵒᵖ ≃+* ℍ)
              (hφ : ∀ c, φ (star c) = star (φ c)),
            Space.UnitPoint.Conclusionℍ (α := α) (HForm.formOver φ B hφ))) := by
  -- Holland 3.6: the involution and the form
  obtain ⟨s, B, hN, hP⟩ :=
    (Kt.toKreinLattice.unitPoint hb).holland_36_lattice Kt.toKreinLattice hb
  refine ⟨s, B, hN, hP, ?_⟩
  -- the main theorem over a division ring, with Solèr and Amemiya–Araki supplied
  exact (Kt.toKreinLattice.unitPoint hb).main_theorem_ℍ Kt B hN hP
    (HForm.soler_field_proved B)
    (fun φ hφ ↦ Form.soler_complete (HForm.toLin_symm (HForm.formOver φ B hφ)))
    (fun φ hφ ↦ Form.soler_complete (HForm.toLin_symm (HForm.formOver φ B hφ)))
    (fun φ hφ ↦ HForm.soler_complete_ℍ (HForm.formOver φ B hφ))

end KreinLattice
