import KreinLattice.Soler.Theorem

/-!
# The forward direction of the main theorem

A lattice with the axioms `RelLattice` (complete, with x′′ = x and ′ order-reversing),
`AC` (atomistic with the covering law), `ThirdAtom` (axiom (I)) and a Krein structure
`KreinLatticeK3` (K1, K2, K3) is coordinatized by a non-degenerate hermitian form over ℝ, ℂ
or ℍ whose space is a Krein space (`final_theorem`).

The class `DimThree` (a point outside every plane), needed for the coordinatization, is
derived from K3 (`KreinLatticeK3.dimThree`): four atoms of a Solèr sequence never lie in one
plane. Infinite height and axiom (F) (characteristic ≠ 2) are not needed: the polarity
theorem is proved without an assumption on the characteristic, and the division ring turns
out to be ℝ, ℂ or ℍ.
-/

universe w

namespace KreinLattice

open RelLattice Quaternion

/-- **The forward direction.** A lattice with `RelLattice`, `AC`, `ThirdAtom` and a Krein
structure with K3 carries an involution on its scalars and a non-degenerate hermitian form `B`
inducing ′ (Holland, Theorem 3.6), and an isomorphism `φ` onto ℝ, ℂ or ℍ under which the
transported form makes the space a Krein space. -/
theorem final_theorem {α : Type w} [RelLattice α] [AC α] [ThirdAtom α]
    (Kt : KreinLatticeK3 α) {b : α} (hb : IsLatAtom b) :
    letI : DimThree α := Kt.dimThree
    ∃ (_s : StarRing (Kt.toKreinLattice.unitPoint hb).Dᵐᵒᵖ)
      (B : HForm (Kt.toKreinLattice.unitPoint hb).Dᵐᵒᵖ (Kt.toKreinLattice.unitPoint hb).Hom),
      B.NonDegenerate ∧ (Kt.toKreinLattice.unitPoint hb).hpointSystem.PolarVia B ∧
        ((∃ (φ : (Kt.toKreinLattice.unitPoint hb).Dᵐᵒᵖ ≃+* ℝ) (hφ : ∀ c, φ (star c) = star (φ c)),
            Space.UnitPoint.ConclusionRC (α := α) (HForm.formOver φ B hφ)) ∨
          (∃ (φ : (Kt.toKreinLattice.unitPoint hb).Dᵐᵒᵖ ≃+* ℂ) (hφ : ∀ c, φ (star c) = star (φ c)),
            Space.UnitPoint.ConclusionRC (α := α) (HForm.formOver φ B hφ)) ∨
          (∃ (φ : (Kt.toKreinLattice.unitPoint hb).Dᵐᵒᵖ ≃+* ℍ) (hφ : ∀ c, φ (star c) = star (φ c)),
            Space.UnitPoint.Conclusionℍ (α := α) (HForm.formOver φ B hφ))) :=
  letI : DimThree α := Kt.dimThree
  main_theorem_proved Kt hb

end KreinLattice
