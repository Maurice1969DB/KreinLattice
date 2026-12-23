import KreinLattice.Form.Coordinatization
import KreinLattice.Form.HilbertPart
import KreinLattice.Lattice.Harmonic
import KreinLattice.Form.Step6
import KreinLattice.Coord.Homogeneous
import KreinLattice.Lattice.SpaceOfLattice

/-!
# Building blocks of the main theorem over `ℝ` and `ℂ`

* `krein_of_soler`: an ordinary `P` (K1, K2) makes `E` a Krein space, given Solèr's theorem
  `SolerComplete`;
* `krein_lattice_soler`: the same starting from a Krein lattice with a `Coordinatization`;
* `KreinWithJ`, `KreinSpaceStd.withJ`: the associated Hilbert space (Section 4 of the
  paper) in one statement: with `J = +1` on
  `E₊` and `-1` on `E₊′`, `⟪x, y⟫_J = B(Jx, y)` is a complete inner product with
  `M′ = (JM)^⊥` and `M′′ = M^⊥⊥`.

The main theorem itself is `KreinLattice.krein_theorem` in `KreinLattice.Main.Theorem`.
-/

namespace KreinLattice

open RelLattice

universe w

namespace Form

section Krein

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable {B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜}

/-- An ordinary `P` (K1 and K2) makes `E` a Krein space: Step 2 gives `E = P ⊕ P′`, and
Gram–Schmidt plus Solèr's theorem `hS` give the signs and completeness (`step5_complete`). -/
theorem krein_of_soler (hH : B.IsSymm) (hN : LinearMap.ker B = ⊥)
    {P : Submodule 𝕜 E} (hP : perp B (perp B P) = P) (hK1 : P ⊓ perp B P = ⊥)
    (hOML : OMLin B P) (hOML' : OMLin B (perp B P)) (hS : SolerComplete B) :
    KreinSpaceStd B := by
  obtain ⟨⟨σ, hσ, hdP, hvP⟩, ⟨τ, hτ, hdQ, hvQ⟩⟩ :=
    step5_complete hH hN hP hK1 hOML hOML' hS
  exact krein_standard ⟨hH, hN, P, σ, τ, hσ, hτ,
    step2 hH.isRefl conj_surjective_rc hP hK1 hOML, hdP, hvP, hdQ, hvQ⟩

variable {α : Type w} [RelLattice α]

/-- A Krein lattice with `L ≅ L(E)` gives a Krein space, given `SolerComplete` (proved as
`Form.soler_complete`). -/
theorem krein_lattice_soler (hH : B.IsSymm) (hN : LinearMap.ker B = ⊥)
    (Kt : KreinLattice α) (c : Coordinatization α B) (hS : SolerComplete B) :
    KreinSpaceStd B := by
  have hR := hH.isRefl
  have hP : perp B (perp B (c.f Kt.p).val) = (c.f Kt.p).val := (c.f Kt.p).property
  have hP' : perp B (c.f Kt.p).val = (c.f (Kt.p′)).val := (c.compl Kt.p).symm
  have hK1 : (c.f Kt.p).val ⊓ perp B (c.f Kt.p).val = ⊥ := by
    rw [hP', ← c.f_meet hR, Kt.K1, c.f_bot hR hN]
  have hOML := c.oml hR Kt.K2
  have hOML' : OMLin B (perp B (c.f Kt.p).val) := by
    rw [hP']; exact c.oml hR Kt.K2'
  exact krein_of_soler hH hN hP hK1 hOML hOML' hS

variable (B) in
/-- **The fundamental symmetry.** There is `E₊` with `E = E₊ ⊕ E₊′` such that for `J = +1` on
`E₊` and `-1` on `E₊′`, `⟪x, y⟫_J = B(Jx, y)` is positive definite and complete, and
`M′ = (JM)^⊥` and `M′′ = M^⊥⊥` for every `M`. -/
def KreinWithJ : Prop :=
  ∃ (P : Submodule 𝕜 E) (hC : IsCompl P (perp B P)),
    DefiniteWith (formJ hC 1 (-1)) ⊤ 1 ∧ Complete (formJ hC 1 (-1)) ⊤ 1 ∧
    (∀ M : Submodule 𝕜 E, perp B M = perp (formJ hC 1 (-1)) (M.map (jOp hC 1 (-1)))) ∧
    ∀ M : Submodule 𝕜 E,
      perp B (perp B M) = perp (formJ hC 1 (-1)) (perp (formJ hC 1 (-1)) M)

/-- Every Krein space has a fundamental symmetry `J` (the associated Hilbert space,
Section 4 of the paper). -/
theorem KreinSpaceStd.withJ (k : KreinSpaceStd B) : KreinWithJ B := by
  obtain ⟨hH, -, P, hC, hdP, hvP, hdQ, hvQ⟩ := k
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have h2 : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  obtain ⟨hd, hv⟩ := formJ_hilbert hH hC h1 hdP hvP hdQ hvQ
  exact ⟨P, hC, hd, hv, perp_eq_map hC h1 h2, closed_eq hH.isRefl hC h1 h2⟩

end Krein

end Form

end KreinLattice
