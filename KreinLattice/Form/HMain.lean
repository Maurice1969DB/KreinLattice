import KreinLattice.Form.HHarmBridge
import KreinLattice.Form.HTransport
import KreinLattice.Form.MainRC

/-!
# The main theorem over ℝ, ℂ and ℍ, from the coordinatization

The form given by Holland 3.6 is an `HForm` over the (not necessarily commutative) division
ring `Dᵐᵒᵖ` of the lattice. Solèr's theorem (`SolerField`) says `Dᵐᵒᵖ` is ℝ, ℂ or ℍ.

* Case ℍ: transport to ℍ; `Form.HStep12` through `Form.HBridge` give the Krein structure with
  `J` (`HForm.KreinWithJ`).
* Cases ℝ and ℂ: after transport the form is an `HForm` over `𝕜 = ℝ` or `ℂ`, which is a
  Mathlib form (`toLin`, `B_M(x, y) := B(y, x)`) with the same orthogonality
  (`perp_toLin`); then `Form.MainRC` gives the Krein space with `J`.

The literature hypotheses of `main_theorem_ℍ` are discharged in `final_theorem`.
-/

namespace KreinLattice

open RelLattice

universe w

namespace HForm

/-! ### From `HForm` to a Mathlib form over ℝ or ℂ -/

section ToLin

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The Mathlib form of an `HForm` over `𝕜 = ℝ` or `ℂ`: `B_M(x, y) := B(y, x)`. Mathlib's forms
are conjugate-linear in the first argument, an `HForm` in the second; swapping the arguments
fixes this, as `𝕜` is commutative. -/
noncomputable def toLin (B : HForm 𝕜 E) : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜 :=
  LinearMap.mk₂'ₛₗ (starRingEnd 𝕜) (RingHom.id 𝕜) (fun x y ↦ B y x)
    (fun x x' y ↦ B.add_right y x x')
    (fun c x y ↦ by
      rw [B.smul_right, smul_eq_mul, mul_comm, starRingEnd_apply])
    (fun x y y' ↦ B.add_left y y' x)
    (fun c x y ↦ by rw [B.smul_left, smul_eq_mul, RingHom.id_apply])

variable (B : HForm 𝕜 E)

/-- The defining formula of `toLin`. -/
theorem toLin_apply (x y : E) : toLin B x y = B y x := rfl

/-- `toLin B` and `B` have the same orthogonal complements. -/
theorem perp_toLin (M : Submodule 𝕜 E) : Form.perp (toLin B) M = B.perp M := by
  ext y
  rw [Submodule.mem_orthogonalBilin]
  exact forall₂_congr fun m _ ↦ B.orth_symm

/-- `toLin B` is hermitian. -/
theorem toLin_symm : (toLin B).IsSymm :=
  ⟨fun x y ↦ by rw [toLin_apply, toLin_apply, starRingEnd_apply, B.herm', star_star]⟩

/-- Non-degeneracy is preserved. -/
theorem toLin_ker (hN : B.NonDegenerate) : LinearMap.ker (toLin B) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  apply hN x
  intro y
  apply (B.orth_symm).mpr
  have h := DFunLike.congr_fun hx y
  rwa [toLin_apply, LinearMap.zero_apply] at h

variable {α : Type w} [RelLattice α] {B}

/-- A coordinatization for `B` is one for `toLin B`: same subspaces, same orthogonality. -/
noncomputable def Coordinatization.toLin (c : Coordinatization α B) :
    Form.Coordinatization α (HForm.toLin B) where
  f x := ⟨(c.f x).val, by rw [perp_toLin, perp_toLin]; exact (c.f x).property⟩
  surj M := by
    have hM : B.perp (B.perp M.val) = M.val := by
      rw [← perp_toLin, ← perp_toLin]; exact M.property
    obtain ⟨x, hx⟩ := c.surj ⟨M.val, hM⟩
    exact ⟨x, Subtype.ext (show (c.f x).val = M.val from congrArg Subtype.val hx)⟩
  rle_iff := c.rle_iff
  compl x := by
    change (c.f (x′)).val = Form.perp (HForm.toLin B) (c.f x).val
    rw [perp_toLin, c.compl x]

end ToLin

end HForm

/-! ### The main theorem -/

namespace Space

variable {α : Type w} [RelLattice α] {V : Space α}

namespace UnitPoint

variable [AC α] [ThirdAtom α] [DimThree α]

open Quaternion

/-- The conclusion over ℝ or ℂ for the Mathlib form of `B`: `L ≅ L(W)`, `W` is a Krein space,
and the `J`-structure. -/
def ConclusionRC {𝕜 : Type} [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    (B : HForm 𝕜 E) : Prop :=
  Nonempty (Form.Coordinatization α (HForm.toLin B)) ∧
    Form.KreinSpaceStd (HForm.toLin B) ∧ Form.KreinWithJ (HForm.toLin B)

/-- The conclusion over ℍ: `L ≅ L(W)` and the Krein structure with `J` (`W = P ⊕ P′` with `P`,
`P′` definite and complete, `⟨·,·⟩_J` a quaternionic Hilbert space inner product,
`M′ = (JM)^⊥`, `M′′ = M^⊥⊥`). -/
def Conclusionℍ {E : Type*} [AddCommGroup E] [Module ℍ E] (B : HForm ℍ E) : Prop :=
  Nonempty (HForm.Coordinatization α B) ∧ B.KreinWithJ

/-- The main theorem over ℝ, ℂ and ℍ, conditional on the literature. Let a Krein lattice with
K3 have a unit point, an involution on `Dᵐᵒᵖ` and a non-degenerate hermitian form `B` on `W`
inducing `′`. Then there is `φ` from `Dᵐᵒᵖ` to ℝ, ℂ or ℍ (respecting the involution) such
that `W` with `φ ∘ B` has the Krein structure: `L ≅ L(W)`, `W = E₊ ⊕ E₊′` with both parts
definite and complete, and the `J`-Hilbert space with `M′ = (JM)^⊥`. Hypotheses: Holland 3.6
(`hP`, and the existence of the involution and `B`); Solèr's theorem for the division ring
(`hSL`); Solèr's theorem for the Hilbert space in each case (`hSR`, `hSC`, `hSH`). -/
theorem main_theorem_ℍ (U : V.UnitPoint) (Kt : KreinLatticeK3 α) [StarRing U.Dᵐᵒᵖ]
    (B : HForm U.Dᵐᵒᵖ U.Hom) (hN : B.NonDegenerate) (hP : U.hpointSystem.PolarVia B)
    (hSL : B.SolerField)
    (hSR : ∀ (φ : U.Dᵐᵒᵖ ≃+* ℝ) (hφ : ∀ c, φ (star c) = star (φ c)),
      Form.SolerComplete (HForm.toLin (HForm.formOver φ B hφ)))
    (hSC : ∀ (φ : U.Dᵐᵒᵖ ≃+* ℂ) (hφ : ∀ c, φ (star c) = star (φ c)),
      Form.SolerComplete (HForm.toLin (HForm.formOver φ B hφ)))
    (hSH : ∀ (φ : U.Dᵐᵒᵖ ≃+* ℍ) (hφ : ∀ c, φ (star c) = star (φ c)),
      (HForm.formOver φ B hφ).SolerComplete) :
    (∃ (φ : U.Dᵐᵒᵖ ≃+* ℝ) (hφ : ∀ c, φ (star c) = star (φ c)),
      ConclusionRC (α := α) (HForm.formOver φ B hφ)) ∨
    (∃ (φ : U.Dᵐᵒᵖ ≃+* ℂ) (hφ : ∀ c, φ (star c) = star (φ c)),
      ConclusionRC (α := α) (HForm.formOver φ B hφ)) ∨
    (∃ (φ : U.Dᵐᵒᵖ ≃+* ℍ) (hφ : ∀ c, φ (star c) = star (φ c)),
      Conclusionℍ (α := α) (HForm.formOver φ B hφ)) := by
  -- the coordinatization over `Dᵐᵒᵖ` (Holland 3.6)
  let c := U.hcoordinatization B hP
  -- ℝ and ℂ: transport, pass to a Mathlib form, and apply `Form.MainRC`
  have finish : ∀ {𝕜 : Type} [RCLike 𝕜] (φ : U.Dᵐᵒᵖ ≃+* 𝕜)
      (hφ : ∀ c, φ (star c) = star (φ c)),
      Form.SolerComplete (HForm.toLin (HForm.formOver φ B hφ)) →
      ConclusionRC (α := α) (HForm.formOver φ B hφ) := by
    intro 𝕜 _ φ hφ hS
    let c' := (c.transport φ hφ).toLin
    have hk := Form.krein_lattice_soler (HForm.toLin_symm _)
      (HForm.toLin_ker _ (HForm.nonDegenerate_over φ B hφ hN)) Kt.toKreinLattice c' hS
    exact ⟨⟨c'⟩, hk, hk.withJ⟩
  -- Step 3: the division ring is ℝ, ℂ or ℍ
  rcases HForm.step4_of_lattice Kt c hN hSL with ⟨φ, hφ⟩ | ⟨φ, hφ⟩ | ⟨φ, hφ⟩
  · exact Or.inl ⟨φ, hφ, finish φ hφ (hSR φ hφ)⟩
  · exact Or.inr (Or.inl ⟨φ, hφ, finish φ hφ (hSC φ hφ)⟩)
  · -- ℍ: transport to ℍ and apply the results over ℍ
    refine Or.inr (Or.inr ⟨φ, hφ, ⟨c.transport φ hφ⟩, ?_⟩)
    exact HForm.krein_lattice (HForm.nonDegenerate_over φ B hφ hN) Kt.toKreinLattice
      (c.transport φ hφ) (hSH φ hφ)

end UnitPoint

end Space

end KreinLattice
