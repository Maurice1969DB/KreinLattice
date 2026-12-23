import KreinLattice.Soler.PrestelField
import KreinLattice.Soler.Orthonormal

/-!
# From Solèr's setting to Prestel's

`SolerFieldON` concerns a subspace Q with Q ∩ Q′ = 0 that is orthomodular inside Q
(`OrthomodularIn`) and contains an orthonormal sequence e. Prestel works in a whole space
that is the closure of e (`Prestel33`). This file connects the two:

1. `restrict`: the form B restricted to a subspace W, as a form on W.
2. `sharp_three`: Y^♯♯♯ = Y^♯ inside Q (with Y^♯ = Q ∩ Y′).
3. `part_orthomodular` (Prestel (2.3)): if W is ♯-closed in Q, then for every U ≤ W,
   W = (W ∩ U′) + (W ∩ (W ∩ U′)′). Proof: Q = U^♯♯ + U^♯, U^♯♯ ≤ W, and the modular law.
4. `restrict_orthomodular`: then the restricted form is orthomodular in the sense of
   Prestel (2.1).

Applied to W = (span e)^♯♯ this yields a `Prestel33` on W; see `soler_on_central` and
`symCentral_on`.
-/

namespace KreinLattice

namespace HForm

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]

/-- **The form restricted to a subspace W**, as a hermitian form on W. -/
def restrict (B : HForm D E) (W : Submodule D E) : HForm D W where
  toFun x y := B x y
  add_left x x' y := by rw [Submodule.coe_add]; exact B.add_left _ _ _
  smul_left a x y := by rw [Submodule.coe_smul]; exact B.smul_left _ _ _
  herm x y := B.herm _ _

variable {B : HForm D E}

/-- Y ≤ Y^♯♯ inside Q, for Y ≤ Q. -/
theorem inside_le {Q Y : Submodule D E} (hY : Y ≤ Q) : Y ≤ Q ⊓ B.perp (Q ⊓ B.perp Y) :=
  le_inf hY fun y hy ↦ (B.mem_perp).2 fun _ hm ↦ (B.orth_symm).1 ((B.mem_perp).1 hm.2 y hy)

/-- **Y^♯♯♯ = Y^♯** inside Q, for Y ≤ Q. -/
theorem sharp_three {Q Y : Submodule D E} (hY : Y ≤ Q) :
    Q ⊓ B.perp (Q ⊓ B.perp (Q ⊓ B.perp Y)) = Q ⊓ B.perp Y :=
  le_antisymm (le_inf inf_le_left (inf_le_right.trans (B.perp_anti (inside_le hY))))
    (inside_le inf_le_left)

/-- **Prestel (2.3), inside Q.** If Q is orthomodular and W ≤ Q is ♯-closed, then
W = (W ∩ U′) + (W ∩ (W ∩ U′)′) for every U ≤ W. -/
theorem part_orthomodular {Q W U : Submodule D E} (hOM : B.OrthomodularIn Q)
    (hWQ : W ≤ Q) (hW : Q ⊓ B.perp (Q ⊓ B.perp W) = W) (hUW : U ≤ W) :
    W ⊓ B.perp U ⊔ W ⊓ B.perp (W ⊓ B.perp U) = W := by
  have hUQ := hUW.trans hWQ
  -- X = U^♯ is ♯-closed, so Q = X + X^♯
  set X := Q ⊓ B.perp U with hXd
  have hsum : X ⊔ Q ⊓ B.perp X = Q := hOM X inf_le_left (sharp_three hUQ)
  -- U^♯♯ = X^♯ lies in W
  have hYW : Q ⊓ B.perp X ≤ W := by
    rw [← hW]
    exact inf_le_inf_left Q (B.perp_anti (inf_le_inf_left Q (B.perp_anti hUW)))
  -- and is orthogonal to W ∩ U′ (which lies in X)
  have hYp : Q ⊓ B.perp X ≤ B.perp (W ⊓ B.perp U) :=
    inf_le_right.trans (B.perp_anti (inf_le_inf_right _ hWQ))
  -- the modular law: W = U^♯♯ + (X ∩ W)
  have h1 : (Q ⊓ B.perp X ⊔ X) ⊓ W = Q ⊓ B.perp X ⊔ X ⊓ W := sup_inf_assoc_of_le _ hYW
  rw [sup_comm, hsum, inf_eq_right.2 hWQ] at h1
  apply le_antisymm (sup_le inf_le_left inf_le_left)
  calc W = Q ⊓ B.perp X ⊔ X ⊓ W := h1
    _ ≤ W ⊓ B.perp U ⊔ W ⊓ B.perp (W ⊓ B.perp U) :=
      sup_le (le_sup_of_le_right (le_inf hYW hYp))
        (le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))

/-- **The restricted form is orthomodular** (Prestel (2.1)), given the splitting inside W
and anisotropy on W. -/
theorem restrict_orthomodular {W : Submodule D E}
    (hom : ∀ U ≤ W, W ⊓ B.perp U ⊔ W ⊓ B.perp (W ⊓ B.perp U) = W)
    (han : ∀ v ∈ W, B v v = 0 → v = 0) : (B.restrict W).Orthomodular := by
  intro U'
  set U := U'.map W.subtype
  have hUW : U ≤ W := by rintro _ ⟨u, -, rfl⟩; exact u.property
  constructor
  · -- disjoint: a v in both has B(v, v) = 0
    refine Submodule.disjoint_def.2 fun v h1 h2 ↦ ?_
    exact Subtype.ext (han v v.property (((B.restrict W).mem_perp).1 h2 v h1))
  · -- codisjoint: split v in E
    refine codisjoint_iff.2 (eq_top_iff.2 fun v _ ↦ ?_)
    have hv : (v : E) ∈ W ⊓ B.perp U ⊔ W ⊓ B.perp (W ⊓ B.perp U) := by
      rw [hom U hUW]; exact v.property
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hv
    refine Submodule.mem_sup.2 ⟨⟨a, ha.1⟩, ?_, ⟨b, hb.1⟩, ?_, Subtype.ext hab⟩
    · exact ((B.restrict W).mem_perp).2 fun u hu ↦
        (B.mem_perp).1 ha.2 u (Submodule.mem_map_of_mem hu)
    · refine ((B.restrict W).mem_perp).2 fun m hm ↦ (B.mem_perp).1 hb.2 m ⟨m.property, ?_⟩
      refine (B.mem_perp).2 ?_
      rintro _ ⟨u, hu, rfl⟩
      exact ((B.restrict W).mem_perp).1 hm u hu

end HForm

end KreinLattice
