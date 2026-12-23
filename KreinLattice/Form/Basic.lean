import Mathlib
import KreinLattice.Lattice.Basic

/-!
# Orthogonal complements for a sesquilinear form

Let `E` be a vector space over a field `K` with a sesquilinear form `B`. For a subspace `M`,
`M′ = perp B M` is the subspace of vectors orthogonal to all of `M` (Mathlib's
`M.orthogonalBilin B`). A subspace is *closed* if `M′′ = M`.

This file proves the basic facts about `′` (`perp_anti`, `perp_sup`, `perp_perp_perp`) and about
closed subspaces (`Closed`, `inf_closed`), for a reflexive form `B`. That the closed subspaces
form a `RelLattice` is proved over any division ring in `KreinLattice.Form.HForm`
(`HForm.relLattice`).

We do not assume `M ⊓ M′ = 0`: isotropic vectors are allowed.
-/

namespace KreinLattice.Form

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {I : K →+* K}
variable (B : E →ₛₗ[I] E →ₗ[K] K)

/-- The orthogonal complement `M′` of a subspace `M` with respect to `B`. -/
abbrev perp (M : Submodule K E) : Submodule K E := M.orthogonalBilin B

/-- `′` is order-reversing: `M ≤ N` implies `N′ ≤ M′` (axiom R2). -/
theorem perp_anti {M N : Submodule K E} (h : M ≤ N) : perp B N ≤ perp B M :=
  Submodule.orthogonalBilin_le h

/-- `(M ⊔ N)′ = M′ ⊓ N′`. -/
theorem perp_sup (M N : Submodule K E) : perp B (M ⊔ N) = perp B M ⊓ perp B N :=
  Submodule.orthogonalBilin_sup M N

variable {B}

/-- For a reflexive form, `B` and `B.flip` give the same orthogonal complement. -/
theorem perp_flip (hR : B.IsRefl) (M : Submodule K E) :
    M.orthogonalBilin B.flip = perp B M := by
  ext y
  simp only [Submodule.mem_orthogonalBilin, LinearMap.flip_apply]
  exact ⟨fun h x hx ↦ hR _ _ (h x hx), fun h x hx ↦ hR _ _ (h x hx)⟩

/-- `M ≤ M′′`. -/
theorem le_perp_perp (hR : B.IsRefl) (M : Submodule K E) :
    M ≤ perp B (perp B M) :=
  Submodule.le_orthogonalBilin_orthogonalBilin hR

/-- `M′′′ = M′`: an orthogonal complement is always closed (from Mathlib's Galois connection). -/
theorem perp_perp_perp (hR : B.IsRefl) (M : Submodule K E) :
    perp B (perp B (perp B M)) = perp B M := by
  simpa only [perp_flip hR] using
    Submodule.orthogonalBilin_orthogonalBilin_flip_orthogonalBilin (B := B) M

variable (B) in
/-- The closed subspaces: those with `M′′ = M`. -/
abbrev Closed : Type _ := {M : Submodule K E // perp B (perp B M) = M}

/-- An orthogonal complement `N′`, as a closed subspace. -/
def asClosed (hR : B.IsRefl) (N : Submodule K E) : Closed B :=
  ⟨perp B N, perp_perp_perp hR N⟩

/-- The intersection of two closed subspaces is closed, since
`M ⊓ N = M′′ ⊓ N′′ = (M′ ⊔ N′)′`. -/
theorem inf_closed (hR : B.IsRefl) (M N : Closed B) :
    perp B (perp B (M.val ⊓ N.val)) = M.val ⊓ N.val := by
  rw [← M.property, ← N.property, ← perp_sup, perp_perp_perp hR]

end KreinLattice.Form

