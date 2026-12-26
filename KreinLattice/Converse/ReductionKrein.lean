import KreinLattice.Converse.Reduction
import KreinLattice.Converse.ReductionQuotient
import KreinLattice.Form.MainRC
import KreinLattice.Form.HMain
import KreinLattice.Amemiya.Bridge

/-!
# The quotient `N′ / N` of a Krein space is a Krein space

Let `E` be a Krein space over `ℝ` or `ℂ` and `N` a closed subspace with `N ≤ N′`. Then the
quotient `N′ / N` with the form `B̄([x], [y]) = B(x, y)` is again a Krein space
(`reduction_krein`).

Together with `HForm.intervalIso`: the interval `[n, n′]` of `L(E)` is the lattice of a Krein
space.

## Proof

Write `N′ = N + (M ∩ E₊) + (M ∩ E₋)` (`Form.reduction_parts`) and let `A = N + (M ∩ E₊)`.
In the quotient, `A / N` is closed, meets its orthogonal complement in `0` (K1), and the
orthomodular law holds below it and below its complement (K2) (`HForm.redForm_k1k2`). A
hermitian space over `ℝ` or `ℂ` with (K1) and (K2) is a Krein space (`Form.krein_of_soler`,
with completeness from Amemiya–Araki, `Form.soler_complete`).
-/

namespace KreinLattice.HForm

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable {B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜}

/-- **The quotient of a Krein space is a Krein space.** Let `E` be a Krein space over `ℝ` or
`ℂ` and `N` closed with `N ≤ N′`. Then `N′ / N`, with the form induced by `B`, is a Krein
space. -/
theorem reduction_krein (k : Form.KreinSpaceStd B) {N : Submodule 𝕜 E}
    (hNc : Form.perp B (Form.perp B N) = N) (hNn : N ≤ Form.perp B N) :
    Form.KreinSpaceStd (toLin ((ofLin B k.hermitian).redForm N)) := by
  have hp : ∀ M, (ofLin B k.hermitian).perp M = Form.perp B M := perp_ofLin k.hermitian
  -- the two halves, in `E`
  obtain ⟨A, C, hNA, hAG, hNC, hCG, hAC, hCA, hK, hpA, hpC⟩ := Form.reduction_parts k hNc hNn
  -- the same facts for the `HForm`
  have hNn' : N ≤ (ofLin B k.hermitian).perp N := by rw [hp]; exact hNn
  have hNc' : (ofLin B k.hermitian).perp ((ofLin B k.hermitian).perp N) = N := by
    rw [hp, hp]; exact hNc
  have hAG' : A ≤ (ofLin B k.hermitian).perp N := by rw [hp]; exact hAG
  have hCG' : C ≤ (ofLin B k.hermitian).perp N := by rw [hp]; exact hCG
  -- (K1) and (K2) in the quotient
  obtain ⟨hPc, hK1, hOA, hOC⟩ := (ofLin B k.hermitian).redForm_k1k2 N hNn' hNA hAG' hNC hCG'
    (by rw [hp]; exact hAC) (by rw [hp]; exact hCA) hK
    (fun X hX hNX hXA z hz ↦ by
      rw [hp, hp] at hX
      rw [hp]
      exact hpA X hX hNX hXA z (hAG hz))
    (fun X hX hNX hXC z hz ↦ by
      rw [hp, hp] at hX
      rw [hp]
      exact hpC X hX hNX hXC z (hCG hz))
  -- a hermitian space with (K1) and (K2) is a Krein space
  have hS := toLin_symm ((ofLin B k.hermitian).redForm N)
  refine Form.krein_of_soler hS
    (toLin_ker _ ((ofLin B k.hermitian).redForm_nonDegenerate N hNc'))
    (P := (ofLin B k.hermitian).bar N A) ?_ ?_ ?_ ?_ (Form.soler_complete hS)
  · rw [perp_toLin, perp_toLin]; exact hPc
  · rw [perp_toLin]; exact hK1
  · intro X Y hX hY hXY hYP
    simp only [perp_toLin] at hX hY ⊢
    exact hOA X Y hX hY hXY hYP
  · intro X Y hX hY hXY hYP
    simp only [perp_toLin] at hX hY hYP ⊢
    exact hOC X Y hX hY hXY hYP

end KreinLattice.HForm
