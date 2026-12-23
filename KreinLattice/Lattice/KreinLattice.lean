import KreinLattice.Lattice.Basic

/-!
# Splitting elements (K1 and K2)

The structure `KreinLattice` bundles an element `p` of a relative lattice with
(K1) `p ⋏ p′ = 0` and (K2) the orthomodular law below `p` and below `p′`. Axiom (K3), a Solèr
sequence below `p`, needs harmonic conjugates and is added in `KreinLatticeK3`
(`KreinLattice.Lattice.SolerSeq`). K1 and K2 alone are the hypotheses of Corollary 5.7.

## Main results

* `KreinLattice.p_ordinary`, `KreinLattice.compl_p_ordinary`: `p` and `p′` are ordinary.
-/

namespace KreinLattice

open RelLattice

universe w

variable {α : Type w} [RelLattice α]

/-- An element `p` splitting the lattice into two ordinary parts: `p ⋏ p′ = 0` (K1) and the
orthomodular law below `p` and below `p′` (K2). -/
structure KreinLattice (α : Type w) [RelLattice α] where
  /-- The splitting element. -/
  p : α
  /-- K1: `p` and `p′` meet in `0`. -/
  K1 : p ⋏ p′ = 𝟎
  /-- K2, first half: the orthomodular law below `p`. -/
  K2 : OMLbelow p
  /-- K2, second half: the orthomodular law below `p′`. -/
  K2' : OMLbelow (p′)

namespace KreinLattice

variable (K : KreinLattice α)

/-- `p` is ordinary (K1 and the first half of K2). -/
theorem p_ordinary : Ordinary K.p := ⟨K.K1, K.K2⟩

/-- `p′` is ordinary (K1 and the second half of K2). -/
theorem compl_p_ordinary : Ordinary (K.p′) := compl_ordinary K.K1 K.K2'

end KreinLattice

end KreinLattice
