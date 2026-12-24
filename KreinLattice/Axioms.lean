import KreinLattice.Main.Theorem
import KreinLattice.Splitting.Corollaries
import KreinLattice.Symmetry.Example
import KreinLattice.Symmetry.Sequence

/-!
# Axiom check

Each theorem of the paper that is formalized here depends only on the standard axioms
`propext`, `Classical.choice` and `Quot.sound`. Building this file prints the axioms.
-/

-- The main theorem (both directions).
#print axioms KreinLattice.krein_theorem

-- Section 6: splitting elements (Proposition, Corollary, Example).
#print axioms KreinLattice.HForm.connected_iff
#print axioms KreinLattice.HForm.connected_iff_ℍ
#print axioms KreinLattice.HForm.same_sign_rc
#print axioms KreinLattice.HForm.same_sign_ℍ
#print axioms KreinLattice.HForm.separable_rc
#print axioms KreinLattice.HForm.separable_ℍ
#print axioms KreinLattice.HForm.hilbert_example

-- Finite height, with symmetry instead of a Solèr sequence (not in the paper).
#print axioms KreinLattice.symmetry_theorem
#print axioms KreinLattice.symmetry_theorem_comm
#print axioms KreinLattice.symmetry_formally_real
#print axioms KreinLattice.minkowski_example

-- (K3) as a symmetry condition (Remark 3.5 of the paper).
#print axioms KreinLattice.soler_iff_symSeq
#print axioms KreinLattice.krein_theorem_sym
