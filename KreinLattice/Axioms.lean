import KreinLattice.Main.Theorem
import KreinLattice.Splitting.Corollaries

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
