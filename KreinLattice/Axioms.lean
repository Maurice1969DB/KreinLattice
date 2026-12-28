import KreinLattice.Main.Theorem
import KreinLattice.Main.Hilbert
import KreinLattice.Main.Example
import KreinLattice.Main.LineMeet
import KreinLattice.Main.Reduction
import KreinLattice.Splitting.Corollaries
import KreinLattice.Soler.Short
import KreinLattice.Converse.Reduction
import KreinLattice.Converse.ReductionQuotient
import KreinLattice.Converse.ReductionKrein
import KreinLattice.Converse.ReductionQuat
import KreinLattice.Dynamics.Trichotomy
import KreinLattice.Dynamics.Distance
import KreinLattice.Dynamics.CrossRatio
import KreinLattice.Dynamics.Coupling
import KreinLattice.Dynamics.FiniteDistance
import KreinLattice.Dynamics.Unbounded
import KreinLattice.Symmetry.Example
import KreinLattice.Symmetry.Sequence
import KreinLattice.Points.Counterexample
import KreinLattice.Points.Exchange
import KreinLattice.Points.Finite
import KreinLattice.Points.Split
import KreinLattice.Points.Lattice

/-!
# Axiom check

Each theorem of the paper that is formalized here depends only on the standard axioms
`propext`, `Classical.choice` and `Quot.sound`. Building this file prints the axioms.
-/

-- The main theorem (both directions).
#print axioms KreinLattice.krein_theorem
-- Lemma 2.3(1) and (3) of the paper.
#print axioms KreinLattice.no_isotropic_atom
#print axioms KreinLattice.sharp_sharp
-- Over ℍ the Krein structure with J gives Definition 4.2 of the paper.
#print axioms KreinLattice.HForm.krein_std_ℍ
-- ... and conversely: over ℍ the two formulations are equivalent.
#print axioms KreinLattice.HForm.kreinWithJ_of_std_ℍ
#print axioms KreinLattice.HForm.kreinWithJ_iff_std_ℍ
-- The dimension κ is well defined (Section 6 of the paper).
#print axioms KreinLattice.HForm.fam_eq
-- Corollary 5.8 of the paper.
#print axioms KreinLattice.krein_iff_hilbert
-- The models exist: a Krein lattice with an isotropic atom (ℓ² with a reflection).
#print axioms KreinLattice.kreinModel_of_symmetry
#print axioms KreinLattice.exists_kreinLattice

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

-- (K3) as a symmetry condition (Proposition 3.5 of the paper).
-- Lemma 5.3 of the paper with its hypothesis as stated (four orthogonal non-isotropic atoms).
#print axioms KreinLattice.coordinatization_of_fourOrth
#print axioms KreinLattice.soler_iff_symSeq
#print axioms KreinLattice.krein_theorem_sym

-- The covering law from a weaker axiom on lines (stated without proof in Section 8 of the paper).
#print axioms KreinLattice.ord_no_iso
#print axioms KreinLattice.lineMeet_of_ac
#print axioms KreinLattice.ac_of_lineMeet
#print axioms KreinLattice.krein_theorem_lineMeet

-- Solèr's theorem: a shorter route to "symmetric scalars are central" (not in the paper).
#print axioms KreinLattice.HForm.Prestel33.symCentral_short
#print axioms KreinLattice.HForm.Prestel33.field_short

-- Reduction: the interval [n, n′] for n ≤ n′ (not in the paper).
#print axioms KreinLattice.meet_compl_iff_noIsotropic
#print axioms KreinLattice.noIsotropic_iff_maximal
#print axioms KreinLattice.HForm.reduction_rc
#print axioms KreinLattice.HForm.intervalIso
#print axioms KreinLattice.HForm.reduction_krein
#print axioms KreinLattice.HForm.reduction_ℍ
#print axioms KreinLattice.HForm.reduction_krein_ℍ
#print axioms KreinLattice.reduction_theorem

-- Dynamics: motions of a finite-dimensional space with a hermitian form (not in the paper),
-- and, from `isCompl_iff_bounded` on, positive elements with (K1) and (K2) and the operator C
-- (Proposition 6.8 of the paper, over ℝ and ℂ; `formJ_eq_cosh` is not in the paper).
#print axioms KreinLattice.Dynamics.fixes_splitting_or_isotropic
#print axioms KreinLattice.Dynamics.trichotomy
#print axioms KreinLattice.Dynamics.one_le_coshHalf
#print axioms KreinLattice.Dynamics.splitDist_eq_zero_iff
#print axioms KreinLattice.Dynamics.splitDist_triangle
#print axioms KreinLattice.Dynamics.splitDist_isometry
#print axioms KreinLattice.Dynamics.plane_onePlus
#print axioms KreinLattice.Dynamics.crossRatio_eq_coshHalf
#print axioms KreinLattice.Dynamics.crossRatio_disc
#print axioms KreinLattice.Dynamics.ham_fixedVec
#print axioms KreinLattice.Dynamics.tanh_splitDist_fixedVec
#print axioms KreinLattice.Dynamics.ham_bogVec
#print axioms KreinLattice.Dynamics.splitDist_bogVec
#print axioms KreinLattice.Dynamics.isCompl_iff_bounded
#print axioms KreinLattice.Dynamics.formJ_eq_cosh
#print axioms KreinLattice.Dynamics.oml_iff_bounded
#print axioms KreinLattice.Dynamics.cOp_bounded
#print axioms KreinLattice.Dynamics.cOp_hilbert
#print axioms KreinLattice.Dynamics.oml_iff_cOp
#print axioms KreinLattice.Dynamics.exists_positive_not_oml
#print axioms KreinLattice.Points.exchange_of_line
#print axioms KreinLattice.Points.exchange_iff
#print axioms KreinLattice.Points.exists_not_lineExchange
#print axioms KreinLattice.Points.lineExchange_of_finite
#print axioms KreinLattice.Points.exchange_of_finite
#print axioms KreinLattice.Points.exchange_iff_of_finite
#print axioms KreinLattice.Points.lineExchange_of_split
#print axioms KreinLattice.Points.exchange_of_split
#print axioms KreinLattice.Points.exchange_of_orthomodular
#print axioms KreinLattice.covering_of_lineMeet
#print axioms KreinLattice.ac_iff_lineMeet'
