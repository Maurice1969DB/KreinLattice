import KreinLattice.Main.Theorem
import KreinLattice.Lattice.LineMeet

/-!
# The main theorem with a weaker axiom (A)

In `krein_theorem`, axiom (A) asks for atomisticity and the covering law. By
`ac_of_lineMeet`, the covering law may be replaced by the condition `LineMeet` on lines:
every line meets every hyperplane `a′`. The covering law then follows from (I), (K1) and (K2).
Section 8 of the paper states this without proof.
-/

universe w

namespace KreinLattice

/-- **The main theorem with `LineMeet` in place of the covering law.** A complete lattice with
`′` that is atomistic, in which every line meets every hyperplane `a′`, with (I) and an element
`p` satisfying (K1), (K2) and (K3), is the lattice of closed subspaces of an
infinite-dimensional Krein space over ℝ, ℂ or ℍ, and conversely. -/
theorem krein_theorem_lineMeet (α : Type w) [RelLattice α] :
    (Atomistic α ∧ LineMeet α ∧ ThirdAtom α ∧ Nonempty (KreinLatticeK3 α)) ↔
      (KreinModelRC ℝ α ∨ KreinModelRC ℂ α ∨ KreinModelℍ α) := by
  rw [← krein_theorem]
  constructor
  · rintro ⟨hat, hSn, hI, ⟨K⟩⟩
    exact ⟨@ac_of_lineMeet α _ hat hSn hI K.toKreinLattice, hI, ⟨K⟩⟩
  · rintro ⟨hA, hI, hK⟩
    exact ⟨hA.atomistic, @lineMeet_of_ac α _ hA, hI, hK⟩

end KreinLattice
