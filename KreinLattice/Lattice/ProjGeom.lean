import KreinLattice.Lattice.Intersection
import KreinLattice.Lattice.SolerSeq

/-!
# Lines through atoms

The atoms of a relative lattice with atomisticity and the covering law form a projective
geometry (Lemma 5.3 of the paper; Stubbe–Van Steirteghem 2007, Lemma 2.9): the line through atoms
`a ≠ b` is `a ⋎ b`. This file collects the facts about lines used later, all consequences of
`exchange`:

* `line_swap`, `line_unique`: through two distinct points passes exactly one line;
* `ThirdAtom`: axiom (I), every line has a third point (the geometry is irreducible).
-/

namespace KreinLattice

open RelLattice

universe v

variable {α : Type v} [RelLattice α]

/-! ### Basic facts -/

/-- The join is commutative. -/
theorem join_comm' (a b : α) : a ⋎ b = b ⋎ a :=
  rle_antisymm _ _
    (join_rle _ _ _ (rle_join_right b a) (rle_join_left b a))
    (join_rle _ _ _ (rle_join_right a b) (rle_join_left a b))

/-- An atom below an atom is that atom. -/
theorem atom_le_atom {a c : α} (ha : IsLatAtom a) (hc : IsLatAtom c) (h : c ≼ a) :
    c = a :=
  (ha.2 c h).resolve_left hc.1

/-- Every nonzero element has an atom below it. -/
theorem atom_le [AC α] {x : α} (hx : x ≠ 𝟎) : ∃ a, IsLatAtom a ∧ a ≼ x := by
  obtain ⟨b, hb, hbx, _⟩ := AC.atomistic x 𝟎 (fun h ↦ hx (is_zero h))
  exact ⟨b, hb, hbx⟩

/-! ### Lines -/

/-- If the point `a ≠ c` lies on the line `c ⋎ d`, then `a ⋎ c = c ⋎ d`. -/
theorem line_swap [AC α] {a c d : α} (ha : IsLatAtom a) (hc : IsLatAtom c) (hd : IsLatAtom d)
    (hac : a ≠ c) (h : a ≼ c ⋎ d) : a ⋎ c = c ⋎ d :=
  rle_antisymm _ _
    (join_rle _ _ _ h (rle_join_left c d))
    (join_rle _ _ _ (rle_join_right a c) (exchange ha hc hd hac h))

/-- **One line through two points.** If distinct points `a` and `b` both lie on the line
`c ⋎ d`, then that line is `a ⋎ b`. -/
theorem line_unique [AC α] {a b c d : α} (ha : IsLatAtom a) (hb : IsLatAtom b)
    (hc : IsLatAtom c) (hd : IsLatAtom d) (hab : a ≠ b)
    (h1 : a ≼ c ⋎ d) (h2 : b ≼ c ⋎ d) : a ⋎ b = c ⋎ d := by
  have hba : b ≠ a := fun e ↦ hab e.symm
  rcases Classical.em (a = c) with hac | hac
  · subst hac
    rw [join_comm']
    exact line_swap hb ha hd hba h2
  · -- First `c ⋎ d = a ⋎ c`, then `b ⋎ a = a ⋎ c`.
    have hl : a ⋎ c = c ⋎ d := line_swap ha hc hd hac h1
    rw [← hl] at h2
    rw [join_comm', line_swap hb ha hc hba h2, hl]

/-! ### Axiom (I) -/

/-- **Axiom (I):** below the join of two distinct atoms lies a third atom, i.e. every line has
at least three points (the geometry is irreducible). -/
class ThirdAtom (α : Type v) [RelLattice α] : Prop where
  third : ∀ a b : α, IsLatAtom a → IsLatAtom b → a ≠ b →
    ∃ c, IsLatAtom c ∧ c ≼ a ⋎ b ∧ c ≠ a ∧ c ≠ b

end KreinLattice
