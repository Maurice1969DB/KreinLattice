import KreinLattice.Lattice.KreinLattice
import KreinLattice.Lattice.Intersection
import KreinLattice.Lattice.VectorSpace

/-!
# The affine space of a lattice

The structure `Space` (origin `o`, hyperplane at infinity `H`, every line meets `H`) is
obtained from the lattice itself:

* `line_meets_compl`: for every atom `a`, every line `X ⋎ Y` meets `a′`;
* `spaceOf`: if `a` is a non-isotropic atom (`a ⋠ a′`), then `o := a`, `H := a′` is a space;
* `KreinLattice.not_isotropic`: a Krein lattice with an atom has a non-isotropic atom;
* `KreinLattice.space`: the space of a Krein lattice;
* `Space.unitPoint_exists`: there is a vector `E ≠ o`.
-/

namespace KreinLattice

open RelLattice

universe v

variable {α : Type v} [RelLattice α]

/-- **`𝟎′` is the top.** From `𝟎 ≼ x′` follows `x′′ ≼ 𝟎′` (R2), and `x′′ = x` (R1). -/
theorem le_zero_prime (x : α) : x ≼ 𝟎′ := by
  have h := R2 _ _ (zero_rle (x′))
  rwa [R1] at h

/-- **Every line meets `a′`**, for every atom `a`. If the line lies below `a′`, then `X`
lies in the meet. Otherwise `X ⋎ Y` covers `(X ⋎ Y) ⋏ a′` (`dual_covering`); if that meet
were `0`, nothing would lie strictly between `0` and `X ⋎ Y`, so `X = X ⋎ Y = Y`. -/
theorem line_meets_compl [AC α] {a X Y : α} (ha : IsLatAtom a) (hX : IsLatAtom X)
    (hY : IsLatAtom Y) (hXY : X ≠ Y) : (X ⋎ Y) ⋏ a′ ≠ 𝟎 := by
  intro h0
  rcases Classical.em (X ⋎ Y ≼ a′) with hL | hL
  · -- The whole line lies below `a′`, so `X` lies in the meet.
    apply hX.1
    apply is_zero
    rw [← h0]
    exact rle_meet _ _ _ (rle_join_left _ _) (rle_trans _ _ _ (rle_join_left _ _) hL)
  · -- Dual covering law: nothing lies between the meet (`= 0`) and `X ⋎ Y`.
    obtain ⟨_, _, hz⟩ := dual_covering ha hL
    rw [h0] at hz
    rcases hz X (zero_rle X) (rle_join_left X Y) with e1 | e1
    · exact hX.1 e1
    rcases hz Y (zero_rle Y) (rle_join_right X Y) with e2 | e2
    · exact hY.1 e2
    exact hXY (e1.trans e2.symm)

/-- **The space of a non-isotropic atom `a`**: origin `a`, hyperplane at infinity `a′`. -/
def spaceOf [AC α] {a : α} (ha : IsLatAtom a) (hna : ¬ a ≼ a′) : Space α where
  o := a
  H := a′
  ho := ha
  hoH := hna
  meets _ _ hX hY hXY := line_meets_compl ha hX hY hXY

namespace KreinLattice

/-- **A Krein lattice with an atom has a non-isotropic atom.** If `p ≠ 0`, take an atom
below `p`; if `p = 0`, then `p′ = 𝟎′` is the top and the given atom `b` lies below it. In
both cases the atom lies below an ordinary element, so it is not isotropic. -/
theorem not_isotropic (K : KreinLattice α) [AC α] {b : α} (hb : IsLatAtom b) :
    ∃ a : α, IsLatAtom a ∧ ¬ a ≼ a′ := by
  rcases Classical.em (K.p = 𝟎) with hp | hp
  · refine ⟨b, hb, no_isotropic_atom K.compl_p_ordinary hb ?_⟩
    rw [hp]
    exact le_zero_prime b
  · obtain ⟨a, ha, hap⟩ := atom_le hp
    exact ⟨a, ha, no_isotropic_atom K.p_ordinary ha hap⟩

/-- **The space of a Krein lattice**: origin a chosen non-isotropic atom `a`, hyperplane
at infinity `a′`. -/
noncomputable def space (K : KreinLattice α) [AC α] {b : α} (hb : IsLatAtom b) : Space α :=
  spaceOf (Classical.choose_spec (K.not_isotropic hb)).1
    (Classical.choose_spec (K.not_isotropic hb)).2

end KreinLattice

/-- **There is a unit point**: a vector `E ≠ o`. Take an atom `q ≠ o` (`DimThree`); if `q`
is not on `H`, take `q` itself, otherwise a third point of the line `o ⋎ q`
(`vector_on_dir`). -/
theorem Space.unitPoint_exists [AC α] [ThirdAtom α] [DimThree α] (V : Space α) :
    ∃ E, V.IsVector E ∧ E ≠ V.o := by
  obtain ⟨q, hq, hqn⟩ := DimThree.outside V.o V.o V.o V.ho V.ho V.ho
  have hqo : q ≠ V.o := by
    intro e; apply hqn; rw [e]
    exact rle_trans _ _ _ (rle_join_left _ _) (rle_join_left _ _)
  rcases Classical.em (q ≼ V.H) with hqH | hqH
  · obtain ⟨Z, hZ, hZo, -⟩ := V.vector_on_dir hq hqH
    exact ⟨Z, hZ, hZo⟩
  · exact ⟨q, ⟨hq, hqH⟩, hqo⟩

end KreinLattice
