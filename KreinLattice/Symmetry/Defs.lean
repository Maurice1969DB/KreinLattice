import KreinLattice.Splitting.Iso

/-!
# Symmetry below a splitting element: the lattice conditions

Solèr's theorem needs an infinite sequence, so it says nothing about lattices of finite height.
There, symmetry can take over part of its role. This file states the conditions, purely in terms
of `≼`, `′` and automorphisms (`LatIso α α`):

* `FixesBelow g m`: `g` fixes every atom below `m`;
* `TransitiveOn S l`: the automorphisms in `S` fix every atom below `l′` and move any atom below
  `l` to any other;
* `SymSplit p`: the conditions (K), (T) and (M) on `p`;
* `CommSym p`: condition (C), commuting symmetries on one line below `p`;
* `FiniteHeight`, `FourOrth`: the two conditions on the size of the lattice.

The theorem itself is in `KreinLattice.Symmetry.Theorem`.
-/

universe u

namespace KreinLattice

open RelLattice

variable {α : Type u} [RelLattice α]

/-- `g` fixes every atom below `m`. -/
def FixesBelow (g : LatIso α α) (m : α) : Prop :=
  ∀ c, IsLatAtom c → c ≼ m → g.g c = c

/-- The automorphisms in `S` fix every atom below `l′`, and for any two atoms `c, d` below `l`
one of them maps `c` to `d`. -/
def TransitiveOn (S : Set (LatIso α α)) (l : α) : Prop :=
  (∀ g ∈ S, FixesBelow g (l′)) ∧
    ∀ c d, IsLatAtom c → c ≼ l → IsLatAtom d → d ≼ l → ∃ g ∈ S, g.g c = d

/-- The conditions on the element `p`. -/
structure SymSplit (p : α) : Prop where
  /-- There are two distinct atoms below `p`. -/
  two : ∃ a b, IsLatAtom a ∧ IsLatAtom b ∧ a ≼ p ∧ b ≼ p ∧ a ≠ b
  /-- (K), first half: no isotropic atom below `p`. -/
  aniso : ∀ a, IsLatAtom a → a ≼ p → ¬ a ≼ a′
  /-- (K), second half: no isotropic atom below `p′`. -/
  aniso' : ∀ a, IsLatAtom a → a ≼ p′ → ¬ a ≼ a′
  /-- (T): on every line below `p` the automorphisms fixing everything orthogonal to it act
  transitively. -/
  trans : ∀ a b, IsLatAtom a → IsLatAtom b → a ≼ p → b ≼ p → a ≠ b →
    ∃ S : Set (LatIso α α), TransitiveOn S (a ⋎ b)
  /-- (M): some atom `a` below `p` is joined to every atom below `p′` by a line containing an
  isotropic atom. -/
  iso : ∃ a, IsLatAtom a ∧ a ≼ p ∧
    ∀ b, IsLatAtom b → b ≼ p′ → ∃ c, IsLatAtom c ∧ c ≼ a ⋎ b ∧ c ≼ c′

/-- (C): on at least one line below `p` a set of pairwise commuting automorphisms, fixing
everything orthogonal to the line, already acts transitively. -/
def CommSym (p : α) : Prop :=
  ∃ a b, IsLatAtom a ∧ IsLatAtom b ∧ a ≼ p ∧ b ≼ p ∧ a ≠ b ∧
    ∃ S : Set (LatIso α α), TransitiveOn S (a ⋎ b) ∧
      ∀ g ∈ S, ∀ h ∈ S, ∀ x, g.g (h.g x) = h.g (g.g x)

variable (α) in
/-- Finite height: the top element `𝟎′` is a join of finitely many atoms. -/
def FiniteHeight : Prop :=
  ∃ l : List α, (∀ a ∈ l, IsLatAtom a) ∧ l.foldr (· ⋎ ·) 𝟎 = 𝟎′

variable (α) in
/-- There are four mutually orthogonal, non-isotropic atoms. -/
def FourOrth : Prop :=
  ∃ a : Fin 4 → α, (∀ i, IsLatAtom (a i)) ∧ (∀ i, ¬ a i ≼ (a i)′) ∧
    ∀ i j, i ≠ j → a i ≼ (a j)′

/-- Four mutually orthogonal, non-isotropic atoms never lie in one plane (as in
`KreinLatticeK3.dimThree`): `a₃ ≤ a₀ ⋎ a₁ ⋎ a₂ ≤ a₃′` would make `a₃` isotropic. -/
theorem FourOrth.dimThree [AC α] (h : FourOrth α) : DimThree α where
  outside a b c ha hb hc := by
    obtain ⟨s, hs, hiso, horth⟩ := h
    refine Classical.byContradiction fun hcon ↦ ?_
    have hπ : ∀ q, IsLatAtom q → q ≼ a ⋎ b ⋎ c := fun q hq ↦
      Classical.byContradiction fun hn ↦ hcon ⟨q, hq, hn⟩
    have h01 : s 0 ≠ s 1 := fun e ↦ hiso 0 (by
      have := horth 0 1 (by decide); rwa [← e] at this)
    have h2 : ¬ s 2 ≼ s 0 ⋎ s 1 := fun h2 ↦
      hiso 2 (rle_trans _ _ _ h2 (join_rle _ _ _ (horth 0 2 (by decide)) (horth 1 2 (by decide))))
    have hplane := flat_eq ha hb hc (hs 0) (hs 1) h01 h2 (hπ _ (hs 0)) (hπ _ (hs 1)) (hπ _ (hs 2))
    have h3 := hπ _ (hs 3)
    rw [← hplane] at h3
    exact hiso 3 (rle_trans _ _ _ h3 (join_rle _ _ _
      (join_rle _ _ _ (horth 0 3 (by decide)) (horth 1 3 (by decide))) (horth 2 3 (by decide))))

end KreinLattice
