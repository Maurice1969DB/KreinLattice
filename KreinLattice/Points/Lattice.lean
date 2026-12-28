/-
Copyright (c) 2026 M. P. van Loon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KreinLattice.Points.Split
import KreinLattice.Lattice.LineMeet

/-!
# The covering law from `LineMeet`, without third atoms

Section 8 of the paper states the result with (I); the form without (I) is not in the paper.
`Lattice/LineMeet.lean` derives the covering law from the weaker condition
`LineMeet` (every line meets every hyperplane `a′`), using (I), (K1) and (K2).
`Points/Split.lean` proves the same for a set of points with an orthogonality relation,
without (I). This file connects the two: the atoms of an atomistic relative lattice, with
`a ⊥ b` iff `a ≤ b′`, form such a set of points, and the closed sets of points are exactly the
sets of atoms below an element. So the result for points gives the result for lattices:

* `covering_of_lineMeet`: an atomistic relative lattice with `LineMeet` and an element `p` with
  (K1) and (K2) satisfies the covering law. Axiom (I) is not needed.
* `ac_iff_lineMeet'`: given (K1) and (K2), (A) is equivalent to atomistic with `LineMeet`.

## The dictionary

For an element `x` let `below x` be the set of atoms below `x`. In an atomistic lattice:

* `perp_below`: `(below x)⊥ = below (x′)`;
* `cl_below`: `below x` is closed;
* `exists_below_of_closed`: every closed set of atoms is `below x` for some `x`;
* `below_subset_iff`: `below x ⊆ below y` iff `x ≤ y`;
* `below_inter`, `cl_union_below`: meet is intersection, join is the closure of the union;
* `below_atom`: `below a = {a}` for an atom `a`.

Under this dictionary `LineMeet` is `MeetsHyperplanes` (`meetsHyperplanes`), the orthomodular
law below `q` is `OrthomodularBelow` for `below q` (`orthomodularBelow`), and the exchange rule
for closed sets is the covering law.
-/

namespace KreinLattice

open RelLattice

namespace Points

universe v

variable {α : Type v} [RelLattice α]

/-- The atoms of a relative lattice, as a type of points. -/
abbrev Atoms (α : Type v) [RelLattice α] : Type v := {a : α // IsLatAtom a}

/-- Orthogonality of atoms: `a ⊥ b` iff `a ≤ b′`. An atom may be orthogonal to itself. -/
def orthRel (a b : Atoms α) : Prop := a.val ≼ b.val′

/-- The atoms below `x`. -/
def below (x : α) : Set (Atoms α) := {a | a.val ≼ x}

/-- Orthogonality of atoms is symmetric. -/
theorem orthRel_sym : Sym (orthRel (α := α)) := fun _ _ h => orth_symm h

/-! ### The dictionary between elements and closed sets of atoms -/

/-- `(below x)⊥ = below (x′)`: an atom is orthogonal to all atoms below `x` iff it lies below
`x′`. -/
theorem perp_below (hat : Atomistic α) (x : α) : perp orthRel (below x) = below (x′) := by
  ext b
  constructor
  · -- every atom below `x` lies below `b′`, so `x ≤ b′`
    intro h
    have hx : x ≼ b.val′ := le_of_atoms hat fun t ht htx => h ⟨t, ht⟩ htx
    exact orth_symm hx
  · intro h a ha
    exact rle_tr ha (orth_symm h)

/-- `(below u ∪ below v)⊥ = below ((u ⋎ v)′)`. -/
theorem perp_union_below (hat : Atomistic α) (u v : α) :
    perp orthRel (below u ∪ below v) = below ((u ⋎ v)′) := by
  ext b
  constructor
  · intro h
    have hu : u ≼ b.val′ := le_of_atoms hat fun t ht htu => h ⟨t, ht⟩ (Or.inl htu)
    have hv : v ≼ b.val′ := le_of_atoms hat fun t ht htv => h ⟨t, ht⟩ (Or.inr htv)
    exact orth_symm (join_rle _ _ _ hu hv)
  · intro h a ha
    have hb : u ⋎ v ≼ b.val′ := orth_symm h
    rcases ha with ha | ha
    · exact rle_tr ha (rle_tr (rle_join_left u v) hb)
    · exact rle_tr ha (rle_tr (rle_join_right u v) hb)

/-- `below x` is a closed set of atoms. -/
theorem cl_below (hat : Atomistic α) (x : α) : cl orthRel (below x) = below x := by
  change perp orthRel (perp orthRel (below x)) = below x
  rw [perp_below hat, perp_below hat, R1]

/-- The join is the closure of the union. -/
theorem cl_union_below (hat : Atomistic α) (u v : α) :
    cl orthRel (below u ∪ below v) = below (u ⋎ v) := by
  change perp orthRel (perp orthRel (below u ∪ below v)) = below (u ⋎ v)
  rw [perp_union_below hat, perp_below hat, R1]

/-- The meet is the intersection. -/
theorem below_inter (x y : α) : below x ∩ below y = below (x ⋏ y) := by
  ext a
  exact ⟨fun h => rle_meet _ _ _ h.1 h.2,
    fun h => ⟨rle_tr h (meet_rle_left _ _), rle_tr h (meet_rle_right _ _)⟩⟩

/-- Below an atom lies only that atom. -/
theorem below_atom (a : Atoms α) : below a.val = {a} := by
  ext b
  constructor
  · intro h
    exact Set.mem_singleton_iff.mpr (Subtype.ext (atom_eq b.property a.property h))
  · intro h
    rw [Set.mem_singleton_iff.mp h]
    exact rle_refl a.val

/-- `below x ⊆ below y` iff `x ≤ y`. -/
theorem below_subset_iff (hat : Atomistic α) {x y : α} : below x ⊆ below y ↔ x ≼ y :=
  ⟨fun h => le_of_atoms hat fun t ht htx => h (a := ⟨t, ht⟩) htx,
    fun h _ ha => rle_tr ha h⟩

/-- Adding one atom: `below x ∪ {a}` is `below x ∪ below a`. -/
theorem insert_below (a : Atoms α) (x : α) : insert a (below x) = below x ∪ below a.val := by
  rw [below_atom, Set.union_singleton]

/-- **Every closed set of atoms is `below x`**, with `x` the join of its atoms. -/
theorem exists_below_of_closed (hat : Atomistic α) {A : Set (Atoms α)}
    (hA : cl orthRel A = A) : ∃ x : α, A = below x := by
  -- `s` is the least upper bound of the atoms in `A`
  obtain ⟨s, hs1, hs2⟩ := sup_exists (fun x : α => ∃ a ∈ A, a.val = x)
  -- an atom is orthogonal to `A` iff it lies below `s′`
  have hp : perp orthRel A = below (s′) := by
    ext b
    constructor
    · intro h
      have hs : s ≼ b.val′ := hs2 _ (fun x hx => by
        obtain ⟨a, ha, rfl⟩ := hx
        exact h a ha)
      exact orth_symm hs
    · intro h a ha
      exact rle_tr (hs1 a.val ⟨a, ha, rfl⟩) (orth_symm h)
  refine ⟨s, ?_⟩
  have h : perp orthRel (perp orthRel A) = below s := by rw [hp, perp_below hat, R1]
  rw [← hA]
  exact h

/-! ### The hypotheses of `Points/Split.lean` -/

/-- Points are closed. -/
theorem pointsClosed (hat : Atomistic α) : PointsClosed (orthRel (α := α)) := fun a => by
  rw [← below_atom a]
  exact cl_below hat a.val

/-- `LineMeet` for the lattice is `MeetsHyperplanes` for its atoms. -/
theorem meetsHyperplanes (hat : Atomistic α) (hSn : LineMeet α) :
    MeetsHyperplanes (orthRel (α := α)) := by
  intro w y p hwy
  obtain ⟨t, ht, htl, htp⟩ := hSn p.val w.val y.val p.property w.property y.property
    (fun h => hwy (Subtype.ext h))
  refine ⟨⟨t, ht⟩, ?_, htp⟩
  -- the line `{w, y}⊥⊥` is the set of atoms below `w ⋎ y`
  have hl : ({w, y} : Set (Atoms α)) = below w.val ∪ below y.val := by
    rw [below_atom, below_atom, Set.singleton_union]
  rw [hl, cl_union_below hat]
  exact htl

/-- The orthomodular law below `q` is the orthomodular law below the set `below q`. -/
theorem orthomodularBelow (hat : Atomistic α) {q : α} (h : OMLbelow q) :
    OrthomodularBelow orthRel (below q) := by
  intro A B hA hB hAB hBq
  -- write `A = below x` and `B = below y`, with `x ≤ y ≤ q`
  obtain ⟨x, rfl⟩ := exists_below_of_closed hat hA
  obtain ⟨y, rfl⟩ := exists_below_of_closed hat hB
  have hxy : x ≼ y := (below_subset_iff hat).1 hAB
  have hyq : y ≼ q := (below_subset_iff hat).1 hBq
  rw [perp_below hat, below_inter, cl_union_below hat, h x y hxy hyq]

/-! ### The covering law -/

/-- **The exchange rule for the atoms of a lattice.** In an atomistic relative lattice with
`LineMeet` and an element `p` with (K1) and (K2), the atoms satisfy the exchange rule for
closed sets. This is `exchange_of_split`, read through the dictionary. -/
theorem exchange_atoms (hat : Atomistic α) (hSn : LineMeet α) (K : KreinLattice α) :
    Exchange (orthRel (α := α)) := by
  refine exchange_of_split orthRel_sym (pointsClosed hat) (meetsHyperplanes hat hSn)
    (P := below K.p) (cl_below hat K.p) ?_ (orthomodularBelow hat K.K2) ?_
  · -- (K1): an atom below `p` and below `p′` would lie below `p ⋏ p′ = 0`
    intro x hx hx'
    rw [perp_below hat] at hx'
    have h0 : x.val ≼ 𝟎 := by
      rw [← K.K1]
      exact rle_meet _ _ _ hx hx'
    exact x.property.1 (is_zero h0)
  · rw [perp_below hat]
    exact orthomodularBelow hat K.K2'

end Points

open Points

universe v

variable {α : Type v} [RelLattice α]

/-- **The covering law from `LineMeet`, (K1) and (K2).** An atomistic relative lattice in
which every line meets every hyperplane `a′`, with an element `p` such that `p ⋏ p′ = 0` and
the orthomodular law holds below `p` and below `p′`, satisfies the covering law. Unlike
`ac_of_lineMeet`, this does not use axiom (I): lines may have only two atoms. -/
theorem covering_of_lineMeet (hat : Atomistic α) (hSn : LineMeet α) (K : KreinLattice α) :
    AC α := by
  have hE := exchange_atoms hat hSn K
  refine ⟨hat, fun p x z hp hpx hxz hz => ?_⟩
  by_cases hzx : z ≼ x
  · left
    exact rle_antisymm _ _ hzx hxz
  · right
    -- an atom `q` below `z` but not below `x`; it lies below `x ⋎ p`
    obtain ⟨q, hq, hqz, hqx⟩ := hat z x hzx
    have hq' : (⟨q, hq⟩ : Atoms α) ∈ cl orthRel (insert ⟨p, hp⟩ (below x)) := by
      rw [insert_below, cl_union_below hat]
      exact rle_tr hqz hz
    -- exchange: `p` lies below `x ⋎ q`, hence below `z`
    have hp' := hE (below x) ⟨p, hp⟩ ⟨q, hq⟩ (cl_below hat x) hq' hqx
    rw [insert_below, cl_union_below hat] at hp'
    have hpz : p ≼ z := rle_tr hp' (join_rle _ _ _ hxz hqz)
    exact rle_antisymm _ _ hz (join_rle _ _ _ hxz hpz)

/-- **(A) restated, without (I).** Given an element with (K1) and (K2): atomisticity with the
covering law is equivalent to atomisticity with `LineMeet`. -/
theorem ac_iff_lineMeet' (K : KreinLattice α) : AC α ↔ Atomistic α ∧ LineMeet α :=
  ⟨fun hAC => ⟨hAC.atomistic, @lineMeet_of_ac α _ hAC⟩,
    fun ⟨hat, hSn⟩ => covering_of_lineMeet hat hSn K⟩

end KreinLattice
