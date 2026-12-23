import KreinLattice.Lattice.Harmonic

/-!
# Isomorphisms of lattices with a relative complement

An isomorphism `g : α → β` is a surjection with `x ≼ y ↔ g x ≼ g y` and `g (x′) = (g x)′`.
Everything expressible in terms of `≼` and `′` is transported: meet, join, `0`, atoms,
harmonic conjugates, the axioms (A) and (I), and K1, K2, K3. This is used to pass from
"`α` is isomorphic to `L(E)`" to "`α` is a Krein lattice" (`LatIso.krein`).
-/

universe u v

namespace KreinLattice

open RelLattice

/-- An isomorphism of lattices with a relative complement. -/
structure LatIso (α : Type u) (β : Type v) [RelLattice α] [RelLattice β] where
  /-- The underlying map. -/
  g : α → β
  /-- Every element of `β` is attained. -/
  surj : Function.Surjective g
  /-- `x ≼ y` if and only if `g x ≼ g y`. -/
  rle_iff : ∀ x y : α, x ≼ y ↔ g x ≼ g y
  /-- `g (x′) = (g x)′`. -/
  compl : ∀ x : α, g (x′) = (g x)′

namespace LatIso

variable {α : Type u} {β : Type v} [RelLattice α] [RelLattice β] (i : LatIso α β)

/-- `g` is injective: `g x = g y` gives `x ≼ y` and `y ≼ x`. -/
theorem inj : Function.Injective i.g := fun x y h ↦
  rle_antisymm _ _ ((i.rle_iff x y).2 (h ▸ rle_refl _)) ((i.rle_iff y x).2 (h ▸ rle_refl _))

/-- `g` preserves meets: if `g x ⋏ g y = g w`, then `w ≼ x` and `w ≼ y`, so `w ≼ x ⋏ y`. -/
theorem g_meet (x y : α) : i.g (x ⋏ y) = i.g x ⋏ i.g y := by
  obtain ⟨w, hw⟩ := i.surj (i.g x ⋏ i.g y)
  apply rle_antisymm
  · exact rle_meet _ _ _ ((i.rle_iff _ _).1 (meet_rle_left _ _))
      ((i.rle_iff _ _).1 (meet_rle_right _ _))
  · rw [← hw]
    have hx : w ≼ x := (i.rle_iff _ _).2 (by rw [hw]; exact meet_rle_left _ _)
    have hy : w ≼ y := (i.rle_iff _ _).2 (by rw [hw]; exact meet_rle_right _ _)
    exact (i.rle_iff _ _).1 (rle_meet _ _ _ hx hy)

/-- `g` preserves joins (the dual argument). -/
theorem g_join (x y : α) : i.g (x ⋎ y) = i.g x ⋎ i.g y := by
  obtain ⟨w, hw⟩ := i.surj (i.g x ⋎ i.g y)
  apply rle_antisymm
  · rw [← hw]
    have hx : x ≼ w := (i.rle_iff _ _).2 (by rw [hw]; exact rle_join_left _ _)
    have hy : y ≼ w := (i.rle_iff _ _).2 (by rw [hw]; exact rle_join_right _ _)
    exact (i.rle_iff _ _).1 (join_rle _ _ _ hx hy)
  · exact join_rle _ _ _ ((i.rle_iff _ _).1 (rle_join_left _ _))
      ((i.rle_iff _ _).1 (rle_join_right _ _))

/-- `g` preserves `0`. -/
theorem g_bot : i.g 𝟎 = 𝟎 := by
  obtain ⟨w, hw⟩ := i.surj 𝟎
  apply rle_antisymm
  · rw [← hw]; exact (i.rle_iff _ _).1 (zero_rle w)
  · exact zero_rle _

/-- `g x = 0` if and only if `x = 0`. -/
theorem g_eq_bot {x : α} : i.g x = 𝟎 ↔ x = 𝟎 :=
  ⟨fun h ↦ i.inj (h.trans i.g_bot.symm), fun h ↦ h ▸ i.g_bot⟩

/-- `g x` is an atom if and only if `x` is. -/
theorem atom_iff {x : α} : IsLatAtom (i.g x) ↔ IsLatAtom x := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨fun hx ↦ h0 (i.g_eq_bot.2 hx), fun y hy ↦ ?_⟩
    rcases h (i.g y) ((i.rle_iff _ _).1 hy) with h1 | h1
    · exact Or.inl (i.g_eq_bot.1 h1)
    · exact Or.inr (i.inj h1)
  · rintro ⟨h0, h⟩
    refine ⟨fun hx ↦ h0 (i.g_eq_bot.1 hx), fun y hy ↦ ?_⟩
    obtain ⟨w, rfl⟩ := i.surj y
    rcases h w ((i.rle_iff _ _).2 hy) with h1 | h1
    · exact Or.inl (by rw [h1, i.g_bot])
    · exact Or.inr (by rw [h1])

/-- `g` preserves harmonic conjugates, which are built from joins and meets. -/
theorem g_harm (a b r s : α) :
    i.g (harm a b r s) = harm (i.g a) (i.g b) (i.g r) (i.g s) := by
  simp only [harm, cornerE, cornerF, i.g_meet, i.g_join]

/-- Three collinear points correspond to three collinear points. -/
theorem onLine_iff {a b c : α} : OnLine (i.g a) (i.g b) (i.g c) ↔ OnLine a b c := by
  simp only [OnLine, i.atom_iff, i.inj.ne_iff, ← i.g_join, ← i.rle_iff]

/-- Auxiliary points correspond to auxiliary points. -/
theorem auxPoints_iff {a b c r s : α} :
    AuxPoints (i.g a) (i.g b) (i.g c) (i.g r) (i.g s) ↔ AuxPoints a b c r s := by
  simp only [AuxPoints, i.atom_iff, i.inj.ne_iff, ← i.g_join, ← i.rle_iff]

include i in
/-- Axiom (A) is transported back: if `β` is atomistic with the covering law, so is `α`. -/
theorem ac [AC β] : AC α := by
  refine ⟨fun x y hxy ↦ ?_, fun p x z hp hpx hxz hzx ↦ ?_⟩
  · obtain ⟨b, hb, hbx, hby⟩ := AC.atomistic (i.g x) (i.g y) (fun h ↦ hxy ((i.rle_iff _ _).2 h))
    obtain ⟨w, rfl⟩ := i.surj b
    exact ⟨w, i.atom_iff.1 hb, (i.rle_iff _ _).2 hbx, fun h ↦ hby ((i.rle_iff _ _).1 h)⟩
  · have hzx' : i.g z ≼ i.g x ⋎ i.g p := by rw [← i.g_join]; exact (i.rle_iff _ _).1 hzx
    rcases AC.covering (i.g p) (i.g x) (i.g z) (i.atom_iff.2 hp)
        (fun h ↦ hpx ((i.rle_iff _ _).2 h)) ((i.rle_iff _ _).1 hxz) hzx' with h | h
    · exact Or.inl (i.inj h)
    · exact Or.inr (i.inj (by rw [h, i.g_join]))

include i in
/-- Axiom (I) is transported back. -/
theorem thirdAtom [ThirdAtom β] : ThirdAtom α := by
  refine ⟨fun a b ha hb hab ↦ ?_⟩
  obtain ⟨c, hc, hcl, hca, hcb⟩ := ThirdAtom.third (i.g a) (i.g b) (i.atom_iff.2 ha)
    (i.atom_iff.2 hb) (fun h ↦ hab (i.inj h))
  obtain ⟨w, rfl⟩ := i.surj c
  exact ⟨w, i.atom_iff.1 hc, (i.rle_iff _ _).2 (by rw [i.g_join]; exact hcl),
    fun h ↦ hca (by rw [h]), fun h ↦ hcb (by rw [h])⟩

/-- The orthomodular law below `g q` gives the orthomodular law below `q`. -/
theorem oml {q : α} (h : OMLbelow (i.g q)) : OMLbelow q := by
  intro x y hxy hyq
  apply i.inj
  rw [i.g_join, i.g_meet, i.compl]
  exact h _ _ ((i.rle_iff _ _).1 hxy) ((i.rle_iff _ _).1 hyq)

/-- A chosen preimage of an element of `β`. -/
noncomputable def back (y : β) : α := Classical.choose (i.surj y)

/-- `back` is a right inverse of `g`. -/
theorem g_back (y : β) : i.g (i.back y) = y := Classical.choose_spec (i.surj y)

/-- K1, K2 and K3 are transported back: if `β` is a Krein lattice, so is `α`, with the
preimage of `p` as splitting element. -/
noncomputable def krein (K : KreinLatticeK3 β) : KreinLatticeK3 α where
  p := i.back K.p
  K1 := i.inj (by rw [i.g_meet, i.compl, i.g_back, K.K1, i.g_bot])
  K2 := i.oml (by rw [i.g_back]; exact K.K2)
  K2' := i.oml (by rw [i.compl, i.g_back]; exact K.K2')
  soler :=
    { a := fun n ↦ i.back (K.soler.a n)
      c := fun n ↦ i.back (K.soler.c n)
      a_atom := fun n ↦ i.atom_iff.1 (by rw [i.g_back]; exact K.soler.a_atom n)
      a_le := fun n ↦ (i.rle_iff _ _).2 (by rw [i.g_back, i.g_back]; exact K.soler.a_le n)
      orth := fun j k h ↦ (i.rle_iff _ _).2
        (by rw [i.compl, i.g_back, i.g_back]; exact K.soler.orth j k h)
      c_on_line := fun n ↦ i.onLine_iff.1
        (by rw [i.g_back, i.g_back, i.g_back]; exact K.soler.c_on_line n)
      harmonic_conj := fun n r s h ↦ i.inj (by
        have h' := i.auxPoints_iff.2 h
        rw [i.g_back, i.g_back, i.g_back] at h'
        rw [i.g_harm, i.g_back, i.g_back, i.g_meet, i.compl, i.g_join, i.g_back,
          i.g_back, i.g_back]
        exact K.soler.harmonic_conj n _ _ h') }

end LatIso

end KreinLattice
