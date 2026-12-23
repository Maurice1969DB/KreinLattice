import KreinLattice.Main.Isomorphism
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Orthogonal families of atoms

When are two splitting elements `p` and `q` related by a lattice automorphism `g` with
`g p = q`? (Section 6 of the paper.) In terms of vectors: when are two fundamental
symmetries equivalent? The answer is given by the *dimension* `κ(x)` of an element: the size
of a maximal family of mutually orthogonal atoms below `x`. In a Hilbert space this is the
Hilbert dimension.

This file contains the purely lattice-theoretic part:

* `OrthFam p S`, `MaxOrthFam p S`: (maximal) orthogonal families of atoms below `p`;
* `max_contains`, `max_exists`: every orthogonal family extends to a maximal one (Zorn);
* `LatIso.max_image`: an isomorphism maps maximal families to maximal families;
* `connected_dim`: if `g p = q`, then `p, q` and `p′, q′` have maximal families of equal size.
-/

universe u v

namespace KreinLattice

open RelLattice Cardinal

section Family

variable {α : Type u} [RelLattice α]

/-- An orthogonal family of atoms below `p`: every member is an atom below `p`, and distinct
members `a, b` satisfy `a ≼ b′`. -/
def OrthFam (p : α) (S : Set α) : Prop :=
  (∀ a ∈ S, IsLatAtom a ∧ a ≼ p) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a ≼ b′

/-- A maximal orthogonal family of atoms below `p`: no orthogonal family below `p` strictly
contains it. -/
def MaxOrthFam (p : α) (S : Set α) : Prop :=
  OrthFam p S ∧ ∀ T, OrthFam p T → S ⊆ T → T = S

/-- Every orthogonal family below `p` is contained in a maximal one (Zorn's lemma: the union
of a chain of orthogonal families is orthogonal). -/
theorem max_contains {p : α} {S₀ : Set α} (h₀ : OrthFam p S₀) :
    ∃ S, S₀ ⊆ S ∧ MaxOrthFam p S := by
  obtain ⟨m, hm0, hm⟩ := zorn_subset_nonempty {S : Set α | OrthFam p S} (by
    intro c hc hchain _
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rintro a ⟨s, hs, has⟩
      exact (hc hs).1 a has
    · -- two members of the union lie in a common family of the chain
      rintro a ⟨s, hs, has⟩ b ⟨t, ht, hbt⟩ hab
      rcases hchain.total hs ht with hst | hts
      · exact (hc ht).2 a (hst has) b hbt hab
      · exact (hc hs).2 a has b (hts hbt) hab) S₀ h₀
  exact ⟨m, hm0, hm.1, fun T hT hmT ↦ (hm.2 hT hmT).antisymm hmT⟩

/-- Every element has a maximal orthogonal family of atoms below it. -/
theorem max_exists (p : α) : ∃ S, MaxOrthFam p S :=
  have h : OrthFam p ∅ := ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  (max_contains h).imp fun _ ↦ And.right

end Family

namespace LatIso

variable {α : Type u} {β : Type v} [RelLattice α] [RelLattice β] (i : LatIso α β)

/-- An isomorphism maps an orthogonal family below `p` to one below `g p`. -/
theorem fam_image {p : α} {S : Set α} (h : OrthFam p S) : OrthFam (i.g p) (i.g '' S) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨i.atom_iff.2 (h.1 a ha).1, (i.rle_iff _ _).1 (h.1 a ha).2⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [← i.compl]
    exact (i.rle_iff _ _).1 (h.2 a ha b hb fun e ↦ hab (e ▸ rfl))

/-- The preimage `{a | g a ∈ T}` of an orthogonal family `T` below `g p` is an orthogonal
family below `p`. -/
theorem fam_back {p : α} {T : Set β} (h : OrthFam (i.g p) T) :
    OrthFam p {a | i.g a ∈ T} := by
  refine ⟨fun a ha ↦ ⟨i.atom_iff.1 (h.1 _ ha).1, (i.rle_iff _ _).2 (h.1 _ ha).2⟩, ?_⟩
  intro a ha b hb hab
  have := h.2 _ ha _ hb (fun e ↦ hab (i.inj e))
  rw [← i.compl] at this
  exact (i.rle_iff _ _).2 this

/-- An isomorphism maps a maximal family below `p` to a maximal family below `g p`: if
`T ⊇ g S` is orthogonal, its preimage contains `S`, hence equals `S`, so `T = g S`. -/
theorem max_image {p : α} {S : Set α} (h : MaxOrthFam p S) :
    MaxOrthFam (i.g p) (i.g '' S) := by
  refine ⟨i.fam_image h.1, fun T hT hST ↦ ?_⟩
  have hback : {a | i.g a ∈ T} = S :=
    h.2 _ (i.fam_back hT) (fun a ha ↦ hST ⟨a, ha, rfl⟩)
  refine Set.Subset.antisymm (fun t ht ↦ ?_) hST
  obtain ⟨a, rfl⟩ := i.surj t
  exact ⟨a, hback ▸ ht, rfl⟩

/-- The image of a set has the same cardinality, since `g` is injective. -/
theorem max_image_card {α β : Type u} [RelLattice α] [RelLattice β] (i : LatIso α β)
    (S : Set α) : #(i.g '' S) = #S :=
  mk_image_eq i.inj

end LatIso

/-- **Related elements have equal dimensions.** If `g p = q` for an automorphism `g`, then
`p` and `q` have maximal orthogonal families of equal size, and so do `p′` and `q′` (since
`g p′ = (g p)′ = q′`). This is the direction "⇒" of `HForm.connected_iff`; it uses only the
lattice. -/
theorem connected_dim {α : Type u} [RelLattice α] (i : LatIso α α) {p q : α}
    (hpq : i.g p = q) :
    (∃ S T, MaxOrthFam p S ∧ MaxOrthFam q T ∧ #S = #T) ∧
    (∃ S T, MaxOrthFam p′ S ∧ MaxOrthFam q′ T ∧ #S = #T) := by
  obtain ⟨S, hS⟩ := max_exists p
  obtain ⟨S', hS'⟩ := max_exists p′
  have h' := i.max_image hS'
  rw [i.compl, hpq] at h'
  exact ⟨⟨S, i.g '' S, hS, hpq ▸ i.max_image hS, (i.max_image_card S).symm⟩,
    ⟨S', i.g '' S', hS', h', (i.max_image_card S').symm⟩⟩

end KreinLattice
