import KreinLattice.Form.HBridge
import KreinLattice.Lattice.Intersection
import KreinLattice.Coord.ScalarRing
import KreinLattice.Lattice.SpaceOfLattice

/-!
# The polarity of a point system (hypotheses of Holland 3.6)

Holland's Theorem 3.6 (Bull. AMS 32 (1995)) starts from a *polarity* on **all** subspaces of a
vector space `E` over a division ring (Definition 3.2):
1. `E⊥ = 0`;
2. `L ⊆ M → M⊥ ⊆ L⊥`;
3. for `x ≠ 0`, `(Dx)⊥` is a hyperplane and `(Dx)⊥⊥ = Dx`.

The lattice only gives ′ on its own elements (the closed subspaces `flat x`). For a point
system `g` (`HForm.PointSystem`) we extend ′ to all subspaces by
`pol L := g ((⋁ {atoms c with g c ⊆ L})′)` and prove these conditions:

* `hull L`, the least lattice element above the points of `L`, with `hull_g : hull (g x) = x`;
* `pol`, with `pol_g : pol (g x) = g (x′)`;
* `pol_anti`, `pol_pol_span`, `pol_span_isHyperplane`: the conditions of Definition 3.2;
* `hermitian_of_atom`: a non-isotropic atom gives a point not contained in its polar.

For the lattice itself, `Space.UnitPoint.flat_join_atom` shows that a join with an atom is a
sum of subspaces, using the intersection property.
-/

namespace KreinLattice

open RelLattice

universe w

/-- `c ≼ a ⋎ b` implies `c ≼ b ⋎ a`. -/
private theorem rle_join_swap {α : Type w} [RelLattice α] {a b c : α} (h : c ≼ a ⋎ b) : c ≼ b ⋎ a :=
  rle_trans _ _ _ h (join_rle _ _ _ (rle_join_right _ _) (rle_join_left _ _))

namespace HForm

variable {α : Type w} [RelLattice α]
variable {D E : Type*} [DivisionRing D] [AddCommGroup E] [Module D E]

/-- A hyperplane: a proper subspace `M` with `M ⊔ D·v = ⊤` for every `v ∉ M`. -/
def IsHyperplane (M : Submodule D E) : Prop :=
  M ≠ ⊤ ∧ ∀ v : E, v ∉ M → M ⊔ D ∙ v = ⊤

/-! ### Lattice lemmas -/

omit [DivisionRing D] [AddCommGroup E] [Module D E] in
/-- `𝟎′` is the top element. -/
theorem rle_one (y : α) : y ≼ 𝟎′ := by
  have h := R2 _ _ (zero_rle (y′))
  rwa [R1] at h

omit [DivisionRing D] [AddCommGroup E] [Module D E] in
/-- `c′` is a coatom for an atom `c`: if `d ⋠ c′`, then `c′ ⋎ d = 𝟎′`. Indeed
`(c′ ⋎ d)′ ≼ c` is `0` or `c`, and `c` would give `d ≼ c′`. -/
theorem coatom {c d : α} (hc : IsLatAtom c) (hdc : ¬ d ≼ c′) : c′ ⋎ d = 𝟎′ := by
  have hz : (c′ ⋎ d)′ ≼ c := by
    have h := R2 _ _ (rle_join_left (c′) d)
    rwa [R1] at h
  rcases hc.2 _ hz with h0 | hcz
  · rw [← h0, R1]
  · exfalso
    apply hdc
    apply compl_swap
    rw [← hcz]
    exact R2 _ _ (rle_join_right _ _)

namespace PointSystem

variable (G : PointSystem α D E)

/-- The hull of `L`: the least lattice element above all atoms `c` with `g c ≤ L`. -/
noncomputable def hull (L : Submodule D E) : α :=
  Classical.choose (RelLattice.sup_exists (fun c ↦ IsLatAtom c ∧ G.g c ≤ L))

/-- Every atom whose point lies in `L` is below the hull of `L`. -/
theorem hull_ub {L : Submodule D E} {c : α} (hc : IsLatAtom c) (hcL : G.g c ≤ L) :
    c ≼ G.hull L :=
  (Classical.choose_spec (RelLattice.sup_exists (fun c ↦ IsLatAtom c ∧ G.g c ≤ L))).1 c ⟨hc, hcL⟩

/-- The hull of `L` is below every upper bound of the atoms whose point lies in `L`. -/
theorem hull_lub {L : Submodule D E} {y : α} (h : ∀ c, IsLatAtom c → G.g c ≤ L → c ≼ y) :
    G.hull L ≼ y :=
  (Classical.choose_spec (RelLattice.sup_exists (fun c ↦ IsLatAtom c ∧ G.g c ≤ L))).2 y
    fun c ⟨hc, hcL⟩ ↦ h c hc hcL

/-- The hull of `g x` is `x` (by atomisticity). -/
theorem hull_g [AC α] (x : α) : G.hull (G.g x) = x := by
  apply rle_antisymm
  · exact G.hull_lub fun c _ hc ↦ (G.rle_iff c x).2 hc
  · exact rle_of_atoms fun a ha hax ↦ G.hull_ub ha ((G.rle_iff a x).1 hax)

/-- The extended polarity `pol L = g ((hull L)′)`. -/
noncomputable def pol (L : Submodule D E) : Submodule D E := G.g ((G.hull L)′)

/-- On lattice elements `pol` is ′: `pol (g x) = g (x′)`. -/
theorem pol_g [AC α] (x : α) : G.pol (G.g x) = G.g (x′) := by
  rw [pol, G.hull_g]

/-- `g 𝟎 = ⊥`: a point in `g 𝟎` would give an atom below `𝟎`. -/
theorem g_zero : G.g 𝟎 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  by_contra hw0
  obtain ⟨c, hc, e⟩ := G.all w hw0
  have h : G.g c ≤ G.g 𝟎 := by rw [e, Submodule.span_singleton_le_iff_mem]; exact hw
  exact hc.1 (rle_antisymm _ _ ((G.rle_iff c 𝟎).2 h) (zero_rle c))

/-- `g 𝟎′ = ⊤`: every point lies below the top element. -/
theorem g_one : G.g (𝟎′) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  rcases eq_or_ne w 0 with rfl | hw0
  · exact Submodule.zero_mem _
  obtain ⟨c, hc, e⟩ := G.all w hw0
  have h := (G.rle_iff c (𝟎′)).1 (rle_one c)
  rwa [e, Submodule.span_singleton_le_iff_mem] at h

/-- Condition 2 of Definition 3.2: `pol` is order-reversing. -/
theorem pol_anti {L M : Submodule D E} (h : L ≤ M) : G.pol M ≤ G.pol L :=
  (G.rle_iff _ _).1 (R2 _ _ (G.hull_lub fun _ hc hcL ↦ G.hull_ub hc (le_trans hcL h)))

/-- Condition 3 of Definition 3.2, second half: `pol (pol (D·w)) = D·w`. -/
theorem pol_pol_span [AC α] {w : E} (hw : w ≠ 0) : G.pol (G.pol (D ∙ w)) = D ∙ w := by
  obtain ⟨c, _, e⟩ := G.all w hw
  rw [← e, G.pol_g, G.pol_g, R1]

/-- Condition 3 of Definition 3.2, first half: `pol (D·w)` is a hyperplane. Uses that a join
with an atom is a sum (`hjoin`; for the lattice itself `Space.UnitPoint.flat_join_atom`). -/
theorem pol_span_isHyperplane [AC α]
    (hjoin : ∀ x d : α, IsLatAtom d → G.g (x ⋎ d) = G.g x ⊔ G.g d)
    {w : E} (hw : w ≠ 0) : IsHyperplane (G.pol (D ∙ w)) := by
  obtain ⟨c, hc, e⟩ := G.all w hw
  rw [← e, G.pol_g]
  constructor
  · -- `g (c′) ≠ ⊤`: otherwise `c′ = 𝟎′`, so `c = 𝟎`
    intro h
    rw [← G.g_one] at h
    have h1 : 𝟎′ ≼ c′ := (G.rle_iff _ _).2 h.ge
    have h2 := R2 _ _ h1
    rw [R1, R1] at h2
    exact hc.1 (rle_antisymm _ _ h2 (zero_rle c))
  · -- for `v ∉ g (c′)`: `D·v = g d` with `d ⋠ c′`, and `c′ ⋎ d = 𝟎′`
    intro v hv
    have hv0 : v ≠ 0 := by rintro rfl; exact hv (Submodule.zero_mem _)
    obtain ⟨d, hd, ed⟩ := G.all v hv0
    have hdc : ¬ d ≼ c′ := by
      intro h
      apply hv
      have h1 := (G.rle_iff d (c′)).1 h
      rwa [ed, Submodule.span_singleton_le_iff_mem] at h1
    rw [← ed, ← hjoin _ _ hd, coatom hc hdc, G.g_one]

/-- Case (H) of Holland 3.6: a non-isotropic atom `a` (`a ⋠ a′`) gives a point `D·w` not
contained in its own polar. -/
theorem hermitian_of_atom [AC α] {a : α} (ha : IsLatAtom a) (hna : ¬ a ≼ a′) :
    ∃ w : E, w ≠ 0 ∧ ¬ D ∙ w ≤ G.pol (D ∙ w) := by
  -- `g a ≠ ⊥`, so it contains some `w ≠ 0`, and `D·w = g a`
  have hne : G.g a ≠ ⊥ := by
    intro h0
    rw [← G.g_zero] at h0
    exact ha.1 (rle_antisymm _ _ ((G.rle_iff _ _).2 h0.le) (zero_rle a))
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨c, hc, e⟩ := G.all w hw0
  have hca : c = a := atom_le_atom ha hc ((G.rle_iff c a).2 (by
    rw [e, Submodule.span_singleton_le_iff_mem]; exact hw))
  refine ⟨w, hw0, fun h ↦ hna ?_⟩
  rw [← e, hca, G.pol_g] at h
  exact (G.rle_iff a (a′)).2 h

end PointSystem

end HForm

/-! ### Joins with an atom in the lattice itself -/

namespace Space

variable {α : Type w} [RelLattice α] {V : Space α}

namespace UnitPoint

variable [AC α] [ThirdAtom α] [DimThree α]

/-- A join with an atom is a sum: `flat (x ⋎ d) = flat x ⊔ flat d`. For a point `e ≼ x ⋎ d`
with `e ⋠ x` and `e ≠ d`, the line `e ⋎ d` meets `x` in an atom `f` (intersection
property), and `e` lies on the line `f ⋎ d`, so `point e ≤ point f ⊔ point d`. -/
theorem flat_join_atom (U : V.UnitPoint) (x : α) {d : α} (hd : IsLatAtom d) :
    U.flat (x ⋎ d) = U.flat x ⊔ U.flat d := by
  apply le_antisymm _ (sup_le ((U.flat_le_iff _ _).2 (rle_join_left x d))
    ((U.flat_le_iff _ _).2 (rle_join_right x d)))
  by_cases hdx : d ≼ x
  · rw [rle_antisymm _ _ (join_rle _ _ _ (rle_refl x) hdx) (rle_join_left x d)]
    exact le_sup_left
  intro w hw
  rcases hw with rfl | ⟨e, he, hex, ee⟩
  · exact Submodule.zero_mem _
  have hwe : w ∈ U.point e := by rw [ee]; exact Submodule.mem_span_singleton_self w
  by_cases hex' : e ≼ x
  · exact Submodule.mem_sup_left (((U.point_le_flat he).2 hex') hwe)
  by_cases hed : e = d
  · subst hed
    exact Submodule.mem_sup_right (by rw [U.flat_atom he]; exact hwe)
  -- otherwise the line `e ⋎ d` meets `x` in an atom `f`
  have hs := intersection he hd hed (rle_join_swap hex)
  obtain ⟨f, hf, hfs⟩ := atom_le hs
  have hfx : f ≼ x := rle_trans _ _ _ hfs (meet_rle_right _ _)
  have hfed : f ≼ e ⋎ d := rle_trans _ _ _ hfs (meet_rle_left _ _)
  have hfd : f ≠ d := by rintro rfl; exact hdx hfx
  -- `e` lies on the line `f ⋎ d`
  have hline : f ⋎ d = d ⋎ e := line_swap hf hd he hfd (rle_join_swap hfed)
  have hef : e ≼ f ⋎ d := by rw [hline]; exact rle_join_right d e
  have hpt := (U.point_line hf hd he hfd).2 hef
  have hpf : U.point f ≤ U.flat x := (U.point_le_flat hf).2 hfx
  rw [← U.flat_atom hd] at hpt
  exact sup_le_sup_right hpf _ (hpt hwe)

end UnitPoint

end Space

end KreinLattice
