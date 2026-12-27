import KreinLattice.Lattice.ProjGeom

/-!
# The covering law from a weaker axiom

In the main theorem, axiom (A) asks that the lattice is atomistic and satisfies the covering
law. This file shows that, in the presence of (I), (K1) and (K2), the covering law may be
replaced by a weaker condition on lines only:

* `LineMeet`: for every atom `a` and every two distinct atoms `b, c`, some atom below the line
  `b ⋎ c` is orthogonal to `a` ("every line meets every hyperplane `a′`").

The covering law implies `LineMeet` (`lineMeet_of_ac`), and conversely an atomistic lattice with
`LineMeet`, (I), (K1) and (K2) satisfies the covering law (`ac_of_lineMeet`). Section 8 of the paper states this without proof.

## Outline of the proof

Write `P = p` and `Q = p′`; both are ordinary (`Split P Q`). An atom below neither is *mixed*.

1. `line_mate_unique`, `line_lin`: on a line below `P`, each atom has exactly one orthogonal
   atom, and two atoms of the line span it.
2. `shadow`: an atom `x` not below `Q` has a *shadow* `u ≤ P`, an atom with
   `x′ ⋏ P = u′ ⋏ P`.
3. `on_fiber`: a mixed atom lies on the line through its two shadows. This is the
   lattice form of `K = P ⊕ P′`, proved without coordinates.
4. `fiber_line`: two atoms of a line `u ⋎ v` (`u ≤ P`, `v ≤ Q`) span it.
5. `lin_of_shadows`: two atoms not below `P` with distinct shadows in `Q` span their line.
6. `lin`: every line is spanned by any two of its atoms; `ac_of_lineMeet`: the covering law.
-/

namespace KreinLattice

open RelLattice

universe v

variable {α : Type v} [RelLattice α]

/-- Atomistic: if `x ≰ y`, some atom lies below `x` but not below `y` (first half of (A)). -/
def Atomistic (α : Type v) [RelLattice α] : Prop :=
  ∀ x y : α, ¬ x ≼ y → ∃ b, IsLatAtom b ∧ b ≼ x ∧ ¬ b ≼ y

/-- Every line meets every hyperplane `a′`: for an atom `a` and distinct atoms `b, c`, some atom
below `b ⋎ c` is orthogonal to `a`. -/
def LineMeet (α : Type v) [RelLattice α] : Prop :=
  ∀ a b c : α, IsLatAtom a → IsLatAtom b → IsLatAtom c → b ≠ c →
    ∃ t, IsLatAtom t ∧ t ≼ b ⋎ c ∧ t ≼ a′

/-! ### Small lattice facts -/

/-- Transitivity with implicit arguments. -/
theorem rle_tr {a b c : α} (h1 : a ≼ b) (h2 : b ≼ c) : a ≼ c := rle_trans _ _ _ h1 h2

/-- An atom below an atom equals it. -/
theorem atom_eq {a b : α} (ha : IsLatAtom a) (hb : IsLatAtom b) (h : a ≼ b) : a = b := by
  rcases hb.2 a h with h0 | h1
  · exact absurd h0 ha.1
  · exact h1

/-- `x ⋎ 0 = x`. -/
theorem join_bot (x : α) : x ⋎ 𝟎 = x :=
  rle_antisymm _ _ (join_rle _ _ _ (rle_refl x) (zero_rle x)) (rle_join_left x 𝟎)

/-- In an atomistic lattice, `x ≤ y` as soon as every atom below `x` is below `y`. -/
theorem le_of_atoms (hat : Atomistic α) {x y : α}
    (h : ∀ t, IsLatAtom t → t ≼ x → t ≼ y) : x ≼ y :=
  Classical.byContradiction fun hn =>
    let ⟨b, hb, hbx, hby⟩ := hat x y hn
    hby (h b hb hbx)

/-- If `d` is orthogonal to `b` and to `c`, then `b ⋎ c ≤ d′`. -/
theorem orth_join {b c d : α} (hb : d ≼ b′) (hc : d ≼ c′) : b ⋎ c ≼ d′ :=
  join_rle _ _ _ (orth_symm hb) (orth_symm hc)

/-- If `X ≤ b′` and `X ≤ c′`, then `X ≤ (b ⋎ c)′`. -/
theorem le_compl_join {X b c : α} (hb : X ≼ b′) (hc : X ≼ c′) : X ≼ (b ⋎ c)′ := by
  rw [compl_join]; exact rle_meet _ _ _ hb hc

/-- If `w ≤ L` and `X ≤ L′`, then `X ≤ w′`. -/
theorem perp_of_le {w L X : α} (hw : w ≼ L) (hX : X ≼ L′) : X ≼ w′ :=
  rle_tr hX (R2 _ _ hw)

/-- Lemma 2.3(1) without the covering law: no isotropic atom lies below an ordinary element. -/
theorem ord_no_iso {q a : α} (hq : Ordinary q) (ha : IsLatAtom a) (haq : a ≼ q) :
    ¬ a ≼ a′ := by
  intro hiso
  -- the orthomodular law for `a ≤ q` gives `q = a ⋎ (q ⋏ a′) ≤ a′`
  have h1 : a ⋎ (q ⋏ a′) ≼ a′ := join_rle _ _ _ hiso (meet_rle_right _ _)
  rw [hq.2 a q haq (rle_refl q)] at h1
  have h2 : a ≼ q ⋏ q′ := rle_meet _ _ _ haq (orth_symm h1)
  rw [hq.1] at h2
  exact ha.1 (is_zero h2)

/-- Lemma 2.3(3) of the paper: below an ordinary `q`, `(x′ ⋏ q)′ ⋏ q = x`. -/
theorem sharp_sharp (hat : Atomistic α) {q x : α} (hq : Ordinary q) (hx : x ≼ q) :
    (x′ ⋏ q)′ ⋏ q = x := by
  have hxy : x ≼ (x′ ⋏ q)′ ⋏ q := rle_meet _ _ _ (orth_symm (meet_rle_left _ _)) hx
  have hom := hq.2 x ((x′ ⋏ q)′ ⋏ q) hxy (meet_rle_right _ _)
  -- the second summand is `0`: an atom below it would be isotropic
  have hz : ((x′ ⋏ q)′ ⋏ q) ⋏ x′ = 𝟎 := by
    apply is_zero
    apply le_of_atoms hat
    intro t ht htz
    have ht1 : t ≼ (x′ ⋏ q)′ := rle_tr htz (rle_tr (meet_rle_left _ _) (meet_rle_left _ _))
    have ht2 : t ≼ q := rle_tr htz (rle_tr (meet_rle_left _ _) (meet_rle_right _ _))
    have ht3 : t ≼ x′ ⋏ q := rle_meet _ _ _ (rle_tr htz (meet_rle_right _ _)) ht2
    exact absurd (rle_tr ht3 (orth_symm ht1)) (ord_no_iso hq ht ht2)
  rw [hz, join_bot] at hom
  exact hom.symm

/-- If `S, t ≤ q` with `q` ordinary and `S′ ⋏ q ≤ t′`, then `t ≤ S`. -/
theorem below_of_sees (hat : Atomistic α) {q S t : α} (hq : Ordinary q) (hS : S ≼ q)
    (ht : t ≼ q) (h : S′ ⋏ q ≼ t′) : t ≼ S := by
  have h1 : t ≼ (S′ ⋏ q)′ ⋏ q := rle_meet _ _ _ (orth_symm h) ht
  rwa [sharp_sharp hat hq hS] at h1

/-! ### Lines below an ordinary element -/

/-- On a line `b ⋎ c` below an ordinary `P`, at most one atom is orthogonal to `c`: two such
atoms would span a line containing an isotropic atom. -/
theorem line_mate_unique (hSn : LineMeet α) {P b c g e : α} (hP : Ordinary P)
    (hb : IsLatAtom b) (hbP : b ≼ P) (hcP : c ≼ P) (hg : IsLatAtom g) (he : IsLatAtom e)
    (hgl : g ≼ b ⋎ c) (hel : e ≼ b ⋎ c) (hgc : g ≼ c′) (hec : e ≼ c′) : g = e :=
  Classical.byContradiction fun hne => by
    obtain ⟨f, hf, hfl, hfb⟩ := hSn b g e hb hg he hne
    have hfbc : f ≼ b ⋎ c := rle_tr hfl (join_rle _ _ _ hgl hel)
    have hfc : f ≼ c′ := rle_tr hfl (join_rle _ _ _ hgc hec)
    exact ord_no_iso hP hf (rle_tr hfbc (join_rle _ _ _ hbP hcP))
      (rle_tr hfbc (orth_join hfb hfc))

/-- On a line `b ⋎ c` below an ordinary `P` (`b ≠ c`), some atom is orthogonal to `c`. -/
theorem line_mate_exists (hat : Atomistic α) {P b c : α} (hP : Ordinary P)
    (hb : IsLatAtom b) (hc : IsLatAtom c) (hbP : b ≼ P) (hcP : c ≼ P) (hbc : b ≠ c) :
    ∃ g, IsLatAtom g ∧ g ≼ b ⋎ c ∧ g ≼ c′ := by
  have hom := hP.2 c (b ⋎ c) (rle_join_right b c) (join_rle _ _ _ hbP hcP)
  have hn : ¬ (b ⋎ c) ⋏ c′ ≼ 𝟎 := by
    intro h0
    rw [is_zero h0, join_bot] at hom
    exact hbc (atom_eq hb hc (hom ▸ rle_join_left b c))
  obtain ⟨g, hg, hgm, -⟩ := hat _ _ hn
  exact ⟨g, hg, rle_tr hgm (meet_rle_left _ _), rle_tr hgm (meet_rle_right _ _)⟩

/-- **Lines below an ordinary element are thin:** if `p ≠ c` is an atom of `b ⋎ c ≤ P`, then
`b ≤ p ⋎ c`. -/
theorem line_lin (hat : Atomistic α) (hSn : LineMeet α) {P b c p : α} (hP : Ordinary P)
    (hb : IsLatAtom b) (hc : IsLatAtom c) (hp : IsLatAtom p) (hbP : b ≼ P) (hcP : c ≼ P)
    (hpl : p ≼ b ⋎ c) (hpc : p ≠ c) : b ≼ p ⋎ c := by
  by_cases hbc : b = c
  · rw [hbc]; exact rle_join_right p c
  have hpP : p ≼ P := rle_tr hpl (join_rle _ _ _ hbP hcP)
  -- the mate of `c` on `p ⋎ c` is also the mate of `c` on `b ⋎ c`
  obtain ⟨g, hg, hgl, hgc⟩ := line_mate_exists hat hP hp hc hpP hcP hpc
  have hgl' : g ≼ b ⋎ c := rle_tr hgl (join_rle _ _ _ hpl (rle_join_right b c))
  have hmeet : (b ⋎ c) ⋏ c′ ≼ g := by
    apply le_of_atoms hat
    intro t ht htm
    have := line_mate_unique hSn hP hb hbP hcP ht hg (rle_tr htm (meet_rle_left _ _)) hgl'
      (rle_tr htm (meet_rle_right _ _)) hgc
    rw [this]; exact rle_refl g
  have h1 : c ⋎ ((b ⋎ c) ⋏ c′) ≼ p ⋎ c :=
    join_rle _ _ _ (rle_join_right p c) (rle_tr hmeet hgl)
  rw [hP.2 c (b ⋎ c) (rle_join_right b c) (join_rle _ _ _ hbP hcP)] at h1
  exact rle_tr (rle_join_left b c) h1

/-- Two atoms below an ordinary `P` have a common non-orthogonal atom below `P`. -/
theorem exists_nonperp (hSn : LineMeet α) [ThirdAtom α] {P s u : α} (hP : Ordinary P)
    (hs : IsLatAtom s) (hu : IsLatAtom u) (hsP : s ≼ P) (huP : u ≼ P) :
    ∃ s', IsLatAtom s' ∧ s' ≼ P ∧ ¬ s' ≼ s′ ∧ ¬ s' ≼ u′ := by
  by_cases hsu : s ≼ u′
  · -- `s ⊥ u`: a third atom of the line `s ⋎ u` is orthogonal to neither
    have hne : s ≠ u := fun e => ord_no_iso hP hs hsP (by rw [← e] at hsu; exact hsu)
    obtain ⟨s', hs', hs'l, hs's, hs'u⟩ := ThirdAtom.third s u hs hu hne
    refine ⟨s', hs', rle_tr hs'l (join_rle _ _ _ hsP huP), fun hp => hs'u ?_, fun hp => hs's ?_⟩
    · exact line_mate_unique hSn hP hu huP hsP hs' hu (by rw [join_comm' u s]; exact hs'l)
        (rle_join_left u s) hp (orth_symm hsu)
    · exact line_mate_unique hSn hP hs hsP huP hs' hs hs'l (rle_join_left s u) hp hsu
  · exact ⟨s, hs, hsP, ord_no_iso hP hs hsP, hsu⟩

/-- On a line `c ⋎ d` below an ordinary `P`, some atom other than `c` is not orthogonal to
`c`. -/
theorem exists_second (hSn : LineMeet α) [ThirdAtom α] {P c d : α} (hP : Ordinary P)
    (hc : IsLatAtom c) (hd : IsLatAtom d) (hcP : c ≼ P) (hdP : d ≼ P) (hcd : c ≠ d) :
    ∃ e, IsLatAtom e ∧ e ≼ c ⋎ d ∧ e ≠ c ∧ ¬ e ≼ c′ := by
  by_cases hdc : d ≼ c′
  · obtain ⟨e, he, hel, hec, hed⟩ := ThirdAtom.third c d hc hd hcd
    refine ⟨e, he, hel, hec, fun hp => hed ?_⟩
    exact line_mate_unique hSn hP hd hdP hcP he hd (by rw [join_comm' d c]; exact hel)
      (rle_join_left d c) hp hdc
  · exact ⟨d, hd, rle_join_right c d, Ne.symm hcd, hdc⟩

/-! ### The two ordinary parts and shadows -/

/-- `P` and `Q = P′` are both ordinary. For a Krein lattice, `P = p` and `Q = p′`. -/
structure Split (P Q : α) : Prop where
  ordP : Ordinary P
  ordQ : Ordinary Q
  hQ : Q = P′

namespace Split

variable {P Q : α}

/-- The roles of `P` and `Q` can be exchanged. -/
theorem symm (h : Split P Q) : Split Q P := ⟨h.ordQ, h.ordP, by rw [h.hQ, R1]⟩

/-- Everything below `P` is orthogonal to `Q`. -/
theorem perp (h : Split P Q) {a : α} (ha : a ≼ P) : Q ≼ a′ := by
  rw [h.hQ]; exact R2 _ _ ha

/-- No atom lies below both `P` and `Q`. -/
theorem disj (h : Split P Q) {a : α} (ha : IsLatAtom a) (haP : a ≼ P) : ¬ a ≼ Q := by
  intro haQ
  rw [h.hQ] at haQ
  have h1 : a ≼ P ⋏ P′ := rle_meet _ _ _ haP haQ
  rw [h.ordP.1] at h1
  exact ha.1 (is_zero h1)

end Split

/-- If `x` and `u` see the same part of `P` and `d ≤ P` is orthogonal to `x`, then `d` is
orthogonal to `u`. -/
theorem sees_mp {P x u d : α} (h : x′ ⋏ P = u′ ⋏ P) (hd : d ≼ P) (hdx : d ≼ x′) : d ≼ u′ := by
  have h1 : d ≼ x′ ⋏ P := rle_meet _ _ _ hdx hd
  rw [h] at h1
  exact rle_tr h1 (meet_rle_left _ _)

/-- The converse direction of `sees_mp`. -/
theorem sees_mpr {P x u d : α} (h : x′ ⋏ P = u′ ⋏ P) (hd : d ≼ P) (hdu : d ≼ u′) : d ≼ x′ :=
  sees_mp h.symm hd hdu

/-- If `x′ ⋏ P = u′ ⋏ P`, then `u′ ⋏ P ≤ x′`. -/
theorem sees_le {P x u : α} (h : x′ ⋏ P = u′ ⋏ P) : u′ ⋏ P ≼ x′ := by
  rw [← h]; exact meet_rle_left _ _

/-- An atom `u ≤ P` is not orthogonal to an element that sees it. -/
theorem sees_not_perp {P x u : α} (hP : Ordinary P) (hu : IsLatAtom u) (huP : u ≼ P)
    (h : x′ ⋏ P = u′ ⋏ P) : ¬ u ≼ x′ :=
  fun hux => ord_no_iso hP hu huP (sees_mp h huP hux)

/-- **Shadows.** An atom `x` not below `Q` has a shadow in `P`: an atom `u ≤ P` such that the
elements of `P` orthogonal to `x` are those orthogonal to `u`. -/
theorem shadow (hat : Atomistic α) (hSn : LineMeet α) {P Q x : α} (h : Split P Q)
    (hx : IsLatAtom x) (hxQ : ¬ x ≼ Q) :
    ∃ u, IsLatAtom u ∧ u ≼ P ∧ x′ ⋏ P = u′ ⋏ P := by
  have hom := h.ordP.2 (x′ ⋏ P) P (meet_rle_right _ _) (rle_refl P)
  -- `P ⋏ (x′ ⋏ P)′ ≠ 0`, since otherwise `P ≤ x′`
  have hn : ¬ P ⋏ (x′ ⋏ P)′ ≼ 𝟎 := by
    intro h0
    rw [is_zero h0, join_bot] at hom
    have h2 : x′ ⋏ P ≼ x′ := meet_rle_left _ _
    rw [hom] at h2
    apply hxQ
    rw [h.hQ]
    exact orth_symm h2
  obtain ⟨u, hu, hum, -⟩ := hat _ _ hn
  have huP : u ≼ P := rle_tr hum (meet_rle_left _ _)
  have huA : x′ ⋏ P ≼ u′ := orth_symm (rle_tr hum (meet_rle_right _ _))
  refine ⟨u, hu, huP, rle_antisymm _ _ (rle_meet _ _ _ huA (meet_rle_right _ _)) ?_⟩
  -- an atom `t ≤ P` orthogonal to `u` is orthogonal to `x`
  apply le_of_atoms hat
  intro t ht htm
  have htu : t ≼ u′ := rle_tr htm (meet_rle_left _ _)
  have htP : t ≼ P := rle_tr htm (meet_rle_right _ _)
  refine rle_meet _ _ _ ?_ htP
  apply Classical.byContradiction
  intro htx
  have hne : t ≠ u := fun e => ord_no_iso h.ordP hu huP (by rw [e] at htu; exact htu)
  -- the atom of `t ⋎ u` orthogonal to `x` is orthogonal to `u`, hence equals `t`
  obtain ⟨f, hf, hfl, hfx⟩ := hSn x t u hx ht hu hne
  have hfP : f ≼ P := rle_tr hfl (join_rle _ _ _ htP huP)
  have hfu : f ≼ u′ := rle_tr (rle_meet _ _ _ hfx hfP) huA
  have e := line_mate_unique hSn h.ordP ht htP huP hf ht hfl (rle_join_left t u) hfu htu
  exact htx (by rw [← e]; exact hfx)

/-- If `t` sees the atom `u ≤ P` and `S′ ⋏ P ≤ t′` for some `S ≤ P`, then `u ≤ S`. -/
theorem shadow_le (hat : Atomistic α) {P S t u : α} (hP : Ordinary P) (hS : S ≼ P)
    (huP : u ≼ P) (htu : t′ ⋏ P = u′ ⋏ P) (h : S′ ⋏ P ≼ t′) : u ≼ S := by
  have h1 : S′ ⋏ P ≼ t′ ⋏ P := rle_meet _ _ _ h (meet_rle_right _ _)
  rw [htu] at h1
  exact below_of_sees hat hP hS huP (rle_tr h1 (meet_rle_left _ _))

/-- If `t` sees the atom `u ≤ P` and `u₀′ ⋏ P ≤ t′` for an atom `u₀ ≤ P`, then `u = u₀`. -/
theorem shadow_eq (hat : Atomistic α) {P t u u₀ : α} (hP : Ordinary P) (hu : IsLatAtom u)
    (hu₀ : IsLatAtom u₀) (hu₀P : u₀ ≼ P) (huP : u ≼ P) (htu : t′ ⋏ P = u′ ⋏ P)
    (h : u₀′ ⋏ P ≼ t′) : u = u₀ :=
  atom_eq hu hu₀ (shadow_le hat hP hu₀P huP htu h)

/-- An atom `w` orthogonal to `u′ ⋏ P` and to `v′ ⋏ Q` is `u`, or `v`, or a mixed atom with
shadows `u` and `v`. -/
theorem classify (hat : Atomistic α) (hSn : LineMeet α) {P Q u v w : α} (h : Split P Q)
    (hu : IsLatAtom u) (huP : u ≼ P) (hv : IsLatAtom v) (hvQ : v ≼ Q) (hw : IsLatAtom w)
    (h1 : u′ ⋏ P ≼ w′) (h2 : v′ ⋏ Q ≼ w′) :
    w = u ∨ w = v ∨ (¬ w ≼ P ∧ ¬ w ≼ Q ∧ w′ ⋏ P = u′ ⋏ P ∧ w′ ⋏ Q = v′ ⋏ Q) := by
  by_cases hwP : w ≼ P
  · exact Or.inl (atom_eq hw hu (below_of_sees hat h.ordP huP hwP h1))
  by_cases hwQ : w ≼ Q
  · exact Or.inr (Or.inl (atom_eq hw hv (below_of_sees hat h.ordQ hvQ hwQ h2)))
  obtain ⟨u₁, hu₁, hu₁P, e1⟩ := shadow hat hSn h hw hwQ
  obtain ⟨v₁, hv₁, hv₁Q, e2⟩ := shadow hat hSn h.symm hw hwP
  rw [shadow_eq hat h.ordP hu₁ hu huP hu₁P e1 h1] at e1
  rw [shadow_eq hat h.ordQ hv₁ hv hvQ hv₁Q e2 h2] at e2
  exact Or.inr (Or.inr ⟨hwP, hwQ, e1, e2⟩)

/-- `classify` for an atom of the line `u ⋎ v`. -/
theorem fiber_classify (hat : Atomistic α) (hSn : LineMeet α) {P Q u v w : α} (h : Split P Q)
    (hu : IsLatAtom u) (huP : u ≼ P) (hv : IsLatAtom v) (hvQ : v ≼ Q) (hw : IsLatAtom w)
    (hwl : w ≼ u ⋎ v) :
    w = u ∨ w = v ∨ (¬ w ≼ P ∧ ¬ w ≼ Q ∧ w′ ⋏ P = u′ ⋏ P ∧ w′ ⋏ Q = v′ ⋏ Q) :=
  classify hat hSn h hu huP hv hvQ hw
    (perp_of_le hwl (le_compl_join (meet_rle_left _ _)
      (rle_tr (meet_rle_right _ _) (h.symm.perp hvQ))))
    (perp_of_le hwl (le_compl_join (rle_tr (meet_rle_right _ _) (h.perp huP))
      (meet_rle_left _ _)))

/-- An atom `x` not below `P` with shadows `u ≤ P` and `v ≤ Q`: the shadow `v` lies on the line
`x ⋎ u`, as the atom of that line orthogonal to `u`. -/
theorem shadow_on_line (hat : Atomistic α) (hSn : LineMeet α) {P Q x u v : α} (h : Split P Q)
    (hx : IsLatAtom x) (hxP : ¬ x ≼ P) (hu : IsLatAtom u) (huP : u ≼ P) (hv : IsLatAtom v)
    (hvQ : v ≼ Q) (hxu : x′ ⋏ P = u′ ⋏ P) (hxv : x′ ⋏ Q = v′ ⋏ Q) : v ≼ x ⋎ u := by
  have hne : x ≠ u := fun e => hxP (by rw [e]; exact huP)
  obtain ⟨t, ht, htl, htu⟩ := hSn u x u hu hx hu hne
  have h1 : u′ ⋏ P ≼ t′ := perp_of_le htl (le_compl_join (sees_le hxu) (meet_rle_left _ _))
  have h2 : v′ ⋏ Q ≼ t′ := perp_of_le htl (le_compl_join (sees_le hxv)
    (rle_tr (meet_rle_right _ _) (h.perp huP)))
  rcases classify hat hSn h hu huP hv hvQ ht h1 h2 with e | e | ⟨-, -, e, -⟩
  · exact absurd (by rw [e] at htu; exact htu) (ord_no_iso h.ordP hu huP)
  · rw [← e]; exact htl
  · exact absurd (orth_symm htu) (sees_not_perp h.ordP hu huP e)

/-- If `t ⊥ x`, with `x` not below `Q`, and the shadows in `Q` are orthogonal, then the shadows
in `P` are orthogonal. -/
theorem shadow_perp (hat : Atomistic α) (hSn : LineMeet α) {P Q t x ut vt ux vx : α}
    (h : Split P Q) (hx : IsLatAtom x) (hxQ : ¬ x ≼ Q) (hux : IsLatAtom ux) (huxP : ux ≼ P)
    (hvx : IsLatAtom vx) (hvxQ : vx ≼ Q) (exu : x′ ⋏ P = ux′ ⋏ P) (exv : x′ ⋏ Q = vx′ ⋏ Q)
    (etu : t′ ⋏ P = ut′ ⋏ P) (etv : t′ ⋏ Q = vt′ ⋏ Q) (htx : t ≼ x′) (hv : vt ≼ vx′) :
    ut ≼ ux′ := by
  have h1 : ux ≼ x ⋎ vx := shadow_on_line hat hSn h.symm hx hxQ hvx hvxQ hux huxP exv exu
  have h2 : vx ≼ t′ := sees_mpr etv hvxQ (orth_symm hv)
  have h3 : ux ≼ t′ := rle_tr h1 (join_rle _ _ _ (orth_symm htx) h2)
  exact orth_symm (sees_mp etu huxP h3)

/-! ### A mixed atom lies on the line through its shadows -/

/-- **A mixed atom lies on the line through its shadows.** This is the lattice form of
`K = P ⊕ P′`. -/
theorem on_fiber (hat : Atomistic α) (hSn : LineMeet α) {P Q x u v : α} (h : Split P Q)
    (hx : IsLatAtom x) (hxQ : ¬ x ≼ Q) (hu : IsLatAtom u) (huP : u ≼ P) (hv : IsLatAtom v)
    (hvQ : v ≼ Q) (hxu : x′ ⋏ P = u′ ⋏ P) (hxv : x′ ⋏ Q = v′ ⋏ Q) : x ≼ u ⋎ v :=
  Classical.byContradiction fun hn => by
    -- an atom `z` orthogonal to `u` and `v` but not to `x`
    have hn' : ¬ (u ⋎ v)′ ≼ x′ := fun hle => hn (by have := orth_symm hle; rwa [R1] at this)
    obtain ⟨z, hz, hzl, hzx⟩ := hat _ _ hn'
    have hzu : z ≼ u′ := rle_tr hzl (R2 _ _ (rle_join_left u v))
    have hzv : z ≼ v′ := rle_tr hzl (R2 _ _ (rle_join_right u v))
    have hzP : ¬ z ≼ P := fun hzP => hzx (sees_mpr hxu hzP hzu)
    have hzQ : ¬ z ≼ Q := fun hzQ => hzx (sees_mpr hxv hzQ hzv)
    -- its shadows `a ≤ P` and `b ≤ Q`
    obtain ⟨a, ha, haP, eza⟩ := shadow hat hSn h hz hzQ
    obtain ⟨b, hb, hbQ, ezb⟩ := shadow hat hSn h.symm hz hzP
    have hua : u ≼ a′ := sees_mp eza huP (orth_symm hzu)
    have hvb : v ≼ b′ := sees_mp ezb hvQ (orth_symm hzv)
    have hau : a ≼ u′ := orth_symm hua
    have hna : ¬ a ≼ a′ := ord_no_iso h.ordP ha haP
    have haz : a ≼ z ⋎ b := shadow_on_line hat hSn h.symm hz hzQ hb hbQ ha haP ezb eza
    -- claim: `a ≤ u ⋎ z`
    have hcl : a ≼ u ⋎ z := by
      have huz : u ≠ z := fun e => hzP (by rw [← e]; exact huP)
      obtain ⟨t, ht, htl, htx⟩ := hSn x u z hx hu hz huz
      have K1 : (u ⋎ a)′ ⋏ P ≼ t′ := perp_of_le htl (le_compl_join
        (rle_tr (meet_rle_left _ _) (R2 _ _ (rle_join_left u a)))
        (sees_mpr eza (meet_rle_right _ _)
          (rle_tr (meet_rle_left _ _) (R2 _ _ (rle_join_right u a)))))
      have K2 : b′ ⋏ Q ≼ t′ := perp_of_le htl (le_compl_join
        (rle_tr (meet_rle_right _ _) (h.perp huP)) (sees_le ezb))
      by_cases htP : t ≼ P
      · -- `t ≤ P`: then `t = a`
        have h1 : t ≼ u ⋎ a := below_of_sees hat h.ordP (join_rle _ _ _ huP haP) htP K1
        have h2 : t ≼ u′ := sees_mp hxu htP htx
        have e := line_mate_unique hSn h.ordP ha haP huP ht ha
          (by rw [join_comm' a u]; exact h1) (rle_join_left a u) h2 hau
        rw [← e]; exact htl
      by_cases htQ : t ≼ Q
      · -- `t ≤ Q`: then `t = b`
        have e : t = b := atom_eq ht hb (below_of_sees hat h.ordQ hbQ htQ K2)
        exact rle_tr haz (join_rle _ _ _ (rle_join_right u z) (by rw [← e]; exact htl))
      -- `t` mixed: its shadows are `a` and `b`
      obtain ⟨tu, htu, htuP, etu⟩ := shadow hat hSn h ht htQ
      obtain ⟨tv, htv, htvQ, etv⟩ := shadow hat hSn h.symm ht htP
      have e1 : tv = b := shadow_eq hat h.ordQ htv hb hbQ htvQ etv K2
      have h1 : tu ≼ u ⋎ a := shadow_le hat h.ordP (join_rle _ _ _ huP haP) htuP etu K1
      have h2 : tu ≼ u′ := shadow_perp hat hSn h hx hxQ hu huP hv hvQ hxu hxv etu etv htx
        (by rw [e1]; exact orth_symm hvb)
      have e2 : tu = a := line_mate_unique hSn h.ordP ha haP huP htu ha
        (by rw [join_comm' a u]; exact h1) (rle_join_left a u) h2 hau
      rw [e2] at etu
      rw [e1] at etv
      have htz : z ≠ t := fun e => hzx (by rw [e]; exact htx)
      -- the atom of `z ⋎ t` orthogonal to `a` is `b`
      obtain ⟨s, hs, hsl, hsa⟩ := hSn a z t ha hz ht htz
      have S1 : a′ ⋏ P ≼ s′ := perp_of_le hsl (le_compl_join (sees_le eza) (sees_le etu))
      have S2 : b′ ⋏ Q ≼ s′ := perp_of_le hsl (le_compl_join (sees_le ezb) (sees_le etv))
      have hzt : z ⋎ t ≼ u ⋎ z := join_rle _ _ _ (rle_join_right u z) htl
      rcases classify hat hSn h ha haP hb hbQ hs S1 S2 with e | e | ⟨-, -, e, -⟩
      · exact absurd (by rw [e] at hsa; exact hsa) hna
      · exact rle_tr haz (join_rle _ _ _ (rle_join_right u z)
          (rle_tr (by rw [← e]; exact hsl) hzt))
      · exact absurd (orth_symm hsa) (sees_not_perp h.ordP ha haP e)
    -- an atom `w` of `a ⋎ b` orthogonal to `z` is orthogonal to `u` and `z`, but not to `a`
    have hab : a ≠ b := fun e => h.disj ha haP (by rw [e]; exact hbQ)
    obtain ⟨w, hw, hwl, hwz⟩ := hSn z a b hz ha hb hab
    rcases fiber_classify hat hSn h ha haP hb hbQ hw hwl with e | e | ⟨-, -, e, -⟩
    · exact sees_not_perp h.ordP ha haP eza (by rw [e] at hwz; exact hwz)
    · exact sees_not_perp h.ordQ hb hbQ ezb (by rw [e] at hwz; exact hwz)
    · have hwu : w ≼ u′ := orth_symm (sees_mpr e huP hua)
      exact sees_not_perp h.ordP ha haP e (rle_tr hcl (orth_join hwu hwz))

/-! ### Lines through a point of `P` and a point of `Q` -/

/-- A mixed atom `y` of the line `u ⋎ v` and any other atom `y'` of that line span it. -/
theorem fiber_line_aux (hat : Atomistic α) (hSn : LineMeet α) {P Q u v y y' : α}
    (h : Split P Q) (hu : IsLatAtom u) (huP : u ≼ P) (hv : IsLatAtom v) (hvQ : v ≼ Q)
    (hy : IsLatAtom y) (hy' : IsLatAtom y') (hyl : y ≼ u ⋎ v) (hy'l : y' ≼ u ⋎ v)
    (hne : y ≠ y') (hyQ : ¬ y ≼ Q) (eyu : y′ ⋏ P = u′ ⋏ P) (eyv : y′ ⋏ Q = v′ ⋏ Q) :
    u ⋎ v ≼ y ⋎ y' := by
  -- the atom of `y ⋎ y'` orthogonal to `u` is `v`
  obtain ⟨t, ht, htl, htu⟩ := hSn u y y' hu hy hy' hne
  have htl' : t ≼ u ⋎ v := rle_tr htl (join_rle _ _ _ hyl hy'l)
  have hv' : v ≼ y ⋎ y' := by
    rcases fiber_classify hat hSn h hu huP hv hvQ ht htl' with e | e | ⟨-, -, e, -⟩
    · exact absurd (by rw [e] at htu; exact htu) (ord_no_iso h.ordP hu huP)
    · rw [← e]; exact htl
    · exact absurd (orth_symm htu) (sees_not_perp h.ordP hu huP e)
  have hu' : u ≼ y ⋎ v := shadow_on_line hat hSn h.symm hy hyQ hv hvQ hu huP eyv eyu
  exact join_rle _ _ _ (rle_tr hu' (join_rle _ _ _ (rle_join_left y y') hv')) hv'

/-- **Thin lines.** Two distinct atoms of a line `u ⋎ v` with `u ≤ P`, `v ≤ Q` span it. -/
theorem fiber_line (hat : Atomistic α) (hSn : LineMeet α) {P Q u v y y' : α} (h : Split P Q)
    (hu : IsLatAtom u) (huP : u ≼ P) (hv : IsLatAtom v) (hvQ : v ≼ Q) (hy : IsLatAtom y)
    (hy' : IsLatAtom y') (hyl : y ≼ u ⋎ v) (hy'l : y' ≼ u ⋎ v) (hne : y ≠ y') :
    u ⋎ v ≼ y ⋎ y' := by
  rcases fiber_classify hat hSn h hu huP hv hvQ hy hyl with e | e | ⟨-, hyQ, e1, e2⟩
  · rcases fiber_classify hat hSn h hu huP hv hvQ hy' hy'l with e' | e' | ⟨-, hyQ', e1', e2'⟩
    · exact absurd (e.trans e'.symm) hne
    · rw [e, e']; exact rle_refl _
    · rw [join_comm' y y']
      exact fiber_line_aux hat hSn h hu huP hv hvQ hy' hy hy'l hyl (Ne.symm hne) hyQ' e1' e2'
  · rcases fiber_classify hat hSn h hu huP hv hvQ hy' hy'l with e' | e' | ⟨-, hyQ', e1', e2'⟩
    · rw [e, e', join_comm' v u]; exact rle_refl _
    · exact absurd (e.trans e'.symm) hne
    · rw [join_comm' y y']
      exact fiber_line_aux hat hSn h hu huP hv hvQ hy' hy hy'l hyl (Ne.symm hne) hyQ' e1' e2'
  · exact fiber_line_aux hat hSn h hu huP hv hvQ hy hy' hyl hy'l hne hyQ e1 e2

/-- (Lin) for two atoms of a line `u ⋎ v` with `u ≤ P`, `v ≤ Q`. -/
theorem lin_fiber (hat : Atomistic α) (hSn : LineMeet α) {P Q u v b c p : α} (h : Split P Q)
    (hu : IsLatAtom u) (huP : u ≼ P) (hv : IsLatAtom v) (hvQ : v ≼ Q) (hc : IsLatAtom c)
    (hp : IsLatAtom p) (hbl : b ≼ u ⋎ v) (hcl : c ≼ u ⋎ v) (hpl : p ≼ b ⋎ c) (hpc : p ≠ c) :
    b ≼ p ⋎ c :=
  rle_tr hbl (fiber_line hat hSn h hu huP hv hvQ hp hc
    (rle_tr hpl (join_rle _ _ _ hbl hcl)) hcl hpc)

/-- For an atom `x` not orthogonal to `u ≤ P` or to `v ≤ Q`, some mixed atom with shadows `u`
and `v` is orthogonal to `x`. -/
theorem perp_on_fiber (hat : Atomistic α) (hSn : LineMeet α) {P Q x u v : α} (h : Split P Q)
    (hx : IsLatAtom x) (hu : IsLatAtom u) (huP : u ≼ P) (hv : IsLatAtom v) (hvQ : v ≼ Q)
    (hux : ¬ u ≼ x′) (hvx : ¬ v ≼ x′) :
    ∃ g, IsLatAtom g ∧ g ≼ x′ ∧ ¬ g ≼ P ∧ ¬ g ≼ Q ∧ g′ ⋏ P = u′ ⋏ P ∧ g′ ⋏ Q = v′ ⋏ Q := by
  have hne : u ≠ v := fun e => h.disj hu huP (by rw [e]; exact hvQ)
  obtain ⟨g, hg, hgl, hgx⟩ := hSn x u v hx hu hv hne
  rcases fiber_classify hat hSn h hu huP hv hvQ hg hgl with e | e | ⟨h1, h2, h3, h4⟩
  · exact absurd (by rw [e] at hgx; exact hgx) hux
  · exact absurd (by rw [e] at hgx; exact hgx) hvx
  · exact ⟨g, hg, hgx, h1, h2, h3, h4⟩

/-! ### Lines with two distinct shadows in `Q` -/

/-- Let `x` be an atom with shadows `u ≤ P`, `vx ≤ Q`, and `y` an atom with a different shadow
`vy ≤ Q`. For every atom `s ≤ P` some atom is orthogonal to `x` and `y` but not to `s`. -/
theorem avoid (hat : Atomistic α) (hSn : LineMeet α) [ThirdAtom α] {P Q x y u vx vy s : α}
    (h : Split P Q) (hx : IsLatAtom x) (hy : IsLatAtom y) (hu : IsLatAtom u) (huP : u ≼ P)
    (hvx : IsLatAtom vx) (hvxQ : vx ≼ Q) (hvy : IsLatAtom vy) (hvyQ : vy ≼ Q)
    (exu : x′ ⋏ P = u′ ⋏ P) (exv : x′ ⋏ Q = vx′ ⋏ Q) (eyv : y′ ⋏ Q = vy′ ⋏ Q)
    (hne : vx ≠ vy) (hs : IsLatAtom s) (hsP : s ≼ P) :
    ∃ a, IsLatAtom a ∧ a ≼ x′ ∧ a ≼ y′ ∧ ¬ a ≼ s′ := by
  -- `s'` is orthogonal neither to `s` nor to `u`; `w` is a second atom of `vx ⋎ vy`
  obtain ⟨s', hs', hs'P, hs's, hs'u⟩ := exists_nonperp hSn h.ordP hs hu hsP huP
  obtain ⟨w, hw, hwl, hwne, hwv⟩ := exists_second hSn h.ordQ hvx hvy hvxQ hvyQ hne
  have hwQ : w ≼ Q := rle_tr hwl (join_rle _ _ _ hvxQ hvyQ)
  have n1 : ¬ s' ≼ x′ := fun hp => hs'u (sees_mp exu hs'P hp)
  have n2 : ¬ vx ≼ x′ := sees_not_perp h.ordQ hvx hvxQ exv
  have n3 : ¬ w ≼ x′ := fun hp => hwv (sees_mp exv hwQ hp)
  -- two atoms orthogonal to `x`, with shadows `(s', vx)` and `(s', w)`
  obtain ⟨g, hg, hgx, -, -, egP, egQ⟩ := perp_on_fiber hat hSn h hx hs' hs'P hvx hvxQ n1 n2
  obtain ⟨e, he, hex, -, -, eeP, eeQ⟩ := perp_on_fiber hat hSn h hx hs' hs'P hw hwQ n1 n3
  have hge : g ≠ e := fun eq => hwne (by
    have e1 : vx′ ⋏ Q = w′ ⋏ Q := by rw [← egQ, ← eeQ, eq]
    exact shadow_eq hat h.ordQ hw hvx hvxQ hwQ rfl (by rw [e1]; exact meet_rle_left _ _))
  -- the atom of `g ⋎ e` orthogonal to `y`
  obtain ⟨a, ha, hal, hay⟩ := hSn y g e hy hg he hge
  have hax : a ≼ x′ := rle_tr hal (join_rle _ _ _ hgx hex)
  have KP : s'′ ⋏ P ≼ a′ := perp_of_le hal (le_compl_join (sees_le egP) (sees_le eeP))
  have KQ : (vx ⋎ w)′ ⋏ Q ≼ a′ := perp_of_le hal (le_compl_join
    (sees_mpr egQ (meet_rle_right _ _)
      (rle_tr (meet_rle_left _ _) (R2 _ _ (rle_join_left vx w))))
    (sees_mpr eeQ (meet_rle_right _ _)
      (rle_tr (meet_rle_left _ _) (R2 _ _ (rle_join_right vx w)))))
  refine ⟨a, ha, hax, hay, ?_⟩
  by_cases haP : a ≼ P
  · -- `a ≤ P` would give `a = s'`, but `s'` is not orthogonal to `x`
    have e1 : a = s' := atom_eq ha hs' (below_of_sees hat h.ordP hs'P haP KP)
    exact absurd (by rw [e1] at hax; exact hax) n1
  by_cases haQ : a ≼ Q
  · -- `a ≤ Q` would be an isotropic atom of `vx ⋎ vy`
    have h1 : a ≼ vx ⋎ vy :=
      rle_tr (below_of_sees hat h.ordQ (join_rle _ _ _ hvxQ hwQ) haQ KQ)
        (join_rle _ _ _ (rle_join_left vx vy) hwl)
    have h2 : a ≼ vx′ := sees_mp exv haQ hax
    have h3 : a ≼ vy′ := sees_mp eyv haQ hay
    exact absurd (rle_tr h1 (orth_join h2 h3)) (ord_no_iso h.ordQ ha haQ)
  -- `a` is mixed with shadow `s'` in `P`, so it is not orthogonal to `s`
  obtain ⟨ua, hua, huaP, eau⟩ := shadow hat hSn h ha haQ
  rw [shadow_eq hat h.ordP hua hs' hs'P huaP eau KP] at eau
  intro has
  exact hs's (orth_symm (sees_mp eau hsP (orth_symm has)))

/-- (Lin) for two atoms with distinct shadows `v₁, v₂` in `Q`. -/
theorem lin_of_shadows (hat : Atomistic α) (hSn : LineMeet α) [ThirdAtom α]
    {P Q b c p v₁ v₂ : α} (h : Split P Q) (hb : IsLatAtom b) (hc : IsLatAtom c)
    (hp : IsLatAtom p) (hv₁ : IsLatAtom v₁) (hv₁Q : v₁ ≼ Q) (hv₂ : IsLatAtom v₂)
    (hv₂Q : v₂ ≼ Q) (eb : b′ ⋏ Q = v₁′ ⋏ Q) (ec : c′ ⋏ Q = v₂′ ⋏ Q) (hne : v₁ ≠ v₂)
    (hpl : p ≼ b ⋎ c) (hpc : p ≠ c) : b ≼ p ⋎ c := by
  -- no atom of the line `b ⋎ c` lies below `P`
  have hN : ∀ s, IsLatAtom s → s ≼ P → ¬ s ≼ b ⋎ c := by
    intro s hs hsP hsl
    by_cases hbQ : b ≼ Q
    · by_cases hcQ : c ≼ Q
      · exact h.disj hs hsP (rle_tr hsl (join_rle _ _ _ hbQ hcQ))
      · obtain ⟨uc, huc, hucP, ecu⟩ := shadow hat hSn h hc hcQ
        obtain ⟨a, -, hac, hab, has⟩ := avoid hat hSn h hc hb huc hucP hv₂ hv₂Q hv₁ hv₁Q
          ecu ec eb (Ne.symm hne) hs hsP
        exact has (orth_symm (rle_tr hsl (orth_join hab hac)))
    · obtain ⟨ub, hub, hubP, ebu⟩ := shadow hat hSn h hb hbQ
      obtain ⟨a, -, hab, hac, has⟩ := avoid hat hSn h hb hc hub hubP hv₁ hv₁Q hv₂ hv₂Q
        ebu eb ec hne hs hsP
      exact has (orth_symm (rle_tr hsl (orth_join hab hac)))
  -- `d`: the atom of `v₂ ⋎ v₁` orthogonal to `v₁`
  obtain ⟨d, hd, hdl, hdv⟩ := line_mate_exists hat h.ordQ hv₂ hv₁ hv₂Q hv₁Q (Ne.symm hne)
  have hdQ : d ≼ Q := rle_tr hdl (join_rle _ _ _ hv₂Q hv₁Q)
  have hdv₁ : d ≠ v₁ := fun e => ord_no_iso h.ordQ hv₁ hv₁Q (by rw [e] at hdv; exact hdv)
  have hv₂l : v₂ ≼ d ⋎ v₁ := line_lin hat hSn h.ordQ hv₂ hv₁ hd hv₂Q hv₁Q hdl hdv₁
  -- `t`: the atom of `p ⋎ c` orthogonal to `d`; its shadow in `Q` is `v₁`
  obtain ⟨t, ht, htl, htd⟩ := hSn d p c hd hp hc hpc
  have htbc : t ≼ b ⋎ c := rle_tr htl (join_rle _ _ _ hpl (rle_join_right b c))
  have htP : ¬ t ≼ P := fun hh => hN t ht hh htbc
  obtain ⟨vt, hvt, hvtQ, et⟩ := shadow hat hSn h.symm ht htP
  have K : (v₂ ⋎ v₁)′ ⋏ Q ≼ t′ := perp_of_le htbc (le_compl_join
    (sees_mpr eb (meet_rle_right _ _)
      (rle_tr (meet_rle_left _ _) (R2 _ _ (rle_join_right v₂ v₁))))
    (sees_mpr ec (meet_rle_right _ _)
      (rle_tr (meet_rle_left _ _) (R2 _ _ (rle_join_left v₂ v₁)))))
  have h1 : vt ≼ v₂ ⋎ v₁ := shadow_le hat h.ordQ (join_rle _ _ _ hv₂Q hv₁Q) hvtQ et K
  have h2 : vt ≼ d′ := orth_symm (sees_mp et hdQ (orth_symm htd))
  have h3 : vt ≼ v₁ ⋎ d := rle_tr h1 (join_rle _ _ _
    (by rw [join_comm' v₁ d]; exact hv₂l) (rle_join_left v₁ d))
  rw [line_mate_unique hSn h.ordQ hv₁ hv₁Q hdQ hvt hv₁ h3 (rle_join_left v₁ d) h2
    (orth_symm hdv)] at et
  -- if `t ≠ b`, the atom of `t ⋎ b` orthogonal to `v₁` would have the isotropic shadow `v₁`
  apply Classical.byContradiction
  intro hnb
  have htb : t ≠ b := fun e => hnb (by rw [← e]; exact htl)
  obtain ⟨r, hr, hrl, hrv⟩ := hSn v₁ t b hv₁ ht hb htb
  have hrbc : r ≼ b ⋎ c := rle_tr hrl (join_rle _ _ _ htbc (rle_join_left b c))
  have hrP : ¬ r ≼ P := fun hh => hN r hr hh hrbc
  obtain ⟨vr, hvr, hvrQ, er⟩ := shadow hat hSn h.symm hr hrP
  rw [shadow_eq hat h.ordQ hvr hv₁ hv₁Q hvrQ er
    (perp_of_le hrl (le_compl_join (sees_le et) (sees_le eb)))] at er
  exact sees_not_perp h.ordQ hv₁ hv₁Q er (orth_symm hrv)

/-! ### All lines are thin, and the covering law -/

/-- **(Lin).** If `p ≠ c` is an atom of the line `b ⋎ c`, then `b ≤ p ⋎ c`. -/
theorem lin (hat : Atomistic α) (hSn : LineMeet α) [ThirdAtom α] {P Q b c p : α}
    (h : Split P Q) (hb : IsLatAtom b) (hc : IsLatAtom c) (hp : IsLatAtom p)
    (hpl : p ≼ b ⋎ c) (hpc : p ≠ c) : b ≼ p ⋎ c := by
  by_cases hbP : b ≼ P
  · by_cases hcP : c ≼ P
    · exact line_lin hat hSn h.ordP hb hc hp hbP hcP hpl hpc
    by_cases hcQ : c ≼ Q
    · exact lin_fiber hat hSn h hb hbP hc hcQ hc hp (rle_join_left b c) (rle_join_right b c)
        hpl hpc
    obtain ⟨uc, huc, hucP, ecu⟩ := shadow hat hSn h hc hcQ
    obtain ⟨vc, hvc, hvcQ, ecv⟩ := shadow hat hSn h.symm hc hcP
    by_cases e : uc = b
    · exact lin_fiber hat hSn h huc hucP hvc hvcQ hc hp (by rw [e]; exact rle_join_left b vc)
        (on_fiber hat hSn h hc hcQ huc hucP hvc hvcQ ecu ecv) hpl hpc
    · exact lin_of_shadows hat hSn h.symm hb hc hp hb hbP huc hucP rfl ecu (Ne.symm e) hpl hpc
  by_cases hcP : c ≼ P
  · by_cases hbQ : b ≼ Q
    · exact lin_fiber hat hSn h hc hcP hb hbQ hc hp (rle_join_right c b) (rle_join_left c b)
        hpl hpc
    obtain ⟨ub, hub, hubP, ebu⟩ := shadow hat hSn h hb hbQ
    obtain ⟨vb, hvb, hvbQ, ebv⟩ := shadow hat hSn h.symm hb hbP
    by_cases e : ub = c
    · exact lin_fiber hat hSn h hub hubP hvb hvbQ hc hp
        (on_fiber hat hSn h hb hbQ hub hubP hvb hvbQ ebu ebv)
        (by rw [e]; exact rle_join_left c vb) hpl hpc
    · exact lin_of_shadows hat hSn h.symm hb hc hp hub hubP hc hcP ebu rfl e hpl hpc
  -- neither below `P`: compare the shadows in `Q`
  obtain ⟨vb, hvb, hvbQ, ebv⟩ := shadow hat hSn h.symm hb hbP
  obtain ⟨vc, hvc, hvcQ, ecv⟩ := shadow hat hSn h.symm hc hcP
  by_cases e : vb = vc
  · rw [← e] at ecv
    by_cases hbQ : b ≼ Q
    · have eb : b = vb := atom_eq hb hvb (below_of_sees hat h.ordQ hvbQ hbQ (sees_le ebv))
      by_cases hcQ : c ≼ Q
      · have ec : c = vb := atom_eq hc hvb (below_of_sees hat h.ordQ hvbQ hcQ (sees_le ecv))
        rw [eb, ← ec]; exact rle_join_right p c
      · obtain ⟨uc, huc, hucP, ecu⟩ := shadow hat hSn h hc hcQ
        exact lin_fiber hat hSn h huc hucP hvb hvbQ hc hp
          (by rw [eb]; exact rle_join_right uc vb)
          (on_fiber hat hSn h hc hcQ huc hucP hvb hvbQ ecu ecv) hpl hpc
    · obtain ⟨ub, hub, hubP, ebu⟩ := shadow hat hSn h hb hbQ
      have hbl : b ≼ ub ⋎ vb := on_fiber hat hSn h hb hbQ hub hubP hvb hvbQ ebu ebv
      by_cases hcQ : c ≼ Q
      · have ec : c = vb := atom_eq hc hvb (below_of_sees hat h.ordQ hvbQ hcQ (sees_le ecv))
        exact lin_fiber hat hSn h hub hubP hvb hvbQ hc hp hbl
          (by rw [ec]; exact rle_join_right ub vb) hpl hpc
      · obtain ⟨uc, huc, hucP, ecu⟩ := shadow hat hSn h hc hcQ
        by_cases e2 : ub = uc
        · rw [← e2] at ecu
          exact lin_fiber hat hSn h hub hubP hvb hvbQ hc hp hbl
            (on_fiber hat hSn h hc hcQ hub hubP hvb hvbQ ecu ecv) hpl hpc
        · exact lin_of_shadows hat hSn h.symm hb hc hp hub hubP huc hucP ebu ecu e2 hpl hpc
  · exact lin_of_shadows hat hSn h hb hc hp hvb hvbQ hvc hvcQ ebv ecv e hpl hpc

/-- The covering law from atomisticity, `LineMeet`, (I) and two ordinary parts. -/
theorem ac_of_split (hat : Atomistic α) (hSn : LineMeet α) [ThirdAtom α] {P Q : α}
    (h : Split P Q) : AC α where
  atomistic := hat
  covering := by
    intro p x z hp hpx hxz hz
    -- dual form: nothing lies strictly between `B ⋏ p′` and `B`
    have dual : ∀ B C : α, B ⋏ p′ ≼ C → C ≼ B → C = B ⋏ p′ ∨ C = B := by
      intro B C h1 h2
      by_cases hC : C ≼ B ⋏ p′
      · exact Or.inl (rle_antisymm _ _ hC h1)
      · right
        -- an atom `c ≤ C` not orthogonal to `p`
        obtain ⟨c, hc, hcC, hcn⟩ := hat _ _ hC
        have hcp : ¬ c ≼ p′ := fun hh => hcn (rle_meet _ _ _ (rle_tr hcC h2) hh)
        refine rle_antisymm _ _ h2 (le_of_atoms hat ?_)
        intro b hb hbB
        by_cases hbc : b = c
        · rw [hbc]; exact hcC
        -- the atom `t` of `b ⋎ c` orthogonal to `p` lies below `C`, and `b ≤ t ⋎ c`
        obtain ⟨t, ht, htl, htp⟩ := hSn p b c hp hb hc hbc
        have htC : t ≼ C :=
          rle_tr (rle_meet _ _ _ (rle_tr htl (join_rle _ _ _ hbB (rle_tr hcC h2))) htp) h1
        have htc : t ≠ c := fun e => hcp (by rw [← e]; exact htp)
        exact rle_tr (lin hat hSn h hb hc ht htl htc) (join_rle _ _ _ htC hcC)
    have h1 : x′ ⋏ p′ ≼ z′ := by rw [← compl_join]; exact R2 _ _ hz
    rcases dual (x′) (z′) h1 (R2 _ _ hxz) with e | e
    · right; apply compl_inj; rw [e, compl_join]
    · left; exact compl_inj e

/-- The two ordinary parts of a Krein lattice. -/
theorem KreinLattice.split (K : KreinLattice α) : Split K.p (K.p′) :=
  ⟨K.p_ordinary, K.compl_p_ordinary, rfl⟩

/-- **The covering law is a consequence.** An atomistic lattice in which every line meets every
hyperplane `a′`, with (I), (K1) and (K2), satisfies the covering law, hence (A). -/
theorem ac_of_lineMeet (hat : Atomistic α) (hSn : LineMeet α) [ThirdAtom α]
    (K : KreinLattice α) : AC α :=
  ac_of_split hat hSn K.split

/-- Conversely, the covering law implies that every line meets every hyperplane `a′`. -/
theorem lineMeet_of_ac [AC α] : LineMeet α := by
  intro a b c ha hb hc hbc
  by_cases hba : b ≼ a′
  · exact ⟨b, hb, rle_join_left b c, hba⟩
  · have hx : ¬ b ⋎ c ≼ a′ := fun hh => hba (rle_tr (rle_join_left b c) hh)
    obtain ⟨-, -, hz⟩ := dual_covering ha hx
    have hne : (b ⋎ c) ⋏ a′ ≠ 𝟎 := by
      intro h0
      rcases hz b (by rw [h0]; exact zero_rle b) (rle_join_left b c) with e | e
      · rw [h0] at e; exact hb.1 e
      · exact hbc (atom_eq hc hb (by rw [e]; exact rle_join_right b c)).symm
    obtain ⟨t, ht, htm⟩ := atom_le hne
    exact ⟨t, ht, rle_tr htm (meet_rle_left _ _), rle_tr htm (meet_rle_right _ _)⟩

/-- **(A) restated.** Given (I), (K1) and (K2): atomisticity with the covering law is
equivalent to atomisticity with `LineMeet`. -/
theorem ac_iff_lineMeet [ThirdAtom α] (K : KreinLattice α) :
    AC α ↔ Atomistic α ∧ LineMeet α :=
  ⟨fun hAC => ⟨hAC.atomistic, @lineMeet_of_ac α _ hAC⟩,
    fun ⟨hat, hSn⟩ => ac_of_lineMeet hat hSn K⟩

end KreinLattice
