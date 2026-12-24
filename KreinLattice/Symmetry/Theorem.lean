import KreinLattice.Symmetry.Converse

/-!
# Symmetry instead of an infinite sequence: the theorem in finite height

For lattices of finite height Solèr's theorem says nothing. Here symmetry below `p` replaces the
Solèr sequence. The scalars are then not determined, but the shape of the space is.

* `symmetry_theorem`: `(α, ′)` has (A), (I), finite height, four mutually orthogonal
  non-isotropic atoms, and `p` satisfies (K), (T) and (M), if and only if `α` is the lattice of
  subspaces of a space with an orthogonal basis of `m ≥ 2` vectors of length `1` and `k` of
  length `−1`, `m + k ≥ 4`, over a division ring with `Pyt`, where `p` is spanned by the `m`
  positive basis vectors.
* `symmetry_theorem_comm`: the same with (C) added on the left, and "the scalars are commutative
  with trivial involution" on the right.
* `symmetry_formally_real`: in the second case `−1` is not a sum of squares.

These results are not part of the paper.
-/

universe u

namespace KreinLattice

open RelLattice Module HForm

variable {α : Type u} [RelLattice α]

/-- The coordinates `c` identify `α` with the subspaces of a space with a signed basis over a
ring with `Pyt`, with `p` spanned by the positive basis vectors. -/
def IsSignedModel {D E : Type u} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
    {B : HForm D E} (c : Coordinatization α B) (p : α) : Prop :=
  Pyt D ∧ ∃ (m k : ℕ) (b : Basis (Fin m ⊕ Fin k) D E), 2 ≤ m ∧ 4 ≤ m + k ∧ B.SignedBasis b ∧
    (c.f p).val = Submodule.span D (Set.range (b ∘ Sum.inl))

variable (α) in
/-- The conditions on the lattice as a whole: (A), (I), finite height, and four mutually
orthogonal non-isotropic atoms. -/
structure FiniteFrame : Prop where
  ac : AC α
  third : ThirdAtom α
  height : FiniteHeight α
  four : FourOrth α

/-- **From the lattice to the space.** The coordinates are the same for both theorems; if (C)
holds as well, the scalars are commutative with trivial involution. -/
theorem signedModel_of_symSplit (hF : FiniteFrame α) {p : α} (hS : SymSplit p) :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : StarRing D) (E : Type u) (_ : AddCommGroup E)
      (_ : Module D E) (B : HForm D E) (c : Coordinatization α B), IsSignedModel c p ∧
      (CommSym p → (∀ x y : D, x * y = y * x) ∧ ∀ x : D, star x = x) := by
  have _ := hF.ac
  have _ := hF.third
  have _ := hF.four.dimThree
  -- coordinates with a unit vector `u` on the atom of (M)
  obtain ⟨a, ha, hap, hiso⟩ := hS.iso
  obtain ⟨D, _, _, E, _, _, B, c, u, hN, eu, hu1⟩ := coordinates_unit ha (hS.aniso a ha hap)
  have ea : a = pt c hN u := val_inj c (eu.trans (pt_val c hN u).symm)
  subst ea
  have huP : u ∈ (c.f p).val := (pt_le c hN).1 hap
  have hu0 : u ≠ 0 := by rintro rfl; rw [B.zero_left] at hu1; exact zero_ne_one hu1
  have _ : FiniteDimensional D E := finite_of_height c hN hF.height
  -- the splitting `E = P ⊕ P′`
  have hanP := aniso_of_atoms c hN hS.aniso
  have hanQ : ∀ v ∈ B.perp (c.f p).val, B v v = 0 → v = 0 := by
    rw [← c.compl]; exact aniso_of_atoms c hN hS.aniso'
  have hpos := pos_of_trans c hN hS huP hu1
  have hsplit : B.SplitForm (c.f p).val :=
    ⟨compl_of_fg hN (IsNoetherian.noetherian _) (inf_perp_of_aniso hanP), hpos,
      neg_of_iso c hN hanQ huP hu1 hiso⟩
  -- two independent vectors `s, t` in `P`
  obtain ⟨a₁, a₂, ha₁, ha₂, h₁, h₂, h12⟩ := hS.two
  obtain ⟨s, hs0, rfl⟩ := atom_eq_pt c hN ha₁
  obtain ⟨t, ht0, rfl⟩ := atom_eq_pt c hN ha₂
  rw [pt_le] at h₁ h₂
  have hts : t ∉ D ∙ s := fun hm ↦
    h12 (atom_le_atom ha₁ ha₂ (by rwa [pt_le, pt_val])).symm
  obtain ⟨e, f, hee, hff, hef, -, hL⟩ := exists_pair hpos h₁ h₂ hs0 hts
  have hLP : D ∙ e ⊔ D ∙ f ≤ (c.f p).val :=
    hL ▸ sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 h₁)
      ((Submodule.span_singleton_le_iff_mem _ _).2 h₂)
  have heP : e ∈ (c.f p).val :=
    hLP (Submodule.mem_sup_left (Submodule.mem_span_singleton_self e))
  have hfP : f ∈ (c.f p).val :=
    hLP (Submodule.mem_sup_right (Submodule.mem_span_singleton_self f))
  obtain ⟨b, hb, hPb⟩ := hsplit.exists_basis
  refine ⟨D, _, _, E, _, _, B, c, ⟨pyt_of_pos hpos heP hfP hee hff hef, _, _, b, ?_, ?_, hb, hPb⟩,
    fun hC ↦ comm_of_commSym c hN hS hC hpos⟩
  · -- `dim P ≥ 2`: the pair `e, f` is independent
    have hi : LinearIndependent D ![(⟨e, heP⟩ : (c.f p).val), ⟨f, hfP⟩] := by
      apply LinearIndependent.of_comp (Submodule.subtype _)
      refine orth_indep (B := B) ?_ ?_
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [B.orth_symm.1 hef]
      · intro i
        fin_cases i <;> simp [hee, hff]
    simpa using hi.fintype_card_le_finrank
  · -- `dim E ≥ 4`: the four orthogonal atoms are independent
    obtain ⟨q, hq, hqi, hqo⟩ := hF.four
    choose v hv0 hv using fun i ↦ atom_eq_pt c hN (hq i)
    have hvo : ∀ i j, i ≠ j → B (v i) (v j) = 0 := by
      intro i j hij
      have h := hqo j i hij.symm
      rw [hv i, hv j, pt_le, c.compl, pt_val] at h
      exact h _ (Submodule.mem_span_singleton_self _)
    have hvi : ∀ i, B (v i) (v i) ≠ 0 := by
      intro i h0
      apply hqi i
      rw [hv i, pt_le, c.compl, pt_val]
      intro m hm
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hm
      rw [B.smul_left, h0, mul_zero]
    have h4 := (orth_indep hvo hvi).fintype_card_le_finrank
    have hd := finrank_eq_card_basis b
    simp only [Fintype.card_sum, Fintype.card_fin] at h4 hd
    omega

section Back

variable {D E : Type u} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
  {B : HForm D E} {c : Coordinatization α B} {p : α}

/-- **From the space to the lattice**: the conditions on the lattice as a whole. -/
theorem IsSignedModel.frame (h : IsSignedModel c p) : FiniteFrame α := by
  obtain ⟨-, m, k, b, -, h4, hb, -⟩ := h
  have hN := hb.nonDegenerate
  let _ := B.relLattice hN
  have _ := B.ac hN
  have _ := B.thirdAtom hN
  refine ⟨(c.iso hN).ac, (c.iso hN).thirdAtom, ?_, ?_⟩
  · -- the top is the join of the points of the basis vectors
    refine ⟨Finset.univ.toList.map fun i ↦ pt c hN (b i), ?_, ?_⟩
    · intro a ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      exact pt_atom c hN (b.ne_zero i)
    · have hle : ∀ (l : List α), ∀ a ∈ l, a ≼ l.foldr (· ⋎ ·) 𝟎 := by
        intro l
        induction l with
        | nil => intro a ha; simp at ha
        | cons x l ih =>
          intro a ha
          rcases List.mem_cons.1 ha with rfl | ha
          · exact rle_join_left _ _
          · exact rle_trans _ _ _ (ih a ha) (rle_join_right _ _)
      apply rle_antisymm _ _ (rle_one _)
      rw [c.rle_iff]
      refine le_trans le_top (b.span_eq.symm.le.trans (Submodule.span_le.2 ?_))
      rintro _ ⟨i, rfl⟩
      exact (pt_le c hN).1 (hle _ _ (List.mem_map.2 ⟨i, by simp, rfl⟩))
  · -- four different basis vectors
    obtain ⟨φ⟩ : Nonempty (Fin 4 ↪ Fin m ⊕ Fin k) :=
      Function.Embedding.nonempty_of_card_le (by simpa using h4)
    refine ⟨fun i ↦ pt c hN (b (φ i)), fun i ↦ pt_atom c hN (b.ne_zero _), ?_, ?_⟩
    · intro i hi
      rw [pt_le, c.compl, pt_val] at hi
      have h1 := hi _ (Submodule.mem_span_singleton_self _)
      change B (b (φ i)) (b (φ i)) = 0 at h1
      rw [hb, ite_eq_left rfl] at h1
      exact SignedBasis.sgn_ne_zero _ h1
    · intro i j hij
      rw [pt_le, c.compl, pt_val]
      intro x hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [B.smul_left, hb, ite_eq_right (fun h ↦ hij (φ.injective h).symm), mul_zero]

/-- The data needed for the conditions on `p`: the split form and two independent vectors. -/
theorem IsSignedModel.split (h : IsSignedModel c p) :
    B.NonDegenerate ∧ FiniteDimensional D E ∧ B.SplitForm (c.f p).val ∧
      ∃ s ∈ (c.f p).val, ∃ t ∈ (c.f p).val, s ≠ 0 ∧ t ∉ D ∙ s := by
  obtain ⟨hD, m, k, b, h2, -, hb, hp⟩ := h
  refine ⟨hb.nonDegenerate, b.finiteDimensional_of_finite, hp ▸ hb.split hD, ?_⟩
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : (Sum.inl i : Fin m ⊕ Fin k) ≠ Sum.inl j := by simp [i, j]
  rw [hp]
  refine ⟨b (Sum.inl i), Submodule.subset_span ⟨i, rfl⟩, b (Sum.inl j),
    Submodule.subset_span ⟨j, rfl⟩, b.ne_zero _, ?_⟩
  intro hm
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hm
  have h1 := congrArg (fun x ↦ b.repr x (Sum.inl j)) hr
  simp [hij] at h1

/-- From the space to (K), (T) and (M). -/
theorem IsSignedModel.symSplit (h : IsSignedModel c p) : SymSplit p := by
  obtain ⟨hN, _, hsp, s, hs, t, ht, hs0, hts⟩ := h.split
  exact symSplit_of_split c hN hsp hs ht hs0 hts

/-- From the space to (C), for commutative scalars with trivial involution. -/
theorem IsSignedModel.commSym (h : IsSignedModel c p) (hc : ∀ x y : D, x * y = y * x)
    (hst : ∀ x : D, star x = x) : CommSym p := by
  obtain ⟨hN, _, hsp, s, hs, t, ht, hs0, hts⟩ := h.split
  exact commSym_of_split c hN hc hst hsp hs ht hs0 hts

end Back

/-- **Theorem (finite height, symmetric).** A lattice with (A), (I), finite height and four
mutually orthogonal non-isotropic atoms, with an element `p` satisfying (K), (T) and (M), is the
same as the subspace lattice of a space with an orthogonal basis of lengths `1` (at least two,
spanning `p`) and `−1` over a division ring in which every `1 + x x*` is some `y y*`, `y ≠ 0`. -/
theorem symmetry_theorem (p : α) :
    (FiniteFrame α ∧ SymSplit p) ↔
      ∃ (D : Type u) (_ : DivisionRing D) (_ : StarRing D) (E : Type u) (_ : AddCommGroup E)
        (_ : Module D E) (B : HForm D E) (c : Coordinatization α B), IsSignedModel c p := by
  constructor
  · rintro ⟨hF, hS⟩
    obtain ⟨D, i₁, i₂, E, i₃, i₄, B, c, h, -⟩ := signedModel_of_symSplit hF hS
    exact ⟨D, i₁, i₂, E, i₃, i₄, B, c, h⟩
  · rintro ⟨D, _, _, E, _, _, B, c, h⟩
    exact ⟨h.frame, h.symSplit⟩

/-- **Theorem (finite height, commuting symmetries).** With (C) added, the scalars are
commutative with trivial involution, and conversely. -/
theorem symmetry_theorem_comm (p : α) :
    (FiniteFrame α ∧ SymSplit p ∧ CommSym p) ↔
      ∃ (D : Type u) (_ : DivisionRing D) (_ : StarRing D) (E : Type u) (_ : AddCommGroup E)
        (_ : Module D E) (B : HForm D E) (c : Coordinatization α B), IsSignedModel c p ∧
        (∀ x y : D, x * y = y * x) ∧ ∀ x : D, star x = x := by
  constructor
  · rintro ⟨hF, hS, hC⟩
    obtain ⟨D, i₁, i₂, E, i₃, i₄, B, c, h, h'⟩ := signedModel_of_symSplit hF hS
    exact ⟨D, i₁, i₂, E, i₃, i₄, B, c, h, h' hC⟩
  · rintro ⟨D, _, _, E, _, _, B, c, h, hc, hst⟩
    exact ⟨h.frame, h.symSplit, h.commSym hc hst⟩

/-- In the commutative case `−1` is not a sum of squares, so the scalars can be ordered. -/
theorem symmetry_formally_real {D E : Type u} [DivisionRing D] [StarRing D] [AddCommGroup E]
    [Module D E] {B : HForm D E} {c : Coordinatization α B} {p : α} (h : IsSignedModel c p)
    (hc : ∀ x y : D, x * y = y * x) (hst : ∀ x : D, star x = x) : ¬ IsSumSq (-1 : D) :=
  not_isSumSq h.1 hc hst

end KreinLattice
