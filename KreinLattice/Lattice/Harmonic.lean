import KreinLattice.Lattice.DesarguesPlane

/-!
# Independence of the harmonic conjugate

The harmonic conjugate `harm a b r s` (`KreinLattice.Lattice.SolerSeq`) is built with auxiliary
points `r` (off the line `ℓ = a ⋎ b`) and `s` (on `r ⋎ c`). We prove that it does not depend on
these choices (Holland 1995, §3, Theorem 3.7):

* `harm_same_r`: for fixed `r` the choice of `s` does not matter. The quadrangles
  `(r, s, e, f)` and `(r, s′, e′, f′)` give triangles `e f s` and `e′ f′ s′` in perspective
  from `r`; by Desargues `ef ∩ e′f′`, `fs ∩ f′s′ = a` and `es ∩ e′s′ = b` are collinear, so
  `ef ∩ e′f′` lies on `ℓ` and equals both `d` and `d′`;
* `harm_other_plane`: if `r′` is off the plane `ℓ ⋎ r`, then `r′` (with a suitable `s*`) gives
  the same `d`. Proof: project from a point `O` on `r ⋎ r′`; this fixes `ℓ`, sends `r` to `r′`
  and preserves incidence;
* `harm_indep`: the harmonic conjugate is independent of the auxiliary points (`HarmIndep`).
  If `r′` lies in the plane `ℓ ⋎ r`, pass through a point `q` off that plane.
-/

namespace KreinLattice

open RelLattice

universe v

variable {α : Type v} [RelLattice α]

/-! ### Auxiliary lemmas -/

/-- Two distinct lines that meet, meet in an atom. -/
theorem meet_point_atom [AC α] {a b c d : α} (ha : IsLatAtom a) (hb : IsLatAtom b)
    (hc : IsLatAtom c) (hd : IsLatAtom d) (hL : a ⋎ b ≠ c ⋎ d)
    (h0 : (a ⋎ b) ⋏ (c ⋎ d) ≠ 𝟎) : IsLatAtom ((a ⋎ b) ⋏ (c ⋎ d)) := by
  obtain ⟨e, he, hle⟩ := atom_le h0
  rw [meet_point_lines ha hb hc hd he hL hle]
  exact he

/-- **The corner `e = (b ⋎ s) ⋏ (a ⋎ r)` of the quadrangle.** If `r` and `s` are off
`ℓ = a ⋎ b`, and `s` lies in the plane `ℓ ⋎ r` but not on `a ⋎ r` or `b ⋎ r`, then `e` is an
atom off `ℓ`, different from `r` and `s`. -/
theorem corner_facts [AC α] {a b r s : α} (ha : IsLatAtom a) (hb : IsLatAtom b)
    (hr : IsLatAtom r) (hs : IsLatAtom s) (hab : a ≠ b) (hrl : ¬ r ≼ a ⋎ b)
    (hsl : ¬ s ≼ a ⋎ b) (hP : s ≼ a ⋎ b ⋎ r) (hsa : ¬ s ≼ a ⋎ r) (hsb : ¬ s ≼ b ⋎ r) :
    IsLatAtom ((b ⋎ s) ⋏ (a ⋎ r)) ∧ ¬ (b ⋎ s) ⋏ (a ⋎ r) ≼ a ⋎ b ∧
      (b ⋎ s) ⋏ (a ⋎ r) ≠ r ∧ (b ⋎ s) ⋏ (a ⋎ r) ≠ s := by
  -- The lines `b ⋎ s` and `a ⋎ r` differ, since otherwise `r ≤ ℓ`.
  have hL : b ⋎ s ≠ a ⋎ r := by
    intro e
    have hb' : b ≼ a ⋎ r := e ▸ rle_join_left b s
    exact hrl (join_comm' b a ▸ exchange hb ha hr (fun e' ↦ hab e'.symm) hb')
  have hsb' : s ≠ b := fun e ↦ hsl (e ▸ rle_join_right a b)
  -- They lie in one plane, so they meet.
  have hsP : s ≼ b ⋎ (a ⋎ r) := rle_trans _ _ _ hP
    (join_rle _ _ _ (join_rle _ _ _ (rle_trans _ _ _ (rle_join_left a r) (rle_join_right _ _))
      (rle_join_left _ _)) (rle_trans _ _ _ (rle_join_right a r) (rle_join_right _ _)))
  have h0 : (b ⋎ s) ⋏ (a ⋎ r) ≠ 𝟎 := join_comm' s b ▸ intersection hs hb hsb' hsP
  have hat := meet_point_atom hb hs ha hr hL h0
  refine ⟨hat, ?_, ?_, ?_⟩
  · -- `e ≰ ℓ`: otherwise `e = a`, and then `s ≤ ℓ`.
    intro h
    have hm : (b ⋎ s) ⋏ (a ⋎ r) ≼ (a ⋎ r) ⋏ (a ⋎ b) :=
      rle_meet _ _ _ (meet_rle_right _ _) h
    have he : (b ⋎ s) ⋏ (a ⋎ r) = a :=
      atom_le_atom ha hat (rle_trans _ _ _ hm (projection hr hrl (rle_join_left a b)))
    exact hsl (exchange ha hb hs hab (he ▸ meet_rle_left _ _))
  · -- `e ≠ r`: otherwise `s ≤ b ⋎ r`.
    intro h
    have hr' : r ≼ b ⋎ s := h ▸ meet_rle_left _ _
    have hrb : r ≠ b := fun e ↦ hrl (e ▸ rle_join_right a b)
    exact hsb (join_comm' r b ▸ exchange hr hb hs hrb hr')
  · -- `e ≠ s`: otherwise `s ≤ a ⋎ r`.
    exact fun h ↦ hsa (h ▸ meet_rle_right _ _)

/-- Facts about the auxiliary point `s`: it is off `ℓ`, in the plane `ℓ ⋎ r`, and not on
`a ⋎ r` or `b ⋎ r`. -/
theorem aux_facts [AC α] {a b c r s : α} (hl : OnLine a b c) (h : AuxPoints a b c r s) :
    ¬ s ≼ a ⋎ b ∧ s ≼ a ⋎ b ⋎ r ∧ ¬ s ≼ a ⋎ r ∧ ¬ s ≼ b ⋎ r := by
  obtain ⟨ha, hb, hc, _, hcl, hca, hcb⟩ := hl
  obtain ⟨hr, hrl, hs, hsl, hsr, hsc⟩ := h
  have hP : s ≼ a ⋎ b ⋎ r := rle_trans _ _ _ hsl
    (join_rle _ _ _ (rle_join_right _ _) (rle_trans _ _ _ hcl (rle_join_left _ _)))
  refine ⟨?_, hP, ?_, ?_⟩
  · -- If `s ≤ ℓ`, then `s ≤ (c ⋎ r) ⋏ ℓ ≤ c`, so `s = c`.
    intro h'
    have hm : s ≼ (c ⋎ r) ⋏ (a ⋎ b) := rle_meet _ _ _ (by rw [join_comm']; exact hsl) h'
    exact hsc (atom_le_atom hc hs (rle_trans _ _ _ hm (projection hr hrl hcl)))
  · -- If `s ≤ a ⋎ r`, then `s` lies on two lines through `r`, so `s = r`.
    intro h'
    exact hsr (through_q hr ha hc hs hrl (rle_join_left a b) hcl (fun e ↦ hca e.symm)
      (by rw [join_comm']; exact h') hsl)
  · intro h'
    exact hsr (through_q hr hb hc hs hrl (rle_join_right a b) hcl (fun e ↦ hcb e.symm)
      (by rw [join_comm']; exact h') hsl)

/-! ### Two quadrangles with the same `r` -/

/-- **Core of `harm_same_r`.** Two quadrangles with the same point `r` and distinct `s, s′` on
the line `r ⋎ c`, with other corners `e, f` and `e′, f′`. Then `e ⋎ f` and `e′ ⋎ f′` meet the
line `ℓ` in the same point. -/
theorem harm_core [AC α] [ThirdAtom α] [DimThree α]
    {a b c r s s' e f e' f' : α}
    (ha : IsLatAtom a) (hb : IsLatAtom b) (hc : IsLatAtom c) (hr : IsLatAtom r)
    (hs : IsLatAtom s) (hs' : IsLatAtom s')
    (he : IsLatAtom e) (hf : IsLatAtom f) (he' : IsLatAtom e') (hf' : IsLatAtom f')
    (hab : a ≠ b) (hcl : c ≼ a ⋎ b) (hca : c ≠ a) (hcb : c ≠ b) (hrl : ¬ r ≼ a ⋎ b)
    (hsrc : s ≼ r ⋎ c) (hsr : s ≠ r) (hs'rc : s' ≼ r ⋎ c) (hss : s ≠ s')
    (hsl : ¬ s ≼ a ⋎ b) (hs'l : ¬ s' ≼ a ⋎ b)
    (he1 : e ≼ b ⋎ s) (he2 : e ≼ a ⋎ r) (hf1 : f ≼ a ⋎ s) (hf2 : f ≼ b ⋎ r)
    (he'1 : e' ≼ b ⋎ s') (he'2 : e' ≼ a ⋎ r) (hf'1 : f' ≼ a ⋎ s') (hf'2 : f' ≼ b ⋎ r)
    (hel : ¬ e ≼ a ⋎ b) (her : e ≠ r) (hes : e ≠ s)
    (hfr : f ≠ r) (hfs : f ≠ s)
    (he'l : ¬ e' ≼ a ⋎ b) (he'r : e' ≠ r) (he's : e' ≠ s')
    (hf's : f' ≠ s') :
    (e ⋎ f) ⋏ (a ⋎ b) = (e' ⋎ f') ⋏ (a ⋎ b) := by
  have haL : a ≼ a ⋎ b := rle_join_left _ _
  have hbL : b ≼ a ⋎ b := rle_join_right _ _
  -- `a` and `b` are off the line `r ⋎ c`.
  have hbrc : ¬ b ≼ r ⋎ c := by
    intro h
    have hm : b ≼ (c ⋎ r) ⋏ (a ⋎ b) := rle_meet _ _ _ (by rw [join_comm']; exact h) hbL
    exact hcb (atom_le_atom hc hb (rle_trans _ _ _ hm (projection hr hrl hcl))).symm
  have harc : ¬ a ≼ r ⋎ c := by
    intro h
    have hm : a ≼ (c ⋎ r) ⋏ (a ⋎ b) := rle_meet _ _ _ (by rw [join_comm']; exact h) haL
    exact hca (atom_le_atom hc ha (rle_trans _ _ _ hm (projection hr hrl hcl))).symm
  -- `e f s` and `e′ f′ s′` are triangles.
  have hef : e ≠ f := fun h ↦ her (through_q hr ha hb he hrl haL hbL hab
    (by rw [join_comm']; exact he2) (by rw [h, join_comm']; exact hf2))
  have he'f' : e' ≠ f' := fun h ↦ he'r (through_q hr ha hb he' hrl haL hbL hab
    (by rw [join_comm']; exact he'2) (by rw [h, join_comm']; exact hf'2))
  have hs_ef : ¬ s ≼ e ⋎ f := by
    intro h
    have l := line_unique hs he he hf (fun x ↦ hes x.symm) h (rle_join_left e f)
    have hfse : f ≼ s ⋎ e := by rw [l]; exact rle_join_right e f
    have hfsb : f ≼ s ⋎ b := rle_trans _ _ _ hfse (join_rle _ _ _ (rle_join_left s b)
      (rle_trans _ _ _ he1 (join_rle _ _ _ (rle_join_right s b) (rle_join_left s b))))
    exact hfs (through_q hs ha hb hf hsl haL hbL hab (by rw [join_comm']; exact hf1) hfsb)
  have hs'_ef : ¬ s' ≼ e' ⋎ f' := by
    intro h
    have l := line_unique hs' he' he' hf' (fun x ↦ he's x.symm) h (rle_join_left e' f')
    have hfse : f' ≼ s' ⋎ e' := by rw [l]; exact rle_join_right e' f'
    have hfsb : f' ≼ s' ⋎ b := rle_trans _ _ _ hfse (join_rle _ _ _ (rle_join_left s' b)
      (rle_trans _ _ _ he'1 (join_rle _ _ _ (rle_join_right s' b) (rle_join_left s' b))))
    exact hf's (through_q hs' ha hb hf' hs'l haL hbL hab (by rw [join_comm']; exact hf'1) hfsb)
  -- Corresponding vertices differ.
  have hee' : e ≠ e' := by
    intro h
    have hb' := through_q hb hs hs' he hbrc hsrc hs'rc hss he1 (by rw [h]; exact he'1)
    exact hel (hb' ▸ hbL)
  have hff' : f ≠ f' := by
    intro h
    -- Otherwise `f = a`, but `a ≰ b ⋎ r`.
    have ha' := through_q ha hs hs' hf harc hsrc hs'rc hss hf1 (by rw [h]; exact hf'1)
    exact hrl (exchange ha hb hr hab (ha' ▸ hf2))
  -- The triangles are in perspective from `r`.
  have pe : e' ≼ r ⋎ e := by
    have l := line_unique he hr ha hr her he2 (rle_join_right a r)
    rw [join_comm', l]; exact he'2
  have pf : f' ≼ r ⋎ f := by
    have l := line_unique hf hr hb hr hfr hf2 (rle_join_right b r)
    rw [join_comm', l]; exact hf'2
  have ps : s' ≼ r ⋎ s := by
    have l := line_unique hs hr hr hc hsr hsrc (rle_join_left r c)
    rw [join_comm', l]; exact hs'rc
  -- The sides.
  have lbs : e ⋎ s = b ⋎ s := line_unique he hs hb hs hes he1 (rle_join_right b s)
  have lbs' : e' ⋎ s' = b ⋎ s' := line_unique he' hs' hb hs' he's he'1 (rle_join_right b s')
  have las : f ⋎ s = a ⋎ s := line_unique hf hs ha hs hfs hf1 (rle_join_right a s)
  have las' : f' ⋎ s' = a ⋎ s' := line_unique hf' hs' ha hs' hf's hf'1 (rle_join_right a s')
  have l2 : s ⋎ s' = r ⋎ c := line_unique hs hs' hr hc hss hsrc hs'rc
  have hbs : b ⋎ s ≠ b ⋎ s' := by
    intro h
    have l1 := line_unique hs hs' hb hs hss (rle_join_right b s)
      (by rw [h]; exact rle_join_right b s')
    exact hbrc (by rw [← l2, l1]; exact rle_join_left b s)
  have has : a ⋎ s ≠ a ⋎ s' := by
    intro h
    have l1 := line_unique hs hs' ha hs hss (rle_join_right a s)
      (by rw [h]; exact rle_join_right a s')
    exact harc (by rw [← l2, l1]; exact rle_join_left a s)
  have hz : e ⋎ f ≠ e' ⋎ f' := by
    intro h
    have l1 := line_unique he he' he hf hee' (rle_join_left e f)
      (by rw [h]; exact rle_join_left e' f')
    have l3 := line_unique he he' ha hr hee' he2 he'2
    have hfar : f ≼ a ⋎ r := by rw [← l3, l1]; exact rle_join_right e f
    exact hfr (through_q hr ha hb hf hrl haL hbL hab (by rw [join_comm']; exact hfar)
      (by rw [join_comm']; exact hf2))
  -- Desargues for `e f s` and `e′ f′ s′` with centre `r`.
  have hD := desargues hr he hf hs he' hf' hs' hef hs_ef he'f' hs'_ef hee' hff' hss pe pf ps
    hz (by rw [lbs, lbs']; exact hbs) (by rw [las, las']; exact has)
  rw [las, las', lbs, lbs'] at hD
  -- `fs ∩ f′s′ = a` and `es ∩ e′s′ = b`.
  have hA : (a ⋎ s) ⋏ (a ⋎ s') ≼ a := by
    rw [meet_point_lines ha hs ha hs' ha has
      (rle_meet _ _ _ (rle_join_left _ _) (rle_join_left _ _))]
    exact rle_refl a
  have hB : (b ⋎ s) ⋏ (b ⋎ s') ≼ b := by
    rw [meet_point_lines hb hs hb hs' hb hbs
      (rle_meet _ _ _ (rle_join_left _ _) (rle_join_left _ _))]
    exact rle_refl b
  -- Hence `ef ∩ e′f′` lies on `ℓ`.
  have hX : (e ⋎ f) ⋏ (e' ⋎ f') ≼ a ⋎ b := rle_trans _ _ _ hD
    (join_rle _ _ _ (rle_trans _ _ _ hA haL) (rle_trans _ _ _ hB hbL))
  -- It is an atom `x`, and both `d` and `d′` equal `x`.
  obtain ⟨x, hx, hxm⟩ := atom_le (sides_meet hr hf he' hf' he'f' (fun h ↦ hff' h.symm) pe pf)
  have hxl : x ≼ a ⋎ b := rle_trans _ _ _ hxm hX
  have hefL : e ⋎ f ≠ a ⋎ b := fun h ↦ hel (h ▸ rle_join_left e f)
  have he'f'L : e' ⋎ f' ≠ a ⋎ b := fun h ↦ he'l (h ▸ rle_join_left e' f')
  rw [meet_point_lines he hf ha hb hx hefL
      (rle_meet _ _ _ (rle_trans _ _ _ hxm (meet_rle_left _ _)) hxl),
    meet_point_lines he' hf' ha hb hx he'f'L
      (rle_meet _ _ _ (rle_trans _ _ _ hxm (meet_rle_right _ _)) hxl)]

/-! ### Independence of `s` -/

/-- **For fixed `r` the harmonic conjugate does not depend on `s`** (Holland 1995, §3,
Theorem 3.7, first part). -/
theorem harm_same_r [AC α] [ThirdAtom α] [DimThree α] {a b c r s s' : α}
    (hl : OnLine a b c) (h1 : AuxPoints a b c r s) (h2 : AuxPoints a b c r s') :
    harm a b r s = harm a b r s' := by
  obtain ⟨hsl, hP, hsa, hsb⟩ := aux_facts hl h1
  obtain ⟨hs'l, hP', hs'a, hs'b⟩ := aux_facts hl h2
  obtain ⟨ha, hb, hc, hab, hcl, hca, hcb⟩ := hl
  obtain ⟨hr, hrl, hs, hsrc, hsr, _⟩ := h1
  obtain ⟨_, _, hs', hs'rc, hs'r, _⟩ := h2
  rcases Classical.em (s = s') with hss | hss
  · rw [hss]
  · -- The same facts with `a` and `b` swapped, for the corners `f` and `f′`.
    have hrl2 : ¬ r ≼ b ⋎ a := by rw [join_comm']; exact hrl
    have hsl2 : ¬ s ≼ b ⋎ a := by rw [join_comm']; exact hsl
    have hs'l2 : ¬ s' ≼ b ⋎ a := by rw [join_comm']; exact hs'l
    have hP2 : s ≼ b ⋎ a ⋎ r := by rw [join_comm' b a]; exact hP
    have hP2' : s' ≼ b ⋎ a ⋎ r := by rw [join_comm' b a]; exact hP'
    obtain ⟨hE, hEl, hEr, hEs⟩ := corner_facts ha hb hr hs hab hrl hsl hP hsa hsb
    obtain ⟨hF, _, hFr, hFs⟩ :=
      corner_facts hb ha hr hs (fun e ↦ hab e.symm) hrl2 hsl2 hP2 hsb hsa
    obtain ⟨hE', hE'l, hE'r, hE's⟩ := corner_facts ha hb hr hs' hab hrl hs'l hP' hs'a hs'b
    obtain ⟨hF', _, _, hF's⟩ :=
      corner_facts hb ha hr hs' (fun e ↦ hab e.symm) hrl2 hs'l2 hP2' hs'b hs'a
    unfold harm cornerE cornerF
    exact harm_core ha hb hc hr hs hs' hE hF hE' hF' hab hcl hca hcb hrl hsrc hsr hs'rc hss
      hsl hs'l (meet_rle_left _ _) (meet_rle_right _ _) (meet_rle_left _ _) (meet_rle_right _ _)
      (meet_rle_left _ _) (meet_rle_right _ _) (meet_rle_left _ _) (meet_rle_right _ _)
      hEl hEr hEs hFr hFs hE'l hE'r hE's hF's

/-! ### Projection from a point `O` -/

/-- The projection of `y` from `O` onto `P`: the intersection of the line `y ⋎ O` with `P`. -/
def proj (O P y : α) : α := (y ⋎ O) ⋏ P

/-- **A line through a point off `P` meets `P` in at most one point:** a nonzero projection is
an atom. -/
theorem line_through_outside [AC α] {y O P : α} (hy : IsLatAtom y) (hO : IsLatAtom O)
    (hOP : ¬ O ≼ P) (h0 : proj O P y ≠ 𝟎) : IsLatAtom (proj O P y) := by
  unfold proj at *
  obtain ⟨u, hu, hum⟩ := atom_le h0
  -- Two distinct atoms in the intersection would span `y ⋎ O`, putting `O` in `P`.
  have unique : ∀ v, IsLatAtom v → v ≼ (y ⋎ O) ⋏ P → v = u := by
    intro v hv hvm
    refine Classical.byContradiction fun h ↦ hOP ?_
    have l := line_unique hv hu hy hO h (rle_trans _ _ _ hvm (meet_rle_left _ _))
      (rle_trans _ _ _ hum (meet_rle_left _ _))
    have hO' : O ≼ v ⋎ u := l ▸ rle_join_right y O
    exact rle_trans _ _ _ hO' (join_rle _ _ _ (rle_trans _ _ _ hvm (meet_rle_right _ _))
      (rle_trans _ _ _ hum (meet_rle_right _ _)))
  have heq : (y ⋎ O) ⋏ P = u := by
    refine rle_antisymm _ _ (Classical.byContradiction fun h ↦ ?_) hum
    obtain ⟨v, hv, hvm, hvu⟩ := AC.atomistic _ _ h
    exact hvu (unique v hv hvm ▸ rle_refl v)
  exact heq ▸ hu

/-- `y` lies on the line through its projection and `O`. -/
theorem proj_back [AC α] {y O P : α} (hy : IsLatAtom y) (hO : IsLatAtom O) (hOP : ¬ O ≼ P)
    (hX : IsLatAtom (proj O P y)) : y ≼ proj O P y ⋎ O := by
  have hXO : proj O P y ≠ O := fun e ↦ hOP (e ▸ meet_rle_right _ _)
  have hX1 : proj O P y ≼ O ⋎ y := rle_trans _ _ _ (meet_rle_left _ _)
    (join_rle _ _ _ (rle_join_right O y) (rle_join_left O y))
  exact exchange hX hO hy hXO hX1

/-- **Projection preserves incidence.** If `x ≤ y ⋎ z`, then the projection of `x` lies on the
line through the projections of `y` and `z`. -/
theorem proj_line [AC α] {x y z O P : α} (hy : IsLatAtom y) (hz : IsLatAtom z)
    (hO : IsLatAtom O)
    (hOP : ¬ O ≼ P) (hY : IsLatAtom (proj O P y)) (hZ : IsLatAtom (proj O P z))
    (h : x ≼ y ⋎ z) : proj O P x ≼ proj O P y ⋎ proj O P z := by
  have hy' := proj_back hy hO hOP hY
  have hz' := proj_back hz hO hOP hZ
  -- `x ⋎ O` lies in the plane `Y ⋎ Z ⋎ O`.
  have h1 : x ⋎ O ≼ proj O P y ⋎ proj O P z ⋎ O :=
    join_rle _ _ _
      (rle_trans _ _ _ h (join_rle _ _ _
        (rle_trans _ _ _ hy' (join_rle _ _ _
          (rle_trans _ _ _ (rle_join_left _ _) (rle_join_left _ _)) (rle_join_right _ _)))
        (rle_trans _ _ _ hz' (join_rle _ _ _
          (rle_trans _ _ _ (rle_join_right _ _) (rle_join_left _ _)) (rle_join_right _ _)))))
      (rle_join_right _ _)
  have hm : proj O P y ⋎ proj O P z ≼ P :=
    join_rle _ _ _ (meet_rle_right _ _) (meet_rle_right _ _)
  exact rle_trans _ _ _
    (rle_meet _ _ _ (rle_trans _ _ _ (meet_rle_left _ _) h1) (meet_rle_right _ _))
    (projection hO hOP hm)

/-- Points of `P` are fixed by the projection. -/
theorem proj_fixed [AC α] {x O P : α} (hO : IsLatAtom O) (hOP : ¬ O ≼ P) (hxP : x ≼ P) :
    proj O P x = x :=
  rle_antisymm _ _ (projection hO hOP hxP) (rle_meet _ _ _ (rle_join_left _ _) hxP)

/-- **Projection is injective** on the points of any `Q` not containing `O`. -/
theorem proj_injective [AC α] {x y O P Q : α} (hx : IsLatAtom x) (hy : IsLatAtom y)
    (hO : IsLatAtom O) (hOP : ¬ O ≼ P) (hOQ : ¬ O ≼ Q) (hxQ : x ≼ Q) (hyQ : y ≼ Q)
    (hX : IsLatAtom (proj O P x)) (hY : IsLatAtom (proj O P y))
    (h : proj O P x = proj O P y) : x = y := by
  have hx' := proj_back hx hO hOP hX
  have hy' := proj_back hy hO hOP hY
  rw [← h] at hy'
  -- Both `x` and `y` lie on `(X ⋎ O) ⋏ Q`, which is a single point.
  have hm : x ≼ proj O Q (proj O P x) := rle_meet _ _ _ hx' hxQ
  have hat : IsLatAtom (proj O Q (proj O P x)) :=
    line_through_outside hX hO hOQ (fun e ↦ hx.1 (is_zero (by rw [← e]; exact hm)))
  have e1 := atom_le_atom hat hx hm
  have e2 := atom_le_atom hat hy (rle_meet _ _ _ hy' hyQ)
  exact e1.trans e2.symm

/-! ### Facts about one quadrangle -/

/-- The corners `e` and `f` are distinct atoms off `ℓ`. -/
theorem quadrangle [AC α] {a b c r s : α} (hl : OnLine a b c) (h : AuxPoints a b c r s) :
    IsLatAtom (cornerE a b r s) ∧ IsLatAtom (cornerF a b r s) ∧ ¬ cornerE a b r s ≼ a ⋎ b ∧
      ¬ cornerF a b r s ≼ a ⋎ b ∧ cornerE a b r s ≠ cornerF a b r s := by
  obtain ⟨hsl, hP, hsa, hsb⟩ := aux_facts hl h
  obtain ⟨ha, hb, _, hab, _, _, _⟩ := hl
  obtain ⟨hr, hrl, hs, _, _, _⟩ := h
  have hrl2 : ¬ r ≼ b ⋎ a := by rw [join_comm']; exact hrl
  have hsl2 : ¬ s ≼ b ⋎ a := by rw [join_comm']; exact hsl
  have hP2 : s ≼ b ⋎ a ⋎ r := by rw [join_comm' b a]; exact hP
  obtain ⟨hE, hEl, hEr, _⟩ := corner_facts ha hb hr hs hab hrl hsl hP hsa hsb
  obtain ⟨hF, hFl, _, _⟩ := corner_facts hb ha hr hs (fun e ↦ hab e.symm) hrl2 hsl2 hP2 hsb hsa
  refine ⟨hE, hF, hEl, fun h' ↦ hFl (by rw [join_comm' b a]; exact h'), ?_⟩
  -- `e = f` would lie on both `a ⋎ r` and `b ⋎ r`, so `e = r`.
  intro e
  have h1 : cornerE a b r s ≼ r ⋎ a := rle_trans _ _ _ (meet_rle_right _ _)
    (join_rle _ _ _ (rle_join_right r a) (rle_join_left r a))
  have h2 : cornerE a b r s ≼ r ⋎ b := by
    rw [e]
    exact rle_trans _ _ _ (meet_rle_right _ _)
      (join_rle _ _ _ (rle_join_right r b) (rle_join_left r b))
  exact hEr (through_q hr ha hb hE hrl (rle_join_left a b) (rle_join_right a b) hab h1 h2)

/-- The harmonic conjugate is an atom (a point of `ℓ`). -/
theorem harm_atom [AC α] {a b c r s : α} (hl : OnLine a b c) (h : AuxPoints a b c r s) :
    IsLatAtom (harm a b r s) := by
  obtain ⟨hE, hF, hEl, hFl, hEF⟩ := quadrangle hl h
  obtain ⟨ha, hb, _, _, _, _, _⟩ := hl
  obtain ⟨hr, _, _, _, _, _⟩ := h
  have hFb : cornerF a b r s ≠ b := fun e ↦ hFl (by rw [e]; exact rle_join_right a b)
  have hrF : r ≼ cornerF a b r s ⋎ b := exchange hF hb hr hFb (meet_rle_right _ _)
  -- `e ⋎ f` and `ℓ` lie in one plane, so they meet.
  have hE' : cornerE a b r s ≼ cornerF a b r s ⋎ (a ⋎ b) :=
    rle_trans _ _ _ (meet_rle_right _ _)
    (join_rle _ _ _ (rle_trans _ _ _ (rle_join_left a b) (rle_join_right _ _))
      (rle_trans _ _ _ hrF (join_rle _ _ _ (rle_join_left _ _)
        (rle_trans _ _ _ (rle_join_right a b) (rle_join_right _ _)))))
  have h0 := intersection hE hF hEF hE'
  have hL : cornerE a b r s ⋎ cornerF a b r s ≠ a ⋎ b := fun e ↦ hEl (e ▸ rle_join_left _ _)
  exact meet_point_atom hE hF ha hb hL h0

/-! ### Moving to another plane through `ℓ` -/

/-- **Another plane.** If `r′` is off `ℓ` and off the plane `ℓ ⋎ r`, some auxiliary point `t`
for `r′` gives the same harmonic conjugate.

Proof: let `O` be a third point on `r ⋎ r′` and project from `O` onto `π′ = ℓ ⋎ r′`. The
projection fixes `a, b, c, d`, sends `r` to `r′` and preserves incidence, so it maps the
quadrangle `(r, s, e, f)` to a quadrangle `(r′, s*, e*, f*)`. -/
theorem harm_other_plane [AC α] [ThirdAtom α] {a b c r s r' : α}
    (hl : OnLine a b c) (h : AuxPoints a b c r s) (hr' : IsLatAtom r')
    (hr'l : ¬ r' ≼ a ⋎ b) (hsp : ¬ r' ≼ a ⋎ b ⋎ r) :
    ∃ t, AuxPoints a b c r' t ∧ harm a b r s = harm a b r' t := by
  have hl0 := hl
  obtain ⟨_, hP, _, _⟩ := aux_facts hl h
  obtain ⟨hE, hF, _, _, _⟩ := quadrangle hl h
  have hd := harm_atom hl h
  obtain ⟨ha, hb, hc, _, hcl, _, _⟩ := hl
  obtain ⟨hr, hrl, hs, hsrc, hsr, hsc⟩ := h
  -- The centre `O`.
  have hrr' : r ≠ r' := fun e ↦ hsp (e ▸ rle_join_right _ _)
  obtain ⟨O, hO, hOl, hOr, hOr'⟩ := ThirdAtom.third r r' hr hr' hrr'
  have hr'O : r' ≼ O ⋎ r := exchange hO hr hr' hOr hOl
  have hrO : r ≼ O ⋎ r' := exchange hO hr' hr hOr' (by rw [join_comm']; exact hOl)
  -- `O` is off `π′ = ℓ ⋎ r′` (otherwise `r ≤ π′`, and then `r′ ≤ π`) ...
  have hOP' : ¬ O ≼ a ⋎ b ⋎ r' := by
    intro hO'
    have hrP' : r ≼ a ⋎ b ⋎ r' := rle_trans _ _ _ hrO (join_rle _ _ _ hO' (rle_join_right _ _))
    exact hsp (exchange_alg hr' hrP' hrl ▸ rle_join_right _ _)
  -- ... and off `π = ℓ ⋎ r`.
  have hOP : ¬ O ≼ a ⋎ b ⋎ r := fun hO' ↦
    hsp (rle_trans _ _ _ hr'O (join_rle _ _ _ hO' (rle_join_right _ _)))
  -- `π ≤ O ⋎ π′`, so every line `y ⋎ O` with `y` in `π` meets `π′`.
  have hπ : a ⋎ b ⋎ r ≼ O ⋎ (a ⋎ b ⋎ r') := join_rle _ _ _
    (rle_trans _ _ _ (rle_join_left (a ⋎ b) r') (rle_join_right _ _))
    (rle_trans _ _ _ hrO (join_rle _ _ _ (rle_join_left _ _)
      (rle_trans _ _ _ (rle_join_right (a ⋎ b) r') (rle_join_right _ _))))
  have pat : ∀ y, IsLatAtom y → y ≼ a ⋎ b ⋎ r → IsLatAtom (proj O (a ⋎ b ⋎ r') y) := by
    intro y hy hyπ
    have hyO : y ≠ O := fun e ↦ hOP (e ▸ hyπ)
    exact line_through_outside hy hO hOP' (intersection hy hO hyO (rle_trans _ _ _ hyπ hπ))
  -- What lies in `π` and `π′`.
  have haπ : a ≼ a ⋎ b ⋎ r := rle_trans _ _ _ (rle_join_left a b) (rle_join_left _ _)
  have hbπ : b ≼ a ⋎ b ⋎ r := rle_trans _ _ _ (rle_join_right a b) (rle_join_left _ _)
  have hcπ : c ≼ a ⋎ b ⋎ r := rle_trans _ _ _ hcl (rle_join_left _ _)
  have hrπ : r ≼ a ⋎ b ⋎ r := rle_join_right _ _
  have haπ' : a ≼ a ⋎ b ⋎ r' := rle_trans _ _ _ (rle_join_left a b) (rle_join_left _ _)
  have hbπ' : b ≼ a ⋎ b ⋎ r' := rle_trans _ _ _ (rle_join_right a b) (rle_join_left _ _)
  have hcπ' : c ≼ a ⋎ b ⋎ r' := rle_trans _ _ _ hcl (rle_join_left _ _)
  have hEπ : cornerE a b r s ≼ a ⋎ b ⋎ r :=
    rle_trans _ _ _ (meet_rle_right _ _) (join_rle _ _ _ haπ hrπ)
  have hFπ : cornerF a b r s ≼ a ⋎ b ⋎ r :=
    rle_trans _ _ _ (meet_rle_right _ _) (join_rle _ _ _ hbπ hrπ)
  -- The projection fixes `a, b, c` and sends `r` to `r′`.
  have pa : proj O (a ⋎ b ⋎ r') a = a := proj_fixed hO hOP' haπ'
  have pb : proj O (a ⋎ b ⋎ r') b = b := proj_fixed hO hOP' hbπ'
  have pc : proj O (a ⋎ b ⋎ r') c = c := proj_fixed hO hOP' hcπ'
  have pr : proj O (a ⋎ b ⋎ r') r = r' :=
    (atom_le_atom (pat r hr hrπ) hr'
      (rle_meet _ _ _ (by rw [join_comm']; exact hr'O) (rle_join_right _ _))).symm
  -- The projected quadrangle.
  have hSat := pat s hs hP
  have hS : proj O (a ⋎ b ⋎ r') s ≼ r' ⋎ c := by
    have h' := proj_line hr hc hO hOP' (pat r hr hrπ) (pat c hc hcπ) hsrc
    rw [pr, pc] at h'; exact h'
  have hE1 : proj O (a ⋎ b ⋎ r') (cornerE a b r s) ≼ b ⋎ proj O (a ⋎ b ⋎ r') s := by
    have h' := proj_line hb hs hO hOP' (pat b hb hbπ) hSat
      (show cornerE a b r s ≼ b ⋎ s from meet_rle_left _ _)
    rw [pb] at h'; exact h'
  have hE2 : proj O (a ⋎ b ⋎ r') (cornerE a b r s) ≼ a ⋎ r' := by
    have h' := proj_line ha hr hO hOP' (pat a ha haπ) (pat r hr hrπ)
      (show cornerE a b r s ≼ a ⋎ r from meet_rle_right _ _)
    rw [pa, pr] at h'; exact h'
  have hF1 : proj O (a ⋎ b ⋎ r') (cornerF a b r s) ≼ a ⋎ proj O (a ⋎ b ⋎ r') s := by
    have h' := proj_line ha hs hO hOP' (pat a ha haπ) hSat
      (show cornerF a b r s ≼ a ⋎ s from meet_rle_left _ _)
    rw [pa] at h'; exact h'
  have hF2 : proj O (a ⋎ b ⋎ r') (cornerF a b r s) ≼ b ⋎ r' := by
    have h' := proj_line hb hr hO hOP' (pat b hb hbπ) (pat r hr hrπ)
      (show cornerF a b r s ≼ b ⋎ r from meet_rle_right _ _)
    rw [pb, pr] at h'; exact h'
  -- `d` is fixed and lies on `e* ⋎ f*`.
  have hdπ' : harm a b r s ≼ a ⋎ b ⋎ r' :=
    rle_trans _ _ _ (harm_on_line a b r s) (rle_join_left _ _)
  have hd' : harm a b r s ≼
      proj O (a ⋎ b ⋎ r') (cornerE a b r s) ⋎ proj O (a ⋎ b ⋎ r') (cornerF a b r s) := by
    have h' := proj_line hE hF hO hOP' (pat _ hE hEπ) (pat _ hF hFπ)
      (show harm a b r s ≼ cornerE a b r s ⋎ cornerF a b r s from meet_rle_left _ _)
    rw [proj_fixed hO hOP' hdπ'] at h'; exact h'
  -- `s*` is an admissible auxiliary point for `r′`.
  have hSr' : proj O (a ⋎ b ⋎ r') s ≠ r' := by
    intro e; apply hsr
    exact proj_injective hs hr hO hOP' hOP hP hrπ hSat (pat r hr hrπ) (by rw [e, pr])
  have hSc : proj O (a ⋎ b ⋎ r') s ≠ c := by
    intro e; apply hsc
    exact proj_injective hs hc hO hOP' hOP hP hcπ hSat (pat c hc hcπ) (by rw [e, pc])
  have hH : AuxPoints a b c r' (proj O (a ⋎ b ⋎ r') s) := ⟨hr', hr'l, hSat, hS, hSr', hSc⟩
  refine ⟨_, hH, ?_⟩
  -- `e*` and `f*` are the corners of the new quadrangle, so `d = d*`.
  obtain ⟨hE', hF', _, _, _⟩ := quadrangle hl0 hH
  have eE : proj O (a ⋎ b ⋎ r') (cornerE a b r s) = cornerE a b r' (proj O (a ⋎ b ⋎ r') s) :=
    atom_le_atom hE' (pat _ hE hEπ) (rle_meet _ _ _ hE1 hE2)
  have eF : proj O (a ⋎ b ⋎ r') (cornerF a b r s) = cornerF a b r' (proj O (a ⋎ b ⋎ r') s) :=
    atom_le_atom hF' (pat _ hF hFπ) (rle_meet _ _ _ hF1 hF2)
  rw [eE, eF] at hd'
  have hdH : harm a b r s ≼ harm a b r' (proj O (a ⋎ b ⋎ r') s) :=
    rle_meet _ _ _ hd' (harm_on_line a b r s)
  exact atom_le_atom (harm_atom hl0 hH) hd hdH

/-! ### Independence -/

/-- **The harmonic conjugate does not depend on the auxiliary points** (Holland 1995, §3,
Theorem 3.7). Uses Desargues (via `harm_same_r`), axiom (I) and dimension at least 3. If `r₂` is
off the plane `ℓ ⋎ r`, apply `harm_other_plane` and then `harm_same_r`; otherwise pass through a
point `q` off that plane. -/
theorem harm_indep [AC α] [ThirdAtom α] [DimThree α] :
    HarmIndep α := by
  intro a b c r s r₂ s₂ hl h1 h2
  have ha : IsLatAtom a := hl.1
  have hb : IsLatAtom b := hl.2.1
  have hr : IsLatAtom r := h1.1
  have hr₂ : IsLatAtom r₂ := h2.1
  have hr₂l : ¬ r₂ ≼ a ⋎ b := h2.2.1
  rcases Classical.em (r₂ ≼ a ⋎ b ⋎ r) with hcop | hsp
  · -- `r₂` in the plane `ℓ ⋎ r`: pass through a point `q` off that plane.
    obtain ⟨q, hq, hqπ⟩ := DimThree.outside a b r ha hb hr
    have hql : ¬ q ≼ a ⋎ b := fun h ↦ hqπ (rle_trans _ _ _ h (rle_join_left _ _))
    obtain ⟨t, ht, heq⟩ := harm_other_plane hl h1 hq hql hqπ
    -- `r₂` is off the plane `ℓ ⋎ q` (otherwise `q ≤ ℓ ⋎ r₂ ≤ ℓ ⋎ r`).
    have hsp2 : ¬ r₂ ≼ a ⋎ b ⋎ q := by
      intro h
      have hq' : q ≼ a ⋎ b ⋎ r₂ := exchange_alg hq h hr₂l ▸ rle_join_right _ _
      exact hqπ (rle_trans _ _ _ hq' (join_rle _ _ _ (rle_join_left _ _) hcop))
    obtain ⟨t₂, ht₂, heq₂⟩ := harm_other_plane hl ht hr₂ hr₂l hsp2
    rw [heq, heq₂]
    exact harm_same_r hl ht₂ h2
  · -- `r₂` off the plane `ℓ ⋎ r`.
    obtain ⟨t, ht, heq⟩ := harm_other_plane hl h1 hr₂ hr₂l hsp
    rw [heq]
    exact harm_same_r hl ht h2

end KreinLattice
