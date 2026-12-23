import KreinLattice.Lattice.ProjGeom

/-!
# Desargues' theorem, non-planar case

Two triangles `a₁a₂a₃` and `b₁b₂b₃` are *in perspective from a point* `p` if each `bᵢ` lies on
the line `p ⋎ aᵢ`. Desargues' theorem says that the intersections of corresponding sides,

    c₁ = (a₂ ⋎ a₃) ⋏ (b₂ ⋎ b₃),  c₂ = (a₁ ⋎ a₃) ⋏ (b₁ ⋎ b₃),  c₃ = (a₁ ⋎ a₂) ⋏ (b₁ ⋎ b₂),

are collinear: `c₃ ≤ c₁ ⋎ c₂`. This file proves the non-planar case `desargues_spatial`, where
the planes `A = a₁ ⋎ a₂ ⋎ a₃` and `B = b₁ ⋎ b₂ ⋎ b₃` differ: all `cᵢ` lie in `A ⋏ B`, and if they
were not collinear they would span a plane contained in both `A` and `B`, forcing `A = B`.
The planar case is derived in `KreinLattice.Lattice.DesarguesPlane`.

Tools (using only R1, R2, atomisticity and the covering law):

* `exchange_alg`: general exchange, `m ⋎ x = m ⋎ w`;
* `flat_eq`: a plane contained in a plane is that plane;
* `sides_meet`: corresponding sides of perspective triangles meet;
* `vertex`: two sides of a triangle meet only in their common vertex.
-/

namespace KreinLattice

open RelLattice

universe v

variable {α : Type v} [RelLattice α]

/-! ### Rules for joins -/

/-- If `b ≤ a`, then `a ⋎ b = a`. -/
theorem join_eq_left {a b : α} (h : b ≼ a) : a ⋎ b = a :=
  rle_antisymm _ _ (join_rle _ _ _ (rle_refl a) h) (rle_join_left a b)

/-- The join is associative. -/
theorem join_assoc (a b c : α) : a ⋎ b ⋎ c = a ⋎ (b ⋎ c) :=
  rle_antisymm _ _
    (join_rle _ _ _
      (join_rle _ _ _ (rle_join_left _ _)
        (rle_trans _ _ _ (rle_join_left b c) (rle_join_right _ _)))
      (rle_trans _ _ _ (rle_join_right b c) (rle_join_right _ _)))
    (join_rle _ _ _
      (rle_trans _ _ _ (rle_join_left a b) (rle_join_left _ _))
      (join_rle _ _ _ (rle_trans _ _ _ (rle_join_right a b) (rle_join_left _ _))
        (rle_join_right _ _)))

/-- The side `a₁ ⋎ a₂` lies in the plane `a₁ ⋎ a₂ ⋎ a₃`. -/
theorem side12 (a₁ a₂ a₃ : α) : a₁ ⋎ a₂ ≼ a₁ ⋎ a₂ ⋎ a₃ :=
  rle_join_left _ _

/-- The side `a₁ ⋎ a₃` lies in the plane `a₁ ⋎ a₂ ⋎ a₃`. -/
theorem side13 (a₁ a₂ a₃ : α) : a₁ ⋎ a₃ ≼ a₁ ⋎ a₂ ⋎ a₃ :=
  join_rle _ _ _ (rle_trans _ _ _ (rle_join_left a₁ a₂) (rle_join_left _ _))
    (rle_join_right _ _)

/-- The side `a₂ ⋎ a₃` lies in the plane `a₁ ⋎ a₂ ⋎ a₃`. -/
theorem side23 (a₁ a₂ a₃ : α) : a₂ ⋎ a₃ ≼ a₁ ⋎ a₂ ⋎ a₃ :=
  join_rle _ _ _ (rle_trans _ _ _ (rle_join_right a₁ a₂) (rle_join_left _ _))
    (rle_join_right _ _)

/-! ### Exchange and planes -/

/-- **General exchange.** If `w` is an atom and `x ≤ m ⋎ w` but `x ≰ m`, then
`m ⋎ x = m ⋎ w` (`x` need not be an atom). By the covering law `m ⋎ w` covers `m`, and
`m ⋎ x` lies in between and differs from `m`. -/
theorem exchange_alg [AC α] {x w m : α} (hw : IsLatAtom w)
    (h : x ≼ m ⋎ w) (hxm : ¬ x ≼ m) : m ⋎ x = m ⋎ w := by
  -- `w ≰ m`, since otherwise `m ⋎ w = m` and `x ≤ m`.
  have hwm : ¬ w ≼ m := fun hw' ↦ hxm (join_eq_left hw' ▸ h)
  rcases AC.covering w m (m ⋎ x) hw hwm (rle_join_left m x)
      (join_rle _ _ _ (rle_join_left m w) h) with e | e
  · exact absurd (e ▸ rle_join_right m x) hxm
  · exact e

/-- One Steinitz exchange step: if the atom `x` lies below `m ⋎ s ⋎ t` but not below `m`, then
`m ⋎ s ⋎ t = m ⋎ x ⋎ r` for `r = s` or `r = t`. -/
theorem step_plane [AC α] {m s t x : α} (hs : IsLatAtom s) (ht : IsLatAtom t)
    (h : x ≼ m ⋎ s ⋎ t) (hxm : ¬ x ≼ m) : ∃ r, IsLatAtom r ∧ m ⋎ x ⋎ r = m ⋎ s ⋎ t := by
  rcases Classical.em (x ≼ m ⋎ s) with hxs | hxs
  · -- Exchange `s` for `x`.
    exact ⟨t, ht, by rw [exchange_alg hs hxs hxm]⟩
  · -- Exchange `t` for `x`.
    refine ⟨s, hs, ?_⟩
    rw [← exchange_alg ht h hxs, join_assoc m x s, join_comm' x s, ← join_assoc]

/-- **A plane contained in a plane is that plane.** If `x ≠ y` are atoms, `z ≰ x ⋎ y`, and
`x, y, z` all lie below `u ⋎ v ⋎ w` (`u, v, w` atoms), then `x ⋎ y ⋎ z = u ⋎ v ⋎ w`
(`z` need not be an atom). Proof: exchange `u, v, w` one by one for `x, y, z`. -/
theorem flat_eq [AC α] {u v w x y z : α}
    (hu : IsLatAtom u) (hv : IsLatAtom v) (hw : IsLatAtom w)
    (hx : IsLatAtom x) (hy : IsLatAtom y)
    (hxy : x ≠ y) (hzxy : ¬ z ≼ x ⋎ y)
    (hxP : x ≼ u ⋎ v ⋎ w) (hyP : y ≼ u ⋎ v ⋎ w) (hzP : z ≼ u ⋎ v ⋎ w) :
    x ⋎ y ⋎ z = u ⋎ v ⋎ w := by
  -- The plane is `x ⋎ s ⋎ t` for some atoms `s, t`.
  have step1 : ∃ s t, IsLatAtom s ∧ IsLatAtom t ∧ x ⋎ s ⋎ t = u ⋎ v ⋎ w := by
    rcases Classical.em (x = u) with hxu | hxu
    · exact ⟨v, w, hv, hw, by rw [hxu]⟩
    · have hxu' : ¬ x ≼ u := fun h ↦ hxu (atom_le_atom hu hx h)
      obtain ⟨r, hr, hP⟩ := step_plane hv hw hxP hxu'
      exact ⟨u, r, hu, hr, by rw [join_comm' x u, hP]⟩
  obtain ⟨s, t, hs, ht, hP1⟩ := step1
  -- The plane is `x ⋎ y ⋎ r` for some atom `r`.
  have hyP' : y ≼ x ⋎ s ⋎ t := by rw [hP1]; exact hyP
  have hyx : ¬ y ≼ x := fun h ↦ hxy (atom_le_atom hx hy h).symm
  obtain ⟨r, hr, hP2⟩ := step_plane hs ht hyP' hyx
  -- Exchange `r` for `z`.
  have hzP' : z ≼ x ⋎ y ⋎ r := by rw [hP2, hP1]; exact hzP
  rw [exchange_alg hr hzP' hzxy, hP2, hP1]

/-! ### Triangles -/

/-- If `a₃ ≰ a₁ ⋎ a₂` (and `a₁ ≠ a₂`), then also `a₁ ≰ a₂ ⋎ a₃`. -/
theorem not_on_side [AC α] {a₁ a₂ a₃ : α} (ha₁ : IsLatAtom a₁) (ha₂ : IsLatAtom a₂)
    (ha₃ : IsLatAtom a₃) (h12 : a₁ ≠ a₂) (h3 : ¬ a₃ ≼ a₁ ⋎ a₂) : ¬ a₁ ≼ a₂ ⋎ a₃ :=
  fun h ↦ h3 (exchange ha₁ ha₂ ha₃ h12 h)

/-- **Two sides meet in their vertex.** If `a₁ ≰ a₂ ⋎ a₃` and the atom `e` lies on both
`a₂ ⋎ a₃` and `a₁ ⋎ a₃`, then `e = a₃`. -/
theorem vertex [AC α] {a₁ a₂ a₃ e : α} (ha₁ : IsLatAtom a₁) (ha₂ : IsLatAtom a₂)
    (ha₃ : IsLatAtom a₃) (he : IsLatAtom e) (h1 : ¬ a₁ ≼ a₂ ⋎ a₃)
    (he1 : e ≼ a₂ ⋎ a₃) (he2 : e ≼ a₁ ⋎ a₃) : e = a₃ := by
  refine Classical.byContradiction fun hne ↦ h1 ?_
  -- Otherwise both sides are the line `e ⋎ a₃`.
  have l1 := line_unique he ha₃ ha₂ ha₃ hne he1 (rle_join_right a₂ a₃)
  have l2 := line_unique he ha₃ ha₁ ha₃ hne he2 (rle_join_right a₁ a₃)
  rw [← l1, l2]
  exact rle_join_left a₁ a₃

/-- **Corresponding sides meet.** If `b ≤ p ⋎ a` and `b' ≤ p ⋎ a'` (with `b ≠ b'`,
`b' ≠ a'`), then the sides `a ⋎ a'` and `b ⋎ b'` meet: `(a ⋎ a') ⋏ (b ⋎ b') ≠ 0`.
Proof: `exchange` gives `p ≤ b' ⋎ a'`, so `b ≤ b' ⋎ (a ⋎ a')`; then apply `intersection`. -/
theorem sides_meet [AC α] {p a a' b b' : α} (hp : IsLatAtom p) (ha' : IsLatAtom a')
    (hb : IsLatAtom b) (hb' : IsLatAtom b') (hbb' : b ≠ b') (hb'a' : b' ≠ a')
    (h1 : b ≼ p ⋎ a) (h2 : b' ≼ p ⋎ a') : (a ⋎ a') ⋏ (b ⋎ b') ≠ 𝟎 := by
  have hp' : p ≼ b' ⋎ a' := exchange hb' ha' hp hb'a' (join_comm' p a' ▸ h2)
  have hb_le : b ≼ b' ⋎ (a ⋎ a') := by
    apply rle_trans _ _ _ h1
    apply join_rle
    · exact rle_trans _ _ _ hp' (join_rle _ _ _ (rle_join_left _ _)
        (rle_trans _ _ _ (rle_join_right a a') (rle_join_right _ _)))
    · exact rle_trans _ _ _ (rle_join_left a a') (rle_join_right _ _)
  rw [meet_comm']
  exact intersection hb hb' hbb' hb_le

/-! ### Desargues, non-planar case -/

/-- **Desargues' theorem, non-planar case.** Let `a₁a₂a₃` and `b₁b₂b₃` be triangles in
perspective from the point `p` (`bᵢ ≤ p ⋎ aᵢ`), with `a₃ ≠ b₃` and different planes. Then the
intersections of corresponding sides are collinear: `c₃ ≤ c₁ ⋎ c₂`.

Proof: `c₁, c₂ ≠ 0` (`sides_meet`); choose atoms `e₁ ≤ c₁`, `e₂ ≤ c₂`. They differ, since
otherwise `e₁ = a₃ = b₃` (`vertex`). If `c₃ ≰ c₁ ⋎ c₂`, an atom `e₃ ≤ c₃` lies off `e₁ ⋎ e₂`, and
`e₁ ⋎ e₂ ⋎ e₃` is a plane in both `A` and `B`, so `A = B` (`flat_eq`). -/
theorem desargues_spatial [AC α] {p a₁ a₂ a₃ b₁ b₂ b₃ : α}
    (hp : IsLatAtom p)
    (ha₁ : IsLatAtom a₁) (ha₂ : IsLatAtom a₂) (ha₃ : IsLatAtom a₃)
    (hb₁ : IsLatAtom b₁) (hb₂ : IsLatAtom b₂) (hb₃ : IsLatAtom b₃)
    (ha12 : a₁ ≠ a₂) (ha3 : ¬ a₃ ≼ a₁ ⋎ a₂)
    (hb12 : b₁ ≠ b₂) (hb3 : ¬ b₃ ≼ b₁ ⋎ b₂)
    (hab3 : a₃ ≠ b₃)
    (h1 : b₁ ≼ p ⋎ a₁) (h2 : b₂ ≼ p ⋎ a₂) (h3 : b₃ ≼ p ⋎ a₃)
    (hAB : a₁ ⋎ a₂ ⋎ a₃ ≠ b₁ ⋎ b₂ ⋎ b₃) :
    (a₁ ⋎ a₂) ⋏ (b₁ ⋎ b₂) ≼ ((a₂ ⋎ a₃) ⋏ (b₂ ⋎ b₃)) ⋎ ((a₁ ⋎ a₃) ⋏ (b₁ ⋎ b₃)) := by
  have hb13 : b₁ ≠ b₃ := fun e ↦ hb3 (e ▸ rle_join_left _ _)
  have hb23 : b₂ ≠ b₃ := fun e ↦ hb3 (e ▸ rle_join_right _ _)
  -- Atoms `e₁ ≤ c₁` and `e₂ ≤ c₂`.
  obtain ⟨e₁, he₁, he₁c⟩ := atom_le (sides_meet hp ha₃ hb₂ hb₃ hb23 (fun e ↦ hab3 e.symm) h2 h3)
  obtain ⟨e₂, he₂, he₂c⟩ := atom_le (sides_meet hp ha₃ hb₁ hb₃ hb13 (fun e ↦ hab3 e.symm) h1 h3)
  have e1A : e₁ ≼ a₂ ⋎ a₃ := rle_trans _ _ _ he₁c (meet_rle_left _ _)
  have e1B : e₁ ≼ b₂ ⋎ b₃ := rle_trans _ _ _ he₁c (meet_rle_right _ _)
  have e2A : e₂ ≼ a₁ ⋎ a₃ := rle_trans _ _ _ he₂c (meet_rle_left _ _)
  have e2B : e₂ ≼ b₁ ⋎ b₃ := rle_trans _ _ _ he₂c (meet_rle_right _ _)
  -- `e₁ ≠ e₂`, since otherwise `e₁ = a₃` and `e₁ = b₃`.
  have he12 : e₁ ≠ e₂ := by
    intro e
    have hA := vertex ha₁ ha₂ ha₃ he₁ (not_on_side ha₁ ha₂ ha₃ ha12 ha3) e1A (e ▸ e2A)
    have hB := vertex hb₁ hb₂ hb₃ he₁ (not_on_side hb₁ hb₂ hb₃ hb12 hb3) e1B (e ▸ e2B)
    exact hab3 (hA.symm.trans hB)
  refine Classical.byContradiction fun h ↦ hAB ?_
  -- An atom `e₃ ≤ c₃` not below `c₁ ⋎ c₂`, hence not on `e₁ ⋎ e₂`.
  obtain ⟨e₃, he₃, he₃c, he₃n⟩ := AC.atomistic _ _ h
  have e3A : e₃ ≼ a₁ ⋎ a₂ := rle_trans _ _ _ he₃c (meet_rle_left _ _)
  have e3B : e₃ ≼ b₁ ⋎ b₂ := rle_trans _ _ _ he₃c (meet_rle_right _ _)
  have he3n : ¬ e₃ ≼ e₁ ⋎ e₂ := fun h' ↦ he₃n (rle_trans _ _ _ h'
    (join_rle _ _ _ (rle_trans _ _ _ he₁c (rle_join_left _ _))
      (rle_trans _ _ _ he₂c (rle_join_right _ _))))
  -- The plane `e₁ ⋎ e₂ ⋎ e₃` equals both `A` and `B`.
  have hEA := flat_eq ha₁ ha₂ ha₃ he₁ he₂ he12 he3n
    (rle_trans _ _ _ e1A (side23 _ _ _)) (rle_trans _ _ _ e2A (side13 _ _ _))
    (rle_trans _ _ _ e3A (side12 _ _ _))
  have hEB := flat_eq hb₁ hb₂ hb₃ he₁ he₂ he12 he3n
    (rle_trans _ _ _ e1B (side23 _ _ _)) (rle_trans _ _ _ e2B (side13 _ _ _))
    (rle_trans _ _ _ e3B (side12 _ _ _))
  exact hEA.symm.trans hEB

end KreinLattice
