import KreinLattice.Lattice.Scalars

/-!
# The affine space: vectors, addition and translations

A `Space` is a lattice with an origin `o` and a **hyperplane at infinity** `H`: every line
meets `H` and `o` does not lie on `H`. (For a non-isotropic atom `a`, `o := a` and `H := a′`
is such a space, see `KreinLattice.Lattice.SpaceOfLattice`.)

* A **vector** is an atom not on `H` (`IsVector`); `o` is the zero vector.
* The **direction** of the line `X ⋎ Y` is its intersection point `(X ⋎ Y) ⋏ H` with `H`
  (`dir`); lines with the same direction are parallel.
* The **parallelogram** on `o`, `X`, `Y`: its fourth vertex is
  `par X Y = (X ⋎ dir o Y) ⋏ (Y ⋎ dir o X)` (`par_facts`).

The **sum** `vadd X Y` of two vectors is `Y` if `X = o`, the sum of the frame on the line
`o ⋎ X` if `Y` lies on that line (`lineSum`, independent of the auxiliary point by
`lineSum_eq`), and `par X Y` otherwise. **Translations preserve directions**
(`translation`; the general case is Desargues' theorem, `shiftT_outside`), which gives
associativity (`vadd_assoc'`). With the opposite vector `vneg` the vectors form an abelian
group (`vadd_o_left`, `vadd_o_right`, `vadd_comm'`, `vadd_neg`).
-/

namespace KreinLattice

open RelLattice

universe v

variable {α : Type v} [RelLattice α]

/-- **A space with origin `o` and hyperplane at infinity `H`.** Every line meets `H`, and
`o` does not lie on `H`. -/
structure Space (α : Type v) [RelLattice α] where
  /-- The origin. -/
  o : α
  /-- The hyperplane at infinity. -/
  H : α
  ho : IsLatAtom o
  hoH : ¬ o ≼ H
  /-- Every line meets `H`. -/
  meets : ∀ X Y : α, IsLatAtom X → IsLatAtom Y → X ≠ Y → (X ⋎ Y) ⋏ H ≠ 𝟎

/-- **Cancellation: `a + b = a + c` implies `b = c`.** Add `−a` on the left. -/
theorem Frame.sum_inj [AC α] [ThirdAtom α] [DimThree α] (A : Frame α)
    {a b c : α} (ha : A.IsScalar a) (hb : A.IsScalar b) (hc : A.IsScalar c)
    (h : A.sum a b = A.sum a c) : b = c := by
  have hn := A.neg_scalar ha
  have e : ∀ x, A.IsScalar x → A.sum (A.neg a) (A.sum a x) = x := by
    intro x hx
    rw [← A.sum_assoc hn ha hx, A.sum_comm hn ha, A.sum_neg ha, A.sum_zero_left hx]
  rw [← e b hb, ← e c hc, h]

namespace Space

variable (V : Space α)

/-- A vector: an atom not on `H`. -/
def IsVector (X : α) : Prop := IsLatAtom X ∧ ¬ X ≼ V.H

/-- The direction of the line `X ⋎ Y`: its intersection with `H`. -/
def dir (X Y : α) : α := (X ⋎ Y) ⋏ V.H

/-- The fourth vertex of the parallelogram on `o`, `X` and `Y`. -/
def par (X Y : α) : α := (X ⋎ V.dir V.o Y) ⋏ (Y ⋎ V.dir V.o X)

/-- `o` is a vector. -/
theorem o_vector : V.IsVector V.o := ⟨V.ho, V.hoH⟩

/-- **A line through a point outside `H` meets `H` in one point.** If the atom `t` lies on
`(X ⋎ Y) ⋏ H`, that intersection is `t`: a second atom `t′ ≠ t` below it would give
`X ⋎ Y = t ⋎ t′ ≼ H`. -/
theorem H_meet_point [AC α] {X Y t : α} (hX : IsLatAtom X) (hY : IsLatAtom Y)
    (hXH : ¬ X ≼ V.H) (ht : IsLatAtom t) (htm : t ≼ (X ⋎ Y) ⋏ V.H) :
    (X ⋎ Y) ⋏ V.H = t := by
  apply Classical.byContradiction
  intro hne
  have hnle : ¬ (X ⋎ Y) ⋏ V.H ≼ t := fun h ↦ hne (rle_antisymm _ _ h htm)
  obtain ⟨t', ht', ht'm, ht't⟩ := AC.atomistic _ _ hnle
  have htt : t ≠ t' := by intro e; apply ht't; rw [← e]; exact rle_refl _
  -- `t ⋎ t′ = X ⋎ Y`
  have l := line_unique ht ht' hX hY htt (rle_trans _ _ _ htm (meet_rle_left _ _))
    (rle_trans _ _ _ ht'm (meet_rle_left _ _))
  apply hXH
  refine rle_trans _ _ _ (rle_join_left X Y) ?_
  rw [← l]
  exact join_rle _ _ _ (rle_trans _ _ _ htm (meet_rle_right _ _))
    (rle_trans _ _ _ ht'm (meet_rle_right _ _))

/-- The direction of a line through a vector is an atom. -/
theorem dir_atom [AC α] {X Y : α} (hX : V.IsVector X) (hY : IsLatAtom Y) (hXY : X ≠ Y) :
    IsLatAtom (V.dir X Y) := by
  obtain ⟨t, ht, htm⟩ := atom_le (V.meets X Y hX.1 hY hXY)
  unfold dir
  rwa [V.H_meet_point hX.1 hY hX.2 ht htm]

/-- The direction differs from `X` (it lies on `H`, `X` does not). -/
theorem dir_ne [AC α] {X Y : α} (hX : V.IsVector X) : X ≠ V.dir X Y := by
  intro h; apply hX.2; rw [h]; exact meet_rle_right _ _

/-- **`X ⋎ dir X Y = X ⋎ Y`**: a line is spanned by a point and its direction. -/
theorem dir_line [AC α] {X Y : α} (hX : V.IsVector X) (hY : IsLatAtom Y) (hXY : X ≠ Y) :
    X ⋎ V.dir X Y = X ⋎ Y :=
  line_unique hX.1 (V.dir_atom hX hY hXY) hX.1 hY (V.dir_ne hX)
    (rle_join_left _ _) (meet_rle_left _ _)

/-- If the atom `R` lies on `H` and on the line `X ⋎ Y`, then `R` is its direction. -/
theorem dir_is [AC α] {X Y R : α} (hX : V.IsVector X) (hY : IsLatAtom Y)
    (hR : IsLatAtom R) (hRH : R ≼ V.H) (hRm : R ≼ X ⋎ Y) : V.dir X Y = R :=
  V.H_meet_point hX.1 hY hX.2 hR (rle_meet _ _ _ hRm hRH)

/-- **The parallelogram is symmetric**: `par X Y = par Y X`. -/
theorem par_symm (X Y : α) : V.par X Y = V.par Y X := meet_comm' _ _

/-- **The fourth vertex of the parallelogram.** For vectors `X ≠ o` and `Y` not on `o ⋎ X`,
`S = par X Y` is a vector different from `X` and `Y`, and opposite sides are parallel:
`X ⋎ S` has the direction of `oY`, and `Y ⋎ S` that of `oX`.

With `U = dir o X` and `W = dir o Y` (`U ≠ W`), the lines `X ⋎ W` and `Y ⋎ U` are distinct
and lie in the plane `o ⋎ X ⋎ Y`, so they meet in an atom `S`. If `S` were on `H`, it would
be both `W` and `U`. -/
theorem par_facts [AC α] {X Y : α} (hX : V.IsVector X) (hY : V.IsVector Y)
    (hXo : X ≠ V.o) (hYl : ¬ Y ≼ V.o ⋎ X) :
    V.IsVector (V.par X Y) ∧ V.par X Y ≠ X ∧ V.par X Y ≠ Y ∧
      V.dir X (V.par X Y) = V.dir V.o Y ∧
      V.dir Y (V.par X Y) = V.dir V.o X := by
  have hYo : Y ≠ V.o := by intro h; apply hYl; rw [h]; exact rle_join_left _ _
  have hoX : V.o ≠ X := fun h ↦ hXo h.symm
  have hoY : V.o ≠ Y := fun h ↦ hYo h.symm
  unfold par
  -- `U = dir o X` and `W = dir o Y`.
  have hU := V.dir_atom V.o_vector hX.1 hoX
  have hW := V.dir_atom V.o_vector hY.1 hoY
  have hUH : V.dir V.o X ≼ V.H := meet_rle_right _ _
  have hWH : V.dir V.o Y ≼ V.H := meet_rle_right _ _
  have lU := V.dir_line V.o_vector hX.1 hoX
  have lW := V.dir_line V.o_vector hY.1 hoY
  generalize V.dir V.o X = U at hU hUH lU ⊢
  generalize V.dir V.o Y = W at hW hWH lW ⊢
  have hUW : U ≠ W := by
    intro h; apply hYl; rw [← lU, h, lW]; exact rle_join_right _ _
  have hXW : X ≠ W := by intro h; apply hX.2; rw [h]; exact hWH
  have hYU : Y ≠ U := by intro h; apply hY.2; rw [h]; exact hUH
  have hXU : X ≠ U := by intro h; apply hX.2; rw [h]; exact hUH
  have hYW : Y ≠ W := by intro h; apply hY.2; rw [h]; exact hWH
  -- The lines through a vector and a direction.
  have lYW : Y ⋎ W = V.o ⋎ W :=
    line_unique hY.1 hW V.ho hW hYW (by rw [lW]; exact rle_join_right _ _) (rle_join_right _ _)
  have lXU : X ⋎ U = V.o ⋎ U :=
    line_unique hX.1 hU V.ho hU hXU (by rw [lU]; exact rle_join_right _ _) (rle_join_right _ _)
  -- The lines `X ⋎ W` and `Y ⋎ U` are distinct.
  have hne : X ⋎ W ≠ Y ⋎ U := by
    intro h
    have hU1 : U ≼ X ⋎ W := by rw [h]; exact rle_join_right _ _
    have l := line_unique hU hW hX.1 hW hUW hU1 (rle_join_right _ _)
    apply hX.2
    refine rle_trans _ _ _ (rle_join_left X W) ?_
    rw [← l]; exact join_rle _ _ _ hUH hWH
  -- They meet: `X` lies in the plane `W ⋎ (Y ⋎ U)`.
  have hoP : V.o ≼ W ⋎ (Y ⋎ U) := by
    have h1 : V.o ≼ Y ⋎ W := by rw [lYW]; exact rle_join_left _ _
    exact rle_trans _ _ _ h1 (join_rle _ _ _
      (rle_trans _ _ _ (rle_join_left Y U) (rle_join_right _ _)) (rle_join_left _ _))
  have hXP : X ≼ W ⋎ (Y ⋎ U) := by
    have h1 : X ≼ V.o ⋎ U := by rw [lU]; exact rle_join_right _ _
    exact rle_trans _ _ _ h1 (join_rle _ _ _ hoP
      (rle_trans _ _ _ (rle_join_right Y U) (rle_join_right _ _)))
  have h0 := intersection hX.1 hW hXW hXP
  have hS := meet_point_atom hX.1 hW hY.1 hU hne h0
  have hS1 : (X ⋎ W) ⋏ (Y ⋎ U) ≼ X ⋎ W := meet_rle_left _ _
  have hS2 : (X ⋎ W) ⋏ (Y ⋎ U) ≼ Y ⋎ U := meet_rle_right _ _
  generalize (X ⋎ W) ⋏ (Y ⋎ U) = S at hS hS1 hS2 ⊢
  -- `S` does not lie on `H`.
  have hSH : ¬ S ≼ V.H := by
    intro h
    have e1 := V.dir_is hX hW hS h hS1
    have e2 := V.dir_is hX hW hW hWH (rle_join_right _ _)
    have e3 := V.dir_is hY hU hS h hS2
    have e4 := V.dir_is hY hU hU hUH (rle_join_right _ _)
    apply hUW; rw [← e4, e3, ← e1, e2]
  -- `S ≠ X`: otherwise `Y ⋎ U = X ⋎ U = o ⋎ X`.
  have hSX : S ≠ X := by
    intro h
    rw [h] at hS2
    have l := line_unique hX.1 hU hY.1 hU hXU hS2 (rle_join_right _ _)
    apply hYl
    rw [← lU, ← lXU, l]; exact rle_join_left _ _
  have hSY : S ≠ Y := by
    intro h
    rw [h] at hS1
    have l := line_unique hY.1 hW hX.1 hW hYW hS1 (rle_join_right _ _)
    apply hYl
    have hX1 : X ≼ V.o ⋎ W := by rw [← lYW, l]; exact rle_join_left _ _
    -- so `o ⋎ X = o ⋎ W = o ⋎ Y`
    have l3 := line_unique V.ho hX.1 V.ho hW hoX (rle_join_left _ _) hX1
    rw [l3, lW]; exact rle_join_right _ _
  refine ⟨⟨hS, hSH⟩, hSX, hSY, ?_, ?_⟩
  · -- `X ⋎ S = X ⋎ W`, with direction `W`
    have l := line_unique hX.1 hS hX.1 hW (fun h ↦ hSX h.symm) (rle_join_left _ _) hS1
    unfold dir; rw [l]
    exact V.dir_is hX hW hW hWH (rle_join_right _ _)
  · have l := line_unique hY.1 hS hY.1 hU (fun h ↦ hSY h.symm) (rle_join_left _ _) hS2
    unfold dir; rw [l]
    exact V.dir_is hY hU hU hUH (rle_join_right _ _)

/-! ### The sum of two vectors -/

/-- **There is a vector outside every line `o ⋎ X`.** Take an atom `q` outside the line
(`DimThree`); if `q` lies on `H`, take a third point `c` of `o ⋎ q` instead. -/
theorem vector_outside [AC α] [ThirdAtom α] [DimThree α] {X : α} (hX : IsLatAtom X) :
    ∃ Z, V.IsVector Z ∧ ¬ Z ≼ V.o ⋎ X := by
  obtain ⟨q, hq, hqn⟩ := DimThree.outside V.o X V.o V.ho hX V.ho
  have hql : ¬ q ≼ V.o ⋎ X := fun h ↦ hqn (rle_trans _ _ _ h (rle_join_left _ _))
  rcases Classical.em (q ≼ V.H) with hqH | hqH
  · have hoq : V.o ≠ q := by intro h; apply V.hoH; rw [h]; exact hqH
    obtain ⟨c, hc, hcl, hco, hcq⟩ := ThirdAtom.third V.o q V.ho hq hoq
    -- `o ⋎ c = o ⋎ q`
    have l1 := line_unique V.ho hc V.ho hq (fun h ↦ hco h.symm) (rle_join_left _ _) hcl
    refine ⟨c, ⟨hc, ?_⟩, ?_⟩
    · intro hcH
      have l2 := line_unique hc hq V.ho hq hcq hcl (rle_join_right _ _)
      apply V.hoH
      refine rle_trans _ _ _ (rle_join_left V.o q) ?_
      rw [← l2]; exact join_rle _ _ _ hcH hqH
    · intro hcX
      have l3 := line_unique V.ho hc V.ho hX (fun h ↦ hco h.symm) (rle_join_left _ _) hcX
      apply hql; rw [← l3, l1]; exact rle_join_right _ _
  · exact ⟨q, ⟨hq, hqH⟩, hql⟩

/-- The line through `o` and the direction of `oX` is `o ⋎ X`. -/
theorem line_o [AC α] {X : α} (hX : V.IsVector X) (hXo : X ≠ V.o) :
    V.o ⋎ V.dir V.o X = V.o ⋎ X :=
  V.dir_line V.o_vector hX.1 (fun h ↦ hXo h.symm)

/-- A point `Z` outside `o ⋎ X` is not `o`. -/
theorem outside_ne_o {X Z : α} (hZl : ¬ Z ≼ V.o ⋎ X) : Z ≠ V.o := by
  intro h; apply hZl; rw [h]; exact rle_join_left _ _

/-- **The frame of the line `o ⋎ X` with auxiliary point `Z`**: `ℓ = o ⋎ X`,
`u = dir o X` (the point at infinity of `ℓ`), `w = dir o Z` and `P = Z`. The line at
infinity `u ⋎ w` lies in `H`. -/
def frame [AC α] {X Z : α} (hX : V.IsVector X) (hXo : X ≠ V.o) (hZ : V.IsVector Z)
    (hZl : ¬ Z ≼ V.o ⋎ X) : Frame α where
  o := V.o
  u := V.dir V.o X
  w := V.dir V.o Z
  P := Z
  ho := V.ho
  hu := V.dir_atom V.o_vector hX.1 (fun h ↦ hXo h.symm)
  hw := V.dir_atom V.o_vector hZ.1 (fun h ↦ V.outside_ne_o hZl h.symm)
  hP := hZ.1
  hou := V.dir_ne V.o_vector
  hwl := by
    rw [V.line_o hX hXo]
    intro h
    have hw := V.dir_atom V.o_vector hZ.1 (fun h ↦ V.outside_ne_o hZl h.symm)
    have l := line_unique V.ho hw V.ho hX.1 (V.dir_ne V.o_vector) (rle_join_left _ _) h
    apply hZl
    rw [← l, V.line_o hZ (V.outside_ne_o hZl)]; exact rle_join_right _ _
  hPl := by rw [V.line_o hX hXo]; exact hZl
  hPm := fun h ↦
    hZ.2 (rle_trans _ _ _ h (join_rle _ _ _ (meet_rle_right _ _) (meet_rle_right _ _)))
  hPv := by
    have h1 : Z ≼ V.o ⋎ V.dir V.o Z := by
      rw [V.line_o hZ (V.outside_ne_o hZl)]; exact rle_join_right _ _
    exact rle_trans _ _ _ h1 (join_rle _ _ _
      (rle_trans _ _ _ (rle_join_left V.o (V.dir V.o X)) (rle_join_left _ _))
      (rle_join_right _ _))

/-- A vector `Y` on `o ⋎ X` is a scalar of the frame. -/
theorem scalar_on [AC α] {X Z Y : α} (hX : V.IsVector X) (hXo : X ≠ V.o)
    (hZ : V.IsVector Z) (hZl : ¬ Z ≼ V.o ⋎ X) (hY : V.IsVector Y) (hYl : Y ≼ V.o ⋎ X) :
    (V.frame hX hXo hZ hZl).IsScalar Y := by
  refine ⟨hY.1, ?_, ?_⟩
  · show Y ≼ V.o ⋎ V.dir V.o X
    rwa [V.line_o hX hXo]
  · show Y ≠ V.dir V.o X
    intro h; apply hY.2; rw [h]; exact meet_rle_right _ _

/-- Conversely, a scalar of the frame is a vector on `o ⋎ X`. -/
theorem vector_of_scalar [AC α] {X Z S : α} (hX : V.IsVector X) (hXo : X ≠ V.o)
    (hZ : V.IsVector Z) (hZl : ¬ Z ≼ V.o ⋎ X) (hS : (V.frame hX hXo hZ hZl).IsScalar S) :
    V.IsVector S ∧ S ≼ V.o ⋎ X := by
  have hSl : S ≼ V.o ⋎ X := by rw [← V.line_o hX hXo]; exact hS.2.1
  refine ⟨⟨hS.1, fun h ↦ hS.2.2 ?_⟩, hSl⟩
  exact (V.dir_is V.o_vector hX.1 hS.1 h hSl).symm

open Classical in
/-- **The sum on a line through `o`**, with a chosen auxiliary point `Z`. -/
noncomputable def lineSum [AC α] (X Y : α) : α :=
  if h : V.IsVector X ∧ X ≠ V.o ∧ ∃ Z, V.IsVector Z ∧ ¬ Z ≼ V.o ⋎ X then
    (V.frame h.1 h.2.1 (Classical.choose_spec h.2.2).1 (Classical.choose_spec h.2.2).2).sum X Y
  else 𝟎

/-- **The choice of `Z` does not matter**: `lineSum X Y` is the sum in the frame with any
auxiliary point `Z` outside `o ⋎ X`, by `sum_indep` (both frames have the same `o`, `u`). -/
theorem lineSum_eq [AC α] [ThirdAtom α] [DimThree α] {X Z Y : α}
    (hX : V.IsVector X) (hXo : X ≠ V.o) (hZ : V.IsVector Z) (hZl : ¬ Z ≼ V.o ⋎ X)
    (hY : V.IsVector Y) (hYl : Y ≼ V.o ⋎ X) :
    V.lineSum X Y = (V.frame hX hXo hZ hZl).sum X Y := by
  unfold lineSum
  split
  · rename_i h
    have hZ' := (Classical.choose_spec h.2.2).1
    have hZl' := (Classical.choose_spec h.2.2).2
    exact (V.frame h.1 h.2.1 hZ' hZl').sum_indep (V.frame hX hXo hZ hZl) rfl rfl
      (V.scalar_on h.1 h.2.1 hZ' hZl' hX (rle_join_right _ _))
      (V.scalar_on h.1 h.2.1 hZ' hZl' hY hYl)
  · rename_i h
    exact absurd ⟨hX, hXo, Z, hZ, hZl⟩ h

open Classical in
/-- **The sum of two vectors**: `o + Y = Y`; on a line with `o` the sum of the frame;
otherwise the parallelogram. -/
noncomputable def vadd [AC α] (X Y : α) : α :=
  if X = V.o then Y else if Y ≼ V.o ⋎ X then V.lineSum X Y else V.par X Y

/-- `o + Y = Y`. -/
theorem vadd_o_left [AC α] (Y : α) : V.vadd V.o Y = Y := by
  unfold vadd
  split
  next => rfl
  next h => exact absurd rfl h

/-- On a line with `o`: the sum of the frame. -/
theorem vadd_line [AC α] {X Y : α} (hXo : X ≠ V.o) (hYl : Y ≼ V.o ⋎ X) :
    V.vadd X Y = V.lineSum X Y := by
  unfold vadd
  split
  next h => exact absurd h hXo
  next => rfl

/-- Not on a line with `o`: the parallelogram. -/
theorem vadd_par [AC α] {X Y : α} (hXo : X ≠ V.o) (hYl : ¬ Y ≼ V.o ⋎ X) :
    V.vadd X Y = V.par X Y := by
  unfold vadd
  split
  next h => exact absurd h hXo
  next => rfl

/-- **The sum of two vectors is a vector.** -/
theorem vadd_vector [AC α] [ThirdAtom α] [DimThree α] {X Y : α}
    (hX : V.IsVector X) (hY : V.IsVector Y) : V.IsVector (V.vadd X Y) := by
  rcases Classical.em (X = V.o) with hXo | hXo
  · rw [hXo, V.vadd_o_left]; exact hY
  rcases Classical.em (Y ≼ V.o ⋎ X) with hYl | hYl
  · obtain ⟨Z, hZ, hZl⟩ := V.vector_outside hX.1
    rw [V.vadd_line hXo hYl, V.lineSum_eq hX hXo hZ hZl hY hYl]
    exact (V.vector_of_scalar hX hXo hZ hZl ((V.frame hX hXo hZ hZl).sum_scalar
      (V.scalar_on hX hXo hZ hZl hX (rle_join_right _ _))
      (V.scalar_on hX hXo hZ hZl hY hYl))).1
  · rw [V.vadd_par hXo hYl]
    exact (V.par_facts hX hY hXo hYl).1

/-- **`X + o = X`**: on the line `o ⋎ X` this is `sum_zero_right`. -/
theorem vadd_o_right [AC α] [ThirdAtom α] [DimThree α] {X : α} (hX : V.IsVector X) :
    V.vadd X V.o = X := by
  rcases Classical.em (X = V.o) with hXo | hXo
  · rw [hXo, V.vadd_o_left]
  obtain ⟨Z, hZ, hZl⟩ := V.vector_outside hX.1
  rw [V.vadd_line hXo (rle_join_left _ _),
    V.lineSum_eq hX hXo hZ hZl V.o_vector (rle_join_left _ _)]
  exact (V.frame hX hXo hZ hZl).sum_zero_right
    (V.scalar_on hX hXo hZ hZl hX (rle_join_right _ _))

/-- **The sum is commutative: `X + Y = Y + X`.** On a line `o ⋎ X = o ⋎ Y` use the same
auxiliary point for both frames, `sum_comm` and `sum_indep`; otherwise `par_symm`. -/
theorem vadd_comm' [AC α] [ThirdAtom α] [DimThree α] {X Y : α}
    (hX : V.IsVector X) (hY : V.IsVector Y) : V.vadd X Y = V.vadd Y X := by
  rcases Classical.em (X = V.o) with hXo | hXo
  · rw [hXo, V.vadd_o_left, V.vadd_o_right hY]
  rcases Classical.em (Y = V.o) with hYo | hYo
  · rw [hYo, V.vadd_o_left, V.vadd_o_right hX]
  rcases Classical.em (Y ≼ V.o ⋎ X) with hYl | hYl
  · -- `o ⋎ Y = o ⋎ X`
    have l := line_unique V.ho hY.1 V.ho hX.1 (fun h ↦ hYo h.symm) (rle_join_left _ _) hYl
    have hXl : X ≼ V.o ⋎ Y := by rw [l]; exact rle_join_right _ _
    obtain ⟨Z, hZ, hZl⟩ := V.vector_outside hX.1
    have hZl' : ¬ Z ≼ V.o ⋎ Y := by rw [l]; exact hZl
    rw [V.vadd_line hXo hYl, V.vadd_line hYo hXl, V.lineSum_eq hX hXo hZ hZl hY hYl,
      V.lineSum_eq hY hYo hZ hZl' hX hXl,
      (V.frame hX hXo hZ hZl).sum_comm (V.scalar_on hX hXo hZ hZl hX (rle_join_right _ _))
        (V.scalar_on hX hXo hZ hZl hY hYl)]
    -- Both frames have the same point at infinity `u`.
    have hu : (V.frame hY hYo hZ hZl').u = (V.frame hX hXo hZ hZl).u := by
      show (V.o ⋎ Y) ⋏ V.H = (V.o ⋎ X) ⋏ V.H
      rw [l]
    exact (V.frame hX hXo hZ hZl).sum_indep (V.frame hY hYo hZ hZl') rfl hu
      (V.scalar_on hX hXo hZ hZl hY hYl) (V.scalar_on hX hXo hZ hZl hX (rle_join_right _ _))
  · -- Not on one line: `X` does not lie on `o ⋎ Y` either.
    have hXl : ¬ X ≼ V.o ⋎ Y := by
      intro h
      have l := line_unique V.ho hX.1 V.ho hY.1 (fun h ↦ hXo h.symm) (rle_join_left _ _) h
      apply hYl; rw [l]; exact rle_join_right _ _
    rw [V.vadd_par hXo hYl, V.vadd_par hYo hXl, V.par_symm]

/-! ### Directions -/

/-- The direction is symmetric. -/
theorem dir_symm (X Y : α) : V.dir X Y = V.dir Y X := by
  unfold dir; rw [join_comm' X Y]

/-- If `Y ≠ X` lies on the line through `X` with direction `R` (`R` on `H`), then `R` is
the direction of `X ⋎ Y`. -/
theorem dir_through [AC α] {X Y R : α} (hX : V.IsVector X) (hY : IsLatAtom Y)
    (hR : IsLatAtom R) (hRH : R ≼ V.H) (hYX : Y ≠ X) (h : Y ≼ X ⋎ R) : V.dir X Y = R := by
  apply V.dir_is hX hY hR hRH
  rw [join_comm' X Y]; exact exchange hY hX.1 hR hYX h

/-- `Y` lies on the line through `X` with the direction of `X ⋎ Y`. -/
theorem on_dir [AC α] {X Y : α} (hX : V.IsVector X) (hY : IsLatAtom Y) (hXY : X ≠ Y) :
    Y ≼ X ⋎ V.dir X Y := by
  rw [V.dir_line hX hY hXY]; exact rle_join_right _ _

/-- Two distinct points of a line `c ⋎ d` have the direction of that line. -/
theorem dir_line_eq [AC α] {X Y c d : α} (hX : V.IsVector X) (hY : IsLatAtom Y)
    (hc : IsLatAtom c) (hd : IsLatAtom d) (hXY : X ≠ Y) (hXm : X ≼ c ⋎ d) (hYm : Y ≼ c ⋎ d) :
    V.dir X Y = (c ⋎ d) ⋏ V.H := by
  unfold dir; rw [line_unique hX.1 hY hc hd hXY hXm hYm]

/-- The line through `X` with direction `R` has direction `R`. -/
theorem line_dir [AC α] {X R : α} (hX : V.IsVector X) (hR : IsLatAtom R) (hRH : R ≼ V.H) :
    (X ⋎ R) ⋏ V.H = R :=
  V.dir_is hX hR hR hRH (rle_join_right _ _)

/-- **Two lines through `X` with different directions** have only `X` in common. -/
theorem two_dirs [AC α] {X R₁ R₂ T : α} (hX : V.IsVector X) (hR₁ : IsLatAtom R₁)
    (hR₂ : IsLatAtom R₂) (hR₁H : R₁ ≼ V.H) (hR₂H : R₂ ≼ V.H) (hne : R₁ ≠ R₂) (hT : IsLatAtom T)
    (h1 : T ≼ X ⋎ R₁) (h2 : T ≼ X ⋎ R₂) : T = X := by
  apply Classical.byContradiction; intro hTX
  have l1 := line_unique hT hX.1 hX.1 hR₁ hTX h1 (rle_join_left _ _)
  have l2 := line_unique hT hX.1 hX.1 hR₂ hTX h2 (rle_join_left _ _)
  have hR2 : R₂ ≼ X ⋎ R₁ := by rw [← l1, l2]; exact rle_join_right _ _
  have l3 := line_unique hR₁ hR₂ hX.1 hR₁ hne (rle_join_right _ _) hR2
  apply hX.2
  refine rle_trans _ _ _ (rle_join_left X R₁) ?_
  rw [← l3]; exact join_rle _ _ _ hR₁H hR₂H

/-- A point of `H` in the plane `o ⋎ u ⋎ w` (`u`, `w` on `H`) lies on `u ⋎ w`: the plane
meets `H` in the line `u ⋎ w`. -/
theorem H_mem_plane [AC α] {u w R : α} (hRH : R ≼ V.H) (huH : u ≼ V.H)
    (hwH : w ≼ V.H) (hRv : R ≼ V.o ⋎ u ⋎ w) : R ≼ u ⋎ w := by
  apply Classical.byContradiction; intro hn
  have hRv' : R ≼ (u ⋎ w) ⋎ V.o := rle_trans _ _ _ hRv (join_rle _ _ _ (join_rle _ _ _
    (rle_join_right _ _) (rle_trans _ _ _ (rle_join_left u w) (rle_join_left _ _)))
    (rle_trans _ _ _ (rle_join_right u w) (rle_join_left _ _)))
  have e := exchange_alg V.ho hRv' hn
  apply V.hoH
  have h1 : V.o ≼ (u ⋎ w) ⋎ R := by rw [e]; exact rle_join_right _ _
  exact rle_trans _ _ _ h1 (join_rle _ _ _ (join_rle _ _ _ huH hwH) hRH)

/-! ### The frame of a line, in terms of the space -/

/-- In `frame`, the direction of a scalar `x` is the direction of `x ⋎ Z`. -/
theorem frame_dir [AC α] {X Z x : α} (hX : V.IsVector X) (hXo : X ≠ V.o)
    (hZ : V.IsVector Z) (hZl : ¬ Z ≼ V.o ⋎ X) (hx : V.IsVector x) (hxl : x ≼ V.o ⋎ X) :
    (V.frame hX hXo hZ hZl).dir x = V.dir x Z := by
  have hxZ : x ≠ Z := by intro h; apply hZl; rw [← h]; exact hxl
  have hD := V.dir_atom hx hZ.1 hxZ
  have hDH : V.dir x Z ≼ V.H := meet_rle_right _ _
  have hDm : V.dir x Z ≼ x ⋎ Z := meet_rle_left _ _
  have hU := V.dir_atom V.o_vector hX.1 (fun h ↦ hXo h.symm)
  have hW := V.dir_atom V.o_vector hZ.1 (fun h ↦ V.outside_ne_o hZl h.symm)
  -- `x` and `Z` lie in the plane `o ⋎ u ⋎ w`
  have hxv : x ≼ V.o ⋎ V.dir V.o X ⋎ V.dir V.o Z := by
    have h1 : x ≼ V.o ⋎ V.dir V.o X := by rw [V.line_o hX hXo]; exact hxl
    exact rle_trans _ _ _ h1 (rle_join_left _ _)
  have hZv : Z ≼ V.o ⋎ V.dir V.o X ⋎ V.dir V.o Z := (V.frame hX hXo hZ hZl).hPv
  have hDL := V.H_mem_plane hDH (meet_rle_right _ _) (meet_rle_right _ _)
    (rle_trans _ _ _ hDm (join_rle _ _ _ hxv hZv))
  have hne : x ⋎ Z ≠ V.dir V.o X ⋎ V.dir V.o Z := by
    intro h; apply hx.2
    refine rle_trans _ _ _ (rle_join_left x Z) ?_
    rw [h]; exact join_rle _ _ _ (meet_rle_right _ _) (meet_rle_right _ _)
  exact meet_point_lines hx.1 hZ.1 hU hW hD hne (rle_meet _ _ _ hDm hDL)

/-- In `frame`, the auxiliary point of `y ≠ o` is the parallelogram vertex `par y Z`. -/
theorem frame_aux [AC α] {X Z y : α} (hX : V.IsVector X) (hXo : X ≠ V.o)
    (hZ : V.IsVector Z) (hZl : ¬ Z ≼ V.o ⋎ X) (hy : V.IsVector y) (hyo : y ≠ V.o)
    (hyl : y ≼ V.o ⋎ X) :
    (V.frame hX hXo hZ hZl).aux y = V.par y Z := by
  have e1 := V.frame_dir hX hXo hZ hZl V.o_vector (rle_join_left _ _)
  have e2 : V.dir V.o y = V.dir V.o X :=
    V.dir_line_eq V.o_vector hy.1 V.ho hX.1 (fun h ↦ hyo h.symm) (rle_join_left _ _) hyl
  show (y ⋎ (V.frame hX hXo hZ hZl).dir V.o) ⋏ (Z ⋎ V.dir V.o X) =
    (y ⋎ V.dir V.o Z) ⋏ (Z ⋎ V.dir V.o y)
  rw [e1, e2]

/-- **The sum on a line, in terms of the space.** For `Y ≠ o` on `o ⋎ X` and an auxiliary
point `Z` outside the line, `X + Y = (par Y Z ⋎ dir X Z) ⋏ (o ⋎ X)`: the line through
`Y + Z` parallel to `XZ`, intersected with `o ⋎ X`. -/
theorem lineSum_formula [AC α] [ThirdAtom α] [DimThree α] {X Z Y : α}
    (hX : V.IsVector X) (hXo : X ≠ V.o) (hZ : V.IsVector Z) (hZl : ¬ Z ≼ V.o ⋎ X)
    (hY : V.IsVector Y) (hYo : Y ≠ V.o) (hYl : Y ≼ V.o ⋎ X) :
    V.lineSum X Y = (V.par Y Z ⋎ V.dir X Z) ⋏ (V.o ⋎ X) := by
  rw [V.lineSum_eq hX hXo hZ hZl hY hYl]
  show ((V.frame hX hXo hZ hZl).aux Y ⋎ (V.frame hX hXo hZ hZl).dir X) ⋏
    (V.o ⋎ V.dir V.o X) = _
  rw [V.frame_aux hX hXo hZ hZl hY hYo hYl,
    V.frame_dir hX hXo hZ hZl hX (rle_join_right _ _), V.line_o hX hXo]

/-- The sum of two vectors on `o ⋎ X` lies on `o ⋎ X`. -/
theorem vadd_line_on [AC α] [ThirdAtom α] [DimThree α] {X Y : α} (hX : V.IsVector X)
    (hXo : X ≠ V.o) (hY : V.IsVector Y) (hYl : Y ≼ V.o ⋎ X) : V.vadd X Y ≼ V.o ⋎ X := by
  obtain ⟨Z, hZ, hZl⟩ := V.vector_outside hX.1
  rw [V.vadd_line hXo hYl, V.lineSum_eq hX hXo hZ hZl hY hYl]
  exact (V.vector_of_scalar hX hXo hZ hZl ((V.frame hX hXo hZ hZl).sum_scalar
    (V.scalar_on hX hXo hZ hZl hX (rle_join_right _ _))
    (V.scalar_on hX hXo hZ hZl hY hYl))).2

/-! ### Translations preserve directions -/

/-- Translation, case `P = o`: `A ≠ A + Q`, and `A ⋎ (A + Q)` is parallel to `oQ`. -/
theorem shiftT_o [AC α] [ThirdAtom α] [DimThree α] {A Q : α} (hA : V.IsVector A)
    (hAo : A ≠ V.o) (hQ : V.IsVector Q) (hQo : Q ≠ V.o) :
    A ≠ V.vadd A Q ∧ V.dir A (V.vadd A Q) = V.dir V.o Q := by
  rcases Classical.em (Q ≼ V.o ⋎ A) with hQl | hQl
  · -- `Q` on `o ⋎ A`: everything lies on that line.
    obtain ⟨Z, hZ, hZl⟩ := V.vector_outside hA.1
    have hAg := V.scalar_on hA hAo hZ hZl hA (rle_join_right _ _)
    have hQg := V.scalar_on hA hAo hZ hZl hQ hQl
    rw [V.vadd_line hAo hQl, V.lineSum_eq hA hAo hZ hZl hQ hQl]
    have hS := V.vector_of_scalar hA hAo hZ hZl ((V.frame hA hAo hZ hZl).sum_scalar hAg hQg)
    have hne : A ≠ (V.frame hA hAo hZ hZl).sum A Q :=
      fun h ↦ hQo ((V.frame hA hAo hZ hZl).sum_cancel hAg hQg h.symm)
    refine ⟨hne, ?_⟩
    rw [V.dir_line_eq hA hS.1.1 V.ho hA.1 hne (rle_join_right _ _) hS.2]
    exact (V.dir_line_eq V.o_vector hQ.1 V.ho hA.1 (fun h ↦ hQo h.symm)
      (rle_join_left _ _) hQl).symm
  · -- `Q` outside `o ⋎ A`: the parallelogram.
    rw [V.vadd_par hAo hQl]
    obtain ⟨_, hne, _, e, _⟩ := V.par_facts hA hQ hAo hQl
    exact ⟨fun h ↦ hne h.symm, e⟩

/-- Translation, case `P`, `Q` on `o ⋎ A`: everything lies on that line, and
`A + P ≠ A + Q` by cancellation (`sum_inj`). -/
theorem shiftT_on_line [AC α] [ThirdAtom α] [DimThree α] {A P Q : α}
    (hA : V.IsVector A) (hAo : A ≠ V.o) (hP : V.IsVector P) (hPl : P ≼ V.o ⋎ A)
    (hQ : V.IsVector Q) (hQl : Q ≼ V.o ⋎ A) (hPQ : P ≠ Q) :
    V.vadd A P ≠ V.vadd A Q ∧ V.dir (V.vadd A P) (V.vadd A Q) = V.dir P Q := by
  obtain ⟨Z, hZ, hZl⟩ := V.vector_outside hA.1
  have hAg := V.scalar_on hA hAo hZ hZl hA (rle_join_right _ _)
  have hPg := V.scalar_on hA hAo hZ hZl hP hPl
  have hQg := V.scalar_on hA hAo hZ hZl hQ hQl
  have hPs := V.vadd_line_on hA hAo hP hPl
  have hQs := V.vadd_line_on hA hAo hQ hQl
  have hne : V.vadd A P ≠ V.vadd A Q := by
    rw [V.vadd_line hAo hPl, V.vadd_line hAo hQl, V.lineSum_eq hA hAo hZ hZl hP hPl,
      V.lineSum_eq hA hAo hZ hZl hQ hQl]
    intro h; exact hPQ ((V.frame hA hAo hZ hZl).sum_inj hAg hPg hQg h)
  refine ⟨hne, ?_⟩
  rw [V.dir_line_eq (V.vadd_vector hA hP) (V.vadd_vector hA hQ).1 V.ho hA.1 hne hPs hQs,
    V.dir_line_eq hP hQ.1 V.ho hA.1 hPQ hPl hQl]

/-- Translation, case `P ≠ o` on `o ⋎ A` and `Q` outside. Computing `A + P = P + A` with
auxiliary point `Q` (`lineSum_formula`) shows that it lies on the line through `A + Q`
parallel to `PQ`. -/
theorem shiftT_line [AC α] [ThirdAtom α] [DimThree α] {A P Q : α}
    (hA : V.IsVector A) (hAo : A ≠ V.o) (hP : V.IsVector P) (hPo : P ≠ V.o)
    (hPl : P ≼ V.o ⋎ A) (hQ : V.IsVector Q) (hQl : ¬ Q ≼ V.o ⋎ A) :
    V.vadd A P ≠ V.vadd A Q ∧ V.dir (V.vadd A P) (V.vadd A Q) = V.dir P Q := by
  -- `o ⋎ P = o ⋎ A`
  have l := line_unique V.ho hP.1 V.ho hA.1 (fun h ↦ hPo h.symm) (rle_join_left _ _) hPl
  have hAl : A ≼ V.o ⋎ P := by rw [l]; exact rle_join_right _ _
  have hQl' : ¬ Q ≼ V.o ⋎ P := by rw [l]; exact hQl
  have hPQ : P ≠ Q := by intro h; apply hQl; rw [← h]; exact hPl
  have hD := V.dir_atom hP hQ.1 hPQ
  have hDH : V.dir P Q ≼ V.H := meet_rle_right _ _
  have hU := V.dir_atom V.o_vector hA.1 (fun h ↦ hAo h.symm)
  have hUl : V.dir V.o A ≼ V.o ⋎ A := meet_rle_left _ _
  -- `A + P` lies on `o ⋎ A` and on the line through `A + Q` parallel to `PQ`.
  have hSv := V.vadd_vector hA hP
  have hSl := V.vadd_line_on hA hAo hP hPl
  have hS1 : V.vadd A P ≼ V.par A Q ⋎ V.dir P Q := by
    rw [V.vadd_comm' hA hP, V.vadd_line hPo hAl, V.lineSum_formula hP hPo hQ hQl' hA hAo hAl]
    exact meet_rle_left _ _
  rw [V.vadd_par hAo hQl]
  obtain ⟨hQ', _, hQ'Q, _, eQ⟩ := V.par_facts hA hQ hAo hQl
  have hQ'2 : V.par A Q ≼ Q ⋎ V.dir V.o A := by
    rw [← eQ]; exact V.on_dir hQ hQ'.1 (fun h ↦ hQ'Q h.symm)
  generalize V.vadd A P = S at hSv hSl hS1 ⊢
  generalize V.par A Q = Q' at hQ' hQ'Q hQ'2 hS1 ⊢
  -- `Q′` is not on `o ⋎ A`: otherwise `Q′ ⋎ U = o ⋎ A` and `Q` would lie on it.
  have hQ'U : Q' ≠ V.dir V.o A := by
    intro h; apply hQ'.2; rw [h]; exact meet_rle_right _ _
  have hQ'l : ¬ Q' ≼ V.o ⋎ A := by
    intro h
    have l1 := line_unique hQ'.1 hU hQ.1 hU hQ'U hQ'2 (rle_join_right _ _)
    have l2 := line_unique hQ'.1 hU V.ho hA.1 hQ'U h hUl
    apply hQl; rw [← l2, l1]; exact rle_join_left _ _
  have hSQ' : S ≠ Q' := by intro h; apply hQ'l; rw [← h]; exact hSl
  refine ⟨hSQ', ?_⟩
  rw [V.dir_symm]
  exact V.dir_through hQ' hSv.1 hD hDH hSQ' hS1

/-- Translation, case `P`, `Q` outside `o ⋎ A`. With `U = dir o A`, `P′ = A + P` and
`Q′ = A + Q` (parallelograms):
* if `o`, `P`, `Q` are collinear, `P′` and `Q′` lie on the line through `A` parallel to `oP`;
* if `Q` lies on `P ⋎ U`, then `P′` and `Q′` lie on that line;
* otherwise apply **Desargues** to the triangles `P Q o` and `P′ Q′ A`, perspective from
  `U`: two pairs of sides meet on `H` (in the directions of `oP` and `oQ`), hence so does
  the third, so `PQ` and `P′Q′` are parallel. -/
theorem shiftT_outside [AC α] [ThirdAtom α] [DimThree α] {A P Q : α}
    (hA : V.IsVector A) (hAo : A ≠ V.o) (hP : V.IsVector P) (hPl : ¬ P ≼ V.o ⋎ A)
    (hQ : V.IsVector Q) (hQl : ¬ Q ≼ V.o ⋎ A) (hPQ : P ≠ Q) :
    V.vadd A P ≠ V.vadd A Q ∧ V.dir (V.vadd A P) (V.vadd A Q) = V.dir P Q := by
  rw [V.vadd_par hAo hPl, V.vadd_par hAo hQl]
  obtain ⟨hP', hP'A, hP'P, eP1, eP2⟩ := V.par_facts hA hP hAo hPl
  obtain ⟨hQ', hQ'A, hQ'Q, eQ1, eQ2⟩ := V.par_facts hA hQ hAo hQl
  have hPo : P ≠ V.o := by intro h; apply hPl; rw [h]; exact rle_join_left _ _
  have hQo : Q ≠ V.o := by intro h; apply hQl; rw [h]; exact rle_join_left _ _
  have hoA : V.o ≠ A := fun h ↦ hAo h.symm
  have hU := V.dir_atom V.o_vector hA.1 hoA
  have hUH : V.dir V.o A ≼ V.H := meet_rle_right _ _
  have hDP := V.dir_atom V.o_vector hP.1 (fun h ↦ hPo h.symm)
  have hDQ := V.dir_atom V.o_vector hQ.1 (fun h ↦ hQo h.symm)
  have hDPH : V.dir V.o P ≼ V.H := meet_rle_right _ _
  have hDQH : V.dir V.o Q ≼ V.H := meet_rle_right _ _
  have lU := V.line_o hA hAo
  have lP := V.line_o hP hPo
  have lQ := V.line_o hQ hQo
  -- The lines on which `P′` and `Q′` lie.
  have hP'1 : V.par A P ≼ A ⋎ V.dir V.o P := by
    rw [← eP1]; exact V.on_dir hA hP'.1 (fun h ↦ hP'A h.symm)
  have hQ'1 : V.par A Q ≼ A ⋎ V.dir V.o Q := by
    rw [← eQ1]; exact V.on_dir hA hQ'.1 (fun h ↦ hQ'A h.symm)
  have hP'2 : V.par A P ≼ P ⋎ V.dir V.o A := by
    rw [← eP2]; exact V.on_dir hP hP'.1 (fun h ↦ hP'P h.symm)
  have hQ'2 : V.par A Q ≼ Q ⋎ V.dir V.o A := by
    rw [← eQ2]; exact V.on_dir hQ hQ'.1 (fun h ↦ hQ'Q h.symm)
  generalize V.par A P = P' at hP' hP'A hP'P eP1 eP2 hP'1 hP'2 ⊢
  generalize V.par A Q = Q' at hQ' hQ'A hQ'Q eQ1 eQ2 hQ'1 hQ'2 ⊢
  have hP'U : P' ≠ V.dir V.o A := by intro h; apply hP'.2; rw [h]; exact hUH
  rcases Classical.em (Q ≼ V.o ⋎ P) with hQoP | hQoP
  · -- (i) `o`, `P`, `Q` collinear.
    have l1 :=
      line_unique V.ho hQ.1 V.ho hP.1 (fun h ↦ hQo h.symm) (rle_join_left _ _) hQoP
    have eD : V.dir V.o Q = V.dir V.o P := by unfold dir; rw [l1]
    rw [eD] at hQ'1
    have e1 : V.dir P Q = V.dir V.o P :=
      V.dir_line_eq hP hQ.1 V.ho hP.1 hPQ (rle_join_right _ _) hQoP
    have hne : P' ≠ Q' := by
      intro h
      have l2 := line_unique hP'.1 hU hP.1 hU hP'U hP'2 (rle_join_right _ _)
      have l3 :=
        line_unique hP'.1 hU hQ.1 hU hP'U (by rw [h]; exact hQ'2) (rle_join_right _ _)
      have hQPU : Q ≼ P ⋎ V.dir V.o A := by rw [← l2, l3]; exact rle_join_left _ _
      -- then `P ⋎ Q = P ⋎ U = o ⋎ P`, so `U` is on `o ⋎ P` and `P` on `o ⋎ A`
      have l4 := line_unique hP.1 hQ.1 hP.1 hU hPQ (rle_join_left _ _) hQPU
      have l5 := line_unique hP.1 hQ.1 V.ho hP.1 hPQ (rle_join_right _ _) hQoP
      have hUoP : V.dir V.o A ≼ V.o ⋎ P := by rw [← l5, l4]; exact rle_join_right _ _
      have l6 :=
        line_unique V.ho hU V.ho hP.1 (V.dir_ne V.o_vector) (rle_join_left _ _) hUoP
      apply hPl; rw [← lU, l6]; exact rle_join_right _ _
    refine ⟨hne, ?_⟩
    rw [e1, V.dir_line_eq hP' hQ'.1 hA.1 hDP hne hP'1 hQ'1, V.line_dir hA hDP hDPH]
  -- In the other cases the directions of `oP` and `oQ` differ.
  have hDne : V.dir V.o P ≠ V.dir V.o Q := by
    intro h; apply hQoP; rw [← lP, h, lQ]; exact rle_join_right _ _
  have hne : P' ≠ Q' := by
    intro h
    exact hP'A (V.two_dirs hA hDP hDQ hDPH hDQH hDne hP'.1 hP'1 (by rw [h]; exact hQ'1))
  refine ⟨hne, ?_⟩
  rcases Classical.em (Q ≼ P ⋎ V.dir V.o A) with hQPU | hQPU
  · -- (ii) `Q` on the line through `P` parallel to `oA`.
    have hQU : Q ≠ V.dir V.o A := by intro h; apply hQ.2; rw [h]; exact hUH
    have e1 := V.dir_through hP hQ.1 hU hUH (fun h ↦ hPQ h.symm) hQPU
    have l := line_unique hQ.1 hU hP.1 hU hQU hQPU (rle_join_right _ _)
    rw [e1, V.dir_line_eq hP' hQ'.1 hP.1 hU hne hP'2 (by rw [← l]; exact hQ'2),
      V.line_dir hP hU hUH]
  -- (iii) The general case: Desargues.
  have ho3 : ¬ V.o ≼ P ⋎ Q := by
    intro h; apply hQoP
    have l := line_unique V.ho hP.1 hP.1 hQ.1 (fun h ↦ hPo h.symm) h (rle_join_left _ _)
    rw [l]; exact rle_join_right _ _
  have hA3 : ¬ A ≼ P' ⋎ Q' := by
    intro h
    have l1 := line_unique hP'.1 hA.1 hP'.1 hQ'.1 hP'A (rle_join_left _ _) h
    have l2 := line_unique hP'.1 hA.1 hA.1 hDP hP'A hP'1 (rle_join_left _ _)
    have hQ'3 : Q' ≼ A ⋎ V.dir V.o P := by rw [← l2, l1]; exact rle_join_right _ _
    exact hQ'A (V.two_dirs hA hDP hDQ hDPH hDQH hDne hQ'.1 hQ'3 hQ'1)
  have hz12 : P ⋎ Q ≠ P' ⋎ Q' := by
    intro h; apply hQPU
    have h1 : P' ≼ P ⋎ Q := by rw [h]; exact rle_join_left _ _
    have l1 :=
      line_unique hP.1 hP'.1 hP.1 hQ.1 (fun h ↦ hP'P h.symm) (rle_join_left _ _) h1
    have l2 :=
      line_unique hP.1 hP'.1 hP.1 hU (fun h ↦ hP'P h.symm) (rle_join_left _ _) hP'2
    rw [← l2, l1]; exact rle_join_right _ _
  have hz13 : P ⋎ V.o ≠ P' ⋎ A := by
    intro h; apply hPl
    have h1 : A ≼ V.o ⋎ P := by rw [join_comm' V.o P, h]; exact rle_join_right _ _
    have l := line_unique V.ho hA.1 V.ho hP.1 hoA (rle_join_left _ _) h1
    rw [l]; exact rle_join_right _ _
  have hz23 : Q ⋎ V.o ≠ Q' ⋎ A := by
    intro h; apply hQl
    have h1 : A ≼ V.o ⋎ Q := by rw [join_comm' V.o Q, h]; exact rle_join_right _ _
    have l := line_unique V.ho hA.1 V.ho hQ.1 hoA (rle_join_left _ _) h1
    rw [l]; exact rle_join_right _ _
  have h1 : P' ≼ V.dir V.o A ⋎ P := by rw [join_comm' _ P]; exact hP'2
  have h2 : Q' ≼ V.dir V.o A ⋎ Q := by rw [join_comm' _ Q]; exact hQ'2
  have h3 : A ≼ V.dir V.o A ⋎ V.o := by
    rw [join_comm' _ V.o, lU]; exact rle_join_right _ _
  have hD := desargues hU hP.1 hQ.1 V.ho hP'.1 hQ'.1 hA.1 hPQ ho3 hne hA3
    (fun h ↦ hP'P h.symm) (fun h ↦ hQ'Q h.symm) hoA h1 h2 h3 hz12 hz13 hz23
  -- The other two intersection points are the directions of `oQ` and `oP`.
  have eQ : (Q ⋎ V.o) ⋏ (Q' ⋎ A) = V.dir V.o Q := by
    have l := line_unique hQ'.1 hA.1 hA.1 hDQ hQ'A hQ'1 (rle_join_left _ _)
    apply meet_point_lines hQ.1 V.ho hQ'.1 hA.1 hDQ hz23
    refine rle_meet _ _ _ ?_ ?_
    · rw [join_comm' Q V.o]; exact meet_rle_left _ _
    · rw [l]; exact rle_join_right _ _
  have eP : (P ⋎ V.o) ⋏ (P' ⋎ A) = V.dir V.o P := by
    have l := line_unique hP'.1 hA.1 hA.1 hDP hP'A hP'1 (rle_join_left _ _)
    apply meet_point_lines hP.1 V.ho hP'.1 hA.1 hDP hz13
    refine rle_meet _ _ _ ?_ ?_
    · rw [join_comm' P V.o]; exact meet_rle_left _ _
    · rw [l]; exact rle_join_right _ _
  rw [eQ, eP] at hD
  have hMH : (P ⋎ Q) ⋏ (P' ⋎ Q') ≼ V.H := rle_trans _ _ _ hD (join_rle _ _ _ hDQH hDPH)
  -- `PQ` and `P′Q′` meet: `P` lies in the plane `Q ⋎ P′ ⋎ Q′`.
  have hPU : P ≼ P' ⋎ V.dir V.o A := by
    have l := line_unique hP'.1 hU hP.1 hU hP'U hP'2 (rle_join_right _ _)
    rw [l]; exact rle_join_left _ _
  have hUQ : V.dir V.o A ≼ Q ⋎ Q' := by
    have l :=
      line_unique hQ.1 hQ'.1 hQ.1 hU (fun h ↦ hQ'Q h.symm) (rle_join_left _ _) hQ'2
    rw [l]; exact rle_join_right _ _
  have hP3 : P ≼ Q ⋎ (P' ⋎ Q') := rle_trans _ _ _ hPU (join_rle _ _ _
    (rle_trans _ _ _ (rle_join_left P' Q') (rle_join_right _ _))
    (rle_trans _ _ _ hUQ (join_rle _ _ _ (rle_join_left _ _)
      (rle_trans _ _ _ (rle_join_right P' Q') (rle_join_right _ _)))))
  have hM := meet_point_atom hP.1 hQ.1 hP'.1 hQ'.1 hz12 (intersection hP.1 hQ.1 hPQ hP3)
  rw [V.dir_is hP' hQ'.1 hM hMH (meet_rle_right _ _),
    V.dir_is hP hQ.1 hM hMH (meet_rle_left _ _)]

/-- **Translations preserve directions.** For vectors `A` and `P ≠ Q`: `A + P ≠ A + Q`,
and the line `(A + P) ⋎ (A + Q)` is parallel to `P ⋎ Q`. -/
theorem translation [AC α] [ThirdAtom α] [DimThree α] {A P Q : α}
    (hA : V.IsVector A) (hP : V.IsVector P) (hQ : V.IsVector Q) (hPQ : P ≠ Q) :
    V.vadd A P ≠ V.vadd A Q ∧ V.dir (V.vadd A P) (V.vadd A Q) = V.dir P Q := by
  rcases Classical.em (A = V.o) with hAo | hAo
  · rw [hAo, V.vadd_o_left, V.vadd_o_left]; exact ⟨hPQ, rfl⟩
  rcases Classical.em (P = V.o) with hPo | hPo
  · rw [hPo, V.vadd_o_right hA]; rw [hPo] at hPQ
    exact V.shiftT_o hA hAo hQ (fun h ↦ hPQ h.symm)
  rcases Classical.em (Q = V.o) with hQo | hQo
  · rw [hQo, V.vadd_o_right hA, V.dir_symm (V.vadd A P) A, V.dir_symm P V.o]
    obtain ⟨h1, h2⟩ := V.shiftT_o hA hAo hP hPo
    exact ⟨fun h ↦ h1 h.symm, h2⟩
  rcases Classical.em (P ≼ V.o ⋎ A) with hPl | hPl
  · rcases Classical.em (Q ≼ V.o ⋎ A) with hQl | hQl
    · exact V.shiftT_on_line hA hAo hP hPl hQ hQl hPQ
    · exact V.shiftT_line hA hAo hP hPo hPl hQ hQl
  · rcases Classical.em (Q ≼ V.o ⋎ A) with hQl | hQl
    · obtain ⟨h1, h2⟩ := V.shiftT_line hA hAo hQ hQo hQl hP hPl
      exact ⟨fun h ↦ h1 h.symm, by rw [V.dir_symm, h2, V.dir_symm]⟩
    · exact V.shiftT_outside hA hAo hP hPl hQ hQl hPQ

/-! ### Associativity -/

/-- **Associativity, general case**: `Z` is not on `o ⋎ X` (`X ≠ o`).

With `T = X + Y` and `S = Y + Z`, both `W₁ = T + Z` and `W₂ = X + S` lie on the line through
`T` parallel to `oZ` and on the line through `S` parallel to `oX` (by suitable
translations). These lines have different directions, so `W₁ = W₂`. -/
theorem assoc_outside [AC α] [ThirdAtom α] [DimThree α] {X Y Z : α}
    (hX : V.IsVector X) (hY : V.IsVector Y) (hZ : V.IsVector Z) (hXo : X ≠ V.o)
    (hZl : ¬ Z ≼ V.o ⋎ X) : V.vadd (V.vadd X Y) Z = V.vadd X (V.vadd Y Z) := by
  have hZo : Z ≠ V.o := V.outside_ne_o hZl
  have hT := V.vadd_vector hX hY
  have hS := V.vadd_vector hY hZ
  have hDX := V.dir_atom V.o_vector hX.1 (fun h ↦ hXo h.symm)
  have hDZ := V.dir_atom V.o_vector hZ.1 (fun h ↦ hZo h.symm)
  have hDXH : V.dir V.o X ≼ V.H := meet_rle_right _ _
  have hDZH : V.dir V.o Z ≼ V.H := meet_rle_right _ _
  -- Translate `o`, `Z` and `o`, `X` by `Y`.
  obtain ⟨hYS, eYS⟩ := V.translation hY V.o_vector hZ (fun h ↦ hZo h.symm)
  rw [V.vadd_o_right hY] at hYS eYS
  obtain ⟨hYT, eYT⟩ := V.translation hY V.o_vector hX (fun h ↦ hXo h.symm)
  rw [V.vadd_o_right hY] at hYT eYT
  -- `W₁` on the line through `T` parallel to `oZ`.
  obtain ⟨hT1, eT1⟩ := V.translation hT V.o_vector hZ (fun h ↦ hZo h.symm)
  rw [V.vadd_o_right hT] at hT1 eT1
  -- `W₂` on the line through `T` parallel to `oZ`.
  obtain ⟨hT2, eT2⟩ := V.translation hX hY hS hYS
  rw [eYS] at eT2
  -- `W₂` on the line through `S` parallel to `oX`.
  obtain ⟨hS2, eS2⟩ := V.translation hS V.o_vector hX (fun h ↦ hXo h.symm)
  rw [V.vadd_o_right hS, V.vadd_comm' hS hX] at hS2 eS2
  -- `W₁` on the line through `S` parallel to `oX`: `W₁ = Z + (Y + X)`, `S = Z + Y`.
  obtain ⟨hS1, eS1⟩ := V.translation hZ hY (V.vadd_vector hY hX) hYT
  rw [eYT, ← V.vadd_comm' hY hZ, V.vadd_comm' hY hX, V.vadd_comm' hZ hT] at eS1
  rw [← V.vadd_comm' hY hZ, V.vadd_comm' hY hX, V.vadd_comm' hZ hT] at hS1
  -- The four incidences.
  have hW1 := V.vadd_vector hT hZ
  have hW2 := V.vadd_vector hX hS
  have a1 : V.vadd (V.vadd X Y) Z ≼ V.vadd X Y ⋎ V.dir V.o Z := by
    rw [← eT1]; exact V.on_dir hT hW1.1 hT1
  have a2 : V.vadd X (V.vadd Y Z) ≼ V.vadd X Y ⋎ V.dir V.o Z := by
    rw [← eT2]; exact V.on_dir hT hW2.1 hT2
  have b1 : V.vadd (V.vadd X Y) Z ≼ V.vadd Y Z ⋎ V.dir V.o X := by
    rw [← eS1]; exact V.on_dir hS hW1.1 hS1
  have b2 : V.vadd X (V.vadd Y Z) ≼ V.vadd Y Z ⋎ V.dir V.o X := by
    rw [← eS2]; exact V.on_dir hS hW2.1 hS2
  -- The two lines are distinct.
  have hDne : V.dir V.o X ≠ V.dir V.o Z := by
    intro h; apply hZl
    rw [← V.line_o hX hXo, h, V.line_o hZ hZo]; exact rle_join_right _ _
  have hne : V.vadd X Y ⋎ V.dir V.o Z ≠ V.vadd Y Z ⋎ V.dir V.o X := by
    intro h
    have hX1 : V.dir V.o X ≼ V.vadd X Y ⋎ V.dir V.o Z := by
      rw [h]; exact rle_join_right _ _
    have l := line_unique hDX hDZ hT.1 hDZ hDne hX1 (rle_join_right _ _)
    apply hT.2
    refine rle_trans _ _ _ (rle_join_left _ (V.dir V.o Z)) ?_
    rw [← l]; exact join_rle _ _ _ hDXH hDZH
  have e1 := meet_point_lines hT.1 hDZ hS.1 hDX hW1.1 hne (rle_meet _ _ _ a1 b1)
  have e2 := meet_point_lines hT.1 hDZ hS.1 hDX hW2.1 hne (rle_meet _ _ _ a2 b2)
  rw [← e1, e2]

/-- On a line `o ⋎ X`, the sum of the space is the sum of the frame `frame` (with a fixed
auxiliary point `W`). -/
theorem vadd_frame [AC α] [ThirdAtom α] [DimThree α] {X W P Q : α}
    (hX : V.IsVector X) (hXo : X ≠ V.o) (hW : V.IsVector W) (hWl : ¬ W ≼ V.o ⋎ X)
    (hP : V.IsVector P) (hPl : P ≼ V.o ⋎ X) (hQ : V.IsVector Q) (hQl : Q ≼ V.o ⋎ X) :
    V.vadd P Q = (V.frame hX hXo hW hWl).sum P Q := by
  rcases Classical.em (P = V.o) with hPo | hPo
  · rw [hPo, V.vadd_o_left]
    exact ((V.frame hX hXo hW hWl).sum_zero_left (V.scalar_on hX hXo hW hWl hQ hQl)).symm
  -- `o ⋎ P = o ⋎ X`
  have l := line_unique V.ho hP.1 V.ho hX.1 (fun h ↦ hPo h.symm) (rle_join_left _ _) hPl
  have hQl' : Q ≼ V.o ⋎ P := by rw [l]; exact hQl
  have hWl' : ¬ W ≼ V.o ⋎ P := by rw [l]; exact hWl
  rw [V.vadd_line hPo hQl', V.lineSum_eq hP hPo hW hWl' hQ hQl']
  have hu : (V.frame hX hXo hW hWl).u = (V.frame hP hPo hW hWl').u := by
    show (V.o ⋎ X) ⋏ V.H = (V.o ⋎ P) ⋏ V.H
    rw [l]
  exact (V.frame hP hPo hW hWl').sum_indep (V.frame hX hXo hW hWl) rfl hu
    (V.scalar_on hP hPo hW hWl' hP (rle_join_right _ _)) (V.scalar_on hP hPo hW hWl' hQ hQl')

/-- **The sum is associative: `(X + Y) + Z = X + (Y + Z)`.** If `Z` is not on `o ⋎ X` this
is `assoc_outside`; if `Z` is on it but `Y` is not, commutativity reduces to
`assoc_outside` (both sides are `Y + (X + Z)`); if all lie on one line, it is `sum_assoc`
in the frame of that line. -/
theorem vadd_assoc' [AC α] [ThirdAtom α] [DimThree α] {X Y Z : α}
    (hX : V.IsVector X) (hY : V.IsVector Y) (hZ : V.IsVector Z) :
    V.vadd (V.vadd X Y) Z = V.vadd X (V.vadd Y Z) := by
  rcases Classical.em (X = V.o) with hXo | hXo
  · rw [hXo, V.vadd_o_left, V.vadd_o_left]
  rcases Classical.em (Z = V.o) with hZo | hZo
  · rw [hZo, V.vadd_o_right (V.vadd_vector hX hY), V.vadd_o_right hY]
  rcases Classical.em (¬ Z ≼ V.o ⋎ X) with hZl | hZl
  · exact V.assoc_outside hX hY hZ hXo hZl
  have hZl : Z ≼ V.o ⋎ X := Classical.byContradiction hZl
  -- `o ⋎ Z = o ⋎ X`
  have l := line_unique V.ho hZ.1 V.ho hX.1 (fun h ↦ hZo h.symm) (rle_join_left _ _) hZl
  rcases Classical.em (¬ Y ≼ V.o ⋎ X) with hYl | hYl
  · -- `Y` outside the line: both sides are `Y + (X + Z)`.
    have hYo : Y ≠ V.o := V.outside_ne_o hYl
    have hZY : ¬ Z ≼ V.o ⋎ Y := by
      intro h
      have l2 := line_unique V.ho hZ.1 V.ho hY.1 (fun h ↦ hZo h.symm) (rle_join_left _ _) h
      apply hYl; rw [← l, l2]; exact rle_join_right _ _
    rw [V.vadd_comm' hX hY, V.assoc_outside hY hX hZ hYo hZY, V.vadd_comm' hY hZ,
      ← V.assoc_outside hX hZ hY hXo hYl, V.vadd_comm' (V.vadd_vector hX hZ) hY]
  -- Everything on the line `o ⋎ X`.
  have hYl : Y ≼ V.o ⋎ X := Classical.byContradiction hYl
  obtain ⟨W, hW, hWl⟩ := V.vector_outside hX.1
  have hXl : X ≼ V.o ⋎ X := rle_join_right _ _
  have hXg := V.scalar_on hX hXo hW hWl hX hXl
  have hYg := V.scalar_on hX hXo hW hWl hY hYl
  have hZg := V.scalar_on hX hXo hW hWl hZ hZl
  have hXY := V.vector_of_scalar hX hXo hW hWl ((V.frame hX hXo hW hWl).sum_scalar hXg hYg)
  have hYZ := V.vector_of_scalar hX hXo hW hWl ((V.frame hX hXo hW hWl).sum_scalar hYg hZg)
  rw [V.vadd_frame hX hXo hW hWl hX hXl hY hYl, V.vadd_frame hX hXo hW hWl hY hYl hZ hZl,
    V.vadd_frame hX hXo hW hWl hXY.1 hXY.2 hZ hZl,
    V.vadd_frame hX hXo hW hWl hX hXl hYZ.1 hYZ.2]
  exact (V.frame hX hXo hW hWl).sum_assoc hXg hYg hZg

/-! ### The opposite vector -/

open Classical in
/-- **The opposite vector `−X`**: `o` for `X = o`, otherwise the opposite scalar of `X` in
the frame of the line `o ⋎ X`, with a chosen auxiliary point `W`. -/
noncomputable def vneg [AC α] (X : α) : α :=
  if h : V.IsVector X ∧ X ≠ V.o ∧ ∃ W, V.IsVector W ∧ ¬ W ≼ V.o ⋎ X then
    (V.frame h.1 h.2.1 (Classical.choose_spec h.2.2).1 (Classical.choose_spec h.2.2).2).neg X
  else V.o

/-- `−o = o`. -/
theorem vneg_o [AC α] : V.vneg V.o = V.o := by
  unfold vneg
  split
  next h => exact absurd rfl h.2.1
  next => rfl

/-- For `X ≠ o`, `−X` is the opposite scalar in `frame`, for the chosen auxiliary point. -/
theorem vneg_eq [AC α] [ThirdAtom α] [DimThree α] {X : α} (hX : V.IsVector X)
    (hXo : X ≠ V.o) :
    ∃ W, ∃ hW : V.IsVector W, ∃ hWl : ¬ W ≼ V.o ⋎ X,
      V.vneg X = (V.frame hX hXo hW hWl).neg X := by
  unfold vneg
  split
  next h => exact ⟨_, (Classical.choose_spec h.2.2).1, (Classical.choose_spec h.2.2).2, rfl⟩
  next h => exact absurd ⟨hX, hXo, V.vector_outside hX.1⟩ h

/-- **`−X` is a vector, and `X + (−X) = o`.** For `X ≠ o`, `−X` is a scalar of the frame,
hence a vector on `o ⋎ X`; the sum on the line is the sum of that frame (`vadd_frame`), where
`x + (−x) = 0` (`sum_neg`). -/
theorem vneg_facts [AC α] [ThirdAtom α] [DimThree α] {X : α} (hX : V.IsVector X) :
    V.IsVector (V.vneg X) ∧ V.vadd X (V.vneg X) = V.o := by
  rcases Classical.em (X = V.o) with hXo | hXo
  · rw [hXo, V.vneg_o, V.vadd_o_left]
    exact ⟨V.o_vector, rfl⟩
  obtain ⟨W, hW, hWl, e⟩ := V.vneg_eq hX hXo
  rw [e]
  have hXg := V.scalar_on hX hXo hW hWl hX (rle_join_right _ _)
  have hN := V.vector_of_scalar hX hXo hW hWl ((V.frame hX hXo hW hWl).neg_scalar hXg)
  refine ⟨hN.1, ?_⟩
  rw [V.vadd_frame hX hXo hW hWl hX (rle_join_right _ _) hN.1 hN.2]
  exact (V.frame hX hXo hW hWl).sum_neg hXg

/-- `−X` is a vector. -/
theorem vneg_vector [AC α] [ThirdAtom α] [DimThree α] {X : α} (hX : V.IsVector X) :
    V.IsVector (V.vneg X) := (V.vneg_facts hX).1

/-- **`X + (−X) = o`.** -/
theorem vadd_neg [AC α] [ThirdAtom α] [DimThree α] {X : α} (hX : V.IsVector X) :
    V.vadd X (V.vneg X) = V.o := (V.vneg_facts hX).2

/-- **`(−X) + X = o`**, by commutativity. -/
theorem vadd_neg_left [AC α] [ThirdAtom α] [DimThree α] {X : α} (hX : V.IsVector X) :
    V.vadd (V.vneg X) X = V.o := by
  rw [V.vadd_comm' (V.vneg_vector hX) hX]; exact V.vadd_neg hX

end Space

end KreinLattice
