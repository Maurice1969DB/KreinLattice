import KreinLattice.Lattice.Space

/-!
# Dilations: multiplying vectors by scalars

Choose a unit vector `E ≠ o`. The **scalars** are the vectors on the line `o ⋎ E`; with the
frame of that line they form the division ring `D` of `KreinLattice.Lattice.Scalars`.

The product `X · λ` is **the dilation with centre `o` that sends `E` to `λ`**:
* `o · λ = o`;
* for `X` on `o ⋎ E`, `X · λ = mul E X λ` is the product in `D` (`lineMul`; independent of
  the auxiliary point by `lineMul_eq`);
* for `X` outside `o ⋎ E`, `X · λ = (o ⋎ X) ⋏ (λ ⋎ dir E X)`: the line through `λ` parallel
  to `EX`, intersected with `o ⋎ X` (Thales, `thales`).

This is multiplication *on the right*. **Dilations preserve directions** (`dilation`): for
`λ ≠ 0` and `P ≠ Q`, `P · λ ≠ Q · λ` and `(P · λ) ⋎ (Q · λ)` is parallel to `P ⋎ Q`; the
general case is Desargues' theorem with centre `o` (`dilate_outside`). Further:
`smul_vector`, `smul_scalar_zero` (`X · 0 = o`), `smul_one` (`X · 1 = X`) and `smul_E`
(`E · λ = λ`).
-/

namespace KreinLattice

open RelLattice

universe v

variable {α : Type v} [RelLattice α]

namespace Space

variable (V : Space α)

open Classical in
/-- The product on the line `o ⋎ E`: `mul E X λ` in the frame of that line, with a chosen
auxiliary point. -/
noncomputable def lineMul [AC α] (E X l : α) : α :=
  if h : V.IsVector E ∧ E ≠ V.o ∧ ∃ W, V.IsVector W ∧ ¬ W ≼ V.o ⋎ E then
    (V.frame h.1 h.2.1 (Classical.choose_spec h.2.2).1
      (Classical.choose_spec h.2.2).2).mul E X l
  else 𝟎

/-- **The choice of the auxiliary point does not matter** (`mul_indep`). -/
theorem lineMul_eq [AC α] [ThirdAtom α] [DimThree α] {E W X l : α}
    (hE : V.IsVector E) (hEo : E ≠ V.o) (hW : V.IsVector W) (hWl : ¬ W ≼ V.o ⋎ E)
    (hX : V.IsVector X) (hXl : X ≼ V.o ⋎ E) (hl : V.IsVector l) (hll : l ≼ V.o ⋎ E) :
    V.lineMul E X l = (V.frame hE hEo hW hWl).mul E X l := by
  unfold lineMul
  split
  next h =>
    have hW' := (Classical.choose_spec h.2.2).1
    have hWl' := (Classical.choose_spec h.2.2).2
    exact (V.frame h.1 h.2.1 hW' hWl').mul_indep (V.frame hE hEo hW hWl) rfl rfl
      (V.scalar_on h.1 h.2.1 hW' hWl' hE (rle_join_right _ _)) hEo
      (V.scalar_on h.1 h.2.1 hW' hWl' hX hXl) (V.scalar_on h.1 h.2.1 hW' hWl' hl hll)
  next h => exact absurd ⟨hE, hEo, W, hW, hWl⟩ h

open Classical in
/-- **The product `X · λ`**: the dilation with centre `o` sending `E` to `λ`. -/
noncomputable def smul [AC α] (E X l : α) : α :=
  if X = V.o then V.o
  else if X ≼ V.o ⋎ E then V.lineMul E X l
  else (V.o ⋎ X) ⋏ (l ⋎ V.dir E X)

/-- `o · λ = o`. -/
theorem smul_o [AC α] (E l : α) : V.smul E V.o l = V.o := by
  unfold smul
  split
  next => rfl
  next h => exact absurd rfl h

/-- On the line `o ⋎ E`: the product in `D`. -/
theorem smul_line [AC α] {E X l : α} (hXo : X ≠ V.o) (hXl : X ≼ V.o ⋎ E) :
    V.smul E X l = V.lineMul E X l := by
  unfold smul
  split
  next h => exact absurd h hXo
  next => rfl

/-- Outside `o ⋎ E`: the line through `λ` parallel to `EX`, intersected with `o ⋎ X`. -/
theorem smul_outside [AC α] {E X l : α} (hXo : X ≠ V.o) (hXl : ¬ X ≼ V.o ⋎ E) :
    V.smul E X l = (V.o ⋎ X) ⋏ (l ⋎ V.dir E X) := by
  unfold smul
  split
  next h => exact absurd h hXo
  next => rfl

/-- For `X` outside `o ⋎ E`, the direction of `EX` is an atom not on `o ⋎ X`: otherwise `EX`
and `oX` would be the same line and `X` would lie on `o ⋎ E`. -/
theorem dir_EX [AC α] {E X : α} (hE : V.IsVector E) (hEo : E ≠ V.o) (hX : V.IsVector X)
    (hXl : ¬ X ≼ V.o ⋎ E) :
    IsLatAtom (V.dir E X) ∧ ¬ V.dir E X ≼ V.o ⋎ X := by
  have hEX : E ≠ X := by intro h; apply hXl; rw [← h]; exact rle_join_right _ _
  have hD := V.dir_atom hE hX.1 hEX
  refine ⟨hD, ?_⟩
  intro h
  have hXD : X ≠ V.dir E X := by intro h'; apply hX.2; rw [h']; exact meet_rle_right _ _
  -- `X ⋎ D = o ⋎ X` and `X ⋎ D = E ⋎ X`
  have l1 := line_unique hX.1 hD V.ho hX.1 hXD (rle_join_right _ _) h
  have l2 := line_unique hX.1 hD hE.1 hX.1 hXD (rle_join_right _ _) (meet_rle_left _ _)
  have hE1 : E ≼ V.o ⋎ X := by rw [← l1, l2]; exact rle_join_left _ _
  have l3 := line_unique V.ho hE.1 V.ho hX.1 (fun h ↦ hEo h.symm) (rle_join_left _ _) hE1
  apply hXl; rw [l3]; exact rle_join_right _ _

/-- **Thales.** For `X` outside `o ⋎ E` and a scalar `λ ≠ 0`,
`(o ⋎ X) ⋏ (λ ⋎ dir E X)` is a vector different from `o`. The two lines are distinct and
lie in the plane `o ⋎ E ⋎ X`; their intersection is not on `H`, since otherwise it would be
the direction of both `oX` and `EX`. -/
theorem thales [AC α] {E X l : α} (hE : V.IsVector E) (hEo : E ≠ V.o) (hX : V.IsVector X)
    (hXl : ¬ X ≼ V.o ⋎ E) (hl : V.IsVector l) (hll : l ≼ V.o ⋎ E) (hlo : l ≠ V.o) :
    V.IsVector ((V.o ⋎ X) ⋏ (l ⋎ V.dir E X)) ∧
      (V.o ⋎ X) ⋏ (l ⋎ V.dir E X) ≠ V.o := by
  obtain ⟨hD, hDX⟩ := V.dir_EX hE hEo hX hXl
  have hDH : V.dir E X ≼ V.H := meet_rle_right _ _
  have hlD : l ≠ V.dir E X := by intro h; apply hl.2; rw [h]; exact hDH
  have hXo : X ≠ V.o := V.outside_ne_o hXl
  -- `o ⋎ λ = o ⋎ E`
  have ll := line_unique V.ho hl.1 V.ho hE.1 (fun h ↦ hlo h.symm) (rle_join_left _ _) hll
  -- The lines are distinct.
  have hne : l ⋎ V.dir E X ≠ V.o ⋎ X := by
    intro h
    have hl1 : l ≼ V.o ⋎ X := by rw [← h]; exact rle_join_left _ _
    have l2 := line_unique V.ho hl.1 V.ho hX.1 (fun h ↦ hlo h.symm) (rle_join_left _ _) hl1
    apply hXl; rw [← ll, l2]; exact rle_join_right _ _
  -- They meet: `λ` lies in the plane `D ⋎ (o ⋎ X)`.
  have hEXD : E ≼ X ⋎ V.dir E X := by
    have hXD : X ≠ V.dir E X := by intro h; apply hX.2; rw [h]; exact hDH
    have l2 := line_unique hX.1 hD hE.1 hX.1 hXD (rle_join_right _ _) (meet_rle_left _ _)
    rw [l2]; exact rle_join_left _ _
  have hl3 : l ≼ V.dir E X ⋎ (V.o ⋎ X) := by
    refine rle_trans _ _ _ hll (join_rle _ _ _
      (rle_trans _ _ _ (rle_join_left V.o X) (rle_join_right _ _)) ?_)
    exact rle_trans _ _ _ hEXD (join_rle _ _ _
      (rle_trans _ _ _ (rle_join_right V.o X) (rle_join_right _ _)) (rle_join_left _ _))
  have h0 := intersection hl.1 hD hlD hl3
  have hS := meet_point_atom hl.1 hD V.ho hX.1 hne h0
  rw [meet_comm' (l ⋎ V.dir E X) (V.o ⋎ X)] at hS
  have hS1 : (V.o ⋎ X) ⋏ (l ⋎ V.dir E X) ≼ V.o ⋎ X := meet_rle_left _ _
  have hS2 : (V.o ⋎ X) ⋏ (l ⋎ V.dir E X) ≼ l ⋎ V.dir E X := meet_rle_right _ _
  generalize (V.o ⋎ X) ⋏ (l ⋎ V.dir E X) = S at hS hS1 hS2 ⊢
  refine ⟨⟨hS, ?_⟩, ?_⟩
  · -- Not on `H`: otherwise `S = D` would lie on `o ⋎ X`.
    intro h
    have e1 : (l ⋎ V.dir E X) ⋏ V.H = V.dir E X := V.line_dir hl hD hDH
    have hSD : S ≼ (l ⋎ V.dir E X) ⋏ V.H := rle_meet _ _ _ hS2 h
    rw [e1] at hSD
    apply hDX; rw [← atom_le_atom hD hS hSD]; exact hS1
  · -- Not `o`: otherwise `o` lies on `λ ⋎ D`, so `D` is the direction of `o ⋎ E`.
    intro h
    rw [h] at hS2
    have l2 := line_unique V.ho hl.1 hl.1 hD (fun h ↦ hlo h.symm) hS2 (rle_join_left _ _)
    have hD1 : V.dir E X ≼ V.o ⋎ E := by rw [← ll, l2]; exact rle_join_right _ _
    -- then `E ⋎ D = o ⋎ E`, and `X` would lie on it
    have hED : E ≠ V.dir E X := V.dir_ne hE
    have l3 := line_unique hE.1 hD V.ho hE.1 hED (rle_join_right _ _) hD1
    have hEX : E ≠ X := by intro h; apply hXl; rw [← h]; exact rle_join_right _ _
    have l4 := V.dir_line hE hX.1 hEX
    apply hXl; rw [← l3, l4]; exact rle_join_right _ _

/-- **`X · 0 = o`.** -/
theorem smul_scalar_zero [AC α] [ThirdAtom α] [DimThree α] {E X : α} (hE : V.IsVector E)
    (hEo : E ≠ V.o) (hX : V.IsVector X) : V.smul E X V.o = V.o := by
  rcases Classical.em (X = V.o) with hXo | hXo
  · rw [hXo, V.smul_o]
  rcases Classical.em (X ≼ V.o ⋎ E) with hXl | hXl
  · obtain ⟨W, hW, hWl⟩ := V.vector_outside hE.1
    rw [V.smul_line hXo hXl, V.lineMul_eq hE hEo hW hWl hX hXl V.o_vector (rle_join_left _ _)]
    exact (V.frame hE hEo hW hWl).mul_zero_right
      (V.scalar_on hE hEo hW hWl hE (rle_join_right _ _)) hEo
      (V.scalar_on hE hEo hW hWl hX hXl)
  · rw [V.smul_outside hXo hXl]
    obtain ⟨hD, hDX⟩ := V.dir_EX hE hEo hX hXl
    have hne : V.o ⋎ X ≠ V.o ⋎ V.dir E X := by
      intro h; apply hDX; rw [h]; exact rle_join_right _ _
    exact meet_point_lines V.ho hX.1 V.ho hD V.ho hne
      (rle_meet _ _ _ (rle_join_left _ _) (rle_join_left _ _))

/-- **`X · λ` is a vector on `o ⋎ X`.** -/
theorem smul_vector [AC α] [ThirdAtom α] [DimThree α] {E X l : α} (hE : V.IsVector E)
    (hEo : E ≠ V.o) (hX : V.IsVector X) (hl : V.IsVector l) (hll : l ≼ V.o ⋎ E) :
    V.IsVector (V.smul E X l) ∧ V.smul E X l ≼ V.o ⋎ X := by
  rcases Classical.em (X = V.o) with hXo | hXo
  · rw [hXo, V.smul_o]; exact ⟨V.o_vector, rle_join_left _ _⟩
  rcases Classical.em (X ≼ V.o ⋎ E) with hXl | hXl
  · obtain ⟨W, hW, hWl⟩ := V.vector_outside hE.1
    rw [V.smul_line hXo hXl, V.lineMul_eq hE hEo hW hWl hX hXl hl hll]
    have h := V.vector_of_scalar hE hEo hW hWl ((V.frame hE hEo hW hWl).mul_scalar
      (V.scalar_on hE hEo hW hWl hE (rle_join_right _ _)) hEo
      (V.scalar_on hE hEo hW hWl hX hXl) (V.scalar_on hE hEo hW hWl hl hll))
    -- `o ⋎ X = o ⋎ E`
    have l := line_unique V.ho hX.1 V.ho hE.1 (fun h ↦ hXo h.symm) (rle_join_left _ _) hXl
    exact ⟨h.1, l ▸ h.2⟩
  · rcases Classical.em (l = V.o) with hlo | hlo
    · rw [hlo, V.smul_scalar_zero hE hEo hX]; exact ⟨V.o_vector, rle_join_left _ _⟩
    rw [V.smul_outside hXo hXl]
    exact ⟨(V.thales hE hEo hX hXl hl hll hlo).1, meet_rle_left _ _⟩

/-- **`X · 1 = X`**: the dilation fixing `E` fixes everything. -/
theorem smul_one [AC α] [ThirdAtom α] [DimThree α] {E X : α} (hE : V.IsVector E)
    (hEo : E ≠ V.o) (hX : V.IsVector X) : V.smul E X E = X := by
  rcases Classical.em (X = V.o) with hXo | hXo
  · rw [hXo, V.smul_o]
  rcases Classical.em (X ≼ V.o ⋎ E) with hXl | hXl
  · obtain ⟨W, hW, hWl⟩ := V.vector_outside hE.1
    rw [V.smul_line hXo hXl, V.lineMul_eq hE hEo hW hWl hX hXl hE (rle_join_right _ _)]
    exact (V.frame hE hEo hW hWl).mul_one_right
      (V.scalar_on hE hEo hW hWl hE (rle_join_right _ _)) hEo
      (V.scalar_on hE hEo hW hWl hX hXl)
  · rw [V.smul_outside hXo hXl]
    have hEX : E ≠ X := by intro h; apply hXl; rw [← h]; exact rle_join_right _ _
    rw [V.dir_line hE hX.1 hEX]
    -- `(o ⋎ X) ⋏ (E ⋎ X) = X`
    have hne : V.o ⋎ X ≠ E ⋎ X := by
      intro h
      have hE1 : E ≼ V.o ⋎ X := by rw [h]; exact rle_join_left _ _
      have l := line_unique V.ho hE.1 V.ho hX.1 (fun h ↦ hEo h.symm) (rle_join_left _ _) hE1
      apply hXl; rw [l]; exact rle_join_right _ _
    exact meet_point_lines V.ho hX.1 hE.1 hX.1 hX.1 hne
      (rle_meet _ _ _ (rle_join_right _ _) (rle_join_right _ _))

/-- **`E · λ = λ`**: the dilation sends `E` to `λ`. -/
theorem smul_E [AC α] [ThirdAtom α] [DimThree α] {E l : α} (hE : V.IsVector E)
    (hEo : E ≠ V.o) (hl : V.IsVector l) (hll : l ≼ V.o ⋎ E) : V.smul E E l = l := by
  obtain ⟨W, hW, hWl⟩ := V.vector_outside hE.1
  rw [V.smul_line hEo (rle_join_right _ _),
    V.lineMul_eq hE hEo hW hWl hE (rle_join_right _ _) hl hll]
  exact (V.frame hE hEo hW hWl).mul_one_left
    (V.scalar_on hE hEo hW hWl hE (rle_join_right _ _)) hEo
    (V.scalar_on hE hEo hW hWl hl hll)

/-! ### Dilations preserve directions -/

/-- Two distinct lines through `C` have only `C` in common. -/
theorem through_point [AC α] {C P Q T : α} (hC : IsLatAtom C) (hP : IsLatAtom P)
    (hQ : IsLatAtom Q) (hQl : ¬ Q ≼ C ⋎ P) (hT : IsLatAtom T) (h1 : T ≼ C ⋎ P)
    (h2 : T ≼ C ⋎ Q) : T = C := by
  apply Classical.byContradiction; intro hTC
  have l1 := line_unique hT hC hC hP hTC h1 (rle_join_left _ _)
  have l2 := line_unique hT hC hC hQ hTC h2 (rle_join_left _ _)
  apply hQl; rw [← l1, l2]; exact rle_join_right _ _

/-- If `B` is not on `C ⋎ A` (`A ≠ C`), then `A` is not on `C ⋎ B`. -/
theorem swap_line [AC α] {C A B : α} (hC : IsLatAtom C) (hA : IsLatAtom A)
    (hB : IsLatAtom B) (hAC : A ≠ C) (h : ¬ B ≼ C ⋎ A) : ¬ A ≼ C ⋎ B := by
  intro h'
  have l := line_unique hC hA hC hB (fun e ↦ hAC e.symm) (rle_join_left _ _) h'
  apply h; rw [l]; exact rle_join_right _ _

/-- **`X · λ ≠ o`** for `X ≠ o` and `λ ≠ 0`. -/
theorem smul_ne_o [AC α] [ThirdAtom α] [DimThree α] {E X l : α} (hE : V.IsVector E)
    (hEo : E ≠ V.o) (hX : V.IsVector X) (hXo : X ≠ V.o) (hl : V.IsVector l)
    (hll : l ≼ V.o ⋎ E) (hlo : l ≠ V.o) : V.smul E X l ≠ V.o := by
  rcases Classical.em (X ≼ V.o ⋎ E) with hXl | hXl
  · obtain ⟨W, hW, hWl⟩ := V.vector_outside hE.1
    rw [V.smul_line hXo hXl, V.lineMul_eq hE hEo hW hWl hX hXl hl hll]
    exact (V.frame hE hEo hW hWl).mul_ne_o
      (V.scalar_on hE hEo hW hWl hE (rle_join_right _ _)) hEo
      (V.scalar_on hE hEo hW hWl hX hXl) hXo (V.scalar_on hE hEo hW hWl hl hll) hlo
  · rw [V.smul_outside hXo hXl]; exact (V.thales hE hEo hX hXl hl hll hlo).2

/-- **The definition as a statement about directions**: for `X` outside `o ⋎ E`,
`X · λ ≠ λ` and `λ ⋎ (X · λ)` is parallel to `EX`. -/
theorem smul_dir_E [AC α] {E X l : α} (hE : V.IsVector E) (hEo : E ≠ V.o)
    (hX : V.IsVector X) (hXl : ¬ X ≼ V.o ⋎ E) (hl : V.IsVector l) (hll : l ≼ V.o ⋎ E)
    (hlo : l ≠ V.o) :
    V.smul E X l ≠ l ∧ V.dir l (V.smul E X l) = V.dir E X := by
  have hXo := V.outside_ne_o hXl
  obtain ⟨hD, _⟩ := V.dir_EX hE hEo hX hXl
  have hDH : V.dir E X ≼ V.H := meet_rle_right _ _
  have hS := V.thales hE hEo hX hXl hl hll hlo
  have hEl : ¬ E ≼ V.o ⋎ X := swap_line V.ho hE.1 hX.1 hEo hXl
  rw [V.smul_outside hXo hXl]
  have hne : (V.o ⋎ X) ⋏ (l ⋎ V.dir E X) ≠ l := by
    intro h
    have hl1 : l ≼ V.o ⋎ X := by rw [← h]; exact meet_rle_left _ _
    -- `λ` lies on `o ⋎ X` and on `o ⋎ E`, so `λ = o`
    exact hlo (through_point V.ho hX.1 hE.1 hEl hl.1 hl1 hll)
  exact ⟨hne, V.dir_through hl hS.1.1 hD hDH hne (meet_rle_right _ _)⟩

/-- For `λ ≠ 1` the dilation fixes no point outside `o ⋎ E`: otherwise `λ` would lie on the
line `EX`, so `λ = E`. -/
theorem smul_ne_self [AC α] {E X l : α} (hE : V.IsVector E) (hEo : E ≠ V.o)
    (hX : V.IsVector X) (hXl : ¬ X ≼ V.o ⋎ E) (hl : V.IsVector l) (hll : l ≼ V.o ⋎ E)
    (hlo : l ≠ V.o) (hlE : l ≠ E) : V.smul E X l ≠ X := by
  obtain ⟨hX1, eX⟩ := V.smul_dir_E hE hEo hX hXl hl hll hlo
  obtain ⟨hD, _⟩ := V.dir_EX hE hEo hX hXl
  have hDH : V.dir E X ≼ V.H := meet_rle_right _ _
  have hEX : E ≠ X := by intro h; apply hXl; rw [← h]; exact rle_join_right _ _
  have hXD : X ≠ V.dir E X := by intro h; apply hX.2; rw [h]; exact hDH
  intro h
  rw [h] at eX hX1
  -- `λ ⋎ D = λ ⋎ X` and `E ⋎ D = E ⋎ X`; `X` lies on both, so `λ` lies on `E ⋎ X`.
  have l1 := V.dir_line hl hX.1 (fun h ↦ hX1 h.symm)
  rw [eX] at l1
  have l2 := V.dir_line hE hX.1 hEX
  have l3 := line_unique hX.1 hD hl.1 hD hXD (by rw [l1]; exact rle_join_right _ _)
    (rle_join_right _ _)
  have l4 := line_unique hX.1 hD hE.1 hD hXD (by rw [l2]; exact rle_join_right _ _)
    (rle_join_right _ _)
  have hl1 : l ≼ E ⋎ X := by rw [← l2, ← l4, l3]; exact rle_join_left _ _
  have hoEX : ¬ V.o ≼ E ⋎ X :=
    swap_line hE.1 V.ho hX.1 (fun h ↦ hEo h.symm) (by rw [join_comm' E V.o]; exact hXl)
  exact hlE (through_point hE.1 hX.1 V.ho hoEX hl.1 hl1 (by rw [join_comm' E V.o]; exact hll))

/-- In the frame of `o ⋎ E` with auxiliary point `Q`, `maux E λ` is the point `Q · λ`. -/
theorem frame_maux [AC α] {E Q l : α} (hE : V.IsVector E) (hEo : E ≠ V.o)
    (hQ : V.IsVector Q) (hQl : ¬ Q ≼ V.o ⋎ E) :
    (V.frame hE hEo hQ hQl).maux E l = (V.o ⋎ Q) ⋏ (l ⋎ V.dir E Q) := by
  have e := V.frame_dir hE hEo hQ hQl hE (rle_join_right _ _)
  show (l ⋎ (V.frame hE hEo hQ hQl).dir E) ⋏ (V.o ⋎ Q) = _
  rw [e, meet_comm']

/-- Dilation, case `P ≠ o` on `o ⋎ E` and `Q` outside. In the frame with auxiliary point
`Q`, `P · λ = mul E P λ` is the intersection of `o ⋎ E` with the line through
`maux E λ = Q · λ` parallel to `PQ`. -/
theorem dilate_line [AC α] [ThirdAtom α] [DimThree α] {E P Q l : α}
    (hE : V.IsVector E) (hEo : E ≠ V.o) (hP : V.IsVector P) (hPo : P ≠ V.o)
    (hPl : P ≼ V.o ⋎ E) (hQ : V.IsVector Q) (hQl : ¬ Q ≼ V.o ⋎ E) (hl : V.IsVector l)
    (hll : l ≼ V.o ⋎ E) (hlo : l ≠ V.o) :
    V.smul E P l ≠ V.smul E Q l ∧
      V.dir (V.smul E P l) (V.smul E Q l) = V.dir P Q := by
  have hQo := V.outside_ne_o hQl
  have hPQ : P ≠ Q := by intro h; apply hQl; rw [← h]; exact hPl
  have hD := V.dir_atom hP hQ.1 hPQ
  have hDH : V.dir P Q ≼ V.H := meet_rle_right _ _
  have hPs := V.smul_vector hE hEo hP hl hll
  have hQs := V.smul_vector hE hEo hQ hl hll
  have hQso := V.smul_ne_o hE hEo hQ hQo hl hll hlo
  -- `o ⋎ P = o ⋎ E`
  have lP := line_unique V.ho hP.1 V.ho hE.1 (fun h ↦ hPo h.symm) (rle_join_left _ _) hPl
  -- `P · λ` lies on the line through `Q · λ` parallel to `PQ`.
  have h1 : V.smul E P l ≼ V.smul E Q l ⋎ V.dir P Q := by
    rw [V.smul_line hPo hPl, V.lineMul_eq hE hEo hQ hQl hP hPl hl hll,
      V.smul_outside hQo hQl]
    show ((V.frame hE hEo hQ hQl).maux E l ⋎ (V.frame hE hEo hQ hQl).dir P) ⋏
      (V.o ⋎ V.dir V.o E) ≼ _
    rw [V.frame_maux hE hEo hQ hQl, V.frame_dir hE hEo hQ hQl hP hPl]
    exact meet_rle_left _ _
  -- `P · λ ≠ Q · λ`: they lie on `o ⋎ E` and `o ⋎ Q`, and `Q · λ ≠ o`.
  have hne : V.smul E P l ≠ V.smul E Q l := by
    intro h
    have h2 : V.smul E Q l ≼ V.o ⋎ E := by rw [← h, ← lP]; exact hPs.2
    exact hQso (through_point V.ho hE.1 hQ.1 hQl hQs.1.1 h2 hQs.2)
  refine ⟨hne, ?_⟩
  rw [V.dir_symm]
  exact V.dir_through hQs.1 hPs.1.1 hD hDH hne h1

/-- Dilation, case `P`, `Q` outside `o ⋎ E` and not collinear with `o`. If `E`, `P`, `Q`
are collinear, `P · λ` and `Q · λ` lie on the line through `λ` with that direction.
Otherwise apply **Desargues** to the triangles `P Q E` and `(P·λ) (Q·λ) λ`, perspective
from `o`: `EP ∥ λ(P·λ)` and `EQ ∥ λ(Q·λ)`, hence `PQ ∥ (P·λ)(Q·λ)`. -/
theorem dilate_outside [AC α] [ThirdAtom α] [DimThree α] {E P Q l : α}
    (hE : V.IsVector E) (hEo : E ≠ V.o) (hP : V.IsVector P) (hPl : ¬ P ≼ V.o ⋎ E)
    (hQ : V.IsVector Q) (hQl : ¬ Q ≼ V.o ⋎ E) (hQP : ¬ Q ≼ V.o ⋎ P) (hl : V.IsVector l)
    (hll : l ≼ V.o ⋎ E) (hlo : l ≠ V.o) :
    V.smul E P l ≠ V.smul E Q l ∧
      V.dir (V.smul E P l) (V.smul E Q l) = V.dir P Q := by
  have hPo := V.outside_ne_o hPl
  have hQo := V.outside_ne_o hQl
  have hPQ : P ≠ Q := by intro h; apply hQP; rw [← h]; exact rle_join_right _ _
  have hPs := V.smul_vector hE hEo hP hl hll
  have hQs := V.smul_vector hE hEo hQ hl hll
  have hPso := V.smul_ne_o hE hEo hP hPo hl hll hlo
  have hQso := V.smul_ne_o hE hEo hQ hQo hl hll hlo
  have hne : V.smul E P l ≠ V.smul E Q l := by
    intro h
    have h2 : V.smul E Q l ≼ V.o ⋎ P := by rw [← h]; exact hPs.2
    exact hQso (through_point V.ho hP.1 hQ.1 hQP hQs.1.1 h2 hQs.2)
  refine ⟨hne, ?_⟩
  rcases Classical.em (l = E) with hlE | hlE
  · rw [hlE, V.smul_one hE hEo hP, V.smul_one hE hEo hQ]
  obtain ⟨hP1, eP⟩ := V.smul_dir_E hE hEo hP hPl hl hll hlo
  obtain ⟨hQ1, eQ⟩ := V.smul_dir_E hE hEo hQ hQl hl hll hlo
  have hPP' := V.smul_ne_self hE hEo hP hPl hl hll hlo hlE
  have hQQ' := V.smul_ne_self hE hEo hQ hQl hl hll hlo hlE
  obtain ⟨hDP, _⟩ := V.dir_EX hE hEo hP hPl
  obtain ⟨hDQ, _⟩ := V.dir_EX hE hEo hQ hQl
  have hDPH : V.dir E P ≼ V.H := meet_rle_right _ _
  have hDQH : V.dir E Q ≼ V.H := meet_rle_right _ _
  have hP'1 : V.smul E P l ≼ l ⋎ V.dir E P := by
    rw [← eP]; exact V.on_dir hl hPs.1.1 (fun h ↦ hP1 h.symm)
  have hQ'1 : V.smul E Q l ≼ l ⋎ V.dir E Q := by
    rw [← eQ]; exact V.on_dir hl hQs.1.1 (fun h ↦ hQ1 h.symm)
  have hEP : E ≠ P := by intro h; apply hPl; rw [← h]; exact rle_join_right _ _
  have hEQ : E ≠ Q := by intro h; apply hQl; rw [← h]; exact rle_join_right _ _
  have lEP := V.dir_line hE hP.1 hEP
  have lEQ := V.dir_line hE hQ.1 hEQ
  generalize V.smul E P l = P' at hPs hPso hne hP1 eP hP'1 hPP' ⊢
  generalize V.smul E Q l = Q' at hQs hQso hne hQ1 eQ hQ'1 hQQ' ⊢
  rcases Classical.em (Q ≼ E ⋎ P) with hQEP | hQEP
  · -- `E`, `P`, `Q` collinear: everything has the direction of `EP`.
    have eD : V.dir E Q = V.dir E P :=
      V.dir_line_eq hE hQ.1 hE.1 hP.1 hEQ (rle_join_left _ _) hQEP
    rw [eD] at hQ'1
    have e1 : V.dir P Q = V.dir E P :=
      V.dir_line_eq hP hQ.1 hE.1 hP.1 hPQ (rle_join_right _ _) hQEP
    rw [e1, V.dir_line_eq hPs.1 hQs.1.1 hl.1 hDP hne hP'1 hQ'1, V.line_dir hl hDP hDPH]
  -- The general case: Desargues.
  have hDne : V.dir E P ≠ V.dir E Q := by
    intro h; apply hQEP; rw [← lEP, h, lEQ]; exact rle_join_right _ _
  have hoEP : ¬ V.o ≼ E ⋎ P :=
    swap_line hE.1 V.ho hP.1 (fun h ↦ hEo h.symm) (by rw [join_comm' E V.o]; exact hPl)
  have hoEQ : ¬ V.o ≼ E ⋎ Q :=
    swap_line hE.1 V.ho hQ.1 (fun h ↦ hEo h.symm) (by rw [join_comm' E V.o]; exact hQl)
  have hlEo : l ≼ E ⋎ V.o := by rw [join_comm' E V.o]; exact hll
  have ha3 : ¬ E ≼ P ⋎ Q := by
    intro h; apply hQEP
    have l := line_unique hE.1 hP.1 hP.1 hQ.1 hEP h (rle_join_left _ _)
    rw [l]; exact rle_join_right _ _
  have hb3 : ¬ l ≼ P' ⋎ Q' := by
    intro h
    have l1 := line_unique hPs.1.1 hl.1 hPs.1.1 hQs.1.1 hP1 (rle_join_left _ _) h
    have l2 := line_unique hPs.1.1 hl.1 hl.1 hDP hP1 hP'1 (rle_join_left _ _)
    have hQ'3 : Q' ≼ l ⋎ V.dir E P := by rw [← l2, l1]; exact rle_join_right _ _
    exact hQ1 (V.two_dirs hl hDP hDQ hDPH hDQH hDne hQs.1.1 hQ'3 hQ'1)
  have hz12 : P ⋎ Q ≠ P' ⋎ Q' := by
    intro h; apply hQP
    have h1 : P' ≼ P ⋎ Q := by rw [h]; exact rle_join_left _ _
    have l1 :=
      line_unique hP.1 hPs.1.1 hP.1 hQ.1 (fun h ↦ hPP' h.symm) (rle_join_left _ _) h1
    have l2 := line_unique hP.1 hPs.1.1 V.ho hP.1 (fun h ↦ hPP' h.symm) (rle_join_right _ _)
      hPs.2
    rw [← l2, l1]; exact rle_join_right _ _
  have hz13 : P ⋎ E ≠ P' ⋎ l := by
    intro h
    have hl1 : l ≼ E ⋎ P := by rw [join_comm' E P, h]; exact rle_join_right _ _
    exact hlE (through_point hE.1 hP.1 V.ho hoEP hl.1 hl1 hlEo)
  have hz23 : Q ⋎ E ≠ Q' ⋎ l := by
    intro h
    have hl1 : l ≼ E ⋎ Q := by rw [join_comm' E Q, h]; exact rle_join_right _ _
    exact hlE (through_point hE.1 hQ.1 V.ho hoEQ hl.1 hl1 hlEo)
  have hD := desargues V.ho hP.1 hQ.1 hE.1 hPs.1.1 hQs.1.1 hl.1 hPQ ha3 hne hb3
    (fun h ↦ hPP' h.symm) (fun h ↦ hQQ' h.symm) (fun h ↦ hlE h.symm) hPs.2 hQs.2 hll
    hz12 hz13 hz23
  -- The other two intersection points are the directions of `EQ` and `EP`.
  have e3 : (Q ⋎ E) ⋏ (Q' ⋎ l) = V.dir E Q := by
    have l := line_unique hQs.1.1 hl.1 hl.1 hDQ hQ1 hQ'1 (rle_join_left _ _)
    apply meet_point_lines hQ.1 hE.1 hQs.1.1 hl.1 hDQ hz23
    refine rle_meet _ _ _ ?_ ?_
    · rw [join_comm' Q E]; exact meet_rle_left _ _
    · rw [l]; exact rle_join_right _ _
  have e4 : (P ⋎ E) ⋏ (P' ⋎ l) = V.dir E P := by
    have l := line_unique hPs.1.1 hl.1 hl.1 hDP hP1 hP'1 (rle_join_left _ _)
    apply meet_point_lines hP.1 hE.1 hPs.1.1 hl.1 hDP hz13
    refine rle_meet _ _ _ ?_ ?_
    · rw [join_comm' P E]; exact meet_rle_left _ _
    · rw [l]; exact rle_join_right _ _
  rw [e3, e4] at hD
  have hMH : (P ⋎ Q) ⋏ (P' ⋎ Q') ≼ V.H := rle_trans _ _ _ hD (join_rle _ _ _ hDQH hDPH)
  -- `PQ` and `P′Q′` meet: `P` lies in the plane `Q ⋎ P′ ⋎ Q′`.
  have hPoP : P ≼ V.o ⋎ P' := by
    have l :=
      line_unique V.ho hPs.1.1 V.ho hP.1 (fun h ↦ hPso h.symm) (rle_join_left _ _) hPs.2
    rw [l]; exact rle_join_right _ _
  have hoQ : V.o ≼ Q ⋎ Q' := by
    have l :=
      line_unique hQ.1 hQs.1.1 V.ho hQ.1 (fun h ↦ hQQ' h.symm) (rle_join_right _ _) hQs.2
    rw [l]; exact rle_join_left _ _
  have hP3 : P ≼ Q ⋎ (P' ⋎ Q') := rle_trans _ _ _ hPoP (join_rle _ _ _
    (rle_trans _ _ _ hoQ (join_rle _ _ _ (rle_join_left _ _)
      (rle_trans _ _ _ (rle_join_right P' Q') (rle_join_right _ _))))
    (rle_trans _ _ _ (rle_join_left P' Q') (rle_join_right _ _)))
  have hM := meet_point_atom hP.1 hQ.1 hPs.1.1 hQs.1.1 hz12 (intersection hP.1 hQ.1 hPQ hP3)
  rw [V.dir_is hPs.1 hQs.1.1 hM hMH (meet_rle_right _ _),
    V.dir_is hP hQ.1 hM hMH (meet_rle_left _ _)]

/-- Dilation, case `o`, `P`, `Q` collinear (`P, Q ≠ o`). Both images lie on that line, and
they differ: on `o ⋎ E`, compare with a point `R` outside `o ⋎ E` (`dilate_line`), so that
`P · λ` and `Q · λ` lie on two lines through `R · λ` with different directions; outside
`o ⋎ E`, `λ ⋎ (P · λ) ∥ EP`, `λ ⋎ (Q · λ) ∥ EQ` and `EP ≠ EQ`. -/
theorem dilate_collinear [AC α] [ThirdAtom α] [DimThree α] {E P Q l : α}
    (hE : V.IsVector E) (hEo : E ≠ V.o) (hP : V.IsVector P) (hPo : P ≠ V.o)
    (hQ : V.IsVector Q) (hQo : Q ≠ V.o) (hQP : Q ≼ V.o ⋎ P) (hPQ : P ≠ Q)
    (hl : V.IsVector l) (hll : l ≼ V.o ⋎ E) (hlo : l ≠ V.o) :
    V.smul E P l ≠ V.smul E Q l ∧
      V.dir (V.smul E P l) (V.smul E Q l) = V.dir P Q := by
  have hPs := V.smul_vector hE hEo hP hl hll
  have hQs := V.smul_vector hE hEo hQ hl hll
  -- `o ⋎ Q = o ⋎ P`
  have lQ := line_unique V.ho hQ.1 V.ho hP.1 (fun h ↦ hQo h.symm) (rle_join_left _ _) hQP
  have hne : V.smul E P l ≠ V.smul E Q l := by
    rcases Classical.em (P ≼ V.o ⋎ E) with hPl | hPl
    · -- On the line `o ⋎ E`: compare with a point `R` outside it.
      have lP :=
        line_unique V.ho hP.1 V.ho hE.1 (fun h ↦ hPo h.symm) (rle_join_left _ _) hPl
      have hQl : Q ≼ V.o ⋎ E := by rwa [← lP]
      obtain ⟨R, hR, hRl⟩ := V.vector_outside hE.1
      obtain ⟨hPR, ePR⟩ := V.dilate_line hE hEo hP hPo hPl hR hRl hl hll hlo
      obtain ⟨hQR, eQR⟩ := V.dilate_line hE hEo hQ hQo hQl hR hRl hl hll hlo
      have hRs := V.smul_vector hE hEo hR hl hll
      have hRso := V.smul_ne_o hE hEo hR (V.outside_ne_o hRl) hl hll hlo
      have h1 : V.smul E P l ≼ V.smul E R l ⋎ V.dir P R := by
        have h := V.on_dir hRs.1 hPs.1.1 (fun h ↦ hPR h.symm)
        rwa [V.dir_symm, ePR] at h
      have h2 : V.smul E Q l ≼ V.smul E R l ⋎ V.dir Q R := by
        have h := V.on_dir hRs.1 hQs.1.1 (fun h ↦ hQR h.symm)
        rwa [V.dir_symm, eQR] at h
      have hPR' : P ≠ R := by intro h; apply hRl; rw [← h]; exact hPl
      have hQR' : Q ≠ R := by intro h; apply hRl; rw [← h]; exact hQl
      have hDP := V.dir_atom hP hR.1 hPR'
      have hDQ := V.dir_atom hQ hR.1 hQR'
      -- The directions of `PR` and `QR` differ: otherwise `Q` would lie on `P ⋎ R`.
      have hDne : V.dir P R ≠ V.dir Q R := by
        intro hd
        have e1 := V.dir_line hR hP.1 (fun h ↦ hPR' h.symm)
        have e2 := V.dir_line hR hQ.1 (fun h ↦ hQR' h.symm)
        rw [V.dir_symm R P, hd, V.dir_symm Q R, e2] at e1
        have hQ1 : Q ≼ P ⋎ R := by rw [join_comm' P R, ← e1]; exact rle_join_right _ _
        have hRP : ¬ R ≼ P ⋎ V.o := by rw [join_comm' P V.o, lP]; exact hRl
        have hoPR := swap_line hP.1 V.ho hR.1 (fun h ↦ hPo h.symm) hRP
        exact hPQ (through_point hP.1 hR.1 V.ho hoPR hQ.1 hQ1
          (by rw [join_comm' P V.o]; exact hQP)).symm
      intro h
      have h3 : V.smul E P l ≼ V.smul E R l ⋎ V.dir Q R := by rw [h]; exact h2
      have e := V.two_dirs hRs.1 hDP hDQ (meet_rle_right _ _) (meet_rle_right _ _) hDne
        hPs.1.1 h1 h3
      -- then `R · λ` lies on `o ⋎ E` and on `o ⋎ R`
      apply hRso
      exact through_point V.ho hE.1 hR.1 hRl hRs.1.1 (by rw [← e, ← lP]; exact hPs.2) hRs.2
    · -- Outside `o ⋎ E`: otherwise `EP` and `EQ` would be the same line.
      have hQl : ¬ Q ≼ V.o ⋎ E := by
        intro h
        have l1 :=
          line_unique V.ho hQ.1 V.ho hE.1 (fun h ↦ hQo h.symm) (rle_join_left _ _) h
        apply hPl; rw [← l1, lQ]; exact rle_join_right _ _
      obtain ⟨_, eP⟩ := V.smul_dir_E hE hEo hP hPl hl hll hlo
      obtain ⟨_, eQ⟩ := V.smul_dir_E hE hEo hQ hQl hl hll hlo
      have hEP : E ≠ P := by intro h; apply hPl; rw [← h]; exact rle_join_right _ _
      have hEQ : E ≠ Q := by intro h; apply hQl; rw [← h]; exact rle_join_right _ _
      intro h
      rw [h, eQ] at eP
      have hQ1 : Q ≼ E ⋎ P := by
        rw [← V.dir_line hE hP.1 hEP, ← eP, V.dir_line hE hQ.1 hEQ]
        exact rle_join_right _ _
      have hoEP : ¬ V.o ≼ E ⋎ P :=
        swap_line hE.1 V.ho hP.1 (fun h ↦ hEo h.symm) (by rw [join_comm' E V.o]; exact hPl)
      exact hPQ (through_point hP.1 hE.1 V.ho (by rw [join_comm' P E]; exact hoEP) hQ.1
        (by rw [join_comm' P E]; exact hQ1) (by rw [join_comm' P V.o]; exact hQP)).symm
  refine ⟨hne, ?_⟩
  rw [V.dir_line_eq hPs.1 hQs.1.1 V.ho hP.1 hne hPs.2 (by rw [← lQ]; exact hQs.2),
    V.dir_line_eq hP hQ.1 V.ho hP.1 hPQ (rle_join_right _ _) hQP]

/-- **Dilations preserve directions.** For a scalar `λ ≠ 0` and vectors `P ≠ Q`:
`P · λ ≠ Q · λ`, and `(P · λ) ⋎ (Q · λ)` is parallel to `P ⋎ Q`. Cases: `P = o` or `Q = o`;
`o`, `P`, `Q` collinear (`dilate_collinear`); `P` or `Q` on `o ⋎ E` (`dilate_line`);
otherwise `dilate_outside`. -/
theorem dilation [AC α] [ThirdAtom α] [DimThree α] {E P Q l : α}
    (hE : V.IsVector E) (hEo : E ≠ V.o) (hP : V.IsVector P) (hQ : V.IsVector Q)
    (hPQ : P ≠ Q) (hl : V.IsVector l) (hll : l ≼ V.o ⋎ E) (hlo : l ≠ V.o) :
    V.smul E P l ≠ V.smul E Q l ∧
      V.dir (V.smul E P l) (V.smul E Q l) = V.dir P Q := by
  rcases Classical.em (P = V.o) with hPo | hPo
  · have hQo : Q ≠ V.o := fun h ↦ hPQ (hPo.trans h.symm)
    have hQs := V.smul_vector hE hEo hQ hl hll
    have hQso := V.smul_ne_o hE hEo hQ hQo hl hll hlo
    rw [hPo, V.smul_o]
    exact ⟨fun h ↦ hQso h.symm, V.dir_line_eq V.o_vector hQs.1.1 V.ho hQ.1
      (fun h ↦ hQso h.symm) (rle_join_left _ _) hQs.2⟩
  rcases Classical.em (Q = V.o) with hQo | hQo
  · have hPs := V.smul_vector hE hEo hP hl hll
    have hPso := V.smul_ne_o hE hEo hP hPo hl hll hlo
    rw [hQo, V.smul_o, V.dir_symm (V.smul E P l) V.o, V.dir_symm P V.o]
    exact ⟨hPso, V.dir_line_eq V.o_vector hPs.1.1 V.ho hP.1
      (fun h ↦ hPso h.symm) (rle_join_left _ _) hPs.2⟩
  rcases Classical.em (Q ≼ V.o ⋎ P) with hQP | hQP
  · exact V.dilate_collinear hE hEo hP hPo hQ hQo hQP hPQ hl hll hlo
  rcases Classical.em (P ≼ V.o ⋎ E) with hPl | hPl
  · have lP := line_unique V.ho hP.1 V.ho hE.1 (fun h ↦ hPo h.symm) (rle_join_left _ _) hPl
    have hQl : ¬ Q ≼ V.o ⋎ E := by rwa [← lP]
    exact V.dilate_line hE hEo hP hPo hPl hQ hQl hl hll hlo
  rcases Classical.em (Q ≼ V.o ⋎ E) with hQl | hQl
  · obtain ⟨h1, h2⟩ := V.dilate_line hE hEo hQ hQo hQl hP hPl hl hll hlo
    exact ⟨fun h ↦ h1 h.symm, by rw [V.dir_symm, h2, V.dir_symm]⟩
  · exact V.dilate_outside hE hEo hP hPl hQ hQl hQP hl hll hlo

end Space

end KreinLattice
