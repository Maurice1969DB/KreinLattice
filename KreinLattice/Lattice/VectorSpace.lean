import KreinLattice.Lattice.Dilation

/-!
# The vector space axioms

With a unit vector `E`, the scalars are the vectors on `o ⋎ E`: their sum is `vadd` and
their product is `smul` (on `o ⋎ E` this is `mul`, `smul_frame`). Vectors are multiplied
on the right: `X · λ = smul E X λ`. The distributive and associative laws:

* `smul_vadd`: `(X + Y) · λ = X · λ + Y · λ`. Dilations preserve directions, so a
  parallelogram goes to a parallelogram (`smul_vadd_par`); on a line through `o` use
  `lineSum_formula`, which is also preserved.
* `smul_smul`: `X · (λ μ) = (X · λ) · μ`. On `o ⋎ E` this is `mul_assoc'`; outside it, the
  dilation by `μ` sends `(λ, X · λ)` to `(λ μ, (X · λ) · μ)` and preserves the direction
  `EX`, which characterizes `X · (λ μ)`.
* `smul_sum`: `X · (λ + μ) = X · λ + X · μ`. On `o ⋎ E` this is `distrib_left`; outside it,
  translations show that `X · λ + X · μ` lies on the line through `λ + X · μ` with
  direction `EX`.

Together with the abelian group of `KreinLattice.Lattice.Space` and `smul_one`,
`smul_scalar_zero`, `smul_o` these are all axioms of a (right) vector space over `D`.
Further: `smul_covers` (every point of `o ⋎ X` is a multiple of `X`), `vadd_le`,
`le_via_vectors` (an element above `o` is determined by its vectors), `join_split` and
`vector_on_dir` (every atom of `H` is a direction).
-/

namespace KreinLattice

open RelLattice

universe v

variable {α : Type v} [RelLattice α]

namespace Space

variable (V : Space α)

/-- On the line `o ⋎ E`, `X · λ` is the product `mul` of the frame of that line, for any
auxiliary point `W`. -/
theorem smul_frame [AC α] [ThirdAtom α] [DimThree α] {E W X l : α}
    (hE : V.IsVector E) (hEo : E ≠ V.o) (hW : V.IsVector W) (hWl : ¬ W ≼ V.o ⋎ E)
    (hX : V.IsVector X) (hXl : X ≼ V.o ⋎ E) (hl : V.IsVector l) (hll : l ≼ V.o ⋎ E) :
    V.smul E X l = (V.frame hE hEo hW hWl).mul E X l := by
  rcases Classical.em (X = V.o) with hXo | hXo
  · rw [hXo, V.smul_o]
    exact ((V.frame hE hEo hW hWl).mul_zero_left
      (V.scalar_on hE hEo hW hWl hE (rle_join_right _ _)) hEo
      (V.scalar_on hE hEo hW hWl hl hll)).symm
  rw [V.smul_line hXo hXl, V.lineMul_eq hE hEo hW hWl hX hXl hl hll]

/-- `X · λ` lies on every line through `o` that contains `X`. -/
theorem smul_on [AC α] [ThirdAtom α] [DimThree α] {E X l m : α} (hE : V.IsVector E)
    (hEo : E ≠ V.o) (hX : V.IsVector X) (hl : V.IsVector l) (hll : l ≼ V.o ⋎ E)
    (hXm : X ≼ V.o ⋎ m) : V.smul E X l ≼ V.o ⋎ m :=
  rle_trans _ _ _ (V.smul_vector hE hEo hX hl hll).2 (join_rle _ _ _ (rle_join_left _ _) hXm)

/-! ### `(X + Y) · λ = X · λ + Y · λ` -/

/-- **A parallelogram goes to a parallelogram**: for `Y` not on `o ⋎ X`,
`(X + Y) · λ = X · λ + Y · λ`. -/
theorem smul_vadd_par [AC α] [ThirdAtom α] [DimThree α] {E X Y l : α}
    (hE : V.IsVector E) (hEo : E ≠ V.o) (hX : V.IsVector X) (hXo : X ≠ V.o)
    (hY : V.IsVector Y) (hYl : ¬ Y ≼ V.o ⋎ X) (hl : V.IsVector l) (hll : l ≼ V.o ⋎ E)
    (hlo : l ≠ V.o) :
    V.smul E (V.vadd X Y) l = V.vadd (V.smul E X l) (V.smul E Y l) := by
  have hYo := V.outside_ne_o hYl
  rw [V.vadd_par hXo hYl]
  obtain ⟨hS, hSX, hSY, eX, eY⟩ := V.par_facts hX hY hXo hYl
  have hXs := V.smul_vector hE hEo hX hl hll
  have hYs := V.smul_vector hE hEo hY hl hll
  have hXso := V.smul_ne_o hE hEo hX hXo hl hll hlo
  have hYso := V.smul_ne_o hE hEo hY hYo hl hll hlo
  have hSs := V.smul_vector hE hEo hS hl hll
  -- The dilation preserves the four directions.
  obtain ⟨h1, e1⟩ := V.dilation hE hEo hX hS (fun h ↦ hSX h.symm) hl hll hlo
  obtain ⟨h2, e2⟩ := V.dilation hE hEo hY hS (fun h ↦ hSY h.symm) hl hll hlo
  obtain ⟨_, e3⟩ := V.dilation hE hEo V.o_vector hY (fun h ↦ hYo h.symm) hl hll hlo
  obtain ⟨_, e4⟩ := V.dilation hE hEo V.o_vector hX (fun h ↦ hXo h.symm) hl hll hlo
  rw [V.smul_o] at e3 e4
  -- `Y · λ` is not on `o ⋎ (X · λ) = o ⋎ X`.
  have lX :=
    line_unique V.ho hXs.1.1 V.ho hX.1 (fun h ↦ hXso h.symm) (rle_join_left _ _) hXs.2
  have hYl' : ¬ V.smul E Y l ≼ V.o ⋎ V.smul E X l := by
    rw [lX]; intro h
    exact hYso (through_point V.ho hX.1 hY.1 hYl hYs.1.1 h hYs.2)
  rw [V.vadd_par hXso hYl']
  have hP := (V.par_facts hXs.1 hYs.1 hXso hYl').1
  -- `(X + Y) · λ` lies on both sides of the new parallelogram.
  have a1 : V.smul E (V.par X Y) l ≼ V.smul E X l ⋎ V.dir V.o (V.smul E Y l) := by
    have h := V.on_dir hXs.1 hSs.1.1 h1
    rwa [e1, eX, ← e3] at h
  have a2 : V.smul E (V.par X Y) l ≼ V.smul E Y l ⋎ V.dir V.o (V.smul E X l) := by
    have h := V.on_dir hYs.1 hSs.1.1 h2
    rwa [e2, eY, ← e4] at h
  exact atom_le_atom hP.1 hSs.1.1 (rle_meet _ _ _ a1 a2)

/-- **`(X + Y) · λ = X · λ + Y · λ`.** For `Y` not on `o ⋎ X` use `smul_vadd_par`. For `Y`
on `o ⋎ X` choose `Z` outside the line: `T = X + Y` is the point of `o ⋎ X` on the line
through `P = Y + Z` parallel to `XZ` (`lineSum_formula`). The dilation preserves this:
`T · λ` lies on `o ⋎ X` and on the line through `P · λ = Y·λ + Z·λ` parallel to
`(X·λ)(Z·λ)`, which characterizes `X·λ + Y·λ`. -/
theorem smul_vadd [AC α] [ThirdAtom α] [DimThree α] {E X Y l : α}
    (hE : V.IsVector E) (hEo : E ≠ V.o) (hX : V.IsVector X) (hY : V.IsVector Y)
    (hl : V.IsVector l) (hll : l ≼ V.o ⋎ E) :
    V.smul E (V.vadd X Y) l = V.vadd (V.smul E X l) (V.smul E Y l) := by
  rcases Classical.em (l = V.o) with hlo | hlo
  · rw [hlo, V.smul_scalar_zero hE hEo (V.vadd_vector hX hY), V.smul_scalar_zero hE hEo hX,
      V.smul_scalar_zero hE hEo hY, V.vadd_o_left]
  rcases Classical.em (X = V.o) with hXo | hXo
  · rw [hXo, V.vadd_o_left, V.smul_o, V.vadd_o_left]
  rcases Classical.em (Y = V.o) with hYo | hYo
  · rw [hYo, V.vadd_o_right hX, V.smul_o, V.vadd_o_right (V.smul_vector hE hEo hX hl hll).1]
  rcases Classical.em (¬ Y ≼ V.o ⋎ X) with hYl | hYl
  · exact V.smul_vadd_par hE hEo hX hXo hY hYl hl hll hlo
  have hYl : Y ≼ V.o ⋎ X := Classical.byContradiction hYl
  -- `Y` on `o ⋎ X`: an auxiliary point `Z` outside the line.
  have lY := line_unique V.ho hY.1 V.ho hX.1 (fun h ↦ hYo h.symm) (rle_join_left _ _) hYl
  obtain ⟨Z, hZ, hZl⟩ := V.vector_outside hX.1
  have hZo := V.outside_ne_o hZl
  have hZl' : ¬ Z ≼ V.o ⋎ Y := by rw [lY]; exact hZl
  have hXZ : X ≠ Z := by intro h; apply hZl; rw [← h]; exact rle_join_right _ _
  have hDXZ := V.dir_atom hX hZ.1 hXZ
  have hDXZH : V.dir X Z ≼ V.H := meet_rle_right _ _
  -- `T = X + Y` lies on `o ⋎ X` and on the line through `P = Y + Z` parallel to `XZ`.
  have hT := V.vadd_vector hX hY
  have hTl : V.vadd X Y ≼ V.o ⋎ X := V.vadd_line_on hX hXo hY hYl
  have hT1 : V.vadd X Y ≼ V.par Y Z ⋎ V.dir X Z := by
    rw [V.vadd_line hXo hYl, V.lineSum_formula hX hXo hZ hZl hY hYo hYl]
    exact meet_rle_left _ _
  have ePZ : V.vadd Y Z = V.par Y Z := V.vadd_par hYo hZl'
  obtain ⟨hP, hPY, _, eP, _⟩ := V.par_facts hY hZ hYo hZl'
  -- `P` is not on `o ⋎ X`: otherwise `YP` would have the direction of `oY`, not `oZ`
  have hPl : ¬ V.par Y Z ≼ V.o ⋎ X := by
    intro h
    have e1 : V.dir Y (V.par Y Z) = V.dir V.o Y :=
      V.dir_line_eq hY hP.1 V.ho hY.1 (fun h ↦ hPY h.symm) (rle_join_right _ _)
        (by rw [lY]; exact h)
    apply hZl'
    rw [← V.line_o hY hYo, ← e1, eP, V.line_o hZ hZo]; exact rle_join_right _ _
  have hTP : V.vadd X Y ≠ V.par Y Z := by intro h; apply hPl; rw [← h]; exact hTl
  have eT : V.dir (V.par Y Z) (V.vadd X Y) = V.dir X Z :=
    V.dir_through hP hT.1 hDXZ hDXZH hTP hT1
  -- The dilation preserves this.
  obtain ⟨h1, e1⟩ := V.dilation hE hEo hP hT (fun h ↦ hTP h.symm) hl hll hlo
  obtain ⟨_, e2⟩ := V.dilation hE hEo hX hZ hXZ hl hll hlo
  rw [eT, ← e2] at e1
  have hPs := V.smul_vector hE hEo hP hl hll
  have hTs := V.smul_vector hE hEo hT hl hll
  have hXs := V.smul_vector hE hEo hX hl hll
  have hYs := V.smul_vector hE hEo hY hl hll
  have hZs := V.smul_vector hE hEo hZ hl hll
  have hXso := V.smul_ne_o hE hEo hX hXo hl hll hlo
  have hYso := V.smul_ne_o hE hEo hY hYo hl hll hlo
  have hZso := V.smul_ne_o hE hEo hZ hZo hl hll hlo
  have a1 : V.smul E (V.vadd X Y) l ≼
      V.smul E (V.par Y Z) l ⋎ V.dir (V.smul E X l) (V.smul E Z l) := by
    have h := V.on_dir hPs.1 hTs.1.1 h1
    rwa [e1] at h
  -- `P · λ = Y · λ + Z · λ` (parallelogram)
  rw [← ePZ, V.smul_vadd_par hE hEo hY hYo hZ hZl' hl hll hlo] at a1
  have a2 : V.smul E (V.vadd X Y) l ≼ V.o ⋎ X := V.smul_on hE hEo hT hl hll hTl
  -- `X · λ + Y · λ` as a line sum, with auxiliary point `Z · λ`.
  have lX :=
    line_unique V.ho hXs.1.1 V.ho hX.1 (fun h ↦ hXso h.symm) (rle_join_left _ _) hXs.2
  have hY2 : V.smul E Y l ≼ V.o ⋎ X := V.smul_on hE hEo hY hl hll hYl
  have hYl2 : V.smul E Y l ≼ V.o ⋎ V.smul E X l := by rwa [lX]
  have hZl2 : ¬ V.smul E Z l ≼ V.o ⋎ V.smul E X l := by
    rw [lX]; intro h
    exact hZso (through_point V.ho hX.1 hZ.1 hZl hZs.1.1 h hZs.2)
  have lY2 :=
    line_unique V.ho hYs.1.1 V.ho hX.1 (fun h ↦ hYso h.symm) (rle_join_left _ _) hY2
  have hZl3 : ¬ V.smul E Z l ≼ V.o ⋎ V.smul E Y l := by
    rw [lY2]; intro h
    exact hZso (through_point V.ho hX.1 hZ.1 hZl hZs.1.1 h hZs.2)
  rw [V.vadd_par hYso hZl3] at a1
  have hR := V.vadd_vector hXs.1 hYs.1
  rw [V.vadd_line hXso hYl2, V.lineSum_formula hXs.1 hXso hZs.1 hZl2 hYs.1 hYso hYl2] at hR
  rw [V.vadd_line hXso hYl2, V.lineSum_formula hXs.1 hXso hZs.1 hZl2 hYs.1 hYso hYl2]
  exact atom_le_atom hR.1 hTs.1.1 (rle_meet _ _ _ a1 (by rw [lX]; exact a2))

/-! ### `X · (λ μ) = (X · λ) · μ` -/

/-- **`X · (λ μ) = (X · λ) · μ`**, with `λ μ = smul E λ μ` (the product in `D`). On `o ⋎ E`
this is `mul_assoc'`. Outside it, `A = X · λ` lies on `o ⋎ X` with `λ ⋎ A ∥ EX`; the
dilation by `μ` sends `(λ, A)` to `(λ μ, A · μ)` and preserves that direction, so `A · μ`
lies on `o ⋎ X` and on the line through `λ μ` parallel to `EX`, i.e. it is `X · (λ μ)`. -/
theorem smul_smul [AC α] [ThirdAtom α] [DimThree α] {E X l m : α}
    (hE : V.IsVector E) (hEo : E ≠ V.o) (hX : V.IsVector X) (hl : V.IsVector l)
    (hll : l ≼ V.o ⋎ E) (hm : V.IsVector m) (hmm : m ≼ V.o ⋎ E) :
    V.smul E X (V.smul E l m) = V.smul E (V.smul E X l) m := by
  have hlm := V.smul_vector hE hEo hl hm hmm
  have hlml : V.smul E l m ≼ V.o ⋎ E := V.smul_on hE hEo hl hm hmm hll
  rcases Classical.em (X = V.o) with hXo | hXo
  · rw [hXo, V.smul_o, V.smul_o, V.smul_o]
  rcases Classical.em (X ≼ V.o ⋎ E) with hXl | hXl
  · -- On the line `o ⋎ E`: associativity in `D`.
    obtain ⟨W, hW, hWl⟩ := V.vector_outside hE.1
    have hXls := V.smul_vector hE hEo hX hl hll
    have hXll : V.smul E X l ≼ V.o ⋎ E := V.smul_on hE hEo hX hl hll hXl
    rw [V.smul_frame hE hEo hW hWl hX hXl hlm.1 hlml,
      V.smul_frame hE hEo hW hWl hl hll hm hmm,
      V.smul_frame hE hEo hW hWl hXls.1 hXll hm hmm, V.smul_frame hE hEo hW hWl hX hXl hl hll]
    exact ((V.frame hE hEo hW hWl).mul_assoc'
      (V.scalar_on hE hEo hW hWl hE (rle_join_right _ _)) hEo
      (V.scalar_on hE hEo hW hWl hX hXl)
      (V.scalar_on hE hEo hW hWl hl hll) (V.scalar_on hE hEo hW hWl hm hmm)).symm
  rcases Classical.em (l = V.o) with hlo | hlo
  · rw [hlo, V.smul_o, V.smul_scalar_zero hE hEo hX, V.smul_o]
  rcases Classical.em (m = V.o) with hmo | hmo
  · rw [hmo, V.smul_scalar_zero hE hEo hl, V.smul_scalar_zero hE hEo hX,
      V.smul_scalar_zero hE hEo (V.smul_vector hE hEo hX hl hll).1]
  -- Outside the line.
  obtain ⟨hA1, eA⟩ := V.smul_dir_E hE hEo hX hXl hl hll hlo
  have hA := V.smul_vector hE hEo hX hl hll
  obtain ⟨h1, e1⟩ := V.dilation hE hEo hl hA.1 (fun h ↦ hA1 h.symm) hm hmm hmo
  rw [eA] at e1
  have hlmo := V.smul_ne_o hE hEo hl hlo hm hmm hmo
  have hAm := V.smul_vector hE hEo hA.1 hm hmm
  have a1 : V.smul E (V.smul E X l) m ≼ V.smul E l m ⋎ V.dir E X := by
    have h := V.on_dir hlm.1 hAm.1.1 h1
    rwa [e1] at h
  have a2 : V.smul E (V.smul E X l) m ≼ V.o ⋎ X := V.smul_on hE hEo hA.1 hm hmm hA.2
  rw [V.smul_outside (l := V.smul E l m) hXo hXl]
  have hS := (V.thales hE hEo hX hXl hlm.1 hlml hlmo).1
  exact (atom_le_atom hS.1 hAm.1.1 (rle_meet _ _ _ a2 a1)).symm

/-! ### `X · (λ + μ) = X · λ + X · μ` -/

/-- **`X · (λ + μ) = X · λ + X · μ`.** On `o ⋎ E` this is `distrib_left`. Outside it, with
`A = X · λ`, `B = X · μ` and `D = dir E X`: translating by `λ` gives
`(λ + μ) ⋎ (λ + B) ∥ μ ⋎ B`, and translating by `B` gives `(B + λ) ⋎ (B + A) ∥ λ ⋎ A`, both
with direction `D`. So `λ + μ`, `A + B` and `X · (λ + μ)` lie on the line through
`C = λ + B` with direction `D`; `A + B` and `X · (λ + μ)` also lie on `o ⋎ X`, which meets
`C ⋎ D` in one point. -/
theorem smul_sum [AC α] [ThirdAtom α] [DimThree α] {E X l m : α}
    (hE : V.IsVector E) (hEo : E ≠ V.o) (hX : V.IsVector X) (hl : V.IsVector l)
    (hll : l ≼ V.o ⋎ E) (hm : V.IsVector m) (hmm : m ≼ V.o ⋎ E) :
    V.smul E X (V.vadd l m) = V.vadd (V.smul E X l) (V.smul E X m) := by
  obtain ⟨W, hW, hWl⟩ := V.vector_outside hE.1
  have hEg := V.scalar_on hE hEo hW hWl hE (rle_join_right _ _)
  have hlg := V.scalar_on hE hEo hW hWl hl hll
  have hmg := V.scalar_on hE hEo hW hWl hm hmm
  have eT := V.vadd_frame hE hEo hW hWl hl hll hm hmm
  have hTv := V.vector_of_scalar hE hEo hW hWl ((V.frame hE hEo hW hWl).sum_scalar hlg hmg)
  have hT := V.vadd_vector hl hm
  have hTl : V.vadd l m ≼ V.o ⋎ E := by rw [eT]; exact hTv.2
  rcases Classical.em (X = V.o) with hXo | hXo
  · rw [hXo, V.smul_o, V.smul_o, V.smul_o, V.vadd_o_left]
  rcases Classical.em (X ≼ V.o ⋎ E) with hXl | hXl
  · -- On the line `o ⋎ E`: distributivity in `D`.
    have hXg := V.scalar_on hE hEo hW hWl hX hXl
    have hA := V.vector_of_scalar hE hEo hW hWl ((V.frame hE hEo hW hWl).mul_scalar hEg hEo hXg hlg)
    have hB := V.vector_of_scalar hE hEo hW hWl ((V.frame hE hEo hW hWl).mul_scalar hEg hEo hXg hmg)
    rw [V.smul_frame hE hEo hW hWl hX hXl hT hTl, V.smul_frame hE hEo hW hWl hX hXl hl hll,
      V.smul_frame hE hEo hW hWl hX hXl hm hmm, eT,
      V.vadd_frame hE hEo hW hWl hA.1 hA.2 hB.1 hB.2]
    exact (V.frame hE hEo hW hWl).distrib_left hEg hEo hXg hlg hmg
  rcases Classical.em (l = V.o) with hlo | hlo
  · rw [hlo, V.vadd_o_left, V.smul_scalar_zero hE hEo hX, V.vadd_o_left]
  rcases Classical.em (m = V.o) with hmo | hmo
  · rw [hmo, V.vadd_o_right hl, V.smul_scalar_zero hE hEo hX,
      V.vadd_o_right (V.smul_vector hE hEo hX hl hll).1]
  -- Outside the line.
  obtain ⟨hA1, eA⟩ := V.smul_dir_E hE hEo hX hXl hl hll hlo
  obtain ⟨hB1, eB⟩ := V.smul_dir_E hE hEo hX hXl hm hmm hmo
  have hA := V.smul_vector hE hEo hX hl hll
  have hB := V.smul_vector hE hEo hX hm hmm
  have hAo := V.smul_ne_o hE hEo hX hXo hl hll hlo
  obtain ⟨hD, hDX⟩ := V.dir_EX hE hEo hX hXl
  -- Translate by `λ` and by `B`.
  obtain ⟨h1, e1⟩ := V.translation hl hm hB.1 (fun h ↦ hB1 h.symm)
  rw [eB] at e1
  obtain ⟨h2, e2⟩ := V.translation hB.1 hl hA.1 (fun h ↦ hA1 h.symm)
  rw [eA, V.vadd_comm' hB.1 hl, V.vadd_comm' hB.1 hA.1] at e2
  rw [V.vadd_comm' hB.1 hl, V.vadd_comm' hB.1 hA.1] at h2
  have hC := V.vadd_vector hl hB.1
  have hG := V.vadd_vector hA.1 hB.1
  have a1 : V.vadd l m ≼ V.vadd l (V.smul E X m) ⋎ V.dir E X := by
    have h := V.on_dir hC hT.1 (fun h ↦ h1 h.symm)
    rwa [V.dir_symm, e1] at h
  have a2 : V.vadd (V.smul E X l) (V.smul E X m) ≼
      V.vadd l (V.smul E X m) ⋎ V.dir E X := by
    have h := V.on_dir hC hG.1 h2
    rwa [e2] at h
  -- `A + B` lies on `o ⋎ X`.
  have lA := line_unique V.ho hA.1.1 V.ho hX.1 (fun h ↦ hAo h.symm) (rle_join_left _ _) hA.2
  have a3 : V.vadd (V.smul E X l) (V.smul E X m) ≼ V.o ⋎ X := by
    have h := V.vadd_line_on hA.1 hAo hB.1 (by rw [lA]; exact hB.2)
    rwa [lA] at h
  -- `X · (λ + μ)` lies on `o ⋎ X` and on `C ⋎ D`.
  have hS := V.smul_vector hE hEo hX hT hTl
  have b1 : V.smul E X (V.vadd l m) ≼ V.vadd l (V.smul E X m) ⋎ V.dir E X := by
    rcases Classical.em (V.vadd l m = V.o) with hTo | hTo
    · rw [hTo, V.smul_scalar_zero hE hEo hX]; rwa [hTo] at a1
    · rw [V.smul_outside (l := V.vadd l m) hXo hXl]
      exact rle_trans _ _ _ (meet_rle_right _ _) (join_rle _ _ _ a1 (rle_join_right _ _))
  have hne : V.o ⋎ X ≠ V.vadd l (V.smul E X m) ⋎ V.dir E X := by
    intro h; apply hDX; rw [h]; exact rle_join_right _ _
  have f1 := meet_point_lines V.ho hX.1 hC.1 hD hS.1.1 hne (rle_meet _ _ _ hS.2 b1)
  have f2 := meet_point_lines V.ho hX.1 hC.1 hD hG.1 hne (rle_meet _ _ _ a3 a2)
  rw [← f1, f2]

/-! ### Every point of `o ⋎ X` is a multiple of `X` -/

/-- **Every point of `o ⋎ X` is `X · λ`** (for `X` outside `o ⋎ E`): take for `λ` the
intersection of `o ⋎ E` with the line through `Y` parallel to `EX`. -/
theorem smul_covers [AC α] [ThirdAtom α] [DimThree α] {E X Y : α}
    (hE : V.IsVector E) (hEo : E ≠ V.o) (hX : V.IsVector X) (hXl : ¬ X ≼ V.o ⋎ E)
    (hY : V.IsVector Y) (hYl : Y ≼ V.o ⋎ X) :
    ∃ l, V.IsVector l ∧ l ≼ V.o ⋎ E ∧ V.smul E X l = Y := by
  rcases Classical.em (Y = V.o) with hYo | hYo
  · exact ⟨V.o, V.o_vector, rle_join_left _ _,
      by rw [hYo]; exact V.smul_scalar_zero hE hEo hX⟩
  have hXo : X ≠ V.o := by intro h; apply hXl; rw [h]; exact rle_join_left _ _
  obtain ⟨hD, hDX⟩ := V.dir_EX hE hEo hX hXl
  have hDH : V.dir E X ≼ V.H := meet_rle_right _ _
  have hEX : E ≠ X := by intro h; apply hXl; rw [← h]; exact rle_join_right _ _
  -- The direction `D` of `EX` is not on `o ⋎ E` (otherwise `D = E`).
  have hoX : ¬ X ≼ E ⋎ V.o := by rw [join_comm' E V.o]; exact hXl
  have hDl : ¬ V.dir E X ≼ V.o ⋎ E := by
    intro h
    have e := through_point hE.1 V.ho hX.1 hoX hD (by rw [join_comm' E V.o]; exact h)
      (meet_rle_left _ _)
    apply hE.2; rw [← e]; exact hDH
  have hYD : Y ≠ V.dir E X := by intro h; apply hY.2; rw [h]; exact hDH
  -- `E` lies in the plane `o ⋎ (Y ⋎ D)`.
  have lY := line_unique V.ho hY.1 V.ho hX.1 (fun h ↦ hYo h.symm) (rle_join_left _ _) hYl
  have hE3 : E ≼ V.o ⋎ (Y ⋎ V.dir E X) := by
    have e := V.dir_line hX hE.1 (fun h ↦ hEX h.symm)
    rw [V.dir_symm X E] at e
    have hXp : X ≼ V.o ⋎ (Y ⋎ V.dir E X) := by
      have h : X ≼ V.o ⋎ Y := by rw [lY]; exact rle_join_right _ _
      exact rle_trans _ _ _ h (join_rle _ _ _ (rle_join_left _ _)
        (rle_trans _ _ _ (rle_join_left Y _) (rle_join_right _ _)))
    have hDp : V.dir E X ≼ V.o ⋎ (Y ⋎ V.dir E X) :=
      rle_trans _ _ _ (rle_join_right Y _) (rle_join_right _ _)
    have h : E ≼ X ⋎ V.dir E X := by rw [e]; exact rle_join_right _ _
    exact rle_trans _ _ _ h (join_rle _ _ _ hXp hDp)
  -- `λ := (o ⋎ E) ⋏ (Y ⋎ D)` is an atom.
  have hne : V.o ⋎ E ≠ Y ⋎ V.dir E X := by
    intro h; apply hDl; rw [h]; exact rle_join_right _ _
  have h0 : (V.o ⋎ E) ⋏ (Y ⋎ V.dir E X) ≠ 𝟎 := by
    have h := intersection hE.1 V.ho hEo hE3
    rwa [join_comm' E V.o] at h
  have hl := meet_point_atom V.ho hE.1 hY.1 hD hne h0
  generalize hlam : (V.o ⋎ E) ⋏ (Y ⋎ V.dir E X) = l at hl
  have hll : l ≼ V.o ⋎ E := by rw [← hlam]; exact meet_rle_left _ _
  have hlY : l ≼ Y ⋎ V.dir E X := by rw [← hlam]; exact meet_rle_right _ _
  -- `λ` is not on `H`: otherwise `λ = D`, which is not on `o ⋎ E`.
  have hlD : l ≠ V.dir E X := by intro h; apply hDl; rw [← h]; exact hll
  have hlH : ¬ l ≼ V.H := by
    intro h
    have h2 : l ≼ (Y ⋎ V.dir E X) ⋏ V.H := rle_meet _ _ _ hlY h
    rw [V.line_dir hY hD hDH] at h2
    exact hlD (atom_le_atom hD hl h2)
  refine ⟨l, ⟨hl, hlH⟩, hll, ?_⟩
  -- `X · λ = (o ⋎ X) ⋏ (λ ⋎ D) = (o ⋎ X) ⋏ (Y ⋎ D) = Y`.
  rw [V.smul_outside hXo hXl,
    line_unique hl hD hY.1 hD hlD hlY (rle_join_right _ _)]
  have hL : V.o ⋎ X ≠ Y ⋎ V.dir E X := by
    intro h; apply hDX; rw [h]; exact rle_join_right _ _
  exact meet_point_lines V.ho hX.1 hY.1 hD hY.1 hL (rle_meet _ _ _ hYl (rle_join_left _ _))

/-! ### The sum stays below every element above `o` -/

/-- **`X + Y` lies below every element above `o`, `X` and `Y`.** For `Y` on `o ⋎ X` use
`vadd_line_on`; otherwise `X + Y` lies on `X ⋎ dir o Y`, and `dir o Y` lies on `o ⋎ Y`. -/
theorem vadd_le [AC α] [ThirdAtom α] [DimThree α] {X Y x : α}
    (hX : V.IsVector X) (hY : V.IsVector Y) (ho : V.o ≼ x) (hXx : X ≼ x) (hYx : Y ≼ x) :
    V.vadd X Y ≼ x := by
  rcases Classical.em (X = V.o) with hXo | hXo
  · rwa [hXo, V.vadd_o_left]
  rcases Classical.em (Y ≼ V.o ⋎ X) with hYl | hYl
  · exact rle_trans _ _ _ (V.vadd_line_on hX hXo hY hYl) (join_rle _ _ _ ho hXx)
  rw [V.vadd_par hXo hYl]
  unfold par
  have hR : V.dir V.o Y ≼ x :=
    rle_trans _ _ _ (meet_rle_left _ _) (join_rle _ _ _ ho hYx)
  exact rle_trans _ _ _ (meet_rle_left _ _) (join_rle _ _ _ hXx hR)

/-- **An element above `o` is determined by its vectors**: if `o ≼ x`, `o ≼ y` and every
vector below `x` lies below `y`, then `x ≼ y`. An atom `b ≼ x` with `b ⋠ y` lies on `H`; a
third point `c` of `o ⋎ b` is a vector, so `c ≼ y`, and then `b ≼ o ⋎ c ≼ y`. -/
theorem le_via_vectors [AC α] [ThirdAtom α] {x y : α} (hox : V.o ≼ x) (hoy : V.o ≼ y)
    (h : ∀ Y, V.IsVector Y → Y ≼ x → Y ≼ y) : x ≼ y := by
  apply Classical.byContradiction; intro hxy
  obtain ⟨b, hb, hbx, hby⟩ := AC.atomistic x y hxy
  -- `b` lies on `H`
  have hbH : b ≼ V.H := Classical.byContradiction fun hbH ↦ hby (h b ⟨hb, hbH⟩ hbx)
  have hob : V.o ≠ b := by intro e; apply V.hoH; rw [e]; exact hbH
  obtain ⟨c, hc, hcl, hco, hcb⟩ := ThirdAtom.third V.o b V.ho hb hob
  -- `c` is a vector below `x`, hence below `y`
  have hcH : ¬ c ≼ V.H := by
    intro hcH
    have h2 : c ≼ (V.o ⋎ b) ⋏ V.H := rle_meet _ _ _ hcl hcH
    rw [V.line_dir V.o_vector hb hbH] at h2
    exact hcb (atom_le_atom hb hc h2)
  have hcy := h c ⟨hc, hcH⟩ (rle_trans _ _ _ hcl (join_rle _ _ _ hox hbx))
  -- `b` lies on `c ⋎ o ≼ y`
  have hb2 : b ≼ c ⋎ V.o := exchange hc V.ho hb hco hcl
  exact hby (rle_trans _ _ _ hb2 (join_rle _ _ _ hcy hoy))

/-! ### Join with a vector -/

/-- **Splitting along `x` and `Y`.** If the vector `Z` lies below `x ⋎ Y` (`o ≼ x`,
`Y ≠ o`) but not below `x`, there is a vector `A ≼ x` with `AZ ∥ oY`: the intersection of
`x` with the line through `Z` in the direction `R` of `oY`. -/
theorem join_split [AC α] {x Y Z : α} (hox : V.o ≼ x) (hY : V.IsVector Y) (hYo : Y ≠ V.o)
    (hZ : V.IsVector Z) (hZy : Z ≼ x ⋎ Y) (hZx : ¬ Z ≼ x) :
    ∃ A, V.IsVector A ∧ A ≼ x ∧ A ≠ Z ∧ V.dir A Z = V.dir V.o Y := by
  have hR := V.dir_atom V.o_vector hY.1 (fun h ↦ hYo h.symm)
  have hRH : V.dir V.o Y ≼ V.H := meet_rle_right _ _
  have hYR : Y ≼ V.o ⋎ V.dir V.o Y := by
    rw [V.line_o hY hYo]; exact rle_join_right _ _
  -- `Z ≼ R ⋎ x`, so the line `Z ⋎ R` meets `x`.
  have hZR' : Z ≼ V.dir V.o Y ⋎ x := by
    refine rle_trans _ _ _ hZy (join_rle _ _ _ (rle_join_right _ _) ?_)
    exact rle_trans _ _ _ hYR (join_rle _ _ _ (rle_trans _ _ _ hox (rle_join_right _ _))
      (rle_join_left _ _))
  have hZR : Z ≠ V.dir V.o Y := by intro h; apply hZ.2; rw [h]; exact hRH
  obtain ⟨A, hA, hAm⟩ := atom_le (intersection hZ.1 hR hZR hZR')
  have hAx : A ≼ x := rle_trans _ _ _ hAm (meet_rle_right _ _)
  have hAl : A ≼ Z ⋎ V.dir V.o Y := rle_trans _ _ _ hAm (meet_rle_left _ _)
  -- `A` is not on `H`.
  have hAH : ¬ A ≼ V.H := by
    intro h
    have h2 : A ≼ (Z ⋎ V.dir V.o Y) ⋏ V.H := rle_meet _ _ _ hAl h
    rw [V.line_dir hZ hR hRH] at h2
    have e := atom_le_atom hR hA h2
    apply hZx
    have hRx : V.dir V.o Y ≼ x := by rw [← e]; exact hAx
    exact rle_trans _ _ _ hZy (join_rle _ _ _ (rle_refl _)
      (rle_trans _ _ _ hYR (join_rle _ _ _ hox hRx)))
  have hAZ : A ≠ Z := by intro h; apply hZx; rw [← h]; exact hAx
  have hAR : A ≠ V.dir V.o Y := by intro h; apply hAH; rw [h]; exact hRH
  -- `Z` lies on `A ⋎ R`, so `AZ` has direction `R`.
  have l := line_unique hA hR hZ.1 hR hAR hAl (rle_join_right _ _)
  refine ⟨A, ⟨hA, hAH⟩, hAx, hAZ, ?_⟩
  exact V.dir_through ⟨hA, hAH⟩ hZ.1 hR hRH (fun h ↦ hAZ h.symm)
    (by rw [l]; exact rle_join_left _ _)

/-! ### Points of `H` are directions -/

/-- **Every atom `R` on `H` is a direction**: there is a vector `Z ≠ o` with `dir o Z = R`,
namely a third point of the line `o ⋎ R` (`ThirdAtom.third`). -/
theorem vector_on_dir [AC α] [ThirdAtom α] {R : α} (hR : IsLatAtom R) (hRH : R ≼ V.H) :
    ∃ Z, V.IsVector Z ∧ Z ≠ V.o ∧ V.dir V.o Z = R := by
  have hoR : V.o ≠ R := by intro e; apply V.hoH; rw [e]; exact hRH
  obtain ⟨c, hc, hcl, hco, hcR⟩ := ThirdAtom.third V.o R V.ho hR hoR
  have hcH : ¬ c ≼ V.H := by
    intro hcH
    have h2 : c ≼ (V.o ⋎ R) ⋏ V.H := rle_meet _ _ _ hcl hcH
    rw [V.line_dir V.o_vector hR hRH] at h2
    exact hcR (atom_le_atom hR hc h2)
  exact ⟨c, ⟨hc, hcH⟩, hco, V.dir_through V.o_vector hc hR hRH hco hcl⟩

end Space

end KreinLattice
