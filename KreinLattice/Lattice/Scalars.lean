import KreinLattice.Lattice.Harmonic

/-!
# The scalars of a frame

The classical construction of the coordinate division ring of a projective plane
(Holland 1995, §3), carried out in the lattice. A *frame* `A` in a plane consists of
* the line ℓ = o ⋎ u, with o playing the role of 0 and u that of ∞;
* a *line at infinity* L = u ⋎ w through u (w not on ℓ);
* an auxiliary point P in the plane o ⋎ u ⋎ w, off ℓ and off L.

The *scalars* are the points x of ℓ with x ≠ u. Lines through the same point of L
are "parallel".

* Addition (parallelogram construction): with `dir x = (x ⋎ P) ⋏ L` the direction of
  the line xP and `aux y = (y ⋎ dir o) ⋏ (P ⋎ u)`, the sum is
  `sum x y = (aux y ⋎ dir x) ⋏ ℓ`.
* Multiplication, with a unit point e ≠ o (dilation with centre o): with
  `maux e y = (y ⋎ dir e) ⋏ (o ⋎ P)`, the product is `mul e x y = (maux e y ⋎ dir x) ⋏ ℓ`.

## Main results

* `sum_indep`, `mul_indep`: sum and product depend only on o, u (and e), not on w and P.
  Within a plane this is Desargues (`sum_same_P`, `mul_same_P`); across planes it is a
  central projection (`frame_proj`).
* `sum_comm`, `sum_assoc`, `sum_zero_left`, `sum_zero_right`, `sum_neg`: an abelian group.
* `mul_assoc'`, `mul_one_left`, `mul_one_right`, `mul_zero_left`, `mul_zero_right`,
  `mul_inv_right`: a monoid with zero in which every x ≠ 0 has a right inverse.
* `distrib_right`, `distrib_left`: the distributive laws (Desargues, via `dil_core`).

Together these are the division ring axioms. This file uses only core Lean, no Mathlib.
-/

namespace KreinLattice

open RelLattice

universe v

variable {α : Type v} [RelLattice α]

/-- **A frame in a plane.** The line ℓ = o ⋎ u with o ("0") and u ("∞"), a line at
infinity u ⋎ w, and an auxiliary point P in the plane o ⋎ u ⋎ w, off ℓ and off u ⋎ w. -/
structure Frame (α : Type v) [RelLattice α] where
  o : α
  u : α
  w : α
  P : α
  ho : IsLatAtom o
  hu : IsLatAtom u
  hw : IsLatAtom w
  hP : IsLatAtom P
  hou : o ≠ u
  hwl : ¬ w ≼ o ⋎ u
  hPl : ¬ P ≼ o ⋎ u
  hPm : ¬ P ≼ u ⋎ w
  hPv : P ≼ o ⋎ u ⋎ w

namespace Frame

variable (A : Frame α)

/-- A *scalar*: a point of ℓ other than the point at infinity u. -/
def IsScalar (x : α) : Prop := IsLatAtom x ∧ x ≼ A.o ⋎ A.u ∧ x ≠ A.u

/-- The direction of the line x ⋎ P: its intersection with the line at infinity. -/
def dir (x : α) : α := (x ⋎ A.P) ⋏ (A.u ⋎ A.w)

/-- The auxiliary point of y: the line through y parallel to oP, meet the line through P
parallel to ℓ. -/
def aux (y : α) : α := (y ⋎ A.dir A.o) ⋏ (A.P ⋎ A.u)

/-- **The sum** x + y: the line through `aux y` parallel to xP, meet ℓ. -/
def sum (x y : α) : α := (A.aux y ⋎ A.dir x) ⋏ (A.o ⋎ A.u)

/-! ### Basic facts -/

/-- 0 is a scalar. -/
theorem o_scalar : A.IsScalar A.o := ⟨A.ho, rle_join_left _ _, A.hou⟩

/-- For a scalar x, x ⋎ u is the line ℓ. -/
theorem line_scalar {x : α} [AC α] (hx : A.IsScalar x) : x ⋎ A.u = A.o ⋎ A.u :=
  line_unique hx.1 A.hu A.ho A.hu hx.2.2 hx.2.1 (rle_join_right _ _)

/-- o lies on x ⋎ u. -/
theorem o_le {x : α} [AC α] (hx : A.IsScalar x) : A.o ≼ x ⋎ A.u := by
  rw [A.line_scalar hx]; exact rle_join_left _ _

/-- A point of ℓ on c ⋎ Q (c on ℓ, Q off ℓ) is c. -/
theorem of_cQ_ℓ [AC α] {c Q t : α} (hc : IsLatAtom c) (hcl : c ≼ A.o ⋎ A.u) (hQ : IsLatAtom Q)
    (hQl : ¬ Q ≼ A.o ⋎ A.u) (ht : IsLatAtom t) (h1 : t ≼ c ⋎ Q) (h2 : t ≼ A.o ⋎ A.u) :
    t = c := by
  have hne : c ⋎ Q ≠ A.o ⋎ A.u := by
    intro h; apply hQl; rw [← h]; exact rle_join_right _ _
  have heq := meet_point_lines hc hQ A.ho A.hu hc hne (rle_meet _ _ _ (rle_join_left _ _) hcl)
  have h := rle_meet _ _ _ h1 h2
  rw [heq] at h
  exact atom_le_atom hc ht h

/-- ℓ and the line at infinity meet only in u. -/
theorem of_ℓ_L [AC α] {z : α} (hz : IsLatAtom z) (h1 : z ≼ A.o ⋎ A.u)
    (h2 : z ≼ A.u ⋎ A.w) : z = A.u := by
  have hne : A.o ⋎ A.u ≠ A.u ⋎ A.w := by
    intro e; apply A.hwl; rw [e]; exact rle_join_right _ _
  have heq := meet_point_lines A.ho A.hu A.hu A.hw A.hu hne
    (rle_meet _ _ _ (rle_join_right _ _) (rle_join_left _ _))
  have h := rle_meet _ _ _ h1 h2
  rw [heq] at h
  exact atom_le_atom A.hu hz h

/-- P ⋎ u and the line at infinity meet only in u. -/
theorem of_Pu_L [AC α] {z : α} (hz : IsLatAtom z) (h1 : z ≼ A.P ⋎ A.u)
    (h2 : z ≼ A.u ⋎ A.w) : z = A.u := by
  have hne : A.P ⋎ A.u ≠ A.u ⋎ A.w := by
    intro e; apply A.hPm; rw [← e]; exact rle_join_left _ _
  have heq := meet_point_lines A.hP A.hu A.hu A.hw A.hu hne
    (rle_meet _ _ _ (rle_join_right _ _) (rle_join_left _ _))
  have h := rle_meet _ _ _ h1 h2
  rw [heq] at h
  exact atom_le_atom A.hu hz h

/-- P ⋎ u and ℓ meet only in u. -/
theorem of_Pu_ℓ [AC α] {z : α} (hz : IsLatAtom z) (h1 : z ≼ A.P ⋎ A.u)
    (h2 : z ≼ A.o ⋎ A.u) : z = A.u :=
  A.of_cQ_ℓ A.hu (rle_join_right _ _) A.hP A.hPl hz (by rw [join_comm']; exact h1) h2

/-! ### The direction of a line through P -/

/-- **The direction** of x ⋎ P is a point of the line at infinity, not u, not on ℓ,
and different from P and x. -/
theorem dir_facts [AC α] {x : α} (hx : A.IsScalar x) :
    IsLatAtom (A.dir x) ∧ A.dir x ≠ A.u ∧ ¬ A.dir x ≼ A.o ⋎ A.u ∧
      A.dir x ≠ A.P ∧ A.dir x ≠ x := by
  have hxP : A.P ≠ x := by intro e; apply A.hPl; rw [e]; exact hx.2.1
  have hL : x ⋎ A.P ≠ A.u ⋎ A.w := by
    intro e; apply A.hPm; rw [← e]; exact rle_join_right _ _
  -- x ⋎ P and u ⋎ w lie in one plane, so they meet.
  have hxu : x ⋎ A.u ≼ x ⋎ (A.u ⋎ A.w) := join_rle _ _ _ (rle_join_left _ _)
    (rle_trans _ _ _ (rle_join_left A.u A.w) (rle_join_right _ _))
  have hPv : A.P ≼ x ⋎ (A.u ⋎ A.w) := rle_trans _ _ _ A.hPv
    (join_rle _ _ _
      (join_rle _ _ _ (rle_trans _ _ _ (A.o_le hx) hxu)
        (rle_trans _ _ _ (rle_join_left A.u A.w) (rle_join_right _ _)))
      (rle_trans _ _ _ (rle_join_right A.u A.w) (rle_join_right _ _)))
  have h0 : A.dir x ≠ 𝟎 := by
    rw [dir, ← join_comm' A.P x]; exact intersection A.hP hx.1 hxP hPv
  have hat : IsLatAtom (A.dir x) := meet_point_atom hx.1 A.hP A.hu A.hw hL h0
  have hRL : A.dir x ≼ A.u ⋎ A.w := meet_rle_right _ _
  -- If the direction were u, then P would lie on u ⋎ x = ℓ.
  have hRu : A.dir x ≠ A.u := by
    intro e
    have hu' : A.u ≼ x ⋎ A.P := by rw [← e]; exact meet_rle_left _ _
    have h' := exchange A.hu hx.1 A.hP (fun e' ↦ hx.2.2 e'.symm) hu'
    apply A.hPl
    rw [← A.line_scalar hx, join_comm']
    exact h'
  refine ⟨hat, hRu, ?_, ?_, ?_⟩
  · intro h; exact hRu (A.of_ℓ_L hat h hRL)
  · intro e; apply A.hPm; rw [← e]; exact hRL
  · intro e; exact hx.2.2 (A.of_ℓ_L hx.1 hx.2.1 (by rw [← e]; exact hRL))

/-! ### The auxiliary point -/

/-- **The auxiliary point** of y is a point off ℓ, different from the direction of oP. -/
theorem aux_facts [AC α] {y : α} (hy : A.IsScalar y) :
    IsLatAtom (A.aux y) ∧ ¬ A.aux y ≼ A.o ⋎ A.u ∧ A.aux y ≠ A.dir A.o := by
  obtain ⟨hω, hωu, hωl, _, _⟩ := A.dir_facts A.o_scalar
  -- u is not on y ⋎ dir o (otherwise that direction would lie on ℓ).
  have hun : ¬ A.u ≼ y ⋎ A.dir A.o := by
    intro h
    have h' := exchange A.hu hy.1 hω (fun e ↦ hy.2.2 e.symm) h
    apply hωl
    rw [← A.line_scalar hy, join_comm']
    exact h'
  have hL : y ⋎ A.dir A.o ≠ A.P ⋎ A.u := by
    intro e; apply hun; rw [e]; exact rle_join_right _ _
  have hωy : A.dir A.o ≠ y := by intro e; apply hωl; rw [e]; exact hy.2.1
  -- The two lines lie in one plane, so they meet.
  have hωv : A.dir A.o ≼ y ⋎ (A.P ⋎ A.u) := rle_trans _ _ _ (meet_rle_left _ _)
    (join_rle _ _ _
      (rle_trans _ _ _ (A.o_le hy) (join_rle _ _ _ (rle_join_left _ _)
        (rle_trans _ _ _ (rle_join_right A.P A.u) (rle_join_right _ _))))
      (rle_trans _ _ _ (rle_join_left A.P A.u) (rle_join_right _ _)))
  have h0 : A.aux y ≠ 𝟎 := by
    rw [aux, ← join_comm' (A.dir A.o) y]; exact intersection hω hy.1 hωy hωv
  have hat := meet_point_atom hy.1 hω A.hP A.hu hL h0
  have hH1 : A.aux y ≼ y ⋎ A.dir A.o := meet_rle_left _ _
  have hH2 : A.aux y ≼ A.P ⋎ A.u := meet_rle_right _ _
  refine ⟨hat, ?_, ?_⟩
  · -- On ℓ the auxiliary point would be u, and u is not on y ⋎ dir o.
    intro h
    apply hun
    have e := A.of_Pu_ℓ hat hH2 h
    rw [← e]
    exact hH1
  · -- If it were the direction of oP, that would lie on P ⋎ u and on L, hence be u.
    intro e
    apply hωu
    exact A.of_Pu_L hω (by rw [← e]; exact hH2) (meet_rle_right _ _)

/-! ### Addition -/

/-- **A line to ℓ.** If Q lies in the plane, off ℓ and off the line at infinity, then the
line through Q in the direction of zP meets ℓ in a scalar. -/
theorem meet_scalar [AC α] {Q z : α} (hQ : IsLatAtom Q) (hQl : ¬ Q ≼ A.o ⋎ A.u)
    (hQL : ¬ Q ≼ A.u ⋎ A.w) (hQv : Q ≼ A.o ⋎ A.u ⋎ A.w) (hz : A.IsScalar z) :
    A.IsScalar ((Q ⋎ A.dir z) ⋏ (A.o ⋎ A.u)) := by
  obtain ⟨hν, hνu, _, _, _⟩ := A.dir_facts hz
  have hQν : Q ≠ A.dir z := by intro h; apply hQL; rw [h]; exact meet_rle_right _ _
  have hL : Q ⋎ A.dir z ≠ A.o ⋎ A.u := by
    intro h; apply hQl; rw [← h]; exact rle_join_left _ _
  -- The plane lies below ν ⋎ ℓ, so the line Q ⋎ ν meets ℓ.
  have luν : A.u ⋎ A.dir z = A.u ⋎ A.w :=
    line_unique A.hu hν A.hu A.hw (fun h ↦ hνu h.symm) (rle_join_left _ _) (meet_rle_right _ _)
  have hQv' : Q ≼ A.dir z ⋎ (A.o ⋎ A.u) := rle_trans _ _ _ hQv
    (join_rle _ _ _ (rle_join_right _ _)
      (rle_trans _ _ _ (show A.w ≼ A.u ⋎ A.dir z by rw [luν]; exact rle_join_right _ _)
        (join_rle _ _ _ (rle_trans _ _ _ (rle_join_right A.o A.u) (rle_join_right _ _))
          (rle_join_left _ _))))
  have hat := meet_point_atom hQ hν A.ho A.hu hL (intersection hQ hν hQν hQv')
  refine ⟨hat, meet_rle_right _ _, ?_⟩
  -- If the meet were u, then Q would lie on u ⋎ ν, the line at infinity.
  intro h
  have hu' : A.u ≼ A.dir z ⋎ Q := by
    rw [← h]
    exact rle_trans _ _ _ (meet_rle_left _ _)
      (join_rle _ _ _ (rle_join_right _ _) (rle_join_left _ _))
  have hQ' := exchange A.hu hν hQ (fun h' ↦ hνu h'.symm) hu'
  exact hQL (rle_trans _ _ _ hQ' (join_rle _ _ _ (rle_join_left _ _) (meet_rle_right _ _)))

/-- **x + y is a scalar.** -/
theorem sum_scalar [AC α] {x y : α} (hx : A.IsScalar x) (hy : A.IsScalar y) :
    A.IsScalar (A.sum x y) := by
  obtain ⟨hH, hHl, _⟩ := A.aux_facts hy
  have hH2 : A.aux y ≼ A.P ⋎ A.u := meet_rle_right _ _
  -- The auxiliary point lies on P ⋎ u, in the plane but not on the line at infinity.
  refine A.meet_scalar hH hHl (fun h ↦ hHl ?_) ?_ hx
  · rw [A.of_Pu_L hH hH2 h]; exact rle_join_right _ _
  · exact rle_trans _ _ _ hH2 (join_rle _ _ _ A.hPv
      (rle_trans _ _ _ (rle_join_right A.o A.u) (rle_join_left _ _)))

/-- **x + 0 = x.** The auxiliary point of 0 is P itself, and the line through P in the
direction of xP is xP, which meets ℓ in x. -/
theorem sum_zero_right [AC α] {x : α} (hx : A.IsScalar x) : A.sum x A.o = x := by
  obtain ⟨hω, _, _, _, hωo⟩ := A.dir_facts A.o_scalar
  obtain ⟨hHat, _, _⟩ := A.aux_facts A.o_scalar
  -- aux o = P.
  have hPH : A.P = A.aux A.o := by
    have hP1 : A.P ≼ A.o ⋎ A.dir A.o := by
      have h' := exchange hω A.ho A.hP hωo (meet_rle_left _ _)
      rw [join_comm']; exact h'
    exact atom_le_atom hHat A.hP (rle_meet _ _ _ hP1 (rle_join_left _ _))
  -- x lies on P ⋎ dir x and on ℓ, so x is the sum.
  obtain ⟨hν, _, _, hνP, _⟩ := A.dir_facts hx
  have hx1 : x ≼ A.aux A.o ⋎ A.dir x := by
    rw [← hPH]
    have h' := exchange hν A.hP hx.1 hνP
      (by rw [join_comm']; exact (meet_rle_left _ _ : A.dir x ≼ x ⋎ A.P))
    rw [join_comm']; exact h'
  exact (atom_le_atom (A.sum_scalar hx A.o_scalar).1 hx.1 (rle_meet _ _ _ hx1 hx.2.1)).symm

/-- **0 + y = y.** The direction of oP is the one already used for the auxiliary point
of y, so the line goes back through y. -/
theorem sum_zero_left [AC α] {y : α} (hy : A.IsScalar y) : A.sum A.o y = y := by
  obtain ⟨hω, _, _, _, _⟩ := A.dir_facts A.o_scalar
  obtain ⟨hH, _, hHω⟩ := A.aux_facts hy
  have hy1 : y ≼ A.aux y ⋎ A.dir A.o := exchange hH hω hy.1 hHω
    (by rw [join_comm']; exact (meet_rle_left _ _ : A.aux y ≼ y ⋎ A.dir A.o))
  exact (atom_le_atom (A.sum_scalar A.o_scalar hy).1 hy.1 (rle_meet _ _ _ hy1 hy.2.1)).symm

/-! ### The negative -/

/-- Auxiliary point for −x: the line through o in the direction of xP, meet the line
through P parallel to ℓ. -/
def negAux (x : α) : α := (A.o ⋎ A.dir x) ⋏ (A.P ⋎ A.u)

/-- **The negative** −x: the line through `negAux x` parallel to oP, meet ℓ. Then
`negAux x` is exactly the auxiliary point of −x, and the line of the sum construction
passes through o. -/
def neg (x : α) : α := (A.negAux x ⋎ A.dir A.o) ⋏ (A.o ⋎ A.u)

/-- The auxiliary point for −x lies off ℓ and is not the direction of oP or of xP. -/
theorem negAux_facts [AC α] {x : α} (hx : A.IsScalar x) :
    IsLatAtom (A.negAux x) ∧ ¬ A.negAux x ≼ A.o ⋎ A.u ∧
      A.negAux x ≠ A.dir A.o ∧ A.negAux x ≠ A.dir x := by
  obtain ⟨hν, hνu, hνl, _, _⟩ := A.dir_facts hx
  obtain ⟨hω, hωu, _, _, _⟩ := A.dir_facts A.o_scalar
  -- u is not on o ⋎ dir x (otherwise that direction would lie on ℓ).
  have hun : ¬ A.u ≼ A.o ⋎ A.dir x := by
    intro h
    have h' := exchange A.hu A.ho hν (fun e ↦ A.hou e.symm) h
    apply hνl
    rw [join_comm']
    exact h'
  have hL : A.o ⋎ A.dir x ≠ A.P ⋎ A.u := by
    intro e; apply hun; rw [e]; exact rle_join_right _ _
  have hνo : A.dir x ≠ A.o := by intro e; apply hνl; rw [e]; exact rle_join_left _ _
  -- The two lines lie in one plane, so they meet.
  have hνv : A.dir x ≼ A.o ⋎ (A.P ⋎ A.u) := rle_trans _ _ _ (meet_rle_left _ _)
    (join_rle _ _ _
      (rle_trans _ _ _ hx.2.1 (join_rle _ _ _ (rle_join_left _ _)
        (rle_trans _ _ _ (rle_join_right A.P A.u) (rle_join_right _ _))))
      (rle_trans _ _ _ (rle_join_left A.P A.u) (rle_join_right _ _)))
  have h0 : A.negAux x ≠ 𝟎 := by
    rw [negAux, ← join_comm' (A.dir x) A.o]; exact intersection hν A.ho hνo hνv
  have hat := meet_point_atom A.ho hν A.hP A.hu hL h0
  have hH1 : A.negAux x ≼ A.o ⋎ A.dir x := meet_rle_left _ _
  have hH2 : A.negAux x ≼ A.P ⋎ A.u := meet_rle_right _ _
  refine ⟨hat, ?_, ?_, ?_⟩
  · intro h
    apply hun
    rw [← A.of_Pu_ℓ hat hH2 h]
    exact hH1
  · intro e
    apply hωu
    exact A.of_Pu_L hω (by rw [← e]; exact hH2) (meet_rle_right _ _)
  · intro e
    apply hνu
    exact A.of_Pu_L hν (by rw [← e]; exact hH2) (meet_rle_right _ _)

/-- **−x is a scalar.** -/
theorem neg_scalar [AC α] {x : α} (hx : A.IsScalar x) : A.IsScalar (A.neg x) := by
  obtain ⟨hH, hHl, _, _⟩ := A.negAux_facts hx
  have hH2 : A.negAux x ≼ A.P ⋎ A.u := meet_rle_right _ _
  refine A.meet_scalar hH hHl (fun h ↦ hHl ?_) ?_ A.o_scalar
  · rw [A.of_Pu_L hH hH2 h]; exact rle_join_right _ _
  · exact rle_trans _ _ _ hH2 (join_rle _ _ _ A.hPv
      (rle_trans _ _ _ (rle_join_right A.o A.u) (rle_join_left _ _)))

/-- **x + (−x) = 0.** The auxiliary point of −x is `negAux x`, and the line through it in
the direction of xP passes through o. -/
theorem sum_neg [AC α] {x : α} (hx : A.IsScalar x) : A.sum x (A.neg x) = A.o := by
  have hy := A.neg_scalar hx
  obtain ⟨hω, _, hωl, _, _⟩ := A.dir_facts A.o_scalar
  obtain ⟨hν, _, _, _, _⟩ := A.dir_facts hx
  obtain ⟨hH, _, _, hHν⟩ := A.negAux_facts hx
  -- The auxiliary point of −x is `negAux x`.
  have hyω : A.neg x ≠ A.dir A.o := by
    intro e; apply hωl; rw [← e]; exact meet_rle_right _ _
  have hHy : A.negAux x ≼ A.neg x ⋎ A.dir A.o := exchange hy.1 hω hH hyω
    (rle_trans _ _ _ (meet_rle_left _ _)
      (join_rle _ _ _ (rle_join_right _ _) (rle_join_left _ _)))
  have hHeq : A.negAux x = A.aux (A.neg x) :=
    atom_le_atom (A.aux_facts hy).1 hH (rle_meet _ _ _ hHy (meet_rle_right _ _))
  -- o lies on the line through the auxiliary point in the direction of xP.
  have ho1 : A.o ≼ A.aux (A.neg x) ⋎ A.dir x := by
    rw [← hHeq]
    exact exchange hH hν A.ho hHν (rle_trans _ _ _ (meet_rle_left _ _)
      (join_rle _ _ _ (rle_join_right _ _) (rle_join_left _ _)))
  exact (atom_le_atom (A.sum_scalar hx hy).1 A.ho
    (rle_meet _ _ _ ho1 (rle_join_left _ _))).symm

/-! ### Auxiliary facts for comparing frames -/

/-- A point on o ⋎ P and on ℓ is o. -/
theorem of_oP_ℓ [AC α] {z : α} (hz : IsLatAtom z) (h1 : z ≼ A.o ⋎ A.P)
    (h2 : z ≼ A.o ⋎ A.u) : z = A.o :=
  A.of_cQ_ℓ A.ho (rle_join_left _ _) A.hP A.hPl hz h1 h2

/-- For x ≠ o the directions of oP and xP differ. -/
theorem dir_ne [AC α] {x : α} (hx : A.IsScalar x) (hxo : x ≠ A.o) :
    A.dir A.o ≠ A.dir x := by
  intro e
  obtain ⟨hν, _, _, hνP, _⟩ := A.dir_facts hx
  have hne : A.o ⋎ A.P ≠ x ⋎ A.P := by
    intro e'; apply hxo
    exact A.of_oP_ℓ hx.1 (by rw [e']; exact rle_join_left _ _) hx.2.1
  -- Both lines pass through P, so they meet only in P.
  have heq := meet_point_lines A.ho A.hP hx.1 A.hP A.hP hne
    (rle_meet _ _ _ (rle_join_right _ _) (rle_join_right _ _))
  have h : A.dir x ≼ (A.o ⋎ A.P) ⋏ (x ⋎ A.P) :=
    rle_meet _ _ _ (by rw [← e]; exact meet_rle_left _ _) (meet_rle_left _ _)
  rw [heq] at h
  exact hνP (atom_le_atom A.hP hν h)

/-- For y ≠ o the auxiliary point is not P. -/
theorem aux_ne_P [AC α] {y : α} (hy : A.IsScalar y) (hyo : y ≠ A.o) : A.aux y ≠ A.P := by
  intro e
  obtain ⟨hω, _, _, hωP, _⟩ := A.dir_facts A.o_scalar
  have hP1 : A.P ≼ A.dir A.o ⋎ y := by
    rw [← e, join_comm']; exact meet_rle_left _ _
  -- Then y would lie on P ⋎ ω = o ⋎ P, so y = o.
  have hy' : y ≼ A.P ⋎ A.dir A.o := exchange A.hP hω hy.1 (fun e' ↦ hωP e'.symm) hP1
  apply hyo
  exact A.of_oP_ℓ hy.1
    (rle_trans _ _ _ hy' (join_rle _ _ _ (rle_join_right _ _) (meet_rle_left _ _))) hy.2.1

/-- P ⋎ aux y is the line P ⋎ u (for y ≠ o). -/
theorem P_aux [AC α] {y : α} (hy : A.IsScalar y) (hyo : y ≠ A.o) :
    A.P ⋎ A.aux y = A.P ⋎ A.u :=
  line_unique A.hP (A.aux_facts hy).1 A.hP A.hu (fun e ↦ A.aux_ne_P hy hyo e.symm)
    (rle_join_left _ _) (meet_rle_right _ _)

/-- P ⋎ dir x is the line P ⋎ x. -/
theorem P_dir [AC α] {x : α} (hx : A.IsScalar x) : A.P ⋎ A.dir x = A.P ⋎ x :=
  line_unique A.hP (A.dir_facts hx).1 A.hP hx.1
    (fun e ↦ (A.dir_facts hx).2.2.2.1 e.symm)
    (rle_join_left _ _) (by rw [join_comm']; exact meet_rle_left _ _)

/-- For x ≠ o the auxiliary point of y and the directions of xP and oP form a proper
triangle. -/
theorem triangle [AC α] {x y : α} (hx : A.IsScalar x) (hy : A.IsScalar y) (hxo : x ≠ A.o) :
    A.aux y ≠ A.dir x ∧ ¬ A.dir A.o ≼ A.aux y ⋎ A.dir x := by
  obtain ⟨hω, _, _, _, _⟩ := A.dir_facts A.o_scalar
  obtain ⟨hν, _, _, _, _⟩ := A.dir_facts hx
  obtain ⟨hH, hHl, _⟩ := A.aux_facts hy
  -- The auxiliary point is not on the line at infinity (otherwise it would be u).
  have hHL : ¬ A.aux y ≼ A.u ⋎ A.w := by
    intro h; apply hHl
    rw [A.of_Pu_L hH (meet_rle_right _ _) h]; exact rle_join_right _ _
  refine ⟨fun e ↦ hHL (by rw [e]; exact meet_rle_right _ _), ?_⟩
  -- If ω lay on H ⋎ ν, then H would lie on ω ⋎ ν, the line at infinity.
  intro h
  apply hHL
  have h' := exchange hω hν hH (A.dir_ne hx hxo) (by rw [join_comm']; exact h)
  exact rle_trans _ _ _ h' (join_rle _ _ _ (meet_rle_right _ _) (meet_rle_right _ _))

/-! ### x + y and y + x: the same quadrangle -/

/-- **The swapped frame.** The same o and u, but now P ⋎ u is the line at infinity
(w := P) and ω = dir o is the auxiliary point. -/
def swap [AC α] : Frame α where
  o := A.o
  u := A.u
  w := A.P
  P := A.dir A.o
  ho := A.ho
  hu := A.hu
  hw := A.hP
  hP := (A.dir_facts A.o_scalar).1
  hou := A.hou
  hwl := A.hPl
  hPl := (A.dir_facts A.o_scalar).2.2.1
  hPm := by
    intro h
    obtain ⟨hω, hωu, _, _, _⟩ := A.dir_facts A.o_scalar
    exact hωu (A.of_Pu_L hω (by rw [join_comm']; exact h) (meet_rle_right _ _))
  hPv := rle_trans _ _ _ (meet_rle_left _ _)
    (join_rle _ _ _ (rle_trans _ _ _ (rle_join_left A.o A.u) (rle_join_left _ _))
      (rle_join_right _ _))

/-- **x + y is y + x in the swapped frame.** The quadrangle with vertices P, aux y, ω
and dir x, seen from ω instead of P: the new direction of oω is P, the new auxiliary
point of x is dir x, and the new direction of yω is aux y. No Desargues needed. -/
theorem sum_swap [AC α] (x y : α) : A.sum x y = A.swap.sum y x := by
  obtain ⟨hω, hωu, _, _, hωo⟩ := A.dir_facts A.o_scalar
  -- The direction of o ⋎ ω in the new frame is P.
  have h1 : A.swap.dir A.o = A.P := by
    have hP1 : A.P ≼ A.o ⋎ A.dir A.o := by
      have h' := exchange hω A.ho A.hP hωo (meet_rle_left _ _)
      rw [join_comm']; exact h'
    exact (atom_le_atom (A.swap.dir_facts A.swap.o_scalar).1 A.hP
      (rle_meet _ _ _ hP1 (rle_join_right _ _))).symm
  -- ω ⋎ u is the old line at infinity.
  have h2 : A.dir A.o ⋎ A.u = A.u ⋎ A.w :=
    line_unique hω A.hu A.hu A.hw hωu (meet_rle_right _ _) (rle_join_left _ _)
  have hH : A.swap.aux x = A.dir x := by
    show (x ⋎ A.swap.dir A.o) ⋏ (A.dir A.o ⋎ A.u) = (x ⋎ A.P) ⋏ (A.u ⋎ A.w)
    rw [h1, h2]
  have hR : A.swap.dir y = A.aux y := by
    show (y ⋎ A.dir A.o) ⋏ (A.u ⋎ A.P) = (y ⋎ A.dir A.o) ⋏ (A.P ⋎ A.u)
    rw [join_comm' A.u A.P]
  show (A.aux y ⋎ A.dir x) ⋏ (A.o ⋎ A.u) =
    (A.swap.aux x ⋎ A.swap.dir y) ⋏ (A.o ⋎ A.u)
  rw [hH, hR, join_comm' (A.aux y)]

/-! ### Another line at infinity -/

/-- **The sum does not depend on the line at infinity.** Two frames with the same o, u
and P give the same x + y.

Proof: the triangles (aux y, dir x, dir o) of A and of B are perspective from P. Two
pairs of corresponding sides meet on ℓ (in y and in u), so by Desargues the third pair,
the lines defining the sums, also meets on ℓ. -/
theorem sum_same_P [AC α] [ThirdAtom α] [DimThree α] (B : Frame α)
    (ho : B.o = A.o) (hu : B.u = A.u) (hP : B.P = A.P) {x y : α}
    (hx : A.IsScalar x) (hy : A.IsScalar y) : A.sum x y = B.sum x y := by
  -- Unfold B, using the o, u and P of A.
  obtain ⟨o', u', w', P', ho', hu', hw', hP', hou', hwl', hPl', hPm', hPv'⟩ := B
  change o' = A.o at ho
  change u' = A.u at hu
  change P' = A.P at hP
  subst ho hu hP
  let B : Frame α := ⟨A.o, A.u, w', A.P, ho', hu', hw', hP', hou', hwl', hPl', hPm', hPv'⟩
  show A.sum x y = B.sum x y
  have hxB : B.IsScalar x := hx
  have hyB : B.IsScalar y := hy
  rcases Classical.em (A.u ⋎ A.w = A.u ⋎ w') with hL | hL
  · -- The same line at infinity: then everything coincides.
    show (((y ⋎ ((A.o ⋎ A.P) ⋏ (A.u ⋎ A.w))) ⋏ (A.P ⋎ A.u)) ⋎ ((x ⋎ A.P) ⋏ (A.u ⋎ A.w)))
        ⋏ (A.o ⋎ A.u) =
      (((y ⋎ ((A.o ⋎ A.P) ⋏ (A.u ⋎ w'))) ⋏ (A.P ⋎ A.u)) ⋎ ((x ⋎ A.P) ⋏ (A.u ⋎ w')))
        ⋏ (A.o ⋎ A.u)
    rw [hL]
  rcases Classical.em (x = A.o) with hxo | hxo
  · -- 0 + y = y in both frames.
    rw [hxo, A.sum_zero_left hy]; exact (B.sum_zero_left hyB).symm
  rcases Classical.em (y = A.o) with hyo | hyo
  · -- x + 0 = x in both frames.
    rw [hyo, A.sum_zero_right hx]; exact (B.sum_zero_right hxB).symm
  /- The points. -/
  obtain ⟨hω, hωu, _, _, _⟩ := A.dir_facts A.o_scalar
  obtain ⟨hν, hνu, _, _, _⟩ := A.dir_facts hx
  obtain ⟨hH, hHl, hHω⟩ := A.aux_facts hy
  obtain ⟨hω', _, _, _, _⟩ := B.dir_facts B.o_scalar
  obtain ⟨hν', _, _, _, _⟩ := B.dir_facts hxB
  obtain ⟨hH', hH'l, hH'ω'⟩ := B.aux_facts hyB
  obtain ⟨hHν, hD1⟩ := A.triangle hx hy hxo
  obtain ⟨hH'ν', hD2⟩ := B.triangle hxB hyB hxo
  /- Corresponding vertices differ. -/
  -- No point other than u lies on both lines at infinity, since these differ.
  have notBoth : ∀ z, IsLatAtom z → z ≠ A.u → z ≼ A.u ⋎ A.w → z ≼ A.u ⋎ w' → False := by
    intro z hz hzu h1 h2
    apply hL
    rw [← line_unique A.hu hz A.hu A.hw (fun e ↦ hzu e.symm) (rle_join_left _ _) h1,
      line_unique A.hu hz A.hu hw' (fun e ↦ hzu e.symm) (rle_join_left _ _) h2]
  have hab3 : A.dir A.o ≠ B.dir B.o := fun e ↦
    notBoth _ hω hωu (meet_rle_right _ _) (by rw [e]; exact meet_rle_right _ _)
  have hab2 : A.dir x ≠ B.dir x := fun e ↦
    notBoth _ hν hνu (meet_rle_right _ _) (by rw [e]; exact meet_rle_right _ _)
  have hHy : A.aux y ≠ y := by intro e; apply hHl; rw [e]; exact hy.2.1
  have hH'y : B.aux y ≠ y := by intro e; apply hH'l; rw [e]; exact hy.2.1
  -- y ⋎ ω and y ⋎ ω′ are different lines.
  have hyoP : y ⋎ A.dir A.o ≠ A.o ⋎ A.P := by
    intro e; apply hyo
    exact A.of_oP_ℓ hy.1 (by rw [← e]; exact rle_join_left _ _) hy.2.1
  have hωmeet : (y ⋎ A.dir A.o) ⋏ (A.o ⋎ A.P) = A.dir A.o :=
    meet_point_lines hy.1 hω A.ho A.hP hω hyoP
      (rle_meet _ _ _ (rle_join_right _ _) (meet_rle_left _ _))
  have hlyne : y ⋎ A.dir A.o ≠ y ⋎ B.dir B.o := by
    intro e
    have h : B.dir B.o ≼ (y ⋎ A.dir A.o) ⋏ (A.o ⋎ A.P) :=
      rle_meet _ _ _ (by rw [e]; exact rle_join_right _ _) (meet_rle_left _ _)
    rw [hωmeet] at h
    exact hab3 (atom_le_atom hω hω' h).symm
  have hab1 : A.aux y ≠ B.aux y := by
    intro e
    apply hlyne
    have l1 := line_unique hy.1 hH hy.1 hω (fun e' ↦ hHy e'.symm) (rle_join_left _ _)
      (meet_rle_left _ _)
    have l2 := line_unique hy.1 hH' hy.1 hω' (fun e' ↦ hH'y e'.symm) (rle_join_left _ _)
      (meet_rle_left _ _)
    rw [← l1, ← l2, e]
  /- The triangles are perspective from P. -/
  have h1 : B.aux y ≼ A.P ⋎ A.aux y := by
    rw [A.P_aux hy hyo]; exact meet_rle_right _ _
  have h2 : B.dir x ≼ A.P ⋎ A.dir x := by
    rw [A.P_dir hx, join_comm' A.P x]; exact meet_rle_left _ _
  have h3 : B.dir B.o ≼ A.P ⋎ A.dir A.o := by
    rw [A.P_dir A.o_scalar, join_comm' A.P A.o]; exact meet_rle_left _ _
  /- The sides. -/
  have lL : A.dir x ⋎ A.dir A.o = A.u ⋎ A.w :=
    line_unique hν hω A.hu A.hw (fun e ↦ A.dir_ne hx hxo e.symm)
      (meet_rle_right _ _) (meet_rle_right _ _)
  have lL' : B.dir x ⋎ B.dir B.o = A.u ⋎ w' :=
    line_unique hν' hω' A.hu hw' (fun e ↦ B.dir_ne hxB hxo e.symm)
      (meet_rle_right _ _) (meet_rle_right _ _)
  have lHω : A.aux y ⋎ A.dir A.o = y ⋎ A.dir A.o :=
    line_unique hH hω hy.1 hω hHω (meet_rle_left _ _) (rle_join_right _ _)
  have lHω' : B.aux y ⋎ B.dir B.o = y ⋎ B.dir B.o :=
    line_unique hH' hω' hy.1 hω' hH'ω' (meet_rle_left _ _) (rle_join_right _ _)
  have lHH : A.aux y ⋎ B.aux y = A.P ⋎ A.u :=
    line_unique hH hH' A.hP A.hu hab1 (meet_rle_right _ _) (meet_rle_right _ _)
  have hz12 : A.aux y ⋎ A.dir x ≠ B.aux y ⋎ B.dir x := by
    intro e
    -- Then that line would be P ⋎ u, and the direction of xP would lie on it.
    have l := line_unique hH hH' hH hν hab1 (rle_join_left _ _)
      (by rw [e]; exact rle_join_left _ _)
    apply hνu
    refine A.of_Pu_L hν ?_ (meet_rle_right _ _)
    rw [← lHH, l]; exact rle_join_right _ _
  have hz13 : A.aux y ⋎ A.dir A.o ≠ B.aux y ⋎ B.dir B.o := by
    rw [lHω, lHω']; exact hlyne
  have hz23 : A.dir x ⋎ A.dir A.o ≠ B.dir x ⋎ B.dir B.o := by
    rw [lL, lL']; exact hL
  /- Desargues. -/
  have hD := desargues A.hP hH hν hω hH' hν' hω' hHν hD1 hH'ν' hD2 hab1 hab2 hab3
    h1 h2 h3 hz12 hz13 hz23
  -- The two known intersection points: u (lines at infinity) and y.
  have hA : (A.dir x ⋎ A.dir A.o) ⋏ (B.dir x ⋎ B.dir B.o) ≼ A.u := by
    rw [lL, lL', meet_point_lines A.hu A.hw A.hu hw' A.hu hL
      (rle_meet _ _ _ (rle_join_left _ _) (rle_join_left _ _))]
    exact rle_refl _
  have hB : (A.aux y ⋎ A.dir A.o) ⋏ (B.aux y ⋎ B.dir B.o) ≼ y := by
    rw [lHω, lHω', meet_point_lines hy.1 hω hy.1 hω' hy.1 hlyne
      (rle_meet _ _ _ (rle_join_left _ _) (rle_join_left _ _))]
    exact rle_refl _
  -- Hence the third intersection point lies on ℓ.
  have hX : (A.aux y ⋎ A.dir x) ⋏ (B.aux y ⋎ B.dir x) ≼ A.o ⋎ A.u :=
    rle_trans _ _ _ hD (join_rle _ _ _ (rle_trans _ _ _ hA (rle_join_right _ _))
      (rle_trans _ _ _ hB hy.2.1))
  /- It is an atom z, and both sums equal z. -/
  obtain ⟨z, hz, hzm⟩ :=
    atom_le (sides_meet A.hP hν hH' hν' hH'ν' (fun e ↦ hab2 e.symm) h1 h2)
  have hzl : z ≼ A.o ⋎ A.u := rle_trans _ _ _ hzm hX
  have hL1 : A.aux y ⋎ A.dir x ≠ A.o ⋎ A.u := by
    intro e; apply hHl; rw [← e]; exact rle_join_left _ _
  have hL2 : B.aux y ⋎ B.dir x ≠ A.o ⋎ A.u := by
    intro e; apply hH'l; show B.aux y ≼ A.o ⋎ A.u; rw [← e]; exact rle_join_left _ _
  show (A.aux y ⋎ A.dir x) ⋏ (A.o ⋎ A.u) = (B.aux y ⋎ B.dir x) ⋏ (A.o ⋎ A.u)
  rw [meet_point_lines hH hν A.ho A.hu hz hL1
      (rle_meet _ _ _ (rle_trans _ _ _ hzm (meet_rle_left _ _)) hzl),
    meet_point_lines hH' hν' A.ho A.hu hz hL2
      (rle_meet _ _ _ (rle_trans _ _ _ hzm (meet_rle_right _ _)) hzl)]

end Frame

/-! ### Projecting there and back -/

/-- **There and back.** If z lies in P and O lies outside P and Q, then projecting from O
onto Q and back onto P returns z. -/
theorem proj_there_back [AC α] {z O P Q : α} (hz : IsLatAtom z) (hO : IsLatAtom O)
    (hOP : ¬ O ≼ P) (hOQ : ¬ O ≼ Q) (hzP : z ≼ P) (hZ : IsLatAtom (proj O Q z)) :
    proj O P (proj O Q z) = z := by
  have hm : z ≼ proj O P (proj O Q z) := rle_meet _ _ _ (proj_back hz hO hOQ hZ) hzP
  have hat :=
    line_through_outside hZ hO hOP (fun e ↦ hz.1 (is_zero (by rw [← e]; exact hm)))
  exact (atom_le_atom hat hz hm).symm

/-- **Projection reflects incidence.** If a, b, c lie in P and the image of a lies on the
line through the images of b and c, then a lies on b ⋎ c. Proof: project back. -/
theorem proj_line_back [AC α] {a b c O P Q : α} (ha : IsLatAtom a) (hb : IsLatAtom b)
    (hc : IsLatAtom c) (hO : IsLatAtom O) (hOP : ¬ O ≼ P) (hOQ : ¬ O ≼ Q)
    (haP : a ≼ P) (hbP : b ≼ P) (hcP : c ≼ P)
    (hA : IsLatAtom (proj O Q a)) (hB : IsLatAtom (proj O Q b)) (hC : IsLatAtom (proj O Q c))
    (h : proj O Q a ≼ proj O Q b ⋎ proj O Q c) : a ≼ b ⋎ c := by
  have h' := proj_line hB hC hO hOP
    (by rw [proj_there_back hb hO hOP hOQ hbP hB]; exact hb)
    (by rw [proj_there_back hc hO hOP hOQ hcP hC]; exact hc) h
  rwa [proj_there_back ha hO hOP hOQ haP hA, proj_there_back hb hO hOP hOQ hbP hB,
    proj_there_back hc hO hOP hOQ hcP hC] at h'

namespace Frame

variable (A : Frame α)

/-! ### Another P -/

/-- The frame with the same o and u as A and the given w′ and P′. -/
def new (w' P' : α) (hw' : IsLatAtom w') (hP' : IsLatAtom P') (hwl' : ¬ w' ≼ A.o ⋎ A.u)
    (hPl' : ¬ P' ≼ A.o ⋎ A.u) (hPm' : ¬ P' ≼ A.u ⋎ w') (hPv' : P' ≼ A.o ⋎ A.u ⋎ w') :
    Frame α :=
  ⟨A.o, A.u, w', P', A.ho, A.hu, hw', hP', A.hou, hwl', hPl', hPm', hPv'⟩

/-- **The projected frame.** If the P of B lies outside the plane π = ℓ ⋎ P of A, there is
a point O outside π′ = ℓ ⋎ P′ (P′ = B.P) such that projecting from O onto π′
* sends every point of π to a point of π′;
* fixes ℓ and sends P to P′;
* sends the directions of A to those of a frame C with the same o and u and auxiliary
  point P′ (`new`).

Proof: O is a third point on P ⋎ P′; the line at infinity of C passes through u and the
image of ω. -/
theorem frame_proj [AC α] [ThirdAtom α] (B : Frame α)
    (hBP : ¬ B.P ≼ A.o ⋎ A.u ⋎ A.P) (hPl' : ¬ B.P ≼ A.o ⋎ A.u) :
    ∃ (O w' : α) (hw' : IsLatAtom w') (hwl' : ¬ w' ≼ A.o ⋎ A.u) (hPm' : ¬ B.P ≼ A.u ⋎ w')
      (hPv' : B.P ≼ A.o ⋎ A.u ⋎ w'),
      IsLatAtom O ∧ ¬ O ≼ A.o ⋎ A.u ⋎ B.P ∧
      (∀ z, IsLatAtom z → z ≼ A.o ⋎ A.u ⋎ A.P → IsLatAtom (proj O (A.o ⋎ A.u ⋎ B.P) z)) ∧
      (∀ z, z ≼ A.o ⋎ A.u → proj O (A.o ⋎ A.u ⋎ B.P) z = z) ∧
      proj O (A.o ⋎ A.u ⋎ B.P) A.P = B.P ∧
      (∀ z, A.IsScalar z → proj O (A.o ⋎ A.u ⋎ B.P) (A.dir z) =
        (A.new w' B.P hw' B.hP hwl' hPl' hPm' hPv').dir z) := by
  have hP' := B.hP
  /- The centre O. -/
  have hPP' : A.P ≠ B.P := by intro e; apply hBP; rw [← e]; exact rle_join_right _ _
  obtain ⟨O, hO, hOl, hOP, hOP'⟩ := ThirdAtom.third A.P B.P A.hP hP' hPP'
  have hP'O : B.P ≼ O ⋎ A.P := exchange hO A.hP hP' hOP hOl
  have hPO : A.P ≼ O ⋎ B.P := exchange hO hP' A.hP hOP' (by rw [join_comm']; exact hOl)
  -- O lies outside π′ = ℓ ⋎ P′ (otherwise P would lie in π′, and then P′ in π) ...
  have hπ'O : ¬ O ≼ A.o ⋎ A.u ⋎ B.P := by
    intro h
    have hPπ' : A.P ≼ A.o ⋎ A.u ⋎ B.P :=
      rle_trans _ _ _ hPO (join_rle _ _ _ h (rle_join_right _ _))
    have he := exchange_alg hP' hPπ' A.hPl
    apply hBP; rw [he]; exact rle_join_right _ _
  -- ... and outside π = ℓ ⋎ P.
  have hπO : ¬ O ≼ A.o ⋎ A.u ⋎ A.P := by
    intro h; apply hBP; exact rle_trans _ _ _ hP'O (join_rle _ _ _ h (rle_join_right _ _))
  /- What lies in π and π′. -/
  have hlπ : A.o ⋎ A.u ≼ A.o ⋎ A.u ⋎ A.P := rle_join_left _ _
  have hlπ' : A.o ⋎ A.u ≼ A.o ⋎ A.u ⋎ B.P := rle_join_left _ _
  have hoπ : A.o ≼ A.o ⋎ A.u ⋎ A.P := rle_trans _ _ _ (rle_join_left A.o A.u) hlπ
  have huπ : A.u ≼ A.o ⋎ A.u ⋎ A.P := rle_trans _ _ _ (rle_join_right A.o A.u) hlπ
  have hPπ : A.P ≼ A.o ⋎ A.u ⋎ A.P := rle_join_right _ _
  -- Every line z ⋎ O (z in π) meets π′ in a point.
  have hπ : A.o ⋎ A.u ⋎ A.P ≼ O ⋎ (A.o ⋎ A.u ⋎ B.P) := join_rle _ _ _
    (rle_trans _ _ _ hlπ' (rle_join_right _ _))
    (rle_trans _ _ _ hPO (join_rle _ _ _ (rle_join_left _ _)
      (rle_trans _ _ _ (rle_join_right (A.o ⋎ A.u) B.P) (rle_join_right _ _))))
  have pat : ∀ z, IsLatAtom z → z ≼ A.o ⋎ A.u ⋎ A.P →
      IsLatAtom (proj O (A.o ⋎ A.u ⋎ B.P) z) := by
    intro z hz hzπ
    have hzO : z ≠ O := by intro e; apply hπO; rw [← e]; exact hzπ
    exact line_through_outside hz hO hπ'O (intersection hz hO hzO (rle_trans _ _ _ hzπ hπ))
  /- The projection fixes ℓ and sends P to P′. -/
  have pfix : ∀ z, z ≼ A.o ⋎ A.u → proj O (A.o ⋎ A.u ⋎ B.P) z = z :=
    fun z hz ↦ proj_fixed hO hπ'O (rle_trans _ _ _ hz hlπ')
  have pu := pfix A.u (rle_join_right _ _)
  have pP : proj O (A.o ⋎ A.u ⋎ B.P) A.P = B.P :=
    (atom_le_atom (pat _ A.hP hPπ) hP'
      (rle_meet _ _ _ (by rw [join_comm']; exact hP'O) (rle_join_right _ _))).symm
  /- The new frame C: o, u, w := image of ω, P := P′. -/
  obtain ⟨hω, hωu, hωl, _, hωo⟩ := A.dir_facts A.o_scalar
  have hωπ : A.dir A.o ≼ A.o ⋎ A.u ⋎ A.P :=
    rle_trans _ _ _ (meet_rle_left _ _) (join_rle _ _ _ hoπ hPπ)
  have luω : A.u ⋎ A.dir A.o = A.u ⋎ A.w :=
    line_unique A.hu hω A.hu A.hw (fun e ↦ hωu e.symm) (rle_join_left _ _) (meet_rle_right _ _)
  have hW := pat _ hω hωπ
  -- The image of ω is not on ℓ (projection is injective).
  have hWl : ¬ proj O (A.o ⋎ A.u ⋎ B.P) (A.dir A.o) ≼ A.o ⋎ A.u := by
    intro h
    have hv := pfix _ h
    have e := proj_injective hω hW hO hπ'O hπO hωπ (rle_trans _ _ _ h hlπ) hW
      (by rw [hv]; exact hW) hv.symm
    apply hωl; rw [e]; exact h
  -- P′ is not on the new line at infinity: project back.
  have hPm' : ¬ B.P ≼ A.u ⋎ proj O (A.o ⋎ A.u ⋎ B.P) (A.dir A.o) := by
    intro h
    apply A.hPm
    rw [← luω]
    exact proj_line_back A.hP A.hu hω hO hπO hπ'O hPπ huπ hωπ (pat _ A.hP hPπ)
      (pat _ A.hu huπ) hW (by rw [pP, pu]; exact h)
  have hPv' : B.P ≼ A.o ⋎ A.u ⋎ proj O (A.o ⋎ A.u ⋎ B.P) (A.dir A.o) := by
    have hPoω : A.P ≼ A.o ⋎ A.dir A.o := by
      have h' := exchange hω A.ho A.hP hωo (meet_rle_left _ _)
      rw [join_comm']; exact h'
    have h' := proj_line A.ho hω hO hπ'O (pat _ A.ho hoπ) hW hPoω
    rw [pP, pfix A.o (rle_join_left _ _)] at h'
    exact rle_trans _ _ _ h' (join_rle _ _ _
      (rle_trans _ _ _ (rle_join_left A.o A.u) (rle_join_left _ _)) (rle_join_right _ _))
  let C := A.new (proj O (A.o ⋎ A.u ⋎ B.P) (A.dir A.o)) B.P hW B.hP hWl hPl' hPm' hPv'
  /- The projection sends the directions of A to those of C. -/
  have rC : ∀ z, A.IsScalar z → proj O (A.o ⋎ A.u ⋎ B.P) (A.dir z) = C.dir z := by
    intro z hz
    obtain ⟨hν, _, _, _, _⟩ := A.dir_facts hz
    have hzπ : z ≼ A.o ⋎ A.u ⋎ A.P := rle_trans _ _ _ hz.2.1 hlπ
    have hνπ : A.dir z ≼ A.o ⋎ A.u ⋎ A.P :=
      rle_trans _ _ _ (meet_rle_left _ _) (join_rle _ _ _ hzπ hPπ)
    -- On the line z ⋎ P′ ...
    have h1 := proj_line hz.1 A.hP hO hπ'O (pat _ hz.1 hzπ) (pat _ A.hP hPπ)
      (show A.dir z ≼ z ⋎ A.P from meet_rle_left _ _)
    rw [pfix z hz.2.1, pP] at h1
    -- ... and on the new line at infinity.
    have h2 := proj_line A.hu hω hO hπ'O (pat _ A.hu huπ) hW
      (show A.dir z ≼ A.u ⋎ A.dir A.o by rw [luω]; exact meet_rle_right _ _)
    rw [pu] at h2
    exact atom_le_atom (C.dir_facts hz).1 (pat _ hν hνπ) (rle_meet _ _ _ h1 h2)
  exact ⟨O, _, hW, hWl, hPm', hPv', hO, hπ'O, pat, pfix, pP, rC⟩

/-- **To another plane.** If A and B have the same o and u and the P of B lies outside the
plane ℓ ⋎ P of A, they give the same x + y.

Proof: project from a point O (`frame_proj`). The figure of A goes to the figure of a
frame C with auxiliary point P′ and the same sum; C and B differ only in the line at
infinity (`sum_same_P`). -/
theorem sum_other_plane [AC α] [ThirdAtom α] [DimThree α] (B : Frame α)
    (ho : B.o = A.o) (hu : B.u = A.u) (hBP : ¬ B.P ≼ A.o ⋎ A.u ⋎ A.P) {x y : α}
    (hx : A.IsScalar x) (hy : A.IsScalar y) : A.sum x y = B.sum x y := by
  have hPl' : ¬ B.P ≼ A.o ⋎ A.u := fun h ↦ hBP (rle_trans _ _ _ h (rle_join_left _ _))
  obtain ⟨O, w', hw', hwl', hPm', hPv', hO, hπ'O, pat, pfix, pP, rC⟩ :=
    A.frame_proj B hBP hPl'
  let C := A.new w' B.P hw' B.hP hwl' hPl' hPm' hPv'
  have hlπ : A.o ⋎ A.u ≼ A.o ⋎ A.u ⋎ A.P := rle_join_left _ _
  have huπ : A.u ≼ A.o ⋎ A.u ⋎ A.P := rle_trans _ _ _ (rle_join_right A.o A.u) hlπ
  have hoπ : A.o ≼ A.o ⋎ A.u ⋎ A.P := rle_trans _ _ _ (rle_join_left A.o A.u) hlπ
  have hPπ : A.P ≼ A.o ⋎ A.u ⋎ A.P := rle_join_right _ _
  have pu := pfix A.u (rle_join_right _ _)
  obtain ⟨hω, _, _, _, _⟩ := A.dir_facts A.o_scalar
  have hωπ : A.dir A.o ≼ A.o ⋎ A.u ⋎ A.P :=
    rle_trans _ _ _ (meet_rle_left _ _) (join_rle _ _ _ hoπ hPπ)
  /- The projection sends the auxiliary point of A to that of C. -/
  have hC : proj O (A.o ⋎ A.u ⋎ B.P) (A.aux y) = C.aux y := by
    obtain ⟨hH, _, _⟩ := A.aux_facts hy
    have hyπ : y ≼ A.o ⋎ A.u ⋎ A.P := rle_trans _ _ _ hy.2.1 hlπ
    have hHπ : A.aux y ≼ A.o ⋎ A.u ⋎ A.P :=
      rle_trans _ _ _ (meet_rle_right _ _) (join_rle _ _ _ hPπ huπ)
    have h1 := proj_line hy.1 hω hO hπ'O (pat _ hy.1 hyπ) (pat _ hω hωπ)
      (show A.aux y ≼ y ⋎ A.dir A.o from meet_rle_left _ _)
    rw [pfix y hy.2.1, rC A.o A.o_scalar] at h1
    have h2 := proj_line A.hP A.hu hO hπ'O (pat _ A.hP hPπ) (pat _ A.hu huπ)
      (show A.aux y ≼ A.P ⋎ A.u from meet_rle_right _ _)
    rw [pP, pu] at h2
    exact atom_le_atom (C.aux_facts hy).1 (pat _ hH hHπ) (rle_meet _ _ _ h1 h2)
  /- The sum stays in place, so A and C give the same sum. -/
  have hAC : A.sum x y = C.sum x y := by
    obtain ⟨hs, hsl, _⟩ := A.sum_scalar hx hy
    obtain ⟨hH, _, _⟩ := A.aux_facts hy
    obtain ⟨hν, _, _, _, _⟩ := A.dir_facts hx
    have hHπ : A.aux y ≼ A.o ⋎ A.u ⋎ A.P :=
      rle_trans _ _ _ (meet_rle_right _ _) (join_rle _ _ _ hPπ huπ)
    have hνπ : A.dir x ≼ A.o ⋎ A.u ⋎ A.P :=
      rle_trans _ _ _ (meet_rle_left _ _) (join_rle _ _ _ (rle_trans _ _ _ hx.2.1 hlπ) hPπ)
    have h' := proj_line hH hν hO hπ'O (pat _ hH hHπ) (pat _ hν hνπ)
      (show A.sum x y ≼ A.aux y ⋎ A.dir x from meet_rle_left _ _)
    rw [pfix _ hsl, hC, rC x hx] at h'
    exact atom_le_atom (C.sum_scalar hx hy).1 hs (rle_meet _ _ _ h' hsl)
  rw [hAC]
  -- C and B have the same o, u and P.
  exact C.sum_same_P B ho hu rfl hx hy

/-- Scalars are scalars in every frame with the same o and u. -/
theorem scalar_over {S T : Frame α} (ho : T.o = S.o) (hu : T.u = S.u) {x : α}
    (hx : S.IsScalar x) : T.IsScalar x := by
  unfold IsScalar; rw [ho, hu]; exact hx

/-- **The general principle.** If a quantity F agrees for two frames (with the o and u
of A) whenever the P of the second lies outside the plane of the first, then it agrees
for all such frames.

Proof: if the P of B lies in the plane of A, pass through a frame D whose auxiliary
point q lies outside that plane (`DimThree`). -/
theorem indep_general [AC α] [ThirdAtom α] [DimThree α] (F : Frame α → α)
    (hF : ∀ S T : Frame α, S.o = A.o → S.u = A.u → T.o = A.o → T.u = A.u →
      ¬ T.P ≼ S.o ⋎ S.u ⋎ S.P → F S = F T)
    (B : Frame α) (ho : B.o = A.o) (hu : B.u = A.u) : F A = F B := by
  rcases Classical.em (B.P ≼ A.o ⋎ A.u ⋎ A.P) with hin | hout
  · -- A point q outside the plane, and a third point c on o ⋎ q.
    obtain ⟨q, hq, hqπ⟩ := DimThree.outside A.o A.u A.P A.ho A.hu A.hP
    have hoπ : A.o ≼ A.o ⋎ A.u ⋎ A.P :=
      rle_trans _ _ _ (rle_join_left A.o A.u) (rle_join_left _ _)
    have hoq : A.o ≠ q := by intro h; apply hqπ; rw [← h]; exact hoπ
    obtain ⟨c, hc, hcl, hco, hcq⟩ := ThirdAtom.third A.o q A.ho hq hoq
    have hql : ¬ q ≼ A.o ⋎ A.u := fun h ↦ hqπ (rle_trans _ _ _ h (rle_join_left _ _))
    have hqoc : q ≼ A.o ⋎ c := by
      have h' := exchange hc A.ho hq hco hcl
      rw [join_comm']; exact h'
    -- o ⋎ q and ℓ meet only in o.
    have hne : A.o ⋎ q ≠ A.o ⋎ A.u := by
      intro h; apply hql; rw [← h]; exact rle_join_right _ _
    have hmeet := meet_point_lines A.ho hq A.ho A.hu A.ho hne
      (rle_meet _ _ _ (rle_join_left _ _) (rle_join_left _ _))
    have hcl' : ¬ c ≼ A.o ⋎ A.u := by
      intro h
      have h' : c ≼ (A.o ⋎ q) ⋏ (A.o ⋎ A.u) := rle_meet _ _ _ hcl h
      rw [hmeet] at h'
      exact hco (atom_le_atom A.ho hc h')
    -- q is not on u ⋎ c (otherwise u would lie on o ⋎ q, and then u = o).
    have hqm : ¬ q ≼ A.u ⋎ c := by
      intro h
      have l1 := line_unique hq hc A.hu hc (fun h' ↦ hcq h'.symm) h (rle_join_right _ _)
      have l2 := line_unique hq hc A.ho hq (fun h' ↦ hcq h'.symm) (rle_join_right _ _) hcl
      have hu' : A.u ≼ (A.o ⋎ q) ⋏ (A.o ⋎ A.u) := by
        refine rle_meet _ _ _ ?_ (rle_join_right _ _)
        rw [← l2, l1]; exact rle_join_left _ _
      rw [hmeet] at hu'
      exact A.hou (atom_le_atom A.ho A.hu hu').symm
    have hqv : q ≼ A.o ⋎ A.u ⋎ c := rle_trans _ _ _ hqoc
      (join_rle _ _ _ (rle_trans _ _ _ (rle_join_left A.o A.u) (rle_join_left _ _))
        (rle_join_right _ _))
    let D : Frame α := ⟨A.o, A.u, c, q, A.ho, A.hu, hc, hq, A.hou, hcl', hql, hqm, hqv⟩
    -- The P of B is not in the plane ℓ ⋎ q (otherwise the two planes would coincide).
    have hBl : ¬ B.P ≼ A.o ⋎ A.u := by rw [← ho, ← hu]; exact B.hPl
    have hBD : ¬ B.P ≼ A.o ⋎ A.u ⋎ q := by
      intro h
      have he1 := exchange_alg A.hP hin hBl
      have he2 := exchange_alg hq h hBl
      apply hqπ; rw [← he1, he2]; exact rle_join_right _ _
    rw [hF A D rfl rfl rfl rfl hqπ]
    exact hF D B rfl rfl ho hu hBD
  · exact hF A B rfl rfl ho hu hout

/-- **The sum does not depend on the frame**, only on o and u: `sum_other_plane` and
`indep_general`. -/
theorem sum_indep [AC α] [ThirdAtom α] [DimThree α] (B : Frame α)
    (ho : B.o = A.o) (hu : B.u = A.u) {x y : α} (hx : A.IsScalar x) (hy : A.IsScalar y) :
    A.sum x y = B.sum x y :=
  A.indep_general (fun S ↦ S.sum x y)
    (fun S T hSo hSu hTo hTu hout ↦ S.sum_other_plane T (hTo.trans hSo.symm)
      (hTu.trans hSu.symm) hout (scalar_over hSo hSu hx) (scalar_over hSo hSu hy))
    B ho hu

/-- **Addition is commutative: x + y = y + x.** By `sum_swap` (x + y in A is y + x in
the swapped frame) and `sum_indep` (the frame does not matter). -/
theorem sum_comm [AC α] [ThirdAtom α] [DimThree α] {x y : α}
    (hx : A.IsScalar x) (hy : A.IsScalar y) : A.sum x y = A.sum y x := by
  rw [A.sum_swap x y]
  exact A.swap.sum_indep A rfl rfl hy hx

/-! ### Associativity -/

/-- The same frame with another auxiliary point Q in the same plane (Q off ℓ and off
the line at infinity). -/
def withP (Q : α) (hQ : IsLatAtom Q) (hQl : ¬ Q ≼ A.o ⋎ A.u) (hQm : ¬ Q ≼ A.u ⋎ A.w)
    (hQv : Q ≼ A.o ⋎ A.u ⋎ A.w) : Frame α :=
  ⟨A.o, A.u, A.w, Q, A.ho, A.hu, A.hw, hQ, A.hou, A.hwl, hQl, hQm, hQv⟩

/-- **Addition is associative: (x + y) + z = x + (y + z).**

Proof: compute (x + y) + z and y + z in the frame A′ with auxiliary point H_y = aux y
(allowed by `sum_indep`). In A′
* the direction of y ⋎ H_y is ω (the direction of oP);
* the direction of (x + y) ⋎ H_y is the direction of xP;
* the auxiliary point K of z is the auxiliary point of y + z in A.
So both sides become (K ⋎ dir x) ⋏ ℓ. No further Desargues needed. -/
theorem sum_assoc [AC α] [ThirdAtom α] [DimThree α] {x y z : α}
    (hx : A.IsScalar x) (hy : A.IsScalar y) (hz : A.IsScalar z) :
    A.sum (A.sum x y) z = A.sum x (A.sum y z) := by
  obtain ⟨hω, _, hωl, _, _⟩ := A.dir_facts A.o_scalar
  obtain ⟨hν, _, _, _, _⟩ := A.dir_facts hx
  obtain ⟨hH, hHl, _⟩ := A.aux_facts hy
  /- The frame A′ with auxiliary point H_y. -/
  have hHL : ¬ A.aux y ≼ A.u ⋎ A.w := by
    intro h; apply hHl
    rw [A.of_Pu_L hH (meet_rle_right _ _) h]; exact rle_join_right _ _
  have hHv : A.aux y ≼ A.o ⋎ A.u ⋎ A.w :=
    rle_trans _ _ _ (meet_rle_right _ _) (join_rle _ _ _ A.hPv
      (rle_trans _ _ _ (rle_join_right A.o A.u) (rle_join_left _ _)))
  let A' := A.withP (A.aux y) hH hHl hHL hHv
  have hs1 := A.sum_scalar hx hy
  have hs := A'.sum_scalar hy hz
  /- (1) In A′ the direction of y ⋎ H_y is ω. -/
  have hHy : A.aux y ≠ y := by intro e; apply hHl; rw [e]; exact hy.2.1
  have h1 : A'.dir y = A.dir A.o := by
    have hω1 : A.dir A.o ≼ y ⋎ A.aux y := by
      have h' := exchange hH hy.1 hω hHy (meet_rle_left _ _)
      rw [join_comm']; exact h'
    exact (atom_le_atom (A'.dir_facts hy).1 hω
      (rle_meet _ _ _ hω1 (meet_rle_right _ _))).symm
  /- (2) In A′ the direction of (x + y) ⋎ H_y is that of xP. -/
  have h2 : A'.dir (A.sum x y) = A.dir x := by
    have hs1H : A.sum x y ≠ A.aux y := by
      intro e; apply hHl; rw [← e]; exact hs1.2.1
    have hν1 : A.dir x ≼ A.sum x y ⋎ A.aux y :=
      exchange hs1.1 hH hν hs1H (meet_rle_left _ _)
    exact (atom_le_atom (A'.dir_facts hs1).1 hν
      (rle_meet _ _ _ hν1 (meet_rle_right _ _))).symm
  /- (3) The auxiliary point of z in A′ is the auxiliary point of y + z in A. -/
  have h3 : A'.aux z = A.aux (A'.sum y z) := by
    obtain ⟨hK, _, _⟩ := A'.aux_facts hz
    -- y + z lies on K ⋎ ω ...
    have hsK : A'.sum y z ≼ A.dir A.o ⋎ A'.aux z := by
      have h' : A'.sum y z ≼ A'.aux z ⋎ A'.dir y := meet_rle_left _ _
      rw [h1, join_comm' (A'.aux z)] at h'; exact h'
    have hsω : A'.sum y z ≠ A.dir A.o := by
      intro e; apply hωl; rw [← e]; exact hs.2.1
    -- ... so K lies on (y + z) ⋎ ω, and on P ⋎ u.
    have hK1 : A'.aux z ≼ A'.sum y z ⋎ A.dir A.o := exchange hs.1 hω hK hsω hsK
    have hK2 : A'.aux z ≼ A.P ⋎ A.u := rle_trans _ _ _
      (show A'.aux z ≼ A.aux y ⋎ A.u from meet_rle_right _ _)
      (join_rle _ _ _ (show A.aux y ≼ A.P ⋎ A.u from meet_rle_right _ _)
        (rle_join_right _ _))
    exact atom_le_atom (A.aux_facts hs).1 hK (rle_meet _ _ _ hK1 hK2)
  /- Compute both sums in A′. -/
  have e1 : A.sum (A.sum x y) z = A'.sum (A.sum x y) z := A.sum_indep A' rfl rfl hs1 hz
  have e2 : A.sum y z = A'.sum y z := A.sum_indep A' rfl rfl hy hz
  rw [e1, e2]
  show (A'.aux z ⋎ A'.dir (A.sum x y)) ⋏ (A.o ⋎ A.u) =
    (A.aux (A'.sum y z) ⋎ A.dir x) ⋏ (A.o ⋎ A.u)
  rw [h2, h3]

/-! ### Multiplication -/

/-- The auxiliary point for multiplying by y (unit e): the line through y parallel to eP,
meet the line o ⋎ P. -/
def maux (e y : α) : α := (y ⋎ A.dir e) ⋏ (A.o ⋎ A.P)

/-- **The product** x · y (unit e): the line through `maux e y` parallel to xP, meet ℓ. -/
def mul (e x y : α) : α := (A.maux e y ⋎ A.dir x) ⋏ (A.o ⋎ A.u)

/-- A point on o ⋎ P and on the line at infinity is ω, the direction of oP. -/
theorem of_oP_L [AC α] {z : α} (hz : IsLatAtom z) (h1 : z ≼ A.o ⋎ A.P)
    (h2 : z ≼ A.u ⋎ A.w) : z = A.dir A.o :=
  atom_le_atom (A.dir_facts A.o_scalar).1 hz (rle_meet _ _ _ h1 h2)

/-- The direction of eP is not on o ⋎ P (for e ≠ o). -/
theorem eps_not_oP [AC α] {e : α} (he : A.IsScalar e) (heo : e ≠ A.o) :
    ¬ A.dir e ≼ A.o ⋎ A.P := fun h ↦
  A.dir_ne he heo (A.of_oP_L (A.dir_facts he).1 h (meet_rle_right _ _)).symm

/-- The auxiliary point of 0 is o itself. -/
theorem maux_zero [AC α] {e : α} (he : A.IsScalar e) (heo : e ≠ A.o) :
    A.maux e A.o = A.o := by
  obtain ⟨hε, _, _, _, _⟩ := A.dir_facts he
  have hne : A.o ⋎ A.dir e ≠ A.o ⋎ A.P := by
    intro h; apply A.eps_not_oP he heo; rw [← h]; exact rle_join_right _ _
  exact meet_point_lines A.ho hε A.ho A.hP A.ho hne
    (rle_meet _ _ _ (rle_join_left _ _) (rle_join_left _ _))

/-- **The auxiliary point** of y ≠ o is a point off ℓ and off the line at infinity. -/
theorem maux_facts [AC α] {e y : α} (he : A.IsScalar e) (heo : e ≠ A.o)
    (hy : A.IsScalar y) (hyo : y ≠ A.o) :
    IsLatAtom (A.maux e y) ∧ ¬ A.maux e y ≼ A.o ⋎ A.u ∧ ¬ A.maux e y ≼ A.u ⋎ A.w := by
  obtain ⟨hε, _, hεl, _, _⟩ := A.dir_facts he
  have hεy : A.dir e ≠ y := by intro h; apply hεl; rw [h]; exact hy.2.1
  -- y ⋎ ε and o ⋎ P are different lines ...
  have hL : y ⋎ A.dir e ≠ A.o ⋎ A.P := by
    intro h; apply A.eps_not_oP he heo; rw [← h]; exact rle_join_right _ _
  -- ... in one plane, so they meet.
  have lyo : y ⋎ A.o = A.o ⋎ A.u :=
    line_unique hy.1 A.ho A.ho A.hu hyo hy.2.1 (rle_join_left _ _)
  have hεv : A.dir e ≼ y ⋎ (A.o ⋎ A.P) := rle_trans _ _ _ (meet_rle_left _ _)
    (join_rle _ _ _
      (rle_trans _ _ _ he.2.1 (by
        rw [← lyo]
        exact join_rle _ _ _ (rle_join_left _ _)
          (rle_trans _ _ _ (rle_join_left A.o A.P) (rle_join_right _ _))))
      (rle_trans _ _ _ (rle_join_right A.o A.P) (rle_join_right _ _)))
  have h0 : A.maux e y ≠ 𝟎 := by
    rw [maux, ← join_comm' (A.dir e) y]; exact intersection hε hy.1 hεy hεv
  have hat := meet_point_atom hy.1 hε A.ho A.hP hL h0
  have hM1 : A.maux e y ≼ y ⋎ A.dir e := meet_rle_left _ _
  have hM2 : A.maux e y ≼ A.o ⋎ A.P := meet_rle_right _ _
  refine ⟨hat, ?_, ?_⟩
  · -- On ℓ the auxiliary point would be o; then ε would lie on o ⋎ y = ℓ.
    intro h
    have e1 := A.of_oP_ℓ hat hM2 h
    have ho' : A.o ≼ y ⋎ A.dir e := by rw [← e1]; exact hM1
    apply hεl
    exact rle_trans _ _ _ (exchange A.ho hy.1 hε (fun h' ↦ hyo h'.symm) ho')
      (join_rle _ _ _ (rle_join_left _ _) hy.2.1)
  · -- On the line at infinity it would be ω; then y would lie on ω ⋎ ε, so y = u.
    intro h
    have e1 := A.of_oP_L hat hM2 h
    have hω' : A.dir A.o ≼ A.dir e ⋎ y := by rw [← e1, join_comm' (A.dir e) y]; exact hM1
    have hy' := exchange (A.dir_facts A.o_scalar).1 hε hy.1 (A.dir_ne he heo) hω'
    exact hy.2.2 (A.of_ℓ_L hy.1 hy.2.1
      (rle_trans _ _ _ hy' (join_rle _ _ _ (meet_rle_right _ _) (meet_rle_right _ _))))

/-- **x · 0 = 0.** The auxiliary point of 0 is o, and the line through o meets ℓ in o. -/
theorem mul_zero_right [AC α] {e x : α} (he : A.IsScalar e) (heo : e ≠ A.o)
    (hx : A.IsScalar x) : A.mul e x A.o = A.o := by
  obtain ⟨hν, _, hνl, _, _⟩ := A.dir_facts hx
  have hne : A.o ⋎ A.dir x ≠ A.o ⋎ A.u := by
    intro h; apply hνl; rw [← h]; exact rle_join_right _ _
  show (A.maux e A.o ⋎ A.dir x) ⋏ (A.o ⋎ A.u) = A.o
  rw [A.maux_zero he heo]
  exact meet_point_lines A.ho hν A.ho A.hu A.ho hne
    (rle_meet _ _ _ (rle_join_left _ _) (rle_join_left _ _))

/-- **x · y is a scalar.** -/
theorem mul_scalar [AC α] {e x y : α} (he : A.IsScalar e) (heo : e ≠ A.o)
    (hx : A.IsScalar x) (hy : A.IsScalar y) : A.IsScalar (A.mul e x y) := by
  rcases Classical.em (y = A.o) with hyo | hyo
  · rw [hyo, A.mul_zero_right he heo hx]; exact A.o_scalar
  obtain ⟨hM, hMl, hML⟩ := A.maux_facts he heo hy hyo
  exact A.meet_scalar hM hMl hML (rle_trans _ _ _ (meet_rle_right _ _) (join_rle _ _ _
    (rle_trans _ _ _ (rle_join_left A.o A.u) (rle_join_left _ _)) A.hPv)) hx

/-- **x · 1 = x.** The auxiliary point of e is P itself, and the line through P in the
direction of xP is xP. -/
theorem mul_one_right [AC α] {e x : α} (he : A.IsScalar e) (heo : e ≠ A.o)
    (hx : A.IsScalar x) : A.mul e x e = x := by
  obtain ⟨hε, _, _, _, hεe⟩ := A.dir_facts he
  obtain ⟨hM, _, _⟩ := A.maux_facts he heo he heo
  have hPM : A.P = A.maux e e := by
    have hP1 : A.P ≼ e ⋎ A.dir e := by
      have h' := exchange hε he.1 A.hP hεe (meet_rle_left _ _)
      rw [join_comm']; exact h'
    exact atom_le_atom hM A.hP (rle_meet _ _ _ hP1 (rle_join_right _ _))
  obtain ⟨hν, _, _, hνP, _⟩ := A.dir_facts hx
  have hx1 : x ≼ A.maux e e ⋎ A.dir x := by
    rw [← hPM]
    have h' := exchange hν A.hP hx.1 hνP
      (by rw [join_comm']; exact (meet_rle_left _ _ : A.dir x ≼ x ⋎ A.P))
    rw [join_comm']; exact h'
  exact (atom_le_atom (A.mul_scalar he heo hx he).1 hx.1 (rle_meet _ _ _ hx1 hx.2.1)).symm

/-- **1 · y = y.** The direction of eP is the one already used for the auxiliary point
of y, so the line goes back through y. -/
theorem mul_one_left [AC α] {e y : α} (he : A.IsScalar e) (heo : e ≠ A.o)
    (hy : A.IsScalar y) : A.mul e e y = y := by
  rcases Classical.em (y = A.o) with hyo | hyo
  · rw [hyo]; exact A.mul_zero_right he heo he
  obtain ⟨hM, _, hML⟩ := A.maux_facts he heo hy hyo
  obtain ⟨hε, _, _, _, _⟩ := A.dir_facts he
  have hMε : A.maux e y ≠ A.dir e := by
    intro h; apply hML; rw [h]; exact meet_rle_right _ _
  have hy1 : y ≼ A.maux e y ⋎ A.dir e := exchange hM hε hy.1 hMε
    (by rw [join_comm']; exact (meet_rle_left _ _ : A.maux e y ≼ y ⋎ A.dir e))
  exact (atom_le_atom (A.mul_scalar he heo he hy).1 hy.1 (rle_meet _ _ _ hy1 hy.2.1)).symm

/-- **0 · y = 0.** The auxiliary point lies on o ⋎ P, the line in the direction of oP,
which meets ℓ in o. -/
theorem mul_zero_left [AC α] {e y : α} (he : A.IsScalar e) (heo : e ≠ A.o)
    (hy : A.IsScalar y) : A.mul e A.o y = A.o := by
  rcases Classical.em (y = A.o) with hyo | hyo
  · rw [hyo]; exact A.mul_zero_right he heo A.o_scalar
  obtain ⟨hM, _, hML⟩ := A.maux_facts he heo hy hyo
  obtain ⟨hω, _, _, _, _⟩ := A.dir_facts A.o_scalar
  have hMω : A.maux e y ≠ A.dir A.o := by
    intro h; apply hML; rw [h]; exact meet_rle_right _ _
  have l := line_unique hM hω A.ho A.hP hMω (meet_rle_right _ _) (meet_rle_left _ _)
  have ho1 : A.o ≼ A.maux e y ⋎ A.dir A.o := by rw [l]; exact rle_join_left _ _
  exact (atom_le_atom (A.mul_scalar he heo A.o_scalar hy).1 A.ho
    (rle_meet _ _ _ ho1 (rle_join_left _ _))).symm

/-! ### The product does not depend on the frame -/

/-- A point on z ⋎ P and on ℓ is z (z a scalar). -/
theorem of_zP_ℓ [AC α] {z t : α} (hz : A.IsScalar z) (ht : IsLatAtom t)
    (h1 : t ≼ z ⋎ A.P) (h2 : t ≼ A.o ⋎ A.u) : t = z :=
  A.of_cQ_ℓ hz.1 hz.2.1 A.hP A.hPl ht h1 h2

/-- Different scalars have different directions. -/
theorem dir_inj [AC α] {x z : α} (hx : A.IsScalar x) (hz : A.IsScalar z) (hxz : x ≠ z) :
    A.dir x ≠ A.dir z := by
  intro h
  obtain ⟨hν, _, _, hνP, _⟩ := A.dir_facts hx
  have hne : x ⋎ A.P ≠ z ⋎ A.P := by
    intro h'; apply hxz
    exact A.of_zP_ℓ hz hx.1 (by rw [← h']; exact rle_join_left _ _) hx.2.1
  -- Both lines pass through P, so they meet only in P.
  have heq := meet_point_lines hx.1 A.hP hz.1 A.hP A.hP hne
    (rle_meet _ _ _ (rle_join_right _ _) (rle_join_right _ _))
  have h2 : A.dir x ≼ (x ⋎ A.P) ⋏ (z ⋎ A.P) :=
    rle_meet _ _ _ (meet_rle_left _ _) (by rw [h]; exact meet_rle_left _ _)
  rw [heq] at h2
  exact hνP (atom_le_atom A.hP hν h2)

/-- The auxiliary point for multiplication is always an atom. -/
theorem maux_atom [AC α] {e y : α} (he : A.IsScalar e) (heo : e ≠ A.o) (hy : A.IsScalar y) :
    IsLatAtom (A.maux e y) := by
  rcases Classical.em (y = A.o) with hyo | hyo
  · rw [hyo, A.maux_zero he heo]; exact A.ho
  · exact (A.maux_facts he heo hy hyo).1

/-- For y ≠ e the auxiliary point is not P. -/
theorem maux_ne_P [AC α] {e y : α} (he : A.IsScalar e) (hy : A.IsScalar y) (hye : y ≠ e) :
    A.maux e y ≠ A.P := by
  intro h
  obtain ⟨hε, _, _, hεP, _⟩ := A.dir_facts he
  have hP1 : A.P ≼ A.dir e ⋎ y := by
    rw [← h, join_comm' (A.dir e) y]; exact meet_rle_left _ _
  -- Then y would lie on P ⋎ ε = e ⋎ P, so y = e.
  have hy' := exchange A.hP hε hy.1 (fun h' ↦ hεP h'.symm) hP1
  apply hye
  exact A.of_zP_ℓ he hy.1
    (rle_trans _ _ _ hy' (join_rle _ _ _ (rle_join_right _ _) (meet_rle_left _ _))) hy.2.1

/-- P ⋎ maux e y is the line o ⋎ P (for y ≠ o, y ≠ e). -/
theorem P_maux [AC α] {e y : α} (he : A.IsScalar e) (heo : e ≠ A.o) (hy : A.IsScalar y)
    (hyo : y ≠ A.o) (hye : y ≠ e) : A.P ⋎ A.maux e y = A.o ⋎ A.P :=
  line_unique A.hP (A.maux_facts he heo hy hyo).1 A.ho A.hP
    (fun h ↦ A.maux_ne_P he hy hye h.symm) (rle_join_right _ _) (meet_rle_right _ _)

/-- The auxiliary point and the directions of xP and eP form a proper triangle
(for x ≠ e, y ≠ o). -/
theorem mtriangle [AC α] {e x y : α} (he : A.IsScalar e) (heo : e ≠ A.o) (hx : A.IsScalar x)
    (hy : A.IsScalar y) (hxe : x ≠ e) (hyo : y ≠ A.o) :
    A.maux e y ≠ A.dir x ∧ ¬ A.dir e ≼ A.maux e y ⋎ A.dir x := by
  obtain ⟨hM, _, hML⟩ := A.maux_facts he heo hy hyo
  obtain ⟨hε, _, _, _, _⟩ := A.dir_facts he
  obtain ⟨hν, _, _, _, _⟩ := A.dir_facts hx
  refine ⟨fun h ↦ hML (by rw [h]; exact meet_rle_right _ _), ?_⟩
  -- If ε lay on M ⋎ ν, then M would lie on ε ⋎ ν, the line at infinity.
  intro h
  apply hML
  have h' := exchange hε hν hM (A.dir_inj he hx (fun h'' ↦ hxe h''.symm))
    (by rw [join_comm' (A.dir x) (A.maux e y)]; exact h)
  exact rle_trans _ _ _ h' (join_rle _ _ _ (meet_rle_right _ _) (meet_rle_right _ _))

/-- **The product does not depend on the line at infinity.** Two frames with the same
o, u and P give the same x · y.

Proof: the triangles (maux e y, dir x, dir e) of A and of B are perspective from P. Two
pairs of corresponding sides meet on ℓ (in u and in y), so by Desargues the third pair
also meets on ℓ. -/
theorem mul_same_P [AC α] [ThirdAtom α] [DimThree α] (B : Frame α)
    (ho : B.o = A.o) (hu : B.u = A.u) (hP : B.P = A.P) {e x y : α}
    (he : A.IsScalar e) (heo : e ≠ A.o) (hx : A.IsScalar x) (hy : A.IsScalar y) :
    A.mul e x y = B.mul e x y := by
  -- Unfold B, using the o, u and P of A.
  obtain ⟨o', u', w', P', ho', hu', hw', hP', hou', hwl', hPl', hPm', hPv'⟩ := B
  change o' = A.o at ho
  change u' = A.u at hu
  change P' = A.P at hP
  subst ho hu hP
  let B : Frame α := ⟨A.o, A.u, w', A.P, ho', hu', hw', hP', hou', hwl', hPl', hPm', hPv'⟩
  show A.mul e x y = B.mul e x y
  have heB : B.IsScalar e := he
  have hxB : B.IsScalar x := hx
  have hyB : B.IsScalar y := hy
  rcases Classical.em (A.u ⋎ A.w = A.u ⋎ w') with hL | hL
  · -- The same line at infinity: then everything coincides.
    show (((y ⋎ ((e ⋎ A.P) ⋏ (A.u ⋎ A.w))) ⋏ (A.o ⋎ A.P)) ⋎ ((x ⋎ A.P) ⋏ (A.u ⋎ A.w)))
        ⋏ (A.o ⋎ A.u) =
      (((y ⋎ ((e ⋎ A.P) ⋏ (A.u ⋎ w'))) ⋏ (A.o ⋎ A.P)) ⋎ ((x ⋎ A.P) ⋏ (A.u ⋎ w')))
        ⋏ (A.o ⋎ A.u)
    rw [hL]
  /- The cases with 0 and 1. -/
  rcases Classical.em (y = A.o) with hyo | hyo
  · rw [hyo, A.mul_zero_right he heo hx]; exact (B.mul_zero_right heB heo hxB).symm
  rcases Classical.em (x = A.o) with hxo | hxo
  · rw [hxo, A.mul_zero_left he heo hy]; exact (B.mul_zero_left heB heo hyB).symm
  rcases Classical.em (y = e) with hye | hye
  · rw [hye, A.mul_one_right he heo hx]; exact (B.mul_one_right heB heo hxB).symm
  rcases Classical.em (x = e) with hxe | hxe
  · rw [hxe, A.mul_one_left he heo hy]; exact (B.mul_one_left heB heo hyB).symm
  /- The points. -/
  obtain ⟨hε, hεu, _, _, _⟩ := A.dir_facts he
  obtain ⟨hν, hνu, _, _, _⟩ := A.dir_facts hx
  obtain ⟨hM, hMl, hML⟩ := A.maux_facts he heo hy hyo
  obtain ⟨hε', _, _, _, _⟩ := B.dir_facts heB
  obtain ⟨hν', _, _, _, _⟩ := B.dir_facts hxB
  obtain ⟨hM', hM'l, hM'L⟩ := B.maux_facts heB heo hyB hyo
  obtain ⟨hMν, hD1⟩ := A.mtriangle he heo hx hy hxe hyo
  obtain ⟨hM'ν', hD2⟩ := B.mtriangle heB heo hxB hyB hxe hyo
  /- Corresponding vertices differ. -/
  have notBoth : ∀ z, IsLatAtom z → z ≠ A.u → z ≼ A.u ⋎ A.w → z ≼ A.u ⋎ w' → False := by
    intro z hz hzu h1 h2
    apply hL
    rw [← line_unique A.hu hz A.hu A.hw (fun h ↦ hzu h.symm) (rle_join_left _ _) h1,
      line_unique A.hu hz A.hu hw' (fun h ↦ hzu h.symm) (rle_join_left _ _) h2]
  have hab3 : A.dir e ≠ B.dir e := fun h ↦
    notBoth _ hε hεu (meet_rle_right _ _) (by rw [h]; exact meet_rle_right _ _)
  have hab2 : A.dir x ≠ B.dir x := fun h ↦
    notBoth _ hν hνu (meet_rle_right _ _) (by rw [h]; exact meet_rle_right _ _)
  have hMy : A.maux e y ≠ y := by intro h; apply hMl; rw [h]; exact hy.2.1
  have hM'y : B.maux e y ≠ y := by intro h; apply hM'l; rw [h]; exact hy.2.1
  -- y ⋎ ε and y ⋎ ε′ are different lines.
  have hyeP : y ⋎ A.dir e ≠ e ⋎ A.P := by
    intro h; apply hye
    exact A.of_zP_ℓ he hy.1 (by rw [← h]; exact rle_join_left _ _) hy.2.1
  have hεmeet : (y ⋎ A.dir e) ⋏ (e ⋎ A.P) = A.dir e :=
    meet_point_lines hy.1 hε he.1 A.hP hε hyeP
      (rle_meet _ _ _ (rle_join_right _ _) (meet_rle_left _ _))
  have hlyne : y ⋎ A.dir e ≠ y ⋎ B.dir e := by
    intro h
    have h' : B.dir e ≼ (y ⋎ A.dir e) ⋏ (e ⋎ A.P) :=
      rle_meet _ _ _ (by rw [h]; exact rle_join_right _ _) (meet_rle_left _ _)
    rw [hεmeet] at h'
    exact hab3 (atom_le_atom hε hε' h').symm
  have hab1 : A.maux e y ≠ B.maux e y := by
    intro h
    apply hlyne
    have l1 := line_unique hy.1 hM hy.1 hε (fun h' ↦ hMy h'.symm) (rle_join_left _ _)
      (meet_rle_left _ _)
    have l2 := line_unique hy.1 hM' hy.1 hε' (fun h' ↦ hM'y h'.symm) (rle_join_left _ _)
      (meet_rle_left _ _)
    rw [← l1, ← l2, h]
  /- The triangles are perspective from P. -/
  have h1 : B.maux e y ≼ A.P ⋎ A.maux e y := by
    rw [A.P_maux he heo hy hyo hye]; exact meet_rle_right _ _
  have h2 : B.dir x ≼ A.P ⋎ A.dir x := by
    rw [A.P_dir hx, join_comm' A.P x]; exact meet_rle_left _ _
  have h3 : B.dir e ≼ A.P ⋎ A.dir e := by
    rw [A.P_dir he, join_comm' A.P e]; exact meet_rle_left _ _
  /- The sides. -/
  have lL : A.dir x ⋎ A.dir e = A.u ⋎ A.w :=
    line_unique hν hε A.hu A.hw (A.dir_inj hx he hxe) (meet_rle_right _ _)
      (meet_rle_right _ _)
  have lL' : B.dir x ⋎ B.dir e = A.u ⋎ w' :=
    line_unique hν' hε' A.hu hw' (B.dir_inj hxB heB hxe) (meet_rle_right _ _)
      (meet_rle_right _ _)
  have lMε : A.maux e y ⋎ A.dir e = y ⋎ A.dir e :=
    line_unique hM hε hy.1 hε (fun h ↦ hML (by rw [h]; exact meet_rle_right _ _))
      (meet_rle_left _ _) (rle_join_right _ _)
  have lMε' : B.maux e y ⋎ B.dir e = y ⋎ B.dir e :=
    line_unique hM' hε' hy.1 hε' (fun h ↦ hM'L (by rw [h]; exact meet_rle_right _ _))
      (meet_rle_left _ _) (rle_join_right _ _)
  have lMM : A.maux e y ⋎ B.maux e y = A.o ⋎ A.P :=
    line_unique hM hM' A.ho A.hP hab1 (meet_rle_right _ _) (meet_rle_right _ _)
  have hz12 : A.maux e y ⋎ A.dir x ≠ B.maux e y ⋎ B.dir x := by
    intro h
    -- Then that line would be o ⋎ P, and the direction of xP would be ω.
    have l := line_unique hM hM' hM hν hab1 (rle_join_left _ _)
      (by rw [h]; exact rle_join_left _ _)
    have hνoP : A.dir x ≼ A.o ⋎ A.P := by rw [← lMM, l]; exact rle_join_right _ _
    exact A.dir_ne hx hxo (A.of_oP_L hν hνoP (meet_rle_right _ _)).symm
  have hz13 : A.maux e y ⋎ A.dir e ≠ B.maux e y ⋎ B.dir e := by
    rw [lMε, lMε']; exact hlyne
  have hz23 : A.dir x ⋎ A.dir e ≠ B.dir x ⋎ B.dir e := by
    rw [lL, lL']; exact hL
  /- Desargues. -/
  have hD := desargues A.hP hM hν hε hM' hν' hε' hMν hD1 hM'ν' hD2 hab1 hab2 hab3
    h1 h2 h3 hz12 hz13 hz23
  -- The two known intersection points: u (lines at infinity) and y.
  have hA : (A.dir x ⋎ A.dir e) ⋏ (B.dir x ⋎ B.dir e) ≼ A.u := by
    rw [lL, lL', meet_point_lines A.hu A.hw A.hu hw' A.hu hL
      (rle_meet _ _ _ (rle_join_left _ _) (rle_join_left _ _))]
    exact rle_refl _
  have hB : (A.maux e y ⋎ A.dir e) ⋏ (B.maux e y ⋎ B.dir e) ≼ y := by
    rw [lMε, lMε', meet_point_lines hy.1 hε hy.1 hε' hy.1 hlyne
      (rle_meet _ _ _ (rle_join_left _ _) (rle_join_left _ _))]
    exact rle_refl _
  have hX : (A.maux e y ⋎ A.dir x) ⋏ (B.maux e y ⋎ B.dir x) ≼ A.o ⋎ A.u :=
    rle_trans _ _ _ hD (join_rle _ _ _ (rle_trans _ _ _ hA (rle_join_right _ _))
      (rle_trans _ _ _ hB hy.2.1))
  /- It is an atom z, and both products equal z. -/
  obtain ⟨z, hz, hzm⟩ :=
    atom_le (sides_meet A.hP hν hM' hν' hM'ν' (fun h ↦ hab2 h.symm) h1 h2)
  have hzl : z ≼ A.o ⋎ A.u := rle_trans _ _ _ hzm hX
  have hL1 : A.maux e y ⋎ A.dir x ≠ A.o ⋎ A.u := by
    intro h; apply hMl; rw [← h]; exact rle_join_left _ _
  have hL2 : B.maux e y ⋎ B.dir x ≠ A.o ⋎ A.u := by
    intro h; apply hM'l; show B.maux e y ≼ A.o ⋎ A.u; rw [← h]; exact rle_join_left _ _
  show (A.maux e y ⋎ A.dir x) ⋏ (A.o ⋎ A.u) = (B.maux e y ⋎ B.dir x) ⋏ (A.o ⋎ A.u)
  rw [meet_point_lines hM hν A.ho A.hu hz hL1
      (rle_meet _ _ _ (rle_trans _ _ _ hzm (meet_rle_left _ _)) hzl),
    meet_point_lines hM' hν' A.ho A.hu hz hL2
      (rle_meet _ _ _ (rle_trans _ _ _ hzm (meet_rle_right _ _)) hzl)]

/-- **To another plane**, for the product: project from a point (`frame_proj`), then
apply `mul_same_P`. -/
theorem mul_other_plane [AC α] [ThirdAtom α] [DimThree α] (B : Frame α)
    (ho : B.o = A.o) (hu : B.u = A.u) (hBP : ¬ B.P ≼ A.o ⋎ A.u ⋎ A.P) {e x y : α}
    (he : A.IsScalar e) (heo : e ≠ A.o) (hx : A.IsScalar x) (hy : A.IsScalar y) :
    A.mul e x y = B.mul e x y := by
  have hPl' : ¬ B.P ≼ A.o ⋎ A.u := fun h ↦ hBP (rle_trans _ _ _ h (rle_join_left _ _))
  obtain ⟨O, w', hw', hwl', hPm', hPv', hO, hπ'O, pat, pfix, pP, rC⟩ :=
    A.frame_proj B hBP hPl'
  let C := A.new w' B.P hw' B.hP hwl' hPl' hPm' hPv'
  have hlπ : A.o ⋎ A.u ≼ A.o ⋎ A.u ⋎ A.P := rle_join_left _ _
  have hoπ : A.o ≼ A.o ⋎ A.u ⋎ A.P := rle_trans _ _ _ (rle_join_left A.o A.u) hlπ
  have hPπ : A.P ≼ A.o ⋎ A.u ⋎ A.P := rle_join_right _ _
  have po := pfix A.o (rle_join_left _ _)
  have hM := A.maux_atom he heo hy
  have hMπ : A.maux e y ≼ A.o ⋎ A.u ⋎ A.P :=
    rle_trans _ _ _ (meet_rle_right _ _) (join_rle _ _ _ hoπ hPπ)
  have hε := (A.dir_facts he).1
  have hεπ : A.dir e ≼ A.o ⋎ A.u ⋎ A.P :=
    rle_trans _ _ _ (meet_rle_left _ _) (join_rle _ _ _ (rle_trans _ _ _ he.2.1 hlπ) hPπ)
  /- The projection sends the auxiliary point of A to that of C. -/
  have hMC : proj O (A.o ⋎ A.u ⋎ B.P) (A.maux e y) = C.maux e y := by
    have hyπ : y ≼ A.o ⋎ A.u ⋎ A.P := rle_trans _ _ _ hy.2.1 hlπ
    have h1 := proj_line hy.1 hε hO hπ'O (pat _ hy.1 hyπ) (pat _ hε hεπ)
      (show A.maux e y ≼ y ⋎ A.dir e from meet_rle_left _ _)
    rw [pfix y hy.2.1, rC e he] at h1
    have h2 := proj_line A.ho A.hP hO hπ'O (pat _ A.ho hoπ) (pat _ A.hP hPπ)
      (show A.maux e y ≼ A.o ⋎ A.P from meet_rle_right _ _)
    rw [po, pP] at h2
    exact atom_le_atom (C.maux_atom he heo hy) (pat _ hM hMπ) (rle_meet _ _ _ h1 h2)
  /- The product stays in place. -/
  have hAC : A.mul e x y = C.mul e x y := by
    have hs := A.mul_scalar he heo hx hy
    obtain ⟨hν, _, _, _, _⟩ := A.dir_facts hx
    have hνπ : A.dir x ≼ A.o ⋎ A.u ⋎ A.P :=
      rle_trans _ _ _ (meet_rle_left _ _) (join_rle _ _ _ (rle_trans _ _ _ hx.2.1 hlπ) hPπ)
    have h' := proj_line hM hν hO hπ'O (pat _ hM hMπ) (pat _ hν hνπ)
      (show A.mul e x y ≼ A.maux e y ⋎ A.dir x from meet_rle_left _ _)
    rw [pfix _ hs.2.1, hMC, rC x hx] at h'
    exact atom_le_atom (C.mul_scalar he heo hx hy).1 hs.1 (rle_meet _ _ _ h' hs.2.1)
  rw [hAC]
  exact C.mul_same_P B ho hu rfl he heo hx hy

/-- **The product does not depend on the frame**, only on o, u and the unit e. -/
theorem mul_indep [AC α] [ThirdAtom α] [DimThree α] (B : Frame α)
    (ho : B.o = A.o) (hu : B.u = A.u) {e x y : α} (he : A.IsScalar e) (heo : e ≠ A.o)
    (hx : A.IsScalar x) (hy : A.IsScalar y) : A.mul e x y = B.mul e x y :=
  A.indep_general (fun S ↦ S.mul e x y)
    (fun S T hSo hSu hTo hTu hout ↦ S.mul_other_plane T (hTo.trans hSo.symm)
      (hTu.trans hSu.symm) hout (scalar_over hSo hSu he) (by rw [hSo]; exact heo)
      (scalar_over hSo hSu hx) (scalar_over hSo hSu hy))
    B ho hu

/-! ### Associativity of the product -/

/-- **Multiplication is associative: (x · y) · z = x · (y · z).**

Proof, as for `sum_assoc`: compute (x · y) · z and y · z in the frame A′ with auxiliary
point M_y = maux e y (allowed by `mul_indep`). In A′
* the direction of y ⋎ M_y is ε (the direction of eP);
* the direction of (x · y) ⋎ M_y is the direction of xP;
* the auxiliary point K of z is the auxiliary point of y · z in A.
So both sides become (K ⋎ dir x) ⋏ ℓ. For y = 0 both sides are 0. -/
theorem mul_assoc' [AC α] [ThirdAtom α] [DimThree α] {e x y z : α}
    (he : A.IsScalar e) (heo : e ≠ A.o)
    (hx : A.IsScalar x) (hy : A.IsScalar y) (hz : A.IsScalar z) :
    A.mul e (A.mul e x y) z = A.mul e x (A.mul e y z) := by
  rcases Classical.em (y = A.o) with hyo | hyo
  · -- Both sides are 0.
    rw [hyo, A.mul_zero_right he heo hx, A.mul_zero_left he heo hz,
      A.mul_zero_right he heo hx]
  obtain ⟨hε, _, hεl, _, _⟩ := A.dir_facts he
  obtain ⟨hν, _, _, _, _⟩ := A.dir_facts hx
  obtain ⟨hM, hMl, hML⟩ := A.maux_facts he heo hy hyo
  /- The frame A′ with auxiliary point M_y. -/
  have hMv : A.maux e y ≼ A.o ⋎ A.u ⋎ A.w :=
    rle_trans _ _ _ (meet_rle_right _ _) (join_rle _ _ _
      (rle_trans _ _ _ (rle_join_left A.o A.u) (rle_join_left _ _)) A.hPv)
  let A' := A.withP (A.maux e y) hM hMl hML hMv
  have hs1 := A.mul_scalar he heo hx hy
  have hs := A'.mul_scalar he heo hy hz
  /- (1) In A′ the direction of y ⋎ M_y is ε. -/
  have hMy : A.maux e y ≠ y := by intro h; apply hMl; rw [h]; exact hy.2.1
  have h1 : A'.dir y = A.dir e := by
    have hε1 : A.dir e ≼ y ⋎ A.maux e y := by
      have h' := exchange hM hy.1 hε hMy (meet_rle_left _ _)
      rw [join_comm' (A.maux e y) y] at h'; exact h'
    exact (atom_le_atom (A'.dir_facts hy).1 hε
      (rle_meet _ _ _ hε1 (meet_rle_right _ _))).symm
  /- (2) In A′ the direction of (x · y) ⋎ M_y is that of xP. -/
  have h2 : A'.dir (A.mul e x y) = A.dir x := by
    have hs1M : A.mul e x y ≠ A.maux e y := by
      intro h; apply hMl; rw [← h]; exact hs1.2.1
    have hν1 : A.dir x ≼ A.mul e x y ⋎ A.maux e y :=
      exchange hs1.1 hM hν hs1M (meet_rle_left _ _)
    exact (atom_le_atom (A'.dir_facts hs1).1 hν
      (rle_meet _ _ _ hν1 (meet_rle_right _ _))).symm
  /- (3) The auxiliary point of z in A′ is the auxiliary point of y · z in A. -/
  have h3 : A'.maux e z = A.maux e (A'.mul e y z) := by
    have hK := A'.maux_atom he heo hz
    -- y · z lies on K ⋎ ε ...
    have hsK : A'.mul e y z ≼ A.dir e ⋎ A'.maux e z := by
      have h' : A'.mul e y z ≼ A'.maux e z ⋎ A'.dir y := meet_rle_left _ _
      rw [h1, join_comm' (A'.maux e z) (A.dir e)] at h'; exact h'
    have hsε : A'.mul e y z ≠ A.dir e := by
      intro h; apply hεl; rw [← h]; exact hs.2.1
    -- ... so K lies on (y · z) ⋎ ε, and on o ⋎ P.
    have hK1 : A'.maux e z ≼ A'.mul e y z ⋎ A.dir e := exchange hs.1 hε hK hsε hsK
    have hK2 : A'.maux e z ≼ A.o ⋎ A.P := rle_trans _ _ _
      (show A'.maux e z ≼ A.o ⋎ A.maux e y from meet_rle_right _ _)
      (join_rle _ _ _ (rle_join_left _ _)
        (show A.maux e y ≼ A.o ⋎ A.P from meet_rle_right _ _))
    exact atom_le_atom (A.maux_atom he heo hs) hK (rle_meet _ _ _ hK1 hK2)
  /- Compute both products in A′. -/
  have e1 : A.mul e (A.mul e x y) z = A'.mul e (A.mul e x y) z :=
    A.mul_indep A' rfl rfl he heo hs1 hz
  have e2 : A.mul e y z = A'.mul e y z := A.mul_indep A' rfl rfl he heo hy hz
  rw [e1, e2]
  show (A'.maux e z ⋎ A'.dir (A.mul e x y)) ⋏ (A.o ⋎ A.u) =
    (A.maux e (A'.mul e y z) ⋎ A.dir x) ⋏ (A.o ⋎ A.u)
  rw [h2, h3]

/-! ### Inverses -/

/-- Auxiliary point for the inverse of x: the line through e in the direction of xP,
meet o ⋎ P. -/
def tmaux (e x : α) : α := (e ⋎ A.dir x) ⋏ (A.o ⋎ A.P)

/-- **The inverse** x⁻¹ (unit e): the line through `tmaux e x` parallel to eP, meet ℓ.
Then `tmaux e x` is exactly the auxiliary point of x⁻¹, and the line of the product
construction passes through e. -/
def inv (e x : α) : α := (A.tmaux e x ⋎ A.dir e) ⋏ (A.o ⋎ A.u)

/-- The auxiliary point for x⁻¹ lies off ℓ and off the line at infinity (for x ≠ 0). -/
theorem tmaux_facts [AC α] {e x : α} (he : A.IsScalar e) (heo : e ≠ A.o)
    (hx : A.IsScalar x) (hxo : x ≠ A.o) :
    IsLatAtom (A.tmaux e x) ∧ ¬ A.tmaux e x ≼ A.o ⋎ A.u ∧ ¬ A.tmaux e x ≼ A.u ⋎ A.w := by
  obtain ⟨hν, _, hνl, _, _⟩ := A.dir_facts hx
  have hνe : A.dir x ≠ e := by intro h; apply hνl; rw [h]; exact he.2.1
  -- ν is not on o ⋎ P (otherwise ν = ω, so x = 0).
  have hνoP : ¬ A.dir x ≼ A.o ⋎ A.P := fun h ↦
    A.dir_ne hx hxo (A.of_oP_L hν h (meet_rle_right _ _)).symm
  have hL : e ⋎ A.dir x ≠ A.o ⋎ A.P := by
    intro h; apply hνoP; rw [← h]; exact rle_join_right _ _
  -- The two lines lie in one plane, so they meet.
  have leo : e ⋎ A.o = A.o ⋎ A.u :=
    line_unique he.1 A.ho A.ho A.hu heo he.2.1 (rle_join_left _ _)
  have hνv : A.dir x ≼ e ⋎ (A.o ⋎ A.P) := rle_trans _ _ _ (meet_rle_left _ _)
    (join_rle _ _ _
      (rle_trans _ _ _ hx.2.1 (by
        rw [← leo]
        exact join_rle _ _ _ (rle_join_left _ _)
          (rle_trans _ _ _ (rle_join_left A.o A.P) (rle_join_right _ _))))
      (rle_trans _ _ _ (rle_join_right A.o A.P) (rle_join_right _ _)))
  have h0 : A.tmaux e x ≠ 𝟎 := by
    rw [tmaux, ← join_comm' (A.dir x) e]; exact intersection hν he.1 hνe hνv
  have hat := meet_point_atom he.1 hν A.ho A.hP hL h0
  have hT1 : A.tmaux e x ≼ e ⋎ A.dir x := meet_rle_left _ _
  have hT2 : A.tmaux e x ≼ A.o ⋎ A.P := meet_rle_right _ _
  refine ⟨hat, ?_, ?_⟩
  · -- On ℓ it would be o; then ν would lie on o ⋎ e = ℓ.
    intro h
    have e1 := A.of_oP_ℓ hat hT2 h
    have ho' : A.o ≼ e ⋎ A.dir x := by rw [← e1]; exact hT1
    apply hνl
    exact rle_trans _ _ _ (exchange A.ho he.1 hν (fun h' ↦ heo h'.symm) ho')
      (join_rle _ _ _ (rle_join_left _ _) he.2.1)
  · -- On the line at infinity it would be ω; then e would lie on ω ⋎ ν, so e = u.
    intro h
    have e1 := A.of_oP_L hat hT2 h
    have hω' : A.dir A.o ≼ A.dir x ⋎ e := by
      rw [← e1, join_comm' (A.dir x) e]; exact hT1
    have he' := exchange (A.dir_facts A.o_scalar).1 hν he.1 (A.dir_ne hx hxo) hω'
    exact he.2.2 (A.of_ℓ_L he.1 he.2.1
      (rle_trans _ _ _ he' (join_rle _ _ _ (meet_rle_right _ _) (meet_rle_right _ _))))

/-- **x⁻¹ is a scalar** (for x ≠ 0). -/
theorem inv_scalar [AC α] {e x : α} (he : A.IsScalar e) (heo : e ≠ A.o)
    (hx : A.IsScalar x) (hxo : x ≠ A.o) : A.IsScalar (A.inv e x) := by
  obtain ⟨hT, hTl, hTL⟩ := A.tmaux_facts he heo hx hxo
  have hTv : A.tmaux e x ≼ A.o ⋎ A.u ⋎ A.w := rle_trans _ _ _ (meet_rle_right _ _)
    (join_rle _ _ _ (rle_trans _ _ _ (rle_join_left A.o A.u) (rle_join_left _ _)) A.hPv)
  exact A.meet_scalar hT hTl hTL hTv he

/-- **x · x⁻¹ = 1.** The auxiliary point of x⁻¹ is `tmaux e x`, and the line through it in
the direction of xP passes through e. -/
theorem mul_inv_right [AC α] {e x : α} (he : A.IsScalar e) (heo : e ≠ A.o)
    (hx : A.IsScalar x) (hxo : x ≠ A.o) : A.mul e x (A.inv e x) = e := by
  obtain ⟨hT, _, hTL⟩ := A.tmaux_facts he heo hx hxo
  obtain ⟨hε, _, hεl, _, _⟩ := A.dir_facts he
  obtain ⟨hν, _, _, _, _⟩ := A.dir_facts hx
  have hy := A.inv_scalar he heo hx hxo
  -- The auxiliary point of x⁻¹ is `tmaux e x`.
  have hyε : A.inv e x ≠ A.dir e := by intro h; apply hεl; rw [← h]; exact hy.2.1
  have hT1 : A.tmaux e x ≼ A.inv e x ⋎ A.dir e := exchange hy.1 hε hT hyε
    (by rw [join_comm' (A.dir e) (A.tmaux e x)]; exact meet_rle_left _ _)
  have hTM : A.tmaux e x = A.maux e (A.inv e x) :=
    atom_le_atom (A.maux_atom he heo hy) hT (rle_meet _ _ _ hT1 (meet_rle_right _ _))
  -- e lies on the line through the auxiliary point in the direction of xP.
  have hTν : A.tmaux e x ≠ A.dir x := by
    intro h; apply hTL; rw [h]; exact meet_rle_right _ _
  have he1 : e ≼ A.maux e (A.inv e x) ⋎ A.dir x := by
    rw [← hTM]
    exact exchange hT hν he.1 hTν
      (by rw [join_comm' (A.dir x) e]; exact meet_rle_left _ _)
  exact (atom_le_atom (A.mul_scalar he heo hx hy).1 he.1 (rle_meet _ _ _ he1 he.2.1)).symm

/-! ### The right distributive law -/

/-- For z ≠ 0 and y ≠ 1, z · y ≠ z: a proper dilation moves every point except o. -/
theorem mul_fixed [AC α] {e z y : α} (he : A.IsScalar e) (heo : e ≠ A.o)
    (hz : A.IsScalar z) (hzo : z ≠ A.o) (hy : A.IsScalar y) (hye : y ≠ e) :
    A.mul e z y ≠ z := by
  intro h
  rcases Classical.em (y = A.o) with hyo | hyo
  · apply hzo; rw [← h, hyo, A.mul_zero_right he heo hz]
  obtain ⟨hM, _, _⟩ := A.maux_facts he heo hy hyo
  obtain ⟨hν, _, _, _, hνz⟩ := A.dir_facts hz
  -- z lies on ν ⋎ M, so M lies on z ⋎ ν ≤ z ⋎ P.
  have hz1 : A.mul e z y ≼ A.dir z ⋎ A.maux e y := rle_trans _ _ _ (meet_rle_left _ _)
    (join_rle _ _ _ (rle_join_right _ _) (rle_join_left _ _))
  rw [h] at hz1
  have hM1 : A.maux e y ≼ z ⋎ A.dir z :=
    exchange hz.1 hν hM (fun h' ↦ hνz h'.symm) hz1
  have hM2 : A.maux e y ≼ z ⋎ A.P :=
    rle_trans _ _ _ hM1 (join_rle _ _ _ (rle_join_left _ _) (meet_rle_left _ _))
  -- M also lies on o ⋎ P, so M = P, and then y = e.
  have hne : z ⋎ A.P ≠ A.o ⋎ A.P := by
    intro h'; apply hzo
    exact A.of_oP_ℓ hz.1 (by rw [← h']; exact rle_join_left _ _) hz.2.1
  have heq := meet_point_lines hz.1 A.hP A.ho A.hP A.hP hne
    (rle_meet _ _ _ (rle_join_right _ _) (rle_join_right _ _))
  have hm : A.maux e y ≼ (z ⋎ A.P) ⋏ (A.o ⋎ A.P) :=
    rle_meet _ _ _ hM2 (meet_rle_right _ _)
  rw [heq] at hm
  exact A.maux_ne_P he hy hye (atom_le_atom A.hP hM hm)

/-- **Core of the right distributive law.** A dilation with centre o sends P to M (on
o ⋎ P), H (on P ⋎ u) to G (on o ⋎ H and M ⋎ u), and the scalar z to z′ (on the line
through M parallel to zP). Then H ⋎ z and G ⋎ z′ are parallel: they meet on the line at
infinity.

Proof: Desargues for the triangles (H, z, P) and (G, z′, M), perspective from o. Two
pairs of corresponding sides meet on the line at infinity: in u and in the direction
of zP. -/
theorem dil_core [AC α] [ThirdAtom α] [DimThree α] {M H G z z' : α}
    (hM : IsLatAtom M) (hMoP : M ≼ A.o ⋎ A.P) (hMP : M ≠ A.P) (hMl : ¬ M ≼ A.o ⋎ A.u)
    (hH : IsLatAtom H) (hHm : H ≼ A.P ⋎ A.u) (hHl : ¬ H ≼ A.o ⋎ A.u) (hHP : H ≠ A.P)
    (hG : IsLatAtom G) (hGo : G ≼ A.o ⋎ H) (hGm : G ≼ M ⋎ A.u)
    (hz : A.IsScalar z) (hzo : z ≠ A.o) (hz' : A.IsScalar z') (hzz : z ≠ z')
    (hz'M : z' ≼ M ⋎ A.dir z) :
    (H ⋎ z) ⋏ (G ⋎ z') ≼ A.u ⋎ A.w ∧ (H ⋎ z) ⋏ (G ⋎ z') ≠ 𝟎 := by
  obtain ⟨hν, _, _, _, _⟩ := A.dir_facts hz
  have hul : A.u ≼ A.o ⋎ A.u := rle_join_right _ _
  have hol : A.o ≼ A.o ⋎ A.u := rle_join_left _ _
  /- Facts about the lines o ⋎ P, P ⋎ u and M ⋎ u. -/
  have hne0 : A.o ⋎ A.P ≠ A.P ⋎ A.u := by
    intro h; apply A.hou
    exact A.of_cQ_ℓ A.hu hul A.hP A.hPl A.ho
      (by rw [join_comm' A.u A.P, ← h]; exact rle_join_left _ _) hol
  have heq0 := meet_point_lines A.ho A.hP A.hP A.hu A.hP hne0
    (rle_meet _ _ _ (rle_join_right _ _) (rle_join_left _ _))
  -- M is not on P ⋎ u (otherwise M = P).
  have hMm : ¬ M ≼ A.P ⋎ A.u := by
    intro h; apply hMP
    have hm := rle_meet _ _ _ hMoP h
    rw [heq0] at hm
    exact atom_le_atom A.hP hM hm
  have hMuPu : M ⋎ A.u ≠ A.P ⋎ A.u := by
    intro h; apply hMm; rw [← h]; exact rle_join_left _ _
  /- G is not on ℓ and differs from M and H. -/
  have hGl : ¬ G ≼ A.o ⋎ A.u := by
    intro h; apply A.hou
    have g1 := A.of_cQ_ℓ A.hu hul hM hMl hG (by rw [join_comm' A.u M]; exact hGm) h
    have g2 := A.of_cQ_ℓ A.ho hol hH hHl hG hGo h
    rw [← g1, g2]
  have hGM : G ≠ M := by
    intro h
    -- o ⋎ H and o ⋎ P are different lines through o.
    have hoHP : A.o ⋎ H ≠ A.o ⋎ A.P := by
      intro h'; apply hHP
      have hm : H ≼ (A.o ⋎ A.P) ⋏ (A.P ⋎ A.u) :=
        rle_meet _ _ _ (by rw [← h']; exact rle_join_right _ _) hHm
      rw [heq0] at hm
      exact atom_le_atom A.hP hH hm
    have heq := meet_point_lines A.ho hH A.ho A.hP A.ho hoHP
      (rle_meet _ _ _ (rle_join_left _ _) (rle_join_left _ _))
    have hm : M ≼ (A.o ⋎ H) ⋏ (A.o ⋎ A.P) := rle_meet _ _ _ (by rw [← h]; exact hGo) hMoP
    rw [heq] at hm
    apply hMl; rw [atom_le_atom A.ho hM hm]; exact hol
  have hHG : H ≠ G := by
    intro h
    have heq := meet_point_lines hM A.hu A.hP A.hu A.hu hMuPu
      (rle_meet _ _ _ (rle_join_right _ _) (rle_join_right _ _))
    have hm : H ≼ (M ⋎ A.u) ⋏ (A.P ⋎ A.u) := rle_meet _ _ _ (by rw [h]; exact hGm) hHm
    rw [heq] at hm
    apply hHl; rw [atom_le_atom A.hu hH hm]; exact hul
  have hHz : H ≠ z := by intro h; apply hHl; rw [h]; exact hz.2.1
  have hGz' : G ≠ z' := by intro h; apply hGl; rw [h]; exact hz'.2.1
  have hz'Mne : z' ≠ M := by intro h; apply hMl; rw [← h]; exact hz'.2.1
  /- (H, z, P) and (G, z′, M) are proper triangles. -/
  have ha3 : ¬ A.P ≼ H ⋎ z := by
    intro h
    -- Then z would lie on P ⋎ H = P ⋎ u, so z = u.
    have h' := exchange A.hP hH hz.1 (fun h'' ↦ hHP h''.symm) h
    apply hz.2.2
    exact A.of_cQ_ℓ A.hu hul A.hP A.hPl hz.1
      (rle_trans _ _ _ h' (join_rle _ _ _ (rle_join_right _ _) (rle_trans _ _ _ hHm
        (join_rle _ _ _ (rle_join_right _ _) (rle_join_left _ _))))) hz.2.1
  have hb3 : ¬ M ≼ G ⋎ z' := by
    intro h
    -- Then z′ would lie on M ⋎ G = M ⋎ u, so z′ = u.
    have h' := exchange hM hG hz'.1 (fun h'' ↦ hGM h''.symm) h
    apply hz'.2.2
    exact A.of_cQ_ℓ A.hu hul hM hMl hz'.1
      (rle_trans _ _ _ h' (join_rle _ _ _ (rle_join_right _ _) (rle_trans _ _ _ hGm
        (join_rle _ _ _ (rle_join_right _ _) (rle_join_left _ _))))) hz'.2.1
  /- Perspective from o. -/
  have loz : A.o ⋎ z = A.o ⋎ A.u :=
    line_unique A.ho hz.1 A.ho A.hu (fun h ↦ hzo h.symm) hol hz.2.1
  have h2 : z' ≼ A.o ⋎ z := by rw [loz]; exact hz'.2.1
  /- The sides are different. -/
  have hz12 : H ⋎ z ≠ G ⋎ z' := by
    intro h
    have l1 := line_unique hz.1 hz'.1 hH hz.1 hzz (rle_join_right _ _)
      (by rw [h]; exact rle_join_right _ _)
    have l2 := line_unique hz.1 hz'.1 A.ho A.hu hzz hz.2.1 hz'.2.1
    apply hHl; rw [← l2, l1]; exact rle_join_left _ _
  have lHP : H ⋎ A.P = A.P ⋎ A.u := line_unique hH A.hP A.hP A.hu hHP hHm (rle_join_left _ _)
  have lGM : G ⋎ M = M ⋎ A.u := line_unique hG hM hM A.hu hGM hGm (rle_join_left _ _)
  have hz13 : H ⋎ A.P ≠ G ⋎ M := by
    rw [lHP, lGM]; exact fun h ↦ hMuPu h.symm
  have hz23 : z ⋎ A.P ≠ z' ⋎ M := by
    intro h; apply hzz
    exact (A.of_zP_ℓ hz hz'.1 (by rw [h]; exact rle_join_left _ _) hz'.2.1).symm
  /- Desargues. -/
  have hD := desargues A.ho hH hz.1 A.hP hG hz'.1 hM hHz ha3 hGz' hb3 hHG hzz
    (fun h ↦ hMP h.symm) hGo h2 hMoP hz12 hz13 hz23
  -- The two known intersection points: the direction of zP, and u.
  have hνz' : A.dir z ≼ z' ⋎ M := exchange hz'.1 hM hν hz'Mne hz'M
  have hA : (z ⋎ A.P) ⋏ (z' ⋎ M) ≼ A.u ⋎ A.w := by
    rw [meet_point_lines hz.1 A.hP hz'.1 hM hν hz23
      (rle_meet _ _ _ (show A.dir z ≼ z ⋎ A.P from meet_rle_left _ _) hνz')]
    exact meet_rle_right _ _
  have hB : (H ⋎ A.P) ⋏ (G ⋎ M) ≼ A.u ⋎ A.w := by
    rw [lHP, lGM, meet_point_lines A.hP A.hu hM A.hu A.hu (fun h ↦ hMuPu h.symm)
      (rle_meet _ _ _ (rle_join_right _ _) (rle_join_right _ _))]
    exact rle_join_left _ _
  exact ⟨rle_trans _ _ _ hD (join_rle _ _ _ hA hB),
    sides_meet A.ho hz.1 hG hz'.1 hGz' (fun h ↦ hzz h.symm) hGo h2⟩

/-- **The right distributive law: (a + b) · y = a·y + b·y.**

Compute a·y + b·y in the frame A′ with auxiliary point M = maux e y (allowed by
`sum_indep`). Let G = (o ⋎ aux b) ⋏ (M ⋎ u), the image of aux b under the dilation.
* First Desargues (`dil_core` with z = b): G is the auxiliary point of b·y in A′.
* Second Desargues (`dil_core` with z = a + b): (a + b)·y lies on G ⋎ dir a, which is
  exactly the line defining a·y + b·y in A′.
The cases with 0 and 1 are treated separately. -/
theorem distrib_right [AC α] [ThirdAtom α] [DimThree α] {e a b y : α}
    (he : A.IsScalar e) (heo : e ≠ A.o) (ha : A.IsScalar a) (hb : A.IsScalar b)
    (hy : A.IsScalar y) :
    A.mul e (A.sum a b) y = A.sum (A.mul e a y) (A.mul e b y) := by
  /- The cases with 0 and 1. -/
  rcases Classical.em (y = A.o) with hyo | hyo
  · rw [hyo, A.mul_zero_right he heo (A.sum_scalar ha hb), A.mul_zero_right he heo ha,
      A.mul_zero_right he heo hb, A.sum_zero_right A.o_scalar]
  rcases Classical.em (y = e) with hye | hye
  · rw [hye, A.mul_one_right he heo (A.sum_scalar ha hb), A.mul_one_right he heo ha,
      A.mul_one_right he heo hb]
  rcases Classical.em (b = A.o) with hbo | hbo
  · rw [hbo, A.sum_zero_right ha, A.mul_zero_left he heo hy,
      A.sum_zero_right (A.mul_scalar he heo ha hy)]
  rcases Classical.em (a = A.o) with hao | hao
  · rw [hao, A.sum_zero_left hb, A.mul_zero_left he heo hy,
      A.sum_zero_left (A.mul_scalar he heo hb hy)]
  /- The frame A′ with auxiliary point M = maux e y. -/
  obtain ⟨hM, hMl, hML⟩ := A.maux_facts he heo hy hyo
  have hMoP : A.maux e y ≼ A.o ⋎ A.P := meet_rle_right _ _
  have hMP : A.maux e y ≠ A.P := A.maux_ne_P he hy hye
  have hMv : A.maux e y ≼ A.o ⋎ A.u ⋎ A.w :=
    rle_trans _ _ _ hMoP (join_rle _ _ _
      (rle_trans _ _ _ (rle_join_left A.o A.u) (rle_join_left _ _)) A.hPv)
  let A' := A.withP (A.maux e y) hM hMl hML hMv
  have hay := A.mul_scalar he heo ha hy
  have hby := A.mul_scalar he heo hb hy
  have hs := A.sum_scalar ha hb
  have hsy := A.mul_scalar he heo hs hy
  obtain ⟨hω, _, hωl, _, _⟩ := A.dir_facts A.o_scalar
  obtain ⟨hν, _, _, _, _⟩ := A.dir_facts ha
  obtain ⟨hH, hHl, _⟩ := A.aux_facts hb
  have hHm : A.aux b ≼ A.P ⋎ A.u := meet_rle_right _ _
  have hHP : A.aux b ≠ A.P := A.aux_ne_P hb hbo
  have hMo : A.maux e y ≠ A.o := by intro h; apply hMl; rw [h]; exact rle_join_left _ _
  have loM : A.o ⋎ A.maux e y = A.o ⋎ A.P :=
    line_unique A.ho hM A.ho A.hP (fun h ↦ hMo h.symm) (rle_join_left _ _) hMoP
  /- (F1) In A′ the direction of (a·y) ⋎ M is that of aP. -/
  have hF1 : A'.dir (A.mul e a y) = A.dir a := by
    have hayM : A.mul e a y ≠ A.maux e y := by
      intro h; apply hMl; rw [← h]; exact hay.2.1
    have hν1 : A.dir a ≼ A.mul e a y ⋎ A.maux e y :=
      exchange hay.1 hM hν hayM (meet_rle_left _ _)
    exact (atom_le_atom (A'.dir_facts hay).1 hν
      (rle_meet _ _ _ hν1 (meet_rle_right _ _))).symm
  /- (F2) In A′ the direction of o ⋎ M is ω. -/
  have hF2 : A'.dir A'.o = A.dir A.o := by
    have hω1 : A.dir A.o ≼ A.o ⋎ A.maux e y := by rw [loM]; exact meet_rle_left _ _
    exact (atom_le_atom (A'.dir_facts A'.o_scalar).1 hω
      (rle_meet _ _ _ hω1 (meet_rle_right _ _))).symm
  /- The point G = (o ⋎ aux b) ⋏ (M ⋎ u). -/
  have hne1 : A.o ⋎ A.aux b ≠ A.maux e y ⋎ A.u := by
    intro h
    apply A.hou
    exact A.of_cQ_ℓ A.hu (rle_join_right _ _) hM hMl A.ho
      (by rw [join_comm' A.u (A.maux e y), ← h]; exact rle_join_left _ _) (rle_join_left _ _)
  have hHv : A.aux b ≼ A.o ⋎ (A.maux e y ⋎ A.u) := rle_trans _ _ _ hHm
    (join_rle _ _ _
      (rle_trans _ _ _ (show A.P ≼ A.o ⋎ A.maux e y by rw [loM]; exact rle_join_right _ _)
        (join_rle _ _ _ (rle_join_left _ _)
          (rle_trans _ _ _ (rle_join_left _ _) (rle_join_right _ _))))
      (rle_trans _ _ _ (rle_join_right _ _) (rle_join_right _ _)))
  have hHo : A.aux b ≠ A.o := by intro h; apply hHl; rw [h]; exact rle_join_left _ _
  have h0 : (A.o ⋎ A.aux b) ⋏ (A.maux e y ⋎ A.u) ≠ 𝟎 := by
    have h' := intersection hH A.ho hHo hHv
    rw [join_comm' (A.aux b) A.o] at h'; exact h'
  obtain ⟨G, hGdef⟩ : ∃ G, G = (A.o ⋎ A.aux b) ⋏ (A.maux e y ⋎ A.u) := ⟨_, rfl⟩
  have hG : IsLatAtom G := by rw [hGdef]; exact meet_point_atom A.ho hH hM A.hu hne1 h0
  have hGo : G ≼ A.o ⋎ A.aux b := by rw [hGdef]; exact meet_rle_left _ _
  have hGm : G ≼ A.maux e y ⋎ A.u := by rw [hGdef]; exact meet_rle_right _ _
  /- (F3) First Desargues: G is the auxiliary point of b·y in A′. -/
  have hbby : b ≠ A.mul e b y := fun h ↦ A.mul_fixed he heo hb hbo hy hye h.symm
  obtain ⟨hX1, hX0⟩ := A.dil_core hM hMoP hMP hMl hH hHm hHl hHP hG hGo hGm hb hbo hby hbby
    (show A.mul e b y ≼ A.maux e y ⋎ A.dir b from meet_rle_left _ _)
  obtain ⟨t, ht, htm⟩ := atom_le hX0
  -- t lies on aux b ⋎ b = b ⋎ ω and on the line at infinity, so t = ω.
  have hHb : A.aux b ≠ b := by intro h; apply hHl; rw [h]; exact hb.2.1
  have lHb : A.aux b ⋎ b = b ⋎ A.dir A.o :=
    line_unique hH hb.1 hb.1 hω hHb (meet_rle_left _ _) (rle_join_left _ _)
  have hbL : b ⋎ A.dir A.o ≠ A.u ⋎ A.w := by
    intro h; apply hb.2.2
    exact A.of_ℓ_L hb.1 hb.2.1 (by rw [← h]; exact rle_join_left _ _)
  have hωmeet := meet_point_lines hb.1 hω A.hu A.hw hω hbL
    (rle_meet _ _ _ (rle_join_right _ _) (meet_rle_right _ _))
  have htω : t = A.dir A.o := by
    have h' : t ≼ (b ⋎ A.dir A.o) ⋏ (A.u ⋎ A.w) :=
      rle_meet _ _ _ (by rw [← lHb]; exact rle_trans _ _ _ htm (meet_rle_left _ _))
        (rle_trans _ _ _ htm hX1)
    rw [hωmeet] at h'
    exact atom_le_atom hω ht h'
  have hω2 : A.dir A.o ≼ G ⋎ A.mul e b y := by
    rw [← htω]; exact rle_trans _ _ _ htm (meet_rle_right _ _)
  have hωby : A.dir A.o ≠ A.mul e b y := by
    intro h; apply hωl; rw [h]; exact hby.2.1
  have hG2 : G ≼ A.mul e b y ⋎ A.dir A.o := by
    have h' := exchange hω hby.1 hG hωby (by rw [join_comm' (A.mul e b y) G]; exact hω2)
    rw [join_comm' (A.dir A.o) (A.mul e b y)] at h'; exact h'
  have hGH : G = A'.aux (A.mul e b y) := by
    have hle : G ≼ (A.mul e b y ⋎ A'.dir A'.o) ⋏ (A'.P ⋎ A'.u) := by
      rw [hF2]; exact rle_meet _ _ _ hG2 hGm
    exact atom_le_atom (A'.aux_facts hby).1 hG hle
  /- (F4) (a + b)·y lies on G ⋎ dir a. -/
  have hsy1 : A.mul e (A.sum a b) y ≼ G ⋎ A.dir a := by
    have hsH : A.sum a b ≼ A.aux b ⋎ A.dir a := meet_rle_left _ _
    have hsHne : A.sum a b ≠ A.aux b := by intro h; apply hHl; rw [← h]; exact hs.2.1
    have hνH : A.dir a ≼ A.aux b ⋎ A.sum a b := by
      have h' := exchange hs.1 hH hν hsHne hsH
      rw [join_comm' (A.sum a b) (A.aux b)] at h'; exact h'
    -- G is not on the line at infinity, so G ≠ dir a.
    have hGν : G ≠ A.dir a := by
      intro h
      have hGu : G = A.u := A'.of_Pu_L hG hGm (by rw [h]; exact meet_rle_right _ _)
      apply A.hou
      exact (A.of_cQ_ℓ A.ho (rle_join_left _ _) hH hHl A.hu
        (by rw [← hGu]; exact hGo) (rle_join_right _ _)).symm
    rcases Classical.em (A.sum a b = A.o) with hso | hso
    · -- a + b = 0: then aux b ⋎ ν_a and G ⋎ ν_a both pass through o.
      rw [hso, A.mul_zero_left he heo hy]
      have hνoH : A.dir a ≼ A.o ⋎ A.aux b := by
        have h' := hνH
        rw [hso, join_comm' (A.aux b) A.o] at h'; exact h'
      have l := line_unique hG hν A.ho hH hGν hGo hνoH
      rw [l]; exact rle_join_left _ _
    · -- Second Desargues.
      have hssy : A.sum a b ≠ A.mul e (A.sum a b) y :=
        fun h ↦ A.mul_fixed he heo hs hso hy hye h.symm
      obtain ⟨hX1', hX0'⟩ := A.dil_core hM hMoP hMP hMl hH hHm hHl hHP hG hGo hGm
        hs hso hsy hssy
        (show A.mul e (A.sum a b) y ≼ A.maux e y ⋎ A.dir (A.sum a b)
          from meet_rle_left _ _)
      obtain ⟨t', ht', htm'⟩ := atom_le hX0'
      -- t′ lies on aux b ⋎ (a + b) and on the line at infinity, so t′ = ν_a.
      have hHL : A.aux b ⋎ A.sum a b ≠ A.u ⋎ A.w := by
        intro h; apply hHl
        rw [A.of_Pu_L hH hHm (by rw [← h]; exact rle_join_left _ _)]
        exact rle_join_right _ _
      have hνmeet := meet_point_lines hH hs.1 A.hu A.hw hν hHL
        (rle_meet _ _ _ hνH (meet_rle_right _ _))
      have htν : t' = A.dir a := by
        have h' : t' ≼ (A.aux b ⋎ A.sum a b) ⋏ (A.u ⋎ A.w) :=
          rle_meet _ _ _ (rle_trans _ _ _ htm' (meet_rle_left _ _))
            (rle_trans _ _ _ htm' hX1')
        rw [hνmeet] at h'
        exact atom_le_atom hν ht' h'
      have hν2 : A.dir a ≼ G ⋎ A.mul e (A.sum a b) y := by
        rw [← htν]; exact rle_trans _ _ _ htm' (meet_rle_right _ _)
      have h' := exchange hν hG hsy.1 (fun h ↦ hGν h.symm) hν2
      rw [join_comm' (A.dir a) G] at h'; exact h'
  /- The right side is the sum in A′; (a + b)·y lies on the same line. -/
  rw [A.sum_indep A' rfl rfl hay hby]
  have hle : A.mul e (A.sum a b) y ≼ A'.sum (A.mul e a y) (A.mul e b y) := by
    show A.mul e (A.sum a b) y ≼
      (A'.aux (A.mul e b y) ⋎ A'.dir (A.mul e a y)) ⋏ (A'.o ⋎ A'.u)
    rw [← hGH, hF1]
    exact rle_meet _ _ _ hsy1 hsy.2.1
  exact atom_le_atom (A'.sum_scalar hay hby).1 hsy.1 hle

/-! ### The left distributive law -/

/-- A point of o ⋎ P on z ⋎ Q (z ≠ 0 a scalar, Q on o ⋎ P) is Q. -/
theorem of_zQ_oP [AC α] {z Q t : α} (hz : A.IsScalar z) (hzo : z ≠ A.o) (hQ : IsLatAtom Q)
    (hQoP : Q ≼ A.o ⋎ A.P) (ht : IsLatAtom t) (h1 : t ≼ z ⋎ Q) (h2 : t ≼ A.o ⋎ A.P) :
    t = Q := by
  have hne : z ⋎ Q ≠ A.o ⋎ A.P := by
    intro h; apply hzo
    exact A.of_oP_ℓ hz.1 (by rw [← h]; exact rle_join_left _ _) hz.2.1
  have heq := meet_point_lines hz.1 hQ A.ho A.hP hQ hne
    (rle_meet _ _ _ (rle_join_right _ _) hQoP)
  have h := rle_meet _ _ _ h1 h2
  rw [heq] at h
  exact atom_le_atom hQ ht h

/-- **Cancellation:** a + b = a implies b = 0, since
b = 0 + b = (−a + a) + b = −a + (a + b) = −a + a = 0. -/
theorem sum_cancel [AC α] [ThirdAtom α] [DimThree α] {a b : α}
    (ha : A.IsScalar a) (hb : A.IsScalar b) (h : A.sum a b = a) : b = A.o := by
  have hn := A.neg_scalar ha
  have hna : A.sum (A.neg a) a = A.o := by rw [A.sum_comm hn ha]; exact A.sum_neg ha
  calc b = A.sum A.o b := (A.sum_zero_left hb).symm
    _ = A.sum (A.sum (A.neg a) a) b := by rw [hna]
    _ = A.sum (A.neg a) (A.sum a b) := A.sum_assoc hn ha hb
    _ = A.sum (A.neg a) a := by rw [h]
    _ = A.o := hna

/-- Cancellation on the other side: a + b = b implies a = 0. -/
theorem sum_cancel_left [AC α] [ThirdAtom α] [DimThree α] {a b : α}
    (ha : A.IsScalar a) (hb : A.IsScalar b) (h : A.sum a b = b) : a = A.o :=
  A.sum_cancel hb ha (by rw [A.sum_comm hb ha]; exact h)

/-- **No zero divisors:** for y ≠ 0 and b ≠ 0, y · b ≠ 0. -/
theorem mul_ne_o [AC α] {e y b : α} (he : A.IsScalar e) (heo : e ≠ A.o)
    (hy : A.IsScalar y) (hyo : y ≠ A.o) (hb : A.IsScalar b) (hbo : b ≠ A.o) :
    A.mul e y b ≠ A.o := by
  intro h
  obtain ⟨hMb, hMbl, _⟩ := A.maux_facts he heo hb hbo
  obtain ⟨hν, _, _, _, _⟩ := A.dir_facts hy
  -- o lies on M_b ⋎ ν, so ν lies on o ⋎ M_b = o ⋎ P; then ν = ω and y = 0.
  have ho1 : A.o ≼ A.maux e b ⋎ A.dir y := by
    have h' : A.mul e y b ≼ A.maux e b ⋎ A.dir y := meet_rle_left _ _
    rw [h] at h'; exact h'
  have hMo : A.maux e b ≠ A.o := by intro h'; apply hMbl; rw [h']; exact rle_join_left _ _
  have hν1 := exchange A.ho hMb hν (fun h' ↦ hMo h'.symm) ho1
  exact A.dir_ne hy hyo (A.of_oP_L hν (rle_trans _ _ _ hν1
    (join_rle _ _ _ (rle_join_left _ _) (meet_rle_right _ _))) (meet_rle_right _ _)).symm

/-- For y ≠ 1 and b ≠ 0, y · b ≠ b. -/
theorem mul_fixed_left [AC α] {e y b : α} (he : A.IsScalar e) (heo : e ≠ A.o)
    (hy : A.IsScalar y) (hye : y ≠ e) (hb : A.IsScalar b) (hbo : b ≠ A.o) :
    A.mul e y b ≠ b := by
  intro h
  obtain ⟨hMb, hMbl, hMbL⟩ := A.maux_facts he heo hb hbo
  obtain ⟨hε, _, _, _, _⟩ := A.dir_facts he
  obtain ⟨hν, _, _, _, _⟩ := A.dir_facts hy
  have hb1 : A.mul e y b ≼ A.maux e b ⋎ A.dir y := meet_rle_left _ _
  rw [h] at hb1
  -- Both ν and ε lie on the line b ⋎ M_b, which meets L in only one point.
  have hbM : b ≠ A.maux e b := by intro h'; apply hMbl; rw [← h']; exact hb.2.1
  have hν1 : A.dir y ≼ b ⋎ A.maux e b := exchange hb.1 hMb hν hbM hb1
  have hε1 : A.dir e ≼ A.maux e b ⋎ b :=
    exchange hMb hb.1 hε (fun h' ↦ hbM h'.symm) (meet_rle_left _ _)
  have hL : b ⋎ A.maux e b ≠ A.u ⋎ A.w := by
    intro h'; apply hMbL; rw [← h']; exact rle_join_right _ _
  have heq := meet_point_lines hb.1 hMb A.hu A.hw hε hL
    (rle_meet _ _ _ (by rw [join_comm' b (A.maux e b)]; exact hε1) (meet_rle_right _ _))
  have hm : A.dir y ≼ (b ⋎ A.maux e b) ⋏ (A.u ⋎ A.w) :=
    rle_meet _ _ _ hν1 (meet_rle_right _ _)
  rw [heq] at hm
  exact A.dir_inj hy he hye (atom_le_atom hε hν hm)

/-- **`maux` is injective:** different scalars have different auxiliary points on o ⋎ P. -/
theorem maux_inj [AC α] {e x z : α} (he : A.IsScalar e) (heo : e ≠ A.o)
    (hx : A.IsScalar x) (hz : A.IsScalar z) (h : A.maux e x = A.maux e z) : x = z := by
  rcases Classical.em (x = A.o) with hxo | hxo
  · rcases Classical.em (z = A.o) with hzo | hzo
    · rw [hxo, hzo]
    · exfalso
      apply (A.maux_facts he heo hz hzo).2.1
      rw [← h, hxo, A.maux_zero he heo]; exact rle_join_left _ _
  rcases Classical.em (z = A.o) with hzo | hzo
  · exfalso
    apply (A.maux_facts he heo hx hxo).2.1
    rw [h, hzo, A.maux_zero he heo]; exact rle_join_left _ _
  obtain ⟨hMx, hMxl, _⟩ := A.maux_facts he heo hx hxo
  obtain ⟨hMz, _, hMzL⟩ := A.maux_facts he heo hz hzo
  obtain ⟨hε, _, _, _, _⟩ := A.dir_facts he
  -- z lies on M ⋎ ε, and that line is x ⋎ M, which meets ℓ only in x.
  have hMzε : A.maux e z ≠ A.dir e := by
    intro h'; apply hMzL; rw [h']; exact meet_rle_right _ _
  have hz1 : z ≼ A.maux e z ⋎ A.dir e := exchange hMz hε hz.1 hMzε
    (by rw [join_comm' (A.dir e) z]; exact meet_rle_left _ _)
  have hMxx : A.maux e x ≠ x := by intro h'; apply hMxl; rw [h']; exact hx.2.1
  have hεx : A.dir e ≼ A.maux e x ⋎ x := exchange hMx hx.1 hε hMxx (meet_rle_left _ _)
  rw [← h] at hz1
  have hz2 : z ≼ x ⋎ A.maux e x := rle_trans _ _ _ hz1 (join_rle _ _ _ (rle_join_right _ _)
    (rle_trans _ _ _ hεx (join_rle _ _ _ (rle_join_right _ _) (rle_join_left _ _))))
  exact (A.of_cQ_ℓ hx.1 hx.2.1 hMx hMxl hz.1 hz2 hz.2.1).symm

/-- **The left distributive law: y · (a + b) = y·a + y·b.**

Work in the frame A₁ with auxiliary point M_a = maux e a. There
y·a + y·b = (K ⋎ ν_y) ⋏ ℓ, with K the auxiliary point of y·b, and X = maux e (a + b) lies
on H ⋎ ε, with H the auxiliary point of b. Desargues for the triangles (y·b, M_b, b) and
(K, X, H), perspective from ω: two pairs of corresponding sides meet on the line at
infinity (in ε and in u), hence so does the third. That intersection point is ν_y, so X
lies on K ⋎ ν_y. -/
theorem distrib_left [AC α] [ThirdAtom α] [DimThree α] {e y a b : α}
    (he : A.IsScalar e) (heo : e ≠ A.o) (hy : A.IsScalar y) (ha : A.IsScalar a)
    (hb : A.IsScalar b) :
    A.mul e y (A.sum a b) = A.sum (A.mul e y a) (A.mul e y b) := by
  /- The cases with 0 and 1. -/
  rcases Classical.em (y = A.o) with hyo | hyo
  · rw [hyo, A.mul_zero_left he heo (A.sum_scalar ha hb), A.mul_zero_left he heo ha,
      A.mul_zero_left he heo hb, A.sum_zero_right A.o_scalar]
  rcases Classical.em (y = e) with hye | hye
  · rw [hye, A.mul_one_left he heo (A.sum_scalar ha hb), A.mul_one_left he heo ha,
      A.mul_one_left he heo hb]
  rcases Classical.em (a = A.o) with hao | hao
  · rw [hao, A.sum_zero_left hb, A.mul_zero_right he heo hy,
      A.sum_zero_left (A.mul_scalar he heo hy hb)]
  rcases Classical.em (b = A.o) with hbo | hbo
  · rw [hbo, A.sum_zero_right ha, A.mul_zero_right he heo hy,
      A.sum_zero_right (A.mul_scalar he heo hy ha)]
  /- The points. -/
  have hya := A.mul_scalar he heo hy ha
  have hyb := A.mul_scalar he heo hy hb
  have hs := A.sum_scalar ha hb
  have hybo : A.mul e y b ≠ A.o := A.mul_ne_o he heo hy hyo hb hbo
  have hbyb : b ≠ A.mul e y b := fun h ↦ A.mul_fixed_left he heo hy hye hb hbo h.symm
  obtain ⟨hω, _, _, _, _⟩ := A.dir_facts A.o_scalar
  obtain ⟨hε, _, _, _, _⟩ := A.dir_facts he
  obtain ⟨hν, _, _, _, _⟩ := A.dir_facts hy
  obtain ⟨hMa, hMal, hMaL⟩ := A.maux_facts he heo ha hao
  obtain ⟨hMb, hMbl, hMbL⟩ := A.maux_facts he heo hb hbo
  have hMaoP : A.maux e a ≼ A.o ⋎ A.P := meet_rle_right _ _
  have hMboP : A.maux e b ≼ A.o ⋎ A.P := meet_rle_right _ _
  have hωoP : A.dir A.o ≼ A.o ⋎ A.P := meet_rle_left _ _
  have hX := A.maux_atom he heo hs
  have hXoP : A.maux e (A.sum a b) ≼ A.o ⋎ A.P := meet_rle_right _ _
  /- The frame A₁ with auxiliary point M_a. -/
  have hMav : A.maux e a ≼ A.o ⋎ A.u ⋎ A.w :=
    rle_trans _ _ _ hMaoP (join_rle _ _ _
      (rle_trans _ _ _ (rle_join_left A.o A.u) (rle_join_left _ _)) A.hPv)
  let A₁ := A.withP (A.maux e a) hMa hMal hMaL hMav
  have hMao : A.maux e a ≠ A.o := by intro h; apply hMal; rw [h]; exact rle_join_left _ _
  have loM : A.o ⋎ A.maux e a = A.o ⋎ A.P :=
    line_unique A.ho hMa A.ho A.hP (fun h ↦ hMao h.symm) (rle_join_left _ _) hMaoP
  -- In A₁ the directions of o ⋎ M_a, a ⋎ M_a and (y·a) ⋎ M_a are ω, ε and ν_y.
  have hF2 : A₁.dir A₁.o = A.dir A.o := by
    have hω1 : A.dir A.o ≼ A.o ⋎ A.maux e a := by rw [loM]; exact hωoP
    exact (atom_le_atom (A₁.dir_facts A₁.o_scalar).1 hω
      (rle_meet _ _ _ hω1 (meet_rle_right _ _))).symm
  have hFε : A₁.dir a = A.dir e := by
    have hMaa : A.maux e a ≠ a := by intro h; apply hMal; rw [h]; exact ha.2.1
    have hε1 : A.dir e ≼ a ⋎ A.maux e a := by
      have h' := exchange hMa ha.1 hε hMaa (meet_rle_left _ _)
      rw [join_comm' (A.maux e a) a] at h'; exact h'
    exact (atom_le_atom (A₁.dir_facts ha).1 hε
      (rle_meet _ _ _ hε1 (meet_rle_right _ _))).symm
  have hFν : A₁.dir (A.mul e y a) = A.dir y := by
    have hyaM : A.mul e y a ≠ A.maux e a := by
      intro h; apply hMal; rw [← h]; exact hya.2.1
    have hν1 : A.dir y ≼ A.mul e y a ⋎ A.maux e a :=
      exchange hya.1 hMa hν hyaM (meet_rle_left _ _)
    exact (atom_le_atom (A₁.dir_facts hya).1 hν
      (rle_meet _ _ _ hν1 (meet_rle_right _ _))).symm
  /- K = auxiliary point of y·b in A₁, H = that of b; both lie on M_a ⋎ u. -/
  obtain ⟨hK, hKl, _⟩ := A₁.aux_facts hyb
  obtain ⟨hH, hHl, _⟩ := A₁.aux_facts hb
  have hK1 : A₁.aux (A.mul e y b) ≼ A.mul e y b ⋎ A.dir A.o := by
    have h' : A₁.aux (A.mul e y b) ≼ A.mul e y b ⋎ A₁.dir A₁.o := meet_rle_left _ _
    rw [hF2] at h'; exact h'
  have hK2 : A₁.aux (A.mul e y b) ≼ A.maux e a ⋎ A.u := meet_rle_right _ _
  have hH1 : A₁.aux b ≼ b ⋎ A.dir A.o := by
    have h' : A₁.aux b ≼ b ⋎ A₁.dir A₁.o := meet_rle_left _ _
    rw [hF2] at h'; exact h'
  have hH2 : A₁.aux b ≼ A.maux e a ⋎ A.u := meet_rle_right _ _
  /- X = maux e (a + b) lies on H ⋎ ε. -/
  have hsA : A.sum a b = A₁.sum a b := A.sum_indep A₁ rfl rfl ha hb
  have hsH : A.sum a b ≼ A₁.aux b ⋎ A.dir e := by
    rw [hsA, ← hFε]; exact meet_rle_left _ _
  have hX1 : A.maux e (A.sum a b) ≼ A₁.aux b ⋎ A.dir e :=
    rle_trans _ _ _ (meet_rle_left _ _) (join_rle _ _ _ hsH (rle_join_right _ _))
  /- M_a ⋎ u and o ⋎ P meet in M_a. -/
  have hmne : A.maux e a ⋎ A.u ≠ A.o ⋎ A.P := by
    intro h; apply A.hou
    exact (A.of_oP_ℓ A.hu (by rw [← h]; exact rle_join_right _ _) (rle_join_right _ _)).symm
  have hmmeet := meet_point_lines hMa A.hu A.ho A.hP hMa hmne
    (rle_meet _ _ _ (rle_join_left _ _) hMaoP)
  have opm : ∀ t, IsLatAtom t → t ≼ A.maux e a ⋎ A.u → t ≼ A.o ⋎ A.P → t = A.maux e a := by
    intro t ht h1 h2
    have h := rle_meet _ _ _ h1 h2
    rw [hmmeet] at h
    exact atom_le_atom hMa ht h
  /- Distinct points. -/
  have hXMa : A.maux e (A.sum a b) ≠ A.maux e a := by
    intro h; apply hbo
    exact A.sum_cancel ha hb (A.maux_inj he heo hs ha h)
  have hXMb : A.maux e b ≠ A.maux e (A.sum a b) := by
    intro h; apply hao
    exact A.sum_cancel_left ha hb (A.maux_inj he heo hb hs h).symm
  have hKMa : A₁.aux (A.mul e y b) ≠ A.maux e a := by
    intro h
    have hω' := A.of_zQ_oP hyb hybo hω hωoP hMa (by rw [← h]; exact hK1) hMaoP
    apply hMaL; rw [hω']; exact meet_rle_right _ _
  have hb12 : A₁.aux (A.mul e y b) ≠ A.maux e (A.sum a b) := by
    intro h; apply hKMa
    exact opm _ hK hK2 (by rw [h]; exact hXoP)
  have hHK : A₁.aux b ≠ A₁.aux (A.mul e y b) := by
    intro h
    -- Then H would lie on b ⋎ ω and on (y·b) ⋎ ω, so H = ω; but H is not on L.
    have hbω : b ⋎ A.dir A.o ≠ A.mul e y b ⋎ A.dir A.o := by
      intro h'; apply hbyb
      exact (A.of_cQ_ℓ hb.1 hb.2.1 hω (A.dir_facts A.o_scalar).2.2.1 hyb.1
        (by rw [h']; exact rle_join_left _ _) hyb.2.1).symm
    have heq := meet_point_lines hb.1 hω hyb.1 hω hω hbω
      (rle_meet _ _ _ (rle_join_right _ _) (rle_join_right _ _))
    have hm : A₁.aux b ≼ (b ⋎ A.dir A.o) ⋏ (A.mul e y b ⋎ A.dir A.o) :=
      rle_meet _ _ _ hH1 (by rw [h]; exact hK1)
    rw [heq] at hm
    have hHω := atom_le_atom hω hH hm
    apply hHl
    have hHu : A₁.aux b = A.u :=
      A₁.of_Pu_L hH hH2 (by rw [hHω]; exact meet_rle_right _ _)
    show A₁.aux b ≼ A.o ⋎ A.u
    rw [hHu]; exact rle_join_right _ _
  have hb3 : ¬ A₁.aux b ≼ A₁.aux (A.mul e y b) ⋎ A.maux e (A.sum a b) := by
    intro h
    have l1 := line_unique hH hK hK hX hHK h (rle_join_left _ _)
    have l2 := line_unique hH hK hMa A.hu hHK hH2 hK2
    apply hXMa
    exact opm _ hX (by rw [← l2, l1]; exact rle_join_right _ _) hXoP
  have hybMb : A.mul e y b ≠ A.maux e b := by
    intro h; apply hMbl; rw [← h]; exact hyb.2.1
  have ha3 : ¬ b ≼ A.mul e y b ⋎ A.maux e b := by
    intro h; exact hbyb (A.of_cQ_ℓ hyb.1 hyb.2.1 hMb hMbl hb.1 h hb.2.1)
  have hab1 : A.mul e y b ≠ A₁.aux (A.mul e y b) := by
    intro h; apply hKl; rw [← h]; exact hyb.2.1
  have hab3 : b ≠ A₁.aux b := by intro h; apply hHl; rw [← h]; exact hb.2.1
  /- Perspective from ω. -/
  have hP1 : A₁.aux (A.mul e y b) ≼ A.dir A.o ⋎ A.mul e y b := by
    rw [join_comm' (A.dir A.o) (A.mul e y b)]; exact hK1
  have lωMb : A.dir A.o ⋎ A.maux e b = A.o ⋎ A.P :=
    line_unique hω hMb A.ho A.hP (fun h ↦ hMbL (by rw [← h]; exact meet_rle_right _ _))
      hωoP hMboP
  have hP2 : A.maux e (A.sum a b) ≼ A.dir A.o ⋎ A.maux e b := by
    rw [lωMb]; exact hXoP
  have hP3 : A₁.aux b ≼ A.dir A.o ⋎ b := by
    rw [join_comm' (A.dir A.o) b]; exact hH1
  /- The sides are different. -/
  have hz12 :
      A.mul e y b ⋎ A.maux e b ≠ A₁.aux (A.mul e y b) ⋎ A.maux e (A.sum a b) := by
    intro h; apply hXMb
    exact (A.of_zQ_oP hyb hybo hMb hMboP hX (by rw [h]; exact rle_join_right _ _) hXoP).symm
  have lyb : A.mul e y b ⋎ b = A.o ⋎ A.u :=
    line_unique hyb.1 hb.1 A.ho A.hu (fun h ↦ hbyb h.symm) hyb.2.1 hb.2.1
  have lKH : A₁.aux (A.mul e y b) ⋎ A₁.aux b = A.maux e a ⋎ A.u :=
    line_unique hK hH hMa A.hu (fun h ↦ hHK h.symm) hK2 hH2
  have hℓm : A.o ⋎ A.u ≠ A.maux e a ⋎ A.u := by
    intro h; apply hMal; rw [h]; exact rle_join_left _ _
  have hz13 : A.mul e y b ⋎ b ≠ A₁.aux (A.mul e y b) ⋎ A₁.aux b := by
    rw [lyb, lKH]; exact hℓm
  have hz23 : A.maux e b ⋎ b ≠ A.maux e (A.sum a b) ⋎ A₁.aux b := by
    intro h; apply hXMb
    exact (A.of_zQ_oP hb hbo hMb hMboP hX
      (by rw [join_comm' b (A.maux e b), h]; exact rle_join_left _ _) hXoP).symm
  /- Desargues. -/
  have hD := desargues hω hyb.1 hMb hb.1 hK hX hH hybMb ha3 hb12 hb3 hab1 hXMb hab3
    hP1 hP2 hP3 hz12 hz13 hz23
  -- The two known intersection points: ε and u.
  have hMbb : A.maux e b ≠ b := by intro h; apply hMbl; rw [h]; exact hb.2.1
  have hεMb : A.dir e ≼ A.maux e b ⋎ b :=
    exchange hMb hb.1 hε hMbb (meet_rle_left _ _)
  have hXH : A.maux e (A.sum a b) ≠ A₁.aux b := by
    intro h
    have hHMa : A₁.aux b = A.maux e a := opm _ hH hH2 (by rw [← h]; exact hXoP)
    have hω' := A.of_zQ_oP hb hbo hω hωoP hMa (by rw [← hHMa]; exact hH1) hMaoP
    apply hMaL; rw [hω']; exact meet_rle_right _ _
  have hεXH : A.dir e ≼ A.maux e (A.sum a b) ⋎ A₁.aux b :=
    exchange hX hH hε hXH hX1
  have hA : (A.maux e b ⋎ b) ⋏ (A.maux e (A.sum a b) ⋎ A₁.aux b) ≼ A.u ⋎ A.w := by
    rw [meet_point_lines hMb hb.1 hX hH hε hz23 (rle_meet _ _ _ hεMb hεXH)]
    exact meet_rle_right _ _
  have hB : (A.mul e y b ⋎ b) ⋏ (A₁.aux (A.mul e y b) ⋎ A₁.aux b) ≼ A.u ⋎ A.w := by
    rw [lyb, lKH, meet_point_lines A.ho A.hu hMa A.hu A.hu hℓm
      (rle_meet _ _ _ (rle_join_right _ _) (rle_join_right _ _))]
    exact rle_join_left _ _
  /- The third intersection point is ν_y, so X lies on K ⋎ ν_y. -/
  have hX0 := sides_meet hω hMb hK hX hb12 (fun h ↦ hXMb h.symm) hP1 hP2
  obtain ⟨t, ht, htm⟩ := atom_le hX0
  have hνyb : A.dir y ≼ A.mul e y b ⋎ A.maux e b :=
    exchange hyb.1 hMb hν hybMb (meet_rle_left _ _)
  have hybL : A.mul e y b ⋎ A.maux e b ≠ A.u ⋎ A.w := by
    intro h; apply hMbL; rw [← h]; exact rle_join_right _ _
  have hνmeet := meet_point_lines hyb.1 hMb A.hu A.hw hν hybL
    (rle_meet _ _ _ hνyb (meet_rle_right _ _))
  have htν : t = A.dir y := by
    have h' : t ≼ (A.mul e y b ⋎ A.maux e b) ⋏ (A.u ⋎ A.w) :=
      rle_meet _ _ _ (rle_trans _ _ _ htm (meet_rle_left _ _))
        (rle_trans _ _ _ htm (rle_trans _ _ _ hD (join_rle _ _ _ hA hB)))
    rw [hνmeet] at h'
    exact atom_le_atom hν ht h'
  have hν2 : A.dir y ≼ A₁.aux (A.mul e y b) ⋎ A.maux e (A.sum a b) := by
    rw [← htν]; exact rle_trans _ _ _ htm (meet_rle_right _ _)
  have hνK : A.dir y ≠ A₁.aux (A.mul e y b) := by
    intro h; apply hKl
    have hKu : A₁.aux (A.mul e y b) = A.u :=
      A₁.of_Pu_L hK hK2 (by rw [← h]; exact meet_rle_right _ _)
    show A₁.aux (A.mul e y b) ≼ A.o ⋎ A.u
    rw [hKu]; exact rle_join_right _ _
  have hXν : A.maux e (A.sum a b) ≼ A.dir y ⋎ A₁.aux (A.mul e y b) :=
    exchange hν hK hX hνK hν2
  /- The right side is the sum in A₁; y·(a + b) lies on the same line. -/
  rw [A.sum_indep A₁ rfl rfl hya hyb]
  have hle : A.mul e y (A.sum a b) ≼ A₁.sum (A.mul e y a) (A.mul e y b) := by
    show (A.maux e (A.sum a b) ⋎ A.dir y) ⋏ (A.o ⋎ A.u) ≼
      (A₁.aux (A.mul e y b) ⋎ A₁.dir (A.mul e y a)) ⋏ (A₁.o ⋎ A₁.u)
    rw [hFν]
    exact rle_meet _ _ _ (rle_trans _ _ _ (meet_rle_left _ _)
      (join_rle _ _ _ (rle_trans _ _ _ hXν
        (join_rle _ _ _ (rle_join_right _ _) (rle_join_left _ _)))
        (rle_join_right _ _))) (meet_rle_right _ _)
  exact atom_le_atom (A₁.sum_scalar hya hyb).1 (A.mul_scalar he heo hy hs).1 hle

end Frame

end KreinLattice
