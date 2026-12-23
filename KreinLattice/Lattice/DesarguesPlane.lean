import KreinLattice.Lattice.Desargues

/-!
# Desargues' theorem, planar case

The triangles `a₁a₂a₃` and `b₁b₂b₃` now lie in the same plane `π = a₁ ⋎ a₂ ⋎ a₃` and are in
perspective from `p` (`bᵢ ≤ p ⋎ aᵢ`). We prove `c₃ ≤ c₁ ⋎ c₂`, where

    c₁ = (a₂ ⋎ a₃) ⋏ (b₂ ⋎ b₃),  c₂ = (a₁ ⋎ a₃) ⋏ (b₁ ⋎ b₃),  c₃ = (a₁ ⋎ a₂) ⋏ (b₁ ⋎ b₂),

by lifting a triangle out of the plane:

1. choose a point `q` off `π` (`DimThree`) and a third point `b₁′` on the line `q ⋎ b₁`
   (`ThirdAtom`);
2. the lines `p ⋎ b₁′` and `q ⋎ a₁` meet in a point `a₁′`; the triangles `a₁′a₂a₃` and
   `b₁′b₂b₃` are in perspective from `p` and span different planes;
3. the non-planar case (`desargues_spatial`) gives `c₃′ ≤ c₁ ⋎ c₂′`;
4. projecting from `q` back onto `π` gives `c₃ ≤ (c₁ ⋎ c₂ ⋎ q) ⋏ π = c₁ ⋎ c₂` (`projection`).

## Main results

* `desargues`: Desargues' theorem, both cases;
* `KreinLatticeK3.dimThree`: a Krein lattice has dimension at least 3.
-/

namespace KreinLattice

open RelLattice

universe v

variable {α : Type v} [RelLattice α]

/-! ### Projection from a point off the plane -/

/-- **Projection.** If `m ≤ π` and the atom `q` is off `π`, then `(m ⋎ q) ⋏ π ≤ m`.
Proof: an atom `e ≤ (m ⋎ q) ⋏ π` off `m` gives `m ⋎ e = m ⋎ q` (`exchange_alg`), and then
`q ≤ m ⋎ e ≤ π`. -/
theorem projection [AC α] {m π q : α} (hq : IsLatAtom q) (hqπ : ¬ q ≼ π) (hm : m ≼ π) :
    (m ⋎ q) ⋏ π ≼ m := by
  refine Classical.byContradiction fun h ↦ hqπ ?_
  obtain ⟨e, _, hem, hen⟩ := AC.atomistic _ _ h
  have h1 : e ≼ m ⋎ q := rle_trans _ _ _ hem (meet_rle_left _ _)
  have h2 : e ≼ π := rle_trans _ _ _ hem (meet_rle_right _ _)
  have hq' : q ≼ m ⋎ e := exchange_alg hq h1 hen ▸ rle_join_right m q
  exact rle_trans _ _ _ hq' (join_rle _ _ _ hm h2)

/-- **Two distinct lines meet in at most one point.** If the atom `e` lies below
`(a ⋎ b) ⋏ (c ⋎ d)` and the lines differ, the intersection is exactly `e`. -/
theorem meet_point_lines [AC α] {a b c d e : α} (ha : IsLatAtom a) (hb : IsLatAtom b)
    (hc : IsLatAtom c) (hd : IsLatAtom d) (he : IsLatAtom e) (hL : a ⋎ b ≠ c ⋎ d)
    (he' : e ≼ (a ⋎ b) ⋏ (c ⋎ d)) : (a ⋎ b) ⋏ (c ⋎ d) = e := by
  -- Every atom below the intersection is `e`.
  have unique : ∀ f, IsLatAtom f → f ≼ (a ⋎ b) ⋏ (c ⋎ d) → f = e := by
    intro f hf hfm
    refine Classical.byContradiction fun h ↦ hL ?_
    have l1 := line_unique hf he ha hb h (rle_trans _ _ _ hfm (meet_rle_left _ _))
        (rle_trans _ _ _ he' (meet_rle_left _ _))
    have l2 := line_unique hf he hc hd h (rle_trans _ _ _ hfm (meet_rle_right _ _))
      (rle_trans _ _ _ he' (meet_rle_right _ _))
    exact l1.symm.trans l2
  refine rle_antisymm _ _ (Classical.byContradiction fun h ↦ ?_) he'
  obtain ⟨f, hf, hfm, hfe⟩ := AC.atomistic _ _ h
  exact hfe (unique f hf hfm ▸ rle_refl f)

/-- **Lines through `q`.** If `q` is off `π`, `u ≠ v` lie in `π`, and the atom `x` lies on both
`q ⋎ u` and `q ⋎ v`, then `x = q`. -/
theorem through_q [AC α] {q u v x π : α} (hq : IsLatAtom q) (hu : IsLatAtom u)
    (hv : IsLatAtom v)
    (hx : IsLatAtom x) (hqπ : ¬ q ≼ π) (huπ : u ≼ π) (hvπ : v ≼ π) (huv : u ≠ v)
    (hxu : x ≼ q ⋎ u) (hxv : x ≼ q ⋎ v) : x = q := by
  rcases Classical.em (x = q) with h | hne
  · exact h
  · -- Otherwise `q ⋎ u = x ⋎ q = q ⋎ v`, so `v ≤ q ⋎ u` ...
    have l1 := line_unique hx hq hq hu hne hxu (rle_join_left q u)
    have l2 := line_unique hx hq hq hv hne hxv (rle_join_left q v)
    have hvu : v ≼ q ⋎ u := by rw [← l1, l2]; exact rle_join_right q v
    -- ... and `v ≤ π`, so `v ≤ (u ⋎ q) ⋏ π ≤ u`, hence `v = u`.
    have hv' : v ≼ (u ⋎ q) ⋏ π := rle_meet _ _ _ (by rw [join_comm']; exact hvu) hvπ
    have := atom_le_atom hu hv (rle_trans _ _ _ hv' (projection hq hqπ huπ))
    exact absurd this.symm huv

/-- **Projecting a point back.** If the distinct lines `L = a ⋎ b` and `M = c ⋎ d` lie in `π`,
`q` is off `π`, and the atom `x ≠ q` lies on both `L ⋎ q` and `M ⋎ q`, then the line `x ⋎ q`
passes through `L ⋏ M`: `L ⋏ M ≤ x ⋎ q` and `x ≤ (L ⋏ M) ⋎ q`. -/
theorem point_proj [AC α] {a b c d q x π : α} (ha : IsLatAtom a) (hb : IsLatAtom b)
    (hc : IsLatAtom c) (hd : IsLatAtom d) (hq : IsLatAtom q) (hx : IsLatAtom x)
    (hL : a ⋎ b ≠ c ⋎ d) (hLπ : a ⋎ b ≼ π) (hMπ : c ⋎ d ≼ π) (hqπ : ¬ q ≼ π)
    (hx1 : x ≼ a ⋎ b ⋎ q) (hx2 : x ≼ c ⋎ d ⋎ q) (hxq : x ≠ q) :
    (a ⋎ b) ⋏ (c ⋎ d) ≼ x ⋎ q ∧ x ≼ (a ⋎ b) ⋏ (c ⋎ d) ⋎ q := by
  -- The line `x ⋎ q` meets `π` in an atom `f`.
  have hxπq : x ≼ q ⋎ π := rle_trans _ _ _ hx1
    (join_rle _ _ _ (rle_trans _ _ _ hLπ (rle_join_right q π)) (rle_join_left q π))
  obtain ⟨f, hf, hfle⟩ := atom_le (intersection hx hq hxq hxπq)
  have hfπ : f ≼ π := rle_trans _ _ _ hfle (meet_rle_right _ _)
  have hfxq : f ≼ x ⋎ q := rle_trans _ _ _ hfle (meet_rle_left _ _)
  -- `f` lies on `L` and on `M` (`projection`).
  have hfL : f ≼ a ⋎ b := rle_trans _ _ _
    (rle_meet _ _ _ (rle_trans _ _ _ hfxq (join_rle _ _ _ hx1 (rle_join_right _ _))) hfπ)
    (projection hq hqπ hLπ)
  have hfM : f ≼ c ⋎ d := rle_trans _ _ _
    (rle_meet _ _ _ (rle_trans _ _ _ hfxq (join_rle _ _ _ hx2 (rle_join_right _ _))) hfπ)
    (projection hq hqπ hMπ)
  -- Hence `L ⋏ M = f`.
  rw [meet_point_lines ha hb hc hd hf hL (rle_meet _ _ _ hfL hfM)]
  have hfq : f ≠ q := fun e ↦ hqπ (e ▸ hfπ)
  exact ⟨hfxq, exchange hf hq hx hfq (join_comm' x q ▸ hfxq)⟩

/-- If `w ≤ q ⋎ u`, then `w ⋎ v ≤ u ⋎ v ⋎ q`. -/
theorem lift {q u v w : α} (h : w ≼ q ⋎ u) : w ⋎ v ≼ u ⋎ v ⋎ q :=
  join_rle _ _ _
    (rle_trans _ _ _ h (join_rle _ _ _ (rle_join_right _ _)
      (rle_trans _ _ _ (rle_join_left u v) (rle_join_left _ _))))
    (rle_trans _ _ _ (rle_join_right u v) (rle_join_left _ _))

/-! ### Desargues in the plane -/

/-- **Desargues' theorem, planar case, with a given point `q` off the plane.** Two triangles
`a₁a₂a₃` and `b₁b₂b₃` in the plane `π = a₁ ⋎ a₂ ⋎ a₃`, in perspective from `p`, with `aᵢ ≠ bᵢ`
and distinct corresponding sides, satisfy `c₃ ≤ c₁ ⋎ c₂`. (`a₁ ≠ a₂` is not needed: the proof
uses the lifted triangle `a₁′a₂a₃`, and `a₁′ ≠ a₂` since `a₁′` is off `π`.) -/
theorem desargues_plane_q [AC α] [ThirdAtom α] {q p a₁ a₂ a₃ b₁ b₂ b₃ : α}
    (hq : IsLatAtom q) (hqA : ¬ q ≼ a₁ ⋎ a₂ ⋎ a₃) (hp : IsLatAtom p)
    (ha₁ : IsLatAtom a₁) (ha₂ : IsLatAtom a₂) (ha₃ : IsLatAtom a₃)
    (hb₁ : IsLatAtom b₁) (hb₂ : IsLatAtom b₂) (hb₃ : IsLatAtom b₃)
    (ha3 : ¬ a₃ ≼ a₁ ⋎ a₂)
    (hb12 : b₁ ≠ b₂) (hb3 : ¬ b₃ ≼ b₁ ⋎ b₂)
    (hb1A : b₁ ≼ a₁ ⋎ a₂ ⋎ a₃) (hb2A : b₂ ≼ a₁ ⋎ a₂ ⋎ a₃) (hb3A : b₃ ≼ a₁ ⋎ a₂ ⋎ a₃)
    (hab1 : a₁ ≠ b₁) (hab2 : a₂ ≠ b₂) (hab3 : a₃ ≠ b₃)
    (h1 : b₁ ≼ p ⋎ a₁) (h2 : b₂ ≼ p ⋎ a₂) (h3 : b₃ ≼ p ⋎ a₃)
    (hz12 : a₁ ⋎ a₂ ≠ b₁ ⋎ b₂) (hz13 : a₁ ⋎ a₃ ≠ b₁ ⋎ b₃) (hz23 : a₂ ⋎ a₃ ≠ b₂ ⋎ b₃) :
    (a₁ ⋎ a₂) ⋏ (b₁ ⋎ b₂) ≼ ((a₂ ⋎ a₃) ⋏ (b₂ ⋎ b₃)) ⋎ ((a₁ ⋎ a₃) ⋏ (b₁ ⋎ b₃)) := by
  -- Preparation: what lies in `π`.
  have ha1A : a₁ ≼ a₁ ⋎ a₂ ⋎ a₃ := rle_trans _ _ _ (rle_join_left a₁ a₂) (rle_join_left _ _)
  have ha2A : a₂ ≼ a₁ ⋎ a₂ ⋎ a₃ := rle_trans _ _ _ (rle_join_right a₁ a₂) (rle_join_left _ _)
  have ha3A : a₃ ≼ a₁ ⋎ a₂ ⋎ a₃ := rle_join_right _ _
  -- Something off `π` differs from something in `π`.
  have nA : ∀ {x y : α}, ¬ x ≼ a₁ ⋎ a₂ ⋎ a₃ → y ≼ a₁ ⋎ a₂ ⋎ a₃ → x ≠ y :=
    fun hx hy e ↦ hx (e ▸ hy)
  have ha23 : a₂ ≠ a₃ := fun e ↦ ha3 (e ▸ rle_join_right _ _)
  have hb13 : b₁ ≠ b₃ := fun e ↦ hb3 (e ▸ rle_join_left _ _)
  have hb23 : b₂ ≠ b₃ := fun e ↦ hb3 (e ▸ rle_join_right _ _)
  -- `p` lies in `π` (`p ≤ b₁ ⋎ a₁`), and `p ≠ a₁`.
  have hpA : p ≼ a₁ ⋎ a₂ ⋎ a₃ :=
    rle_trans _ _ _ (exchange hb₁ ha₁ hp (fun e ↦ hab1 e.symm) (join_comm' p a₁ ▸ h1))
      (join_rle _ _ _ hb1A ha1A)
  have hpa1 : p ≠ a₁ := by
    intro e; apply hab1
    rw [e, join_self] at h1
    exact (atom_le_atom ha₁ hb₁ h1).symm
  -- Step 1: the point `b₁′` on `q ⋎ b₁` (axiom (I)).
  obtain ⟨b₁', hb₁', hb₁'l, hb₁'q, hb₁'b⟩ :=
    ThirdAtom.third q b₁ hq hb₁ (fun e ↦ nA hqA hb1A e)
  -- `b₁′` is off `π`, since otherwise `b₁′ ≤ (b₁ ⋎ q) ⋏ π ≤ b₁`.
  have hb₁'A : ¬ b₁' ≼ a₁ ⋎ a₂ ⋎ a₃ := by
    intro h
    have hm : b₁' ≼ (b₁ ⋎ q) ⋏ (a₁ ⋎ a₂ ⋎ a₃) :=
      rle_meet _ _ _ (by rw [join_comm']; exact hb₁'l) h
    exact hb₁'b (atom_le_atom hb₁ hb₁' (rle_trans _ _ _ hm (projection hq hqA hb1A)))
  -- Step 2: `a₁′` is the intersection of `p ⋎ b₁′` and `q ⋎ a₁`.
  have hsn : b₁' ≼ p ⋎ (q ⋎ a₁) := rle_trans _ _ _ hb₁'l
    (join_rle _ _ _ (rle_trans _ _ _ (rle_join_left q a₁) (rle_join_right _ _))
      (rle_trans _ _ _ h1 (join_rle _ _ _ (rle_join_left _ _)
        (rle_trans _ _ _ (rle_join_right q a₁) (rle_join_right _ _)))))
  obtain ⟨a₁', ha₁', ha₁'m⟩ := atom_le (intersection hb₁' hp (nA hb₁'A hpA) hsn)
  have ha₁'1 : a₁' ≼ b₁' ⋎ p := rle_trans _ _ _ ha₁'m (meet_rle_left _ _)
  have ha₁'2 : a₁' ≼ q ⋎ a₁ := rle_trans _ _ _ ha₁'m (meet_rle_right _ _)
  -- `a₁′` is off `π`, since otherwise `a₁′ = a₁` and `b₁′ ≤ a₁ ⋎ p ≤ π`.
  have ha₁'A : ¬ a₁' ≼ a₁ ⋎ a₂ ⋎ a₃ := by
    intro h
    have hm : a₁' ≼ (a₁ ⋎ q) ⋏ (a₁ ⋎ a₂ ⋎ a₃) :=
      rle_meet _ _ _ (by rw [join_comm']; exact ha₁'2) h
    have he : a₁' = a₁ := atom_le_atom ha₁ ha₁' (rle_trans _ _ _ hm (projection hq hqA ha1A))
    rw [he] at ha₁'1
    have hb' : b₁' ≼ a₁ ⋎ p :=
      exchange ha₁ hp hb₁' (fun e ↦ hpa1 e.symm) (by rw [join_comm']; exact ha₁'1)
    exact hb₁'A (rle_trans _ _ _ hb' (join_rle _ _ _ ha1A hpA))
  -- The new triangles are in perspective from `p`: `b₁′ ≤ p ⋎ a₁′`.
  have hpers1 : b₁' ≼ p ⋎ a₁' := join_comm' a₁' p ▸
    exchange ha₁' hp hb₁' (nA ha₁'A hpA) (join_comm' b₁' p ▸ ha₁'1)
  -- Step 3: the non-planar case for `a₁′a₂a₃` and `b₁′b₂b₃`.
  have g2 : ¬ a₃ ≼ a₁' ⋎ a₂ := by
    intro h
    have h' : a₁' ≼ a₃ ⋎ a₂ :=
      exchange ha₃ ha₂ ha₁' (fun e ↦ ha23 e.symm) (by rw [join_comm']; exact h)
    exact ha₁'A (rle_trans _ _ _ h' (join_rle _ _ _ ha3A ha2A))
  have g4 : ¬ b₃ ≼ b₁' ⋎ b₂ := by
    intro h
    have h' : b₁' ≼ b₃ ⋎ b₂ :=
      exchange hb₃ hb₂ hb₁' (fun e ↦ hb23 e.symm) (by rw [join_comm']; exact h)
    exact hb₁'A (rle_trans _ _ _ h' (join_rle _ _ _ hb3A hb2A))
  -- The planes of the new triangles differ.
  have g7 : a₁' ⋎ a₂ ⋎ a₃ ≠ b₁' ⋎ b₂ ⋎ b₃ := by
    intro hEq
    -- One of `b₂, b₃` is off `a₂ ⋎ a₃`, since these sides differ.
    have hz : ∃ z, z ≼ a₁ ⋎ a₂ ⋎ a₃ ∧ z ≼ b₁' ⋎ b₂ ⋎ b₃ ∧ ¬ z ≼ a₂ ⋎ a₃ := by
      rcases Classical.em (b₂ ≼ a₂ ⋎ a₃) with h | h
      · refine ⟨b₃, hb3A, rle_join_right _ _, ?_⟩
        intro h'
        exact hz23 (line_unique hb₂ hb₃ ha₂ ha₃ hb23 h h').symm
      · exact ⟨b₂, hb2A, rle_trans _ _ _ (rle_join_right b₁' b₂) (rle_join_left _ _), h⟩
    obtain ⟨z, hzA, hzB, hzn⟩ := hz
    have hzA' : z ≼ a₁' ⋎ a₂ ⋎ a₃ := by rw [hEq]; exact hzB
    -- `a₂ ⋎ a₃ ⋎ z` is both the plane of `a₁′a₂a₃` and `π`.
    have e1 := flat_eq ha₁' ha₂ ha₃ ha₂ ha₃ ha23 hzn
      (rle_trans _ _ _ (rle_join_right a₁' a₂) (rle_join_left _ _)) (rle_join_right _ _) hzA'
    have e2 := flat_eq ha₁ ha₂ ha₃ ha₂ ha₃ ha23 hzn ha2A ha3A hzA
    apply ha₁'A
    rw [← e2, e1]
    exact rle_trans _ _ _ (rle_join_left a₁' a₂) (rle_join_left _ _)
  have hR := desargues_spatial hp ha₁' ha₂ ha₃ hb₁' hb₂ hb₃ (nA ha₁'A ha2A) g2
    (nA hb₁'A hb2A) g4 hab3 hpers1 h2 h3 g7
  -- Step 4: project back from `q`.
  -- `c₂′` is an atom `x₂`, since the lines `a₁′ ⋎ a₃` and `b₁′ ⋎ b₃` differ.
  have hl13 : a₁' ⋎ a₃ ≠ b₁' ⋎ b₃ := by
    intro e
    have hb3l : b₃ ≼ a₁' ⋎ a₃ := by rw [e]; exact rle_join_right _ _
    have h' : a₁' ≼ b₃ ⋎ a₃ :=
      exchange hb₃ ha₃ ha₁' (fun e ↦ hab3 e.symm) (by rw [join_comm']; exact hb3l)
    exact ha₁'A (rle_trans _ _ _ h' (join_rle _ _ _ hb3A ha3A))
  have hc2' := sides_meet hp ha₃ hb₁' hb₃ (nA hb₁'A hb3A) (fun e ↦ hab3 e.symm) hpers1 h3
  obtain ⟨x₂, hx₂, hx₂m⟩ := atom_le hc2'
  rw [meet_point_lines ha₁' ha₃ hb₁' hb₃ hx₂ hl13 hx₂m] at hR
  -- `c₃′ ≠ 0`; choose an atom `x₃` below it.
  have hc3' := sides_meet hp ha₂ hb₁' hb₂ (nA hb₁'A hb2A) (fun e ↦ hab2 e.symm) hpers1 h2
  obtain ⟨x₃, hx₃, hx₃m⟩ := atom_le hc3'
  -- `x₂, x₃ ≠ q`: otherwise `b₁′` lies on two lines through `q`, so `b₁′ = q`.
  have hx₃q : x₃ ≠ q := by
    intro e
    have hqb : q ≼ b₁' ⋎ b₂ := by rw [← e]; exact rle_trans _ _ _ hx₃m (meet_rle_right _ _)
    have h' : b₁' ≼ q ⋎ b₂ :=
      exchange hq hb₂ hb₁' (nA hqA hb2A) (by rw [join_comm']; exact hqb)
    exact hb₁'q (through_q hq hb₁ hb₂ hb₁' hqA hb1A hb2A hb12 hb₁'l h')
  have hx₂q : x₂ ≠ q := by
    intro e
    have hqb : q ≼ b₁' ⋎ b₃ := by rw [← e]; exact rle_trans _ _ _ hx₂m (meet_rle_right _ _)
    have h' : b₁' ≼ q ⋎ b₃ :=
      exchange hq hb₃ hb₁' (nA hqA hb3A) (by rw [join_comm']; exact hqb)
    exact hb₁'q (through_q hq hb₁ hb₃ hb₁' hqA hb1A hb3A hb13 hb₁'l h')
  -- Projecting back: `c₃ ≤ x₃ ⋎ q` and `x₂ ≤ c₂ ⋎ q`.
  have P3 := point_proj ha₁ ha₂ hb₁ hb₂ hq hx₃ hz12 (side12 _ _ _)
    (join_rle _ _ _ hb1A hb2A) hqA
    (rle_trans _ _ _ hx₃m (rle_trans _ _ _ (meet_rle_left _ _) (lift ha₁'2)))
    (rle_trans _ _ _ hx₃m (rle_trans _ _ _ (meet_rle_right _ _) (lift hb₁'l))) hx₃q
  have P2 := point_proj ha₁ ha₃ hb₁ hb₃ hq hx₂ hz13 (side13 _ _ _)
    (join_rle _ _ _ hb1A hb3A) hqA
    (rle_trans _ _ _ hx₂m (rle_trans _ _ _ (meet_rle_left _ _) (lift ha₁'2)))
    (rle_trans _ _ _ hx₂m (rle_trans _ _ _ (meet_rle_right _ _) (lift hb₁'l))) hx₂q
  -- `x₃ ≤ c₁ ⋎ x₂ ≤ c₁ ⋎ c₂ ⋎ q`.
  have hx3le : x₃ ≼ ((a₂ ⋎ a₃) ⋏ (b₂ ⋎ b₃)) ⋎ ((a₁ ⋎ a₃) ⋏ (b₁ ⋎ b₃)) ⋎ q :=
    rle_trans _ _ _ hx₃m (rle_trans _ _ _ hR (join_rle _ _ _
      (rle_trans _ _ _ (rle_join_left _ _) (rle_join_left _ _))
      (rle_trans _ _ _ P2.2 (join_rle _ _ _
        (rle_trans _ _ _ (rle_join_right _ _) (rle_join_left _ _)) (rle_join_right _ _)))))
  -- `c₃ ≤ (c₁ ⋎ c₂ ⋎ q) ⋏ π ≤ c₁ ⋎ c₂`.
  have hc3 : (a₁ ⋎ a₂) ⋏ (b₁ ⋎ b₂) ≼
      (((a₂ ⋎ a₃) ⋏ (b₂ ⋎ b₃)) ⋎ ((a₁ ⋎ a₃) ⋏ (b₁ ⋎ b₃)) ⋎ q) ⋏ (a₁ ⋎ a₂ ⋎ a₃) :=
    rle_meet _ _ _ (rle_trans _ _ _ P3.1 (join_rle _ _ _ hx3le (rle_join_right _ _)))
      (rle_trans _ _ _ (meet_rle_left _ _) (side12 _ _ _))
  have hc12A : ((a₂ ⋎ a₃) ⋏ (b₂ ⋎ b₃)) ⋎ ((a₁ ⋎ a₃) ⋏ (b₁ ⋎ b₃)) ≼ a₁ ⋎ a₂ ⋎ a₃ :=
    join_rle _ _ _ (rle_trans _ _ _ (meet_rle_left _ _) (side23 _ _ _))
      (rle_trans _ _ _ (meet_rle_left _ _) (side13 _ _ _))
  exact rle_trans _ _ _ hc3 (projection hq hqA hc12A)

/-! ### Dimension at least 3 and the full theorem -/

/-- **Dimension at least 3:** every plane has a point outside it. For a Krein lattice this
follows from (K3), see `KreinLatticeK3.dimThree`. -/
class DimThree (α : Type v) [RelLattice α] : Prop where
  outside : ∀ a b c : α, IsLatAtom a → IsLatAtom b → IsLatAtom c →
    ∃ q, IsLatAtom q ∧ ¬ q ≼ a ⋎ b ⋎ c

/-- **Desargues' theorem, planar case.** As `desargues_plane_q`, with the point off the plane
provided by `DimThree`. -/
theorem desargues_plane [AC α] [ThirdAtom α] [DimThree α] {p a₁ a₂ a₃ b₁ b₂ b₃ : α}
    (hp : IsLatAtom p)
    (ha₁ : IsLatAtom a₁) (ha₂ : IsLatAtom a₂) (ha₃ : IsLatAtom a₃)
    (hb₁ : IsLatAtom b₁) (hb₂ : IsLatAtom b₂) (hb₃ : IsLatAtom b₃)
    (ha3 : ¬ a₃ ≼ a₁ ⋎ a₂)
    (hb12 : b₁ ≠ b₂) (hb3 : ¬ b₃ ≼ b₁ ⋎ b₂)
    (hb1A : b₁ ≼ a₁ ⋎ a₂ ⋎ a₃) (hb2A : b₂ ≼ a₁ ⋎ a₂ ⋎ a₃) (hb3A : b₃ ≼ a₁ ⋎ a₂ ⋎ a₃)
    (hab1 : a₁ ≠ b₁) (hab2 : a₂ ≠ b₂) (hab3 : a₃ ≠ b₃)
    (h1 : b₁ ≼ p ⋎ a₁) (h2 : b₂ ≼ p ⋎ a₂) (h3 : b₃ ≼ p ⋎ a₃)
    (hz12 : a₁ ⋎ a₂ ≠ b₁ ⋎ b₂) (hz13 : a₁ ⋎ a₃ ≠ b₁ ⋎ b₃) (hz23 : a₂ ⋎ a₃ ≠ b₂ ⋎ b₃) :
    (a₁ ⋎ a₂) ⋏ (b₁ ⋎ b₂) ≼ ((a₂ ⋎ a₃) ⋏ (b₂ ⋎ b₃)) ⋎ ((a₁ ⋎ a₃) ⋏ (b₁ ⋎ b₃)) := by
  obtain ⟨q, hq, hqA⟩ := DimThree.outside a₁ a₂ a₃ ha₁ ha₂ ha₃
  exact desargues_plane_q hq hqA hp ha₁ ha₂ ha₃ hb₁ hb₂ hb₃ ha3 hb12 hb3
    hb1A hb2A hb3A hab1 hab2 hab3 h1 h2 h3 hz12 hz13 hz23

/-- **Desargues' theorem.** For two triangles in perspective from `p`, with `aᵢ ≠ bᵢ` and
distinct corresponding sides, the intersections of corresponding sides are collinear. If all
`bᵢ` lie in the plane of `a₁a₂a₃` this is the planar case, otherwise the non-planar one. -/
theorem desargues [AC α] [ThirdAtom α] [DimThree α] {p a₁ a₂ a₃ b₁ b₂ b₃ : α}
    (hp : IsLatAtom p)
    (ha₁ : IsLatAtom a₁) (ha₂ : IsLatAtom a₂) (ha₃ : IsLatAtom a₃)
    (hb₁ : IsLatAtom b₁) (hb₂ : IsLatAtom b₂) (hb₃ : IsLatAtom b₃)
    (ha12 : a₁ ≠ a₂) (ha3 : ¬ a₃ ≼ a₁ ⋎ a₂)
    (hb12 : b₁ ≠ b₂) (hb3 : ¬ b₃ ≼ b₁ ⋎ b₂)
    (hab1 : a₁ ≠ b₁) (hab2 : a₂ ≠ b₂) (hab3 : a₃ ≠ b₃)
    (h1 : b₁ ≼ p ⋎ a₁) (h2 : b₂ ≼ p ⋎ a₂) (h3 : b₃ ≼ p ⋎ a₃)
    (hz12 : a₁ ⋎ a₂ ≠ b₁ ⋎ b₂) (hz13 : a₁ ⋎ a₃ ≠ b₁ ⋎ b₃) (hz23 : a₂ ⋎ a₃ ≠ b₂ ⋎ b₃) :
    (a₁ ⋎ a₂) ⋏ (b₁ ⋎ b₂) ≼ ((a₂ ⋎ a₃) ⋏ (b₂ ⋎ b₃)) ⋎ ((a₁ ⋎ a₃) ⋏ (b₁ ⋎ b₃)) := by
  rcases Classical.em (b₁ ⋎ b₂ ⋎ b₃ ≼ a₁ ⋎ a₂ ⋎ a₃) with h | h
  · -- Planar case: all `bᵢ` lie in `π`.
    have hb1A : b₁ ≼ a₁ ⋎ a₂ ⋎ a₃ :=
      rle_trans _ _ _ (rle_trans _ _ _ (rle_join_left b₁ b₂) (rle_join_left _ _)) h
    have hb2A : b₂ ≼ a₁ ⋎ a₂ ⋎ a₃ :=
      rle_trans _ _ _ (rle_trans _ _ _ (rle_join_right b₁ b₂) (rle_join_left _ _)) h
    have hb3A : b₃ ≼ a₁ ⋎ a₂ ⋎ a₃ := rle_trans _ _ _ (rle_join_right _ _) h
    exact desargues_plane hp ha₁ ha₂ ha₃ hb₁ hb₂ hb₃ ha3 hb12 hb3
      hb1A hb2A hb3A hab1 hab2 hab3 h1 h2 h3 hz12 hz13 hz23
  · -- Non-planar case: the planes differ.
    exact desargues_spatial hp ha₁ ha₂ ha₃ hb₁ hb₂ hb₃ ha12 ha3 hb12 hb3 hab3
      h1 h2 h3 (fun e ↦ h (e ▸ rle_refl _))

/-! ### Dimension at least 3 follows from K3 -/

/-- **A Krein lattice has dimension at least 3**, so `DimThree` is not an extra hypothesis
(it replaces the "infinite height" part of axiom (A), which is not in `AC`).

Proof: suppose all atoms lie below the plane `π = a ⋎ b ⋎ c`, in particular the atoms
`a₀, …, a₃` of the Solèr sequence. `a₂ ≰ a₀ ⋎ a₁`, since otherwise `a₂ ≤ a₀ ⋎ a₁ ≤ a₂′` would be
an isotropic atom below `p` (Lemma 2.3(1)). Hence `a₀ ⋎ a₁ ⋎ a₂ = π` (`flat_eq`) and
`a₃ ≤ π ≤ a₃′`, again isotropic. -/
theorem KreinLatticeK3.dimThree [AC α] (K : KreinLatticeK3 α) : DimThree α where
  outside a b c ha hb hc := by
    rcases Classical.em (∃ q, IsLatAtom q ∧ ¬ q ≼ a ⋎ b ⋎ c) with h | h
    · exact h
    exfalso
    -- Suppose every atom lies below `π = a ⋎ b ⋎ c`.
    have hπ : ∀ q, IsLatAtom q → q ≼ a ⋎ b ⋎ c := fun q hq ↦
      Classical.byContradiction fun hn ↦ h ⟨q, hq, hn⟩
    -- The atoms of the Solèr sequence are not isotropic (Lemma 2.3(1)).
    have iso : ∀ n, ¬ K.soler.a n ≼ (K.soler.a n)′ := fun n ↦
      no_isotropic_atom K.toKreinLattice.p_ordinary (K.soler.a_atom n) (K.soler.a_le n)
    have h01 : K.soler.a 0 ≠ K.soler.a 1 := K.soler_distinct (by decide)
    -- `a₂` is off the line `a₀ ⋎ a₁`.
    have h2 : ¬ K.soler.a 2 ≼ K.soler.a 0 ⋎ K.soler.a 1 := fun h2 ↦
      iso 2 (rle_trans _ _ _ h2 (join_rle _ _ _ (K.soler.orth 0 2 (by decide))
        (K.soler.orth 1 2 (by decide))))
    -- Hence `a₀ ⋎ a₁ ⋎ a₂ = π` ...
    have hplane := flat_eq ha hb hc (K.soler.a_atom 0) (K.soler.a_atom 1) h01 h2
      (hπ _ (K.soler.a_atom 0)) (hπ _ (K.soler.a_atom 1)) (hπ _ (K.soler.a_atom 2))
    -- ... and `a₃ ≤ π ≤ a₃′`.
    have h3 := hπ _ (K.soler.a_atom 3)
    rw [← hplane] at h3
    exact iso 3 (rle_trans _ _ _ h3 (join_rle _ _ _
      (join_rle _ _ _ (K.soler.orth 0 3 (by decide)) (K.soler.orth 1 3 (by decide)))
      (K.soler.orth 2 3 (by decide))))

end KreinLattice
