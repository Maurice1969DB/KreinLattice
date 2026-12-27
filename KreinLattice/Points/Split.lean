import KreinLattice.Points.Finite

/-!
# A splitting element makes the exchange rule for lines automatic

Section 8 of the paper states the result of this file for lattices, without proof.
`Points/Counterexample.lean` shows that, for infinitely many
points, the exchange rule for lines does not follow from `PointsClosed` and `MeetsHyperplanes`.
Here we show that it does follow as soon as there is a closed set `P` as in the definition of a
Krein lattice: `P` and `P⊥` have no point in common (K1), and the orthomodular law holds below
`P` and below `P⊥` (K2). Condition (K3) and third points on lines are not needed.

## Main results

* `lineExchange_of_split`: `PointsClosed`, `MeetsHyperplanes`, (K1) and (K2) imply `LineExchange`;
* `exchange_of_split`: hence they imply the exchange rule for all closed sets;
* `exchange_of_orthomodular`: the case `P = X`, where no point is orthogonal to itself and the
  orthomodular law holds everywhere.

## The proof

Write `N = P⊥`. A point outside `N` has a *component* in `P` (`Comp`): a point `a` of `P` with
`m⊥ ∩ P = a⊥ ∩ P` (`exists_comp`); likewise for `N`. So every point lies in `P`, in `N`, or has
two components. For a line `{w, y}⊥⊥` we look for a point `d` such that `w` is the only point of
the line orthogonal to `d` (`Sep`). Then `MeetsHyperplanes`, applied to two other points of the
line, returns `w` (`mem_of_sep`). Such a `d` is found case by case, according to the components
of `w` and `y`. Lines inside `P` or `N` are treated directly with the orthomodular law
(`lin_left`).
-/

namespace KreinLattice

namespace Points

variable {X : Type*} {r : X → X → Prop}

/-- The orthomodular law below `Q`, for the lattice of closed sets: if `A ⊆ B ⊆ Q` are closed,
then `B` is the join of `A` and `B ∩ A⊥`. -/
def OrthomodularBelow (r : X → X → Prop) (Q : Set X) : Prop :=
  ∀ A B : Set X, cl r A = A → cl r B = B → A ⊆ B → B ⊆ Q → cl r (A ∪ (B ∩ perp r A)) = B

/-- The hypotheses, in a form that is symmetric in `P` and `N = P⊥`. -/
structure Split (r : X → X → Prop) (P N : Set X) : Prop where
  sym : Sym r
  pts : PointsClosed r
  meets : MeetsHyperplanes r
  perp_left : perp r P = N
  perp_right : perp r N = P
  disj : ∀ x ∈ P, x ∉ N
  oml_left : OrthomodularBelow r P
  oml_right : OrthomodularBelow r N

/-- `a` is the component of `m` in `Q`: a point of `Q` that is orthogonal to the same points of
`Q` as `m`. -/
def Comp (r : X → X → Prop) (Q : Set X) (m a : X) : Prop :=
  a ∈ Q ∧ ∀ e ∈ Q, (r m e ↔ r a e)

/-- Every point of `Q` that is orthogonal to `a` is orthogonal to `w`. -/
def Under (r : X → X → Prop) (Q : Set X) (a w : X) : Prop :=
  ∀ e ∈ Q, r a e → r w e

/-- Some hyperplane `d⊥` meets the line through `w` and `y` in `w` only. -/
def Sep (r : X → X → Prop) (w y : X) : Prop :=
  ∃ d, ∀ k ∈ cl r {w, y}, r k d → k = w

theorem comp_self {Q : Set X} {a : X} (ha : a ∈ Q) : Comp r Q a a :=
  ⟨ha, fun _ _ => Iff.rfl⟩

theorem under_self {Q : Set X} {a : X} : Under r Q a a :=
  fun _ _ h => h

theorem under_of_comp {Q : Set X} {w a : X} (h : Comp r Q w a) : Under r Q a w :=
  fun e he hae => (h.2 e he).mpr hae

namespace Split

variable {P N : Set X}

/-- The hypotheses are symmetric in `P` and `N`. -/
theorem symm (S : Split r P N) : Split r N P :=
  ⟨S.sym, S.pts, S.meets, S.perp_right, S.perp_left, fun x hx hx' => S.disj x hx' hx,
    S.oml_right, S.oml_left⟩

theorem mem_right (S : Split r P N) {x : X} : x ∈ N ↔ ∀ p ∈ P, r p x := by
  rw [← S.perp_left]; rfl

/-- `P` is closed. -/
theorem closed (S : Split r P N) : cl r P = P := by
  have h := cl_perp S.sym N
  rwa [S.perp_right] at h

/-- A point of `N` is orthogonal to all of `P`. -/
theorem under_of_mem_right (S : Split r P N) {a w : X} (hw : w ∈ N) : Under r P a w :=
  fun e he _ => S.sym _ _ (S.mem_right.mp hw e he)

/-- No point of `P` is isotropic (Lemma 2.3(1) of the paper). -/
theorem not_iso (S : Split r P N) {x : X} (hx : x ∈ P) : ¬ r x x := by
  intro hxx
  have h := S.oml_left {x} P (S.pts x) S.closed (Set.singleton_subset_iff.mpr hx) subset_rfl
  apply S.disj x hx
  rw [S.mem_right]
  intro p hp
  have hp' : p ∈ cl r ({x} ∪ (P ∩ perp r {x})) := by rw [h]; exact hp
  -- `x` is orthogonal to `x` and to `P ∩ x⊥`, hence to their closure `P`.
  refine S.sym _ _ (hp' x fun c hc => ?_)
  rcases hc with hc | hc
  · rw [Set.mem_singleton_iff.mp hc]; exact hxx
  · exact S.sym _ _ (mem_perp_singleton.mp hc.2)

/-- The orthomodular law, as it is used: a closed `A ⊊ B ⊆ P` leaves a point of `B` orthogonal
to `A`. -/
theorem exists_perp (S : Split r P N) {A B : Set X} (hA : cl r A = A) (hB : cl r B = B)
    (hAB : A ⊆ B) (hBP : B ⊆ P) (hne : A ≠ B) : ∃ q ∈ B, q ∈ perp r A := by
  by_contra hno
  push Not at hno
  have he : B ∩ perp r A = ∅ := by
    ext q
    constructor
    · rintro ⟨h1, h2⟩; exact (hno q h1 h2).elim
    · intro h'; simp at h'
  have h := S.oml_left A B hA hB hAB hBP
  rw [he, Set.union_empty, hA] at h
  exact hne h

/-- Two points of `P` with `a⊥ ∩ P ⊆ c⊥ ∩ P` are equal: otherwise the line through them would
contain an isotropic point. -/
theorem eq_of_under (S : Split r P N) {a c : X} (ha : a ∈ P) (hc : c ∈ P)
    (h : Under r P a c) : a = c := by
  by_contra hne
  obtain ⟨k, hk, hka⟩ := S.meets a c a hne
  have hkP : k ∈ P := line_subset S.closed ha hc hk
  have hak : r a k := S.sym _ _ hka
  exact S.not_iso hkP (hk k (mem_perp_pair.mpr ⟨hak, h k hkP hak⟩))

/-- Two distinct points of `P` are separated by a point of `P`. -/
theorem exists_sep_left (S : Split r P N) {a a' : X} (ha : a ∈ P) (ha' : a' ∈ P)
    (hne : a ≠ a') : ∃ d ∈ P, r a d ∧ ¬ r a' d := by
  by_contra h
  push Not at h
  exact hne (S.eq_of_under ha ha' fun e he hae => h e he hae)

theorem comp_unique (S : Split r P N) {m a a' : X} (h1 : Comp r P m a) (h2 : Comp r P m a') :
    a = a' :=
  S.eq_of_under h1.1 h2.1 fun e he hae => (h2.2 e he).mp ((h1.2 e he).mpr hae)

theorem not_rel_of_comp (S : Split r P N) {m a : X} (h : Comp r P m a) : ¬ r m a :=
  fun hma => S.not_iso h.1 ((h.2 a h.1).mp hma)

theorem not_mem_right_of_comp (S : Split r P N) {m a : X} (h : Comp r P m a) : m ∉ N :=
  fun hm => S.not_rel_of_comp h (S.sym _ _ (S.mem_right.mp hm a h.1))

theorem eq_of_mem_of_comp (S : Split r P N) {m a : X} (hm : m ∈ P) (h : Comp r P m a) :
    m = a :=
  S.comp_unique (comp_self hm) h

/-- **Components exist.** A point `m` outside `N` has a component in `P`: the set `m⊥ ∩ P` is
`a⊥ ∩ P` for a point `a` of `P`. -/
theorem exists_comp (S : Split r P N) {m : X} (hm : m ∉ N) : ∃ a, Comp r P m a := by
  -- `Z = P ∩ m⊥` is closed and is not all of `P`.
  have hZc : cl r (P ∩ perp r {m}) = P ∩ perp r {m} :=
    cl_inter S.sym S.closed (cl_perp S.sym _)
  have hZne : P ∩ perp r {m} ≠ P := by
    intro h
    apply hm
    rw [S.mem_right]
    intro p hp
    rw [← h] at hp
    exact S.sym _ _ (mem_perp_singleton.mp hp.2)
  -- By the orthomodular law there is a point `a` of `P` orthogonal to `Z`.
  obtain ⟨a, haP, haZ⟩ := S.exists_perp hZc S.closed Set.inter_subset_left subset_rfl hZne
  refine ⟨a, haP, fun e he =>
    ⟨fun hme => S.sym _ _ (haZ e ⟨he, mem_perp_singleton.mpr hme⟩), fun hae => ?_⟩⟩
  -- Let `e ∈ P` be orthogonal to `a`, and suppose that `e` is not in `Z`.
  by_contra hme
  have hBc : cl r (cl r (insert e (P ∩ perp r {m}))) = cl r (insert e (P ∩ perp r {m})) :=
    cl_cl S.sym _
  have hBP : cl r (insert e (P ∩ perp r {m})) ⊆ P := by
    have h := cl_mono r
      (show insert e (P ∩ perp r {m}) ⊆ P from Set.insert_subset he Set.inter_subset_left)
    rwa [S.closed] at h
  have hZB : P ∩ perp r {m} ⊆ cl r (insert e (P ∩ perp r {m})) :=
    fun z hz => subset_cl S.sym _ (Set.mem_insert_of_mem _ hz)
  have heB : e ∈ cl r (insert e (P ∩ perp r {m})) := subset_cl S.sym _ (Set.mem_insert _ _)
  have hne : P ∩ perp r {m} ≠ cl r (insert e (P ∩ perp r {m})) := by
    intro h
    rw [← h] at heB
    exact hme (mem_perp_singleton.mp heB.2)
  -- Then the closure of `Z ∪ {e}` contains a point `q` orthogonal to `Z`.
  obtain ⟨q, hqB, hqZ⟩ := S.exists_perp hZc hBc hZB hBP hne
  -- It is `a`: otherwise the line through `a` and `q` has a point in `Z ∩ Z⊥`.
  have hqa : q = a := by
    by_contra hne'
    obtain ⟨k, hk, hkm⟩ := S.meets a q m (Ne.symm hne')
    have hc : cl r (P ∩ perp r (P ∩ perp r {m})) = P ∩ perp r (P ∩ perp r {m}) :=
      cl_inter S.sym S.closed (cl_perp S.sym _)
    have hk' := line_subset hc ⟨haP, haZ⟩ ⟨hBP hqB, hqZ⟩ hk
    exact S.not_iso hk'.1 (hk'.2 k ⟨hk'.1, mem_perp_singleton.mpr (S.sym _ _ hkm)⟩)
  -- But `a` is orthogonal to `Z ∪ {e}`, so `a` would be isotropic.
  rw [hqa] at hqB
  exact S.not_iso haP (hqB a (mem_perp_insert.mpr ⟨S.sym _ _ hae, haZ⟩))

/-- **Points of a line.** If `a⊥ ∩ P` is orthogonal to `w` and to `y`, then every point of the
line through `w` and `y` lies in `N` or has component `a`. -/
theorem comp_of_mem_line (S : Split r P N) {a w y z : X} (ha : a ∈ P) (hw : Under r P a w)
    (hy : Under r P a y) (hz : z ∈ cl r {w, y}) : z ∈ N ∨ Comp r P z a := by
  by_cases hzN : z ∈ N
  · exact Or.inl hzN
  · obtain ⟨c, hc⟩ := S.exists_comp hzN
    have h : a = c := S.eq_of_under ha hc.1 fun e he hae =>
      (hc.2 e he).mp (S.sym _ _ (hz e (mem_perp_pair.mpr ⟨hw e he hae, hy e he hae⟩)))
    rw [h]; exact Or.inr hc

/-- **The exchange rule for lines inside `P`.** Here the orthomodular law is used. -/
theorem lin_left (S : Split r P N) {w y g : X} (hw : w ∈ P) (hy : y ∈ P)
    (hg : g ∈ cl r {w, y}) (hgy : g ≠ y) : w ∈ cl r {g, y} := by
  by_contra hwM
  have hLc : cl r (cl r {w, y}) = cl r {w, y} := cl_cl S.sym _
  have hLP : cl r {w, y} ⊆ P := line_subset S.closed hw hy
  have hyL : y ∈ cl r {w, y} := subset_cl S.sym _ (by simp)
  have hML : cl r {g, y} ⊆ cl r {w, y} := line_subset hLc hg hyL
  have hne : cl r {g, y} ≠ cl r {w, y} := fun h => hwM (by rw [h]; exact left_mem_line S.sym w y)
  -- A point `q` of the line `wy` orthogonal to the smaller line `gy`.
  obtain ⟨q, hqL, hqM⟩ := S.exists_perp (cl_cl S.sym _) hLc hML hLP hne
  -- A point `e` of the line `gy` orthogonal to `y`.
  obtain ⟨e, heM, hey⟩ := S.meets g y y hgy
  have hyM : y ∈ cl r {g, y} := subset_cl S.sym _ (by simp)
  have heq : e ≠ q := by
    intro h
    rw [h] at heM
    exact S.not_iso (hLP hqL) (hqM q heM)
  -- The line through `e` and `q` lies in `y⊥`, and has a point orthogonal to `w`: isotropic.
  obtain ⟨k, hk, hkw⟩ := S.meets e q w heq
  have hc : cl r (cl r {w, y} ∩ perp r {y}) = cl r {w, y} ∩ perp r {y} :=
    cl_inter S.sym hLc (cl_perp S.sym _)
  have hk' := line_subset hc ⟨hML heM, mem_perp_singleton.mpr (S.sym _ _ hey)⟩
    ⟨hqL, mem_perp_singleton.mpr (hqM y hyM)⟩ hk
  exact S.not_iso (hLP hk'.1)
    (hk'.1 k (mem_perp_pair.mpr ⟨S.sym _ _ hkw, mem_perp_singleton.mp hk'.2⟩))

/-- On a line in `P`, a hyperplane `d⊥` through `a` but not through `a'` contains no other
point of the line. -/
theorem eq_of_mem_line_of_rel (S : Split r P N) {a a' c d : X} (ha : a ∈ P) (ha' : a' ∈ P)
    (hc : c ∈ cl r {a, a'}) (hcd : r d c) (had : r d a) (ha'd : ¬ r d a') : c = a := by
  by_contra hne
  have hc' : c ∈ cl r {a', a} := by rw [Set.pair_comm]; exact hc
  have h := S.lin_left ha' ha hc' hne
  exact ha'd (mem_perp_singleton.mp (line_subset (cl_perp S.sym {d})
    (mem_perp_singleton.mpr hcd) (mem_perp_singleton.mpr had) h))

/-- The component of a point of the line `wy` lies on the line through the components of `w`
and `y`. -/
theorem comp_mem_line (S : Split r P N) {w y z a a' c : X} (hw : Comp r P w a)
    (hy : Comp r P y a') (hz : z ∈ cl r {w, y}) (hc : Comp r P z c) : c ∈ cl r {a, a'} := by
  intro x hx
  obtain ⟨hax, ha'x⟩ := mem_perp_pair.mp hx
  by_cases hxN : x ∈ N
  · exact S.sym _ _ (S.mem_right.mp hxN c hc.1)
  · obtain ⟨e, he⟩ := S.exists_comp hxN
    have h1 : r w e := (hw.2 e he.1).mpr (S.sym _ _ ((he.2 a hw.1).mp (S.sym _ _ hax)))
    have h2 : r y e := (hy.2 e he.1).mpr (S.sym _ _ ((he.2 a' hy.1).mp (S.sym _ _ ha'x)))
    have h3 : r c e := (hc.2 e he.1).mp (S.sym _ _ (hz e (mem_perp_pair.mpr ⟨h1, h2⟩)))
    exact (he.2 c hc.1).mpr (S.sym _ _ h3)

/-- Two distinct points with the same component in `P` span a line that meets `N`. -/
theorem exists_right_of_comp_eq (S : Split r P N) {k w a : X} (hkw : k ≠ w)
    (hk : Comp r P k a) (hw : Comp r P w a) : ∃ z ∈ cl r {k, w}, z ∈ N := by
  obtain ⟨z, hz, hza⟩ := S.meets k w a hkw
  rcases S.comp_of_mem_line hk.1 (under_of_comp hk) (under_of_comp hw) hz with h | h
  · exact ⟨z, hz, h⟩
  · exact absurd hza (S.not_rel_of_comp h)

/-- Let `a ∈ P`, and let `y` have component `b` in `N` and lie over `a` or in `N`. Then `a` is
the only point of the line `ay` orthogonal to `b`. -/
theorem eq_left_of_rel (S : Split r P N) {a y b k : X} (ha : a ∈ P) (hy : Under r P a y)
    (hb : Comp r N y b) (hk : k ∈ cl r {a, y}) (hkb : r k b) : k = a := by
  rcases S.symm.comp_of_mem_line hb.1 (S.symm.under_of_mem_right ha) (under_of_comp hb) hk
    with h | h
  · rcases S.comp_of_mem_line ha under_self hy hk with h' | h'
    · exact absurd h' (S.disj k h)
    · exact S.eq_of_mem_of_comp h h'
  · exact absurd hkb (S.symm.not_rel_of_comp h)

/-- A point with components `a` and `b`: `a` lies on the line through the point and `b`. -/
theorem left_mem_line_comp (S : Split r P N) {m a b : X} (ha : Comp r P m a)
    (hb : Comp r N m b) : a ∈ cl r {m, b} := by
  have hmb : m ≠ b := fun h => S.not_mem_right_of_comp ha (by rw [h]; exact hb.1)
  obtain ⟨z, hz, hzb⟩ := S.meets m b b hmb
  rcases S.symm.comp_of_mem_line hb.1 (under_of_comp hb) under_self hz with h | h
  · rcases S.comp_of_mem_line ha.1 (under_of_comp ha) (S.under_of_mem_right hb.1) hz
      with h' | h'
    · exact absurd h' (S.disj z h)
    · rw [← S.eq_of_mem_of_comp h h']; exact hz
  · exact absurd hzb (S.symm.not_rel_of_comp h)

/-- **Case: the line lies over one pair of components.** `m` has components `a`, `b`, and `y`
lies over them. -/
theorem sep_mixed (S : Split r P N) {m y a b : X} (ha : Comp r P m a) (hb : Comp r N m b)
    (hya : Under r P a y) (hyb : Under r N b y) : Sep r m y := by
  have hmP : m ∉ P := S.symm.not_mem_right_of_comp hb
  have hma : m ≠ a := fun h => hmP (by rw [h]; exact ha.1)
  -- `d` is orthogonal to `m`, but not to `a`, hence not to `b`.
  obtain ⟨d, hmd, hda⟩ := exists_sep S.pts hma
  have hdb : ¬ r d b := fun h =>
    hda (S.left_mem_line_comp ha hb d (mem_perp_pair.mpr ⟨hmd, S.sym _ _ h⟩))
  refine ⟨d, fun k hk hkd => ?_⟩
  by_contra hkm
  rcases S.comp_of_mem_line ha.1 (under_of_comp ha) hya hk with h1 | h1 <;>
  rcases S.symm.comp_of_mem_line hb.1 (under_of_comp hb) hyb hk with h2 | h2
  · exact S.disj k h2 h1
  · rw [S.symm.eq_of_mem_of_comp h1 h2] at hkd
    exact hdb (S.sym _ _ hkd)
  · rw [S.eq_of_mem_of_comp h2 h1] at hkd
    exact hda (S.sym _ _ hkd)
  · -- `k ≠ m` have the same components: then `b` lies on the line `km`, which is in `d⊥`.
    obtain ⟨z, hz, hzN⟩ := S.exists_right_of_comp_eq hkm h1 ha
    rcases S.symm.comp_of_mem_line hb.1 (under_of_comp h2) (under_of_comp hb) hz with h3 | h3
    · exact S.disj z h3 hzN
    · rw [S.symm.eq_of_mem_of_comp hzN h3] at hz
      exact hdb (hz d (mem_perp_pair.mpr ⟨hkd, hmd⟩))

/-- **Case: different components in `P`, and the line misses `N`.** -/
theorem sep_of_comp_ne (S : Split r P N) {w y a a' : X} (hw : Comp r P w a)
    (hy : Comp r P y a') (hne : a ≠ a') (hN : ∀ z ∈ cl r {w, y}, z ∉ N) : Sep r w y := by
  obtain ⟨d, hdP, had, ha'd⟩ := S.exists_sep_left hw.1 hy.1 hne
  refine ⟨d, fun k hk hkd => ?_⟩
  by_contra hkw
  obtain ⟨c, hc⟩ := S.exists_comp (hN k hk)
  have hcl := S.comp_mem_line hw hy hk hc
  have hca : c = a := S.eq_of_mem_line_of_rel hw.1 hy.1 hcl
    (S.sym _ _ ((hc.2 d hdP).mp hkd)) (S.sym _ _ had) (fun h => ha'd (S.sym _ _ h))
  rw [hca] at hc
  obtain ⟨z, hz, hzN⟩ := S.exists_right_of_comp_eq hkw hc hw
  exact hN z (line_subset (cl_cl S.sym _) hk (left_mem_line S.sym w y) hz) hzN

/-- The line through `c ∈ P` and a point `m ∉ P` whose component in `P` is not `c` misses `N`. -/
theorem not_right_of_left (S : Split r P N) {c m a : X} (hc : c ∈ P) (hm : Comp r P m a)
    (hne : c ≠ a) (hmP : m ∉ P) : ∀ z ∈ cl r {c, m}, z ∉ N := by
  intro z hz hzN
  obtain ⟨b, hb⟩ := S.symm.exists_comp hmP
  rcases S.symm.comp_of_mem_line hb.1 (S.symm.under_of_mem_right hc) (under_of_comp hb) hz
    with h | h
  · exact S.disj z h hzN
  rw [S.symm.eq_of_mem_of_comp hzN h] at hz
  -- A point `x` orthogonal to `c` and `m` but not to `b`.
  obtain ⟨e, heP, hce, hae⟩ := S.exists_sep_left hc hm.1 hne
  have heb : e ≠ b := fun h' => S.disj e heP (by rw [h']; exact hb.1)
  obtain ⟨x, hx, hxm⟩ := S.meets e b m heb
  have hcx : r c x := mem_perp_singleton.mp (line_subset (cl_perp S.sym {c})
    (mem_perp_singleton.mpr hce) (mem_perp_singleton.mpr (S.mem_right.mp hb.1 c hc)) hx)
  have hxb : r x b := hz x (mem_perp_pair.mpr ⟨hcx, S.sym _ _ hxm⟩)
  have hxe : x = e := S.eq_left_of_rel heP (S.under_of_mem_right hb.1) (comp_self hb.1) hx hxb
  rw [hxe] at hxm
  exact hae ((hm.2 e heP).mp (S.sym _ _ hxm))

/-- Two points with different components in `P`: a point of `N` on their line lies under the
component `b` of the first. -/
theorem under_of_mem_line (S : Split r P N) {w y a a' b z : X} (hwa : Comp r P w a)
    (hwb : Comp r N w b) (hya : Comp r P y a') (hne : a ≠ a') (hz : z ∈ cl r {w, y})
    (hzN : z ∈ N) : Under r N b z := by
  intro v hv hbv
  obtain ⟨u, huP, hau, ha'u⟩ := S.exists_sep_left hwa.1 hya.1 hne
  have huv : u ≠ v := fun h => S.disj u huP (by rw [h]; exact hv)
  -- `x` on the line `uv` is orthogonal to `y`, and to `w` because `u` and `v` are.
  obtain ⟨x, hx, hxy⟩ := S.meets u v y huv
  have hwx : r w x := mem_perp_singleton.mp (line_subset (cl_perp S.sym {w})
    (mem_perp_singleton.mpr ((hwa.2 u huP).mpr hau))
    (mem_perp_singleton.mpr ((hwb.2 v hv).mpr hbv)) hx)
  have hxz : r x z := hz x (mem_perp_pair.mpr ⟨hwx, S.sym _ _ hxy⟩)
  rcases S.symm.comp_of_mem_line hv (S.symm.under_of_mem_right huP) under_self hx with h | h
  · rcases S.comp_of_mem_line huP under_self (S.under_of_mem_right hv) hx with h' | h'
    · exact absurd h' (S.disj x h)
    · rw [S.eq_of_mem_of_comp h h'] at hxy
      exact absurd ((hya.2 u huP).mp (S.sym _ _ hxy)) ha'u
  · exact S.sym _ _ ((h.2 z hzN).mp hxz)

/-- Two points whose components differ in `P` and in `N`: their line misses `N`. -/
theorem not_right_of_ne (S : Split r P N) {w y a a' b b' : X} (hwa : Comp r P w a)
    (hwb : Comp r N w b) (hya : Comp r P y a') (hyb : Comp r N y b') (hne : a ≠ a')
    (hne' : b ≠ b') : ∀ z ∈ cl r {w, y}, z ∉ N := by
  intro z hz hzN
  have h1 : b = z := S.symm.eq_of_under hwb.1 hzN (S.under_of_mem_line hwa hwb hya hne hz hzN)
  have hz' : z ∈ cl r {y, w} := by rw [Set.pair_comm]; exact hz
  have h2 : b' = z :=
    S.symm.eq_of_under hyb.1 hzN (S.under_of_mem_line hya hyb hwa (Ne.symm hne) hz' hzN)
  exact hne' (h1.trans h2.symm)

/-- Two points with the same component `b` in `N` and different components in `P`: their line
misses `N`. -/
theorem not_right_of_eq (S : Split r P N) {w y a a' b : X} (hwa : Comp r P w a)
    (hwb : Comp r N w b) (hya : Comp r P y a') (hyb : Comp r N y b) (hne : a ≠ a') :
    ∀ z ∈ cl r {w, y}, z ∉ N := by
  intro z hz hzN
  rcases S.symm.comp_of_mem_line hwb.1 (under_of_comp hwb) (under_of_comp hyb) hz with h | h
  · exact S.disj z h hzN
  rw [S.symm.eq_of_mem_of_comp hzN h] at hz
  -- `x` on the line `ab` is orthogonal to `w`; it has components `a` and `b`.
  have hab : a ≠ b := fun h' => S.disj a hwa.1 (by rw [h']; exact hwb.1)
  obtain ⟨x, hx, hxw⟩ := S.meets a b w hab
  have hxb : Comp r N x b := by
    rcases S.symm.comp_of_mem_line hwb.1 (S.symm.under_of_mem_right hwa.1) under_self hx
      with h1 | h1
    · rcases S.comp_of_mem_line hwa.1 under_self (S.under_of_mem_right hwb.1) hx with h2 | h2
      · exact absurd h2 (S.disj x h1)
      · rw [S.eq_of_mem_of_comp h1 h2] at hxw
        exact absurd ((hwa.2 a hwa.1).mp (S.sym _ _ hxw)) (S.not_iso hwa.1)
    · exact h1
  have hxa : Comp r P x a := by
    rcases S.comp_of_mem_line hwa.1 under_self (S.under_of_mem_right hwb.1) hx with h2 | h2
    · rw [S.symm.eq_of_mem_of_comp h2 hxb] at hxw
      exact absurd ((hwb.2 b hwb.1).mp (S.sym _ _ hxw)) (S.symm.not_iso hwb.1)
    · exact h2
  -- `u ∈ P` is orthogonal to `a` but not to `a'`. A point `k` of the line `ux` is orthogonal
  -- to `y`; it is also orthogonal to `w`.
  obtain ⟨u, huP, hau, ha'u⟩ := S.exists_sep_left hwa.1 hya.1 hne
  have hux : u ≠ x := fun h' => S.symm.not_mem_right_of_comp hxb (by rw [← h']; exact huP)
  obtain ⟨k, hk, hky⟩ := S.meets u x y hux
  have hwk : r w k := mem_perp_singleton.mp (line_subset (cl_perp S.sym {w})
    (mem_perp_singleton.mpr ((hwa.2 u huP).mpr hau))
    (mem_perp_singleton.mpr (S.sym _ _ hxw)) hk)
  -- Since `b` lies on the line `wy`, the point `k` is orthogonal to `b`.
  have hkb : r k b := hz k (mem_perp_pair.mpr ⟨hwk, S.sym _ _ hky⟩)
  rcases S.symm.comp_of_mem_line hwb.1 (S.symm.under_of_mem_right huP) (under_of_comp hxb) hk
    with h1 | h1
  · -- `k ∈ P` lies on the line `ua` and in `a⊥`, so `k = u`; but `u` is not orthogonal to `y`.
    have hkl : k ∈ cl r {u, a} := S.comp_mem_line (comp_self huP) hxa hk (comp_self h1)
    have hak : r a k := (hwa.2 k h1).mp hwk
    rw [S.eq_of_mem_line_of_rel huP hwa.1 hkl hak hau (S.not_iso hwa.1)] at hky
    exact ha'u ((hya.2 u huP).mp (S.sym _ _ hky))
  · exact S.symm.not_rel_of_comp h1 hkb

/-- If some hyperplane meets the line `wy` in `w` only, then `w` lies on the line through any
other point `g` of the line and `y`. -/
theorem mem_of_sep (S : Split r P N) {w y g : X} (h : Sep r w y) (hg : g ∈ cl r {w, y})
    (hgy : g ≠ y) : w ∈ cl r {g, y} := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨k, hk, hkd⟩ := S.meets g y d hgy
  have hkL := line_subset (cl_cl S.sym _) hg (subset_cl S.sym _ (by simp)) hk
  rw [← hd k hkL hkd]; exact hk

/-- **Case `w ∈ P`, `y ∉ P`.** -/
theorem sep_left (S : Split r P N) {w y : X} (hw : w ∈ P) (hy : y ∉ P) : Sep r w y := by
  obtain ⟨b, hb⟩ := S.symm.exists_comp hy
  by_cases hu : Under r P w y
  · exact ⟨b, fun k hk hkb => S.eq_left_of_rel hw hu hb hk hkb⟩
  · have hyN : y ∉ N := fun h => hu (S.under_of_mem_right h)
    obtain ⟨a, ha⟩ := S.exists_comp hyN
    have hne : w ≠ a := fun h => hu (by rw [h]; exact under_of_comp ha)
    exact S.sep_of_comp_ne (comp_self hw) ha hne (S.not_right_of_left hw ha hne hy)

/-- **Case `w` has two components.** -/
theorem sep_of_comp (S : Split r P N) {w y a b : X} (ha : Comp r P w a) (hb : Comp r N w b) :
    Sep r w y := by
  have hwP : w ∉ P := S.symm.not_mem_right_of_comp hb
  have hwN : w ∉ N := S.not_mem_right_of_comp ha
  by_cases hyP : y ∈ P
  · by_cases hya : y = a
    · exact S.sep_mixed ha hb (by rw [hya]; exact under_self) (S.symm.under_of_mem_right hyP)
    · refine S.sep_of_comp_ne ha (comp_self hyP) (Ne.symm hya) fun z hz => ?_
      rw [Set.pair_comm] at hz
      exact S.not_right_of_left hyP ha hya hwP z hz
  by_cases hyN : y ∈ N
  · by_cases hyb : y = b
    · exact S.sep_mixed ha hb (S.under_of_mem_right hyN) (by rw [hyb]; exact under_self)
    · refine S.symm.sep_of_comp_ne hb (comp_self hyN) (Ne.symm hyb) fun z hz => ?_
      rw [Set.pair_comm] at hz
      exact S.symm.not_right_of_left hyN hb hyb hwN z hz
  obtain ⟨a', ha'⟩ := S.exists_comp hyN
  obtain ⟨b', hb'⟩ := S.symm.exists_comp hyP
  by_cases haa : a = a'
  · by_cases hbb : b = b'
    · exact S.sep_mixed ha hb (by rw [haa]; exact under_of_comp ha')
        (by rw [hbb]; exact under_of_comp hb')
    · rw [← haa] at ha'
      exact S.symm.sep_of_comp_ne hb hb' hbb (S.symm.not_right_of_eq hb ha hb' ha' hbb)
  · by_cases hbb : b = b'
    · rw [← hbb] at hb'
      exact S.sep_of_comp_ne ha ha' haa (S.not_right_of_eq ha hb ha' hb' haa)
    · exact S.sep_of_comp_ne ha ha' haa (S.not_right_of_ne ha hb ha' hb' haa hbb)

/-- The exchange rule for lines, from the symmetric form of the hypotheses. -/
theorem lineExchange (S : Split r P N) : LineExchange r := by
  intro w y g hg hgy
  by_cases hwy : w = y
  · rw [hwy, Set.pair_eq_singleton, S.pts y] at hg
    exact absurd (Set.mem_singleton_iff.mp hg) hgy
  by_cases hwP : w ∈ P
  · by_cases hyP : y ∈ P
    · exact S.lin_left hwP hyP hg hgy
    · exact S.mem_of_sep (S.sep_left hwP hyP) hg hgy
  by_cases hwN : w ∈ N
  · by_cases hyN : y ∈ N
    · exact S.symm.lin_left hwN hyN hg hgy
    · exact S.mem_of_sep (S.symm.sep_left hwN hyN) hg hgy
  obtain ⟨a, ha⟩ := S.exists_comp hwN
  obtain ⟨b, hb⟩ := S.symm.exists_comp hwP
  exact S.mem_of_sep (S.sep_of_comp ha hb) hg hgy

end Split

/-- **A splitting element makes the exchange rule for lines automatic.** Let points be closed
and let every line meet every hyperplane `p⊥`. If there is a closed set `P` such that `P` and
`P⊥` have no point in common (K1) and the orthomodular law holds below `P` and below `P⊥` (K2),
then the exchange rule for lines holds. Without such a `P` this is false
(`exists_not_lineExchange`). -/
theorem lineExchange_of_split (hs : Sym r) (h0 : PointsClosed r) (hH : MeetsHyperplanes r)
    {P : Set X} (hP : cl r P = P) (hK1 : ∀ x ∈ P, x ∉ perp r P)
    (hK2 : OrthomodularBelow r P) (hK2' : OrthomodularBelow r (perp r P)) : LineExchange r :=
  Split.lineExchange ⟨hs, h0, hH, rfl, hP, hK1, hK2, hK2'⟩

/-- Under the same hypotheses the exchange rule holds for all closed sets: the lattice of closed
sets has the covering law. -/
theorem exchange_of_split (hs : Sym r) (h0 : PointsClosed r) (hH : MeetsHyperplanes r)
    {P : Set X} (hP : cl r P = P) (hK1 : ∀ x ∈ P, x ∉ perp r P)
    (hK2 : OrthomodularBelow r P) (hK2' : OrthomodularBelow r (perp r P)) : Exchange r :=
  exchange_of_line hs hH (lineExchange_of_split hs h0 hH hP hK1 hK2 hK2')

/-- **The case without isotropic points.** If no point is orthogonal to itself, points are
closed, the closed sets satisfy the orthomodular law, and every line meets every hyperplane
`p⊥`, then the exchange rule holds: the lattice of closed sets has the covering law. This is
`exchange_of_split` for `P = X`. -/
theorem exchange_of_orthomodular (hs : Sym r) (h0 : PointsClosed r) (hH : MeetsHyperplanes r)
    (hirr : ∀ x, ¬ r x x) (hO : OrthomodularBelow r Set.univ) : Exchange r := by
  have hpu : perp r (Set.univ : Set X) = ∅ := by
    ext x
    constructor
    · intro hx; exact (hirr x (hx x (Set.mem_univ x))).elim
    · intro hx; simp at hx
  have hP : cl r (Set.univ : Set X) = Set.univ := by
    ext x
    constructor
    · intro _; exact Set.mem_univ x
    · intro _ y hy; rw [hpu] at hy; simp at hy
  refine exchange_of_split hs h0 hH hP (fun x _ hx => ?_) hO ?_
  · rw [hpu] at hx; simp at hx
  · intro A B hA _ hAB hBP
    rw [hpu] at hBP
    have hB' : B = ∅ := Set.subset_empty_iff.mp hBP
    have hA' : A = ∅ := Set.subset_empty_iff.mp (hAB.trans hBP)
    rw [hA'] at hA
    rw [hA', hB']
    simpa using hA

end Points

end KreinLattice
