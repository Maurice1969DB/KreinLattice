import Mathlib.Data.Set.Insert
import Mathlib.Tactic

/-!
# Points and orthogonality: the exchange rule from two three-point conditions

This file is not part of the paper. It concerns the formulation of the main theorem in terms of
points and an orthogonality relation only: a type `X` with a symmetric relation `r` (`Sym`), where
`r a a` is allowed (an *isotropic* point).

For a set `A` of points, `perp r A` is the set of points orthogonal to all of `A`, and
`cl r A = perp r (perp r A)` is its closure. The *exchange rule* (`Exchange`) for closed sets is
the covering law of the lattice of closed sets. It is a condition on all closed sets at once.
We show that it follows from two conditions on three points:

* `MeetsHyperplanes`: every line `cl {w, y}` contains a point orthogonal to any given point `p`;
* `LineExchange`: the exchange rule for lines.

## Main results

* `exchange_of_line`: `MeetsHyperplanes` and `LineExchange` imply `Exchange`;
* `lineExchange_of_exchange`, `meetsHyperplanes_of_exchange`: the converse, if points are closed;
* `exchange_iff`: the equivalence.

Unlike the linearity condition for orthosets (Korbelář, Paseka and Vetterlein), the condition
`MeetsHyperplanes` does not ask for a *new* point on the line, so it also holds at isotropic
points.

## Source

This is not a new result. `MeetsHyperplanes` is axiom (O3) of an orthogeometry in C.-A. Faure and
A. Frölicher, *Modern Projective Geometry* (Kluwer, 2000), Definition 14.1.1, where points
orthogonal to themselves (null points) are allowed. The proof of `exchange_of_line` is the proof
of their Proposition 14.2.5 (the closure of a closed subspace and a point is their join). The
difference is that they start from a projective geometry, whereas here the lines are the sets
`cl {a, b}` and only the exchange rule for lines is assumed.
-/

namespace KreinLattice

namespace Points

variable {X : Type*} (r : X → X → Prop)

/-- The points orthogonal to every point of `A`. -/
def perp (A : Set X) : Set X := {x | ∀ a ∈ A, r a x}

/-- The closure of `A`: the points orthogonal to everything that is orthogonal to `A`. -/
def cl (A : Set X) : Set X := perp r (perp r A)

/-- The relation is symmetric. -/
def Sym : Prop := ∀ a b : X, r a b → r b a

/-- Points are closed: `{a}⊥⊥ = {a}`. -/
def PointsClosed : Prop := ∀ a : X, cl r {a} = {a}

/-- Every line meets every hyperplane `p⊥`: for distinct `w`, `y` and any point `p`, the line
through `w` and `y` contains a point orthogonal to `p`. -/
def MeetsHyperplanes : Prop :=
  ∀ w y p : X, w ≠ y → ∃ g ∈ cl r {w, y}, r g p

/-- The exchange rule for lines: if `g` lies on the line through `w` and `y` and `g ≠ y`, then
`w` lies on the line through `g` and `y`. -/
def LineExchange : Prop :=
  ∀ w y g : X, g ∈ cl r {w, y} → g ≠ y → w ∈ cl r {g, y}

/-- The exchange rule for closed sets (the covering law): if `A` is closed and `q` lies in the
closure of `A ∪ {p}` but not in `A`, then `p` lies in the closure of `A ∪ {q}`. -/
def Exchange : Prop :=
  ∀ (A : Set X) (p q : X), cl r A = A → q ∈ cl r (insert p A) → q ∉ A → p ∈ cl r (insert q A)

/-- A larger set has a smaller orthogonal set. -/
theorem perp_anti {A B : Set X} (h : A ⊆ B) : perp r B ⊆ perp r A :=
  fun _ hx a ha => hx a (h ha)

/-- The closure is monotone. -/
theorem cl_mono {A B : Set X} (h : A ⊆ B) : cl r A ⊆ cl r B :=
  perp_anti r (perp_anti r h)

variable {r}

/-- A set lies in its closure. -/
theorem subset_cl (hs : Sym r) (A : Set X) : A ⊆ cl r A :=
  fun a ha _ hx => hs _ _ (hx a ha)

/-- Three times `⊥` is once `⊥`. -/
theorem perp_cl (hs : Sym r) (A : Set X) : perp r (cl r A) = perp r A :=
  Set.Subset.antisymm (perp_anti r (subset_cl hs A)) (subset_cl hs (perp r A))

/-- An orthogonal set is closed. -/
theorem cl_perp (hs : Sym r) (A : Set X) : cl r (perp r A) = perp r A :=
  perp_cl hs A

/-- A closure is closed. -/
theorem cl_cl (hs : Sym r) (A : Set X) : cl r (cl r A) = cl r A :=
  congrArg (perp r) (perp_cl hs A)

/-- `x` is orthogonal to `A ∪ {p}` iff it is orthogonal to `p` and to `A`. -/
theorem mem_perp_insert {A : Set X} {p x : X} :
    x ∈ perp r (insert p A) ↔ r p x ∧ x ∈ perp r A := by
  constructor
  · intro h
    exact ⟨h p (Set.mem_insert _ _), fun a ha => h a (Set.mem_insert_of_mem _ ha)⟩
  · rintro ⟨h1, h2⟩ a ha
    rcases Set.mem_insert_iff.mp ha with h | h
    · rw [h]; exact h1
    · exact h2 a h

/-- `x` is orthogonal to the pair `{a, b}` iff it is orthogonal to both. -/
theorem mem_perp_pair {a b x : X} : x ∈ perp r {a, b} ↔ r a x ∧ r b x := by
  constructor
  · intro h
    exact ⟨h a (Set.mem_insert _ _), h b (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  · rintro ⟨h1, h2⟩ c hc
    rcases Set.mem_insert_iff.mp hc with h | h
    · rw [h]; exact h1
    · rw [Set.mem_singleton_iff.mp h]; exact h2

/-- A closed set that contains `a` and `b` contains the line through them. -/
theorem line_subset {A : Set X} (hA : cl r A = A) {a b : X}
    (ha : a ∈ A) (hb : b ∈ A) : cl r {a, b} ⊆ A := by
  have h : cl r {a, b} ⊆ cl r A := cl_mono r (by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with h | h
    · rw [h]; exact ha
    · rw [Set.mem_singleton_iff.mp h]; exact hb)
  rw [hA] at h
  exact h

/-- **Key step.** Let `A` be closed and let `y` be orthogonal to `A`. Under `MeetsHyperplanes`
and `LineExchange`, the part of the closure of `A ∪ {p}` that is orthogonal to `y` is `A`
itself: `A` is a hyperplane section of `(A ∪ {p})⊥⊥`. Here `y` is not orthogonal to `p`. -/
theorem mem_of_mem_cl_insert (hs : Sym r) (hH : MeetsHyperplanes r) (hL : LineExchange r)
    {A : Set X} (hA : cl r A = A) {p y : X} (hyA : y ∈ perp r A) (hyp : ¬ r y p)
    {x : X} (hx : x ∈ cl r (insert p A)) (hyx : r y x) : x ∈ A := by
  rw [← hA]
  -- We show that `x` is orthogonal to every `w` that is orthogonal to `A`.
  change ∀ w ∈ perp r A, r w x
  intro w hw
  by_cases hwy : w = y
  · rw [hwy]; exact hyx
  · -- On the line through `w` and `y` there is a point `g` orthogonal to `p`.
    obtain ⟨g, hg, hgp⟩ := hH w y p hwy
    -- `g` is orthogonal to `A`, because `A⊥` is closed and contains `w` and `y`.
    have hgA : g ∈ perp r A := line_subset (cl_perp hs A) hw hyA hg
    -- So `g` is orthogonal to `A ∪ {p}`, hence to `x`.
    have hgB : g ∈ perp r (insert p A) := mem_perp_insert.mpr ⟨hs _ _ hgp, hgA⟩
    have hgx : r g x := hx g hgB
    -- `g ≠ y`, because `y` is not orthogonal to `p`.
    have hgy : g ≠ y := by
      intro h
      rw [h] at hgp
      exact hyp hgp
    -- By the exchange rule for lines, `w` lies on the line through `g` and `y`.
    have hw' : w ∈ cl r {g, y} := hL w y g hg hgy
    -- `x` is orthogonal to `g` and `y`, hence to `w`.
    exact hs _ _ (hw' x (mem_perp_pair.mpr ⟨hgx, hyx⟩))

/-- **The exchange rule from two three-point conditions.** If every line meets every hyperplane
`p⊥` and the exchange rule holds for lines, then the exchange rule holds for all closed sets.
Points need not be closed, and isotropic points are allowed. -/
theorem exchange_of_line (hs : Sym r) (hH : MeetsHyperplanes r) (hL : LineExchange r) :
    Exchange r := by
  intro A p q hA hq hqA
  -- `p` is not in `A`: otherwise `q` would be in `A`.
  have hpA : p ∉ A := by
    intro hp
    rw [Set.insert_eq_of_mem hp, hA] at hq
    exact hqA hq
  -- Step 1: some `y` is orthogonal to `A` but not to `p`.
  have hy : ∃ y ∈ perp r A, ¬ r y p := by
    by_contra h
    push Not at h
    apply hpA
    rw [← hA]
    exact h
  obtain ⟨y, hyA, hyp⟩ := hy
  by_cases hqp : q = p
  · rw [hqp]; exact subset_cl hs _ (Set.mem_insert _ _)
  · -- Steps 2 and 3 (`mem_of_mem_cl_insert`): `q ∉ A`, so `q` is not orthogonal to `y`.
    have hyq : ¬ r y q := fun h => hqA (mem_of_mem_cl_insert hs hH hL hA hyA hyp hq h)
    -- Step 4: on the line through `p` and `q` there is a point `g` orthogonal to `y`.
    obtain ⟨g, hg, hgy⟩ := hH p q y (Ne.symm hqp)
    -- `g` lies in the closure of `A ∪ {p}`, and is orthogonal to `y`: so `g ∈ A`.
    have hgB : g ∈ cl r (insert p A) :=
      line_subset (cl_cl hs _) (subset_cl hs _ (Set.mem_insert _ _)) hq hg
    have hgA : g ∈ A := mem_of_mem_cl_insert hs hH hL hA hyA hyp hgB (hs _ _ hgy)
    -- `g ≠ q`, because `q ∉ A`.
    have hgq : g ≠ q := fun h => hqA (h ▸ hgA)
    -- By the exchange rule for lines, `p` lies on the line through `g` and `q`.
    have hp' : p ∈ cl r {g, q} := hL p q g hg hgq
    -- That line lies in the closure of `A ∪ {q}`.
    exact line_subset (cl_cl hs _) (subset_cl hs _ (Set.mem_insert_of_mem _ hgA))
      (subset_cl hs _ (Set.mem_insert _ _)) hp'

/-- If points are closed, the exchange rule for lines is a special case of the exchange rule. -/
theorem lineExchange_of_exchange (h0 : PointsClosed r) (h1 : Exchange r) : LineExchange r := by
  intro w y g hg hgy
  exact h1 {y} w g (h0 y) hg (fun h => hgy (Set.mem_singleton_iff.mp h))

/-- If points are closed, the exchange rule implies that every line meets every hyperplane. -/
theorem meetsHyperplanes_of_exchange (hs : Sym r) (h0 : PointsClosed r)
    (h1 : Exchange r) : MeetsHyperplanes r := by
  intro w y p hwy
  by_contra hne
  push Not at hne
  -- Since `{w}` is closed and `y ≠ w`, some `q` is orthogonal to `w` but not to `y`.
  have hq : ∃ q ∈ perp r {w}, ¬ r q y := by
    by_contra h
    push Not at h
    have hy : y ∈ cl r {w} := h
    rw [h0 w, Set.mem_singleton_iff] at hy
    exact hwy hy.symm
  obtain ⟨q, hqw, hqy⟩ := hq
  -- Let `K = {w, y}⊥`. It is closed, and `q ∉ K`.
  have hqK : q ∉ perp r {w, y} := fun h => hqy (hs _ _ (mem_perp_pair.mp h).2)
  -- Nothing is orthogonal to `K ∪ {p}`, so its closure is everything; in particular `q`.
  have hqB : q ∈ cl r (insert p (perp r {w, y})) := by
    intro a ha
    exact absurd (hs _ _ (mem_perp_insert.mp ha).1) (hne a (mem_perp_insert.mp ha).2)
  -- By the exchange rule, `p` lies in the closure of `K ∪ {q}`.
  have hp := h1 (perp r {w, y}) p q (cl_perp hs _) hqB hqK
  -- But `w` is orthogonal to `K ∪ {q}`, so `w` is orthogonal to `p`: a contradiction.
  have hw : w ∈ cl r {w, y} := subset_cl hs _ (Set.mem_insert _ _)
  have hwq : w ∈ perp r (insert q (perp r {w, y})) :=
    mem_perp_insert.mpr ⟨hs _ _ (hqw w (Set.mem_singleton _)), hw⟩
  exact hne w hw (hp w hwq)

/-- **The exchange rule in three points.** If points are closed, the exchange rule for closed
sets is equivalent to: every line meets every hyperplane `p⊥`, and the exchange rule holds for
lines. -/
theorem exchange_iff (hs : Sym r) (h0 : PointsClosed r) :
    Exchange r ↔ MeetsHyperplanes r ∧ LineExchange r :=
  ⟨fun h => ⟨meetsHyperplanes_of_exchange hs h0 h, lineExchange_of_exchange h0 h⟩,
    fun h => exchange_of_line hs h.1 h.2⟩

end Points

end KreinLattice
