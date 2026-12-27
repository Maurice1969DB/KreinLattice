import KreinLattice.Points.Exchange

/-!
# The exchange rule for lines does not follow from the other conditions

This file is not part of the paper. `Points/Exchange.lean` derives the exchange rule for closed
sets from two conditions on lines: `MeetsHyperplanes` (every line meets every hyperplane `p⊥`)
and `LineExchange` (the exchange rule for lines). Here we show that `LineExchange` cannot be left
out: there is a set of points with a symmetric orthogonality relation in which

* points are closed (`pointsClosed`),
* every line meets every hyperplane (`meetsHyperplanes`),
* every line has a third point (`thirdPoint`),
* but `LineExchange`, and hence `Exchange`, fails (`not_lineExchange`, `not_exchange`).

## The construction

We start with four points `w`, `y`, `g`, `x`, where `x` is orthogonal to `g` and `y`, and we
declare that `g` lies on the line through `w` and `y`. Then we add points freely: for all `a`,
`b`, `h` a point `meet a b h` on the line through `a` and `b` and orthogonal to `h`, and a point
`sep a b` that is orthogonal to `a`, to keep `a` and `b` apart. Two points are orthogonal only if
these rules force it (`Orth`).

What has to be proved is that the rules do not force too much. For this we give every point a
`rank` (the size of its name). The rules never make `w` orthogonal to a point of rank `0`, such
as `x`, and among the points of rank at most that of `sep a b` only `a` is orthogonal to it.

The construction is infinite. There is no finite example: see `lineExchange_of_finite` in
`Points/Finite.lean`. Nor is there an example with a splitting element as in a Krein lattice: see
`lineExchange_of_split` in `Points/Split.lean`.
-/

namespace KreinLattice

namespace Points

namespace Counterexample

/-- The points: four starting points, and freely added points. -/
inductive Pt : Type
  | w : Pt
  | y : Pt
  | g : Pt
  | x : Pt
  /-- a point on the line through `a` and `b`, orthogonal to `h` -/
  | meet (a b h : Pt) : Pt
  /-- a point orthogonal to `a`, to separate `a` from `b` -/
  | sep (a b : Pt) : Pt

open Pt

/-- The size of the name of a point. A new point has a larger rank than the points it is
made from. -/
def rank : Pt → ℕ
  | w => 0
  | y => 0
  | g => 0
  | x => 0
  | meet a b h => rank a + rank b + rank h + 1
  | sep a b => rank a + rank b + 1

/-- Orthogonality: the smallest symmetric relation that satisfies the rules. -/
inductive Orth : Pt → Pt → Prop
  | symm {p q : Pt} : Orth p q → Orth q p
  | xg : Orth x g
  | xy : Orth x y
  /-- `g` lies on the line through `w` and `y` -/
  | line_g {p : Pt} : Orth p w → Orth p y → Orth p g
  /-- `meet a b h` lies on the line through `a` and `b` -/
  | line_meet {a b p : Pt} (h : Pt) : a ≠ b → Orth p a → Orth p b → Orth p (meet a b h)
  | meet_orth (a b h : Pt) : Orth (meet a b h) h
  | sep_orth (a b : Pt) : Orth (sep a b) a

theorem sym : Sym Orth := fun _ _ h => h.symm

/-! ### The rules do not force too much -/

/-- A point orthogonal to `w` has positive rank. (Stated for both sides, for the induction.) -/
theorem rank_pos_of_orth {p q : Pt} (h : Orth p q) :
    (p = w → 0 < rank q) ∧ (q = w → 0 < rank p) := by
  induction h with
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | xg => exact ⟨nofun, nofun⟩
  | xy => exact ⟨nofun, nofun⟩
  | line_g _ _ ih _ =>
    -- `p = w` would be orthogonal to `w`, so `w` would have positive rank.
    exact ⟨fun hp => absurd (ih.1 hp) (lt_irrefl 0), nofun⟩
  | line_meet _ _ _ _ _ _ => exact ⟨fun _ => Nat.succ_pos _, nofun⟩
  | meet_orth _ _ _ => exact ⟨nofun, fun _ => Nat.succ_pos _⟩
  | sep_orth _ _ => exact ⟨nofun, fun _ => Nat.succ_pos _⟩

/-- `x` is not orthogonal to `w`. -/
theorem not_orth_x_w : ¬ Orth x w :=
  fun h => absurd ((rank_pos_of_orth h).2 rfl) (lt_irrefl 0)

/-- A point orthogonal to `sep a b` is `a` itself, or has a larger rank than `sep a b`.
(Stated for both sides, for the induction.) -/
theorem orth_sep_aux {p q : Pt} (h : Orth p q) (a b : Pt) :
    (p = sep a b → q = a ∨ rank (sep a b) < rank q) ∧
      (q = sep a b → p = a ∨ rank (sep a b) < rank p) := by
  induction h with
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | xg => exact ⟨nofun, nofun⟩
  | xy => exact ⟨nofun, nofun⟩
  | line_g _ _ ihw ihy =>
    refine ⟨fun hp => ?_, nofun⟩
    -- `w` and `y` have rank `0`, so both would be equal to `a`.
    rcases ihw.1 hp with hw | hw
    · rcases ihy.1 hp with hy | hy
      · exact absurd (hw.trans hy.symm) nofun
      · exact absurd hy (Nat.not_lt_zero _)
    · exact absurd hw (Nat.not_lt_zero _)
  | @line_meet c d _ e hcd _ _ ihc ihd =>
    refine ⟨fun hp => Or.inr ?_, nofun⟩
    -- `c ≠ d`, so one of them is not `a` and has a larger rank; `meet c d e` is larger still.
    have hr : rank (meet c d e) = rank c + rank d + rank e + 1 := rfl
    rcases ihc.1 hp with hc | hc
    · rcases ihd.1 hp with hd | hd
      · exact absurd (hc.trans hd.symm) hcd
      · omega
    · omega
  | meet_orth c d e =>
    refine ⟨nofun, fun hq => Or.inr ?_⟩
    have hr : rank (meet c d e) = rank c + rank d + rank e + 1 := rfl
    rw [← hq]
    omega
  | sep_orth c d =>
    constructor
    · intro hp
      cases hp
      exact Or.inl rfl
    · intro hq
      have hr : rank (sep c d) = rank c + rank d + 1 := rfl
      rw [← hq]
      exact Or.inr (by omega)

/-- `sep a b` separates: it is not orthogonal to `b`, if `b ≠ a`. -/
theorem not_orth_sep {a b : Pt} (hab : b ≠ a) : ¬ Orth (sep a b) b := by
  intro h
  have hr : rank (sep a b) = rank a + rank b + 1 := rfl
  rcases (orth_sep_aux h a b).1 rfl with h1 | h1
  · exact hab h1
  · omega

/-! ### The conditions -/

/-- `meet a b h` lies on the line through `a` and `b`. -/
theorem meet_mem_line {a b : Pt} (hab : a ≠ b) (h : Pt) : meet a b h ∈ cl Orth {a, b} := by
  intro p hp
  have hp' := mem_perp_pair.mp hp
  exact Orth.line_meet h hab hp'.1.symm hp'.2.symm

/-- Points are closed. -/
theorem pointsClosed : PointsClosed Orth := by
  intro a
  refine Set.Subset.antisymm ?_ (subset_cl sym _)
  intro b hb
  by_contra hba
  -- `sep a b` is orthogonal to `a`, so it would be orthogonal to `b`.
  refine not_orth_sep hba (hb (sep a b) ?_)
  intro c hc
  rw [Set.mem_singleton_iff.mp hc]
  exact (Orth.sep_orth a b).symm

/-- Every line meets every hyperplane. -/
theorem meetsHyperplanes : MeetsHyperplanes Orth :=
  fun a b p hab => ⟨meet a b p, meet_mem_line hab p, Orth.meet_orth a b p⟩

/-- Every line has a third point. -/
theorem thirdPoint (a b : Pt) (hab : a ≠ b) : ∃ c ∈ cl Orth {a, b}, c ≠ a ∧ c ≠ b := by
  have hr : rank (meet a b a) = rank a + rank b + rank a + 1 := rfl
  refine ⟨meet a b a, meet_mem_line hab a, fun h => ?_, fun h => ?_⟩
  · rw [h] at hr; omega
  · rw [h] at hr; omega

/-- The exchange rule for lines fails: `g` lies on the line through `w` and `y`, but `w` does not
lie on the line through `g` and `y`, because `x` is orthogonal to `g` and `y` and not to `w`. -/
theorem not_lineExchange : ¬ LineExchange Orth := by
  intro hL
  have hg : g ∈ cl Orth {w, y} := by
    intro p hp
    have hp' := mem_perp_pair.mp hp
    exact Orth.line_g hp'.1.symm hp'.2.symm
  have hw : w ∈ cl Orth {g, y} := hL w y g hg nofun
  exact not_orth_x_w (hw x (mem_perp_pair.mpr ⟨Orth.xg.symm, Orth.xy.symm⟩))

/-- Hence the exchange rule for closed sets fails as well. -/
theorem not_exchange : ¬ Exchange Orth :=
  fun h => not_lineExchange (lineExchange_of_exchange pointsClosed h)

end Counterexample

/-- **The exchange rule for lines is needed.** There is a symmetric relation for which points are
closed, every line meets every hyperplane and every line has a third point, but for which the
exchange rule fails, for lines and for closed sets. -/
theorem exists_not_lineExchange :
    ∃ (X : Type) (r : X → X → Prop), Sym r ∧ PointsClosed r ∧ MeetsHyperplanes r ∧
      (∀ a b : X, a ≠ b → ∃ c ∈ cl r {a, b}, c ≠ a ∧ c ≠ b) ∧
      ¬ LineExchange r ∧ ¬ Exchange r :=
  ⟨Counterexample.Pt, Counterexample.Orth, Counterexample.sym, Counterexample.pointsClosed,
    Counterexample.meetsHyperplanes, Counterexample.thirdPoint,
    Counterexample.not_lineExchange, Counterexample.not_exchange⟩

end Points

end KreinLattice
