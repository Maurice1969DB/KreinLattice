import KreinLattice.Lattice.Basic

/-!
# Reduction: the interval `[n, n′]`

Let `n` be an element with `n ≤ n′` (in a lattice of subspaces: a subspace on which the form
vanishes). The elements `x` with `n ≤ x ≤ n′` form the *interval* `[n, n′]`. In the
Gupta–Bleuler picture `n′` is the physical subspace, `n` its part of length zero, and the
interval is the lattice of the quotient `n′ / n`.

This file is pure lattice theory (no vectors).

## Main results

* `compl_mem_interval`: `′` maps the interval to itself.
* `Interval.relLattice`: the interval is again a `RelLattice`, with `n` as zero and the same
  `′`.
* `meet_compl_iff_noIsotropic`: `x ⋏ x′ = n` for all `x` in the interval iff every isotropic
  atom below `n′` lies below `n`.
* `noIsotropic_iff_maximal`: that holds iff `n` is a maximal isotropic element.
* `ordinaryBetween_iff`: the conditions `OrdinaryBetween n`, stated in the big lattice, say
  that the top of the interval lattice is ordinary there.

The orthomodular law in the interval needs the Krein space; see
`KreinLattice.Converse.Reduction`.
-/

namespace KreinLattice

open RelLattice

universe u

variable {α : Type u} [RelLattice α]

/-! ### The interval is closed under `′` -/

/-- **`′` maps the interval `[n, n′]` to itself**: from `n ≤ x ≤ n′` follows `n ≤ x′ ≤ n′`
(by R1 and R2). -/
theorem compl_mem_interval {n x : α} (h : n ≼ x ∧ x ≼ n′) : n ≼ x′ ∧ x′ ≼ n′ :=
  ⟨orth_symm h.2, R2 _ _ h.1⟩

/-- The interval `[n, n′]`: all `x` with `n ≤ x ≤ n′`. -/
abbrev Interval (n : α) : Type u := {x : α // n ≼ x ∧ x ≼ n′}

/-- **The interval `[n, n′]` is a `RelLattice`** when `n ≤ n′`: order, meet, join and `′` are
those of the big lattice, and the zero is `n`. -/
@[instance_reducible]
def Interval.relLattice (n : α) (hn : n ≼ n′) : RelLattice (Interval n) where
  rle x y := x.val ≼ y.val
  rle_refl x := rle_refl x.val
  rle_trans x y z := rle_trans x.val y.val z.val
  rle_antisymm x y h1 h2 := Subtype.ext (rle_antisymm x.val y.val h1 h2)
  meet x y := ⟨x.val ⋏ y.val, rle_meet _ _ _ x.2.1 y.2.1,
    rle_trans _ _ _ (meet_rle_left _ _) x.2.2⟩
  join x y := ⟨x.val ⋎ y.val, rle_trans _ _ _ x.2.1 (rle_join_left _ _),
    join_rle _ _ _ x.2.2 y.2.2⟩
  meet_rle_left x y := meet_rle_left x.val y.val
  meet_rle_right x y := meet_rle_right x.val y.val
  rle_meet x y z := rle_meet x.val y.val z.val
  rle_join_left x y := rle_join_left x.val y.val
  rle_join_right x y := rle_join_right x.val y.val
  join_rle x y z := join_rle x.val y.val z.val
  bot := ⟨n, rle_refl n, hn⟩
  zero_rle x := x.2.1
  compl x := ⟨x.val′, compl_mem_interval x.2⟩
  R1 x := Subtype.ext (R1 x.val)
  R2 x y h := R2 x.val y.val h
  sup_exists S := by
    -- the supremum in the big lattice of `n` together with the members of `S`
    obtain ⟨s, hs1, hs2⟩ := sup_exists (fun a : α => a = n ∨ ∃ h, S ⟨a, h⟩)
    have hns : n ≼ s := hs1 n (Or.inl rfl)
    have hsn : s ≼ n′ := hs2 (n′) (fun a ha => by
      rcases ha with rfl | ⟨h, -⟩
      · exact hn
      · exact h.2)
    refine ⟨⟨s, hns, hsn⟩, fun a ha => hs1 a.val (Or.inr ⟨a.2, ha⟩), fun t ht => ?_⟩
    refine hs2 t.val (fun a ha => ?_)
    rcases ha with rfl | ⟨h, hS⟩
    · exact t.2.1
    · exact ht ⟨a, h⟩ hS

/-- The top of the interval lattice: `n′`. -/
def Interval.top (n : α) (hn : n ≼ n′) : Interval n := ⟨n′, hn, rle_refl _⟩

/-! ### Conditions on the interval, stated in the big lattice -/

/-- The orthomodular law in the interval: `n ≤ x ≤ y ≤ n′` implies `x ⋎ (y ⋏ x′) = y`. -/
def OMLbetween (n : α) : Prop :=
  ∀ x y : α, n ≼ x → x ≼ y → y ≼ n′ → x ⋎ (y ⋏ x′) = y

/-- No overlap in the interval: `x ⋏ x′ = n` for all `n ≤ x ≤ n′`. -/
def NoOverlapBetween (n : α) : Prop :=
  ∀ x : α, n ≼ x → x ≼ n′ → x ⋏ x′ = n

/-- The interval `[n, n′]` is *ordinary* (an orthomodular lattice with orthocomplement `′`):
no overlap, and the orthomodular law. -/
def OrdinaryBetween (n : α) : Prop := NoOverlapBetween n ∧ OMLbetween n

/-- Every isotropic atom below `n′` lies below `n`. -/
def NoIsotropicBetween (n : α) : Prop :=
  ∀ a : α, IsLatAtom a → a ≼ n′ → a ≼ a′ → a ≼ n

/-- `OrdinaryBetween n` says exactly that, in the interval lattice, `x ⋏ x′ = 0` for every `x`
and the orthomodular law holds below the top. -/
theorem ordinaryBetween_iff (n : α) (hn : n ≼ n′) :
    letI := Interval.relLattice n hn
    OrdinaryBetween n ↔
      (∀ x : Interval n, x ⋏ x′ = 𝟎) ∧ OMLbelow (Interval.top n hn) := by
  letI := Interval.relLattice n hn
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x => Subtype.ext (h1 x.val x.2.1 x.2.2),
      fun x y hxy hy => Subtype.ext (h2 x.val y.val x.2.1 hxy hy)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx1 hx2 => congrArg Subtype.val (h1 ⟨x, hx1, hx2⟩), ?_⟩
    intro x y hnx hxy hy
    have hny : n ≼ y := rle_trans _ _ _ hnx hxy
    have hxn : x ≼ n′ := rle_trans _ _ _ hxy hy
    exact congrArg Subtype.val (h2 ⟨x, hnx, hxn⟩ ⟨y, hny, hy⟩ hxy hy)

/-! ### Overlap and isotropic atoms -/

/-- **No overlap in `[n, n′]` iff no isotropic atom below `n′` outside `n`.**

* If `a ≤ n′` is an isotropic atom, then `x = n ⋎ a` lies in the interval and `x ≤ x′`; so
  `x = x ⋏ x′ = n` and `a ≤ n`.
* Conversely, if `x ⋏ x′ ≰ n`, an atom `b ≤ x ⋏ x′` not below `n` (atomisticity) has
  `b ≤ x′ ≤ b′`, so it is isotropic and below `n′`. -/
theorem meet_compl_iff_noIsotropic [AC α] {n : α} (hn : n ≼ n′) :
    NoOverlapBetween n ↔ NoIsotropicBetween n := by
  constructor
  · intro h a _ han haa
    -- `x = n ⋎ a` lies in the interval
    have hx2 : n ⋎ a ≼ n′ := join_rle _ _ _ hn han
    -- `x ≤ x′`: both `n` and `a` are orthogonal to `n ⋎ a`
    have h1 : n ≼ (n ⋎ a)′ := orth_symm hx2
    have h2 : a ≼ (n ⋎ a)′ := orth_symm (join_rle _ _ _ (orth_symm han) haa)
    have hxx : n ⋎ a ≼ (n ⋎ a)′ := join_rle _ _ _ h1 h2
    -- hence `x = x ⋏ x′ = n`
    have hxn : n ⋎ a ≼ n := by
      have := rle_meet _ _ _ (rle_refl (n ⋎ a)) hxx
      rwa [h (n ⋎ a) (rle_join_left n a) hx2] at this
    exact rle_trans _ _ _ (rle_join_right n a) hxn
  · intro h x hnx hxn
    apply rle_antisymm
    · -- `x ⋏ x′ ≤ n`: otherwise an atom gives a contradiction
      apply Classical.byContradiction
      intro hnot
      obtain ⟨b, hb, hbx, hbn⟩ := AC.atomistic (x ⋏ x′) n hnot
      have hb1 : b ≼ x := rle_trans _ _ _ hbx (meet_rle_left _ _)
      have hb2 : b ≼ x′ := rle_trans _ _ _ hbx (meet_rle_right _ _)
      have hbb : b ≼ b′ := rle_trans _ _ _ hb2 (R2 _ _ hb1)
      exact hbn (h b hb (rle_trans _ _ _ hb1 hxn) hbb)
    · -- `n ≤ x ⋏ x′`
      exact rle_meet _ _ _ hnx (orth_symm hxn)

/-- `n` is a *maximal isotropic element*: every `m ≥ n` with `m ≤ m′` equals `n`. -/
def MaximalIsotropic (n : α) : Prop :=
  ∀ m : α, n ≼ m → m ≼ m′ → m ≼ n

/-- **No isotropic atom strictly between iff `n` is maximal isotropic.**

* If `m ≥ n` is isotropic and `m ≰ n`, an atom `b ≤ m` not below `n` is isotropic
  (`b ≤ m ≤ m′ ≤ b′`) and lies below `n′` (`m ≤ m′ ≤ n′`).
* Conversely, for an isotropic atom `a ≤ n′` the element `n ⋎ a` is isotropic and above `n`. -/
theorem noIsotropic_iff_maximal [AC α] {n : α} (hn : n ≼ n′) :
    NoIsotropicBetween n ↔ MaximalIsotropic n := by
  constructor
  · intro h m hnm hmm
    apply Classical.byContradiction
    intro hnot
    obtain ⟨b, hb, hbm, hbn⟩ := AC.atomistic m n hnot
    have hbb : b ≼ b′ := rle_trans _ _ _ (rle_trans _ _ _ hbm hmm) (R2 _ _ hbm)
    have hbn' : b ≼ n′ := rle_trans _ _ _ (rle_trans _ _ _ hbm hmm) (R2 _ _ hnm)
    exact hbn (h b hb hbn' hbb)
  · intro h a _ han haa
    have hx2 : n ⋎ a ≼ n′ := join_rle _ _ _ hn han
    have h1 : n ≼ (n ⋎ a)′ := orth_symm hx2
    have h2 : a ≼ (n ⋎ a)′ := orth_symm (join_rle _ _ _ (orth_symm han) haa)
    exact rle_trans _ _ _ (rle_join_right n a)
      (h (n ⋎ a) (rle_join_left n a) (join_rle _ _ _ h1 h2))

end KreinLattice
