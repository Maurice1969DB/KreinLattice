/-!
# Relative lattices and ordinary elements

A *relative lattice* is a complete lattice with an order-reversing involution `x ↦ x′`
(R1: `x′′ = x`; R2: `x ≤ y → y′ ≤ x′`). Unlike an orthocomplementation, `x ⋏ x′ = 0` is not
required; an atom `a` with `a ≤ a′` is called *isotropic*. This file uses only core Lean;
all notation is scoped to the namespace `KreinLattice`.

## Main definitions

* `RelLattice`: the relative lattice;
* `AC`: atomisticity and the covering law;
* `OMLbelow q`: the orthomodular law for `′` below `q`;
* `Ordinary q`: `q ⋏ q′ = 0` and the orthomodular law below `q`.

## Main results

* `no_isotropic_atom` (Lemma 2.3(1) of the paper): no isotropic atom lies below an ordinary
  element;
* `compl_ordinary`: if `p ⋏ p′ = 0` and the orthomodular law holds below `p′`, then `p′` is
  ordinary.
-/

namespace KreinLattice

universe u

/-- A complete lattice with `0` and a map `′` satisfying R1 and R2. It is *not* required that
`x ⋏ x′ = 0`. Binary meet and join are included as fields since they are used everywhere;
completeness is `sup_exists`. -/
class RelLattice (α : Type u) where
  rle : α → α → Prop
  rle_refl : ∀ a, rle a a
  rle_trans : ∀ a b c, rle a b → rle b c → rle a c
  rle_antisymm : ∀ a b, rle a b → rle b a → a = b
  meet : α → α → α
  join : α → α → α
  meet_rle_left : ∀ a b, rle (meet a b) a
  meet_rle_right : ∀ a b, rle (meet a b) b
  rle_meet : ∀ a b c, rle c a → rle c b → rle c (meet a b)
  rle_join_left : ∀ a b, rle a (join a b)
  rle_join_right : ∀ a b, rle b (join a b)
  join_rle : ∀ a b c, rle a c → rle b c → rle (join a b) c
  bot : α
  zero_rle : ∀ a, rle bot a
  compl : α → α
  /-- R1: `x′′ = x`. -/
  R1 : ∀ a, compl (compl a) = a
  /-- R2: `x ≤ y` implies `y′ ≤ x′`. -/
  R2 : ∀ a b, rle a b → rle (compl b) (compl a)
  /-- Completeness: every set (given as a predicate `S`) has a least upper bound. -/
  sup_exists : ∀ S : α → Prop,
    ∃ s, (∀ a, S a → rle a s) ∧ ∀ t, (∀ a, S a → rle a t) → rle s t

scoped infix:50 " ≼ " => RelLattice.rle
scoped infixl:70 " ⋏ " => RelLattice.meet
scoped infixl:65 " ⋎ " => RelLattice.join
scoped notation "𝟎" => RelLattice.bot
scoped postfix:max "′" => RelLattice.compl

open RelLattice

variable {α : Type u} [RelLattice α]

/-- An atom: nonzero, and everything below it is `0` or the atom itself. -/
def IsLatAtom (a : α) : Prop := a ≠ 𝟎 ∧ ∀ x, x ≼ a → x = 𝟎 ∨ x = a

/-- Atomisticity and the covering law. -/
class AC (α : Type u) [RelLattice α] : Prop where
  /-- Atomistic: if `x ≰ y`, some atom lies below `x` but not below `y`. -/
  atomistic : ∀ x y : α, ¬ x ≼ y → ∃ b, IsLatAtom b ∧ b ≼ x ∧ ¬ b ≼ y
  /-- Covering law: if the atom `p` is not below `x`, nothing lies strictly between `x` and
  `x ⋎ p`. -/
  covering : ∀ p x z : α, IsLatAtom p → ¬ p ≼ x → x ≼ z → z ≼ x ⋎ p → z = x ∨ z = x ⋎ p

/-- The orthomodular law for `′` below `q`: `x ≤ y ≤ q` implies `x ⋎ (y ⋏ x′) = y`. -/
def OMLbelow (q : α) : Prop :=
  ∀ x y : α, x ≼ y → y ≼ q → x ⋎ (y ⋏ x′) = y

/-- An ordinary element: `q ⋏ q′ = 0` and the orthomodular law holds below `q`. -/
def Ordinary (q : α) : Prop := q ⋏ q′ = 𝟎 ∧ OMLbelow q

/-! ### Basic lattice facts -/

/-- Only `0` lies below `0`. -/
theorem is_zero {a : α} (h : a ≼ 𝟎) : a = 𝟎 :=
  rle_antisymm a 𝟎 h (zero_rle a)

/-- The join is idempotent. -/
theorem join_self (a : α) : a ⋎ a = a :=
  rle_antisymm _ _ (join_rle _ _ _ (rle_refl a) (rle_refl a)) (rle_join_left a a)

/-- The meet is commutative. -/
theorem meet_comm' (a b : α) : a ⋏ b = b ⋏ a :=
  rle_antisymm _ _
    (rle_meet _ _ _ (meet_rle_right a b) (meet_rle_left a b))
    (rle_meet _ _ _ (meet_rle_right b a) (meet_rle_left b a))

/-- Orthogonality is symmetric: `a ≤ b′` implies `b ≤ a′`. -/
theorem orth_symm {a b : α} (h : a ≼ b′) : b ≼ a′ := by
  simpa only [R1] using R2 a (b′) h

/-! ### Lemma 2.3(1) -/

/-- **Lemma 2.3(1).** No isotropic atom lies below an ordinary element. -/
theorem no_isotropic_atom [AC α] {q a : α} (hq : Ordinary q)
    (ha : IsLatAtom a) (haq : a ≼ q) : ¬ a ≼ a′ := by
  intro hiso
  obtain ⟨hqq, homl⟩ := hq
  -- `q ≰ a′`, since otherwise `a ≤ q ⋏ q′ = 0`.
  have hq_not : ¬ q ≼ a′ := by
    intro hqa
    have h : a ≼ q ⋏ q′ := rle_meet _ _ _ haq (orth_symm hqa)
    rw [hqq] at h
    exact ha.1 (is_zero h)
  -- An atom `b ≤ q` with `b ≰ a′`; in particular `b ≰ a`.
  obtain ⟨b, hb, hbq, hba⟩ := AC.atomistic q (a′) hq_not
  have hb_not_a : ¬ b ≼ a := fun h => hba (rle_trans _ _ _ h hiso)
  -- By covering, `z = (a ⋎ b) ⋏ a′` equals `a`, because `z = a ⋎ b` would give `b ≤ a′`.
  have hz : (a ⋎ b) ⋏ a′ = a := by
    rcases AC.covering b a ((a ⋎ b) ⋏ a′) hb hb_not_a
      (rle_meet _ _ _ (rle_join_left a b) hiso) (meet_rle_left _ _) with h | h
    · exact h
    · refine absurd ?_ hba
      have : b ≼ (a ⋎ b) ⋏ a′ := by rw [h]; exact rle_join_right a b
      exact rle_trans _ _ _ this (meet_rle_right _ _)
  -- The orthomodular law for `a ≤ a ⋎ b` now gives `a = a ⋎ b`, so `b ≤ a`.
  have hom := homl a (a ⋎ b) (rle_join_left a b) (join_rle _ _ _ haq hbq)
  rw [hz, join_self] at hom
  exact hb_not_a (hom ▸ rle_join_right a b)

/-- If `p ⋏ p′ = 0` and the orthomodular law holds below `p′`, then `p′` is ordinary. -/
theorem compl_ordinary {p : α} (hk1 : p ⋏ p′ = 𝟎) (hp' : OMLbelow (p′)) :
    Ordinary (p′) :=
  ⟨by rw [R1, meet_comm']; exact hk1, hp'⟩

end KreinLattice
