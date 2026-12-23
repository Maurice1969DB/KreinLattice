import KreinLattice.Lattice.KreinLattice

/-!
# Harmonic conjugates and Solèr sequences

The harmonic conjugate of `c` with respect to `a` and `b` (three collinear points) is built by
the quadrangle construction (Holland 1995, §3, Theorem 3.7):

* choose a point `r` off the line `a ⋎ b` and a point `s` on the line `r ⋎ c`, `s ≠ r, c`;
* `e := (b ⋎ s) ⋏ (a ⋎ r)` and `f := (a ⋎ s) ⋏ (b ⋎ r)`;
* `d := (e ⋎ f) ⋏ (a ⋎ b)`.

The opposite sides of the quadrangle `r, s, e, f` meet in `a, b, c, d`. In vectors: if
`a = Fx`, `b = Fy` and `c = F(x + y)`, then `d = F(x − y)`. Independence of the auxiliary points
is the property `HarmIndep`, proved via Desargues in `KreinLattice.Lattice.Harmonic`.

With harmonic conjugates we define axiom (K3), the Solèr sequence, and `KreinLatticeK3`.
-/

namespace KreinLattice

open RelLattice

universe v

variable {α : Type v} [RelLattice α]

/-! ### The quadrangle construction -/

/-- Three distinct atoms `a, b, c` with `c` on the line `a ⋎ b`. -/
def OnLine (a b c : α) : Prop :=
  IsLatAtom a ∧ IsLatAtom b ∧ IsLatAtom c ∧ a ≠ b ∧ c ≼ a ⋎ b ∧ c ≠ a ∧ c ≠ b

/-- Admissible auxiliary points for the line `a ⋎ b` and the point `c`: `r` is an atom off the
line, `s` is an atom on the line `r ⋎ c` different from `r` and `c`. -/
def AuxPoints (a b c r s : α) : Prop :=
  IsLatAtom r ∧ ¬ r ≼ a ⋎ b ∧ IsLatAtom s ∧ s ≼ r ⋎ c ∧ s ≠ r ∧ s ≠ c

/-- Corner `e` of the quadrangle: the intersection of the lines `b s` and `a r`. -/
def cornerE (a b r s : α) : α := (b ⋎ s) ⋏ (a ⋎ r)

/-- Corner `f` of the quadrangle: the intersection of the lines `a s` and `b r`. -/
def cornerF (a b r s : α) : α := (a ⋎ s) ⋏ (b ⋎ r)

/-- The **harmonic conjugate** with respect to `a` and `b`, built with the auxiliary points
`r` and `s`: the intersection of the line `e f` with the line `a b`. The point `c` does not occur
in the formula; it only constrains `s`. -/
def harm (a b r s : α) : α := (cornerE a b r s ⋎ cornerF a b r s) ⋏ (a ⋎ b)

/-- The harmonic conjugate lies on the line `a ⋎ b`. -/
theorem harm_on_line (a b r s : α) : harm a b r s ≼ a ⋎ b :=
  meet_rle_right _ _

/-- **Independence of the auxiliary points** (Holland 1995, §3, Theorem 3.7): any two admissible
choices of auxiliary points give the same harmonic conjugate. -/
def HarmIndep (α : Type v) [RelLattice α] : Prop :=
  ∀ a b c r s r₂ s₂ : α, OnLine a b c →
    AuxPoints a b c r s → AuxPoints a b c r₂ s₂ → harm a b r s = harm a b r₂ s₂

/-! ### Solèr sequences (K3) -/

/-- **Solèr sequence below `q`.** Pairwise orthogonal atoms `aₙ ≤ q` and, for each `n`, an atom
`cₙ` on the line `aₙ ⋎ aₙ₊₁`, different from both, whose harmonic conjugate is
`cₙ′ ⋏ (aₙ ⋎ aₙ₊₁)`, the point of the line orthogonal to `cₙ`. In vectors: `aₙ = F eₙ` with
`[eₙ, eₙ] = [eₙ₊₁, eₙ₊₁]`. The condition is required for every admissible choice of auxiliary
points. -/
structure SolerSeq (q : α) where
  /-- The atoms `aₙ`. -/
  a : Nat → α
  /-- The atoms `cₙ`. -/
  c : Nat → α
  a_atom : ∀ n, IsLatAtom (a n)
  a_le : ∀ n, a n ≼ q
  /-- Distinct `aᵢ` and `aⱼ` are orthogonal. -/
  orth : ∀ i j, i ≠ j → a i ≼ (a j)′
  /-- `cₙ` lies on the line `aₙ ⋎ aₙ₊₁`, different from `aₙ` and `aₙ₊₁`. -/
  c_on_line : ∀ n, OnLine (a n) (a (n + 1)) (c n)
  /-- The harmonic conjugate of `cₙ` is `cₙ′ ⋏ (aₙ ⋎ aₙ₊₁)`. -/
  harmonic_conj : ∀ n r s, AuxPoints (a n) (a (n + 1)) (c n) r s →
    harm (a n) (a (n + 1)) r s = (c n)′ ⋏ (a n ⋎ a (n + 1))

/-- The atoms of a Solèr sequence below an ordinary `q` are pairwise distinct: `aᵢ = aⱼ` with
`i ≠ j` would give an isotropic atom below `q`, excluded by Lemma 2.3(1). -/
theorem SolerSeq.distinct [AC α] {q : α} (hq : Ordinary q) (S : SolerSeq q)
    {i j : Nat} (hij : i ≠ j) : S.a i ≠ S.a j := by
  intro heq
  have h := S.orth i j hij
  rw [← heq] at h
  exact no_isotropic_atom hq (S.a_atom i) (S.a_le i) h

/-! ### Krein lattices -/

/-- **Krein lattice:** K1 and K2 (`KreinLattice`) together with a Solèr sequence below `p`. -/
structure KreinLatticeK3 (α : Type v) [RelLattice α] extends KreinLattice α where
  /-- K3: a Solèr sequence below `p`. -/
  soler : SolerSeq p

/-- In a Krein lattice the atoms of the Solèr sequence are pairwise distinct. -/
theorem KreinLatticeK3.soler_distinct [AC α] (K : KreinLatticeK3 α)
    {i j : Nat} (hij : i ≠ j) : K.soler.a i ≠ K.soler.a j :=
  K.soler.distinct K.toKreinLattice.p_ordinary hij

end KreinLattice
