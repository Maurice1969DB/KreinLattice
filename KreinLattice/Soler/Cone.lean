import KreinLattice.Soler.PrestelArchimedes
import KreinLattice.Soler.Ordering

/-!
# The lengths in ℝ(γ) lie in a semi-ordering

First half of Solèr's Lemma 6 (M. P. Solèr, Comm. Algebra 23 (1995)). For a symmetric scalar γ,
Solèr works in the field ℝ(γ). We use a slightly larger field that serves equally well:
`bicomm γ`, the symmetric x that commute with everything commuting with γ. It is a subfield of
D containing γ and all central symmetric scalars (hence ι(ℝ)), and it is commutative
(`bicomm_comm`), so it carries a Mathlib `Field` structure.

The lengths lying in `bicomm γ` form a quadratic module (`quadModule`): 1 is a length, lengths
are closed under addition (`length_add`), c²p = c·p·c* is a length (`length_smul`), and −1 is
not a length (`neg_one`). By `semi_exists` they lie in a semi-ordering (`semi_lengths`).

**Deviation from Solèr.** Solèr extends to an ordering, which needs that products of lengths are
lengths (his Corollary 7, based on his Lemma 3). For the Archimedean argument of Lemma 6 a
semi-ordering suffices, so Corollary 7 is not needed.
-/

namespace KreinLattice

namespace HForm

open KreinLattice.Orderings

section Bicom

variable {D : Type*} [DivisionRing D] [StarRing D]

/-- **The field at γ**: the symmetric scalars commuting with everything that commutes
with γ. -/
def bicomm (γ : D) : Subfield D where
  carrier := {x | star x = x ∧ ∀ y : D, Commute y γ → Commute y x}
  mul_mem' {a b} ha hb := by
    refine ⟨?_, fun y hy ↦ (ha.2 y hy).mul_right (hb.2 y hy)⟩
    -- b commutes with γ, so a commutes with b
    have hba : Commute b a := ha.2 b (hb.2 γ (Commute.refl γ)).symm
    rw [star_mul, ha.1, hb.1, hba.eq]
  one_mem' := ⟨star_one D, fun y _ ↦ Commute.one_right y⟩
  add_mem' {a b} ha hb :=
    ⟨by rw [star_add, ha.1, hb.1], fun y hy ↦ (ha.2 y hy).add_right (hb.2 y hy)⟩
  zero_mem' := ⟨star_zero D, fun y _ ↦ Commute.zero_right y⟩
  neg_mem' {a} ha := ⟨by rw [star_neg, ha.1], fun y hy ↦ (ha.2 y hy).neg_right⟩
  inv_mem' x hx := ⟨by rw [star_inv₀, hx.1], fun y hy ↦ (hx.2 y hy).inv_right₀⟩

/-- Membership in `bicomm γ`. -/
theorem mem_bicomm {γ x : D} :
    x ∈ bicomm γ ↔ star x = x ∧ ∀ y : D, Commute y γ → Commute y x := Iff.rfl

/-- **Elements of `bicomm γ` commute**: y commutes with γ (as γ commutes with itself), hence
x commutes with y. -/
theorem bicomm_comm {γ x y : D} (hx : x ∈ bicomm γ) (hy : y ∈ bicomm γ) : x * y = y * x :=
  ((mem_bicomm.1 hx).2 y ((mem_bicomm.1 hy).2 γ (Commute.refl γ)).symm).eq.symm

/-- `bicomm γ` is a field. -/
noncomputable instance (γ : D) : Field (bicomm γ) :=
  { (inferInstance : DivisionRing (bicomm γ)) with
    mul_comm := fun a b ↦ Subtype.ext (bicomm_comm a.property b.property) }

/-- A symmetric γ lies in `bicomm γ`. -/
theorem gamma_mem {γ : D} (hγ : star γ = γ) : γ ∈ bicomm γ := ⟨hγ, fun _ hy ↦ hy⟩

/-- Every symmetric central scalar lies in `bicomm γ`. -/
theorem central_mem (γ : D) {c : D} (hs : star c = c) (hc : ∀ x : D, Commute x c) :
    c ∈ bicomm γ := ⟨hs, fun y _ ↦ hc y⟩

/-- Elements of `bicomm γ` are symmetric. -/
theorem bicomm_star {γ : D} (x : bicomm γ) : star (x : D) = x := (mem_bicomm.1 x.property).1

end Bicom

section Lengths

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable {B : HForm D E}

/-- The lengths lying in `bicomm γ`. -/
def lengthsIn (B : HForm D E) (γ : D) : Set (bicomm γ) := {k | (k : D) ∈ B.Lengths}

namespace Prestel33

variable (A : Prestel33 B)

include A in
/-- **The lengths in `bicomm γ` form a quadratic module**: 1 = ⟨e₀, e₀⟩ is a length, sums of
lengths are lengths (`length_add`), c²p = c·p·c* is a length (`length_smul`, as c is symmetric
and commutes with p), and −1 is not a length (`neg_one`). -/
theorem quadModule (γ : D) : IsQuadModule (lengthsIn B γ) where
  add a ha b hb := A.length_add ha hb
  sq_mul c a ha := by
    change ((c : D) * c * a) ∈ B.Lengths
    have h := length_smul ha (c : D)
    rwa [bicomm_star c, mul_assoc, bicomm_comm a.property c.property, ← mul_assoc] at h
  one_mem := A.one_length
  neg_one h := A.neg_one h

include A in
/-- **The lengths in `bicomm γ` lie in a semi-ordering** (by Zorn's lemma, `semi_exists`). -/
theorem semi_lengths (γ : D) :
    ∃ S : Set (bicomm γ), lengthsIn B γ ⊆ S ∧ IsSemiOrdering S :=
  semi_exists (A.quadModule γ)

end Prestel33

end Lengths

end HForm

end KreinLattice
