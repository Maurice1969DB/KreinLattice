import Mathlib

/-!
# Quadratic modules extend to semi-orderings

Pure field theory, used in Solèr's Lemma 6 for the field ℝ(γ). In a field K:
* a **quadratic module** U ⊆ K contains 1, is closed under addition and under multiplication by
  squares, and does not contain −1 (`IsQuadModule`);
* a **semi-ordering** is a quadratic module with U ∪ −U = K (`IsSemiOrdering`);
* `semi_exists`: every quadratic module lies in a semi-ordering. By Zorn take a maximal one; if
  neither a nor −a were in it, U + a·Σ (Σ the sums of squares) would be larger;
* `IsSemiOrdering.anti`: if a and −a both lie in a semi-ordering, then a = 0.

Mathlib has related notions (`RingPreordering`, `IsOrdering`) but not this extension result.

**Deviation from Solèr.** Solèr works with an ordering of ℝ(γ). Proving that the lengths are
closed under products (Solèr's Corollary 7) is much harder than closure under addition and under
multiplication by squares (`length_add`, `length_smul`), and a semi-ordering is enough for
Lemma 6.
-/

namespace KreinLattice

namespace Orderings

variable {K : Type*} [Field K]

/-! ### Quadratic modules and semi-orderings -/

/-- A **quadratic module**: contains 1, is closed under addition and under multiplication by
squares, and does not contain −1. -/
structure IsQuadModule (U : Set K) : Prop where
  /-- Closed under addition. -/
  add : ∀ a ∈ U, ∀ b ∈ U, a + b ∈ U
  /-- Closed under multiplication by a square. -/
  sq_mul : ∀ c : K, ∀ a ∈ U, c * c * a ∈ U
  /-- Contains 1. -/
  one_mem : (1 : K) ∈ U
  /-- Does not contain −1. -/
  neg_one : (-1 : K) ∉ U

/-- A **semi-ordering**: a quadratic module containing a or −a for every a. -/
structure IsSemiOrdering (U : Set K) : Prop extends IsQuadModule U where
  /-- a or −a is positive. -/
  total : ∀ a : K, a ∈ U ∨ -a ∈ U

namespace IsQuadModule

variable {U : Set K}

/-- Squares lie in a quadratic module: c² = c·c·1. -/
theorem sq_mem (hU : IsQuadModule U) (c : K) : c * c ∈ U := by
  simpa using hU.sq_mul c 1 hU.one_mem

/-- 0 = 0·0 lies in a quadratic module. -/
theorem zero_mem (hU : IsQuadModule U) : (0 : K) ∈ U := by
  simpa using hU.sq_mem 0

/-- A quadratic module is closed under multiplication by sums of squares. -/
theorem sumSq_mul (hU : IsQuadModule U) {s : K} (hs : IsSumSq s) {u : K} (hu : u ∈ U) :
    s * u ∈ U := by
  induction hs with
  | zero => rw [zero_mul]; exact hU.zero_mem
  | sq_add c _ ih => rw [add_mul]; exact hU.add _ (hU.sq_mul c u hu) _ ih

/-- **Extension.** If −a ∉ U, then U + a·Σ = {m + a·s : m ∈ U, s a sum of squares} is a
quadratic module. If −1 = m + a·s, then either s = 0 and −1 = m ∈ U, or
−a = (s⁻¹)²·(s·(1 + m)) ∈ U; both are impossible. -/
theorem extend (hU : IsQuadModule U) {a : K} (ha : -a ∉ U) :
    IsQuadModule {x | ∃ m ∈ U, ∃ s, IsSumSq s ∧ x = m + a * s} where
  add := by
    rintro _ ⟨m, hm, s, hs, rfl⟩ _ ⟨m', hm', s', hs', rfl⟩
    exact ⟨m + m', hU.add _ hm _ hm', s + s', hs.add hs', by ring⟩
  sq_mul := by
    rintro c _ ⟨m, hm, s, hs, rfl⟩
    exact ⟨c * c * m, hU.sq_mul c m hm, c * c * s, (IsSumSq.mul_self c).mul hs, by ring⟩
  one_mem := ⟨1, hU.one_mem, 0, .zero, by ring⟩
  neg_one := by
    rintro ⟨m, hm, s, hs, he⟩
    by_cases h0 : s = 0
    · rw [h0, mul_zero, add_zero] at he
      exact hU.neg_one (he ▸ hm)
    · apply ha
      have e : -a = s⁻¹ * s⁻¹ * (s * (1 + m)) := by
        have : a * s = -(1 + m) := by linear_combination -he
        field_simp
        linear_combination -this
      rw [e]
      exact hU.sq_mul _ _ (hU.sumSq_mul hs (hU.add _ hU.one_mem _ hm))

/-- U ⊆ U + a·Σ (take s = 0). -/
theorem le_extend (a : K) :
    U ⊆ {x | ∃ m ∈ U, ∃ s, IsSumSq s ∧ x = m + a * s} :=
  fun m hm ↦ ⟨m, hm, 0, .zero, by ring⟩

/-- a ∈ U + a·Σ (take m = 0, s = 1). -/
theorem mem_extend (hU : IsQuadModule U) (a : K) :
    a ∈ {x | ∃ m ∈ U, ∃ s, IsSumSq s ∧ x = m + a * s} :=
  ⟨0, hU.zero_mem, 1, .one, by ring⟩

end IsQuadModule

/-- The union of a nonempty chain of quadratic modules is a quadratic module. -/
theorem chain_quad {c : Set (Set K)} (hc : ∀ U ∈ c, IsQuadModule U)
    (hk : IsChain (· ⊆ ·) c) (hne : c.Nonempty) : IsQuadModule (⋃₀ c) := by
  obtain ⟨U₀, hU₀⟩ := hne
  refine ⟨fun a ha b hb ↦ ?_, fun d a ha ↦ ?_, ⟨U₀, hU₀, (hc U₀ hU₀).one_mem⟩, ?_⟩
  · obtain ⟨U, hU, haU⟩ := ha
    obtain ⟨V, hV, hbV⟩ := hb
    rcases hk.total hU hV with h | h
    · exact ⟨V, hV, (hc V hV).add a (h haU) b hbV⟩
    · exact ⟨U, hU, (hc U hU).add a haU b (h hbV)⟩
  · obtain ⟨U, hU, haU⟩ := ha
    exact ⟨U, hU, (hc U hU).sq_mul d a haU⟩
  · rintro ⟨U, hU, h⟩
    exact (hc U hU).neg_one h

/-- **Every quadratic module lies in a semi-ordering.** A maximal quadratic module (Zorn)
contains a or −a, since otherwise U + a·Σ would be larger. -/
theorem semi_exists {T : Set K} (hT : IsQuadModule T) :
    ∃ S : Set K, T ⊆ S ∧ IsSemiOrdering S := by
  obtain ⟨S, hTS, hmax⟩ := zorn_subset_nonempty {U : Set K | IsQuadModule U}
    (fun c hcS hk hne ↦ ⟨⋃₀ c, chain_quad hcS hk hne, fun U hU ↦ Set.subset_sUnion_of_mem hU⟩)
    T hT
  have hS : IsQuadModule S := hmax.prop
  refine ⟨S, hTS, { toIsQuadModule := hS, total := fun a ↦ ?_ }⟩
  by_contra h
  push Not at h
  obtain ⟨ha, hna⟩ := h
  have heq := hmax.eq_of_subset (hS.extend hna) (IsQuadModule.le_extend a)
  exact ha (heq ▸ hS.mem_extend a)

/-- If K has a quadratic module, then 2 ≠ 0 in K (otherwise −1 = 1). -/
theorem IsQuadModule.sq_two_ne {U : Set K} (hU : IsQuadModule U) : (2 : K) ≠ 0 := by
  intro h
  apply hU.neg_one
  rw [show (-1 : K) = 1 by linear_combination -h]
  exact hU.one_mem

/-- If a and −a both lie in a semi-ordering, then a = 0. Otherwise −1 = u²·a + v²·(−a) with
u = (1 − a⁻¹)/2 and v = (1 + a⁻¹)/2, as u² − v² = −a⁻¹. -/
theorem IsSemiOrdering.anti {S : Set K} (hS : IsSemiOrdering S) {a : K} (ha : a ∈ S)
    (hna : -a ∈ S) : a = 0 := by
  by_contra h0
  have h2 := hS.sq_two_ne
  apply hS.neg_one
  set u := (1 - a⁻¹) / 2
  set v := (1 + a⁻¹) / 2
  have e : (-1 : K) = u * u * a + v * v * -a := by
    simp only [u, v]
    field_simp
    ring
  rw [e]
  exact hS.add _ (hS.sq_mul u a ha) _ (hS.sq_mul v _ hna)

end Orderings

end KreinLattice
