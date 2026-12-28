/-
Copyright (c) 2026 M. P. van Loon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KreinLattice.Main.Theorem
import KreinLattice.Converse.Reduction
import KreinLattice.Converse.ReductionQuat

/-!
# The reduction theorem for a Krein lattice

Not in the paper. Let `α` be a Krein lattice: a relative lattice with (A), (I) and an element
`p` with (K1)–(K3). Let `n ≤ n′` (an isotropic element). The interval `[n, n′]` is again a
lattice with `′` (`Interval.relLattice`). This file proves, in the language of the lattice
alone:

  the interval `[n, n′]` is ordinary (no element overlaps its `′`, and the orthomodular law
  holds) iff `n` is a maximal isotropic element

(`reduction_theorem`). In the Gupta–Bleuler picture `n′` is the physical subspace and `n` its
part of length zero: the physical propositions form an ordinary quantum logic exactly when no
further isotropic element can be added to `n`.

## Proof

The statement combines two results of this library.

* The main theorem (`krein_theorem`) gives an isomorphism of `α` with the lattice `L(E)` of a
  Krein space over `ℝ`, `ℂ` or `ℍ`.
* For `L(E)` the statement is `HForm.reduction_rc` and `HForm.reduction_ℍ`.

An isomorphism of lattices with `′` carries a maximal isotropic element to one
(`LatIso.maximalIsotropic`) and carries the orthomodular law in the interval back
(`LatIso.omlBetween`). The half "no overlap iff maximal isotropic" needs no vector space:
it is `meet_compl_iff_noIsotropic` with `noIsotropic_iff_maximal`.
-/

universe u v w

namespace KreinLattice

open RelLattice

namespace LatIso

variable {α : Type u} {β : Type v} [RelLattice α] [RelLattice β] (i : LatIso α β)

/-- An isomorphism maps an isotropic element to an isotropic element. -/
theorem isotropic {n : α} (hn : n ≼ n′) : i.g n ≼ (i.g n)′ := by
  rw [← i.compl]
  exact (i.rle_iff _ _).1 hn

/-- An isomorphism maps a maximal isotropic element to a maximal isotropic element. -/
theorem maximalIsotropic {n : α} (h : MaximalIsotropic n) : MaximalIsotropic (i.g n) := by
  intro m' hnm hmm
  -- `m' = g m`, and `m` is an isotropic element above `n`
  obtain ⟨m, rfl⟩ := i.surj m'
  rw [← i.compl] at hmm
  exact (i.rle_iff _ _).1 (h m ((i.rle_iff _ _).2 hnm) ((i.rle_iff _ _).2 hmm))

/-- The orthomodular law in the interval `[g n, (g n)′]` gives the law in `[n, n′]`. -/
theorem omlBetween {n : α} (h : OMLbetween (i.g n)) : OMLbetween n := by
  intro x y hnx hxy hyn
  -- apply `g`, which respects join, meet and `′`
  apply i.inj
  rw [i.g_join, i.g_meet, i.compl]
  refine h (i.g x) (i.g y) ((i.rle_iff _ _).1 hnx) ((i.rle_iff _ _).1 hxy) ?_
  rw [← i.compl]
  exact (i.rle_iff _ _).1 hyn

end LatIso

namespace HForm

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The reduction theorem over `ℝ` or `ℂ`, for a form given as an `HForm`: if `n` is a
maximal isotropic element of `L(E)`, the orthomodular law holds in `[n, n′]`. -/
theorem reduction_oml_rc' (H : HForm 𝕜 E) (hN : H.NonDegenerate)
    (k : Form.KreinSpaceStd (toLin H)) :
    letI := H.relLattice hN
    ∀ n : H.Closed, n ≼ n′ → MaximalIsotropic n → OMLbetween n := by
  -- `reduction_rc` is stated for `ofLin (toLin H)`, which is `H` itself
  have key : ∀ (H' : HForm 𝕜 E) (hN' : H'.NonDegenerate), H' = H →
      (letI := H'.relLattice hN'
       ∀ n : H'.Closed, n ≼ n′ → MaximalIsotropic n → OMLbetween n) →
      (letI := H.relLattice hN
       ∀ n : H.Closed, n ≼ n′ → MaximalIsotropic n → OMLbetween n) := by
    rintro H' hN' rfl h
    exact h
  have hN' : (ofLin (toLin H) k.hermitian).NonDegenerate := by
    rw [ofLin_toLin H k.hermitian]
    exact hN
  refine key _ hN' (ofLin_toLin H k.hermitian) ?_
  intro n hn hmax
  obtain ⟨h1, h2⟩ := reduction_rc k hN' n hn
  exact (h1.2 (h2.2 hmax)).2

end HForm

variable (α : Type w) [RelLattice α]

/-- **Reduction theorem for a Krein lattice.** Let `α` be a relative lattice with (A), (I) and
an element `p` with (K1)–(K3), and let `n ≤ n′`. Then the interval `[n, n′]` is ordinary
(`x ⋏ x′ = n` for all its elements, and the orthomodular law holds in it) iff `n` is a maximal
isotropic element.

The direction from left to right, and "no overlap" from right to left, are pure lattice
theory. The orthomodular law uses the main theorem: `α` is the lattice of a Krein space, and
there the quotient `N′ / N` has a definite form. -/
theorem reduction_theorem [AC α] [ThirdAtom α] (K : KreinLatticeK3 α) {n : α} (hn : n ≼ n′) :
    OrdinaryBetween n ↔ MaximalIsotropic n := by
  constructor
  · -- no overlap gives: no isotropic atom between, hence maximal
    intro h
    exact (noIsotropic_iff_maximal hn).1 ((meet_compl_iff_noIsotropic hn).1 h.1)
  · intro hmax
    refine ⟨(meet_compl_iff_noIsotropic hn).2 ((noIsotropic_iff_maximal hn).2 hmax), ?_⟩
    -- the orthomodular law: go to the Krein space of the main theorem
    rcases (krein_theorem α).1 ⟨inferInstance, inferInstance, ⟨K⟩⟩ with
      ⟨E, _, _, H, hN, hk, -, ⟨c⟩⟩ | ⟨E, _, _, H, hN, hk, -, ⟨c⟩⟩ | ⟨E, _, _, H, hN, hk, -, ⟨c⟩⟩
    · -- over `ℝ`
      let _ := H.relLattice hN
      let i := c.iso hN
      exact i.omlBetween
        (HForm.reduction_oml_rc' H hN hk (i.g n) (i.isotropic hn) (i.maximalIsotropic hmax))
    · -- over `ℂ`
      let _ := H.relLattice hN
      let i := c.iso hN
      exact i.omlBetween
        (HForm.reduction_oml_rc' H hN hk (i.g n) (i.isotropic hn) (i.maximalIsotropic hmax))
    · -- over `ℍ`
      let _ := H.relLattice hN
      let i := c.iso hN
      obtain ⟨h1, h2⟩ := H.reduction_ℍ hN hk (i.g n) (i.isotropic hn)
      exact i.omlBetween (h1.2 (h2.2 (i.maximalIsotropic hmax))).2

end KreinLattice
