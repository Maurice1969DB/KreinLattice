import KreinLattice.Splitting.Iso
import KreinLattice.Amemiya.Bridge
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Splitting elements over ℝ and ℂ: vectors and Hilbert bases

A *splitting element* `q` satisfies K1 (`q ⋏ q′ = 0`), K2 (the orthomodular law below `q` and
below `q′`) and has a Solèr sequence below it: these are the conditions on `p` in a Krein
lattice. Let `c : α ≅ L(E)` be a coordinatization with `E` over `ℝ` or `ℂ`, and `Q = c q`.

* `vectors`: `E = Q ⊕ Q′`, and `Q`, `Q′` are each definite and complete (Lemmas 5.4 and 5.5
  of the paper, applied to an arbitrary splitting element);
* `basis`: a maximal orthogonal family `S` of atoms below `q` gives a Hilbert basis of `Q`
  indexed by `S`.
-/

universe u

namespace KreinLattice

open RelLattice Cardinal RCLike

/-- A **splitting element** `q`: K1, K2 for `q` and `q′`, and a Solèr sequence below `q`;
these are exactly the conditions on `p` in a Krein lattice. -/
def Splitting {α : Type u} [RelLattice α] (q : α) : Prop :=
  q ⋏ q′ = 𝟎 ∧ OMLbelow q ∧ OMLbelow (q′) ∧ Nonempty (SolerSeq q)

namespace HForm

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable {H : HForm 𝕜 E}
variable {α : Type u} [RelLattice α] (c : Coordinatization α H)

/-- **A splitting element in vectors.** `Q = c q` and `Q′` are complementary (Lemma 5.4(3)), and
each is definite with a sign `±1` and complete (Lemma 5.5, using Amemiya–Araki for
completeness). We work with the Mathlib form `toLin H`, which has the same orthogonal
complements. -/
theorem vectors (hN : H.NonDegenerate) {q : α} (hK1 : q ⋏ q′ = 𝟎) (hK2 : OMLbelow q)
    (hK2' : OMLbelow (q′)) :
    IsCompl (c.f q).val (Form.perp (toLin H) (c.f q).val) ∧
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Form.DefiniteWith (toLin H) (c.f q).val σ ∧
      Form.Complete (toLin H) (c.f q).val σ) ∧
    (∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
      Form.DefiniteWith (toLin H) (Form.perp (toLin H) (c.f q).val) τ ∧
      Form.Complete (toLin H) (Form.perp (toLin H) (c.f q).val) τ) := by
  set B := toLin H
  have hH : B.IsSymm := toLin_symm H
  have hR := hH.isRefl
  have hNB : LinearMap.ker B = ⊥ := toLin_ker H hN
  -- the coordinatization for the Mathlib form
  let c' := c.toLin
  have hP : Form.perp B (Form.perp B (c.f q).val) = (c.f q).val := (c'.f q).property
  -- K1 in vectors: `Q ∩ Q′ = 0`
  have hK1v : (c.f q).val ⊓ Form.perp B (c.f q).val = ⊥ := by
    rw [show (c.f q).val = (c'.f q).val from rfl, ← c'.compl, ← c'.f_meet hR, hK1,
      c'.f_bot hR hNB]
  -- K2 in vectors
  have hOML' : Form.OMLin B (Form.perp B (c.f q).val) := by
    have := c'.oml hR hK2'
    rwa [c'.compl] at this
  obtain ⟨h1, h2⟩ := Form.step5_complete hH hNB hP hK1v (c'.oml hR hK2) hOML'
    (Form.soler_complete hH)
  exact ⟨Form.step2 hR Form.conj_surjective_rc hP hK1v (c'.oml hR hK2), h1, h2⟩

/-- A definite subspace has no isotropic vectors. -/
theorem aniso_definite_rc {Q : Submodule 𝕜 E} {σ : ℝ} (hd : Form.DefiniteWith (toLin H) Q σ) :
    ∀ v ∈ Q, H v v = 0 → v = 0 := by
  intro v hv h
  by_contra h0
  have := hd v hv h0
  rw [toLin_apply, h] at this
  simp at this

/-! ### From a maximal family to a Hilbert basis -/

/-- **A maximal orthogonal family below `q` gives a Hilbert basis of `Q`.** For each atom
`a ∈ S` take `v_a` with `c a = 𝕜·v_a` and normalize: `e_a = v_a / ‖v_a‖`. Distinct atoms are
orthogonal, hence so are their vectors (`vec_orth`). A vector orthogonal to all `e_a` is `0`
by maximality (`max_orth_zero`), so `HilbertBasis.mkOfOrthogonalEqBot` applies. -/
noncomputable def basis (hN : H.NonDegenerate) {q : α} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hd : Form.DefiniteWith (toLin H) (c.f q).val σ)
    (hv : Form.Complete (toLin H) (c.f q).val σ) {S : Set α} (hS : MaxOrthFam q S) :
    HilbertBasis S 𝕜 (Form.HilbertPart (toLin H) (c.f q).val σ (toLin_symm H) hd) := by
  have hσ0 : (σ : 𝕜) ≠ 0 := by
    rcases hσ with rfl | rfl <;> norm_num
  -- one vector per atom
  obtain ⟨⟨hSat, -⟩, -⟩ := id hS
  choose v hv0 hvq hva using fun a : S ↦
    atom_vec c hN (hSat a a.property).left (hSat a a.property).right
  let w : S → Form.HilbertPart (toLin H) (c.f q).val σ (toLin_symm H) hd :=
    fun a ↦ Form.HilbertPart.ofV ⟨v a, hvq a⟩
  have hw0 : ∀ a, w a ≠ 0 := fun a h ↦ hv0 a (Form.HilbertPart.vec_eq_zero.2 h)
  let e := fun a ↦ ((‖w a‖ : 𝕜)⁻¹) • w a
  have hon : Orthonormal 𝕜 e := by
    refine ⟨fun a ↦ norm_smul_inv_norm (𝕜 := 𝕜) (hw0 a), fun a b hab ↦ ?_⟩
    change inner 𝕜 (((‖w a‖ : 𝕜)⁻¹) • w a) (((‖w b‖ : 𝕜)⁻¹) • w b) = 0
    rw [inner_smul_left, inner_smul_right, Form.HilbertPart.inner_eq]
    change _ * (_ * ((σ : 𝕜) * toLin H (v a) (v b))) = 0
    rw [toLin_apply, vec_orth c hS.1 v hva b a (Ne.symm hab), mul_zero, mul_zero, mul_zero]
  haveI := Form.complete_of_complete (toLin_symm H) hd hv
  refine HilbertBasis.mkOfOrthogonalEqBot hon ?_
  rw [Submodule.eq_bot_iff]
  intro u hu
  -- `u` is orthogonal to every `e_a`, hence to every `v_a`; by maximality `u = 0`
  refine Form.HilbertPart.vec_eq_zero.1
    (max_orth_zero hN c hS (aniso_definite_rc hd) v hva u.vec_mem fun a ↦ ?_)
  have h := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_range_self a) : e a ∈ Submodule.span 𝕜 (Set.range e)) hu
  change inner 𝕜 (((‖w a‖ : 𝕜)⁻¹) • w a) u = 0 at h
  rw [inner_smul_left, Form.HilbertPart.inner_eq, toLin_apply] at h
  have hn : (starRingEnd 𝕜) ((‖w a‖ : 𝕜)⁻¹) ≠ 0 := by
    rw [map_ne_zero]
    exact inv_ne_zero (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hw0 a)))
  exact H.orth_symm.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hn)).resolve_left hσ0)

end HForm

end KreinLattice
