import KreinLattice.Splitting.RC

/-!
# Related splitting elements over ℝ and ℂ

Let `α ≅ L(E)` with `E` over `ℝ` or `ℂ`, and let `p, q` be splitting elements. Then
(Proposition in Section 6 of the paper)

  there is an automorphism `g` of `α` with `g p = q` if and only if `κ(p) = κ(q)` and
  `κ(p′) = κ(q′)`,

where `κ(x)` is the size of a maximal orthogonal family of atoms below `x`. The direction
"⇒" is `connected_dim`. For "⇐":

1. `P = c p`, `P′` and `Q = c q`, `Q′` are definite and complete with signs `σ, τ, σ', τ'`
   (`vectors`);
2. the families give Hilbert bases (`basis`); equal sizes give isometries `V : P → Q` and
   `W : P′ → Q′`;
3. `U = V ⊕ W` satisfies `[Ux, Uy] = s·[x, y]` with `s = σσ' = ττ'` (`signs_fit`; the sign `ε` of the paper);
4. `U` gives an automorphism of `α` (`autOf`) mapping `p` to `q`.
-/

universe u

namespace KreinLattice

open RelLattice Cardinal RCLike

namespace HForm

/-! ### Arithmetic of signs -/

/-- Two signs `±1` with `σ·r > 0` and `σ'·r > 0` are equal. -/
theorem sign_eq {σ σ' r : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    (h1 : 0 < σ * r) (h2 : 0 < σ' * r) : σ = σ' := by
  rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> first | rfl | linarith

/-- The arithmetic behind `signs_fit`: for signs `σ, τ, σ', τ'` with (h1) `σ = τ` implies
`σ' = τ' = σ`, and (h2) `σ ≠ τ` excludes `σ' = τ'`, we have `ττ' = σσ'`. -/
theorem signs_arith {σ τ σ' τ' : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hσ' : σ' = 1 ∨ σ' = -1) (hτ' : τ' = 1 ∨ τ' = -1)
    (h1 : σ = τ → σ = σ' ∧ σ = τ') (h2 : σ ≠ τ → σ' = τ' → False) :
    τ * τ' = σ * σ' := by
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> rcases hσ' with rfl | rfl <;>
    rcases hτ' with rfl | rfl <;> norm_num at *

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable {H : HForm 𝕜 E}

local notation "B" => toLin H

/-! ### The signs -/

/-- **The signs fit.** If `P, P′` are definite with signs `σ, τ` and `Q, Q′` with `σ', τ'`
(all four nonzero), then `ττ' = σσ'`. If `σ = τ`, all of `E` is definite with sign `σ`, so
`Q` and `Q′` have sign `σ` too. If `σ ≠ τ` and `σ' = τ'`, then `E` would be definite with
sign `σ'` and `P, P′` would have the same sign. -/
theorem signs_fit {P Q : Submodule 𝕜 E} {σ τ σ' τ' : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    (hτ' : τ' = 1 ∨ τ' = -1)
    (hP : IsCompl P (Form.perp B P)) (hQ : IsCompl Q (Form.perp B Q))
    (hdP : Form.DefiniteWith B P σ) (hvP : Form.Complete B P σ)
    (hdP' : Form.DefiniteWith B (Form.perp B P) τ) (hvP' : Form.Complete B (Form.perp B P) τ)
    (hdQ : Form.DefiniteWith B Q σ') (hvQ : Form.Complete B Q σ')
    (hdQ' : Form.DefiniteWith B (Form.perp B Q) τ') (hvQ' : Form.Complete B (Form.perp B Q) τ')
    (hP0 : P ≠ ⊥) (hP'0 : Form.perp B P ≠ ⊥) (hQ0 : Q ≠ ⊥) (hQ'0 : Form.perp B Q ≠ ⊥) :
    τ * τ' = σ * σ' := by
  have hR := (toLin_symm H).isRefl
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  obtain ⟨u', hu', hu'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP'0
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ0
  obtain ⟨w', hw', hw'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ'0
  apply signs_arith hσ hτ hσ' hτ'
  · -- `σ = τ`: all of `E` is definite with sign `σ`, hence so are `Q` and `Q′`
    intro hστ
    subst hστ
    have hE := (Form.whole_definite_complete hR hP hdP hdP' hvP hvP').1
    exact ⟨sign_eq hσ hσ' (hE w Submodule.mem_top hw0) (hdQ w hw hw0),
      sign_eq hσ hτ' (hE w' Submodule.mem_top hw'0) (hdQ' w' hw' hw'0)⟩
  · -- `σ ≠ τ`, `σ' = τ'`: then `E` is definite and `P`, `P′` have the same sign
    intro hστ hστ'
    subst hστ'
    have hE := (Form.whole_definite_complete hR hQ hdQ hdQ' hvQ hvQ').1
    exact hστ ((sign_eq hσ hσ' (hdP u hu hu0) (hE u Submodule.mem_top hu0)).trans
      (sign_eq hτ hσ' (hdP' u' hu' hu'0) (hE u' Submodule.mem_top hu'0)).symm)

/-! ### The isometry `U = V ⊕ W` -/

/-- An isometry `V` of Hilbert parts satisfies `[Va, Vb] = σσ'·[a, b]`: the inner product of
a part is `σ·B`, and `σ'·σ' = 1`. -/
theorem iso_factor {P Q : Submodule 𝕜 E} {σ σ' : ℝ} (hσ' : σ' = 1 ∨ σ' = -1)
    {hdP : Form.DefiniteWith B P σ} {hdQ : Form.DefiniteWith B Q σ'}
    (V : Form.HilbertPart B P σ (toLin_symm H) hdP ≃ₗᵢ[𝕜]
      Form.HilbertPart B Q σ' (toLin_symm H) hdQ)
    (a b : Form.HilbertPart B P σ (toLin_symm H) hdP) :
    H (V a).vec (V b).vec = ((σ * σ' : ℝ) : 𝕜) * H a.vec b.vec := by
  have h := V.inner_map_map b a
  rw [Form.HilbertPart.inner_eq, Form.HilbertPart.inner_eq, toLin_apply, toLin_apply] at h
  rcases hσ' with rfl | rfl
  · push_cast at h ⊢
    linear_combination h
  · push_cast at h ⊢
    linear_combination -h

/-- **The isometry `U`.** With isometries `V : P → Q` and `W : P′ → Q′` of Hilbert parts,
`U(a + a′) = V a + W a′` satisfies `[Ux, Uy] = σσ'·[x, y]` and `U P = Q`, provided `ττ' = σσ'`
or `P′ = 0` (`build_alg`). -/
theorem build {P P' Q Q' : Submodule 𝕜 E} {σ τ σ' τ' : ℝ}
    (hσ' : σ' = 1 ∨ σ' = -1) (hτ' : τ' = 1 ∨ τ' = -1)
    (hP : IsCompl P P') (hQ : IsCompl Q Q') (hP' : P' = H.perp P) (hQ' : Q' = H.perp Q)
    {hdP : Form.DefiniteWith B P σ} {hdP' : Form.DefiniteWith B P' τ}
    {hdQ : Form.DefiniteWith B Q σ'} {hdQ' : Form.DefiniteWith B Q' τ'}
    (V : Form.HilbertPart B P σ (toLin_symm H) hdP ≃ₗᵢ[𝕜]
      Form.HilbertPart B Q σ' (toLin_symm H) hdQ)
    (W : Form.HilbertPart B P' τ (toLin_symm H) hdP' ≃ₗᵢ[𝕜]
      Form.HilbertPart B Q' τ' (toLin_symm H) hdQ')
    (hs : P' = ⊥ ∨ τ * τ' = σ * σ') :
    ∃ U : E ≃ₗ[𝕜] E, H.IsIsometryUpTo U ((σ * σ' : ℝ) : 𝕜) ∧ P.map (U : E →ₗ[𝕜] E) = Q := by
  let V' : P ≃ₗ[𝕜] Q := V.toLinearEquiv
  let W' : P' ≃ₗ[𝕜] Q' := W.toLinearEquiv
  have hV : ∀ a b : P, H (V' a) (V' b) = ((σ * σ' : ℝ) : 𝕜) * H a b :=
    fun a b ↦ iso_factor hσ' V (Form.HilbertPart.ofV a) (Form.HilbertPart.ofV b)
  have hW : ∀ a b : P', H (W' a) (W' b) = ((σ * σ' : ℝ) : 𝕜) * H a b := by
    intro a b
    rcases hs with h0 | hs
    · -- `P′ = 0`, so `a = b = 0`
      have ha : a = 0 := Subtype.ext ((Submodule.eq_bot_iff P').1 h0 a a.property)
      have hb : b = 0 := Subtype.ext ((Submodule.eq_bot_iff P').1 h0 b b.property)
      subst ha hb
      simp [H.zero_left]
    · rw [← hs]
      exact iso_factor hτ' W (Form.HilbertPart.ofV a) (Form.HilbertPart.ofV b)
  exact build_alg hP hQ hP' hQ' V' W' hV hW

/-! ### The theorem -/

variable {α : Type u} [RelLattice α]

/-- **Related splitting elements (ℝ, ℂ); Proposition in Section 6 of the paper.** Let
`c : α ≅ L(E)`, with `E` a space over `ℝ` or `ℂ` with a non-degenerate hermitian form, and let
`p, q` be splitting elements. There is an automorphism `g` of `α` with `g p = q` if and only
if `p` and `q` have maximal orthogonal families of atoms of equal size, and so do `p′`, `q′`.

The size of such a family is the Hilbert dimension. The sign takes care of itself: `U` has
factor `s = 1` if `P` and `Q` have the same sign and `s = −1` otherwise. -/
theorem connected_iff (hN : H.NonDegenerate) (c : Coordinatization α H) {p q : α}
    (hp : Splitting p) (hq : Splitting q) :
    (∃ g : LatIso α α, g.g p = q) ↔
      ((∃ S T, MaxOrthFam p S ∧ MaxOrthFam q T ∧ #S = #T) ∧
       (∃ S T, MaxOrthFam (p′) S ∧ MaxOrthFam (q′) T ∧ #S = #T)) := by
  refine ⟨fun ⟨g, hg⟩ ↦ connected_dim g hg, ?_⟩
  rintro ⟨⟨S, T, hS, hT, hST⟩, ⟨S', T', hS', hT', hST'⟩⟩
  obtain ⟨hp1, hp2, hp2', ⟨rp⟩⟩ := hp
  obtain ⟨hq1, hq2, hq2', ⟨rq⟩⟩ := hq
  obtain ⟨hPc, ⟨σ, hσ, hdP, hvP⟩, ⟨τ, hτ, hdP', hvP'⟩⟩ := vectors c hN hp1 hp2 hp2'
  obtain ⟨hQc, ⟨σ', hσ', hdQ, hvQ⟩, ⟨τ', hτ', hdQ', hvQ'⟩⟩ := vectors c hN hq1 hq2 hq2'
  -- `P′ = c p′` and `Q′ = c q′`
  have eP : Form.perp B (c.f p).val = (c.f (p′)).val := by rw [perp_toLin, c.compl]
  have eQ : Form.perp B (c.f q).val = (c.f (q′)).val := by rw [perp_toLin, c.compl]
  have hdP2 : Form.DefiniteWith B (c.f (p′)).val τ := eP ▸ hdP'
  have hvP2 : Form.Complete B (c.f (p′)).val τ := eP ▸ hvP'
  have hdQ2 : Form.DefiniteWith B (c.f (q′)).val τ' := eQ ▸ hdQ'
  have hvQ2 : Form.Complete B (c.f (q′)).val τ' := eQ ▸ hvQ'
  -- Hilbert bases; equal sizes give isometries
  let bP := basis c hN hσ hdP hvP hS
  let bQ := basis c hN hσ' hdQ hvQ hT
  let bP' := basis c hN hτ hdP2 hvP2 hS'
  let bQ' := basis c hN hτ' hdQ2 hvQ2 hT'
  have := Form.complete_of_complete (toLin_symm H) hdP hvP
  have := Form.complete_of_complete (toLin_symm H) hdQ hvQ
  have := Form.complete_of_complete (toLin_symm H) hdP2 hvP2
  have := Form.complete_of_complete (toLin_symm H) hdQ2 hvQ2
  obtain ⟨e⟩ := Cardinal.eq.1 hST
  obtain ⟨e'⟩ := Cardinal.eq.1 hST'
  let V := (bP.reindex e).repr.trans bQ.repr.symm
  let W := (bP'.reindex e').repr.trans bQ'.repr.symm
  -- the signs fit
  have hs : (c.f (p′)).val = ⊥ ∨ τ * τ' = σ * σ' := or_iff_not_imp_left.2 fun h0 ↦
    signs_fit hσ hτ hσ' hτ' hPc hQc hdP hvP hdP' hvP' hdQ hvQ hdQ' hvQ'
      (ne_bot_of_atom hN c (rp.a_atom 0) (rp.a_le 0)) (eP ▸ h0)
      (ne_bot_of_atom hN c (rq.a_atom 0) (rq.a_le 0)) (eQ ▸ ne_bot_of_card hN c hS' hT' hST' h0)
  -- `U = V ⊕ W`, and the automorphism it gives maps `p` to `q`
  obtain ⟨U, hU, hUP⟩ := build hσ' hτ' (eP ▸ hPc) (eQ ▸ hQc) (c.compl p) (c.compl q) V W hs
  have hs0 : ((σ * σ' : ℝ) : 𝕜) ≠ 0 := by
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> norm_num
  refine ⟨autOf c hN hU hs0, ?_⟩
  let _ := H.relLattice hN
  apply (c.iso hN).inj
  apply Subtype.ext
  change (c.f _).val = (c.f q).val
  rw [autOf_f, hUP]

end HForm

end KreinLattice
