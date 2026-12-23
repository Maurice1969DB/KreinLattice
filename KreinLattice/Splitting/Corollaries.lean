import KreinLattice.Splitting.Theorem
import KreinLattice.Splitting.Quaternion
import KreinLattice.Splitting.Dimension
import KreinLattice.Converse.RC
import KreinLattice.Form.Standard

/-!
# Corollaries on splitting elements

The Corollary and the Example of Section 6 of the paper. If the form is indefinite (`E` is not
a Hilbert space for `±B`), then:

* `same_sign_rc`, `same_sign_ℍ`: two splitting elements `p, q` for which `P` and `Q` have the
  same sign are related by an automorphism;
* `separable_rc`, `separable_ℍ`: if moreover every orthogonal family of atoms below a
  splitting element is countable (as when `E` is separable), all splitting elements are
  related, also those of opposite sign.

What remains to be proved for each scalar field is Bessel's inequality (`bessel_rc`,
`bessel_ℍ`) and the effect of the signs on intersections; the counting is done in
`Splitting/Dimension` for any division ring.

`hilbert_example` shows that indefiniteness is needed: in an infinite-dimensional Hilbert
space, `p = 1` and `q = v^⊥` are splitting elements that are not related.
-/

universe u

namespace KreinLattice

open RelLattice Cardinal

namespace HForm

/-! ### General -/

section General

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable {H : HForm D E} {α : Type u} [RelLattice α]

/-- A splitting element has a vector `v ≠ 0` in `P = c p`: the vector of the first atom of
its Solèr sequence. -/
theorem vec_le (hN : H.NonDegenerate) (c : Coordinatization α H) {p : α}
    (hp : Splitting p) : ∃ v ∈ (c.f p).val, v ≠ 0 := by
  obtain ⟨-, -, -, ⟨rp⟩⟩ := hp
  exact Submodule.exists_mem_ne_zero_of_ne_bot
    (ne_bot_of_atom hN c (rp.a_atom 0) (rp.a_le 0))

omit [RelLattice α] in
/-- The negative of a sign `±1` is a sign. -/
theorem sign_neg {σ : ℝ} (h : σ = 1 ∨ σ = -1) : -σ = 1 ∨ -σ = -1 := by
  rcases h with rfl | rfl <;> norm_num

end General

/-! ### ℝ and ℂ -/

section RC

open RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] {H : HForm 𝕜 E}
variable {α : Type u} [RelLattice α]

/-- Two definite subspaces of opposite sign intersect only in `0`. -/
theorem zero_rc {M N : Submodule 𝕜 E} {σ τ : ℝ} (hM : Form.DefiniteWith (toLin H) M σ)
    (hN : Form.DefiniteWith (toLin H) N τ) (hστ : τ = -σ) : M ⊓ N = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro v ⟨hvM, hvN⟩
  by_contra h0
  have h1 := hM v hvM h0
  have h2 := hN v hvN h0
  rw [hστ, neg_mul] at h2
  linarith

omit [RelLattice α] in
/-- **Bessel over `ℝ` and `ℂ`.** In the Hilbert space `Q` (inner product `σ·B`) an orthogonal
family `f_t ≠ 0` normalizes to an orthonormal family `u_t`; for `z ∈ Q` the sum
`Σ |⟨u_t, z⟩|²` is finite, so only countably many terms are nonzero. -/
theorem bessel_rc {Q : Submodule 𝕜 E} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hd : Form.DefiniteWith (toLin H) Q σ) : Bessel α H Q := by
  intro T f hf hf0 hfl z hz
  have hσ0 : (σ : 𝕜) ≠ 0 := by
    rcases hσ with rfl | rfl <;> norm_num
  let w : T → Form.HilbertPart (toLin H) Q σ (toLin_symm H) hd :=
    fun t ↦ Form.HilbertPart.ofV ⟨f t, hf t⟩
  have hw0 : ∀ t, w t ≠ 0 := fun t h ↦ hf0 t (Form.HilbertPart.vec_eq_zero.2 h)
  let u := fun t ↦ ((‖w t‖ : 𝕜)⁻¹) • w t
  have hon : Orthonormal 𝕜 u := by
    refine ⟨fun t ↦ norm_smul_inv_norm (𝕜 := 𝕜) (hw0 t), fun t t' htt ↦ ?_⟩
    change inner 𝕜 (((‖w t‖ : 𝕜)⁻¹) • w t) (((‖w t'‖ : 𝕜)⁻¹) • w t') = 0
    rw [inner_smul_left, inner_smul_right, Form.HilbertPart.inner_eq]
    change _ * (_ * ((σ : 𝕜) * toLin H (f t) (f t'))) = 0
    rw [toLin_apply, hfl t' t (Ne.symm htt), mul_zero, mul_zero, mul_zero]
  let zz : Form.HilbertPart (toLin H) Q σ (toLin_symm H) hd :=
    Form.HilbertPart.ofV ⟨z, hz⟩
  refine Set.Countable.mono ?_ (hon.inner_products_summable (x := zz)).countable_support
  intro t ht h
  apply ht
  have h1 : inner 𝕜 (u t) zz = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
  change inner 𝕜 (((‖w t‖ : 𝕜)⁻¹) • w t) zz = 0 at h1
  rw [inner_smul_left, Form.HilbertPart.inner_eq] at h1
  change _ * ((σ : 𝕜) * toLin H (f t) z) = 0 at h1
  rw [toLin_apply] at h1
  have hn : (starRingEnd 𝕜) ((‖w t‖ : 𝕜)⁻¹) ≠ 0 := by
    rw [map_ne_zero]
    exact inv_ne_zero (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hw0 t)))
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hn)).resolve_left hσ0

/-- **A splitting element for an indefinite form.** `P = c p` has a sign `σ = ±1` and
`P′ = c p′` the opposite sign `−σ`: with equal signs all of `E` would be definite. -/
theorem split_rc (hN : H.NonDegenerate) (c : Coordinatization α H) {p : α}
    (hp : Splitting p) (hind : ∀ σ : ℝ, ¬ Form.DefiniteWith (toLin H) ⊤ σ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ IsCompl (c.f p).val (H.perp (c.f p).val) ∧
      Form.DefiniteWith (toLin H) (c.f p).val σ ∧
      Form.DefiniteWith (toLin H) (c.f (p′)).val (-σ) := by
  obtain ⟨hp1, hp2, hp2', -⟩ := hp
  obtain ⟨hPc, ⟨σ, hσ, hdP, hvP⟩, ⟨τ, hτ, hdP', hvP'⟩⟩ := vectors c hN hp1 hp2 hp2'
  have eP : Form.perp (toLin H) (c.f p).val = (c.f (p′)).val := by
    rw [perp_toLin, c.compl]
  have hτσ : τ = -σ := by
    by_contra h
    have hστ : τ = σ := by
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
        first | rfl | norm_num at h
    subst hστ
    exact hind τ (Form.whole_definite_complete (toLin_symm H).isRefl hPc hdP hdP'
      hvP hvP').1
  refine ⟨σ, hσ, ?_, hdP, ?_⟩
  · rwa [← perp_toLin]
  · rwa [← eP, ← hτσ]

/-- **Corollary in Section 6 of the paper (ℝ, ℂ): same sign implies related.** If the form
is indefinite and `P = c p`, `Q = c q` have the same sign, there is an automorphism `g` of
`α` with `g p = q`: the dimensions agree by `dims_same`, and `connected_iff` gives `g`. -/
theorem same_sign_rc (hN : H.NonDegenerate) (c : Coordinatization α H) {p q : α}
    (hp : Splitting p) (hq : Splitting q)
    (hind : ∀ σ : ℝ, ¬ Form.DefiniteWith (toLin H) ⊤ σ)
    (hsign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Form.DefiniteWith (toLin H) (c.f p).val σ ∧
      Form.DefiniteWith (toLin H) (c.f q).val σ) :
    ∃ g : LatIso α α, g.g p = q := by
  obtain ⟨σ, hσ, hP, hdP, hdP'⟩ := split_rc hN c hp hind
  obtain ⟨σ', hσ', hQ, hdQ, hdQ'⟩ := split_rc hN c hq hind
  obtain ⟨σ₀, hσ₀, h0p, h0q⟩ := hsign
  -- both signs `σ` and `σ'` equal `σ₀`
  obtain ⟨u, hu, hu0⟩ := vec_le hN c hp
  obtain ⟨w, hw, hw0⟩ := vec_le hN c hq
  have e1 : σ = σ₀ := sign_eq hσ hσ₀ (hdP u hu hu0) (h0p u hu hu0)
  have e2 : σ' = σ₀ := sign_eq hσ' hσ₀ (hdQ w hw hw0) (h0q w hw hw0)
  rw [e1] at hdP hdP' hσ
  rw [e2] at hdQ hdQ'
  apply (connected_iff hN c hp hq).2
  exact dims_same hN c hP hQ (aniso_definite_rc hdP) (aniso_definite_rc hdP')
    (aniso_definite_rc hdQ) (aniso_definite_rc hdQ')
    (bessel_rc hσ hdP) (bessel_rc (sign_neg hσ) hdP')
    (bessel_rc hσ hdQ) (bessel_rc (sign_neg hσ) hdQ')
    (zero_rc hdQ hdP' rfl) (zero_rc hdP hdQ' rfl)

/-- **Corollary in Section 6 of the paper (ℝ, ℂ): separable implies all related.** If the
form is indefinite and every orthogonal family of atoms below a splitting element is
countable (as when `E` is separable), any two splitting elements are related. For equal
signs this is `same_sign_rc`; for opposite signs all four dimensions are `ℵ₀`
(`dims_opposite`). -/
theorem separable_rc (hN : H.NonDegenerate) (c : Coordinatization α H) {p q : α}
    (hp : Splitting p) (hq : Splitting q)
    (hind : ∀ σ : ℝ, ¬ Form.DefiniteWith (toLin H) ⊤ σ)
    (hsep : ∀ x : α, Splitting x → ∀ S : Set α, OrthFam x S → S.Countable) :
    ∃ g : LatIso α α, g.g p = q := by
  obtain ⟨σ, hσ, hP, hdP, hdP'⟩ := split_rc hN c hp hind
  obtain ⟨σ', hσ', hQ, hdQ, hdQ'⟩ := split_rc hN c hq hind
  by_cases he : σ' = σ
  · subst he
    exact same_sign_rc hN c hp hq hind ⟨σ', hσ', hdP, hdQ⟩
  · have he' : σ' = -σ := by
      rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;>
        first | exact absurd rfl he | norm_num
    obtain ⟨-, -, -, ⟨rp⟩⟩ := id hp
    obtain ⟨-, -, -, ⟨rq⟩⟩ := id hq
    apply (connected_iff hN c hp hq).2
    exact dims_opposite hN c rp rq hP hQ (aniso_definite_rc hdP) (aniso_definite_rc hdP')
      (aniso_definite_rc hdQ) (aniso_definite_rc hdQ') (bessel_rc hσ hdP)
      (bessel_rc (sign_neg hσ) hdP') (bessel_rc hσ' hdQ) (bessel_rc (sign_neg hσ') hdQ')
      (zero_rc hdQ hdP (by rw [he', neg_neg]))
      (zero_rc hdP' hdQ' (by rw [he', neg_neg])) (hsep p hp) (hsep q hq)

end RC

/-! ### ℍ -/

section Quat

open Quaternion
open Amemiya (unitQ unitQ_re unitQ_zero)

variable {E : Type*} [AddCommGroup E] [Module ℍ E] {B : HForm ℍ E}
variable {α : Type u} [RelLattice α]

/-- Two definite subspaces of opposite sign intersect only in `0` (over `ℍ`). -/
theorem zero_ℍ {M N : Submodule ℍ E} {σ τ : ℝ} (hM : B.DefiniteWith M σ)
    (hN : B.DefiniteWith N τ) (hστ : τ = -σ) : M ⊓ N = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro v ⟨hvM, hvN⟩
  by_contra h0
  have h1 := hM v hvM h0
  have h2 := hN v hvN h0
  rw [hστ, neg_mul] at h2
  linarith

omit [RelLattice α] in
/-- **Bessel over `ℍ`.** The inner product of `HPart` is the real `σ·Re B`. After
normalizing, for each unit `βₖ ∈ {1, i, j, k}` the family `βₖ·ê_t` is real orthonormal, so
for fixed `z` only countably many `t` have `⟨βₖ·ê_t, z⟩ ≠ 0`. If `B(z, f_t) ≠ 0`, then
`Re(βₖ·B(ê_t, z)) ≠ 0` for some `k` (`unitQ_zero`); a union of four countable sets is
countable. -/
theorem bessel_ℍ {Q : Submodule ℍ E} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hd : B.DefiniteWith Q σ) : Bessel α B Q := by
  classical
  intro T f hf hf0 hfl z hz
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  let w : T → HPart B Q σ hd := fun t ↦ HPart.ofV ⟨f t, hf t⟩
  have hw0 : ∀ t, w t ≠ 0 := fun t h ↦ hf0 t (HPart.vec_eq_zero.2 h)
  let ê : T → HPart B Q σ hd := fun t ↦ (‖w t‖⁻¹ : ℝ) • w t
  have hêê : ∀ t, σ * (B (ê t).vec (ê t).vec).re = 1 := fun t ↦ by
    rw [← HPart.norm_sq, show ‖ê t‖ = 1 from norm_smul_inv_norm (𝕜 := ℝ) (hw0 t), one_pow]
  have hêv : ∀ t, (ê t).vec = ((‖w t‖⁻¹ : ℝ) : ℍ) • f t := fun t ↦ rfl
  have hr0 : ∀ t, ((‖w t‖⁻¹ : ℝ) : ℍ) ≠ 0 := fun t h ↦
    inv_ne_zero (norm_ne_zero_iff.2 (hw0 t)) (congrArg QuaternionAlgebra.re h)
  have hêorth : ∀ t t', t ≠ t' → B (ê t).vec (ê t').vec = 0 := fun t t' htt ↦ by
    rw [hêv, hêv, B.smul_left, B.smul_right, hfl t t' htt, zero_mul, mul_zero]
  -- an orthonormal family for each unit `βₖ`
  have hon : ∀ k : Fin 4, Orthonormal ℝ (fun t ↦ unitQ k • ê t) := by
    intro k
    rw [orthonormal_iff_ite]
    intro t t'
    rw [inner_block]
    by_cases htt : t = t'
    · subst htt
      rw [B.real (ê t).vec, re_real_mid, unitQ_re k.isLt k.isLt]
      simp only [↓reduceIte, mul_one, hêê]
    · rw [hêorth t t' htt, mul_zero, zero_mul, Quaternion.re_zero, mul_zero]
      simp [htt]
  let zz : HPart B Q σ hd := HPart.ofV ⟨z, hz⟩
  have hc : ∀ k : Fin 4,
      (Function.support fun t ↦ ‖inner ℝ (unitQ k • ê t) zz‖ ^ 2).Countable :=
    fun k ↦ ((hon k).inner_products_summable (x := zz)).countable_support
  refine Set.Countable.mono ?_ (Set.countable_iUnion hc)
  intro t ht
  -- `B(ê_t, z) ≠ 0`
  have h1 : B (ê t).vec z ≠ 0 := by
    rw [hêv, B.smul_left]
    exact mul_ne_zero (hr0 t) fun h ↦ ht (B.orth_symm.1 h)
  -- hence `Re(βₖ·B(ê_t, z)) ≠ 0` for some `k`
  obtain ⟨k, hk⟩ : ∃ k : Fin 4, (unitQ k * B (ê t).vec z).re ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h1 (unitQ_zero fun a ha ↦ hall ⟨a, ha⟩)
  refine Set.mem_iUnion.2 ⟨k, ?_⟩
  rw [Function.mem_support]
  intro h
  have h2 : inner ℝ (unitQ k • ê t) zz = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
  rw [HPart.inner_eq, HPart.vec_smul, B.smul_left] at h2
  exact hk ((mul_eq_zero.1 h2).resolve_left hσ0)

/-- **A splitting element for an indefinite form, over `ℍ`**: `P` has a sign `σ = ±1` and
`P′` the sign `−σ`. -/
theorem split_ℍ (hN : B.NonDegenerate) (c : Coordinatization α B) {p : α}
    (hp : Splitting p) (hind : ∀ σ : ℝ, ¬ B.DefiniteWith ⊤ σ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ IsCompl (c.f p).val (B.perp (c.f p).val) ∧
      B.DefiniteWith (c.f p).val σ ∧ B.DefiniteWith (c.f (p′)).val (-σ) := by
  obtain ⟨hp1, hp2, hp2', -⟩ := hp
  obtain ⟨hPc, ⟨σ, hσ, hdP, hvP⟩, ⟨τ, hτ, hdP', hvP'⟩⟩ := vectors_ℍ c hN hp1 hp2 hp2'
  have hτσ : τ = -σ := by
    by_contra h
    have hστ : τ = σ := by
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> first | rfl | norm_num at h
    subst hστ
    exact hind τ (whole_definite_complete (B := B) hPc hdP hdP' hvP hvP').1
  refine ⟨σ, hσ, hPc, hdP, ?_⟩
  rw [c.compl, ← hτσ]
  exact hdP'

/-- **Corollary in Section 6 of the paper (ℍ): same sign implies related.** See
`same_sign_rc`. -/
theorem same_sign_ℍ (hN : B.NonDegenerate) (c : Coordinatization α B) {p q : α}
    (hp : Splitting p) (hq : Splitting q) (hind : ∀ σ : ℝ, ¬ B.DefiniteWith ⊤ σ)
    (hsign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ B.DefiniteWith (c.f p).val σ ∧
      B.DefiniteWith (c.f q).val σ) :
    ∃ g : LatIso α α, g.g p = q := by
  obtain ⟨σ, hσ, hP, hdP, hdP'⟩ := split_ℍ hN c hp hind
  obtain ⟨σ', hσ', hQ, hdQ, hdQ'⟩ := split_ℍ hN c hq hind
  obtain ⟨σ₀, hσ₀, h0p, h0q⟩ := hsign
  obtain ⟨u, hu, hu0⟩ := vec_le hN c hp
  obtain ⟨w, hw, hw0⟩ := vec_le hN c hq
  have e1 : σ = σ₀ := sign_eq hσ hσ₀ (hdP u hu hu0) (h0p u hu hu0)
  have e2 : σ' = σ₀ := sign_eq hσ' hσ₀ (hdQ w hw hw0) (h0q w hw hw0)
  rw [e1] at hdP hdP' hσ
  rw [e2] at hdQ hdQ'
  apply (connected_iff_ℍ hN c hp hq).2
  exact dims_same hN c hP hQ (aniso_definite_ℍ hdP) (aniso_definite_ℍ hdP')
    (aniso_definite_ℍ hdQ) (aniso_definite_ℍ hdQ') (bessel_ℍ hσ hdP) (bessel_ℍ (sign_neg hσ) hdP')
    (bessel_ℍ hσ hdQ) (bessel_ℍ (sign_neg hσ) hdQ') (zero_ℍ hdQ hdP' rfl) (zero_ℍ hdP hdQ' rfl)

/-- **Corollary in Section 6 of the paper (ℍ): separable implies all related.** See
`separable_rc`. -/
theorem separable_ℍ (hN : B.NonDegenerate) (c : Coordinatization α B) {p q : α}
    (hp : Splitting p) (hq : Splitting q) (hind : ∀ σ : ℝ, ¬ B.DefiniteWith ⊤ σ)
    (hsep : ∀ x : α, Splitting x → ∀ S : Set α, OrthFam x S → S.Countable) :
    ∃ g : LatIso α α, g.g p = q := by
  obtain ⟨σ, hσ, hP, hdP, hdP'⟩ := split_ℍ hN c hp hind
  obtain ⟨σ', hσ', hQ, hdQ, hdQ'⟩ := split_ℍ hN c hq hind
  by_cases he : σ' = σ
  · subst he
    exact same_sign_ℍ hN c hp hq hind ⟨σ', hσ', hdP, hdQ⟩
  · have he' : σ' = -σ := by
      rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;>
        first | exact absurd rfl he | norm_num
    obtain ⟨-, -, -, ⟨rp⟩⟩ := id hp
    obtain ⟨-, -, -, ⟨rq⟩⟩ := id hq
    apply (connected_iff_ℍ hN c hp hq).2
    exact dims_opposite hN c rp rq hP hQ (aniso_definite_ℍ hdP) (aniso_definite_ℍ hdP')
      (aniso_definite_ℍ hdQ) (aniso_definite_ℍ hdQ') (bessel_ℍ hσ hdP)
      (bessel_ℍ (sign_neg hσ) hdP') (bessel_ℍ hσ' hdQ) (bessel_ℍ (sign_neg hσ') hdQ')
      (zero_ℍ hdQ hdP (by rw [he', neg_neg]))
      (zero_ℍ hdP' hdQ' (by rw [he', neg_neg])) (hsep p hp) (hsep q hq)

end Quat

/-! ### The Hilbert case: not all splitting elements are related -/

section Hilbert

open RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable {B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜}

/-- **In a Hilbert space every `M^⊥` is complete.** A Cauchy sequence `xₙ` in `M^⊥` has a
limit `y` in `E`. For `m ∈ M`, `|B(m, y)| = |B(m, xₙ − y)| ≤ ‖m‖·‖xₙ − y‖` (Cauchy–Schwarz),
which is arbitrarily small, so `y ∈ M^⊥`. -/
theorem complete_perp_rc (hH : B.IsSymm) (hd : Form.DefiniteWith B ⊤ 1)
    (hv : Form.Complete B ⊤ 1) (M : Submodule 𝕜 E) : Form.Complete B (Form.perp B M) 1 := by
  intro x hx hc
  obtain ⟨y, -, hy⟩ := hv x (fun _ ↦ Submodule.mem_top) hc
  refine ⟨y, ?_, hy⟩
  rw [Submodule.mem_orthogonalBilin]
  intro m hm
  change B m y = 0
  let mm : Form.HilbertPart B ⊤ 1 hH hd := Form.HilbertPart.ofV ⟨m, Submodule.mem_top⟩
  let d : ℕ → Form.HilbertPart B ⊤ 1 hH hd :=
    fun n ↦ Form.HilbertPart.ofV ⟨x n - y, Submodule.mem_top⟩
  -- `B(m, y) = −⟨m, xₙ − y⟩`
  have h1 : ∀ n, B m y = -inner 𝕜 mm (d n) := by
    intro n
    rw [Form.HilbertPart.inner_eq]
    change B m y = -(((1 : ℝ) : 𝕜) * B m (x n - y))
    have hxn : B m (x n) = 0 := (Submodule.mem_orthogonalBilin.1 (hx n)) m hm
    rw [map_sub, hxn, ofReal_one, one_mul, zero_sub, neg_neg]
  -- `|B(m, y)| ≤ ‖m‖·δ` for every `δ > 0`
  have key : ∀ δ > 0, ‖B m y‖ ≤ ‖mm‖ * δ := by
    intro δ hδ
    obtain ⟨N, hN⟩ := hy (δ ^ 2) (by positivity)
    have hdN : ‖d N‖ < δ := (Form.HilbertPart.norm_lt_iff hδ).2 (hN N le_rfl)
    calc ‖B m y‖ = ‖inner 𝕜 mm (d N)‖ := by rw [h1 N, norm_neg]
      _ ≤ ‖mm‖ * ‖d N‖ := norm_inner_le_norm _ _
      _ ≤ ‖mm‖ * δ := mul_le_mul_of_nonneg_left hdN.le (norm_nonneg _)
  -- hence `B(m, y) = 0`
  have h0 : ‖B m y‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖B m y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have h2 := key (‖B m y‖ / (‖mm‖ + 1)) (by positivity)
    have h3 : ‖mm‖ * (‖B m y‖ / (‖mm‖ + 1)) < ‖B m y‖ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg mm]
    linarith
  exact norm_eq_zero.1 h0

/-- **Example in Section 6 of the paper (ℝ, ℂ).** If `E` is an infinite-dimensional Hilbert
space (`B` definite and complete on all of `E`), then `L(E)` has two splitting elements that
are not related: `p = E` and `q = v^⊥` for some `v ≠ 0`. An automorphism fixes the top
element `E`, and `v^⊥` is not the top element. In terms of dimensions: `p′ = 0` has no atom
below it, `q′ = 𝕜·v` has one. So indefiniteness is needed in `same_sign_rc` and
`separable_rc`. -/
theorem hilbert_example (hH : B.IsSymm) (hN : (ofLin B hH).NonDegenerate)
    (hd : Form.DefiniteWith B ⊤ 1) (hv : Form.Complete B ⊤ 1)
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    letI := (ofLin B hH).relLattice hN
    ∃ p q : (ofLin B hH).Closed, Splitting p ∧ Splitting q ∧
      ¬ ∃ g : LatIso (ofLin B hH).Closed (ofLin B hH).Closed, g.g p = q := by
  let _ := (ofLin B hH).relLattice hN
  have hR := hH.isRefl
  have hdef : ∀ M : Submodule 𝕜 E, Form.DefiniteWith B M 1 :=
    fun M v _ hv0 ↦ hd v Submodule.mem_top hv0
  have hanis : ∀ z : E, B z z = 0 → z = 0 := fun z h ↦ by
    by_contra h0
    have := hd z Submodule.mem_top h0
    rw [h] at this
    simp at this
  -- `p = E`, with `E′ = 0`
  have hT : Form.perp B ⊤ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    exact hanis z ((Submodule.mem_orthogonalBilin.1 hz) z Submodule.mem_top)
  obtain ⟨K, hK⟩ := krein_rc_part_p hH hN (P := ⊤) (by rw [hT]; exact isCompl_top_bot)
    (Or.inl rfl) (Or.inl rfl) hd hv (by rw [hT]; exact Form.bot_definite 1)
    (by rw [hT]; exact Form.bot_complete 1)
    (by intro h; exact hinf (Module.Finite.equiv Submodule.topEquiv))
  -- `q = v^⊥` for some `v ≠ 0`
  have : Nontrivial E := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hinf inferInstance
  obtain ⟨v, hv0⟩ := exists_ne (0 : E)
  have hvv : B v v ≠ 0 := fun h ↦ hv0 (hanis v h)
  set L : Submodule 𝕜 E := 𝕜 ∙ v with hLdef
  -- `E = L ⊕ L^⊥`
  have hC : IsCompl L (Form.perp B L) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro z hzL hzP
      exact hanis z ((Submodule.mem_orthogonalBilin.1 hzP) z hzL)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      let t := B v x / B v v
      refine Submodule.mem_sup.2 ⟨t • v, Submodule.mem_span_singleton.2 ⟨t, rfl⟩,
        x - t • v, ?_, by abel⟩
      rw [Submodule.mem_orthogonalBilin]
      intro n hn
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hn
      change B (c • v) (x - t • v) = 0
      rw [LinearMap.map_smulₛₗ₂, map_sub, map_smul, smul_eq_mul, smul_eq_mul,
        div_mul_cancel₀ _ hvv, sub_self, mul_zero]
  -- `L` is closed: `L′′ = L`
  have hLL : Form.perp B (Form.perp B L) = L := by
    refine le_antisymm (fun y hy ↦ ?_) (Form.le_perp_perp hR L)
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Submodule.mem_sup.1 (hC.sup_eq_top ▸ Submodule.mem_top (x := y))
    have hb' : b ∈ Form.perp B (Form.perp B L) := by
      have : b = (a + b) - a := by abel
      rw [this]
      exact Submodule.sub_mem _ hy (Form.le_perp_perp hR L ha)
    rw [hanis b ((Submodule.mem_orthogonalBilin.1 hb') b hb), add_zero]
    exact ha
  have hvL : Form.Complete B L 1 := by
    have := complete_perp_rc hH hd hv (Form.perp B L)
    rwa [hLL] at this
  -- `L^⊥` is infinite-dimensional
  have hPinf : ¬ FiniteDimensional 𝕜 (Form.perp B L) := by
    intro h
    exact hinf (finite_sum_alg hC inferInstance h)
  obtain ⟨K', hK'⟩ := krein_rc_part_p hH hN (P := Form.perp B L)
    (by rw [hLL]; exact hC.symm) (Or.inl rfl) (Or.inl rfl) (hdef _)
    (complete_perp_rc hH hd hv L) (by rw [hLL]; exact hdef L) (by rw [hLL]; exact hvL) hPinf
  refine ⟨K.p, K'.p, ⟨K.K1, K.K2, K.K2', ⟨K.soler⟩⟩, ⟨K'.K1, K'.K2, K'.K2', ⟨K'.soler⟩⟩, ?_⟩
  rintro ⟨g, hg⟩
  -- `g p` is the top element
  have htop : ∀ y, y ≼ g.g K.p := by
    intro y
    obtain ⟨x, rfl⟩ := g.surj y
    refine (g.rle_iff x K.p).1 ?_
    change x.val ≤ K.p.val
    rw [hK]
    exact le_top
  -- so `L ≤ v^⊥`, and `v` would be orthogonal to itself
  let l : (ofLin B hH).Closed := ⟨L, by rw [perp_ofLin, perp_ofLin]; exact hLL⟩
  have hl : L ≤ Form.perp B L := by
    have h := htop l
    rw [hg] at h
    change L ≤ K'.p.val at h
    rwa [hK'] at h
  exact hv0 (hanis v ((Submodule.mem_orthogonalBilin.1
    (hl (Submodule.mem_span_singleton_self v))) v (Submodule.mem_span_singleton_self v)))

end Hilbert

end HForm

end KreinLattice
