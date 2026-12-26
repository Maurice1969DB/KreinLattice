import KreinLattice.Form.Step6
import KreinLattice.Form.HilbertPart
import KreinLattice.Form.Standard
import KreinLattice.Form.Step2
import KreinLattice.Form.Step5RC
import KreinLattice.Converse.RC
import KreinLattice.Dynamics.Distance
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.Complemented

/-!
# A positive element is complemented iff it lies at finite distance

Let `E = P ⊕ P′` be a Krein space (`P` positive and complete, `P′` negative and complete), with
`J = 1` on `P` and `J = −1` on `P′`, and `⟪x, y⟫_J = B(Jx, y)` the inner product of the
associated Hilbert space. Let `L` be a closed (`L′′ = L`) positive subspace. Then

  `L + L′ = E`   iff   there is a `C` with `⟪a, a⟫_J ≤ C · B(a, a)` for all `a ∈ L`

(`isCompl_iff_bounded`). The right-hand side says that `L` is *uniformly* positive.

This file proves Proposition 6.8 of the paper over `ℝ` and `ℂ`: the equivalence of (a) K2, (b)
`L + L′ = E` and (c) the bound (`isCompl_iff_bounded`, `oml_iff_bounded`), and the statements
about the operator `C` (`cOp_bounded`, `cOp_hilbert`, `oml_iff_cOp`). The quaternions, the
sentence on splitting elements and the comparison with the literature are in the paper only.
The link with the distance of `Distance.lean` (`formJ_eq_cosh`) is not in the paper.

If moreover `L′` is negative (so K1 holds for `L`), the same bound is equivalent to K2: the
orthomodular law below `L` and below `L′` (`oml_iff_bounded`). So such an `L` is a splitting
element iff it lies at finite distance from `P`.

In terms of distance: for a positive vector `a` with component `a₊` in `P`,

  `⟪a, a⟫_J = cosh d · B(a, a)`,

where `d` is the distance of `Distance.lean` between the atoms `ℂ a` and `ℂ a₊`
(`formJ_eq_cosh`, over `ℂ`). So the bound says: every atom of `L` lies within a bounded distance
of its shadow in `P`. A closed positive subspace is complemented iff it lies at finite distance
from `P`.

In an infinite-dimensional Krein space there are maximal positive subspaces `L` with `L ∩ L′ = 0`
and `L + L′` dense but not everything. By this theorem they lie at infinite distance. In the
language of PT-symmetric quantum mechanics: `L` gives a bounded `C`-operator iff the distance
is finite.

The C-operator of `L` is `jOp hCL 1 (-1)`: `+1` on `L` and `−1` on `L′`. It is bounded for the
inner product of `J` (`cOp_bounded`), the form `B(C x, y)` makes `E` a Hilbert space
(`cOp_hilbert`), and K2 for `L` is equivalent to the existence of this bounded operator
(`oml_iff_cOp`).

## Proof

* `⇐` (`isCompl_of_bounded`): with the bound, `B` and `⟪·,·⟫_J` give equivalent norms on `L`,
  so `L` is a Hilbert space for `B` (`complete_of_bounded`). For `x ∈ E` the functional
  `w ↦ B(x, w)` on `L` is bounded, and the Riesz representation theorem gives `a ∈ L` with
  `x − a ∈ L′`.
* `⇒` (`bounded_of_isCompl`): `L` and `L′` are closed in the Hilbert space of `J`, so the
  projection `π` on `L` along `L′` is bounded (closed graph theorem). For `a ∈ L` put
  `ℓ = π(Ja)`; then `⟪a, a⟫_J = B(ℓ, a)`, and Cauchy–Schwarz in `L` gives
  `⟪a, a⟫_J ≤ ‖π‖² B(a, a)`.
* K2 (`oml_iff_bounded`): K2 gives `L + L′ = E` by Lemma 5.4 of the paper. Conversely, with
  the bound `L` is a Hilbert space; exchanging plus and minus (the form `−B`) shows the same
  for `L′` (`complete_perp`); and in a complemented Hilbert part the projection theorem gives
  the orthomodular law (`oml_of_complete`).
* The C-operator (`cOp_bounded`): for `a` the projection of `x` on `L`, `B(a, a) = B(a, x)`,
  and Cauchy–Schwarz with the bound gives `⟪a, a⟫_J ≤ C² ⟪x, x⟫_J` (`proj_bounded`). Since
  `C x = 2a − x`, the parallelogram law finishes the proof.
-/

namespace KreinLattice.Dynamics

open RCLike Submodule KreinLattice.Form KreinLattice.Form.HilbertPart

section General

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable {B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜}

variable (hH : B.IsSymm) {P : Submodule 𝕜 E} (hC : IsCompl P (perp B P))
  (hdP : DefiniteWith B P 1) (hvP : Complete B P 1)
  (hdQ : DefiniteWith B (perp B P) (-1)) (hvQ : Complete B (perp B P) (-1))

/-! ### The form and the inner product of `J` -/

include hH hdQ in
/-- `B(x, x) ≤ ⟪x, x⟫_J`. -/
theorem form_le_formJ (x : E) : re (B x x) ≤ re (formJ hC 1 (-1) x x) := by
  have hR := hH.isRefl
  have e1 : jOp hC 1 1 x = x := by
    rw [jOp_apply]
    simp only [ofReal_one, one_smul]
    exact projection_add_projection_eq_self hC x
  have h1 := formJ_formula hC 1 1 hR x x
  rw [e1] at h1
  have h2 := formJ_formula hC 1 (-1) hR x x
  have hneg := nonneg hdQ (projection_apply_mem hC.symm x)
  rw [formJ_apply, h2, h1]
  simp only [ofReal_one, one_mul, neg_mul, map_add, map_neg]
  linarith

include hH in
/-- `J` preserves the inner product of `J`: `⟪Ja, Ja⟫_J = ⟪a, a⟫_J`. -/
theorem formJ_jOp (a : E) :
    formJ hC 1 (-1) (jOp hC 1 (-1) a) (jOp hC 1 (-1) a) = formJ hC 1 (-1) a a := by
  rw [formJ_apply, jOp_jOp hC (Or.inl rfl) (Or.inr rfl), ← jOp_selfAdjoint hC 1 (-1) hH.isRefl]
  rfl

include hH hdP hvP hdQ hvQ in
/-- **Cauchy–Schwarz for `B` against the inner product of `J`**:
`|B(w, u)|² ≤ ⟪w, w⟫_J ⟪u, u⟫_J`. -/
theorem cs_formJ (w u : E) :
    ‖B w u‖ ^ 2 ≤ re (formJ hC 1 (-1) w w) * re (formJ hC 1 (-1) u u) := by
  have hFH : (formJ hC 1 (-1)).IsSymm := formJ_hermitian hC hH
  obtain ⟨hFd, -⟩ := formJ_hilbert hH hC (Or.inl rfl) hdP hvP hdQ hvQ
  let x : HilbertPart (formJ hC 1 (-1)) ⊤ 1 hFH hFd := ofV ⟨jOp hC 1 (-1) w, mem_top⟩
  let y : HilbertPart (formJ hC 1 (-1)) ⊤ 1 hFH hFd := ofV ⟨u, mem_top⟩
  have h := norm_inner_le_norm (𝕜 := 𝕜) x y
  have e : inner 𝕜 x y = B w u := by
    change ((1 : ℝ) : 𝕜) * formJ hC 1 (-1) (jOp hC 1 (-1) w) u = B w u
    rw [ofReal_one, one_mul, formJ_apply, jOp_jOp hC (Or.inl rfl) (Or.inr rfl)]
  have nx : ‖x‖ ^ 2 = re (formJ hC 1 (-1) w w) := by
    rw [norm_sq]
    change (1 : ℝ) * re (formJ hC 1 (-1) (jOp hC 1 (-1) w) (jOp hC 1 (-1) w)) = _
    rw [one_mul, formJ_jOp hH hC]
  have ny : ‖y‖ ^ 2 = re (formJ hC 1 (-1) u u) := by
    rw [norm_sq]
    change (1 : ℝ) * re (formJ hC 1 (-1) u u) = _
    rw [one_mul]
  rw [e] at h
  calc ‖B w u‖ ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = re (formJ hC 1 (-1) w w) * re (formJ hC 1 (-1) u u) := by rw [mul_pow, nx, ny]

/-! ### Bounded distance gives a complement -/

include hH hdP hvP hdQ hvQ in
/-- A closed positive `L` with the bound is complete for `B`: a Hilbert space. -/
theorem complete_of_bounded {L : Submodule 𝕜 E} (hLc : perp B (perp B L) = L)
    (hLpos : DefiniteWith B L 1) {C : ℝ}
    (hb : ∀ a ∈ L, re (formJ hC 1 (-1) a a) ≤ C * re (B a a)) : Complete B L 1 := by
  have hR := hH.isRefl
  obtain ⟨hFd, hFv⟩ := formJ_hilbert hH hC (Or.inl rfl) hdP hvP hdQ hvQ
  have hC0 : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC1 : ∀ a ∈ L, re (formJ hC 1 (-1) a a) ≤ max C 1 * re (B a a) := fun a ha ↦
    (hb a ha).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by simpa using nonneg hLpos ha))
  intro x hx hcauchy
  -- the sequence is Cauchy for `J`, so it converges in `E`
  obtain ⟨v, -, hlim⟩ := hFv x (fun _ ↦ mem_top) (by
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε / max C 1) (div_pos hε hC0)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 := hN m hm n hn
    have h2 := hC1 _ (L.sub_mem (hx m) (hx n))
    rw [one_mul] at h1 ⊢
    calc re (formJ hC 1 (-1) (x m - x n) (x m - x n))
        ≤ max C 1 * re (B (x m - x n) (x m - x n)) := h2
      _ < max C 1 * (ε / max C 1) := mul_lt_mul_of_pos_left h1 hC0
      _ = ε := by field_simp)
  -- the limit lies in `L`, because `L` is closed
  have hvL : v ∈ L := by
    rw [← hLc]
    refine mem_orthogonalBilin.mpr fun w hw ↦ ?_
    change B w v = 0
    by_contra hne
    have hpos : 0 < ‖B w v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
    have hFw : 0 ≤ re (formJ hC 1 (-1) w w) := by
      simpa using nonneg hFd (mem_top : w ∈ (⊤ : Submodule 𝕜 E))
    have hden : 0 < re (formJ hC 1 (-1) w w) + 1 := by linarith
    obtain ⟨N, hN⟩ := hlim (‖B w v‖ ^ 2 / (re (formJ hC 1 (-1) w w) + 1)) (div_pos hpos hden)
    have h1 := hN N le_rfl
    rw [one_mul] at h1
    have h0 : B w (x N) = 0 := hR _ _ (mem_orthogonalBilin.mp hw (x N) (hx N))
    have e : B w (x N - v) = -B w v := by rw [map_sub, h0, zero_sub]
    have h2 := cs_formJ hH hC hdP hvP hdQ hvQ w (x N - v)
    rw [e, norm_neg] at h2
    have h3 : re (formJ hC 1 (-1) w w) * re (formJ hC 1 (-1) (x N - v) (x N - v)) ≤
        re (formJ hC 1 (-1) w w) * (‖B w v‖ ^ 2 / (re (formJ hC 1 (-1) w w) + 1)) :=
      mul_le_mul_of_nonneg_left h1.le hFw
    have h4 : re (formJ hC 1 (-1) w w) * (‖B w v‖ ^ 2 / (re (formJ hC 1 (-1) w w) + 1)) <
        ‖B w v‖ ^ 2 := by
      rw [← mul_div_assoc, div_lt_iff₀ hden]
      nlinarith
    linarith
  -- and the sequence converges to it for `B`
  refine ⟨v, hvL, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N, fun n hn ↦ lt_of_le_of_lt ?_ (hN n hn)⟩
  rw [one_mul, one_mul]
  exact form_le_formJ hH hC hdQ _

include hH hdP hvP hdQ hvQ in
/-- **Bounded distance gives a complement.** A closed positive `L` with
`⟪a, a⟫_J ≤ C · B(a, a)` on `L` satisfies `L + L′ = E`. -/
theorem isCompl_of_bounded {L : Submodule 𝕜 E} (hLc : perp B (perp B L) = L)
    (hLpos : DefiniteWith B L 1) {C : ℝ}
    (hb : ∀ a ∈ L, re (formJ hC 1 (-1) a a) ≤ C * re (B a a)) : IsCompl L (perp B L) := by
  have hR := hH.isRefl
  obtain ⟨hFd, -⟩ := formJ_hilbert hH hC (Or.inl rfl) hdP hvP hdQ hvQ
  have hC0 : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC1 : ∀ a ∈ L, re (formJ hC 1 (-1) a a) ≤ max C 1 * re (B a a) := fun a ha ↦
    (hb a ha).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by simpa using nonneg hLpos ha))
  have hLv := complete_of_bounded hH hC hdP hvP hdQ hvQ hLc hLpos hb
  have : CompleteSpace (HilbertPart B L 1 hH hLpos) := complete_of_complete hH hLpos hLv
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · -- a vector of `L ∩ L′` has length zero
    refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
    obtain ⟨hvL, hvP'⟩ := mem_inf.mp hv
    by_contra hv0
    have hpos := hLpos v hvL hv0
    have h0 : B v v = 0 := mem_orthogonalBilin.mp hvP' v hvL
    rw [h0, map_zero, mul_zero] at hpos
    exact lt_irrefl _ hpos
  · refine eq_top_iff.mpr fun x _ ↦ ?_
    -- the functional `w ↦ B(x, w)` on the Hilbert space `L`
    let φ₀ : HilbertPart B L 1 hH hLpos →ₗ[𝕜] 𝕜 := (B x).comp L.subtype
    have hφ : ∀ w : HilbertPart B L 1 hH hLpos, φ₀ w = B x w.vec := fun _ ↦ rfl
    have hFx : 0 ≤ re (formJ hC 1 (-1) x x) := by
      simpa using nonneg hFd (mem_top : x ∈ (⊤ : Submodule 𝕜 E))
    have bound : ∀ w : HilbertPart B L 1 hH hLpos,
        ‖φ₀ w‖ ≤ √(re (formJ hC 1 (-1) x x) * max C 1) * ‖w‖ := by
      intro w
      have h1 := cs_formJ hH hC hdP hvP hdQ hvQ x w.vec
      have h2 := hC1 w.vec w.vec_mem
      have h3 : ‖w‖ ^ 2 = re (B w.vec w.vec) := by rw [norm_sq, one_mul]
      have h4 : ‖φ₀ w‖ ^ 2 ≤ re (formJ hC 1 (-1) x x) * max C 1 * ‖w‖ ^ 2 := by
        rw [hφ, h3]
        calc ‖B x w.vec‖ ^ 2
            ≤ re (formJ hC 1 (-1) x x) * re (formJ hC 1 (-1) w.vec w.vec) := h1
          _ ≤ re (formJ hC 1 (-1) x x) * (max C 1 * re (B w.vec w.vec)) :=
            mul_le_mul_of_nonneg_left h2 hFx
          _ = re (formJ hC 1 (-1) x x) * max C 1 * re (B w.vec w.vec) := by ring
      calc ‖φ₀ w‖ ≤ √(re (formJ hC 1 (-1) x x) * max C 1 * ‖w‖ ^ 2) :=
            Real.le_sqrt_of_sq_le h4
        _ = √(re (formJ hC 1 (-1) x x) * max C 1) * ‖w‖ := by
            rw [Real.sqrt_mul (mul_nonneg hFx hC0.le), Real.sqrt_sq (norm_nonneg _)]
    -- Riesz: it is `B(a, ·)` for some `a ∈ L`
    let φ := φ₀.mkContinuous _ bound
    let a := (InnerProductSpace.toDual 𝕜 (HilbertPart B L 1 hH hLpos)).symm φ
    have ha : ∀ w : HilbertPart B L 1 hH hLpos, B a.vec w.vec = B x w.vec := by
      intro w
      have h := InnerProductSpace.toDual_symm_apply (𝕜 := 𝕜) (x := w) (y := φ)
      rw [inner_eq, ofReal_one, one_mul] at h
      exact h
    refine mem_sup.mpr ⟨a.vec, a.vec_mem, x - a.vec, ?_, add_sub_cancel _ _⟩
    refine mem_orthogonalBilin.mpr fun l hl ↦ hR _ _ ?_
    have h := ha (ofV ⟨l, hl⟩)
    change B (x - a.vec) l = 0
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact h.symm

/-! ### A complement gives bounded distance -/

include hH hdP hvP hdQ hvQ in
/-- **A complement gives bounded distance.** If the closed positive `L` satisfies
`L + L′ = E`, then `⟪a, a⟫_J ≤ C · B(a, a)` on `L` for some `C`. The constant is the square of
the norm of the projection on `L` along `L′`. -/
theorem bounded_of_isCompl {L : Submodule 𝕜 E} (hLc : perp B (perp B L) = L)
    (hLpos : DefiniteWith B L 1) (hCL : IsCompl L (perp B L)) :
    ∃ C : ℝ, ∀ a ∈ L, re (formJ hC 1 (-1) a a) ≤ C * re (B a a) := by
  have hR := hH.isRefl
  have hFH : (formJ hC 1 (-1)).IsSymm := formJ_hermitian hC hH
  obtain ⟨hFd, hFv⟩ := formJ_hilbert hH hC (Or.inl rfl) hdP hvP hdQ hvQ
  have : CompleteSpace (HilbertPart (formJ hC 1 (-1)) ⊤ 1 hFH hFd) :=
    complete_of_complete hFH hFd hFv
  -- the Hilbert space of `J`, with its map to `E`
  let ι : HilbertPart (formJ hC 1 (-1)) ⊤ 1 hFH hFd →ₗ[𝕜] E := (⊤ : Submodule 𝕜 E).subtype
  -- an orthogonal complement for `B` is closed in the Hilbert space of `J`
  have closed : ∀ S : Submodule 𝕜 E, IsClosed
      (((perp B S).comap ι : Submodule 𝕜 (HilbertPart (formJ hC 1 (-1)) ⊤ 1 hFH hFd)) :
        Set (HilbertPart (formJ hC 1 (-1)) ⊤ 1 hFH hFd)) := by
    intro S
    have hset : (((perp B S).comap ι :
        Submodule 𝕜 (HilbertPart (formJ hC 1 (-1)) ⊤ 1 hFH hFd)) :
          Set (HilbertPart (formJ hC 1 (-1)) ⊤ 1 hFH hFd)) =
        ⋂ s ∈ S, {h | inner 𝕜
          (ofV ⟨jOp hC 1 (-1) s, mem_top⟩ : HilbertPart (formJ hC 1 (-1)) ⊤ 1 hFH hFd) h = 0} := by
      ext h
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe, mem_comap]
      constructor
      · intro hh s hs
        change ((1 : ℝ) : 𝕜) * formJ hC 1 (-1) (jOp hC 1 (-1) s) h.vec = 0
        rw [ofReal_one, one_mul, formJ_apply, jOp_jOp hC (Or.inl rfl) (Or.inr rfl)]
        exact mem_orthogonalBilin.mp hh s hs
      · intro hh
        refine mem_orthogonalBilin.mpr fun s hs ↦ ?_
        have h1 : ((1 : ℝ) : 𝕜) * formJ hC 1 (-1) (jOp hC 1 (-1) s) h.vec = 0 := hh s hs
        rw [ofReal_one, one_mul, formJ_apply, jOp_jOp hC (Or.inl rfl) (Or.inr rfl)] at h1
        exact h1
    rw [hset]
    exact isClosed_biInter fun s _ ↦
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hclM := closed L
  have hclL := closed (perp B L)
  rw [hLc] at hclL
  -- `L` and `L′` are complementary there too
  have hIs : IsCompl (L.comap ι) ((perp B L).comap ι) := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · refine (Submodule.eq_bot_iff _).mpr fun h hh ↦ ?_
      obtain ⟨h1, h2⟩ := mem_inf.mp hh
      have h3 : h.vec ∈ L ⊓ perp B L := ⟨h1, h2⟩
      rw [hCL.inf_eq_bot, mem_bot] at h3
      exact vec_eq_zero.mp h3
    · refine eq_top_iff.mpr fun h _ ↦ ?_
      have h1 : h.vec ∈ L ⊔ perp B L := by rw [hCL.sup_eq_top]; exact mem_top
      obtain ⟨a, ha, b, hb, hab⟩ := mem_sup.mp h1
      refine mem_sup.mpr ⟨ofV ⟨a, mem_top⟩, ha, ofV ⟨b, mem_top⟩, hb, ?_⟩
      have h2 : ((ofV ⟨a, mem_top⟩ : HilbertPart (formJ hC 1 (-1)) ⊤ 1 hFH hFd) +
          ofV ⟨b, mem_top⟩ - h).vec = 0 := by
        change a + b - h.vec = 0
        rw [hab, sub_self]
      exact sub_eq_zero.mp (vec_eq_zero.mp h2)
  -- so the projection on `L` along `L′` is bounded
  have hT := hIs.isTopCompl_of_isClosed hclL hclM
  let π := (L.comap ι).projectionOntoL ((perp B L).comap ι) hT
  refine ⟨‖π‖ ^ 2, fun a ha ↦ ?_⟩
  let h : HilbertPart (formJ hC 1 (-1)) ⊤ 1 hFH hFd := ofV ⟨jOp hC 1 (-1) a, mem_top⟩
  let ℓ : HilbertPart (formJ hC 1 (-1)) ⊤ 1 hFH hFd := (π h : L.comap ι)
  have hℓL : ℓ.vec ∈ L := (π h).property
  have hrest : (h - ℓ).vec ∈ perp B L := by
    have h0 : π (h - ℓ) = 0 := by
      rw [map_sub, Submodule.projectionOntoL_apply_left hT (π h), sub_self]
    exact (Submodule.projectionOntoL_apply_eq_zero_iff hT).mp h0
  -- `⟪a, a⟫_J = B(ℓ, a)`
  have eF : formJ hC 1 (-1) a a = B ℓ.vec a := by
    have h0 : B (jOp hC 1 (-1) a - ℓ.vec) a = 0 := hR _ _ (mem_orthogonalBilin.mp hrest a ha)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
    rw [formJ_apply, h0]
  -- Cauchy–Schwarz in the positive `L`
  have cs : ‖B ℓ.vec a‖ ^ 2 ≤ re (B ℓ.vec ℓ.vec) * re (B a a) := by
    let u : HilbertPart B L 1 hH hLpos := ofV ⟨ℓ.vec, hℓL⟩
    let w : HilbertPart B L 1 hH hLpos := ofV ⟨a, ha⟩
    have h1 := norm_inner_le_norm (𝕜 := 𝕜) u w
    have e : inner 𝕜 u w = B ℓ.vec a := by
      change ((1 : ℝ) : 𝕜) * B ℓ.vec a = B ℓ.vec a
      rw [ofReal_one, one_mul]
    have nu : ‖u‖ ^ 2 = re (B ℓ.vec ℓ.vec) := by
      rw [norm_sq]
      change (1 : ℝ) * re (B ℓ.vec ℓ.vec) = _
      rw [one_mul]
    have nw : ‖w‖ ^ 2 = re (B a a) := by
      rw [norm_sq]
      change (1 : ℝ) * re (B a a) = _
      rw [one_mul]
    rw [e] at h1
    calc ‖B ℓ.vec a‖ ^ 2 ≤ (‖u‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = re (B ℓ.vec ℓ.vec) * re (B a a) := by rw [mul_pow, nu, nw]
  -- the projection is bounded
  have nℓ : re (formJ hC 1 (-1) ℓ.vec ℓ.vec) ≤ ‖π‖ ^ 2 * re (formJ hC 1 (-1) a a) := by
    have h1 : ‖ℓ‖ ≤ ‖π‖ * ‖h‖ := π.le_opNorm h
    have e1 : ‖ℓ‖ ^ 2 = re (formJ hC 1 (-1) ℓ.vec ℓ.vec) := by rw [norm_sq, one_mul]
    have e2 : ‖h‖ ^ 2 = re (formJ hC 1 (-1) a a) := by
      rw [norm_sq]
      change (1 : ℝ) * re (formJ hC 1 (-1) (jOp hC 1 (-1) a) (jOp hC 1 (-1) a)) = _
      rw [one_mul, formJ_jOp hH hC]
    calc re (formJ hC 1 (-1) ℓ.vec ℓ.vec) = ‖ℓ‖ ^ 2 := e1.symm
      _ ≤ (‖π‖ * ‖h‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖π‖ ^ 2 * re (formJ hC 1 (-1) a a) := by rw [mul_pow, e2]
  have hBℓ : re (B ℓ.vec ℓ.vec) ≤ re (formJ hC 1 (-1) ℓ.vec ℓ.vec) :=
    form_le_formJ hH hC hdQ _
  have hFa : 0 ≤ re (formJ hC 1 (-1) a a) := by
    simpa using nonneg hFd (mem_top : a ∈ (⊤ : Submodule 𝕜 E))
  have hBa : 0 ≤ re (B a a) := by simpa using nonneg hLpos ha
  have hsq : re (formJ hC 1 (-1) a a) ^ 2 ≤
      ‖π‖ ^ 2 * re (formJ hC 1 (-1) a a) * re (B a a) := by
    have h1 : re (formJ hC 1 (-1) a a) ≤ ‖B ℓ.vec a‖ := by
      rw [eF]
      exact re_le_norm _
    calc re (formJ hC 1 (-1) a a) ^ 2 ≤ ‖B ℓ.vec a‖ ^ 2 := pow_le_pow_left₀ hFa h1 2
      _ ≤ re (B ℓ.vec ℓ.vec) * re (B a a) := cs
      _ ≤ ‖π‖ ^ 2 * re (formJ hC 1 (-1) a a) * re (B a a) :=
        mul_le_mul_of_nonneg_right (hBℓ.trans nℓ) hBa
  rcases hFa.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (sq_nonneg _) hBa
  · have h1 : re (formJ hC 1 (-1) a a) * re (formJ hC 1 (-1) a a) ≤
        re (formJ hC 1 (-1) a a) * (‖π‖ ^ 2 * re (B a a)) := by nlinarith
    exact le_of_mul_le_mul_left h1 hpos

include hH hdP hvP hdQ hvQ in
/-- **A closed positive element is complemented iff it lies at finite distance**:
`L + L′ = E` iff `⟪a, a⟫_J ≤ C · B(a, a)` on `L` for some `C`. -/
theorem isCompl_iff_bounded {L : Submodule 𝕜 E} (hLc : perp B (perp B L) = L)
    (hLpos : DefiniteWith B L 1) :
    IsCompl L (perp B L) ↔ ∃ C : ℝ, ∀ a ∈ L, re (formJ hC 1 (-1) a a) ≤ C * re (B a a) :=
  ⟨bounded_of_isCompl hH hC hdP hvP hdQ hvQ hLc hLpos,
    fun ⟨_, hb⟩ ↦ isCompl_of_bounded hH hC hdP hvP hdQ hvQ hLc hLpos hb⟩

/-! ### Splitting is the same as finite distance -/

/-- `′` is the same for `−B` as for `B`. -/
theorem perp_neg (S : Submodule 𝕜 E) : perp (-B) S = perp B S := by
  ext y
  constructor
  · intro h
    refine mem_orthogonalBilin.mpr fun n hn ↦ ?_
    have h1 : (-B) n y = 0 := mem_orthogonalBilin.mp h n hn
    rw [LinearMap.neg_apply, LinearMap.neg_apply, neg_eq_zero] at h1
    exact h1
  · intro h
    refine mem_orthogonalBilin.mpr fun n hn ↦ ?_
    have h1 : B n y = 0 := mem_orthogonalBilin.mp h n hn
    change (-B) n y = 0
    rw [LinearMap.neg_apply, LinearMap.neg_apply, h1, neg_zero]

/-- `−B` is hermitian. -/
theorem neg_isSymm (hH : B.IsSymm) : (-B).IsSymm :=
  ⟨fun x y ↦ by
    simp only [LinearMap.neg_apply, map_neg]
    rw [hH.eq]⟩

/-- Definite with sign `σ` for `B` is definite with sign `−σ` for `−B`. -/
theorem definite_neg {Q : Submodule 𝕜 E} {σ : ℝ} (h : DefiniteWith B Q σ) :
    DefiniteWith (-B) Q (-σ) := fun v hv hv0 ↦ by
  have h1 := h v hv hv0
  simp only [LinearMap.neg_apply, map_neg]
  rw [neg_mul_neg]
  exact h1

/-- Complete with sign `σ` for `B` is complete with sign `−σ` for `−B`. -/
theorem complete_neg {Q : Submodule 𝕜 E} {σ : ℝ} (h : Complete B Q σ) :
    Complete (-B) Q (-σ) := by
  intro x hx hc
  obtain ⟨v, hv, hlim⟩ := h x hx (fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 := hN m hm n hn
    simp only [LinearMap.neg_apply, map_neg] at h1
    rw [neg_mul_neg] at h1
    exact h1)
  refine ⟨v, hv, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  simp only [LinearMap.neg_apply, map_neg]
  rw [neg_mul_neg]
  exact hN n hn

/-- The orthomodular law below a complemented, definite and complete `Q`: project inside the
Hilbert space `Q`. -/
theorem oml_of_complete (hH : B.IsSymm) {Q : Submodule 𝕜 E} (hCQ : IsCompl Q (perp B Q))
    {σ : ℝ} (hσ : σ ≠ 0) (hd : DefiniteWith B Q σ) (hv : Complete B Q σ) : OMLin B Q := by
  have hR := hH.isRefl
  intro X Y hX hY hXY hYQ
  apply le_antisymm
  · -- `X + (Y ∩ X′) ≤ Y`, hence also its closure
    have hle : X ⊔ (Y ⊓ perp B X) ≤ Y := sup_le hXY inf_le_left
    calc perp B (perp B (X ⊔ (Y ⊓ perp B X))) ≤ perp B (perp B Y) :=
          perp_anti B (perp_anti B hle)
      _ = Y := hY
  · -- `Y ≤ X + (Y ∩ X′)`
    intro z hz
    obtain ⟨a, ha, hb⟩ := HForm.projection_rc hH hCQ hσ hd hv X hX (hXY.trans hYQ) z (hYQ hz)
    apply le_perp_perp hR
    rw [show z = a + (z - a) by abel]
    exact Submodule.add_mem_sup ha ⟨Y.sub_mem hz (hXY ha), hb⟩

include hH hC hdP hvP hdQ hvQ in
/-- If the closed positive `L` has a negative complement `L′` and `L + L′ = E`, then `L′` is
complete for `−B`. Proof: exchange the roles of plus and minus (the form `−B`, with `P′` as
positive part) and apply `bounded_of_isCompl` and `complete_of_bounded` to `L′`. -/
theorem complete_perp {L : Submodule 𝕜 E} (hLc : perp B (perp B L) = L)
    (hLneg : DefiniteWith B (perp B L) (-1)) (hCL : IsCompl L (perp B L)) :
    Complete B (perp B L) (-1) := by
  have hR := hH.isRefl
  have hPP : perp B (perp B P) = P := closed_of_compl hR hC hdQ
  have hH' : (-B).IsSymm := neg_isSymm hH
  have hC' : IsCompl (perp B P) (perp (-B) (perp B P)) := by
    rw [perp_neg, hPP]
    exact hC.symm
  have hdP' : DefiniteWith (-B) (perp B P) 1 := by simpa using definite_neg hdQ
  have hvP' : Complete (-B) (perp B P) 1 := by simpa using complete_neg hvQ
  have hdQ' : DefiniteWith (-B) (perp (-B) (perp B P)) (-1) := by
    rw [perp_neg, hPP]
    exact definite_neg hdP
  have hvQ' : Complete (-B) (perp (-B) (perp B P)) (-1) := by
    rw [perp_neg, hPP]
    exact complete_neg hvP
  have hLc' : perp (-B) (perp (-B) (perp B L)) = perp B L := by
    rw [perp_neg, perp_neg, hLc]
  have hLpos' : DefiniteWith (-B) (perp B L) 1 := by simpa using definite_neg hLneg
  have hCL' : IsCompl (perp B L) (perp (-B) (perp B L)) := by
    rw [perp_neg, hLc]
    exact hCL.symm
  obtain ⟨C', hb'⟩ := bounded_of_isCompl hH' hC' hdP' hvP' hdQ' hvQ' hLc' hLpos' hCL'
  have h1 := complete_of_bounded hH' hC' hdP' hvP' hdQ' hvQ' hLc' hLpos' hb'
  have h2 := complete_neg h1
  rwa [neg_neg] at h2

include hH hdP hvP hdQ hvQ in
/-- **Splitting is the same as finite distance.** Let `L` be closed and positive, with a
negative complement `L′` (so K1 holds). Then the orthomodular law holds below `L` and below
`L′` (K2) iff `⟪a, a⟫_J ≤ C · B(a, a)` on `L` for some `C`. -/
theorem oml_iff_bounded {L : Submodule 𝕜 E} (hLc : perp B (perp B L) = L)
    (hLpos : DefiniteWith B L 1) (hLneg : DefiniteWith B (perp B L) (-1)) :
    (OMLin B L ∧ OMLin B (perp B L)) ↔
      ∃ C : ℝ, ∀ a ∈ L, re (formJ hC 1 (-1) a a) ≤ C * re (B a a) := by
  have hR := hH.isRefl
  constructor
  · -- K2 gives `L + L′ = E` (Lemma 5.4 of the paper), and that gives the bound
    rintro ⟨hOML, -⟩
    have hK1 : L ⊓ perp B L = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
      obtain ⟨hvL, hvP'⟩ := mem_inf.mp hv
      by_contra hv0
      have hpos := hLpos v hvL hv0
      have h0 : B v v = 0 := mem_orthogonalBilin.mp hvP' v hvL
      rw [h0, map_zero, mul_zero] at hpos
      exact lt_irrefl _ hpos
    exact bounded_of_isCompl hH hC hdP hvP hdQ hvQ hLc hLpos
      (step2 hR conj_surjective_rc hLc hK1 hOML)
  · -- the bound gives `L + L′ = E`, and both parts are Hilbert spaces
    rintro ⟨C, hb⟩
    have hCL := isCompl_of_bounded hH hC hdP hvP hdQ hvQ hLc hLpos hb
    have hLv := complete_of_bounded hH hC hdP hvP hdQ hvQ hLc hLpos hb
    have hLv' := complete_perp hH hC hdP hvP hdQ hvQ hLc hLneg hCL
    have hCL' : IsCompl (perp B L) (perp B (perp B L)) := by
      rw [hLc]
      exact hCL.symm
    exact ⟨oml_of_complete hH hCL one_ne_zero hLpos hLv,
      oml_of_complete hH hCL' (by norm_num) hLneg hLv'⟩

/-! ### The C-operator

For a closed positive `L` with `L + L′ = E`, the **C-operator** of `L` is `jOp hCL 1 (-1)`:
`+1` on `L` and `−1` on `L′`. For `L = P` it is `J` itself. -/

include hH hdP hvP hdQ hvQ in
/-- The inner product of `J` is non-negative. -/
theorem formJ_nonneg (x : E) : 0 ≤ re (formJ hC 1 (-1) x x) := by
  obtain ⟨hFd, -⟩ := formJ_hilbert hH hC (Or.inl rfl) hdP hvP hdQ hvQ
  by_cases hx : x = 0
  · rw [hx]
    simp
  · have h := hFd x mem_top hx
    linarith

include hH hdP hvP hdQ hvQ in
/-- `⟪u − v, u − v⟫_J ≤ 2⟪u, u⟫_J + 2⟪v, v⟫_J` (parallelogram law). -/
theorem formJ_sub_le (u v : E) :
    re (formJ hC 1 (-1) (u - v) (u - v)) ≤
      2 * re (formJ hC 1 (-1) u u) + 2 * re (formJ hC 1 (-1) v v) := by
  have h := formJ_nonneg hH hC hdP hvP hdQ hvQ (u + v)
  have e : re (formJ hC 1 (-1) (u - v) (u - v)) + re (formJ hC 1 (-1) (u + v) (u + v)) =
      2 * re (formJ hC 1 (-1) u u) + 2 * re (formJ hC 1 (-1) v v) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    ring
  linarith

include hH hdP hvP hdQ hvQ in
/-- **The projection on `L` along `L′` is bounded** for the inner product of `J`:
`⟪πx, πx⟫_J ≤ C² ⟪x, x⟫_J`, with `C` the bound of the finite distance.

Proof: put `a = πx`. Since `x − a ∈ L′`, `B(a, a) = B(a, x)`. Cauchy–Schwarz gives
`B(a, a)² ≤ ⟪a, a⟫_J ⟪x, x⟫_J ≤ C · B(a, a) · ⟪x, x⟫_J`, so `B(a, a) ≤ C ⟪x, x⟫_J`, and once
more the bound: `⟪a, a⟫_J ≤ C · B(a, a)`. -/
theorem proj_bounded {L : Submodule 𝕜 E} (hLpos : DefiniteWith B L 1) {C : ℝ}
    (hb : ∀ a ∈ L, re (formJ hC 1 (-1) a a) ≤ C * re (B a a)) {x a : E}
    (haL : a ∈ L) (hxa : x - a ∈ perp B L) :
    re (formJ hC 1 (-1) a a) ≤ C ^ 2 * re (formJ hC 1 (-1) x x) := by
  have hNx := formJ_nonneg hH hC hdP hvP hdQ hvQ x
  by_cases ha0 : a = 0
  · -- `a = 0`: the left side is `0`
    have h0 : re (formJ hC 1 (-1) (0 : E) 0) = 0 := by simp
    rw [ha0, h0]
    exact mul_nonneg (sq_nonneg C) hNx
  · -- `a ≠ 0`: then `t = B(a, a) > 0`
    have hpos : 0 < re (B a a) := by
      have h := hLpos a haL ha0
      linarith
    -- `B(a, a) = B(a, x)`, because `x − a ∈ L′`
    have hax : B a x = B a a := by
      have h0 : B a (x - a) = 0 := mem_orthogonalBilin.mp hxa a haL
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    have hre : re (B a a) ≤ ‖B a x‖ := by
      rw [hax]
      exact re_le_norm _
    -- Cauchy–Schwarz and the bound on `L`
    have hcs := cs_formJ hH hC hdP hvP hdQ hvQ a x
    have hNa := hb a haL
    have h3 : re (B a a) ^ 2 ≤ C * re (B a a) * re (formJ hC 1 (-1) x x) :=
      le_trans (le_trans (pow_le_pow_left₀ hpos.le hre 2) hcs)
        (mul_le_mul_of_nonneg_right hNa hNx)
    -- divide by `t`
    have h4 : re (B a a) ≤ C * re (formJ hC 1 (-1) x x) := by
      have h5 : re (B a a) * re (B a a) ≤ re (B a a) * (C * re (formJ hC 1 (-1) x x)) := by
        nlinarith [h3]
      exact le_of_mul_le_mul_left h5 hpos
    -- `C ≥ 0`, since `0 ≤ ⟪a, a⟫_J ≤ C t`
    have hC0 : 0 ≤ C := by
      by_contra hneg
      have h6 : C * re (B a a) < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) hpos
      have h7 := formJ_nonneg hH hC hdP hvP hdQ hvQ a
      linarith
    calc re (formJ hC 1 (-1) a a) ≤ C * re (B a a) := hNa
      _ ≤ C * (C * re (formJ hC 1 (-1) x x)) := mul_le_mul_of_nonneg_left h4 hC0
      _ = C ^ 2 * re (formJ hC 1 (-1) x x) := by ring

include hH hdP hvP hdQ hvQ in
/-- **The C-operator is bounded.** Let `L` be closed and positive with `L + L′ = E`, and let
`C_L = +1` on `L` and `−1` on `L′`. Then `⟪C_L x, C_L x⟫_J ≤ K ⟪x, x⟫_J` for some `K`.

Proof: `C_L x = 2a − x` with `a` the projection of `x` on `L`; the projection is bounded
(`proj_bounded`), and the parallelogram law does the rest. -/
theorem cOp_bounded {L : Submodule 𝕜 E} (hLc : perp B (perp B L) = L)
    (hLpos : DefiniteWith B L 1) (hCL : IsCompl L (perp B L)) :
    ∃ K : ℝ, ∀ x : E, re (formJ hC 1 (-1) (jOp hCL 1 (-1) x) (jOp hCL 1 (-1) x)) ≤
      K * re (formJ hC 1 (-1) x x) := by
  obtain ⟨C, hb⟩ := bounded_of_isCompl hH hC hdP hvP hdQ hvQ hLc hLpos hCL
  refine ⟨8 * C ^ 2 + 2, fun x ↦ ?_⟩
  have hx := projection_add_projection_eq_self hCL x
  have haL : L.projection (perp B L) hCL x ∈ L := projection_apply_mem hCL x
  have hb' : (perp B L).projection L hCL.symm x = x - L.projection (perp B L) hCL x :=
    eq_sub_of_add_eq' hx
  have hxa : x - L.projection (perp B L) hCL x ∈ perp B L := by
    rw [← hb']
    exact projection_apply_mem hCL.symm x
  -- `C_L x = a + a − x`
  have hca : jOp hCL 1 (-1) x =
      L.projection (perp B L) hCL x + L.projection (perp B L) hCL x - x := by
    rw [jOp_apply]
    simp only [ofReal_one, one_smul, ofReal_neg, neg_smul]
    rw [hb']
    abel
  have hp := proj_bounded hH hC hdP hvP hdQ hvQ hLpos hb haL hxa
  have h1 := formJ_sub_le hH hC hdP hvP hdQ hvQ
    (L.projection (perp B L) hCL x + L.projection (perp B L) hCL x) x
  have h2 : re (formJ hC 1 (-1)
      (L.projection (perp B L) hCL x + L.projection (perp B L) hCL x)
      (L.projection (perp B L) hCL x + L.projection (perp B L) hCL x)) =
      4 * re (formJ hC 1 (-1) (L.projection (perp B L) hCL x)
        (L.projection (perp B L) hCL x)) := by
    simp only [map_add, LinearMap.add_apply]
    ring
  rw [hca]
  nlinarith [hp, h1, h2]

include hH hC hdP hvP hdQ hvQ in
/-- **The inner product of the C-operator makes `E` a Hilbert space.** For a closed positive
`L` with negative `L′` and `L + L′ = E`, the form `B(C_L x, y)` is positive definite and
complete. In the language of PT-symmetric quantum mechanics: the CPT inner product. -/
theorem cOp_hilbert {L : Submodule 𝕜 E} (hLc : perp B (perp B L) = L)
    (hLpos : DefiniteWith B L 1) (hLneg : DefiniteWith B (perp B L) (-1))
    (hCL : IsCompl L (perp B L)) :
    DefiniteWith (formJ hCL 1 (-1)) ⊤ 1 ∧ Complete (formJ hCL 1 (-1)) ⊤ 1 := by
  obtain ⟨C, hb⟩ := bounded_of_isCompl hH hC hdP hvP hdQ hvQ hLc hLpos hCL
  exact formJ_hilbert hH hCL (Or.inl rfl) hLpos
    (complete_of_bounded hH hC hdP hvP hdQ hvQ hLc hLpos hb) hLneg
    (complete_perp hH hC hdP hvP hdQ hvQ hLc hLneg hCL)

include hH hdP hvP hdQ hvQ in
/-- **The orthomodular law is the existence of a bounded C-operator.** Let `L` be closed and
positive with negative `L′`. The orthomodular law holds below `L` and below `L′` (K2) iff the
C-operator of `L` is defined on all of `E` (`L + L′ = E`) and bounded for the inner product of
`J`. The bound is automatic once `L + L′ = E` (`cOp_bounded`). -/
theorem oml_iff_cOp {L : Submodule 𝕜 E} (hLc : perp B (perp B L) = L)
    (hLpos : DefiniteWith B L 1) (hLneg : DefiniteWith B (perp B L) (-1)) :
    (OMLin B L ∧ OMLin B (perp B L)) ↔
      ∃ (hCL : IsCompl L (perp B L)) (K : ℝ), ∀ x : E,
        re (formJ hC 1 (-1) (jOp hCL 1 (-1) x) (jOp hCL 1 (-1) x)) ≤
          K * re (formJ hC 1 (-1) x x) := by
  constructor
  · intro h
    obtain ⟨C, hb⟩ := (oml_iff_bounded hH hC hdP hvP hdQ hvQ hLc hLpos hLneg).mp h
    have hCL := isCompl_of_bounded hH hC hdP hvP hdQ hvQ hLc hLpos hb
    exact ⟨hCL, cOp_bounded hH hC hdP hvP hdQ hvQ hLc hLpos hCL⟩
  · rintro ⟨hCL, -⟩
    exact (oml_iff_bounded hH hC hdP hvP hdQ hvQ hLc hLpos hLneg).mpr
      (bounded_of_isCompl hH hC hdP hvP hdQ hvQ hLc hLpos hCL)

end General

/-! ### The bound is the hyperbolic cosine of the distance -/

section Distance

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable {B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ}

/-- **`⟪a, a⟫_J = cosh d · B(a, a)`**, where `d` is the distance between the positive atom `ℂ a`
and the atom of its component `a₊` in `P`. So `⟪a, a⟫_J ≤ C · B(a, a)` says `cosh d ≤ C`. -/
theorem formJ_eq_cosh (hH : B.IsSymm) {P : Submodule ℂ E} (hC : IsCompl P (perp B P))
    (hdQ : DefiniteWith B (perp B P) (-1)) {a : E} (ha : 0 < (B a a).re) :
    (formJ hC 1 (-1) a a).re =
      Real.cosh (splitDist B a (P.projection (perp B P) hC a)) * (B a a).re := by
  have hR := hH.isRefl
  obtain ⟨h12, h21⟩ := cross_zero hC hR a a
  have e1 : jOp hC 1 1 a = a := by
    rw [jOp_apply]
    simp only [ofReal_one, one_smul]
    exact projection_add_projection_eq_self hC a
  -- `B(a, a) = X + Y` and `⟪a, a⟫_J = X − Y`, with `X = B(a₊, a₊)`, `Y = B(a₋, a₋) ≤ 0`
  have hB := formJ_formula hC 1 1 hR a a
  rw [e1] at hB
  have hF := formJ_formula hC 1 (-1) hR a a
  have hY : (B ((perp B P).projection P hC.symm a) ((perp B P).projection P hC.symm a)).re ≤ 0 := by
    have h := nonneg hdQ (projection_apply_mem hC.symm a)
    have h' : 0 ≤ -1 * (B ((perp B P).projection P hC.symm a)
        ((perp B P).projection P hC.symm a)).re := h
    linarith
  have hBre : (B a a).re = (B (P.projection (perp B P) hC a) (P.projection (perp B P) hC a)).re +
      (B ((perp B P).projection P hC.symm a) ((perp B P).projection P hC.symm a)).re := by
    rw [hB]
    simp
  have hFre : (formJ hC 1 (-1) a a).re =
      (B (P.projection (perp B P) hC a) (P.projection (perp B P) hC a)).re -
      (B ((perp B P).projection P hC.symm a) ((perp B P).projection P hC.symm a)).re := by
    rw [formJ_apply, hF]
    simp
    ring
  have hX : 0 < (B (P.projection (perp B P) hC a) (P.projection (perp B P) hC a)).re := by
    linarith
  -- `B(a, a₊) = B(a₊, a₊)`
  have hcross : B a (P.projection (perp B P) hC a) =
      B (P.projection (perp B P) hC a) (P.projection (perp B P) hC a) := by
    have h := congrArg (fun t ↦ B t (P.projection (perp B P) hC a))
      (projection_add_projection_eq_self hC a)
    simp only [map_add, LinearMap.add_apply, h21, add_zero] at h
    exact h.symm
  -- `cosh² (d/2) = X / B(a, a)`
  have hc2 : coshHalf B a (P.projection (perp B P) hC a) ^ 2 =
      (B (P.projection (perp B P) hC a) (P.projection (perp B P) hC a)).re / (B a a).re := by
    unfold coshHalf
    rw [hcross, div_pow, Real.sq_sqrt (mul_pos ha hX).le,
      self_real hH (P.projection (perp B P) hC a), Complex.norm_real, Complex.ofReal_re,
      Real.norm_eq_abs, abs_of_pos hX]
    field_simp
  have hc0 : 0 ≤ coshHalf B a (P.projection (perp B P) hC a) :=
    div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hc1 : 1 ≤ coshHalf B a (P.projection (perp B P) hC a) := by
    have h2 : 1 ≤ coshHalf B a (P.projection (perp B P) hC a) ^ 2 := by
      rw [hc2, one_le_div ha]
      linarith
    nlinarith
  -- `cosh d = 2 cosh² (d/2) − 1`
  unfold splitDist
  rw [Real.cosh_two_mul, Real.cosh_arcosh hc1, Real.sinh_arcosh hc1,
    Real.sq_sqrt (by nlinarith), hc2, hFre]
  field_simp
  linarith

end Distance

end KreinLattice.Dynamics
