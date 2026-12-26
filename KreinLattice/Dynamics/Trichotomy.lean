import KreinLattice.Form.Step5RC
import KreinLattice.Form.Standard

/-!
# Motions of a finite-dimensional space with a hermitian form: the trichotomy

Let `E` be a finite-dimensional complex vector space with a non-degenerate hermitian form `B`
(positive and negative directions allowed), and `U` a linear map that preserves the form (a
*motion*). In the lattice `L(E)` such a `U` is an automorphism; a line `ℂ v` is a fixed atom
iff `v` is an eigenvector.

## Main results

* `fixes_splitting_or_isotropic` (**dichotomy**, any signature): `U` fixes a splitting element
  (a decomposition `E = P ⊕ P′` with `P` positive and `P′` negative, both mapped to themselves),
  or `U` fixes an isotropic atom. Both can happen at once (for example `U = 1`).
* `trichotomy` (**trichotomy**, one negative or one positive direction, stated as: two
  orthogonal isotropic vectors are proportional): exactly one of
  1. `U` fixes a splitting element (*elliptic*; stable);
  2. `U` fixes no splitting element and exactly one isotropic atom (*parabolic*; the
     exceptional point);
  3. `U` fixes no splitting element and exactly two isotropic atoms (*hyperbolic*; unstable).

With more than one negative and more than one positive direction the number of fixed isotropic
atoms need not be one or two, so there only the dichotomy holds.

## Proof

If no eigenvector is isotropic, split off eigenvectors one at a time: an eigenvector `v` is
non-isotropic, `v′` is mapped to itself, and the positive or negative part grows by `ℂ v`
(`invSplit_of_no_isotropic`, induction on the dimension). For the trichotomy: three fixed
isotropic atoms force equal eigenvalues of modulus one, hence a fixed positive and a fixed
negative vector in the plane of two of them, and the rest has no isotropic vectors at all.
-/

namespace KreinLattice.Dynamics

open Submodule RCLike KreinLattice.Form
open scoped ComplexConjugate

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable {B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ} {U : E →ₗ[ℂ] E}

/-! ### Definitions -/

variable (B U) in
/-- `U` preserves the form. -/
def IsIsometry : Prop := ∀ x y, B (U x) (U y) = B x y

variable (U) in
/-- `U` maps the subspace `V` into itself. -/
def Invariant (V : Submodule ℂ E) : Prop := ∀ x ∈ V, U x ∈ V

variable (B U) in
/-- `v` spans a fixed isotropic atom: a nonzero eigenvector of length zero. -/
def IsotropicEigen (v : E) : Prop := v ≠ 0 ∧ B v v = 0 ∧ ∃ μ : ℂ, U v = μ • v

variable (B U) in
/-- The line `a` is a fixed isotropic atom of `U`. -/
def FixedIsoAtom (a : Submodule ℂ E) : Prop := ∃ v, IsotropicEigen B U v ∧ a = ℂ ∙ v

variable (B U) in
/-- `V` is the orthogonal sum of a positive and a negative subspace, both mapped to
themselves by `U`. -/
def InvSplit (V : Submodule ℂ E) : Prop :=
  ∃ P Q : Submodule ℂ E, P ≤ V ∧ Q ≤ V ∧ Invariant U P ∧ Invariant U Q ∧ P ⊔ Q = V ∧
    (∀ p ∈ P, ∀ q ∈ Q, B p q = 0) ∧ DefiniteWith B P 1 ∧ DefiniteWith B Q (-1)

variable (B U) in
/-- `U` **fixes a splitting element**: `E = P ⊕ P′` with `P` positive, `P′` negative, and
`U` maps `P` and `P′` to themselves. -/
def FixesSplitting : Prop :=
  ∃ P : Submodule ℂ E, Invariant U P ∧ Invariant U (perp B P) ∧ IsCompl P (perp B P) ∧
    DefiniteWith B P 1 ∧ DefiniteWith B (perp B P) (-1)

variable (B) in
/-- Two orthogonal isotropic vectors are proportional: there is at most one negative, or at
most one positive, direction. In the lattice: two different isotropic atoms are never
orthogonal. -/
def WittOne : Prop :=
  ∀ x y : E, B x x = 0 → B y y = 0 → B x y = 0 → x = 0 ∨ ∃ c : ℂ, y = c • x

/-! ### Basic facts about a motion -/

/-- A motion is injective, since the form is non-degenerate. -/
theorem injective (hN : LinearMap.ker B = ⊥) (hU : IsIsometry B U) {x : E} (h : U x = 0) :
    x = 0 := by
  refine LinearMap.ker_eq_bot'.mp hN x (LinearMap.ext fun y ↦ ?_)
  rw [LinearMap.zero_apply, ← hU x y, h, map_zero, LinearMap.zero_apply]

/-- The eigenvalue of an eigenvector of a motion is not zero. -/
theorem eigen_ne_zero (hN : LinearMap.ker B = ⊥) (hU : IsIsometry B U) {v : E} {μ : ℂ}
    (hv : U v = μ • v) (hv0 : v ≠ 0) : μ ≠ 0 := by
  rintro rfl
  rw [zero_smul] at hv
  exact hv0 (injective hN hU hv)

/-- If `v` is an eigenvector of a motion, then `v′` is mapped to itself: for `w ⊥ v`,
`B(v, Uw) = B(U(μ⁻¹v), Uw) = B(μ⁻¹v, w) = 0`. -/
theorem perp_eigen_invariant (hN : LinearMap.ker B = ⊥) (hU : IsIsometry B U) {v : E} {μ : ℂ}
    (hv : U v = μ • v) (hv0 : v ≠ 0) {w : E} (h : B v w = 0) : B v (U w) = 0 := by
  have hμ := eigen_ne_zero hN hU hv hv0
  have h1 : U (μ⁻¹ • v) = v := by
    rw [map_smul, hv, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  calc B v (U w) = B (U (μ⁻¹ • v)) (U w) := by rw [h1]
    _ = B (μ⁻¹ • v) w := hU _ _
    _ = 0 := by rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, h, smul_zero]

/-- `P + ℂ v` is mapped to itself if `P` is and `v` is an eigenvector. -/
theorem invariant_sup_span {P : Submodule ℂ E} (hP : Invariant U P) {v : E} {μ : ℂ}
    (hv : U v = μ • v) : Invariant U (P ⊔ ℂ ∙ v) := by
  intro x hx
  obtain ⟨p, hp, y, hy, rfl⟩ := mem_sup.mp hx
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hy
  rw [map_add, map_smul, hv]
  exact add_mem_sup (hP p hp) (smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self v)))

/-! ### Definiteness of sums -/

/-- The line of a vector with `0 < σ Re B(v, v)` is definite with sign `σ`. -/
theorem definite_span {v : E} {σ : ℝ} (hv : 0 < σ * re (B v v)) :
    DefiniteWith B (ℂ ∙ v) σ := by
  intro y hy hy0
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hy
  have hc : c ≠ 0 := fun h ↦ hy0 (by rw [h, zero_smul])
  have e : B (c • v) (c • v) = (conj c * c) * B v v := by
    simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul]
    ring
  have e2 : re (B (c • v) (c • v)) = ‖c‖ ^ 2 * re (B v v) := by
    rw [e, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul]
  rw [e2, ← mul_assoc, mul_comm σ, mul_assoc]
  exact mul_pos (pow_pos (norm_pos_iff.2 hc) 2) hv

/-- The sum of two orthogonal subspaces that are definite with the same sign is definite. -/
theorem definite_sup (hR : B.IsRefl) {P S : Submodule ℂ E} {σ : ℝ}
    (hP : DefiniteWith B P σ) (hS : DefiniteWith B S σ) (hPS : P ≤ perp B S) :
    DefiniteWith B (P ⊔ S) σ := by
  intro x hx hx0
  obtain ⟨p, hp, s, hs, rfl⟩ := mem_sup.mp hx
  have e : re (B (p + s) (p + s)) = re (B s s) + re (B p p) := by
    rw [add_comm p s]
    exact pythagoras hR hs (hPS hp)
  rw [e, mul_add]
  have h1 := nonneg hS hs
  have h2 := nonneg hP hp
  by_cases hs0 : s = 0
  · have hp0 : p ≠ 0 := fun h ↦ hx0 (by rw [h, hs0, add_zero])
    linarith [hP p hp hp0]
  · linarith [hS s hs hs0]

/-! ### Splitting off one eigenvector -/

/-- **Splitting off an eigenvector.** Let `v ∈ V` be a non-isotropic eigenvector. If the part
of `V` orthogonal to `v` is an invariant orthogonal sum of a positive and a negative subspace,
then so is `V`: add `ℂ v` to the positive or to the negative part. -/
theorem InvSplit.extend (hH : B.IsSymm) {V : Submodule ℂ E} {v : E} {μ : ℂ} (hvV : v ∈ V)
    (hv : U v = μ • v) (hvv : B v v ≠ 0) (h : InvSplit B U (V ⊓ perp B (ℂ ∙ v))) :
    InvSplit B U V := by
  have hR := hH.isRefl
  obtain ⟨P, Q, hPV, hQV, hP, hQ, hPQ, hort, hpos, hneg⟩ := h
  -- everything in `P` and `Q` is orthogonal to `v`, in both orders
  have hPv : ∀ p ∈ P, B v p = 0 := fun p hp ↦ mem_perp_span.1 (hPV hp).2
  have hQv : ∀ q ∈ Q, B v q = 0 := fun q hq ↦ mem_perp_span.1 (hQV hq).2
  -- `V = P + Q + ℂ v`
  have hdec : ∀ x ∈ V, ∃ y ∈ P ⊔ Q, ∃ c : ℂ, x = y + c • v := by
    intro x hx
    refine ⟨x - (B v x / B v v) • v, ?_, B v x / B v v, by abel⟩
    rw [hPQ]
    refine ⟨V.sub_mem hx (V.smul_mem _ hvV), mem_perp_span.2 ?_⟩
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hvv, sub_self]
  -- `B(v, v)` is real and not zero
  have hre : re (B v v) ≠ 0 := fun h0 ↦ hvv (RCLike.ext (by rw [h0, map_zero])
    (by rw [im_self_eq_zero_rc hH v, map_zero]))
  have hspanV : ℂ ∙ v ≤ V := (span_singleton_le_iff_mem v V).2 hvV
  rcases lt_or_gt_of_ne hre with hlt | hgt
  · -- `v` is negative: it joins `Q`
    refine ⟨P, Q ⊔ ℂ ∙ v, hPV.trans inf_le_left, sup_le (hQV.trans inf_le_left) hspanV, hP,
      invariant_sup_span hQ hv, ?_, ?_, hpos, ?_⟩
    · apply le_antisymm (sup_le (hPV.trans inf_le_left)
        (sup_le (hQV.trans inf_le_left) hspanV))
      intro x hx
      obtain ⟨y, hy, c, rfl⟩ := hdec x hx
      obtain ⟨p, hp, q, hq, rfl⟩ := mem_sup.mp hy
      rw [add_assoc]
      exact add_mem_sup hp (add_mem_sup hq (smul_mem _ _ (mem_span_singleton_self v)))
    · intro p hp y hy
      obtain ⟨q, hq, z, hz, rfl⟩ := mem_sup.mp hy
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp hz
      rw [map_add, map_smul, hort p hp q hq, hR _ _ (hPv p hp), smul_zero, add_zero]
    · refine definite_sup hR hneg (definite_span (by linarith)) (fun q hq ↦ ?_)
      exact mem_perp_span.2 (hQv q hq)
  · -- `v` is positive: it joins `P`
    refine ⟨P ⊔ ℂ ∙ v, Q, sup_le (hPV.trans inf_le_left) hspanV, hQV.trans inf_le_left,
      invariant_sup_span hP hv, hQ, ?_, ?_, ?_, hneg⟩
    · apply le_antisymm (sup_le (sup_le (hPV.trans inf_le_left) hspanV)
        (hQV.trans inf_le_left))
      intro x hx
      obtain ⟨y, hy, c, rfl⟩ := hdec x hx
      obtain ⟨p, hp, q, hq, rfl⟩ := mem_sup.mp hy
      rw [add_assoc, add_comm q, ← add_assoc]
      exact add_mem_sup (add_mem_sup hp (smul_mem _ _ (mem_span_singleton_self v))) hq
    · intro y hy q hq
      obtain ⟨p, hp, z, hz, rfl⟩ := mem_sup.mp hy
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp hz
      rw [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
        hort p hp q hq, hQv q hq, smul_zero, add_zero]
    · refine definite_sup hR hpos (definite_span (by linarith)) (fun p hp ↦ ?_)
      exact mem_perp_span.2 (hPv p hp)

/-! ### No isotropic eigenvector: an invariant splitting -/

/-- **If no eigenvector in `V` is isotropic, `V` splits.** Let `V` be mapped to itself by the
motion `U`. If `U` has no isotropic eigenvector in `V`, then `V` is an invariant orthogonal sum
of a positive and a negative subspace. Induction on the dimension of `V`: split off an
eigenvector. -/
theorem invSplit_of_no_isotropic [FiniteDimensional ℂ E] (hH : B.IsSymm)
    (hN : LinearMap.ker B = ⊥) (hU : IsIsometry B U) (V : Submodule ℂ E) :
    Invariant U V → (∀ v ∈ V, ¬ IsotropicEigen B U v) → InvSplit B U V := by
  induction h : Module.finrank ℂ V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    intro hV hno
    by_cases hbot : V = ⊥
    · -- the zero space
      subst hbot
      refine ⟨⊥, ⊥, le_rfl, le_rfl, fun x hx ↦ ?_, fun x hx ↦ ?_, sup_bot_eq _,
        fun p hp q _ ↦ ?_, bot_definite 1, bot_definite (-1)⟩
      · rw [(mem_bot ℂ).1 hx, map_zero]; exact zero_mem _
      · rw [(mem_bot ℂ).1 hx, map_zero]; exact zero_mem _
      · rw [(mem_bot ℂ).1 hp, map_zero, LinearMap.zero_apply]
    · -- an eigenvector `w` in `V`
      have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.2 hbot
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (U.restrict hV)
      obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
      have hw0 : (w : E) ≠ 0 := fun h0 ↦ hw.2 (Subtype.ext h0)
      have hUw : U (w : E) = μ • (w : E) :=
        congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw.1)
      have hvv : B (w : E) w ≠ 0 := fun h0 ↦ hno w w.property ⟨hw0, h0, μ, hUw⟩
      -- the part of `V` orthogonal to `w` is invariant and smaller
      have hV₁ : Invariant U (V ⊓ perp B (ℂ ∙ (w : E))) := fun x hx ↦
        ⟨hV x hx.1, mem_perp_span.2
          (perp_eigen_invariant hN hU hUw hw0 (mem_perp_span.1 hx.2))⟩
      have hne : V ⊓ perp B (ℂ ∙ (w : E)) ≠ V := by
        intro heq
        have hw' : (w : E) ∈ V ⊓ perp B (ℂ ∙ (w : E)) := by rw [heq]; exact w.property
        exact hvv (mem_perp_span.1 hw'.2)
      have hlt : Module.finrank ℂ ↥(V ⊓ perp B (ℂ ∙ (w : E))) < n := by
        rw [← h]
        exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left hne)
      exact InvSplit.extend hH w.property hUw hvv
        (ih _ hlt _ rfl hV₁ (fun v hv ↦ hno v hv.1))

/-- An invariant splitting of the whole space is a fixed splitting element: the negative part
is the orthogonal complement of the positive part. -/
theorem fixesSplitting_of_invSplit (h : InvSplit B U ⊤) : FixesSplitting B U := by
  obtain ⟨P, Q, -, -, hP, hQ, hPQ, hort, hpos, hneg⟩ := h
  have hQP : perp B P = Q := by
    apply le_antisymm
    · intro x hx
      obtain ⟨p, hp, q, hq, rfl⟩ := mem_sup.mp (hPQ ▸ (mem_top : x ∈ ⊤))
      -- `0 = B(p, p + q) = B(p, p)`, so `p = 0`
      have h0 : B p (p + q) = 0 := (mem_orthogonalBilin.mp hx) p hp
      rw [map_add, hort p hp q hq, add_zero] at h0
      have hp0 : p = 0 := by
        by_contra hne
        have := hpos p hp hne
        rw [h0, map_zero, mul_zero] at this
        exact lt_irrefl 0 this
      rw [hp0, zero_add]
      exact hq
    · exact fun q hq ↦ mem_orthogonalBilin.mpr fun p hp ↦ hort p hp q hq
  refine ⟨P, hP, by rw [hQP]; exact hQ, ?_, hpos, by rw [hQP]; exact hneg⟩
  rw [hQP]
  refine IsCompl.of_eq (le_antisymm ?_ bot_le) hPQ
  rintro x ⟨hxP, hxQ⟩
  by_contra hne
  have h1 := hpos x hxP hne
  have h2 := hneg x hxQ hne
  linarith

/-! ### The dichotomy -/

/-- **Dichotomy.** A motion of a finite-dimensional complex space with a non-degenerate
hermitian form fixes a splitting element, or it fixes an isotropic atom. -/
theorem fixes_splitting_or_isotropic [FiniteDimensional ℂ E] (hH : B.IsSymm)
    (hN : LinearMap.ker B = ⊥) (hU : IsIsometry B U) :
    FixesSplitting B U ∨ ∃ v, IsotropicEigen B U v := by
  by_cases h : ∃ v, IsotropicEigen B U v
  · exact Or.inr h
  · exact Or.inl (fixesSplitting_of_invSplit
      (invSplit_of_no_isotropic hH hN hU ⊤ (fun _ _ ↦ mem_top) (fun v _ hv ↦ h ⟨v, hv⟩)))

/-! ### At most two fixed isotropic atoms -/

/-- `B(x + t y, x + u y) = u B(x, y) + t* B(y, x)` for isotropic `x`, `y`. -/
theorem form_pair {x y : E} (hxx : B x x = 0) (hyy : B y y = 0) (t u : ℂ) :
    B (x + t • y) (x + u • y) = u * B x y + conj t * B y x := by
  simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
    map_smul, smul_eq_mul, hxx, hyy]
  ring

/-- Eigenvalues of two non-orthogonal eigenvectors of a motion: `μ* ν = 1`. -/
theorem eigen_rel (hU : IsIsometry B U) {x y : E} {μ ν : ℂ} (hx : U x = μ • x)
    (hy : U y = ν • y) (hxy : B x y ≠ 0) : conj μ * ν = 1 := by
  have h := hU x y
  simp only [hx, hy, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul] at h
  exact mul_right_cancel₀ hxy (by rw [one_mul]; linear_combination h)

/-- Under `WittOne`, vectors of two different isotropic atoms are not orthogonal. -/
theorem not_orth_of_ne (hW : WittOne B) {x y : E} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hxx : B x x = 0) (hyy : B y y = 0) (hne : ℂ ∙ x ≠ ℂ ∙ y) : B x y ≠ 0 := by
  intro h
  rcases hW x y hxx hyy h with h0 | ⟨c, rfl⟩
  · exact hx0 h0
  · have hc : c ≠ 0 := fun hc ↦ hy0 (by rw [hc, zero_smul])
    exact hne (span_singleton_smul_eq (IsUnit.mk0 c hc) x).symm

/-- **Three fixed isotropic atoms give a fixed splitting element** (under `WittOne`). The
three eigenvalues are equal with modulus one; in the plane of two of the atoms `U` is that
number times the identity, so it fixes a positive vector `v₊` and a negative vector `v₋`
there. The part orthogonal to both has no isotropic vectors. -/
theorem fixesSplitting_of_three [FiniteDimensional ℂ E] (hH : B.IsSymm)
    (hN : LinearMap.ker B = ⊥) (hU : IsIsometry B U) (hW : WittOne B)
    {a b c : Submodule ℂ E} (ha : FixedIsoAtom B U a) (hb : FixedIsoAtom B U b)
    (hc : FixedIsoAtom B U c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    FixesSplitting B U := by
  obtain ⟨x, ⟨hx0, hxx, α, hx⟩, rfl⟩ := ha
  obtain ⟨y, ⟨hy0, hyy, β, hy⟩, rfl⟩ := hb
  obtain ⟨z, ⟨hz0, hzz, γ, hz⟩, rfl⟩ := hc
  have hxy := not_orth_of_ne hW hx0 hy0 hxx hyy hab
  have hxz := not_orth_of_ne hW hx0 hz0 hxx hzz hac
  have hyz := not_orth_of_ne hW hy0 hz0 hyy hzz hbc
  -- the three eigenvalues are equal
  have h1 := eigen_rel hU hx hy hxy
  have h2 := eigen_rel hU hx hz hxz
  have h3 := eigen_rel hU hy hz hyz
  have hα : conj α ≠ 0 := fun h ↦ by rw [h, zero_mul] at h1; exact zero_ne_one h1
  have hβγ : β = γ := mul_left_cancel₀ hα (h1.trans h2.symm)
  have hβ0 : β ≠ 0 := fun h ↦ by rw [h, mul_zero] at h1; exact zero_ne_one h1
  rw [← hβγ] at h3
  have hαβ : α = β := (starRingEnd ℂ).injective (mul_right_cancel₀ hβ0 (h1.trans h3.symm))
  rw [← hαβ] at hy
  -- the two vectors `v₊ = x + s y` and `v₋ = x − s y`, with `s = B(x, y)*`
  set s : ℂ := conj (B x y) with hs
  have hs0 : s ≠ 0 := by rw [hs]; exact (map_ne_zero _).2 hxy
  have hyx : B y x = s := (hH.eq x y).symm
  have hcs : conj s = B x y := by rw [hs, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hpp : B (x + s • y) (x + s • y) ≠ 0 := by
    rw [form_pair hxx hyy, hyx, hcs]
    intro h
    have : (2 : ℂ) * (s * B x y) = 0 := by rw [← h]; ring
    exact mul_ne_zero two_ne_zero (mul_ne_zero hs0 hxy) this
  have hmm : B (x + (-s) • y) (x + (-s) • y) ≠ 0 := by
    rw [form_pair hxx hyy, hyx, map_neg, hcs]
    intro h
    have : (2 : ℂ) * (s * B x y) = 0 := by
      have h' : -(-s * B x y + -B x y * s) = 0 := by rw [h, neg_zero]
      rw [← h']; ring
    exact mul_ne_zero two_ne_zero (mul_ne_zero hs0 hxy) this
  have hpm : B (x + s • y) (x + (-s) • y) = 0 := by
    rw [form_pair hxx hyy, hyx, hcs]; ring
  have hUp : U (x + s • y) = α • (x + s • y) := by
    rw [map_add, map_smul, hx, hy, smul_add, smul_comm]
  have hUm : U (x + (-s) • y) = α • (x + (-s) • y) := by
    rw [map_add, map_smul, hx, hy, smul_add, smul_comm]
  have hp0 : x + s • y ≠ 0 := fun h ↦ hpp (by rw [h]; simp)
  have hm0 : x + (-s) • y ≠ 0 := fun h ↦ hmm (by rw [h]; simp)
  -- the part orthogonal to `v₊` and `v₋`
  set V₁ : Submodule ℂ E := ⊤ ⊓ perp B (ℂ ∙ (x + s • y)) with hV₁
  set V₂ : Submodule ℂ E := V₁ ⊓ perp B (ℂ ∙ (x + (-s) • y)) with hV₂
  have hV₂inv : Invariant U V₂ := fun w hw ↦
    ⟨⟨mem_top, mem_perp_span.2 (perp_eigen_invariant hN hU hUp hp0 (mem_perp_span.1 hw.1.2))⟩,
      mem_perp_span.2 (perp_eigen_invariant hN hU hUm hm0 (mem_perp_span.1 hw.2))⟩
  -- it has no isotropic vectors
  have hV₂an : ∀ w ∈ V₂, ¬ IsotropicEigen B U w := by
    rintro w hw ⟨hw0, hww, -⟩
    have e1 : B (x + s • y) w = 0 := mem_perp_span.1 hw.1.2
    have e2 : B (x + (-s) • y) w = 0 := mem_perp_span.1 hw.2
    rw [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, hcs,
      smul_eq_mul] at e1
    rw [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_neg,
      hcs, smul_eq_mul] at e2
    have hxw : B x w = 0 := by
      have : (2 : ℂ) * B x w = 0 := by linear_combination e1 + e2
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    have hyw : B y w = 0 := by
      have : B x y * B y w = 0 := by linear_combination e1 - hxw
      exact (mul_eq_zero.1 this).resolve_left hxy
    -- `w` is orthogonal to the isotropic `x`, so `w = k x`; then `B(y, w) = 0` gives `k = 0`
    rcases hW x w hxx hww hxw with h0 | ⟨k, rfl⟩
    · exact hx0 h0
    · rw [map_smul, smul_eq_mul, hyx] at hyw
      have hk : k = 0 := (mul_eq_zero.1 hyw).resolve_right hs0
      exact hw0 (by rw [hk, zero_smul])
  -- split `V₂`, then add `v₋` and `v₊`
  have h₂ := invSplit_of_no_isotropic hH hN hU V₂ hV₂inv hV₂an
  have hmV₁ : x + (-s) • y ∈ V₁ := ⟨mem_top, mem_perp_span.2 hpm⟩
  have h₁ : InvSplit B U V₁ := InvSplit.extend hH hmV₁ hUm hmm h₂
  exact fixesSplitting_of_invSplit (InvSplit.extend hH mem_top hUp hpp h₁)

/-! ### The trichotomy -/

/-- **Trichotomy.** Let `E` be a finite-dimensional complex space with a non-degenerate
hermitian form in which two orthogonal isotropic vectors are proportional (`WittOne`: one
negative direction, or one positive one). For a motion `U` exactly one of the following holds:

1. `U` fixes a splitting element (elliptic);
2. `U` fixes no splitting element and exactly one isotropic atom (parabolic);
3. `U` fixes no splitting element and exactly two isotropic atoms (hyperbolic). -/
theorem trichotomy [FiniteDimensional ℂ E] (hH : B.IsSymm) (hN : LinearMap.ker B = ⊥)
    (hU : IsIsometry B U) (hW : WittOne B) :
    FixesSplitting B U ∨
    (¬ FixesSplitting B U ∧ ∃ a, FixedIsoAtom B U a ∧ ∀ b, FixedIsoAtom B U b → b = a) ∨
    (¬ FixesSplitting B U ∧ ∃ a b, a ≠ b ∧ FixedIsoAtom B U a ∧ FixedIsoAtom B U b ∧
      ∀ c, FixedIsoAtom B U c → c = a ∨ c = b) := by
  by_cases hS : FixesSplitting B U
  · exact Or.inl hS
  -- there is a fixed isotropic atom `a`
  obtain ⟨v, hv⟩ := (fixes_splitting_or_isotropic hH hN hU).resolve_left hS
  have ha : FixedIsoAtom B U (ℂ ∙ v) := ⟨v, hv, rfl⟩
  by_cases h2 : ∃ b, FixedIsoAtom B U b ∧ b ≠ ℂ ∙ v
  · -- a second one, and no third
    obtain ⟨b, hb, hba⟩ := h2
    refine Or.inr (Or.inr ⟨hS, ℂ ∙ v, b, fun h ↦ hba h.symm, ha, hb, fun c hc ↦ ?_⟩)
    by_contra hne
    push Not at hne
    exact hS (fixesSplitting_of_three hH hN hU hW ha hb hc (fun h ↦ hba h.symm)
      (fun h ↦ hne.1 h.symm) (fun h ↦ hne.2 h.symm))
  · -- exactly one
    refine Or.inr (Or.inl ⟨hS, ℂ ∙ v, ha, fun b hb ↦ ?_⟩)
    by_contra hne
    exact h2 ⟨b, hb, hne⟩

end KreinLattice.Dynamics
