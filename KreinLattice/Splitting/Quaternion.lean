import KreinLattice.Splitting.Theorem
import KreinLattice.Amemiya.QuatBridge
import KreinLattice.Form.HStep6

/-!
# Related splitting elements over the quaternions

Mathlib has no Hilbert bases over `ℍ`. We therefore work in the *real* Hilbert space `HPart`
(inner product `σ·Re B`) and build bases in blocks of four: for each atom `a` a normalized
vector `ê_a`, and then `1·ê_a, i·ê_a, j·ê_a, k·ê_a`. This is real orthonormal since
`Re(β·β'*) = δ` for the units `β, β' ∈ {1, i, j, k}`.

* `vectors_ℍ`: `E = Q ⊕ Q′`, both definite and complete;
* `basis_ℍ`: a maximal orthogonal family `S` below `q` gives a real Hilbert basis of `Q`
  indexed by `S × Fin 4`, with `b(a, k) = βₖ·b(a, 0)`;
* `block_linear`: two such block bases with index sets of equal size give an `ℍ`-linear
  bijection `P → Q` multiplying the form by `σσ'`;
* `connected_iff_ℍ`: the Proposition of Section 6 of the paper over `ℍ`.
-/

universe u

namespace KreinLattice

open RelLattice Cardinal Quaternion

namespace HForm

open Amemiya (unitQ unitQ_re unitQ_zero)

/-! ### Quaternions -/

/-- Every quaternion is a real combination of `1, i, j, k`: `x = Σₘ Re(x·βₘ*)·βₘ`. -/
theorem unitQ_sum (x : ℍ) : x = ∑ m : Fin 4, (x * star (unitQ m)).re • unitQ m := by
  ext <;> simp [Fin.sum_univ_four, unitQ]

/-- A real scalar can be pulled out: `Re(β·t·β'*) = t·Re(β·β'*)`. -/
theorem re_real_mid (β β' : ℍ) (t : ℝ) :
    (β * (t : ℍ) * star β').re = t * (β * star β').re := by
  rw [Quaternion.mul_coe_eq_smul, smul_mul_assoc, Quaternion.re_smul, smul_eq_mul]

variable {E : Type*} [AddCommGroup E] [Module ℍ E] {B : HForm ℍ E}

/-! ### Vectors -/

variable {α : Type u} [RelLattice α] (c : Coordinatization α B)

/-- **A splitting element in vectors, over `ℍ`.** `E = Q ⊕ Q′`, and `Q`, `Q′` are each
definite with a sign `±1` and complete (Lemmas 5.4 and 5.5, with Amemiya–Araki over `ℍ`). -/
theorem vectors_ℍ (hN : B.NonDegenerate) {q : α} (hK1 : q ⋏ q′ = 𝟎) (hK2 : OMLbelow q)
    (hK2' : OMLbelow (q′)) :
    IsCompl (c.f q).val (B.perp (c.f q).val) ∧
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ B.DefiniteWith (c.f q).val σ ∧ B.Complete (c.f q).val σ) ∧
    (∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ B.DefiniteWith (B.perp (c.f q).val) τ ∧
      B.Complete (B.perp (c.f q).val) τ) := by
  have hP : B.perp (B.perp (c.f q).val) = (c.f q).val := (c.f q).property
  have hK1v : (c.f q).val ⊓ B.perp (c.f q).val = ⊥ := by
    rw [← c.compl, ← c.f_meet, hK1, c.f_bot hN]
  have hOML' : B.OMLin (B.perp (c.f q).val) := by
    have := c.oml hK2'
    rwa [c.compl] at this
  obtain ⟨h1, h2⟩ := B.step5_complete hN hP hK1v (c.oml hK2) hOML' (soler_complete_ℍ B)
  exact ⟨B.step2 hP hK1v (c.oml hK2), h1, h2⟩

/-- A definite subspace has no isotropic vectors (over `ℍ`). -/
theorem aniso_definite_ℍ {Q : Submodule ℍ E} {σ : ℝ} (hd : B.DefiniteWith Q σ) :
    ∀ v ∈ Q, B v v = 0 → v = 0 := by
  intro v hv h
  by_contra h0
  have := hd v hv h0
  rw [h, Quaternion.re_zero, mul_zero] at this
  exact lt_irrefl _ this

/-! ### Block bases -/

/-- The real inner product of `β·x` and `β'·y` is `σ·Re(β·B(x, y)·β'*)`. -/
theorem inner_block {Q : Submodule ℍ E} {σ : ℝ} {hd : B.DefiniteWith Q σ}
    (β β' : ℍ) (x y : HPart B Q σ hd) :
    inner ℝ (β • x) (β' • y) = σ * (β * B x.vec y.vec * star β').re := by
  rw [HPart.inner_eq, HPart.vec_smul, HPart.vec_smul, B.smul_left, B.smul_right, mul_assoc]

/-- **A maximal orthogonal family gives a real Hilbert basis in blocks of four.** For each
atom `a` a vector `v_a`, normalized to `ê_a`; the basis is `b(a, k) = βₖ·ê_a`. Orthonormal:
for `a ≠ b`, `B(ê_a, ê_b) = 0`, and `B(ê_a, ê_a)` is the real number `σ`, so
`σ·Re(βₖ·σ·βₗ*) = δₖₗ`. Complete: if `u` is real orthogonal to all `βₖ·ê_a`, then
`Re(βₖ·B(ê_a, u)) = 0` for the four units, so `B(ê_a, u) = 0`, and `u = 0` by maximality. -/
theorem basis_ℍ (hN : B.NonDegenerate) {q : α} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hd : B.DefiniteWith (c.f q).val σ) (hv : B.Complete (c.f q).val σ) {S : Set α}
    (hS : MaxOrthFam q S) :
    ∃ b : HilbertBasis (S × Fin 4) ℝ (HPart B (c.f q).val σ hd),
      ∀ a k, b (a, k) = unitQ k • b (a, 0) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨⟨hSat, -⟩, -⟩ := id hS
  -- one vector per atom
  choose v hv0 hvq hva using fun a : S ↦
    atom_vec c hN (hSat a a.property).left (hSat a a.property).right
  let w : S → HPart B (c.f q).val σ hd := fun a ↦ HPart.ofV ⟨v a, hvq a⟩
  have hw0 : ∀ a, w a ≠ 0 := fun a h ↦ hv0 a (HPart.vec_eq_zero.2 h)
  -- normalized: `ê_a = r_a·v_a` with `r_a ≠ 0` and `σ·B(ê_a, ê_a) = 1`
  let ê : S → HPart B (c.f q).val σ hd := fun a ↦ (‖w a‖⁻¹ : ℝ) • w a
  have hêê : ∀ a, σ * (B (ê a).vec (ê a).vec).re = 1 := fun a ↦ by
    rw [← HPart.norm_sq, show ‖ê a‖ = 1 from norm_smul_inv_norm (𝕜 := ℝ) (hw0 a), one_pow]
  have hêv : ∀ a, (ê a).vec = ((‖w a‖⁻¹ : ℝ) : ℍ) • v a := fun a ↦ rfl
  have hr0 : ∀ a, ((‖w a‖⁻¹ : ℝ) : ℍ) ≠ 0 := fun a h ↦
    inv_ne_zero (norm_ne_zero_iff.2 (hw0 a)) (congrArg QuaternionAlgebra.re h)
  have hêorth : ∀ a b : S, a ≠ b → B (ê a).vec (ê b).vec = 0 := fun a b hab ↦ by
    rw [hêv, hêv, B.smul_left, B.smul_right, vec_orth c hS.1 v hva a b hab, zero_mul,
      mul_zero]
  -- the basis
  let e : S × Fin 4 → HPart B (c.f q).val σ hd := fun i ↦ unitQ i.2 • ê i.1
  have hon : Orthonormal ℝ e := by
    classical
    rw [orthonormal_iff_ite]
    rintro ⟨a, k⟩ ⟨b, l⟩
    change inner ℝ (unitQ k • ê a) (unitQ l • ê b) = _
    rw [inner_block]
    by_cases hab : a = b
    · subst hab
      rw [B.real (ê a).vec, re_real_mid, unitQ_re k.isLt l.isLt, ← mul_assoc, hêê]
      simp only [Prod.mk.injEq, true_and, Fin.val_inj, one_mul]
    · rw [hêorth a b hab, mul_zero, zero_mul, Quaternion.re_zero, mul_zero]
      simp [hab]
  have := complete_of_complete B hd hv
  -- completeness: a vector real orthogonal to all `βₖ·ê_a` is orthogonal to every `v_a`
  have hsp : (Submodule.span ℝ (Set.range e))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    refine HPart.vec_eq_zero.1
      (max_orth_zero hN c hS (aniso_definite_ℍ hd) v hva u.vec_mem fun a ↦ ?_)
    have h4 : B (ê a).vec u.vec = 0 := by
      apply unitQ_zero
      intro k hk
      have h := Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self ((a, ⟨k, hk⟩) : S × Fin 4)) :
          e ((a, ⟨k, hk⟩) : S × Fin 4) ∈ Submodule.span ℝ (Set.range e)) hu
      change inner ℝ (unitQ k • ê a) u = 0 at h
      rw [HPart.inner_eq, HPart.vec_smul, B.smul_left] at h
      exact (mul_eq_zero.1 h).resolve_left hσ0
    rw [hêv, B.smul_left] at h4
    exact (mul_eq_zero.1 h4).resolve_left (hr0 a)
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hon hsp, fun a k ↦ ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  change unitQ k • ê a = unitQ k • (unitQ 0 • ê a)
  simp [unitQ]

/-! ### From a real isometry to an `ℍ`-linear isometry -/

/-- `Re(x·y) = Re(y·x)` for quaternions. -/
theorem re_mul_comm' (x y : ℍ) : (x * y).re = (y * x).re := by
  simp only [Quaternion.re_mul]
  ring

/-- Moving a quaternion across the inner product: `⟨u, γ·w⟩ = ⟨γ*·u, w⟩` in `HPart`. -/
theorem inner_star {Q : Submodule ℍ E} {σ : ℝ} {hd : B.DefiniteWith Q σ}
    (γ : ℍ) (u w : HPart B Q σ hd) :
    inner ℝ u (γ • w) = inner ℝ (star γ • u) w := by
  rw [HPart.inner_eq, HPart.inner_eq, HPart.vec_smul, HPart.vec_smul, B.smul_right,
    B.smul_left, re_mul_comm']

/-- In a block basis, `γ·b(a, k)` is a real combination of the four `b(a, m)`:
`γ·b(a, k) = Σₘ Re(γ·βₖ·βₘ*)·b(a, m)`. -/
theorem block_sum {X : Type*} [AddCommGroup X] [Module ℍ X] [Module ℝ X] [IsScalarTower ℝ ℍ X]
    {ι : Type*} (b : ι × Fin 4 → X) (hb : ∀ a k, b (a, k) = unitQ k • b (a, 0))
    (γ : ℍ) (a : ι) (k : Fin 4) :
    γ • b (a, k) = ∑ m : Fin 4, ((γ * unitQ k) * star (unitQ m)).re • b (a, m) := by
  rw [hb a k, smul_smul]
  conv_lhs => rw [unitQ_sum (γ * unitQ k)]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_assoc, ← hb a m]

variable {P Q : Submodule ℍ E} {σ σ' : ℝ} {hdP : B.DefiniteWith P σ} {hdQ : B.DefiniteWith Q σ'}

/-- **An isometry mapping blocks to blocks is `ℍ`-linear.** For block bases `bP`, `bQ` indexed
by `S × Fin 4` and `T × Fin 4` and `e : S ≃ T`, the real isometry `R` with
`R (bP (a, k)) = bQ (e a, k)` satisfies `R(γ·x) = γ·R x`. On basis vectors this is
`block_sum`; for general `x` compare the inner products with each `bQ j` (`inner_star`). -/
theorem block_iso {S T : Type*} (bP : HilbertBasis (S × Fin 4) ℝ (HPart B P σ hdP))
    (bQ : HilbertBasis (T × Fin 4) ℝ (HPart B Q σ' hdQ))
    (hbP : ∀ a k, bP (a, k) = unitQ k • bP (a, 0))
    (hbQ : ∀ a k, bQ (a, k) = unitQ k • bQ (a, 0)) (e : S ≃ T)
    [CompleteSpace (HPart B P σ hdP)] [CompleteSpace (HPart B Q σ' hdQ)] :
    ∃ R : HPart B P σ hdP ≃ₗᵢ[ℝ] HPart B Q σ' hdQ, ∀ (γ : ℍ) x, R (γ • x) = γ • R x := by
  classical
  let f : S × Fin 4 ≃ T × Fin 4 := e.prodCongr (Equiv.refl _)
  let R := (bP.reindex f).repr.trans bQ.repr.symm
  -- `R` maps basis to basis
  have hR : ∀ i, R (bP i) = bQ (f i) := by
    intro i
    have h1 : bP i = bP.reindex f (f i) := by
      rw [HilbertBasis.reindex_apply, Equiv.symm_apply_apply]
    change bQ.repr.symm ((bP.reindex f).repr (bP i)) = _
    rw [h1, HilbertBasis.repr_self, HilbertBasis.repr_symm_single]
  -- on a basis vector: `R(γ·bP i) = γ·bQ (f i)`
  have hRb : ∀ (γ : ℍ) a k, R (γ • bP (a, k)) = γ • bQ (f (a, k)) := by
    intro γ a k
    rw [block_sum bP hbP, map_sum]
    change _ = γ • bQ (e a, k)
    rw [block_sum bQ hbQ]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, hR]
    rfl
  -- and back: `R⁻¹(γ·bQ j) = γ·bP (f⁻¹ j)`
  have hRb' : ∀ (γ : ℍ) j, R.symm (γ • bQ j) = γ • bP (f.symm j) := by
    intro γ j
    rw [LinearIsometryEquiv.symm_apply_eq]
    have h := hRb γ (f.symm j).1 (f.symm j).2
    rw [Prod.mk.eta, f.apply_symm_apply] at h
    exact h.symm
  refine ⟨R, fun γ x ↦ ?_⟩
  -- compare coordinates in the basis `bQ`
  apply bQ.repr.injective
  ext j
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  have h1 : inner ℝ (bQ j) (R (γ • x)) = inner ℝ (bP (f.symm j)) (γ • x) := by
    rw [show bQ j = R (bP (f.symm j)) by rw [hR, f.apply_symm_apply], R.inner_map_map]
  have h2 : inner ℝ (bQ j) (γ • R x) = inner ℝ (bP (f.symm j)) (γ • x) := by
    rw [inner_star, ← R.apply_symm_apply (star γ • bQ j), R.inner_map_map, hRb', ← inner_star]
  rw [h1, h2]

/-- **The factor.** An `ℍ`-linear isometry `R : P → Q` (real inner products `σ·Re B` and
`σ'·Re B`) multiplies the form by `σσ'`: `σ'·Re(γ·B(Rx, Ry)) = σ·Re(γ·B(x, y))` for all `γ`,
and a quaternion `z` is determined by the four numbers `Re(βₘ·z)`. -/
theorem iso_factor_ℍ (hσ' : σ' = 1 ∨ σ' = -1) (R : HPart B P σ hdP ≃ₗᵢ[ℝ] HPart B Q σ' hdQ)
    (hR : ∀ (γ : ℍ) x, R (γ • x) = γ • R x) (x y : HPart B P σ hdP) :
    B (R x).vec (R y).vec = ((σ * σ' : ℝ) : ℍ) * B x.vec y.vec := by
  have hσσ : σ' * σ' = 1 := by rcases hσ' with rfl | rfl <;> norm_num
  have key : ∀ γ : ℍ, σ' * (γ * B (R x).vec (R y).vec).re = σ * (γ * B x.vec y.vec).re := by
    intro γ
    have h := R.inner_map_map (γ • x) y
    rw [hR, HPart.inner_eq, HPart.inner_eq, HPart.vec_smul, HPart.vec_smul, B.smul_left,
      B.smul_left] at h
    exact h
  have hz : B (R x).vec (R y).vec - ((σ * σ' : ℝ) : ℍ) * B x.vec y.vec = 0 := by
    apply unitQ_zero
    intro m _
    rw [mul_sub, Quaternion.re_sub, ← mul_assoc,
      show unitQ m * ((σ * σ' : ℝ) : ℍ) = ((σ * σ' : ℝ) : ℍ) * unitQ m from
        (Quaternion.coe_commutes _ _).symm, mul_assoc, Quaternion.coe_mul_eq_smul,
      Quaternion.re_smul, smul_eq_mul]
    have h := key (unitQ m)
    have : (unitQ m * B (R x).vec (R y).vec).re = σ' * σ * (unitQ m * B x.vec y.vec).re := by
      calc _ = σ' * σ' * (unitQ m * B (R x).vec (R y).vec).re := by rw [hσσ, one_mul]
        _ = _ := by rw [mul_assoc, h]; ring
    rw [this]
    ring
  exact sub_eq_zero.1 hz

/-- Block bases with index sets of equal size give an `ℍ`-linear bijection `P → Q`
multiplying the form by `σσ'`. -/
theorem block_linear {S T : Type*} (hσ' : σ' = 1 ∨ σ' = -1)
    (bP : HilbertBasis (S × Fin 4) ℝ (HPart B P σ hdP))
    (bQ : HilbertBasis (T × Fin 4) ℝ (HPart B Q σ' hdQ))
    (hbP : ∀ a k, bP (a, k) = unitQ k • bP (a, 0))
    (hbQ : ∀ a k, bQ (a, k) = unitQ k • bQ (a, 0)) (e : S ≃ T)
    [CompleteSpace (HPart B P σ hdP)] [CompleteSpace (HPart B Q σ' hdQ)] :
    ∃ V : P ≃ₗ[ℍ] Q, ∀ a b : P,
      B (V a) (V b) = ((σ * σ' : ℝ) : ℍ) * B a b := by
  obtain ⟨R, hR⟩ := block_iso bP bQ hbP hbQ e
  let V : P ≃ₗ[ℍ] Q :=
    { toFun := fun a ↦ (show Q from R (HPart.ofV a))
      map_add' := fun a b ↦ R.map_add (HPart.ofV a) (HPart.ofV b)
      map_smul' := fun γ a ↦ hR γ (HPart.ofV a)
      invFun := fun b ↦ (show P from R.symm (HPart.ofV b))
      left_inv := fun a ↦ R.symm_apply_apply (HPart.ofV a)
      right_inv := fun b ↦ R.apply_symm_apply (HPart.ofV b) }
  exact ⟨V, fun a b ↦ iso_factor_ℍ hσ' R hR (HPart.ofV a) (HPart.ofV b)⟩

/-! ### The signs and the theorem over `ℍ` -/

/-- **The signs fit, over `ℍ`**: `ττ' = σσ'`; the proof of `signs_fit`. -/
theorem signs_fit_ℍ {P Q : Submodule ℍ E} {σ τ σ' τ' : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    (hτ' : τ' = 1 ∨ τ' = -1)
    (hP : IsCompl P (B.perp P)) (hQ : IsCompl Q (B.perp Q))
    (hdP : B.DefiniteWith P σ) (hvP : B.Complete P σ)
    (hdP' : B.DefiniteWith (B.perp P) τ) (hvP' : B.Complete (B.perp P) τ)
    (hdQ : B.DefiniteWith Q σ') (hvQ : B.Complete Q σ')
    (hdQ' : B.DefiniteWith (B.perp Q) τ') (hvQ' : B.Complete (B.perp Q) τ')
    (hP0 : P ≠ ⊥) (hP'0 : B.perp P ≠ ⊥) (hQ0 : Q ≠ ⊥) (hQ'0 : B.perp Q ≠ ⊥) :
    τ * τ' = σ * σ' := by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  obtain ⟨u', hu', hu'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP'0
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ0
  obtain ⟨w', hw', hw'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ'0
  apply signs_arith hσ hτ hσ' hτ'
  · -- `σ = τ`: all of `E` is definite with sign `σ`, hence so are `Q` and `Q′`
    intro hστ
    subst hστ
    have hE := (whole_definite_complete (B := B) hP hdP hdP' hvP hvP').1
    exact ⟨sign_eq hσ hσ' (hE w Submodule.mem_top hw0) (hdQ w hw hw0),
      sign_eq hσ hτ' (hE w' Submodule.mem_top hw'0) (hdQ' w' hw' hw'0)⟩
  · -- `σ ≠ τ`, `σ' = τ'`: then `E` is definite and `P`, `P′` have the same sign
    intro hστ hστ'
    subst hστ'
    have hE := (whole_definite_complete (B := B) hQ hdQ hdQ' hvQ hvQ').1
    exact hστ ((sign_eq hσ hσ' (hdP u hu hu0) (hE u Submodule.mem_top hu0)).trans
      (sign_eq hτ hσ' (hdP' u' hu' hu'0) (hE u' Submodule.mem_top hu'0)).symm)

/-- **Related splitting elements over `ℍ`; Proposition in Section 6 of the paper.** Let
`c : α ≅ L(E)` with `E` a quaternionic space with a non-degenerate hermitian form, and let
`p, q` be splitting elements. There is an automorphism `g` of `α` with `g p = q` if and only
if `p` and `q` have maximal orthogonal families of atoms of equal size, and so do `p′`, `q′`.
The proof follows `connected_iff`, with real block bases (`basis_ℍ`, `block_linear`). -/
theorem connected_iff_ℍ (hN : B.NonDegenerate) (c : Coordinatization α B) {p q : α}
    (hp : Splitting p) (hq : Splitting q) :
    (∃ g : LatIso α α, g.g p = q) ↔
      ((∃ S T, MaxOrthFam p S ∧ MaxOrthFam q T ∧ #S = #T) ∧
       (∃ S T, MaxOrthFam (p′) S ∧ MaxOrthFam (q′) T ∧ #S = #T)) := by
  refine ⟨fun ⟨g, hg⟩ ↦ connected_dim g hg, ?_⟩
  rintro ⟨⟨S, T, hS, hT, hST⟩, ⟨S', T', hS', hT', hST'⟩⟩
  obtain ⟨hp1, hp2, hp2', ⟨rp⟩⟩ := hp
  obtain ⟨hq1, hq2, hq2', ⟨rq⟩⟩ := hq
  obtain ⟨hPc, ⟨σ, hσ, hdP, hvP⟩, ⟨τ, hτ, hdP', hvP'⟩⟩ := vectors_ℍ c hN hp1 hp2 hp2'
  obtain ⟨hQc, ⟨σ', hσ', hdQ, hvQ⟩, ⟨τ', hτ', hdQ', hvQ'⟩⟩ := vectors_ℍ c hN hq1 hq2 hq2'
  -- `P′ = c p′` and `Q′ = c q′`
  have eP : B.perp (c.f p).val = (c.f (p′)).val := (c.compl p).symm
  have eQ : B.perp (c.f q).val = (c.f (q′)).val := (c.compl q).symm
  have hdP2 : B.DefiniteWith (c.f (p′)).val τ := eP ▸ hdP'
  have hvP2 : B.Complete (c.f (p′)).val τ := eP ▸ hvP'
  have hdQ2 : B.DefiniteWith (c.f (q′)).val τ' := eQ ▸ hdQ'
  have hvQ2 : B.Complete (c.f (q′)).val τ' := eQ ▸ hvQ'
  -- block bases, and from them `V : P → Q` and `W : P′ → Q′`
  have := complete_of_complete B hdP hvP
  have := complete_of_complete B hdQ hvQ
  have := complete_of_complete B hdP2 hvP2
  have := complete_of_complete B hdQ2 hvQ2
  obtain ⟨bP, hbP⟩ := basis_ℍ c hN hσ hdP hvP hS
  obtain ⟨bQ, hbQ⟩ := basis_ℍ c hN hσ' hdQ hvQ hT
  obtain ⟨bP', hbP'⟩ := basis_ℍ c hN hτ hdP2 hvP2 hS'
  obtain ⟨bQ', hbQ'⟩ := basis_ℍ c hN hτ' hdQ2 hvQ2 hT'
  obtain ⟨e⟩ := Cardinal.eq.1 hST
  obtain ⟨e'⟩ := Cardinal.eq.1 hST'
  obtain ⟨V', hV⟩ := block_linear hσ' bP bQ hbP hbQ e
  obtain ⟨W', hW⟩ := block_linear hτ' bP' bQ' hbP' hbQ' e'
  -- the signs fit
  have hs : (c.f (p′)).val = ⊥ ∨ τ * τ' = σ * σ' := or_iff_not_imp_left.2 fun h0 ↦
    signs_fit_ℍ hσ hτ hσ' hτ' hPc hQc hdP hvP hdP' hvP' hdQ hvQ hdQ' hvQ'
      (ne_bot_of_atom hN c (rp.a_atom 0) (rp.a_le 0)) (eP ▸ h0)
      (ne_bot_of_atom hN c (rq.a_atom 0) (rq.a_le 0)) (eQ ▸ ne_bot_of_card hN c hS' hT' hST' h0)
  -- so `W` also multiplies the form by `σσ'`
  have hW' : ∀ a b : (c.f (p′)).val, B (W' a) (W' b) = ((σ * σ' : ℝ) : ℍ) * B a b := by
    intro a b
    rcases hs with h0 | hs
    · have ha : a = 0 := Subtype.ext ((Submodule.eq_bot_iff _).1 h0 a a.property)
      have hb : b = 0 := Subtype.ext ((Submodule.eq_bot_iff _).1 h0 b b.property)
      subst ha hb
      simp [B.zero_left]
    · rw [← hs]
      exact hW a b
  -- `U = V ⊕ W`, and the automorphism it gives maps `p` to `q`
  obtain ⟨U, hU, hUP⟩ :=
    build_alg (eP ▸ hPc) (eQ ▸ hQc) (c.compl p) (c.compl q) V' W' hV hW'
  have hs0 : ((σ * σ' : ℝ) : ℍ) ≠ 0 := by
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> norm_num
  refine ⟨autOf c hN hU hs0, ?_⟩
  let _ := B.relLattice hN
  apply (c.iso hN).inj
  apply Subtype.ext
  change (c.f _).val = (c.f q).val
  rw [autOf_f, hUP]

end HForm

end KreinLattice
