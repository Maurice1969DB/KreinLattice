import KreinLattice.Converse.K2
import KreinLattice.Form.HMain

/-!
# The converse over `ℝ` and `ℂ`

Over `ℝ` and `ℂ` (`RCLike 𝕜`) a Krein space is stated in Mathlib style, with a form
`B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜` (`KreinSpaceStd`), while the lattice results (`k1`, `k3`, `omlBelow`)
are for an `HForm`.

* `ofLin`: the Mathlib form as an `HForm`, `H(x, y) := B(y, x)`; the inverse of `toLin`, with
  the same orthogonal complements (`perp_ofLin`).
* `projection_rc`: the projection theorem in a definite, complete part `P` (via `HilbertPart`).
* `krein_lattice_rc`: an infinite-dimensional Krein space over `ℝ` or `ℂ` gives a Krein
  lattice `L(E)`.
-/

namespace KreinLattice.HForm

open RelLattice

section RC

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable (B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜)

open RCLike Form

/-- The Mathlib form as an `HForm`: `H(x, y) := B(y, x)`. Mathlib's `B` is linear in the second
argument, `HForm` in the first, hence the swap. Hermitian: `H(y, x) = B(x, y) = conj B(y, x)`. -/
noncomputable def ofLin (hH : B.IsSymm) : HForm 𝕜 E where
  toFun x y := B y x
  add_left x x' y := map_add (B y) x x'
  smul_left a x y := by simp only [LinearMap.map_smul, smul_eq_mul]
  herm x y := by rw [← hH.eq x y, starRingEnd_apply, star_star]

variable {B}

/-- `toLin` recovers `B`. -/
theorem toLin_ofLin (hH : B.IsSymm) : toLin (ofLin B hH) = B := by
  ext x y; rfl

/-- `ofLin B` has the same orthogonal complements as `B`. -/
theorem perp_ofLin (hH : B.IsSymm) (M : Submodule 𝕜 E) :
    (ofLin B hH).perp M = Form.perp B M := by
  rw [← perp_toLin (ofLin B hH), toLin_ofLin]

/-- `ofLin B` is non-degenerate if `B` is. -/
theorem ofLin_nonDegenerate (hH : B.IsSymm) (hN : LinearMap.ker B = ⊥) :
    (ofLin B hH).NonDegenerate := by
  intro x hx
  refine LinearMap.ker_eq_bot'.1 hN x (LinearMap.ext fun y ↦ ?_)
  exact hH.isRefl y x (hx y)

/-- A definite subspace is anisotropic: `B(x, x) = 0` only for `x = 0`. -/
theorem aniso_rc {Q : Submodule 𝕜 E} {σ : ℝ} (hd : Form.DefiniteWith B Q σ) :
    ∀ x ∈ Q, B x x = 0 → x = 0 := fun x hx h0 ↦ by
  by_contra hx0
  have := hd x hx hx0
  rw [h0, map_zero, mul_zero] at this
  exact lt_irrefl 0 this

open HilbertPart in
/-- **Projection theorem in `P`, over `ℝ` and `ℂ`.** If `E = P ⊕ P′` and `P` is definite
(sign `σ ≠ 0`) and complete, then for every closed `X ≤ P` every `z ∈ P` is `a + b` with
`a ∈ X` and `b ⊥ X`. As `projection_ℍ`, but simpler: the inner product `σ B` of
`HilbertPart` is already `𝕜`-valued, so orthogonality in the Hilbert space is orthogonality
for `B`. -/
theorem projection_rc (hH : B.IsSymm) {P : Submodule 𝕜 E} (hC : IsCompl P (Form.perp B P))
    {σ : ℝ} (hσ : σ ≠ 0) (hd : Form.DefiniteWith B P σ) (hv : Form.Complete B P σ)
    (X : Submodule 𝕜 E) (hX : Form.perp B (Form.perp B X) = X) (hXP : X ≤ P)
    (z : E) (hz : z ∈ P) : ∃ a ∈ X, z - a ∈ Form.perp B X := by
  have hR := hH.isRefl
  have hσ' : (σ : 𝕜) ≠ 0 := ofReal_ne_zero.2 hσ
  let H := HilbertPart B P σ hH hd
  have : CompleteSpace H := Form.complete_of_complete hH hd hv
  -- `X` and `T = P ∩ Xᗮ` as subspaces of `H`
  let Xh : Submodule 𝕜 H :=
    { carrier := {h | h.vec ∈ X}
      add_mem' := fun ha hb ↦ X.add_mem ha hb
      zero_mem' := X.zero_mem
      smul_mem' := fun c _ ha ↦ X.smul_mem c ha }
  let Th : Submodule 𝕜 H :=
    { carrier := {h | h.vec ∈ Form.perp B X}
      add_mem' := fun ha hb ↦ (Form.perp B X).add_mem ha hb
      zero_mem' := (Form.perp B X).zero_mem
      smul_mem' := fun c _ ha ↦ (Form.perp B X).smul_mem c ha }
  -- step 1: `X = Tᗮ` in `H`
  have hXT : Xh = Thᗮ := by
    ext h
    rw [Submodule.mem_orthogonal]
    constructor
    · -- `x ∈ X` is orthogonal to `T ⊆ Xᗮ`
      intro hx t ht
      change (σ : 𝕜) * B t.vec h.vec = 0
      rw [hR _ _ ((Submodule.mem_orthogonalBilin).1 ht h.vec hx), mul_zero]
    · intro hx
      change h.vec ∈ X
      rw [← hX]
      refine (Submodule.mem_orthogonalBilin).2 fun v hvX ↦ ?_
      -- `v = v₁ + v₂` with `v₁ ∈ P`, `v₂ ∈ P′`
      have hvtop : v ∈ P ⊔ Form.perp B P := hC.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hvtop
      have hv₂X : v₂ ∈ Form.perp B X := Form.perp_anti B hXP hv₂
      have hv₁X : v₁ ∈ Form.perp B X := by
        rw [show v₁ = (v₁ + v₂) - v₂ by abel]
        exact (Form.perp B X).sub_mem hvX hv₂X
      -- `B(v₂, h) = 0`, since `h ∈ P` and `v₂ ∈ P′`
      have h2 : B v₂ h.vec = 0 :=
        hR _ _ ((Submodule.mem_orthogonalBilin).1 hv₂ h.vec h.vec_mem)
      -- `B(v₁, h) = 0`, since `v₁ ∈ T`
      have h1 := hx (HilbertPart.ofV ⟨v₁, hv₁⟩) hv₁X
      change (σ : 𝕜) * B v₁ h.vec = 0 at h1
      change B (v₁ + v₂) h.vec = 0
      rw [map_add, LinearMap.add_apply, h2, add_zero]
      exact (mul_eq_zero.1 h1).resolve_left hσ'
  -- `X` is closed in `H`, so there is a projection
  have hcl : IsClosed (Xh : Set H) := by
    rw [hXT]; exact Submodule.isClosed_orthogonal _
  have : CompleteSpace Xh := hcl.completeSpace_coe
  -- step 2: `z = a + b`
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := Xh) (HilbertPart.ofV ⟨z, hz⟩ : H)
  refine ⟨a.vec, ha, ?_⟩
  have hz' : z - a.vec = b.vec := by
    have := congrArg HilbertPart.vec hab
    change z = a.vec + b.vec at this
    rw [this]; abel
  rw [hz']
  -- step 3: `b` is orthogonal to `X`
  refine (Submodule.mem_orthogonalBilin).2 fun x hx ↦ ?_
  have h := (Submodule.mem_orthogonal _ _).1 hb (HilbertPart.ofV ⟨x, hXP hx⟩) hx
  change (σ : 𝕜) * B x b.vec = 0 at h
  exact (mul_eq_zero.1 h).resolve_left hσ'

/-- Over `ℝ` and `ℂ`: if `E = P ⊕ P′` with `P` and `P′` definite and complete (signs
`σ, τ = ±1`) and `P` infinite-dimensional, then `L(E)` is a Krein lattice with `p = P`. -/
theorem krein_rc_part_p (hH : B.IsSymm) (hN : (ofLin B hH).NonDegenerate) {P : Submodule 𝕜 E}
    (hC : IsCompl P (Form.perp B P)) {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hdP : Form.DefiniteWith B P σ) (hvP : Form.Complete B P σ)
    (hdQ : Form.DefiniteWith B (Form.perp B P) τ) (hvQ : Form.Complete B (Form.perp B P) τ)
    (hinf : ¬ FiniteDimensional 𝕜 P) :
    letI := (ofLin B hH).relLattice hN
    ∃ K : KreinLatticeK3 (ofLin B hH).Closed, K.p.val = P := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
  set H := ofLin B hH
  have hp : ∀ M, H.perp M = Form.perp B M := perp_ofLin hH
  -- `P` is closed, and `E = P′ ⊕ P′′`
  have hPg : Form.perp B (Form.perp B P) = P := by
    rw [← hp, ← hp]
    exact H.closed_of_aniso (by rw [hp]; exact hC)
      (by rw [hp]; exact aniso_rc hdQ)
  have hC' : IsCompl (Form.perp B P) (Form.perp B (Form.perp B P)) := by
    rw [hPg]; exact hC.symm
  -- the Solèr sequence, as a sequence for `H`
  obtain ⟨e, he⟩ := Form.soler_seq_infinite hσ hH hdP hinf
  have he' : H.SolerSeqVec P e :=
    ⟨he.1, fun i j hij ↦ he.2.1 j i (Ne.symm hij), he.2.2⟩
  -- translate everything to `H`
  refine H.krein_lattice_alg_p hN (by rw [hp]; exact hC) (aniso_rc hdP)
    (by rw [hp]; exact aniso_rc hdQ) ?_ ?_ he'
  · intro X hX hXP z hz
    rw [hp, hp] at hX
    rw [hp]
    exact projection_rc hH hC hσ0 hdP hvP X hX hXP z hz
  · intro X hX hXP z hz
    rw [hp, hp] at hX
    rw [hp] at hXP hz ⊢
    exact projection_rc hH hC' hτ0 hdQ hvQ X hX hXP z hz

/-- `krein_rc_part_p` without naming the splitting element. -/
theorem krein_rc_part (hH : B.IsSymm) (hN : (ofLin B hH).NonDegenerate) {P : Submodule 𝕜 E}
    (hC : IsCompl P (Form.perp B P)) {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hdP : Form.DefiniteWith B P σ) (hvP : Form.Complete B P σ)
    (hdQ : Form.DefiniteWith B (Form.perp B P) τ) (hvQ : Form.Complete B (Form.perp B P) τ)
    (hinf : ¬ FiniteDimensional 𝕜 P) :
    Nonempty (@KreinLatticeK3 _ ((ofLin B hH).relLattice hN)) := by
  obtain ⟨K, -⟩ := krein_rc_part_p hH hN hC hσ hτ hdP hvP hdQ hvQ hinf
  exact ⟨K⟩

/-- **Converse over `ℝ` and `ℂ`.** If `E` is an infinite-dimensional Krein space over `ℝ` or
`ℂ` (`KreinSpaceStd`), the lattice `L(E)` of closed subspaces is a Krein lattice (K1, K2, K3).
Here `L(E)` is that of the `HForm` `ofLin B`, which has the same orthogonals (`perp_ofLin`).

One of `E₊`, `E₊′` is infinite-dimensional (`finite_sum_alg`); it becomes `p`. -/
theorem krein_lattice_rc (k : KreinSpaceStd B) (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ hN : (ofLin B k.hermitian).NonDegenerate,
      Nonempty (@KreinLatticeK3 _ ((ofLin B k.hermitian).relLattice hN)) := by
  have hH := k.hermitian
  have hN := ofLin_nonDegenerate hH k.nonDegenerate
  refine ⟨hN, ?_⟩
  obtain ⟨P, hC, hdP, hvP, hdQ, hvQ⟩ := k.decomposition
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have h2 : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  by_cases hP : FiniteDimensional 𝕜 P
  · -- `E₊` is finite-dimensional, so `E₊′` is not: swap the roles
    have hQ : ¬ FiniteDimensional 𝕜 (Form.perp B P) :=
      fun hQ ↦ hinf (finite_sum_alg hC hP hQ)
    have hPg : Form.perp B (Form.perp B P) = P := by
      rw [← perp_ofLin hH, ← perp_ofLin hH]
      exact (ofLin B hH).closed_of_aniso (by rw [perp_ofLin]; exact hC)
        (by rw [perp_ofLin]; exact aniso_rc hdQ)
    have hC' : IsCompl (Form.perp B P) (Form.perp B (Form.perp B P)) := by
      rw [hPg]; exact hC.symm
    have hdP' : Form.DefiniteWith B (Form.perp B (Form.perp B P)) 1 := by rw [hPg]; exact hdP
    have hvP' : Form.Complete B (Form.perp B (Form.perp B P)) 1 := by rw [hPg]; exact hvP
    exact krein_rc_part hH hN hC' h2 h1 hdQ hvQ hdP' hvP' hQ
  · exact krein_rc_part hH hN hC h1 h2 hdP hvP hdQ hvQ hP

end RC

end KreinLattice.HForm
