import KreinLattice.Form.HilbertPart

/-!
# the fundamental symmetry `J`

Let `E = P ⊕ P′` with `P` definite and complete with sign `σ` and `P′` with sign `τ`
(`σ, τ = ±1`), and write `x = x₁ + x₂` with `x₁ ∈ P`, `x₂ ∈ P′` (`Submodule.projection`).

* `jOp`: `J x = σ x₁ + τ x₂`, so `J = ±1` on each part and `J² = 1` (`jOp_jOp`).
* `formJ`: the `J`-inner product `⟪x, y⟫_J = B(Jx, y) = σ B(x₁, y₁) + τ B(x₂, y₂)`, hermitian
  since `J` is self-adjoint (`jOp_selfAdjoint`).
* `formJ_hilbert`: `⟪·,·⟫_J` is positive definite and complete on `E`.
* `perp_eq_map`: `M′ = (JM)^⊥`, and `closed_eq`: `M′′ = M^⊥⊥`. So the closed subspaces of the
  lattice are exactly the closed subspaces of the Hilbert space `(E, ⟪·,·⟫_J)`.

This is the associated Hilbert space of Section 4 of the paper.
-/

namespace KreinLattice.Form

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable {B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜} {P : Submodule 𝕜 E}

open RCLike Submodule

/-- **The operator `J`**: `J x = σ x₁ + τ x₂` along `E = P ⊕ P′`. -/
noncomputable def jOp (hC : IsCompl P (perp B P)) (σ τ : ℝ) : E →ₗ[𝕜] E :=
  (σ : 𝕜) • P.projection (perp B P) hC + (τ : 𝕜) • (perp B P).projection P hC.symm

/-- **The `J`-inner product** `⟪x, y⟫_J = B(Jx, y)`. -/
noncomputable def formJ (hC : IsCompl P (perp B P)) (σ τ : ℝ) : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜 :=
  B.comp (jOp hC σ τ)

section

variable (hC : IsCompl P (perp B P)) (σ τ : ℝ)

/-- Unfolding `jOp`. -/
theorem jOp_apply (x : E) : jOp hC σ τ x =
    (σ : 𝕜) • P.projection (perp B P) hC x + (τ : 𝕜) • (perp B P).projection P hC.symm x :=
  rfl

/-- Unfolding `formJ`. -/
theorem formJ_apply (x y : E) : formJ hC σ τ x y = B (jOp hC σ τ x) y := rfl

/-- On `P`, `J` is multiplication by `σ`. -/
theorem jOp_P {v : E} (hv : v ∈ P) : jOp hC σ τ v = (σ : 𝕜) • v := by
  rw [jOp_apply, projection_apply_of_mem_left hC hv,
    (projection_apply_eq_zero_iff hC.symm).mpr hv, smul_zero, add_zero]

/-- On `P′`, `J` is multiplication by `τ`. -/
theorem jOp_P' {v : E} (hv : v ∈ perp B P) : jOp hC σ τ v = (τ : 𝕜) • v := by
  rw [jOp_apply, (projection_apply_eq_zero_iff hC).mpr hv,
    projection_apply_of_mem_left hC.symm hv, smul_zero, zero_add]

/-- The cross terms vanish: `B(x₁, y₂) = 0` and `B(x₂, y₁) = 0`. -/
theorem cross_zero (hR : B.IsRefl) (x y : E) :
    B (P.projection (perp B P) hC x) ((perp B P).projection P hC.symm y) = 0 ∧
    B ((perp B P).projection P hC.symm x) (P.projection (perp B P) hC y) = 0 :=
  ⟨(mem_orthogonalBilin.mp (projection_apply_mem hC.symm y)) _ (projection_apply_mem hC x),
    hR _ _ ((mem_orthogonalBilin.mp (projection_apply_mem hC.symm x)) _
      (projection_apply_mem hC y))⟩

/-- `B(Jx, y) = σ B(x₁, y₁) + τ B(x₂, y₂)`. -/
theorem formJ_formula (hR : B.IsRefl) (x y : E) :
    B (jOp hC σ τ x) y = (σ : 𝕜) * B (P.projection (perp B P) hC x) (P.projection (perp B P) hC y)
      + (τ : 𝕜) * B ((perp B P).projection P hC.symm x) ((perp B P).projection P hC.symm y) := by
  obtain ⟨h12, h21⟩ := cross_zero hC hR x y
  -- write `y = y₁ + y₂` and expand
  conv_lhs => rw [← projection_add_projection_eq_self hC y]
  rw [jOp_apply]
  simp only [map_add, LinearMap.map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, conj_ofReal, h12, h21]
  ring

/-- `B(x, Jy) = σ B(x₁, y₁) + τ B(x₂, y₂)`. -/
theorem formJ_formula' (hR : B.IsRefl) (x y : E) :
    B x (jOp hC σ τ y) = (σ : 𝕜) * B (P.projection (perp B P) hC x) (P.projection (perp B P) hC y)
      + (τ : 𝕜) * B ((perp B P).projection P hC.symm x) ((perp B P).projection P hC.symm y) := by
  obtain ⟨h12, h21⟩ := cross_zero hC hR x y
  conv_lhs => rw [← projection_add_projection_eq_self hC x]
  rw [jOp_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, smul_eq_mul, h12, h21]
  ring

/-- **`J` is self-adjoint**: `B(Jx, y) = B(x, Jy)`. -/
theorem jOp_selfAdjoint (hR : B.IsRefl) (x y : E) :
    B (jOp hC σ τ x) y = B x (jOp hC σ τ y) := by
  rw [formJ_formula hC σ τ hR, formJ_formula' hC σ τ hR]

variable {σ τ}

/-- **`J² = 1`**. -/
theorem jOp_jOp (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (x : E) :
    jOp hC σ τ (jOp hC σ τ x) = x := by
  have hσσ : (σ : 𝕜) * σ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hττ : (τ : 𝕜) * τ = 1 := by rcases hτ with rfl | rfl <;> simp
  conv_lhs => rw [jOp_apply hC σ τ x]
  rw [map_add, map_smul, map_smul, jOp_P hC σ τ (projection_apply_mem hC x),
    jOp_P' hC σ τ (projection_apply_mem hC.symm x), smul_smul, smul_smul, hσσ, hττ,
    one_smul, one_smul, projection_add_projection_eq_self]

/-- **The `J`-inner product is hermitian**: `conj B(Jx, y) = B(y, Jx) = B(Jy, x)`. -/
theorem formJ_hermitian (hH : B.IsSymm) : (formJ hC σ τ).IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  rw [formJ_apply, formJ_apply, hH.eq, jOp_selfAdjoint hC σ τ hH.isRefl]

/-- On `P` the `J`-inner product is `σ B`. -/
theorem formJ_P {v : E} (hv : v ∈ P) : formJ hC σ τ v v = (σ : 𝕜) * B v v := by
  rw [formJ_apply, jOp_P hC σ τ hv, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    conj_ofReal]

/-- On `P′` the `J`-inner product is `τ B`. -/
theorem formJ_P' {v : E} (hv : v ∈ perp B P) : formJ hC σ τ v v = (τ : 𝕜) * B v v := by
  rw [formJ_apply, jOp_P' hC σ τ hv, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    conj_ofReal]

/-- `P′` is also the `J`-orthogonal complement of `P`. -/
theorem perp_formJ_P (hσ : σ ≠ 0) : perp (formJ hC σ τ) P = perp B P := by
  ext y
  simp only [mem_orthogonalBilin]
  have hσ' : (σ : 𝕜) ≠ 0 := by exact_mod_cast hσ
  constructor
  · intro h p hp
    have h1 : formJ hC σ τ p y = 0 := h p hp
    rw [formJ_apply, jOp_P hC σ τ hp, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      conj_ofReal] at h1
    exact (mul_eq_zero.mp h1).resolve_left hσ'
  · intro h p hp
    change formJ hC σ τ p y = 0
    rw [formJ_apply, jOp_P hC σ τ hp, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      show B p y = 0 from h p hp, mul_zero]

end

/-- If `C = s B` on `Q`, then `Q` definite with sign `s` for `B` is definite with sign `1`
for `C`. -/
theorem definite_over {C : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜} {Q : Submodule 𝕜 E} {s : ℝ}
    (h : ∀ v ∈ Q, C v v = (s : 𝕜) * B v v) (hd : DefiniteWith B Q s) :
    DefiniteWith C Q 1 := by
  intro v hv hv0
  rw [h v hv, one_mul, re_ofReal_mul]
  exact hd v hv hv0

/-- If `C = s B` on `Q`, then `Q` complete for `s B` is complete for `C`. -/
theorem complete_over {C : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜} {Q : Submodule 𝕜 E} {s : ℝ}
    (h : ∀ v ∈ Q, C v v = (s : 𝕜) * B v v) (hv : Complete B Q s) : Complete C Q 1 := by
  have hconv : ∀ v ∈ Q, 1 * re (C v v) = s * re (B v v) := fun v hvQ ↦ by
    rw [h v hvQ, one_mul, re_ofReal_mul]
  intro x hx hc
  obtain ⟨v, hvQ, hlim⟩ := hv x hx (by
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun m hm n hn ↦ by
      rw [← hconv _ (Q.sub_mem (hx m) (hx n))]; exact hN m hm n hn⟩)
  exact ⟨v, hvQ, fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hlim ε hε
    exact ⟨N, fun n hn ↦ by rw [hconv _ (Q.sub_mem (hx n) hvQ)]; exact hN n hn⟩⟩

section Hilbert

variable (hH : B.IsSymm) (hC : IsCompl P (perp B P)) {σ τ : ℝ}
  (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
  (hdP : DefiniteWith B P σ) (hvP : Complete B P σ)
  (hdQ : DefiniteWith B (perp B P) τ) (hvQ : Complete B (perp B P) τ)

include hH hσ hdP hvP hdQ hvQ in
/-- **`(E, ⟪·,·⟫_J)` is a Hilbert space**: positive definite and complete. On `P` the form is
`σ B` and on `P′` it is `τ B`, `P′` is the `J`-orthogonal complement of `P`, and
`whole_definite_complete` (Pythagoras) does the rest. -/
theorem formJ_hilbert : DefiniteWith (formJ hC σ τ) ⊤ 1 ∧ Complete (formJ hC σ τ) ⊤ 1 := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hRJ := (formJ_hermitian (σ := σ) (τ := τ) hC hH).isRefl
  have hperp := perp_formJ_P (τ := τ) hC hσ0
  have hC' : IsCompl P (perp (formJ hC σ τ) P) := by rw [hperp]; exact hC
  have hd1 : DefiniteWith (formJ hC σ τ) P 1 :=
    definite_over (fun v hv ↦ formJ_P hC hv) hdP
  have hv1 : Complete (formJ hC σ τ) P 1 :=
    complete_over (fun v hv ↦ formJ_P hC hv) hvP
  have hd2 : DefiniteWith (formJ hC σ τ) (perp (formJ hC σ τ) P) 1 := by
    rw [hperp]; exact definite_over (fun v hv ↦ formJ_P' hC hv) hdQ
  have hv2 : Complete (formJ hC σ τ) (perp (formJ hC σ τ) P) 1 := by
    rw [hperp]; exact complete_over (fun v hv ↦ formJ_P' hC hv) hvQ
  exact whole_definite_complete hRJ hC' hd1 hd2 hv1 hv2

end Hilbert

section Lattice

variable (hR : B.IsRefl) (hC : IsCompl P (perp B P)) {σ τ : ℝ}
  (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)

include hσ hτ in
/-- **`M′ = (JM)^⊥`**, since `⟪Jm, y⟫_J = B(J(Jm), y) = B(m, y)`. -/
theorem perp_eq_map (M : Submodule 𝕜 E) :
    perp B M = perp (formJ hC σ τ) (M.map (jOp hC σ τ)) := by
  ext y
  simp only [mem_orthogonalBilin, mem_map, forall_exists_index, and_imp]
  constructor
  · rintro h _ m hm rfl
    change B (jOp hC σ τ (jOp hC σ τ m)) y = 0
    rw [jOp_jOp hC hσ hτ]
    exact h m hm
  · intro h m hm
    have h1 : formJ hC σ τ (jOp hC σ τ m) y = 0 := h _ m hm rfl
    rwa [formJ_apply, jOp_jOp hC hσ hτ] at h1

include hR hσ hτ in
/-- `z ∈ M′` iff `Jz ∈ M^⊥`, since `⟪m, Jz⟫_J = B(Jm, Jz) = B(m, J²z) = B(m, z)`. -/
theorem mem_perp_iff_jOp (M : Submodule 𝕜 E) (z : E) :
    z ∈ perp B M ↔ jOp hC σ τ z ∈ perp (formJ hC σ τ) M := by
  simp only [mem_orthogonalBilin]
  have key : ∀ m, formJ hC σ τ m (jOp hC σ τ z) = B m z := fun m ↦ by
    rw [formJ_apply, jOp_selfAdjoint hC σ τ hR, jOp_jOp hC hσ hτ]
  exact ⟨fun h m hm ↦ (key m).trans (h m hm), fun h m hm ↦ (key m).symm.trans (h m hm)⟩

include hR hσ hτ in
/-- **`M′′ = M^⊥⊥`** in the Hilbert space `(E, ⟪·,·⟫_J)`. Hence the closed subspaces
`M′′ = M` are exactly the closed subspaces of the Hilbert space, with `M′ = (JM)^⊥`
(`perp_eq_map`). -/
theorem closed_eq (M : Submodule 𝕜 E) :
    perp B (perp B M) = perp (formJ hC σ τ) (perp (formJ hC σ τ) M) := by
  ext y
  simp only [mem_orthogonalBilin]
  constructor
  · -- `w ∈ M^⊥` gives `Jw ∈ M′`, so `⟪w, y⟫_J = B(Jw, y) = 0`
    intro h w hw
    have hJw : jOp hC σ τ w ∈ perp B M := by
      rw [mem_perp_iff_jOp hR hC hσ hτ, jOp_jOp hC hσ hτ]; exact hw
    exact h _ hJw
  · -- `z ∈ M′` gives `Jz ∈ M^⊥`, so `B(z, y) = ⟪Jz, y⟫_J = 0`
    intro h z hz
    have h1 : formJ hC σ τ (jOp hC σ τ z) y = 0 :=
      h _ ((mem_perp_iff_jOp hR hC hσ hτ M z).mp hz)
    rwa [formJ_apply, jOp_jOp hC hσ hτ] at h1

end Lattice

end KreinLattice.Form
