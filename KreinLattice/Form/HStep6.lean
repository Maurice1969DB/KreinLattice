import KreinLattice.Form.HHilbert

/-!
# The fundamental symmetry `J` over ℍ

The associated Hilbert space (Section 4 of the paper) over the quaternions. Given
`E = P ⊕ P′` with `P` definite and complete
with sign `σ` and `P′` with sign `τ` (`σ, τ = ±1`), write `x = x₁ + x₂` with `x₁ ∈ P`,
`x₂ ∈ P′`.

* `jOp`: `J x = σ·x₁ + τ·x₂`; it is ℍ-linear because real scalars are central, and `J² = 1`
  (`jOp_jOp`).
* `formJ`: the `J`-inner product `⟨x, y⟩_J = B(Jx, y)`, again an `HForm`, since `J` is
  self-adjoint (`jOp_selfAdjoint`).
* `formJ_hilbert`: `⟨·,·⟩_J` is positive definite and complete on all of `E` (Pythagoras,
  `whole_definite_complete`), i.e. `E` is a quaternionic Hilbert space.
* `perp_eq_map`: `M′ = (JM)^⊥`; `closed_eq`: `M′′ = M^⊥⊥`. So the lattice is the lattice of
  closed subspaces of this Hilbert space.
-/

namespace KreinLattice.HForm

open Quaternion Submodule

variable {E : Type*} [AddCommGroup E] [Module ℍ E] (B : HForm ℍ E)

/-! ### Pythagoras and equal signs -/

/-- Pythagoras: for `a ∈ P` and `b ∈ P′`, `B(a+b, a+b) = B(a,a) + B(b,b)`. -/
theorem pythagoras {P : Submodule ℍ E} {a b : E} (ha : a ∈ P) (hb : b ∈ B.perp P) :
    B (a + b) (a + b) = B a a + B b b := by
  have h1 : B a b = 0 := hb a ha
  have h2 : B b a = 0 := (B.orth_symm).mp h1
  rw [B.add_left, B.add_right, B.add_right, h1, h2, add_zero, zero_add]

/-- If `E = P ⊕ P′` and `P`, `P′` are both definite and complete with the same sign `σ`, then
so is `E` (as `Form.whole_definite_complete`). -/
theorem whole_definite_complete {P : Submodule ℍ E} {σ : ℝ} (hC : IsCompl P (B.perp P))
    (hd1 : B.DefiniteWith P σ) (hd2 : B.DefiniteWith (B.perp P) σ)
    (hv1 : B.Complete P σ) (hv2 : B.Complete (B.perp P) σ) :
    B.DefiniteWith ⊤ σ ∧ B.Complete ⊤ σ := by
  -- every `x` is `a + b` with `a ∈ P`, `b ∈ P′`
  have hdec : ∀ x : E, ∃ a ∈ P, ∃ b ∈ B.perp P, a + b = x := by
    intro x
    have hx : x ∈ P ⊔ B.perp P := by rw [hC.sup_eq_top]; exact Submodule.mem_top
    exact Submodule.mem_sup.mp hx
  -- Pythagoras for `σ·Re B`
  have hsplit : ∀ a ∈ P, ∀ b ∈ B.perp P,
      σ * (B (a + b) (a + b)).re = σ * (B a a).re + σ * (B b b).re := by
    intro a ha b hb
    rw [B.pythagoras ha hb, Quaternion.re_add, mul_add]
  constructor
  · intro v _ hv0
    obtain ⟨a, ha, b, hb, rfl⟩ := hdec v
    rw [hsplit a ha b hb]
    by_cases ha0 : a = 0
    · have hb0 : b ≠ 0 := by rintro rfl; exact hv0 (by rw [ha0, add_zero])
      linarith [B.nonneg hd1 ha, hd2 b hb hb0]
    · linarith [hd1 a ha ha0, B.nonneg hd2 hb]
  · intro x _ hcauchy
    choose p hp q hq hpq using fun n ↦ hdec (x n)
    have hdiff : ∀ m n, x m - x n = (p m - p n) + (q m - q n) := by
      intro m n; rw [← hpq m, ← hpq n]; abel
    have hcp : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        σ * (B (p m - p n) (p m - p n)).re < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h := hN m hm n hn
      rw [hdiff, hsplit _ (P.sub_mem (hp m) (hp n)) _ ((B.perp P).sub_mem (hq m) (hq n))] at h
      linarith [B.nonneg hd2 ((B.perp P).sub_mem (hq m) (hq n))]
    have hcq : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        σ * (B (q m - q n) (q m - q n)).re < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h := hN m hm n hn
      rw [hdiff, hsplit _ (P.sub_mem (hp m) (hp n)) _ ((B.perp P).sub_mem (hq m) (hq n))] at h
      linarith [B.nonneg hd1 (P.sub_mem (hp m) (hp n))]
    obtain ⟨a, ha, hlima⟩ := hv1 p hp hcp
    obtain ⟨b, hb, hlimb⟩ := hv2 q hq hcq
    refine ⟨a + b, Submodule.mem_top, fun ε hε ↦ ?_⟩
    obtain ⟨N1, hN1⟩ := hlima (ε / 2) (half_pos hε)
    obtain ⟨N2, hN2⟩ := hlimb (ε / 2) (half_pos hε)
    refine ⟨max N1 N2, fun n hn ↦ ?_⟩
    have hx : x n - (a + b) = (p n - a) + (q n - b) := by rw [← hpq n]; abel
    rw [hx, hsplit _ (P.sub_mem (hp n) ha) _ ((B.perp P).sub_mem (hq n) hb)]
    linarith [hN1 n (le_of_max_le_left hn), hN2 n (le_of_max_le_right hn)]

/-! ### The operator `J` -/

section J

variable {P : Submodule ℍ E} (hC : IsCompl P (B.perp P)) (σ τ : ℝ)

/-- The operator `J x = σ·x₁ + τ·x₂`, where `x = x₁ + x₂` along `E = P ⊕ P′`; ℍ-linear since
real scalars are central. -/
noncomputable def jOp : E →ₗ[ℍ] E where
  toFun x := (σ : ℍ) • P.projection (B.perp P) hC x + (τ : ℍ) • (B.perp P).projection P hC.symm x
  map_add' x y := by
    simp only [map_add, smul_add]
    abel
  map_smul' a x := by
    -- `σ·(a·x₁) = (a·σ)·x₁ = a·(σ·x₁)`
    simp only [map_smul, RingHom.id_apply, smul_add, smul_smul, Quaternion.coe_commutes]

/-- The defining formula of `J`. -/
theorem jOp_apply (x : E) : B.jOp hC σ τ x =
    (σ : ℍ) • P.projection (B.perp P) hC x + (τ : ℍ) • (B.perp P).projection P hC.symm x :=
  rfl

/-- On `P`, `J` is multiplication by `σ`. -/
theorem jOp_P {v : E} (hv : v ∈ P) : B.jOp hC σ τ v = (σ : ℍ) • v := by
  rw [jOp_apply, projection_apply_of_mem_left hC hv,
    (projection_apply_eq_zero_iff hC.symm).mpr hv, smul_zero, add_zero]

/-- On `P′`, `J` is multiplication by `τ`. -/
theorem jOp_P' {v : E} (hv : v ∈ B.perp P) : B.jOp hC σ τ v = (τ : ℍ) • v := by
  rw [jOp_apply, (projection_apply_eq_zero_iff hC).mpr hv,
    projection_apply_of_mem_left hC.symm hv, smul_zero, zero_add]

/-- The components are orthogonal: `B(x₁, y₂) = 0` and `B(x₂, y₁) = 0`. -/
theorem cross_zero (x y : E) :
    B (P.projection (B.perp P) hC x) ((B.perp P).projection P hC.symm y) = 0 ∧
    B ((B.perp P).projection P hC.symm x) (P.projection (B.perp P) hC y) = 0 :=
  ⟨projection_apply_mem hC.symm y _ (projection_apply_mem hC x),
    (B.orth_symm).mp (projection_apply_mem hC.symm x _ (projection_apply_mem hC y))⟩

/-- `B(Jx, y) = σ·B(x₁, y₁) + τ·B(x₂, y₂)`. -/
theorem formJ_formula (x y : E) :
    B (B.jOp hC σ τ x) y = σ • B (P.projection (B.perp P) hC x) (P.projection (B.perp P) hC y)
      + τ • B ((B.perp P).projection P hC.symm x) ((B.perp P).projection P hC.symm y) := by
  obtain ⟨h12, h21⟩ := B.cross_zero hC x y
  conv_lhs => rw [← projection_add_projection_eq_self hC y]
  rw [jOp_apply, B.add_left, B.smul_left, B.smul_left, B.add_right, B.add_right, h12, h21,
    add_zero, zero_add, Quaternion.coe_mul_eq_smul, Quaternion.coe_mul_eq_smul]

/-- The same formula for `B(x, Jy)`: the real factors come out on the right (`σ* = σ`). -/
theorem formJ_formula' (x y : E) :
    B x (B.jOp hC σ τ y) = σ • B (P.projection (B.perp P) hC x) (P.projection (B.perp P) hC y)
      + τ • B ((B.perp P).projection P hC.symm x) ((B.perp P).projection P hC.symm y) := by
  obtain ⟨h12, h21⟩ := B.cross_zero hC x y
  conv_lhs => rw [← projection_add_projection_eq_self hC x]
  rw [jOp_apply, B.add_left, B.add_right, B.add_right, B.smul_right, B.smul_right,
    B.smul_right, B.smul_right, h12, h21, Quaternion.star_coe, Quaternion.star_coe,
    zero_mul, zero_mul, add_zero, zero_add, Quaternion.mul_coe_eq_smul,
    Quaternion.mul_coe_eq_smul]

/-- `J` is self-adjoint: `B(Jx, y) = B(x, Jy)`. -/
theorem jOp_selfAdjoint (x y : E) : B (B.jOp hC σ τ x) y = B x (B.jOp hC σ τ y) := by
  rw [formJ_formula, formJ_formula']

/-- The `J`-inner product `⟨x, y⟩_J = B(Jx, y)`, a hermitian form over ℍ. -/
noncomputable def formJ : HForm ℍ E where
  toFun x y := B (B.jOp hC σ τ x) y
  add_left x x' y := by rw [map_add, B.add_left]
  smul_left a x y := by rw [map_smul, B.smul_left]
  herm x y := by
    -- `B(Jy, x) = B(y, Jx) = B(Jx, y)*`
    rw [B.jOp_selfAdjoint hC σ τ y x, B.herm']

/-- The defining formula of `formJ`. -/
theorem formJ_apply (x y : E) : B.formJ hC σ τ x y = B (B.jOp hC σ τ x) y := rfl

variable {σ τ}

/-- `J² = 1`. -/
theorem jOp_jOp (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (x : E) :
    B.jOp hC σ τ (B.jOp hC σ τ x) = x := by
  have hσσ : (σ : ℍ) * σ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hττ : (τ : ℍ) * τ = 1 := by rcases hτ with rfl | rfl <;> simp
  conv_lhs => rw [B.jOp_apply hC σ τ x]
  rw [map_add, map_smul, map_smul, B.jOp_P hC σ τ (projection_apply_mem hC x),
    B.jOp_P' hC σ τ (projection_apply_mem hC.symm x), smul_smul, smul_smul, hσσ, hττ,
    one_smul, one_smul, projection_add_projection_eq_self]

/-- On `P` the `J`-inner product is `σ·B`. -/
theorem formJ_P {v : E} (hv : v ∈ P) : B.formJ hC σ τ v v = (σ : ℍ) * B v v := by
  rw [formJ_apply, B.jOp_P hC σ τ hv, B.smul_left]

/-- On `P′` the `J`-inner product is `τ·B`. -/
theorem formJ_P' {v : E} (hv : v ∈ B.perp P) : B.formJ hC σ τ v v = (τ : ℍ) * B v v := by
  rw [formJ_apply, B.jOp_P' hC σ τ hv, B.smul_left]

/-- `P′` is also the `J`-orthogonal complement of `P`. -/
theorem perp_formJ_P (hσ : σ ≠ 0) : (B.formJ hC σ τ).perp P = B.perp P := by
  have hσ' : (σ : ℍ) ≠ 0 := fun h ↦
    hσ (Quaternion.coe_injective (h.trans Quaternion.coe_zero.symm))
  ext y
  constructor
  · intro h p hp
    have h1 : B.formJ hC σ τ p y = 0 := h p hp
    rw [formJ_apply, B.jOp_P hC σ τ hp, B.smul_left] at h1
    exact (mul_eq_zero.mp h1).resolve_left hσ'
  · intro h p hp
    change B.formJ hC σ τ p y = 0
    rw [formJ_apply, B.jOp_P hC σ τ hp, B.smul_left, show B p y = 0 from h p hp, mul_zero]

end J

/-- If `C = s·B` on `Q`, then `B` definite with sign `s` makes `C` definite with sign `1`. -/
theorem definite_over {C : HForm ℍ E} {Q : Submodule ℍ E} {s : ℝ}
    (h : ∀ v ∈ Q, C v v = (s : ℍ) * B v v) (hd : B.DefiniteWith Q s) : C.DefiniteWith Q 1 := by
  intro v hv hv0
  rw [h v hv, one_mul, Quaternion.coe_mul_eq_smul, Quaternion.re_smul, smul_eq_mul]
  exact hd v hv hv0

/-- If `C = s·B` on `Q`, then completeness for `s·B` gives completeness for `C`. -/
theorem complete_over {C : HForm ℍ E} {Q : Submodule ℍ E} {s : ℝ}
    (h : ∀ v ∈ Q, C v v = (s : ℍ) * B v v) (hv : B.Complete Q s) : C.Complete Q 1 := by
  have hconv : ∀ v ∈ Q, 1 * (C v v).re = s * (B v v).re := by
    intro v hvQ
    rw [h v hvQ, one_mul, Quaternion.coe_mul_eq_smul, Quaternion.re_smul, smul_eq_mul]
  intro x hx hc
  obtain ⟨v, hvQ, hlim⟩ := hv x hx (by
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun m hm n hn ↦ by
      rw [← hconv _ (Q.sub_mem (hx m) (hx n))]; exact hN m hm n hn⟩)
  exact ⟨v, hvQ, fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hlim ε hε
    exact ⟨N, fun n hn ↦ by rw [hconv _ (Q.sub_mem (hx n) hvQ)]; exact hN n hn⟩⟩

/-! ### The Hilbert space -/

section Hilbert

variable {P : Submodule ℍ E} (hC : IsCompl P (B.perp P)) {σ τ : ℝ}
  (hσ : σ = 1 ∨ σ = -1)
  (hdP : B.DefiniteWith P σ) (hvP : B.Complete P σ)
  (hdQ : B.DefiniteWith (B.perp P) τ) (hvQ : B.Complete (B.perp P) τ)

include hσ hdP hvP hdQ hvQ in
/-- The `J`-inner product makes `E` a quaternionic Hilbert space: it is `σ·B` on `P` and
`τ·B` on `P′` (both positive and complete), `P′` is the `J`-orthogonal complement of `P`,
and Pythagoras does the rest. -/
theorem formJ_hilbert :
    (B.formJ hC σ τ).DefiniteWith ⊤ 1 ∧ (B.formJ hC σ τ).Complete ⊤ 1 := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hperp := B.perp_formJ_P (τ := τ) hC hσ0
  have hC' : IsCompl P ((B.formJ hC σ τ).perp P) := by rw [hperp]; exact hC
  have hd1 : (B.formJ hC σ τ).DefiniteWith P 1 :=
    B.definite_over (fun v hv ↦ B.formJ_P hC hv) hdP
  have hv1 : (B.formJ hC σ τ).Complete P 1 :=
    B.complete_over (fun v hv ↦ B.formJ_P hC hv) hvP
  have hd2 : (B.formJ hC σ τ).DefiniteWith ((B.formJ hC σ τ).perp P) 1 := by
    rw [hperp]; exact B.definite_over (fun v hv ↦ B.formJ_P' hC hv) hdQ
  have hv2 : (B.formJ hC σ τ).Complete ((B.formJ hC σ τ).perp P) 1 := by
    rw [hperp]; exact B.complete_over (fun v hv ↦ B.formJ_P' hC hv) hvQ
  exact (B.formJ hC σ τ).whole_definite_complete hC' hd1 hd2 hv1 hv2

end Hilbert

/-! ### The lattice -/

section Lattice

variable {P : Submodule ℍ E} (hC : IsCompl P (B.perp P)) {σ τ : ℝ}
  (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)

include hσ hτ in
/-- `M′ = (JM)^⊥`, since `⟨Jm, y⟩_J = B(J(Jm), y) = B(m, y)`. -/
theorem perp_eq_map (M : Submodule ℍ E) :
    B.perp M = (B.formJ hC σ τ).perp (M.map (B.jOp hC σ τ)) := by
  ext y
  constructor
  · rintro h _ ⟨m, hm, rfl⟩
    change B (B.jOp hC σ τ (B.jOp hC σ τ m)) y = 0
    rw [B.jOp_jOp hC hσ hτ]
    exact h m hm
  · intro h m hm
    have h1 : B.formJ hC σ τ (B.jOp hC σ τ m) y = 0 := h _ ⟨m, hm, rfl⟩
    rwa [formJ_apply, B.jOp_jOp hC hσ hτ] at h1

include hσ hτ in
/-- `z ∈ M′` iff `Jz ∈ M^⊥`, since `⟨m, Jz⟩_J = B(m, J²z) = B(m, z)`. -/
theorem mem_perp_iff_jOp (M : Submodule ℍ E) (z : E) :
    z ∈ B.perp M ↔ B.jOp hC σ τ z ∈ (B.formJ hC σ τ).perp M := by
  have key : ∀ m, B.formJ hC σ τ m (B.jOp hC σ τ z) = B m z := by
    intro m
    rw [formJ_apply, B.jOp_selfAdjoint, B.jOp_jOp hC hσ hτ]
  exact forall₂_congr fun m _ ↦ by rw [← key m]

include hσ hτ in
/-- `M′′ = M^⊥⊥` in the quaternionic Hilbert space, so the closed subspaces for `′` are the
closed subspaces of the Hilbert space. -/
theorem closed_eq (M : Submodule ℍ E) :
    B.perp (B.perp M) = (B.formJ hC σ τ).perp ((B.formJ hC σ τ).perp M) := by
  ext y
  constructor
  · intro h w hw
    have hJw : B.jOp hC σ τ w ∈ B.perp M := by
      rw [B.mem_perp_iff_jOp hC hσ hτ, B.jOp_jOp hC hσ hτ]; exact hw
    exact h _ hJw
  · intro h z hz
    have h1 : B.formJ hC σ τ (B.jOp hC σ τ z) y = 0 :=
      h _ ((B.mem_perp_iff_jOp hC hσ hτ M z).mp hz)
    rwa [formJ_apply, B.jOp_jOp hC hσ hτ] at h1

end Lattice

end KreinLattice.HForm
