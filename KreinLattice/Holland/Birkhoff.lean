import KreinLattice.Holland.Reflexive

/-!
# Holland 3.6: the Birkhoff–von Neumann rescaling

From `Holland/Reflexive` we have the reflexive form `B₀` (linear on the left, `θ`-semilinear
on the right) and a vector `w` with `t₀ := B₀ w w ≠ 0`. Here `B₀` is rescaled to a hermitian
form, following the proof of Holland's Theorem 3.6 (Bull. AMS 32 (1995)).

1. One factor per vector (`factor`). Let `ψ = θ⁻¹`. For fixed `x`, `z ↦ B₀ z x` and
   `z ↦ ψ (B₀ x z)` are linear with the same kernel (reflexivity), so
   `ψ (B₀ x z) = B₀ z x · cₓ` (`ker_le`).
2. The factor is the same everywhere (`factor_everywhere`), which gives the formula
   `B₀ x z = d · θ (B₀ z x)` with `d = θ c` (`formula_A`).
3. Rescale by `t₀`: `B x z := B₀ x z · t₀⁻¹` and `a* := t₀ · θ a · t₀⁻¹`. Formula (A) with
   `x = z = w` gives `θ t₀⁻¹ = t₀⁻¹ · d`, and then `B` is hermitian, `B z x = (B x z)*`
   (`Bh_herm`). That `*` is an involution follows from `B (a • w) w = a` (`star_star'`).

The hypothesis `2 ≠ 0` is not needed here: Holland uses characteristic ≠ 2 to separate the
hermitian case (H) from the alternating case (S), while here a non-isotropic vector is given.

`hermitian`: there is an involution `*` on `D` and a hermitian form `B` (`HForm`) with
`B y x = 0 ↔ y ∈ pol (D·x)`.
-/

namespace KreinLattice

open RelLattice

universe w

namespace HForm

variable {D E : Type*} [DivisionRing D] [AddCommGroup E] [Module D E]

namespace PointSystem

variable {α : Type w} [RelLattice α] [AC α] {G : PointSystem α D E}

namespace Gauge

variable (I : G.Gauge)

/-! ### `ψ = θ⁻¹` -/

/-- `ψ`, the inverse of `θ`. -/
noncomputable def ψ (t : D) : D := Function.surjInv I.θ_surj t

/-- `θ (ψ t) = t`. -/
theorem θ_ψ (t : D) : I.θ (I.ψ t) = t := Function.surjInv_eq I.θ_surj t

/-- `ψ (θ a) = a`. -/
theorem ψ_θ (a : D) : I.ψ (I.θ a) = a := I.θ_inj (I.θ_ψ _)

/-- `ψ` is additive. -/
theorem ψ_add (s t : D) : I.ψ (s + t) = I.ψ s + I.ψ t :=
  I.θ_inj (by rw [I.θ_add, I.θ_ψ, I.θ_ψ, I.θ_ψ])

/-- `ψ` reverses products. -/
theorem ψ_mul (s t : D) : I.ψ (s * t) = I.ψ t * I.ψ s :=
  I.θ_inj (by rw [I.θ_mul, I.θ_ψ, I.θ_ψ, I.θ_ψ])

/-- `ψ 0 = 0`. -/
theorem ψ_zero : I.ψ 0 = 0 := I.θ_inj (by rw [I.θ_ψ, I.θ_zero])

/-! ### Formula (A) -/

/-- The reversed functional `z ↦ ψ (B₀ x z)`, linear because `ψ` undoes the
`θ`-semilinearity. -/
noncomputable def reversed (x : E) : E →ₗ[D] D where
  toFun z := I.ψ (I.B₀ x z)
  map_add' z z' := by
    simp only [I.B₀_add_right, I.ψ_add]
  map_smul' a z := by
    simp only [I.B₀_smul_right, I.ψ_mul, I.ψ_θ, smul_eq_mul, RingHom.id_apply]

/-- One factor per vector: `ψ (B₀ x z) = B₀ z x · c` for some `c`, since both functionals
have the same kernel by reflexivity. -/
theorem factor (x : E) : ∃ c, ∀ z, I.ψ (I.B₀ x z) = I.B₀ z x * c := by
  obtain ⟨c, hc⟩ := ker_le (I.Ft x) (I.reversed x) (by
    intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    change I.ψ (I.B₀ x z) = 0
    rw [(I.B₀_symm_zero z x).1 hz, I.ψ_zero])
  exact ⟨c, fun z ↦ hc z⟩

/-- For `x`, `y` on distinct lines the factors agree: compare with the factor of `x + y`,
using that `Ft x` and `Ft y` are independent. -/
theorem factor_eq {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : D ∙ x ≠ D ∙ y) {c d : D}
    (hc : ∀ z, I.ψ (I.B₀ x z) = I.B₀ z x * c) (hd : ∀ z, I.ψ (I.B₀ y z) = I.B₀ z y * d) :
    c = d := by
  obtain ⟨m, hm⟩ := I.factor (x + y)
  have k : rmul (I.Ft x) (c - m) + rmul (I.Ft y) (d - m) = 0 := by
    ext z
    have h1 := hm z
    rw [I.B₀_add_left, I.ψ_add, hc, hd, I.B₀_add_right] at h1
    simp only [LinearMap.add_apply, rmul_apply, LinearMap.zero_apply]
    change I.B₀ z x * (c - m) + I.B₀ z y * (d - m) = 0
    rw [← sub_eq_zero] at h1
    rw [← h1]
    noncomm_ring
  have k1 : rmul (I.Ft x) (c - m) = 0 :=
    G.belongs_two I.hjoin hx hy hxy (belongs_rmul (I.Ft_belongs x) _)
      (by rw [eq_neg_of_add_eq_zero_left k]
          exact belongs_neg (belongs_rmul (I.Ft_belongs y) _))
  rw [k1, zero_add] at k
  rw [sub_eq_zero.1 (rmul_zero (I.Ft_ne hx) k1), sub_eq_zero.1 (rmul_zero (I.Ft_ne hy) k)]

/-- One factor for all vectors: `ψ (B₀ x z) = B₀ z x · c` for all `x`, `z`. -/
theorem factor_everywhere : ∃ c, ∀ x z, I.ψ (I.B₀ x z) = I.B₀ z x * c := by
  obtain ⟨c, hc⟩ := I.factor I.e
  refine ⟨c, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · intro z
    rw [I.B₀_zero_left, I.ψ_zero, I.B₀_zero_right, zero_mul]
  obtain ⟨cx, hcx⟩ := I.factor x
  suffices h : cx = c by rw [← h]; exact hcx
  by_cases hxe : D ∙ x = D ∙ I.e
  · obtain ⟨z, hz⟩ := I.y0_exists
    have hz0 : z ≠ 0 := I.ne_zero hz
    have hze : D ∙ z ≠ D ∙ I.e := fun h ↦ hz (by
      rw [← h]; exact Submodule.mem_span_singleton_self _)
    obtain ⟨cz, hcz⟩ := I.factor z
    rw [I.factor_eq hx hz0 (by rw [hxe]; exact fun h ↦ hze h.symm) hcx hcz]
    exact I.factor_eq hz0 I.he hze hcz hc
  · exact I.factor_eq hx I.he hxe hcx hc

/-- Formula (A): `B₀ x z = d · θ (B₀ z x)` for all `x`, `z`, with `d = θ c`
(apply `θ` to `factor_everywhere`). -/
theorem formula_A : ∃ d, ∀ x z, I.B₀ x z = d * I.θ (I.B₀ z x) := by
  obtain ⟨c, hc⟩ := I.factor_everywhere
  refine ⟨I.θ c, fun x z ↦ ?_⟩
  rw [← I.θ_mul, ← hc, I.θ_ψ]

/-! ### Rescaling -/

/-- The constant `d` of formula (A). -/
noncomputable def dA : D := Classical.choose I.formula_A

/-- `B₀ x z = d · θ (B₀ z x)`. -/
theorem dA_spec (x z : E) : I.B₀ x z = I.dA * I.θ (I.B₀ z x) :=
  Classical.choose_spec I.formula_A x z

variable (w : E)

/-- The involution `a* := t₀ · θ a · t₀⁻¹`, with `t₀ = B₀ w w`. -/
noncomputable def invol (a : D) : D := I.B₀ w w * I.θ a * (I.B₀ w w)⁻¹

/-- The hermitian form `B x z := B₀ x z · t₀⁻¹`. -/
noncomputable def Bh (x z : E) : D := I.B₀ x z * (I.B₀ w w)⁻¹

variable {w}

/-- `θ t₀⁻¹ = t₀⁻¹ · d`, from formula (A) with `x = z = w`: `t₀ = d · θ t₀`. -/
theorem θ_t₀ (hw : I.B₀ w w ≠ 0) : I.θ (I.B₀ w w)⁻¹ = (I.B₀ w w)⁻¹ * I.dA := by
  have hA := I.dA_spec w w
  have hd : I.dA ≠ 0 := by
    intro h; rw [h, zero_mul] at hA; exact hw hA
  have hθ : I.θ (I.B₀ w w) = I.dA⁻¹ * I.B₀ w w := by
    calc I.θ (I.B₀ w w) = I.dA⁻¹ * (I.dA * I.θ (I.B₀ w w)) :=
          (inv_mul_cancel_left₀ hd _).symm
      _ = I.dA⁻¹ * I.B₀ w w := by rw [← hA]
  rw [I.θ_inv hw, hθ, mul_inv_rev, inv_inv]

/-- `B` is hermitian: `B z x = (B x z)*`. -/
theorem Bh_herm (hw : I.B₀ w w ≠ 0) (x z : E) : I.Bh w z x = I.invol w (I.Bh w x z) := by
  simp only [Bh, invol]
  rw [I.dA_spec z x, I.θ_mul, I.θ_t₀ hw]
  simp only [← mul_assoc, mul_inv_cancel₀ hw, one_mul]

/-- `B (a • w) w = a`. -/
theorem Bh_w (hw : I.B₀ w w ≠ 0) (a : D) : I.Bh w (a • w) w = a := by
  simp only [Bh, I.B₀_smul_left, mul_assoc, mul_inv_cancel₀ hw, mul_one]

/-- `*` is an involution: write `a = B (a • w) w` and use hermiticity twice. -/
theorem star_star' (hw : I.B₀ w w ≠ 0) (a : D) : I.invol w (I.invol w a) = a := by
  calc I.invol w (I.invol w a) = I.invol w (I.invol w (I.Bh w (a • w) w)) := by
        rw [I.Bh_w hw]
    _ = I.invol w (I.Bh w w (a • w)) := by rw [← I.Bh_herm hw]
    _ = I.Bh w (a • w) w := by rw [← I.Bh_herm hw]
    _ = a := I.Bh_w hw a

/-- `(a * b)* = b* * a*`. -/
theorem star_mul'' (hw : I.B₀ w w ≠ 0) (a b : D) :
    I.invol w (a * b) = I.invol w b * I.invol w a := by
  simp only [invol, I.θ_mul, ← mul_assoc, inv_mul_cancel_right₀ hw]

/-- `(a + b)* = a* + b*`. -/
theorem star_add' (a b : D) : I.invol w (a + b) = I.invol w a + I.invol w b := by
  simp only [invol, I.θ_add, mul_add, add_mul]

/-- The involution as a `StarRing` structure on `D`. -/
@[instance_reducible]
noncomputable def starRing' (hw : I.B₀ w w ≠ 0) : StarRing D where
  star := I.invol w
  star_involutive := I.star_star' hw
  star_mul := I.star_mul'' hw
  star_add := I.star_add'

/-- The hermitian form as an `HForm` for the involution `starRing'`. -/
noncomputable def hform (hw : I.B₀ w w ≠ 0) : @HForm D E _ (I.starRing' hw) _ _ :=
  @HForm.mk D E _ (I.starRing' hw) _ _ (I.Bh w)
    (fun x x' y ↦ by simp only [Bh, I.B₀_add_left, add_mul])
    (fun a x y ↦ by simp only [Bh, I.B₀_smul_left, mul_assoc])
    (fun x y ↦ I.Bh_herm hw x y)

/-- Orthogonality for `B` is the polarity: `B y x = 0 ↔ y ∈ pol (D·x)` for `x ≠ 0`. -/
theorem Bh_eq_zero_iff (x y : E) (hx : x ≠ 0) (hw : I.B₀ w w ≠ 0) :
    I.Bh w y x = 0 ↔ y ∈ G.pol (D ∙ x) := by
  rw [Bh, mul_eq_zero, or_iff_left (inv_ne_zero hw), I.B₀_eq_zero_iff hx]

include I in
/-- **Birkhoff–von Neumann for the polarity** (Holland 3.6, case (H)). If some point `D·w`
is not contained in its own polar, then `D` has an involution `*` and there is a hermitian
form `B` (`HForm`) with `B y x = 0 ↔ y ∈ pol (D·x)` for all `x ≠ 0`. -/
theorem hermitian {w : E} (hw : ¬ D ∙ w ≤ G.pol (D ∙ w)) :
    ∃ (s : StarRing D) (B : @HForm D E _ s _ _),
      ∀ x y, x ≠ 0 → (B.toFun y x = 0 ↔ y ∈ G.pol (D ∙ x)) := by
  have hw0 := I.B₀_anisotropic hw
  exact ⟨I.starRing' hw0, I.hform hw0, fun x y hx ↦ I.Bh_eq_zero_iff x y hx hw0⟩

end Gauge

end PointSystem

end HForm

end KreinLattice
