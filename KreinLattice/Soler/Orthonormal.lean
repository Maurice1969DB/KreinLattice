import KreinLattice.Holland.Theorem

/-!
# Solèr's theorem: from equal lengths to an orthonormal sequence

Two facts from Holland (Bull. AMS 32 (1995)) around Solèr's theorem:

1. **An orthomodular form is anisotropic** (Holland §1, after Def. 1.2), here inside a
   subspace Q with Q ∩ Q′ = 0: `anisotropic_in`.
2. **The remark after Holland's Theorem 1.3**: an orthogonal sequence with equal
   ⟨eᵢ, eᵢ⟩ = λ suffices. With the involution ρ# = λρ*λ⁻¹ (`hstar`) and the form
   [x, y] = ⟨x, y⟩λ⁻¹ (`rescaleForm`) the sequence becomes orthonormal, with the same ⊥
   (`rescale_perp`). If φ satisfies φ(ρ#) = φ(ρ)* and φ(λ) is central, then also
   φ(ρ*) = φ(ρ)* (`back`).

`SolerFieldON` states Holland's Theorem 1.3 (the division ring is ℝ, ℂ or ℍ) for a form
with an infinite *orthonormal* sequence.
-/

namespace KreinLattice

open RelLattice Quaternion

universe w

namespace HForm

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable (B : HForm D E)

/-- B(x − a·q, y) = B(x, y) − a·B(q, y). -/
theorem left_sub_multiple (x q y : E) (a : D) : B (x - a • q) y = B x y - a * B q y := by
  rw [sub_eq_add_neg, ← neg_smul, B.add_left, B.smul_left, neg_mul, ← sub_eq_add_neg]

/-- **An orthomodular form is anisotropic** (Holland §1). If Q ∩ Q′ = 0 and Q is
orthomodular, then v ∈ Q and B(v, v) = 0 imply v = 0.
1. D·v is closed in Q: an x ∈ Q orthogonal to Q ∩ v′ satisfies B(h, x) = B(h, v)·c for
   h ∈ Q, so x − c*·v ∈ Q ∩ Q′ = 0.
2. Orthomodularity gives D·v + (Q ∩ v′) = Q; since v is isotropic, D·v ≤ Q ∩ v′, so
   Q ∩ v′ = Q.
3. Hence v is orthogonal to all of Q, so v ∈ Q ∩ Q′ = 0. -/
theorem anisotropic_in {Q : Submodule D E} (hK : Q ⊓ B.perp Q = ⊥) (hOM : B.OrthomodularIn Q)
    {v : E} (hvQ : v ∈ Q) (hvv : B v v = 0) : v = 0 := by
  by_contra hv0
  -- v is not orthogonal to all of Q
  obtain ⟨q, hqQ, hq⟩ : ∃ q ∈ Q, B q v ≠ 0 := by
    by_contra h
    push Not at h
    have hm : v ∈ Q ⊓ B.perp Q := ⟨hvQ, (B.mem_perp).2 h⟩
    rw [hK] at hm
    exact hv0 ((Submodule.mem_bot D).1 hm)
  -- 1. D·v is closed in Q
  have hclosed : Q ⊓ B.perp (Q ⊓ B.perp (D ∙ v)) = D ∙ v := by
    apply le_antisymm
    · rintro x ⟨hxQ, hxp⟩
      have hx : ∀ h ∈ Q, B h x = B h v * ((B q v)⁻¹ * B q x) := by
        intro h hh
        have hm : h - (B h v * (B q v)⁻¹) • q ∈ Q ⊓ B.perp (D ∙ v) := by
          refine ⟨Q.sub_mem hh (Q.smul_mem _ hqQ), (B.mem_perp).2 fun m hm ↦ ?_⟩
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hm
          rw [B.smul_left, B.herm', B.left_sub_multiple, mul_assoc, inv_mul_cancel₀ hq,
            mul_one, sub_self, star_zero, mul_zero]
        have h0 := (B.mem_perp).1 hxp _ hm
        rw [B.left_sub_multiple, sub_eq_zero] at h0
        rw [h0, mul_assoc]
      have hy : x - star ((B q v)⁻¹ * B q x) • v ∈ Q ⊓ B.perp Q := by
        refine ⟨Q.sub_mem hxQ (Q.smul_mem _ hvQ), (B.mem_perp).2 fun h hh ↦ ?_⟩
        rw [sub_eq_add_neg, ← neg_smul, B.add_right, B.smul_right, star_neg, star_star,
          hx h hh, mul_neg, add_neg_cancel]
      rw [hK, Submodule.mem_bot, sub_eq_zero] at hy
      rw [hy]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨hvQ, (B.mem_perp).2 fun m hm ↦ ?_⟩
      have h1 := (B.mem_perp).1 hm.2 v (Submodule.mem_span_singleton_self v)
      rw [B.herm', h1, star_zero]
  -- 2. orthomodularity, and D·v ≤ Q ∩ v′
  have hsum := hOM (D ∙ v) ((Submodule.span_singleton_le_iff_mem _ _).2 hvQ) hclosed
  have hvp : D ∙ v ≤ Q ⊓ B.perp (D ∙ v) := by
    rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨hvQ, (B.mem_perp).2 fun m hm ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hm
    rw [B.smul_left, hvv, mul_zero]
  rw [sup_eq_right.2 hvp] at hsum
  -- 3. q ∈ Q = Q ∩ v′, so B(q, v) = 0
  have hq' : q ∈ Q ⊓ B.perp (D ∙ v) := by rw [hsum]; exact hqQ
  have h2 := (B.mem_perp).1 hq'.2 v (Submodule.mem_span_singleton_self v)
  apply hq
  rw [B.herm', h2, star_zero]

/-! ### Rescaling: the remark after Holland 1.3 -/

/-- The rescaled involution ρ# = λρ*λ⁻¹. -/
def hstar (l ρ : D) : D := l * star ρ * l⁻¹

variable {B}

omit [AddCommGroup E] [Module D E] in
/-- ρ## = ρ, for λ* = λ ≠ 0. -/
theorem hstar_hstar {l : D} (hl : star l = l) (hl0 : l ≠ 0) (ρ : D) :
    hstar l (hstar l ρ) = ρ := by
  simp only [hstar, star_mul, star_star, star_inv₀, hl, ← mul_assoc, mul_inv_cancel₀ hl0,
    one_mul, mul_inv_cancel_right₀ hl0]

omit [AddCommGroup E] [Module D E] in
/-- (ab)# = b#·a#. -/
theorem hstar_mul {l : D} (hl0 : l ≠ 0) (a b : D) :
    hstar l (a * b) = hstar l b * hstar l a := by
  simp only [hstar, star_mul, ← mul_assoc, inv_mul_cancel_right₀ hl0]

omit [AddCommGroup E] [Module D E] in
/-- (a + b)# = a# + b#. -/
theorem hstar_add (l a b : D) : hstar l (a + b) = hstar l a + hstar l b := by
  simp only [hstar, star_add, mul_add, add_mul]

omit [AddCommGroup E] [Module D E] in
/-- The rescaled involution as a `StarRing`. -/
@[instance_reducible]
def rescaleStar {l : D} (hl : star l = l) (hl0 : l ≠ 0) : StarRing D where
  star := hstar l
  star_involutive := hstar_hstar hl hl0
  star_mul := hstar_mul hl0
  star_add := hstar_add l

variable (B) in
/-- The rescaled form [x, y] = ⟨x, y⟩λ⁻¹, hermitian for #. -/
def rescaleForm {l : D} (hl : star l = l) (hl0 : l ≠ 0) :
    @HForm D E _ (rescaleStar hl hl0) _ _ :=
  @HForm.mk D E _ (rescaleStar hl hl0) _ _ (fun x y ↦ B x y * l⁻¹)
    (fun x x' y ↦ by simp only [B.add_left, add_mul])
    (fun a x y ↦ by simp only [B.smul_left, mul_assoc])
    (fun x y ↦ by
      change B y x * l⁻¹ = hstar l (B x y * l⁻¹)
      simp only [hstar, star_mul, star_inv₀, hl, ← mul_assoc, mul_inv_cancel₀ hl0, one_mul,
        ← B.herm' x y])

/-- The rescaled form has the same orthogonal complements. -/
theorem rescale_perp {l : D} (hl : star l = l) (hl0 : l ≠ 0) (M : Submodule D E) :
    @HForm.perp D E _ (rescaleStar hl hl0) _ _ (rescaleForm B hl hl0) M = B.perp M := by
  ext y
  simp only [HForm.mem_perp]
  refine forall₂_congr fun m _ ↦ ?_
  change B m y * l⁻¹ = 0 ↔ B m y = 0
  rw [mul_eq_zero, or_iff_left (inv_ne_zero hl0)]

/-- **Back to the original involution.** If φ(ρ#) = φ(ρ)* for all ρ and φ(λ) is
central, then φ(ρ*) = φ(ρ)*, because ρ* = λ⁻¹ρ#λ. -/
theorem back {K₀ : Type*} [DivisionRing K₀] [StarRing K₀] (φ : D ≃+* K₀) {l : D}
    (hl0 : l ≠ 0) (hφ : ∀ c, φ (hstar l c) = star (φ c)) (hc : ∀ x, φ l * x = x * φ l)
    (c : D) : φ (star c) = star (φ c) := by
  have e : star c = l⁻¹ * hstar l c * l := by
    simp only [hstar, ← mul_assoc, inv_mul_cancel₀ hl0, one_mul, inv_mul_cancel_right₀ hl0]
  rw [e, map_mul, map_mul, hφ, map_inv₀, mul_assoc, ← hc, ← mul_assoc,
    inv_mul_cancel₀ ((map_ne_zero φ).2 hl0), one_mul]

variable (B) in
/-- **Solèr's theorem, as in Holland's Theorem 1.3** (M. P. Solèr, Comm. Algebra 23
(1995) 219–243). If the form is orthomodular inside Q, with Q ∩ Q′ = 0, and Q contains
an infinite *orthonormal* sequence, then the division ring is ℝ, ℂ or ℍ with the usual
involution. -/
def SolerFieldON : Prop :=
  ∀ Q : Submodule D E, Q ⊓ B.perp Q = ⊥ → B.OrthomodularIn Q →
    (∃ e, B.SolerSeqVec Q e ∧ B (e 0) (e 0) = 1) →
    (∃ φ : D ≃+* ℝ, ∀ c, φ (star c) = star (φ c)) ∨
      (∃ φ : D ≃+* ℂ, ∀ c, φ (star c) = star (φ c)) ∨
      (∃ φ : D ≃+* ℍ, ∀ c, φ (star c) = star (φ c))

end HForm

end KreinLattice
