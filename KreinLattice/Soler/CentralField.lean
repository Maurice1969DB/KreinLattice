import KreinLattice.Soler.PrestelBridge

/-!
# Solèr's theorem, case A: symmetric scalars are central

If every symmetric scalar is central (`SymCentral`), then the division ring D with its involution
is ℝ, ℂ or ℍ with the standard involution (`field_central`).

By Prestel's Lemmas 3.8–4.2 (proved here over a division ring) the symmetric scalars form a copy
ι(ℝ) of ℝ, and they are central, so D is an ℝ-algebra. The rest is a Frobenius-type argument:

1. every scalar is symmetric plus skew: d = (d + d*)/2 + (d − d*)/2 (`decompose`);
2. if * is the identity, D ≅ ℝ;
3. otherwise there is j with j² = −1, j* = −j (`sqrt_neg_one`). For skew x, c = xj + jx is
   symmetric and x + (c/2)·j anticommutes with j (`step`);
4. if no nonzero skew scalar anticommutes with j, every skew scalar is a real multiple of j and
   D ≅ ℂ;
5. otherwise normalizing gives k₁ with k₁² = −1, k₁j = −jk₁, and (j, k₁, jk₁) is a quaternion
   basis. A skew x minus its parts along j, k₁, jk₁ anticommutes with j and k₁, hence commutes
   with jk₁, and also anticommutes with jk₁, so it is 0 (`zero_of_anti`). Thus D ≅ ℍ.

The isomorphisms are built with `Complex.liftAux` and `QuaternionAlgebra.Basis.liftHom`.
Finally `soler_on_central` proves `SolerFieldON` and `soler_field_central` proves `SolerField`
for every division ring satisfying `SymCentral` (M. P. Solèr, Comm. Algebra 23 (1995), case A).
-/

open Quaternion

namespace KreinLattice

namespace HForm

section Algebra

variable {D : Type*} [DivisionRing D]

/-- A central factor can be pulled out: (c·u)·v + v·(c·u) = c·(u·v + v·u). -/
theorem anti_central {c : D} (hc : ∀ x : D, Commute x c) (u v : D) :
    c * u * v + v * (c * u) = c * (u * v + v * u) := by
  rw [mul_add, mul_assoc, ← mul_assoc v c u, (hc v).eq, mul_assoc]

/-- If x anticommutes with u and with v, then x commutes with u·v. -/
theorem anti_anti {x u v : D} (hu : x * u = -(u * x)) (hv : x * v = -(v * x)) :
    x * (u * v) = u * v * x := by
  rw [← mul_assoc, hu, neg_mul, mul_assoc, hv, mul_neg, neg_neg, mul_assoc]

/-- If x both commutes and anticommutes with w ≠ 0, then x = 0 (as 2 ≠ 0). -/
theorem zero_of_anti {x w : D} (h2 : (2 : D) ≠ 0) (hw : w ≠ 0) (hc : x * w = w * x)
    (ha : x * w = -(w * x)) : x = 0 := by
  rw [hc] at ha
  have h : 2 * (w * x) = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.1 ha
  simpa [h2, hw] using h

end Algebra

section Closure

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]

/-- The ♯-closure W = (span e)^♯♯ inside Q of an orthonormal sequence e in an orthomodular Q
with Q ⊓ Q′ = 0, with the restricted form, satisfies Prestel's hypothesis 3.3 (Prestel 2.3,
`restrict_orthomodular`). -/
noncomputable def prestel33OfClosure (B : HForm D E) {Q : Submodule D E}
    (hK : Q ⊓ B.perp Q = ⊥) (hOM : B.OrthomodularIn Q) {e : ℕ → E} (he : B.SolerSeqVec Q e)
    (he1 : B (e 0) (e 0) = 1) :
    Prestel33 (B.restrict (Q ⊓ B.perp (Q ⊓ B.perp (Submodule.span D (Set.range e))))) := by
  -- W = (span e)^♯♯, the ♯-closure of e inside Q
  have hSQ : Submodule.span D (Set.range e) ≤ Q :=
    Submodule.span_le.2 (by rintro _ ⟨n, rfl⟩; exact (he.1 n).1)
  set W := Q ⊓ B.perp (Q ⊓ B.perp (Submodule.span D (Set.range e)))
  have hWQ : W ≤ Q := inf_le_left
  have hW : Q ⊓ B.perp (Q ⊓ B.perp W) = W := sharp_three inf_le_left
  have heW : ∀ n, e n ∈ W := fun n ↦ inside_le hSQ (Submodule.subset_span ⟨n, rfl⟩)
  have han : ∀ v ∈ W, B v v = 0 → v = 0 := fun v hv h ↦ B.anisotropic_in hK hOM (hWQ hv) h
  -- Prestel33 for the form restricted to W
  exact
    { om := restrict_orthomodular (fun U hU ↦ part_orthomodular hOM hWQ hW hU) han
      e := fun n ↦ ⟨e n, heW n⟩
      on := ⟨fun n ↦ by
          change B (e n) (e n) = 1
          rw [he.2.2 n, he1],
        fun i j hij ↦ he.2.1 i j hij⟩
      full := by
        refine eq_top_iff.2 fun v _ ↦ ?_
        change v ∈ (B.restrict W).perp ((B.restrict W).perp _)
        refine ((B.restrict W).mem_perp).2 fun m hm ↦ ?_
        have hm' : (m : E) ∈ Q ⊓ B.perp (Submodule.span D (Set.range e)) :=
          ⟨hWQ m.property,
            (mem_perp_seq (B := B)).2 fun n ↦ (mem_perp_seq (B := B.restrict W)).1 hm n⟩
        exact (B.mem_perp).1 v.property.2 m hm' }

end Closure

section Central

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable [Fact (SymCentral D)] {B : HForm D E}

/-- Symmetric scalars are central (the hypothesis `SymCentral`, as a lemma). -/
theorem sym_central {c : D} (hc : star c = c) (x : D) : Commute x c :=
  (Fact.out (p := SymCentral D)) c hc x

omit [Fact (SymCentral D)] in
/-- **Symmetric plus skew**: d = (d + d*)/2 + (d − d*)/2. -/
theorem decompose (h2 : (2 : D) ≠ 0) (d : D) :
    ∃ a x : D, star a = a ∧ star x = -x ∧ d = a + x := by
  have hc2 : ∀ y : D, y * 2⁻¹ = 2⁻¹ * y := fun y ↦ (Commute.ofNat_right y 2).inv_right₀.eq
  refine ⟨(d + star d) * 2⁻¹, (d - star d) * 2⁻¹, ?_, ?_, ?_⟩
  · rw [star_mul, star_inv₀, star_ofNat, star_add, star_star, add_comm (star d), hc2]
  · rw [star_mul, star_inv₀, star_ofNat, star_sub, star_star, ← hc2, ← neg_mul, neg_sub]
  · rw [← add_mul, add_add_sub_cancel, ← mul_two, mul_assoc, mul_inv_cancel₀ h2, mul_one]

/-- **Subtracting the part along u.** If u² = −1, u* = −u and x is skew, there is a symmetric
h (namely (xu + ux)/2) such that x + h·u is skew and anticommutes with u. Anticommutation with
any v that anticommutes with u is preserved. -/
theorem step (h2 : (2 : D) ≠ 0) {u x : D} (hu2 : u * u = -1) (hus : star u = -u)
    (hx : star x = -x) :
    ∃ h : D, star h = h ∧ star (x + h * u) = -(x + h * u) ∧
      (x + h * u) * u = -(u * (x + h * u)) ∧
      ∀ v : D, x * v = -(v * x) → u * v = -(v * u) →
        (x + h * u) * v = -(v * (x + h * u)) := by
  set c := x * u + u * x with hcdef
  have hcs : star c = c := by
    rw [hcdef, star_add, star_mul, star_mul, hus, hx, neg_mul_neg, neg_mul_neg, add_comm]
  have hc2 : c * 2⁻¹ = 2⁻¹ * c := (Commute.ofNat_right c 2).inv_right₀.eq
  have hhs : star (c * 2⁻¹) = c * 2⁻¹ := by
    rw [star_mul, star_inv₀, star_ofNat, hcs, hc2]
  have hhc := sym_central hhs
  refine ⟨c * 2⁻¹, hhs, ?_, ?_, fun v hxv huv ↦ ?_⟩
  · -- (x + h·u)* = −x − u·h = −x − h·u
    rw [star_add, hx, star_mul, hus, hhs, neg_mul, (hhc u).eq, neg_add]
  · -- (x + h·u)u + u(x + h·u) = c + h·(u² + u²) = c − 2h = 0
    rw [← add_eq_zero_iff_eq_neg, add_mul, mul_add,
      show x * u + c * 2⁻¹ * u * u + (u * x + u * (c * 2⁻¹ * u))
        = (x * u + u * x) + (c * 2⁻¹ * u * u + u * (c * 2⁻¹ * u)) by abel,
      anti_central hhc, hu2, ← hcdef, show (-1 : D) + -1 = -2 by norm_num, mul_neg,
      mul_assoc, inv_mul_cancel₀ h2, mul_one, add_neg_cancel]
  · -- (x + h·u)v = −vx − h·vu = −v(x + h·u)
    rw [add_mul, hxv, mul_assoc, huv, mul_add, mul_neg, ← mul_assoc v, (hhc v).eq,
      mul_assoc (c * 2⁻¹) v u, neg_add]

namespace Prestel33

variable (A : Prestel33 B)

omit [Fact (SymCentral D)] in
/-- For skew u: (ι(t)·u)* = ι(−t)·u. -/
theorem star_term (t : ℝ) {u : D} (hus : star u = -u) :
    star (iota A t * u) = iota A (-t) * u := by
  rw [star_mul, hus, iota_star, map_neg, neg_mul, neg_mul, ← (A.iota_central t u).eq]

include A in
/-- **Solèr, case A: D is ℝ, ℂ or ℍ.** If all symmetric scalars are central, there is a ring
isomorphism from D to ℝ, ℂ or ℍ carrying the involution to the standard one. -/
theorem field_central :
    (∃ φ : D ≃+* ℝ, ∀ c, φ (star c) = star (φ c)) ∨
      (∃ φ : D ≃+* ℂ, ∀ c, φ (star c) = star (φ c)) ∨
      (∃ φ : D ≃+* ℍ, ∀ c, φ (star c) = star (φ c)) := by
  have h2 : (2 : D) ≠ 0 := two_ne A.om A.on
  -- D is an ℝ-algebra via ι (ι(t) is central)
  let _ : Algebra ℝ D := (iota A).toAlgebra' fun t x ↦ (A.iota_central t x).eq.symm
  have hsmul : ∀ (t : ℝ) (x : D), t • x = iota A t * x := fun _ _ ↦ rfl
  have halg : ∀ t : ℝ, algebraMap ℝ D t = iota A t := fun _ ↦ rfl
  -- every symmetric scalar is some ι(t)
  have hsym : ∀ a : D, star a = a → ∃ t : ℝ, iota A t = a := fun a ha ↦ ⟨_, A.iota_surj ha⟩
  by_cases hid : ∀ c : D, star c = c
  · -- case ℝ: ι is an isomorphism
    left
    have hsur : Function.Surjective (iota A) := fun c ↦ ⟨_, A.iota_surj (hid c)⟩
    let ψ := RingEquiv.ofBijective (iota A) ⟨(iota A).injective, hsur⟩
    refine ⟨ψ.symm, fun c ↦ ?_⟩
    rw [hid c, star_trivial]
  push Not at hid
  obtain ⟨j, hj2, hjs⟩ := A.sqrt_neg_one hid
  by_cases hq : ∃ y : D, star y = -y ∧ y ≠ 0 ∧ y * j = -(j * y)
  · -- case ℍ
    right; right
    obtain ⟨y, hys, hy0, hyj⟩ := hq
    obtain ⟨s, hss, -, hk2⟩ := A.normalize_unit hys hy0
    have hsc := sym_central hss
    -- k₁ = y/s: k₁² = −1, k₁* = −k₁, k₁j = −jk₁
    obtain ⟨k₁, hk₁⟩ : ∃ k : D, k = y * s⁻¹ := ⟨_, rfl⟩
    rw [← hk₁] at hk2
    have hk1s : star k₁ = -k₁ := by rw [hk₁]; exact normalize_star hys hss hsc
    have hk1j : k₁ * j = -(j * k₁) := by
      rw [hk₁, mul_assoc, ← ((hsc j).inv_right₀).eq, ← mul_assoc, hyj, neg_mul, mul_assoc]
    -- k = j·k₁
    have hks : star (j * k₁) = -(j * k₁) := by
      rw [star_mul, hk1s, hjs, neg_mul_neg, hk1j]
    have hk2' : j * k₁ * (j * k₁) = -1 := by
      calc j * k₁ * (j * k₁) = j * (k₁ * j) * k₁ := by noncomm_ring
        _ = -(j * j * (k₁ * k₁)) := by rw [hk1j]; noncomm_ring
        _ = -1 := by rw [hj2, hk2]; norm_num
    -- the quaternion basis (j, k₁, jk₁)
    obtain ⟨q, hqi, hqj, hqk⟩ : ∃ q : QuaternionAlgebra.Basis D (-1 : ℝ) 0 (-1),
        q.i = j ∧ q.j = k₁ ∧ q.k = j * k₁ :=
      ⟨{ i := j, j := k₁, k := j * k₁
         i_mul_i := by rw [hj2, zero_smul, add_zero, neg_smul, one_smul]
         j_mul_j := by rw [hk2, neg_smul, one_smul]
         i_mul_j := rfl
         j_mul_i := by rw [hk1j, zero_smul, zero_sub] }, rfl, rfl, rfl⟩
    let χ := q.liftHom
    have hχ : ∀ z : ℍ, χ z = iota A z.re + iota A z.imI * j + iota A z.imJ * k₁ +
        iota A z.imK * (j * k₁) := fun z ↦ by
      change q.lift z = _
      rw [QuaternionAlgebra.Basis.lift, halg, hsmul, hsmul, hsmul, hqi, hqj, hqk]
    -- χ is surjective
    have hsur : Function.Surjective χ := fun d ↦ by
      obtain ⟨a, x, has, hxs, rfl⟩ := decompose h2 d
      -- subtract the parts along j, k₁ and k = jk₁
      obtain ⟨h₁, hh₁, hx₁s, hx₁j, -⟩ := step h2 hj2 hjs hxs
      obtain ⟨h₂, hh₂, hx₂s, hx₂k, hx₂v⟩ := step h2 hk2 hk1s hx₁s
      have hx₂j := hx₂v j hx₁j (by rw [hk1j])
      obtain ⟨h₃, hh₃, -, hx₃k, hx₃v⟩ := step h2 hk2' hks hx₂s
      have hx₃j := hx₃v j hx₂j (by rw [mul_assoc, hk1j, mul_neg])
      have hx₃k₁ := hx₃v k₁ hx₂k (by
        rw [mul_assoc, ← mul_assoc k₁ j k₁, hk1j, neg_mul, neg_neg, mul_assoc])
      -- the rest anticommutes with j and k₁, hence commutes with k: it is 0
      have hk0 : j * k₁ ≠ 0 := fun h ↦ by
        rw [h, mul_zero] at hk2'
        exact one_ne_zero (neg_eq_zero.1 hk2'.symm)
      have h0 := zero_of_anti h2 hk0 (anti_anti hx₃j hx₃k₁) hx₃k
      obtain ⟨t₀, rfl⟩ := hsym a has
      obtain ⟨t₁, rfl⟩ := hsym h₁ hh₁
      obtain ⟨t₂, rfl⟩ := hsym h₂ hh₂
      obtain ⟨t₃, rfl⟩ := hsym h₃ hh₃
      refine ⟨⟨t₀, -t₁, -t₂, -t₃⟩, ?_⟩
      rw [hχ]
      simp only [map_neg, neg_mul]
      linear_combination (norm := abel) -h0
    let ψ := RingEquiv.ofBijective χ ⟨χ.toRingHom.injective, hsur⟩
    have hψ : ∀ z, ψ z = χ z := fun _ ↦ rfl
    -- χ carries quaternion conjugation to *
    have hstar : ∀ z : ℍ, χ (star z) = star (χ z) := fun z ↦ by
      rw [hχ, hχ, star_add, star_add, star_add, iota_star, A.star_term _ hjs,
        A.star_term _ hk1s, A.star_term _ hks, Quaternion.re_star, Quaternion.imI_star,
        Quaternion.imJ_star, Quaternion.imK_star]
    refine ⟨ψ.symm, fun c ↦ ?_⟩
    obtain ⟨z, rfl⟩ := ψ.surjective c
    rw [RingEquiv.symm_apply_apply, hψ, ← hstar, ← hψ, RingEquiv.symm_apply_apply]
  · -- case ℂ: every skew scalar is a real multiple of j
    right; left
    push Not at hq
    let χ := Complex.liftAux j hj2
    have hχ : ∀ z : ℂ, χ z = iota A z.re + iota A z.im * j := fun z ↦ by
      rw [Complex.liftAux_apply, halg, hsmul]
    have hsur : Function.Surjective χ := fun d ↦ by
      obtain ⟨a, x, has, hxs, rfl⟩ := decompose h2 d
      obtain ⟨h₁, hh₁, hx₁s, hx₁j, -⟩ := step h2 hj2 hjs hxs
      -- x + h₁j is skew and anticommutes with j, hence 0
      have h0 : x + h₁ * j = 0 := by
        by_contra hne
        exact hq _ hx₁s hne hx₁j
      obtain ⟨t₀, rfl⟩ := hsym a has
      obtain ⟨t₁, rfl⟩ := hsym h₁ hh₁
      refine ⟨⟨t₀, -t₁⟩, ?_⟩
      rw [hχ]
      simp only [map_neg, neg_mul]
      linear_combination (norm := abel) -h0
    let ψ := RingEquiv.ofBijective χ ⟨χ.toRingHom.injective, hsur⟩
    have hψ : ∀ z, ψ z = χ z := fun _ ↦ rfl
    have hstar : ∀ z : ℂ, χ (star z) = star (χ z) := fun z ↦ by
      rw [hχ, hχ, star_add, iota_star, A.star_term _ hjs, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
    refine ⟨ψ.symm, fun c ↦ ?_⟩
    obtain ⟨z, rfl⟩ := ψ.surjective c
    rw [RingEquiv.symm_apply_apply, hψ, ← hstar, ← hψ, RingEquiv.symm_apply_apply]

end Prestel33

/-- **Solèr's theorem (orthonormal version) in case A.** If all symmetric scalars of D are
central, `SolerFieldON` holds: an orthomodular Q with Q ⊓ Q′ = 0 containing an orthonormal
sequence gives D ≅ ℝ, ℂ or ℍ. Apply `field_central` to `prestel33OfClosure`. -/
theorem soler_on_central (B : HForm D E) : B.SolerFieldON := by
  rintro Q hK hOM ⟨e, he, he1⟩
  exact (prestel33OfClosure B hK hOM he he1).field_central

end Central

section Rescale

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]

/-- **Rescaling preserves case A.** If all symmetric scalars are central and λ is symmetric and
nonzero, the same holds for the involution ρ ↦ λρ*λ⁻¹; indeed λ is central, so this is just
ρ ↦ ρ*. -/
theorem symCentral_rescale (hS : SymCentral D) {l : D} (hl : star l = l) (hl0 : l ≠ 0) :
    @SymCentral D _ (rescaleStar hl hl0) := by
  intro c hc x
  -- hc says λc*λ⁻¹ = c; as λ is central this is c* = c
  have h : l * star c * l⁻¹ = c := hc
  rw [← (hS l hl (star c)).eq, mul_assoc, mul_inv_cancel₀ hl0, mul_one] at h
  exact hS c h x

/-- **Solèr's theorem with equal lengths in case A** (the remark after Holland 1995, Thm 1.3).
Rescaling the form by λ = B(e₀, e₀) gives an orthonormal sequence; the rescaled involution still
satisfies `SymCentral` (`symCentral_rescale`), so `soler_on_central` applies. -/
theorem soler_field_central (hS : SymCentral D) (B : HForm D E) : B.SolerField := by
  rintro Q hK hOM ⟨e, he⟩
  -- λ = B(e₀, e₀) is nonzero (anisotropy) and symmetric
  have hl0 : B (e 0) (e 0) ≠ 0 := fun h ↦ (he.1 0).2 (B.anisotropic_in hK hOM (he.1 0).1 h)
  have hl : star (B (e 0) (e 0)) = B (e 0) (e 0) := (B.herm' _ _).symm
  set l := B (e 0) (e 0)
  have hperp := rescale_perp (B := B) hl hl0
  -- Solèr for the rescaled form (case A still holds)
  have h1 := @soler_on_central D E _ (rescaleStar hl hl0) _ _
    ⟨symCentral_rescale hS hl hl0⟩ (rescaleForm B hl hl0) Q
    (by rw [hperp]; exact hK)
    (by
      intro X hX h
      simp only [hperp] at h ⊢
      exact hOM X hX h)
    ⟨e, ⟨he.1, fun i j hij ↦ by
        change B (e i) (e j) * l⁻¹ = 0
        rw [he.2.1 i j hij, zero_mul],
      fun n ↦ by
        change B (e n) (e n) * l⁻¹ = B (e 0) (e 0) * l⁻¹
        rw [he.2.2 n]⟩,
      by change B (e 0) (e 0) * l⁻¹ = 1; exact mul_inv_cancel₀ hl0⟩
  -- φ(λ) is central, since λ is central and φ is an isomorphism
  have hc : ∀ {K₀ : Type} [DivisionRing K₀] (φ : D ≃+* K₀) (x : K₀), φ l * x = x * φ l := by
    intro K₀ _ φ x
    obtain ⟨y, rfl⟩ := φ.surjective x
    rw [← map_mul, ← map_mul, (hS l hl y).eq]
  rcases h1 with ⟨φ, hφ⟩ | ⟨φ, hφ⟩ | ⟨φ, hφ⟩
  · exact Or.inl ⟨φ, back φ hl0 hφ (hc φ)⟩
  · exact Or.inr (Or.inl ⟨φ, back φ hl0 hφ (hc φ)⟩)
  · exact Or.inr (Or.inr ⟨φ, back φ hl0 hφ (hc φ)⟩)

end Rescale

end HForm

end KreinLattice
