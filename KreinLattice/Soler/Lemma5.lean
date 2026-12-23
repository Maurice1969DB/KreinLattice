import KreinLattice.Soler.PrestelLengths

/-!
# Solèr's Lemma 5: lengths with central coefficients are central

If y = Σ cₙeₙ with every cₙ central, then L = ⟨y, y⟩ is central (`length_central`)
(M. P. Solèr, Comm. Algebra 23 (1995), Lemma 5). This is used to prove F ≅ ℝ (`isoR`) without
assuming `SymCentral`: the vectors in Prestel's Lemma 4.2 have coefficients 2⁻ⁿ or 0.

**Deviation from Solèr.** Solèr uses his Corollary 4 (a sequence with lengths λ⟨gᵢ⟩). The
proof here is shorter:
1. `unitary_comm`: if uu* = 1, then u·eₙ is again an orthonormal sequence and u·y has the same
   coefficients cₙ against it as y against eₙ. An isometry (`iso_lin`) and `fourier_unique`
   give uLu* = L, so uL = Lu.
2. `cayley`: for skew s (s* = −s), u = (1 − s)(1 + s)⁻¹ is unitary (Cayley transform) and s can
   be recovered from u. So L commutes with every skew scalar.
3. `central_of_skew`: a symmetric scalar commuting with all skew scalars is central. For
   symmetric a, d = La − aL is skew, and L(ad + da) = (ad + da)L gives 2d² = 0, so d = 0.
-/

namespace KreinLattice

namespace HForm

section Algebra

variable {D : Type*} [DivisionRing D] [StarRing D]

/-- A skew scalar is never −1 (as 1 + 1 ≠ 0). -/
theorem one_add_skew (h2 : (2 : D) ≠ 0) {s : D} (hs : star s = -s) : 1 + s ≠ 0 := by
  intro h
  have hs1 : s = -1 := eq_neg_of_add_eq_zero_right h
  rw [hs1, star_neg, star_one, neg_neg] at hs
  apply h2
  calc (2 : D) = 1 + 1 := by norm_num
    _ = 0 := by nth_rewrite 1 [← hs]; exact neg_add_cancel 1

/-- **Cayley transform.** If L commutes with every unitary u (uu* = 1), it commutes with every
skew s: take u = (1 − s)(1 + s)⁻¹; then 1 + u = 2(1 + s)⁻¹, so s is recovered from u. -/
theorem cayley (h2 : (2 : D) ≠ 0) {L : D} (hL : ∀ u : D, u * star u = 1 → Commute L u)
    {s : D} (hs : star s = -s) : Commute L s := by
  have hp : 1 + s ≠ 0 := one_add_skew h2 hs
  have hm : 1 - s ≠ 0 := by
    rw [sub_eq_add_neg]
    exact one_add_skew h2 (by rw [star_neg, hs])
  set u := (1 - s) * (1 + s)⁻¹ with hud
  -- u is unitary
  have hsu : star u = (1 - s)⁻¹ * (1 + s) := by
    rw [hud, star_mul, star_inv₀, star_add, star_sub, star_one, hs, sub_neg_eq_add,
      ← sub_eq_add_neg]
  have hcomm : (1 + s)⁻¹ * (1 - s)⁻¹ = (1 - s)⁻¹ * (1 + s)⁻¹ := by
    rw [← mul_inv_rev, ← mul_inv_rev]
    congr 1
    noncomm_ring
  have hu : u * star u = 1 := by
    rw [hsu, hud, mul_assoc, ← mul_assoc (1 + s)⁻¹, hcomm, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hm, one_mul, inv_mul_cancel₀ hp]
  -- (1 + s)⁻¹ = 2⁻¹(1 + u)
  have h1u : (1 + s)⁻¹ = 2⁻¹ * (1 + u) := by
    rw [hud]
    have e : (1 : D) + (1 - s) * (1 + s)⁻¹ = 2 * (1 + s)⁻¹ := by
      calc (1 : D) + (1 - s) * (1 + s)⁻¹ = ((1 + s) + (1 - s)) * (1 + s)⁻¹ := by
            rw [add_mul, mul_inv_cancel₀ hp]
        _ = 2 * (1 + s)⁻¹ := by rw [add_add_sub_cancel, one_add_one_eq_two]
    rw [e, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  have hL1 : Commute L (1 + s)⁻¹ := by
    rw [h1u]
    exact ((Commute.ofNat_right L 2).inv_right₀).mul_right ((Commute.one_right L).add_right
      (hL u hu))
  have hL2 : Commute L (1 + s) := by simpa only [inv_inv] using hL1.inv_right₀
  have := hL2.sub_right (Commute.one_right L)
  rwa [add_sub_cancel_left] at this

/-- **A symmetric scalar commuting with all skew scalars is central.** For symmetric a,
d = La − aL is skew; as ad + da is skew too, L(ad + da) = (ad + da)L, which gives 2d² = 0, so
d = 0. Finally every x is (x + x*)/2 + (x − x*)/2, symmetric plus skew. -/
theorem central_of_skew (h2 : (2 : D) ≠ 0) {L : D} (hL : star L = L)
    (hsk : ∀ s : D, star s = -s → Commute L s) : ∀ x : D, Commute x L := by
  have hc2 : ∀ y : D, y * 2⁻¹ = 2⁻¹ * y := fun y ↦ ((Commute.ofNat_right y 2).inv_right₀).eq
  -- first the symmetric scalars
  have sym : ∀ a : D, star a = a → Commute L a := by
    intro a ha
    obtain ⟨d, hd⟩ : ∃ d : D, d = L * a - a * L := ⟨_, rfl⟩
    have hds : star d = -d := by
      rw [hd, star_sub, star_mul, star_mul, hL, ha, neg_sub]
    have hLd : L * d = d * L := hsk d hds
    have hLa : L * a = a * L + d := by rw [hd]; abel
    have hads : star (a * d + d * a) = -(a * d + d * a) := by
      rw [star_add, star_mul, star_mul, ha, hds, neg_mul, mul_neg, neg_add, add_comm]
    have hc := (hsk _ hads).eq
    have e1 : L * (a * d) = a * d * L + d * d := by
      rw [← mul_assoc, hLa, add_mul, mul_assoc a L d, hLd, ← mul_assoc]
    have e2 : L * (d * a) = d * a * L + d * d := by
      rw [← mul_assoc, hLd, mul_assoc, hLa, mul_add, ← mul_assoc]
    rw [mul_add, e1, e2, add_mul] at hc
    have hdd : (2 : D) * (d * d) = 0 := by
      rw [two_mul]
      linear_combination (norm := abel) hc
    have hd0 : d = 0 := mul_self_eq_zero.1 ((mul_eq_zero.1 hdd).resolve_left h2)
    rwa [hd, sub_eq_zero] at hd0
  -- then all scalars: x = (x + x*)/2 + (x − x*)/2
  intro x
  apply Commute.symm
  have hx : x = (x + star x) * 2⁻¹ + (x - star x) * 2⁻¹ := by
    rw [← add_mul, show x + star x + (x - star x) = x * 2 by noncomm_ring, mul_assoc,
      mul_inv_cancel₀ h2, mul_one]
  rw [hx]
  refine (sym _ ?_).add_right (hsk _ ?_)
  · rw [star_mul, star_inv₀, star_ofNat, star_add, star_star, ← hc2, add_comm]
  · rw [star_mul, star_inv₀, star_ofNat, star_sub, star_star, ← hc2, ← neg_mul, neg_sub]

end Algebra

section Length

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable {B : HForm D E}

namespace Prestel33

variable (A : Prestel33 B)

/-- **Unitary scalars commute with L = ⟨y, y⟩** if the coefficients cₙ = ⟨y, eₙ⟩ are central.
The sequence gₙ = u·eₙ is orthonormal with the same span as eₙ. An isometry Φ with Φ(eₙ) = gₙ
sends y to the vector with coefficients cₙ against gₙ, and u·y has these coefficients too
(ucₙu* = cₙ). So Φ(y) = u·y and L = ⟨Φy, Φy⟩ = uLu*. -/
theorem unitary_comm {y : E} (hc : ∀ n, ∀ x : D, Commute x (B y (A.e n))) {u : D}
    (hu : u * star u = 1) : u * B y y = B y y * u := by
  have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one hu
  have hsu : star u = u⁻¹ := (inv_eq_of_mul_eq_one_right hu).symm
  have hu' : star u * u = 1 := by rw [hsu, inv_mul_cancel₀ hu0]
  -- the sequence gₙ = u·eₙ
  obtain ⟨g, hgd⟩ : ∃ g : ℕ → E, ∀ n, g n = u • A.e n := ⟨_, fun _ ↦ rfl⟩
  have hg : B.OrthonormalSeq g := by
    refine ⟨fun n ↦ ?_, fun i j h ↦ ?_⟩
    · rw [hgd, B.smul_left, B.smul_right, A.on.1, one_mul, hu]
    · rw [hgd, hgd, B.smul_left, B.smul_right, A.on.2 i j h, zero_mul, mul_zero]
  have hspan : Submodule.span D (Set.range g) = Submodule.span D (Set.range A.e) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      rw [hgd]
      exact Submodule.smul_mem _ u (Submodule.subset_span ⟨n, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      have : A.e n = u⁻¹ • g n := by rw [hgd, smul_smul, inv_mul_cancel₀ hu0, one_smul]
      rw [SetLike.mem_coe, this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  have hsl : B.sharpClosure g = ⊤ := by
    unfold sharpClosure
    rw [hspan]
    exact A.full
  have hmem : ∀ z : E, z ∈ B.sharpClosure g := fun z ↦ by rw [hsl]; trivial
  -- the isometry Φ with Φ(eₙ) = gₙ
  obtain ⟨Φ, hΦ, hΦe, -⟩ := A.iso_lin hg
  have heq : Φ y = u • y := fourier_unique A.om (hmem _) (hmem _) fun n ↦ by
    rw [← hΦe n, hΦ, hΦe n, hgd, B.smul_left, B.smul_right, ← mul_assoc, (hc n u).eq,
      mul_assoc, hu, mul_one]
  have hL := hΦ y y
  rw [heq, B.smul_left, B.smul_right] at hL
  -- uLu* = L, so uL = Lu
  calc u * B y y = u * B y y * (star u * u) := by rw [hu', mul_one]
    _ = B y y * u := by rw [← mul_assoc, mul_assoc u, hL]

/-- **Solèr, Lemma 5.** If all coefficients ⟨y, eₙ⟩ are central, so is the length ⟨y, y⟩:
unitary scalars commute with it (`unitary_comm`), hence so do skew ones (`cayley`), and a
symmetric scalar commuting with all skew scalars is central (`central_of_skew`). -/
theorem length_central {y : E} (hc : ∀ n, ∀ x : D, Commute x (B y (A.e n))) :
    ∀ x : D, Commute x (B y y) :=
  central_of_skew (two_ne A.om A.on) (B.herm' y y).symm fun _ hs ↦
    cayley (two_ne A.om A.on) (fun _ hu ↦ (A.unitary_comm hc hu).symm) hs

end Prestel33

end Length

end HForm

end KreinLattice
