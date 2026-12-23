import KreinLattice.Soler.PrestelLengths

/-!
# Prestel, Lemma 3.8, and linearity of the ordering

Lemma 3.8 of Prestel (1995) ("the heart of Solèr's Thesis"): if α* = α and
α ∉ {0, 1, −1}, then Σ αⁿeₙ or Σ α⁻ⁿeₙ exists in E; its length is (1 − α²)⁻¹ or
(1 − α⁻²)⁻¹. As a consequence the lengths order the symmetric central scalars linearly:
β ∈ P or −β ∈ P (`linear`).

The proof is a computation:
* the partial sums xₖ = Σ_{i≤k} αⁱeᵢ (`partialSum`), with
  ⟨xₚ, x_q⟩ = Σ_{i≤min(p,q)} α²ⁱ (`partialSum_G`);
* Aₖ = xₖ₊₁ − α²xₖ; for k ≠ l, Aₖ ⊥ Aₗ − e₀ (`ortho_partialSum`);
* split (1 − α²)⁻¹e₀ = p + q with p ∈ closure(bₘ) and q ⊥ bₘ, where bₘ = A₂ₘ₊₁ − e₀.
  The coefficients γₖ = ⟨q, eₖ⟩ satisfy γₖ₊₁αᵏ⁺¹ − γₖαᵏ⁺² = (−1)ᵏ(1 − γ₀)
  (Prestel (3.9)–(3.11));
* if γ₀ = 1, then γₖ = αᵏ and q = Σ αⁿeₙ. Otherwise the recursion gives a vector with
  coefficients (−α⁻¹)ⁿ, and a sign change (`sign_alt`) turns it into Σ α⁻ⁿeₙ.

**Central scalars.** Prestel works in a field; his proof cancels the error term
ε₀ = γ₀ − 1 on the other side, which needs α to commute with the coefficients γₖ. We
therefore work over a division ring D and assume only that α is *central*
(`∀ x, Commute x α`); this always holds in a field, and in ℍ exactly for real α.
Computations involving only central scalars are done in the field `Subring.center D`
(`central_lift`). For non-central α Prestel (§5) refers to Solèr's Lemma 4
(`KreinLattice.Soler.Lemma4`). `ortho_partialSum` and `seq_shift`, `sign_alt` need no
centrality.
-/

namespace KreinLattice

namespace HForm

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable {B : HForm D E}

/-- The partial sums xₖ = e₀ + αe₁ + ⋯ + αᵏeₖ (Prestel's xₙ in Lemma 3.8). -/
def partialSum (e : ℕ → E) (α : D) : ℕ → E
  | 0 => e 0
  | k + 1 => partialSum e α k + α ^ (k + 1) • e (k + 1)

/-- The sums of squares 1 + α² + α⁴ + ⋯ + α²ᵏ. -/
def sqSum {R : Type*} [Ring R] (α : R) : ℕ → R
  | 0 => 1
  | k + 1 => sqSum α k + α ^ (k + 1) * α ^ (k + 1)

/-- The initial value of `sqSum`. -/
theorem sqSum_zero {R : Type*} [Ring R] (α : R) : sqSum α 0 = 1 := rfl

/-- The recursion step of `sqSum`. -/
theorem sqSum_succ {R : Type*} [Ring R] (α : R) (k : ℕ) :
    sqSum α (k + 1) = sqSum α k + α ^ (k + 1) * α ^ (k + 1) := rfl

/-- The coefficients of xₖ: ⟨xₖ, eⱼ⟩ = αʲ if j ≤ k, and 0 otherwise. -/
theorem partialSum_coef {e : ℕ → E} (he : B.OrthonormalSeq e) (α : D) (k j : ℕ) :
    B (partialSum e α k) (e j) = if j ≤ k then α ^ j else 0 := by
  induction k with
  | zero =>
    change B (e 0) (e j) = _
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [he.1, ite_eq_left le_rfl, pow_zero]
    · rw [he.2 0 j (by omega), ite_eq_right (by omega)]
  | succ k ih =>
    change B (partialSum e α k + α ^ (k + 1) • e (k + 1)) (e j) = _
    rw [B.add_left, B.smul_left, ih]
    rcases lt_trichotomy j (k + 1) with h | rfl | h
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), he.2 (k + 1) j (by omega), mul_zero,
        add_zero]
    · rw [ite_eq_right (by omega), ite_eq_left le_rfl, he.1, mul_one, zero_add]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), he.2 (k + 1) j (by omega), mul_zero,
        add_zero]

/-- ⟨xₚ, x_q⟩ = 1 + α² + ⋯ + α^(2·min(p,q)), for symmetric α. -/
theorem partialSum_G {e : ℕ → E} (he : B.OrthonormalSeq e) {α : D}
    (hst : ∀ k, star (α ^ k) = α ^ k) (p q : ℕ) :
    B (partialSum e α p) (partialSum e α q) = sqSum α (min p q) := by
  induction q with
  | zero =>
    change B (partialSum e α p) (e 0) = _
    rw [partialSum_coef he, ite_eq_left (Nat.zero_le p), pow_zero, Nat.min_zero, sqSum_zero]
  | succ q ih =>
    change B (partialSum e α p) (partialSum e α q + α ^ (q + 1) • e (q + 1)) = _
    rw [B.add_right, B.smul_right, ih, partialSum_coef he, hst]
    by_cases h : q + 1 ≤ p
    · rw [ite_eq_left h, Nat.min_eq_right h, Nat.min_eq_right (show q ≤ p by omega),
        sqSum_succ]
    · rw [ite_eq_right h, zero_mul, add_zero, Nat.min_eq_left (show p ≤ q + 1 by omega),
        Nat.min_eq_left (show p ≤ q by omega)]

namespace Prestel33

variable (A : Prestel33 B)

/-- **Shift** (Lemma 3.4 with gₙ = eₙ₊₁). For every z = Σ cₙeₙ there is s = Σ cₙeₙ₊₁:
⟨s, e₀⟩ = 0, ⟨s, eₙ₊₁⟩ = ⟨z, eₙ⟩ and ⟨s, s⟩ = ⟨z, z⟩. -/
theorem seq_shift (z : E) :
    ∃ s : E, B s (A.e 0) = 0 ∧ (∀ n, B s (A.e (n + 1)) = B z (A.e n)) ∧ B s s = B z z := by
  have hg : B.OrthonormalSeq (fun n ↦ A.e (n + 1)) :=
    A.on.comp (φ := fun n ↦ n + 1) (fun a b h ↦ by simpa using h)
  obtain ⟨s, hs, hc, hi⟩ := lemma34 A.om A.on A.full A.on hg z (A.mem z)
  refine ⟨s, ?_, hc, hi z (A.mem z) s hs hc⟩
  have h0 : A.e 0 ∈ B.perp (Submodule.span D (Set.range fun n ↦ A.e (n + 1))) :=
    (mem_perp_seq).2 fun n ↦ A.on.2 _ _ (Nat.succ_ne_zero n)
  exact (B.orth_symm).1 ((B.mem_perp).1 hs _ h0)

/-- **Sign change.** If Σ cₙeₙ exists, so does Σ cₙ(−1)ⁿeₙ: apply `iso_lin` to the
orthonormal sequence (−1)ⁿeₙ. -/
theorem sign_alt {z : E} {c : ℕ → D} (hz : ∀ n, B z (A.e n) = c n) :
    ∃ z' : E, ∀ n, B z' (A.e n) = c n * (-1) ^ n := by
  have hs : ∀ n, star ((-1 : D) ^ n) = (-1) ^ n := fun n ↦ by
    rw [star_pow, star_neg, star_one]
  have hsq : ∀ n, (-1 : D) ^ n * (-1) ^ n = 1 := fun n ↦ by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hg : B.OrthonormalSeq (fun n ↦ (-1 : D) ^ n • A.e n) := by
    refine ⟨fun n ↦ ?_, fun i j h ↦ ?_⟩
    · rw [B.smul_left, B.smul_right, A.on.1, one_mul, hs, hsq]
    · rw [B.smul_left, B.smul_right, A.on.2 i j h, zero_mul, mul_zero]
  obtain ⟨Φ, hΦ, hΦe, -⟩ := A.iso_lin hg
  refine ⟨Φ z, fun n ↦ ?_⟩
  have he : A.e n = Φ ((-1 : D) ^ n • A.e n) := by
    rw [map_smul, hΦe, smul_smul, hsq, one_smul]
  rw [he, hΦ, B.smul_right, hz, hs]

end Prestel33

/-! ### Central scalars

Computations with central scalars only are done in the field `Subring.center D`, where
`ring` and `field_simp` apply. -/

omit [StarRing D] in
/-- A central scalar is the image of an element of the field `Subring.center D`. -/
theorem central_lift {α : D} (hc : ∀ x : D, Commute x α) :
    ∃ a : Subring.center D, (a : D) = α :=
  ⟨⟨α, Subring.mem_center_iff.2 fun x ↦ hc x⟩, rfl⟩

omit [StarRing D] in
/-- `sqSum` commutes with ring homomorphisms. -/
theorem sqSum_map {K : Type*} [Ring K] (f : K →+* D) (a : K) (k : ℕ) :
    sqSum (f a) k = f (sqSum a k) := by
  induction k with
  | zero => simp [sqSum_zero]
  | succ k ih => simp [sqSum_succ, ih]

omit [StarRing D] in
/-- 1 + α² + ⋯ + α^(2k+2) = 1 + α²(1 + ⋯ + α^(2k)), in a commutative ring. -/
theorem sqSum_step {K : Type*} [CommRing K] (α : K) (k : ℕ) :
    sqSum α (k + 1) = 1 + α ^ 2 * sqSum α k := by
  induction k with
  | zero => rw [sqSum_succ, sqSum_zero]; ring
  | succ k ih =>
    conv_lhs => rw [sqSum_succ, ih]
    rw [sqSum_succ]
    ring

/-- **The core of Lemma 3.8**: Aₖ = xₖ₊₁ − α²xₖ is orthogonal to Aₗ − e₀ for k ≠ l
(Prestel's aₙ ⊥ bₘ, with aₙ = A₂ₙ and bₘ = A₂ₘ₊₁ − e₀). Expanded, the product is
(1 − α²)(Sₘ₊₁ − α²Sₘ − 1) with m = min(k, l) and Sₘ = 1 + α² + ⋯ + α²ᵐ, and
Sₘ₊₁ = 1 + α²Sₘ.

Only powers of α occur, so α need **not** be central: we compute in ℤ[X] and substitute
X = α (`Polynomial.aeval`). Solèr's Lemma 4 uses this. -/
theorem ortho_partialSum {e : ℕ → E} (he : B.OrthonormalSeq e) {α : D}
    (hst : ∀ k, star (α ^ k) = α ^ k) (k l : ℕ) (hkl : k ≠ l) :
    B (partialSum e α (k + 1) - α ^ 2 • partialSum e α k)
      (partialSum e α (l + 1) - α ^ 2 • partialSum e α l - e 0) = 0 := by
  have hx0 : ∀ p, B (partialSum e α p) (e 0) = 1 := fun p ↦ by
    rw [partialSum_coef he, ite_eq_left (Nat.zero_le p), pow_zero]
  simp only [B.sub_left, B.smul_left, B.sub_right', B.smul_right, partialSum_G he hst, hx0,
    hst]
  -- substitute X = α: a ring homomorphism φ : ℤ[X] → D
  set φ : Polynomial ℤ →+* D := (Polynomial.aeval α).toRingHom with hφ
  have hX : φ Polynomial.X = α := Polynomial.aeval_X α
  have hk : ∀ m, sqSum α m = φ (sqSum Polynomial.X m) := fun m ↦ by
    rw [← hX]; exact sqSum_map φ _ m
  rcases Nat.lt_or_gt_of_ne hkl with h | h
  · rw [Nat.min_eq_left (show k + 1 ≤ l + 1 by omega),
      Nat.min_eq_left (show k + 1 ≤ l by omega), Nat.min_eq_left (show k ≤ l + 1 by omega),
      Nat.min_eq_left (show k ≤ l by omega), hk, hk, ← hX, ← map_one φ]
    simp only [← map_pow, ← map_sub, ← map_mul]
    rw [← map_zero φ]
    congr 1
    linear_combination (1 - (Polynomial.X : Polynomial ℤ) ^ 2) *
      sqSum_step (Polynomial.X : Polynomial ℤ) k
  · rw [Nat.min_eq_right (show l + 1 ≤ k + 1 by omega),
      Nat.min_eq_right (show l ≤ k + 1 by omega), Nat.min_eq_right (show l + 1 ≤ k by omega),
      Nat.min_eq_right (show l ≤ k by omega), hk, hk, ← hX, ← map_one φ]
    simp only [← map_pow, ← map_sub, ← map_mul]
    rw [← map_zero φ]
    congr 1
    linear_combination (1 - (Polynomial.X : Polynomial ℤ) ^ 2) *
      sqSum_step (Polynomial.X : Polynomial ℤ) l

omit [StarRing D] in
/-- For β ≠ ±1, 1 − β² ≠ 0, since (1 − β)(1 + β) = 1 − β² also in a division ring. -/
theorem one_sub_sq {β : D} (h1 : β ≠ 1) (hm1 : β ≠ -1) : 1 - β ^ 2 ≠ 0 := by
  intro h
  have h' : (1 - β) * (1 + β) = 0 := by rw [← h]; noncomm_ring
  rcases mul_eq_zero.1 h' with h'' | h''
  · exact h1 (sub_eq_zero.1 h'').symm
  · exact hm1 (eq_neg_of_add_eq_zero_right h'')

namespace Prestel33

variable (A : Prestel33 B)

/-- **Prestel, Lemma 3.8**, for central α. If α is symmetric, central and
α ∉ {0, 1, −1}, then Σ αⁿeₙ or Σ α⁻ⁿeₙ exists in E.

Centrality is used in one place (`T`), to move α past the coefficients γₖ = ⟨q, eₖ⟩. -/
theorem lemma38 {α : D} (hα : star α = α) (hc : ∀ x : D, Commute x α) (h0 : α ≠ 0)
    (h1 : α ≠ 1) (hm1 : α ≠ -1) :
    (∃ a : E, ∀ n, B a (A.e n) = α ^ n) ∨ ∃ a : E, ∀ n, B a (A.e n) = α⁻¹ ^ n := by
  have hst : ∀ k, star (α ^ k) = α ^ k := fun k ↦ by rw [star_pow, hα]
  have hc2 := one_sub_sq h1 hm1
  -- Prestel's aₙ = A₂ₙ and bₘ = A₂ₘ₊₁ − e₀
  let Av : ℕ → E := fun k ↦ partialSum A.e α (k + 1) - α ^ 2 • partialSum A.e α k
  let bv : ℕ → E := fun m ↦ Av (2 * m + 1) - A.e 0
  have hort : ∀ k l, k ≠ l → B (Av k) (Av l - A.e 0) = 0 :=
    fun k l h ↦ ortho_partialSum A.on hst k l h
  -- for even k, Aₖ is orthogonal to every bₘ
  have hAperp : ∀ k, Even k → Av k ∈ B.perp (Submodule.span D (Set.range bv)) := fun k hk ↦
    (mem_perp_seq).2 fun m ↦ (B.orth_symm).1
      (hort k (2 * m + 1) fun h ↦ (Nat.not_even_iff_odd.2 ⟨m, h⟩) hk)
  -- split (1 − α²)⁻¹e₀ = p + q with p ∈ closure b, q ⊥ b
  obtain ⟨p, hp, q, hq, hpq⟩ :=
    split A.om (Submodule.span D (Set.range bv)) ((1 - α ^ 2)⁻¹ • A.e 0)
  have hqe : q = (1 - α ^ 2)⁻¹ • A.e 0 - p := eq_sub_of_add_eq' hpq.symm
  -- identities for ⟨q, xₖ⟩
  have Q0 : B q (partialSum A.e α 0) = B q (A.e 0) := rfl
  have Qrec : ∀ k, B q (partialSum A.e α (k + 1)) =
      B q (partialSum A.e α k) + B q (A.e (k + 1)) * α ^ (k + 1) := fun k ↦ by
    change B q (partialSum A.e α k + α ^ (k + 1) • A.e (k + 1)) = _
    rw [B.add_right, B.smul_right, hst]
  have hBe0 : ∀ m, B (A.e 0) (partialSum A.e α m) = 1 := fun m ↦ by
    rw [B.herm', partialSum_coef A.on, ite_eq_left (Nat.zero_le m), pow_zero, star_one]
  have hqA : ∀ k, B q (Av k) =
      B q (partialSum A.e α (k + 1)) - B q (partialSum A.e α k) * α ^ 2 := fun k ↦ by
      change B q (partialSum A.e α (k + 1) - α ^ 2 • partialSum A.e α k) = _
      rw [B.sub_right', B.smul_right, hst]
  -- even k: ⟨q, Aₖ⟩ = 1, since ⟨p, Aₖ⟩ = 0 and ⟨e₀, Aₖ⟩ = 1 − α²
  have hDe : ∀ k, Even k →
      B q (partialSum A.e α (k + 1)) - B q (partialSum A.e α k) * α ^ 2 = 1 := by
    intro k hk
    have hpA : B p (Av k) = 0 := (B.orth_symm).1 ((B.mem_perp).1 hp _ (hAperp k hk))
    have he0 : B (A.e 0) (Av k) = 1 - α ^ 2 := by
      change B (A.e 0) (partialSum A.e α (k + 1) - α ^ 2 • partialSum A.e α k) = _
      rw [B.sub_right', B.smul_right, hBe0, hBe0, hst, one_mul]
    rw [← hqA k, hqe, B.sub_left, B.smul_left, hpA, he0, sub_zero, inv_mul_cancel₀ hc2]
  -- odd k: ⟨q, Aₖ⟩ = ⟨q, e₀⟩, since q ⊥ bₘ
  have hDo : ∀ k, Odd k →
      B q (partialSum A.e α (k + 1)) - B q (partialSum A.e α k) * α ^ 2 = B q (A.e 0) := by
    rintro k ⟨m, rfl⟩
    have h' := (B.orth_symm).1 ((mem_perp_seq).1 hq m)
    change B q (Av (2 * m + 1) - A.e 0) = 0 at h'
    rwa [B.sub_right', sub_eq_zero, hqA] at h'
  -- the recursion (Prestel (3.9)–(3.11)); only additive, so `abel` suffices
  have R : ∀ k, B q (A.e (k + 1)) * α ^ (k + 1) - B q (A.e k) * α ^ (k + 2) =
      (-1) ^ k * (1 - B q (A.e 0)) := by
    intro k
    cases k with
    | zero =>
      have d := hDe 0 ⟨0, rfl⟩
      have r := Qrec 0
      rw [Q0] at d r
      rw [pow_zero, one_mul]
      linear_combination (norm := abel) d - r
    | succ k =>
      have r1 := Qrec (k + 1)
      -- Qrec k, multiplied by α² on the right
      have r0 : B q (partialSum A.e α (k + 1)) * α ^ 2 =
          B q (partialSum A.e α k) * α ^ 2 + B q (A.e (k + 1)) * α ^ (k + 1 + 2) := by
        rw [Qrec k, add_mul, mul_assoc, ← pow_add]
      rcases Nat.even_or_odd k with hk | hk
      · have d0 := hDe k hk
        have d1 := hDo (k + 1) hk.add_one
        rw [hk.add_one.neg_one_pow, neg_one_mul]
        linear_combination (norm := abel) d1 - d0 - r1 + r0
      · have d0 := hDo k hk
        have d1 := hDe (k + 1) hk.add_one
        rw [hk.add_one.neg_one_pow, one_mul]
        linear_combination (norm := abel) d1 - d0 - r1 + r0
  by_cases hg0 : B q (A.e 0) = 1
  · -- ε₀ = 0: q = Σ αⁿeₙ
    left
    refine ⟨q, fun n ↦ ?_⟩
    induction n with
    | zero => rw [hg0, pow_zero]
    | succ n ih =>
      have r := R n
      rw [hg0, sub_self, mul_zero, ih, sub_eq_zero, ← pow_add,
        show n + (n + 2) = (n + 1) + (n + 1) by omega, pow_add α (n + 1) (n + 1)] at r
      exact mul_right_cancel₀ (pow_ne_zero (n + 1) h0) r
  · -- ε₀ ≠ 0: first a vector with coefficients (−α⁻¹)ⁿ
    right
    obtain ⟨s, hs0, hs, -⟩ := A.seq_shift q
    have hne : 1 - B q (A.e 0) ≠ 0 := sub_ne_zero.2 (Ne.symm hg0)
    have hβα : -α⁻¹ * α = -1 := by rw [neg_mul, inv_mul_cancel₀ h0]
    -- centrality is needed here: α·γₖ = γₖ·α
    have T : ∀ k, B q (A.e (k + 1)) - α * B q (A.e k) =
        -(1 - B q (A.e 0)) * (-α⁻¹) ^ (k + 1) := fun k ↦ by
      apply mul_right_cancel₀ (pow_ne_zero (k + 1) h0)
      have hp : (-α⁻¹) ^ (k + 1) * α ^ (k + 1) = (-1) ^ (k + 1) := by
        rw [← ((Commute.refl α).inv_left₀.neg_left).mul_pow, hβα]
      rw [sub_mul, ← (hc (B q (A.e k))).eq, mul_assoc (B q (A.e k)), ← pow_succ',
        show k + 1 + 1 = k + 2 from rfl, R k, mul_assoc, hp, pow_succ, mul_neg_one, mul_neg,
        neg_mul, neg_neg]
      exact ((Commute.neg_one_left _).pow_left k).eq
    have hz : ∀ n, B (A.e 0 - (1 - B q (A.e 0))⁻¹ • ((q - B q (A.e 0) • A.e 0) - α • s))
        (A.e n) = (-α⁻¹) ^ n := by
      intro n
      rw [B.sub_left, B.smul_left, B.sub_left, B.sub_left, B.smul_left, B.smul_left]
      cases n with
      | zero => rw [A.on.1, hs0]; simp
      | succ n =>
        rw [A.on.2 0 (n + 1) (by omega), hs n, mul_zero, sub_zero, zero_sub, T n, neg_mul,
          mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    -- sign change: (−α⁻¹)ⁿ(−1)ⁿ = α⁻ⁿ
    obtain ⟨z', hz'⟩ := A.sign_alt hz
    refine ⟨z', fun n ↦ ?_⟩
    rw [hz', ← ((Commute.neg_one_right _).neg_left).mul_pow, neg_mul_neg, mul_one]

/-- **The length of Σ βⁿeₙ** (end of Lemma 3.8) is (1 − β²)⁻¹, for symmetric central β.
Indeed a = e₀ + β·s with s the shifted a and ⟨s, s⟩ = ⟨a, a⟩, so
⟨a, a⟩ = 1 + β⟨a, a⟩β = 1 + β²⟨a, a⟩. -/
theorem length_geometric {a : E} {β : D} (hβ : star β = β) (hc : ∀ x : D, Commute x β)
    (ha : ∀ n, B a (A.e n) = β ^ n) : B a a = (1 - β ^ 2)⁻¹ := by
  obtain ⟨s, hs0, hs, hss⟩ := A.seq_shift a
  have he : a = A.e 0 + β • s := by
    rw [← sub_eq_iff_eq_add']
    refine fourier_unique A.om (A.mem _) (A.mem _) fun n ↦ ?_
    cases n with
    | zero => rw [B.sub_left, ha, A.on.1, B.smul_left, hs0, pow_zero, sub_self, mul_zero]
    | succ n =>
      rw [B.sub_left, ha, A.on.2 0 (n + 1) (by omega), sub_zero, B.smul_left, hs, ha,
        pow_succ']
  have hB0s : B (A.e 0) s = 0 := (B.orth_symm).1 hs0
  have hL : B a a = 1 + β ^ 2 * B a a := by
    conv_lhs => rw [he]
    simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, A.on.1, hs0, hB0s, hss, hβ,
      mul_zero, zero_mul, add_zero, zero_add]
    rw [(hc (B a a)).eq, ← mul_assoc, sq]
  exact eq_inv_of_mul_eq_one_right (by rw [sub_mul, one_mul, sub_eq_iff_eq_add]; exact hL)

include A in
/-- **Lemma 3.8, lengths**: (1 − α²)⁻¹ ∈ P or (1 − α⁻²)⁻¹ ∈ P. -/
theorem lemma38_length {α : D} (hα : star α = α) (hc : ∀ x : D, Commute x α) (h0 : α ≠ 0)
    (h1 : α ≠ 1) (hm1 : α ≠ -1) :
    (1 - α ^ 2)⁻¹ ∈ B.Lengths ∨ (1 - α⁻¹ ^ 2)⁻¹ ∈ B.Lengths := by
  rcases A.lemma38 hα hc h0 h1 hm1 with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact Or.inl ⟨a, A.length_geometric hα hc ha⟩
  · exact Or.inr
      ⟨a, A.length_geometric (by rw [star_inv₀, hα]) (fun x ↦ (hc x).inv_right₀) ha⟩

include A in
/-- **Prestel, after Lemma 3.8**: for symmetric central α, 1 − α² ∈ P or α² − 1 ∈ P.
Multiply (1 − α²)⁻¹ by γ = 1 − α², or (1 − α⁻²)⁻¹ by γ = (α² − 1)α⁻¹ ((3.7)(ii)). -/
theorem sq_linear {α : D} (hα : star α = α) (hc : ∀ x : D, Commute x α) :
    1 - α ^ 2 ∈ B.Lengths ∨ α ^ 2 - 1 ∈ B.Lengths := by
  have hzero : (0 : D) ∈ B.Lengths := ⟨0, B.zero_left 0⟩
  by_cases h0 : α = 0
  · left; rw [h0, zero_pow two_ne_zero, sub_zero]; exact A.one_length
  by_cases h1 : α = 1
  · left; rw [h1, one_pow, sub_self]; exact hzero
  by_cases hm1 : α = -1
  · left; rw [hm1, neg_one_sq, sub_self]; exact hzero
  have hc2 := one_sub_sq h1 hm1
  rcases A.lemma38_length hα hc h0 h1 hm1 with h | h
  · left
    have hs : star (1 - α ^ 2) = 1 - α ^ 2 := by rw [star_sub, star_one, star_pow, hα]
    have := length_smul h (1 - α ^ 2)
    rwa [hs, mul_inv_cancel₀ hc2, one_mul] at this
  · right
    have hs : star ((α ^ 2 - 1) * α⁻¹) = (α ^ 2 - 1) * α⁻¹ := by
      rw [star_mul, star_inv₀, star_sub, star_one, star_pow, hα, (hc _).inv_right₀.eq]
    have := length_smul h ((α ^ 2 - 1) * α⁻¹)
    rw [hs] at this
    -- compute in the center
    obtain ⟨a, rfl⟩ := central_lift hc
    have a0 : a ≠ 0 := fun h ↦ h0 (by rw [h]; rfl)
    have a1 : a ^ 2 - 1 ≠ 0 := fun h ↦ hc2 (by
      have := congrArg (fun z : Subring.center D ↦ (z : D)) h
      push_cast at this
      rw [← neg_sub, this, neg_zero])
    have e : (a ^ 2 - 1) * a⁻¹ * (1 - a⁻¹ ^ 2)⁻¹ * ((a ^ 2 - 1) * a⁻¹) = a ^ 2 - 1 := by
      field_simp
    have e' := congrArg (fun z : Subring.center D ↦ (z : D)) e
    push_cast [Subring.center.coe_inv] at e'
    rwa [e'] at this

include A in
/-- **The lengths order the scalars linearly** (Prestel, end of §3): for symmetric central
β, β ∈ P or −β ∈ P. Take α = 2/(β + 1) − 1; then 1 − α² = 4β/(β + 1)², and multiplying
by γ = (β + 1)/2 gives β (or −β). -/
theorem linear {β : D} (hβ : star β = β) (hc : ∀ x : D, Commute x β) :
    β ∈ B.Lengths ∨ -β ∈ B.Lengths := by
  by_cases hb : β + 1 = 0
  · right
    rw [show -β = 1 from (eq_neg_of_add_eq_zero_left hb ▸ neg_neg (1 : D))]
    exact A.one_length
  have h2 : (2 : D) ≠ 0 := two_ne A.om A.on
  have hs2 : star (2 : D) = 2 := by rw [show (2 : D) = 1 + 1 by norm_num, star_add, star_one]
  -- α and γ are central, being built from β and 2
  have hc2 : ∀ x : D, Commute x 2 := fun x ↦ Commute.ofNat_right x 2
  have hcα : ∀ x : D, Commute x (2 * (β + 1)⁻¹ - 1) := fun x ↦
    ((hc2 x).mul_right ((hc x).add_right (Commute.one_right x)).inv_right₀).sub_right
      (Commute.one_right x)
  have hα : star (2 * (β + 1)⁻¹ - 1) = 2 * (β + 1)⁻¹ - 1 := by
    rw [star_sub, star_mul, star_inv₀, star_add, star_one, hβ, hs2, (hc2 _).eq]
  have hγ : star ((β + 1) * 2⁻¹) = (β + 1) * 2⁻¹ := by
    rw [star_mul, star_inv₀, star_add, star_one, hβ, hs2, (hc2 _).inv_right₀.eq]
  -- the computation, in the center
  obtain ⟨b, rfl⟩ := central_lift hc
  have hb' : b + 1 ≠ 0 := fun h ↦
    hb (by simpa using congrArg (fun z : Subring.center D ↦ (z : D)) h)
  have h2c : ((2 : Subring.center D) : D) = 2 := map_ofNat (Subring.center D).subtype 2
  have h2' : (2 : Subring.center D) ≠ 0 := fun h ↦ h2 (by rw [← h2c, h]; rfl)
  have keyZ : (b + 1) * 2⁻¹ * (1 - (2 * (b + 1)⁻¹ - 1) ^ 2) * ((b + 1) * 2⁻¹) = b := by
    field_simp
    ring
  have key := congrArg (fun z : Subring.center D ↦ (z : D)) keyZ
  push_cast [Subring.center.coe_inv] at key
  rw [h2c] at key
  rcases A.sq_linear hα hcα with h | h
  · left
    have := length_smul h ((b + 1) * 2⁻¹)
    rwa [hγ, key] at this
  · right
    have := length_smul h ((b + 1) * 2⁻¹)
    rw [hγ] at this
    have key' :
        ((b : D) + 1) * 2⁻¹ * ((2 * ((b : D) + 1)⁻¹ - 1) ^ 2 - 1) * ((b + 1) * 2⁻¹) = -b := by
      rw [← neg_sub (1 : D) ((2 * ((b : D) + 1)⁻¹ - 1) ^ 2), mul_neg, neg_mul, key]
    rwa [key'] at this

end Prestel33

end HForm

end KreinLattice
