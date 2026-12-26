import KreinLattice.Soler.CentralField
import KreinLattice.Soler.Lemma6

/-!
# Solèr's theorem: a shorter route to "symmetric scalars are central"

An alternative proof of `Prestel33.symCentral` (Solèr's Lemma 6), with fewer steps than the
route through Solèr's Lemmas 4–6 in this folder. The first part, up to the mutually orthogonal
copies of E and "no vector has all coefficients equal" (`cor36a`, `no_one`, `no_Lseq`,
`both_opposite`), is shared.

1. `one_add_sq_ne`: 1 + α² ≠ 0 for symmetric α, because α² = α·1·α* is a length and −1 is not.
2. `rec_solution`: the recursion for the coefficients γₖ = ⟨q, eₖ⟩ of `core4` is solved
   explicitly: γₖ = μαᵏ + (−1)ᵏνα⁻ᵏ with ν = (γ₀ − 1)(1 + α²)⁻¹ and μ = γ₀ − ν. No commutation
   of μ and ν with α is needed. This replaces Solèr's scalar ξ.
3. `not_both_terms`: μ and ν are not both nonzero. `geometric`: hence Σ αⁿeₙ or Σ α⁻ⁿeₙ
   exists, with its length, for every symmetric α ∉ {0, 1, −1}.
4. `linear_all`: the lengths order **all** symmetric scalars linearly, not only the central
   ones. No extension to a semi-ordering (Zorn's lemma) is needed.
5. `archimedean_all`: every symmetric scalar lies below a natural number.
6. `Sym A`: the symmetric scalars as an archimedean ordered additive group, with Hölder's
   embedding φ (`symR`) into ℝ. `symR_conj`: φ(uγu*) = φ(uu*)φ(γ), since a monotone additive
   map is a multiple of φ.
7. `symCentral_short`: for uu* = 1 this gives uγu* = γ. So γ commutes with all unitary
   scalars, hence with all skew ones (`cayley`), hence with all scalars (`central_of_skew`).

After this `field_central` identifies D with ℝ, ℂ or ℍ (`field_short`).
-/

namespace KreinLattice

namespace HForm

open scoped Quaternion

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable {B : HForm D E}

namespace Prestel33

variable (A : Prestel33 B)

/-! ### The geometric series -/

include A in
/-- 1 + α² ≠ 0 for symmetric α: α² is a length, and −1 is not. -/
theorem one_add_sq_ne {α : D} (hα : star α = α) : 1 + α ^ 2 ≠ 0 := fun h ↦
  A.neg_one (by rw [← eq_neg_of_add_eq_zero_right h]; exact A.sq_length hα)

omit [StarRing D] in
/-- **The recursion solved.** If γₖ₊₁αᵏ⁺¹ − γₖαᵏ⁺² = (−1)ᵏ(1 − γ₀), then
γₖ = μαᵏ + (−1)ᵏνα⁻ᵏ, where ν(1 + α²) = γ₀ − 1 and μ = γ₀ − ν. By induction on k; the powers
of α only stand on the right. -/
theorem rec_solution {α ν : D} {γ : ℕ → D} (h0 : α ≠ 0)
    (R : ∀ k, γ (k + 1) * α ^ (k + 1) - γ k * α ^ (k + 2) = (-1) ^ k * (1 - γ 0))
    (hν : ν * (1 + α ^ 2) = γ 0 - 1) :
    ∀ k, γ k = (γ 0 - ν) * α ^ k + (-1) ^ k * ν * α⁻¹ ^ k := by
  have hba : ∀ m, α⁻¹ ^ m * α ^ m = 1 := fun m ↦ by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero m h0)]
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    apply mul_right_cancel₀ (pow_ne_zero (k + 1) h0)
    have r : γ (k + 1) * α ^ (k + 1) = γ k * α ^ (k + 2) + (-1) ^ k * (1 - γ 0) := by
      rw [← R k]; abel
    have e1 : α⁻¹ ^ k * α ^ (k + 2) = α ^ 2 := by rw [pow_add, ← mul_assoc, hba, one_mul]
    have e2 : (1 : D) - γ 0 = -(ν * (1 + α ^ 2)) := by rw [hν]; abel
    rw [r, ih, add_mul, mul_assoc _ (α⁻¹ ^ k), e1, add_mul, mul_assoc _ (α⁻¹ ^ (k + 1)), hba,
      mul_assoc _ (α ^ k), mul_assoc _ (α ^ (k + 1)), ← pow_add, ← pow_add,
      show k + (k + 2) = k + 1 + (k + 1) by omega, e2, pow_succ (-1 : D) k]
    noncomm_ring

/-- **The two terms do not both occur.** For symmetric α ≠ 0 there is no vector with
coefficients αⁿ + (−1)ⁿνα⁻ⁿ with ν ≠ 0. Split it along zₙ = Σ_{i≤2n+1} (−1)ⁱα⁻ⁱeᵢ, which is
orthogonal to all x₂ₘ₊₁ = Σ_{i≤2m+1} αⁱeᵢ. The parts are Σ αⁿeₙ and Σ (−1)ⁿνα⁻ⁿeₙ, and that
contradicts `both_opposite`. -/
theorem not_both_terms {α ν : D} (hα : star α = α) (h0 : α ≠ 0) (hν0 : ν ≠ 0) {v : E}
    (hv : ∀ n, B v (A.e n) = α ^ n + (-1) ^ n * ν * α⁻¹ ^ n) : False := by
  have h2 := A.one_add_sq_ne hα
  have hab : ∀ m, α ^ m * α⁻¹ ^ m = 1 := fun m ↦ by
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero m h0)]
  have hba : ∀ m, α⁻¹ ^ m * α ^ m = 1 := fun m ↦ by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero m h0)]
  have hsc : ∀ (m : ℕ) (x : D), (-1 : D) ^ m * x = x * (-1) ^ m := fun m x ↦
    ((Commute.neg_one_left x).pow_left m).eq
  -- the sequences zₙ and xₘ
  obtain ⟨w, hwd⟩ : ∃ w : ℕ → D, ∀ i, w i = (-1) ^ i * α⁻¹ ^ i := ⟨_, fun _ ↦ rfl⟩
  have hws : ∀ i, star (w i) = w i := fun i ↦ by
    rw [hwd, star_mul, star_pow, star_pow, star_inv₀, hα, star_neg, star_one, ← hsc]
  have hst : ∀ i, star (α ^ i) = α ^ i := fun i ↦ by rw [star_pow, hα]
  set z : ℕ → E := fun n ↦ seqSum A.e w (2 * n + 1) with hzd
  set x : ℕ → E := fun m ↦ seqSum A.e (fun i ↦ α ^ i) m with hxd
  have hzx : ∀ n m, B (z n) (x (2 * m + 1)) = 0 := by
    intro n m
    rw [hxd, hzd, right_seqSum, ← psum_alt_cap n m]
    refine psum_ext fun i _ ↦ ?_
    rw [seqSum_coef A.on, hst]
    by_cases hi : i ≤ 2 * n + 1
    · rw [ite_eq_left hi, ite_eq_left hi, hwd, mul_assoc, hba, mul_one]
    · rw [ite_eq_right hi, ite_eq_right hi, zero_mul]
  have hxF : ∀ m, x (2 * m + 1) ∈ B.perp (Submodule.span D (Set.range z)) := fun m ↦
    (mem_perp_seq).2 fun n ↦ hzx n m
  -- split v = a + b
  obtain ⟨a, ha, b, hb, hvab⟩ := split A.om (Submodule.span D (Set.range z)) v
  have hI : ∀ n, B b (z n) = 0 := fun n ↦ (B.orth_symm).1 ((mem_perp_seq).1 hb n)
  have hII : ∀ m, B a (x (2 * m + 1)) = 0 := fun m ↦
    (B.orth_symm).1 ((B.mem_perp).1 ha _ (hxF m))
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → D, ∀ i, δ i = B b (A.e i) - α ^ i := ⟨_, fun _ ↦ rfl⟩
  have hbc : ∀ i, B b (A.e i) = δ i + α ^ i := fun i ↦ by rw [hδ]; abel
  have hac : ∀ i, B a (A.e i) = (-1) ^ i * ν * α⁻¹ ^ i - δ i := fun i ↦ by
    have := hv i
    rw [hvab, B.add_left, hbc] at this
    linear_combination (norm := abel) this
  -- the two conditions as partial sums
  have P : ∀ n, psum (fun i ↦ δ i * w i) (2 * n + 1) = 0 := by
    intro n
    have h := hI n
    rw [hzd, right_seqSum] at h
    rw [psum_ext (h := fun i ↦ (-1) ^ i * 1 + δ i * w i) (fun i _ ↦ by
      rw [hbc, hws, add_mul, add_comm]
      congr 1
      rw [hwd, ← mul_assoc, ← hsc i (α ^ i), mul_assoc, hab])] at h
    rwa [psum_add, psum_alt, zero_add] at h
  have Q : ∀ m, psum (fun i ↦ -(δ i * α ^ i)) (2 * m + 1) = 0 := by
    intro m
    have h := hII m
    rw [hxd, right_seqSum] at h
    rw [psum_ext (h := fun i ↦ (-1) ^ i * ν + -(δ i * α ^ i)) (fun i _ ↦ by
      rw [hac, hst, sub_mul, mul_assoc, hba, mul_one, sub_eq_add_neg])] at h
    rwa [psum_add, psum_alt, zero_add] at h
  -- all δᵢ vanish, pair by pair
  have pair : ∀ n, (∀ i < 2 * n, δ i = 0) → δ (2 * n) = 0 ∧ δ (2 * n + 1) = 0 := by
    intro n hlow
    have e1 := P n
    rw [psum_pair fun i hi ↦ by rw [hlow i hi, zero_mul]] at e1
    have e2 := Q n
    rw [psum_pair fun i hi ↦ by rw [hlow i hi, zero_mul, neg_zero]] at e2
    rw [hwd, hwd, (even_two_mul n).neg_one_pow, (even_two_mul n).add_one.neg_one_pow, one_mul,
      neg_one_mul, mul_neg, ← sub_eq_add_neg] at e1
    -- from e1: δ₂ₙ₊₁ = δ₂ₙα
    have e1' := congrArg (· * α ^ (2 * n + 1)) e1
    simp only [sub_mul, zero_mul] at e1'
    rw [mul_assoc (δ (2 * n + 1)), hba, mul_one, mul_assoc (δ (2 * n)), pow_succ α (2 * n),
      ← mul_assoc (α⁻¹ ^ (2 * n)), hba, one_mul, sub_eq_zero] at e1'
    -- substitute in e2: δ₂ₙα²ⁿ(1 + α²) = 0
    rw [← e1', ← neg_add, neg_eq_zero, mul_assoc, ← pow_succ', ← mul_add,
      show 2 * n + 1 + 1 = 2 * n + 2 from rfl, pow_add α (2 * n) 2, ← mul_one_add (α ^ (2 * n))]
      at e2
    have hd0 : δ (2 * n) = 0 :=
      (mul_eq_zero.1 e2).resolve_right (mul_ne_zero (pow_ne_zero _ h0) h2)
    exact ⟨hd0, by rw [← e1', hd0, zero_mul]⟩
  have all : ∀ n, ∀ i < 2 * n, δ i = 0 := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      obtain ⟨p0, p1⟩ := pair n ih
      rcases (show i < 2 * n ∨ i = 2 * n ∨ i = 2 * n + 1 by omega) with h | rfl | rfl
      · exact ih i h
      · exact p0
      · exact p1
  have hδ0 : ∀ i, δ i = 0 := fun i ↦ all (i + 1) i (by omega)
  -- b = Σ αⁿeₙ
  have hbα : ∀ i, B b (A.e i) = α ^ i := fun i ↦ by rw [hbc, hδ0, zero_add]
  -- ν⁻¹a = Σ (−1)ⁿα⁻ⁿeₙ, and a sign change gives Σ α⁻ⁿeₙ
  have ha' : ∀ i, B (ν⁻¹ • a) (A.e i) = (-1) ^ i * α⁻¹ ^ i := fun i ↦ by
    rw [B.smul_left, hac, hδ0, sub_zero, hsc i ν, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ hν0, one_mul]
  obtain ⟨w', hw'⟩ := A.sign_alt ha'
  refine A.both_opposite hα h0 hbα (w := w') fun i ↦ ?_
  rw [hw', hsc i (α⁻¹ ^ i), mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    mul_one]

/-- **Sign change, with length.** If Σ cₙeₙ exists, so does Σ cₙ(−1)ⁿeₙ, with the same
length. -/
theorem sign_alt_length {z : E} {c : ℕ → D} (hz : ∀ n, B z (A.e n) = c n) :
    ∃ z' : E, (∀ n, B z' (A.e n) = c n * (-1) ^ n) ∧ B z' z' = B z z := by
  have hs : ∀ n : ℕ, star ((-1 : D) ^ n) = (-1) ^ n := fun n ↦ by
    rw [star_pow, star_neg, star_one]
  have hq : ∀ n : ℕ, (-1 : D) ^ n * (-1) ^ n = 1 := fun n ↦ by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hg : B.OrthonormalSeq fun n ↦ (-1 : D) ^ n • A.e n := by
    refine ⟨fun n ↦ ?_, fun i j h ↦ ?_⟩
    · rw [B.smul_left, B.smul_right, A.on.1, one_mul, hs, hq]
    · rw [B.smul_left, B.smul_right, A.on.2 i j h, zero_mul, mul_zero]
  obtain ⟨Φ, hΦ, hΦe, -⟩ := A.iso_lin hg
  refine ⟨Φ z, fun n ↦ ?_, hΦ z z⟩
  have h := hΦ z (A.e n)
  rw [hΦe, B.smul_right, hs, hz] at h
  rw [← h, mul_assoc, hq, mul_one]

/-- **The geometric series**, for every symmetric α ∉ {0, 1, −1}, central or not: Σ αⁿeₙ
exists with length (1 − α²)⁻¹, or Σ α⁻ⁿeₙ exists with length (1 − α⁻²)⁻¹. -/
theorem geometric {α : D} (hα : star α = α) (h0 : α ≠ 0) (h1 : α ≠ 1) (hm1 : α ≠ -1) :
    (∃ a : E, (∀ n, B a (A.e n) = α ^ n) ∧ B a a = (1 - α ^ 2)⁻¹) ∨
      ∃ a : E, (∀ n, B a (A.e n) = α⁻¹ ^ n) ∧ B a a = (1 - α⁻¹ ^ 2)⁻¹ := by
  obtain ⟨q, hqq, R⟩ := A.core4 hα h1 hm1
  have h2 := A.one_add_sq_ne hα
  obtain ⟨ν, hνd⟩ : ∃ ν : D, ν = (B q (A.e 0) - 1) * (1 + α ^ 2)⁻¹ := ⟨_, rfl⟩
  have hν : ν * (1 + α ^ 2) = B q (A.e 0) - 1 := by
    rw [hνd, mul_assoc, inv_mul_cancel₀ h2, mul_one]
  have sol := rec_solution (γ := fun k ↦ B q (A.e k)) h0 R hν
  by_cases hg0 : B q (A.e 0) = 1
  · -- γ₀ = 1: then ν = 0 and μ = 1
    left
    have hν0 : ν = 0 := by rw [hνd, hg0, sub_self, zero_mul]
    refine ⟨q, fun n ↦ ?_, by rw [hqq, hg0, one_mul]⟩
    rw [sol n, hν0, hg0]
    simp
  right
  have hν0 : ν ≠ 0 := by
    rw [hνd]; exact mul_ne_zero (sub_ne_zero.2 hg0) (inv_ne_zero h2)
  -- μ = 0, since otherwise μ⁻¹q has both terms
  have hμ : B q (A.e 0) - ν = 0 := by
    by_contra hμ
    refine A.not_both_terms hα h0 (mul_ne_zero (inv_ne_zero hμ) hν0)
      (v := (B q (A.e 0) - ν)⁻¹ • q) fun n ↦ ?_
    have hs : (B q (A.e 0) - ν)⁻¹ * (-1 : D) ^ n = (-1) ^ n * (B q (A.e 0) - ν)⁻¹ :=
      ((Commute.neg_one_left _).pow_left n).eq.symm
    rw [B.smul_left, sol n, mul_add, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul,
      ← mul_assoc, ← mul_assoc, hs, mul_assoc ((-1 : D) ^ n)]
  have hγ : B q (A.e 0) = ν := sub_eq_zero.1 hμ
  -- so ν = −α⁻²
  have hνα : ν * α ^ 2 = -1 := by
    rw [hγ, mul_add, mul_one] at hν
    linear_combination (norm := abel) hν
  -- ν⁻¹q has coefficients (−1)ⁿα⁻ⁿ
  have hz : ∀ n, B (ν⁻¹ • q) (A.e n) = α⁻¹ ^ n * (-1) ^ n := fun n ↦ by
    rw [B.smul_left, sol n, hμ, zero_mul, zero_add, ((Commute.neg_one_left ν).pow_left n).eq,
      mul_assoc, ← mul_assoc, inv_mul_cancel₀ hν0, one_mul,
      ((Commute.neg_one_left (α⁻¹ ^ n)).pow_left n).eq]
  obtain ⟨z', hz', hl⟩ := A.sign_alt_length hz
  refine ⟨z', fun n ↦ ?_, ?_⟩
  · rw [hz', mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  · -- the length
    have hν' : ν⁻¹ = -α ^ 2 := by
      apply inv_eq_of_mul_eq_one_right
      rw [mul_neg, hνα, neg_neg]
    have hc2 := one_sub_sq h1 hm1
    rw [hl, B.smul_left, B.smul_right, hqq, hγ, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ hν0, one_mul, hν', star_neg, star_pow, hα]
    apply eq_inv_of_mul_eq_one_left
    have hp : α ^ 2 * α⁻¹ ^ 2 = 1 := by rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 h0)]
    rw [mul_assoc, neg_mul, mul_sub, hp, mul_one, neg_sub, inv_mul_cancel₀ hc2]

/-! ### The ordering of all symmetric scalars -/

include A in
/-- **The lengths order all symmetric scalars linearly**: β ∈ P or −β ∈ P. Take
α = (1 − β)/(1 + β); then (1 − α²)⁻¹ = (1 + β)²/4β and (1 − α⁻²)⁻¹ = −(1 − β)²/4β. We compute
in the commutative field `bicomm β`. -/
theorem linear_all {β : D} (hβ : star β = β) : β ∈ B.Lengths ∨ -β ∈ B.Lengths := by
  by_cases hb0 : β = 0
  · left; rw [hb0]; exact zero_length
  by_cases hb1 : β = 1
  · left; rw [hb1]; exact A.one_length
  by_cases hbm : β = -1
  · right; rw [hbm, neg_neg]; exact A.one_length
  have hQ := A.quadModule β
  have h2 : (2 : bicomm β) ≠ 0 := hQ.sq_two_ne
  set b : bicomm β := ⟨β, gamma_mem hβ⟩ with hbd
  have b0 : b ≠ 0 := fun h ↦ hb0 (congrArg Subtype.val h)
  have bp : 1 + b ≠ 0 := fun h ↦ hbm
    (congrArg Subtype.val (eq_neg_of_add_eq_zero_right h : b = -1))
  have bm : 1 - b ≠ 0 := fun h ↦ hb1 (congrArg Subtype.val (sub_eq_zero.1 h : 1 = b)).symm
  set a : bicomm β := (1 - b) * (1 + b)⁻¹ with had
  have a0 : a ≠ 0 := mul_ne_zero bm (inv_ne_zero bp)
  have a1 : a ≠ 1 := fun h ↦ by
    have e : a * (1 + b) = 1 - b := by rw [had, mul_assoc, inv_mul_cancel₀ bp, mul_one]
    rw [h] at e
    exact mul_ne_zero h2 b0 (by linear_combination e)
  have am : a ≠ -1 := fun h ↦ by
    have e : a * (1 + b) = 1 - b := by rw [had, mul_assoc, inv_mul_cancel₀ bp, mul_one]
    rw [h] at e
    exact h2 (by linear_combination -e)
  rcases A.geometric (α := (a : D)) (bicomm_star a) (fun h ↦ a0 (Subtype.ext h))
    (fun h ↦ a1 (Subtype.ext h)) (fun h ↦ am (Subtype.ext h)) with ⟨z, -, hz⟩ | ⟨z, -, hz⟩
  · left
    have hm : (1 - a ^ 2)⁻¹ ∈ lengthsIn B β := ⟨z, by rw [hz]; push_cast; rfl⟩
    have := hQ.sq_mul (2 * b * (1 + b)⁻¹) _ hm
    have e : 2 * b * (1 + b)⁻¹ * (2 * b * (1 + b)⁻¹) * (1 - a ^ 2)⁻¹ = b := by
      have : 1 - a ^ 2 = 2 * 2 * b * ((1 + b)⁻¹ * (1 + b)⁻¹) := by
        rw [had]; field_simp; ring
      rw [this]; field_simp
    rw [e] at this
    exact this
  · right
    have hm : (1 - a⁻¹ ^ 2)⁻¹ ∈ lengthsIn B β := ⟨z, by rw [hz]; push_cast; rfl⟩
    have := hQ.sq_mul (2 * b * (1 - b)⁻¹) _ hm
    have e : 2 * b * (1 - b)⁻¹ * (2 * b * (1 - b)⁻¹) * (1 - a⁻¹ ^ 2)⁻¹ = -b := by
      have : 1 - a⁻¹ ^ 2 = -(2 * 2 * b * ((1 - b)⁻¹ * (1 - b)⁻¹)) := by
        rw [had]; field_simp; ring
      rw [this]; field_simp
    rw [e] at this
    exact this

include A in
/-- **No infinitely large symmetric scalars.** If x > n for all n, put αₘ = 2ᵐ/x². Then
1 − αₘ² is positive, so it is a length, for every m; and that contradicts `no_small`. -/
theorem archimedean_all {x : D} (hx : star x = x) : ∃ n : ℕ, (n : D) - x ∈ B.Lengths := by
  by_contra hn
  push Not at hn
  have hQ := A.quadModule x
  have h2 : (2 : bicomm x) ≠ 0 := hQ.sq_two_ne
  set y : bicomm x := ⟨x, gamma_mem hx⟩ with hyd
  -- x − n is positive for all n
  have hy : ∀ n : ℕ, y - n ∈ lengthsIn B x := fun n ↦ by
    have := (A.linear_all (β := (n : D) - x)
      (by rw [star_sub, star_natCast, hx])).resolve_left (hn n)
    rwa [neg_sub] at this
  have nat_mul : ∀ (N : ℕ) (z : bicomm x), z ∈ lengthsIn B x →
      (N : bicomm x) * z ∈ lengthsIn B x := fun N z hz ↦ A.nat_mul_length hz N
  have hy0 : y ≠ 0 := fun h ↦ hQ.neg_one (by simpa [h] using hy 1)
  -- x² − N = (x − N)² + N((x − N) + (x − 1))
  have hsq : ∀ N : ℕ, y * y - N ∈ lengthsIn B x := fun N ↦ by
    have := hQ.add _ (hQ.sq_mul (y - N) _ hQ.one_mem) _
      (nat_mul N _ (hQ.add _ (hy N) _ (hy 1)))
    convert this using 1
    push_cast
    ring
  set u := y⁻¹ with hud
  have hu0 : u ≠ 0 := inv_ne_zero hy0
  have huy : u * u * (y * y) = 1 := by rw [hud]; field_simp
  -- 1 − αₘ² is positive
  have hL : ∀ m : ℕ, 1 - (2 ^ m * (u * u)) ^ 2 ∈ lengthsIn B x := fun m ↦ by
    set a : bicomm x := 2 ^ m * (u * u) with ha
    have haS : a ∈ lengthsIn B x := by
      have := nat_mul (2 ^ m) _ (hQ.sq_mul u _ hQ.one_mem)
      rw [mul_one] at this
      convert this using 1
      push_cast
      rfl
    have h1 : 1 - a ∈ lengthsIn B x := by
      have := hQ.sq_mul u _ (hsq (2 ^ m))
      convert this using 1
      rw [mul_sub, huy, ha]
      push_cast
      ring
    have h3 := hQ.add _ (hQ.sq_mul (1 - a) _ (hQ.add _ hQ.one_mem _ haS)) _
      (hQ.sq_mul (1 + a) _ h1)
    -- the sum is 2(1 − a²); multiply by 2 · (1/2)²
    have h4 := hQ.sq_mul 2⁻¹ _ (nat_mul 2 _ h3)
    convert h4 using 1
    push_cast
    field_simp
    ring
  refine A.no_small (U := ((u * u : bicomm x) : D))
    (α := fun m ↦ ((2 ^ m * (u * u) : bicomm x) : D))
    (fun h ↦ mul_ne_zero hu0 hu0 (Subtype.ext h)) (fun m ↦ bicomm_star _) (fun m ↦ ?_)
    (fun m ↦ ?_)
  · have h2D : (2 : D) ≠ 0 := two_ne A.om A.on
    have e2 : ((2 : bicomm x) : D) = 2 := map_ofNat (bicomm x).subtype 2
    push_cast
    rw [e2, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero m h2D), one_mul]
  · obtain ⟨h, hh⟩ := hL m
    exact ⟨h, by rw [hh]; push_cast; rfl⟩

/-! ### The symmetric scalars in ℝ -/

/-- **The symmetric scalars**, as an additive group. The ordering depends on the form, hence a
type synonym indexed by `A`. Products of symmetric scalars need not be symmetric. -/
def Sym (_A : Prestel33 B) : Type _ := selfAdjoint D

noncomputable instance : AddCommGroup (Sym A) := inferInstanceAs (AddCommGroup (selfAdjoint D))

instance : One (Sym A) := inferInstanceAs (One (selfAdjoint D))

variable {A}

/-- The scalar in D underlying an element of `Sym A`. -/
def val (x : Sym A) : D := (show selfAdjoint D from x).val

/-- Elements of `Sym A` are symmetric. -/
theorem val_star (x : Sym A) : star (val x) = val x := (show selfAdjoint D from x).property

/-- An element of `Sym A` is determined by its value. -/
theorem val_inj {x y : Sym A} (h : val x = val y) : x = y := Subtype.ext h

/-- `val` is additive. -/
theorem val_add (x y : Sym A) : val (x + y) = val x + val y := rfl

/-- `val 0 = 0`. -/
theorem val_zero : val (0 : Sym A) = 0 := rfl

/-- `val 1 = 1`. -/
theorem val_one : val (1 : Sym A) = 1 := rfl

/-- `val (n • x) = n * val x`. -/
theorem val_nsmul (n : ℕ) (x : Sym A) : val (n • x) = (n : D) * val x := by
  rw [← nsmul_eq_mul]; rfl

variable (A)

/-- **The ordering of the symmetric scalars**: x ≤ y ⇔ y − x ∈ P; linear by `linear_all`. -/
noncomputable instance : LinearOrder (Sym A) where
  le x y := val y - val x ∈ B.Lengths
  le_refl x := by rw [sub_self]; exact zero_length
  le_trans x y z hxy hyz := by
    have := A.length_add hyz hxy
    rwa [sub_add_sub_cancel] at this
  le_antisymm x y hxy hyx := val_inj ((sub_eq_zero.1
    (A.length_neg (p := val y - val x) hxy (by rw [neg_sub]; exact hyx))).symm)
  le_total x y := by
    rcases A.linear_all (β := val y - val x) (by rw [star_sub, val_star, val_star]) with h | h
    · exact Or.inl h
    · exact Or.inr (by rwa [neg_sub] at h)
  toDecidableLE := Classical.decRel _

variable {A} in
/-- x ≤ y means y − x ∈ P. -/
theorem sym_le_iff {x y : Sym A} : x ≤ y ↔ val y - val x ∈ B.Lengths := Iff.rfl

instance : IsOrderedAddMonoid (Sym A) where
  add_le_add_left a b h c := by
    rw [sym_le_iff, val_add, val_add, add_sub_add_right_eq_sub]
    exact h

instance : ZeroLEOneClass (Sym A) where
  zero_le_one := by
    rw [sym_le_iff, val_one, val_zero, sub_zero]
    exact A.one_length

instance : NeZero (1 : Sym A) :=
  ⟨fun h ↦ one_ne_zero (α := D) (by rw [← val_one (A := A), h, val_zero])⟩

/-- **The symmetric scalars are archimedean**: there are no infinitely large ones
(`archimedean_all`), and by inverting (`inv_below`) no infinitely small ones. -/
instance : Archimedean (Sym A) where
  arch x y hy := by
    have hP : val y ∈ B.Lengths := by
      have := (sym_le_iff).1 hy.le
      rwa [val_zero, sub_zero] at this
    have hne : val y ≠ 0 := fun h ↦ hy.ne' (val_inj (by rw [h, val_zero]))
    -- y ≥ 1/m
    obtain ⟨n, hn⟩ := A.archimedean_all (x := (val y)⁻¹) (by rw [star_inv₀, val_star])
    have h1 : ((n + 1 : ℕ) : D) - (val y)⁻¹ ∈ B.Lengths := by
      have := A.length_add hn A.one_length
      convert this using 1
      push_cast
      abel
    have hym := A.inv_below (inv_length hP) (inv_ne_zero hne) (Nat.succ_ne_zero n) h1
    rw [inv_inv] at hym
    obtain ⟨k, hk⟩ := A.archimedean_all (val_star x)
    refine ⟨k * (n + 1), ?_⟩
    rw [sym_le_iff, val_nsmul]
    have := A.length_add (A.nat_mul_length hym (k * (n + 1))) hk
    convert this using 1
    rw [mul_sub, Nat.cast_mul k, mul_assoc (k : D) ((n + 1 : ℕ) : D) ((n + 1 : ℕ) : D)⁻¹,
      mul_inv_cancel₀ (A.nat_ne_zero (D := D) (Nat.succ_ne_zero n)), mul_one]
    abel

/-- **The embedding φ of the symmetric scalars in ℝ** (Hölder's theorem): additive, monotone,
with φ(1) = 1. -/
noncomputable def symR : Sym A →+o ℝ := Archimedean.embedReal (Sym A)

/-- φ is injective. -/
theorem symR_inj : Function.Injective (symR A) := Archimedean.embedReal_injective _

/-- φ(1) = 1. -/
theorem symR_one : symR A 1 = 1 := Archimedean.embedReal_one

/-- φ reflects the order. -/
theorem symR_le_iff {x y : Sym A} : symR A x ≤ symR A y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ (symR A).monotone' h⟩
  by_contra h'
  rw [not_le] at h'
  exact h'.ne (symR_inj A (le_antisymm ((symR A).monotone' h'.le) h))

/-- **Monotone and additive implies linear.** If g : Sym A → ℝ is additive and monotone, then
g(y) = g(1)·φ(y). With k = ⌊N·φ(y)⌋ we have k ≤ N·y ≤ k + 1 for the ordering, so
k·g(1) ≤ N·g(y) ≤ (k + 1)·g(1), and |g(y) − g(1)φ(y)| ≤ g(1)/N for every N. -/
theorem linear_symR (g : Sym A →+ ℝ) (hg : Monotone g) (y : Sym A) :
    g y = g 1 * symR A y := by
  have hc : 0 ≤ g 1 := by rw [← map_zero g]; exact hg zero_le_one
  by_contra hne
  have hd : 0 < |g y - g 1 * symR A y| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨N, hN⟩ := exists_nat_gt (g 1 / |g y - g 1 * symR A y|)
  have h1 : ((⌊(N : ℝ) * symR A y⌋ : ℤ) : ℝ) ≤ N * symR A y := Int.floor_le _
  have h2 : (N : ℝ) * symR A y < ⌊(N : ℝ) * symR A y⌋ + 1 := Int.lt_floor_add_one _
  have r1 : ⌊(N : ℝ) * symR A y⌋ • (1 : Sym A) ≤ N • y := by
    rw [← symR_le_iff, map_zsmul, map_nsmul, symR_one]
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    exact h1
  have r2 : N • y ≤ (⌊(N : ℝ) * symR A y⌋ + 1) • (1 : Sym A) := by
    rw [← symR_le_iff, map_zsmul, map_nsmul, symR_one]
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one, Int.cast_add, Int.cast_one]
    exact h2.le
  have g1 := hg r1
  have g2 := hg r2
  rw [map_zsmul, map_nsmul] at g1 g2
  simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_add, Int.cast_one] at g1 g2
  have k1 := mul_le_mul_of_nonneg_left h1 hc
  have k2 := mul_le_mul_of_nonneg_left h2.le hc
  have u : |(N : ℝ) * (g y - g 1 * symR A y)| ≤ g 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [abs_mul, Nat.abs_cast] at u
  rw [div_lt_iff₀ hd] at hN
  linarith

/-- γ ↦ uγu*, as an additive map on the symmetric scalars. -/
noncomputable def conj (u : D) : Sym A →+ Sym A :=
  AddMonoidHom.mk' (fun γ ↦ (⟨u * val γ * star u, by
      rw [selfAdjoint.mem_iff, star_mul, star_mul, star_star, val_star, mul_assoc]⟩ :
      selfAdjoint D)) fun a b ↦ val_inj (by
    change u * (val a + val b) * star u = u * val a * star u + u * val b * star u
    rw [mul_add, add_mul])

/-- The value of `conj u γ` is uγu*. -/
theorem val_conj (u : D) (γ : Sym A) : val (conj A u γ) = u * val γ * star u := rfl

/-- **φ(uγu*) = φ(uu*)·φ(γ)** for every scalar u and every symmetric γ: the left side is
additive and monotone in γ, since uPu* ⊆ P. -/
theorem symR_conj (u : D) (γ : Sym A) :
    symR A (conj A u γ) = symR A (conj A u 1) * symR A γ := by
  let g : Sym A →+ ℝ := (symR A).toAddMonoidHom.comp (conj A u)
  have hg : Monotone g := fun a b hab ↦ (symR A).monotone' (by
    rw [sym_le_iff, val_conj, val_conj, ← sub_mul, ← mul_sub]
    exact length_smul ((sym_le_iff).1 hab) u)
  exact linear_symR A g hg γ

include A in
/-- **All symmetric scalars are central** (Solèr's Lemma 6), by the short route. For uu* = 1
`symR_conj` gives φ(uγu*) = φ(γ), so uγu* = γ and γ commutes with u. By the Cayley transform γ
commutes with all skew scalars, and so with all scalars. -/
theorem symCentral_short : SymCentral D := by
  intro c hc
  have h2 : (2 : D) ≠ 0 := two_ne A.om A.on
  refine central_of_skew h2 hc fun s hs ↦ cayley h2 (fun u hu ↦ ?_) hs
  let γ : Sym A := (⟨c, hc⟩ : selfAdjoint D)
  have h1 : conj A u 1 = 1 := val_inj (by rw [val_conj, val_one, mul_one, hu])
  have h := symR_conj A u γ
  rw [h1, symR_one, one_mul] at h
  have e : u * c * star u = c := congrArg val (symR_inj A h)
  have hu' : star u * u = 1 := by
    rw [← inv_eq_of_mul_eq_one_right hu, inv_mul_cancel₀ (left_ne_zero_of_mul_eq_one hu)]
  -- uc = uc(u*u) = cu
  change c * u = u * c
  calc c * u = u * c * star u * u := by rw [e]
    _ = u * c := by rw [mul_assoc, hu', mul_one]

include A in
/-- **D is ℝ, ℂ or ℍ**, by the short route: `symCentral_short` and `field_central`. -/
theorem field_short :
    (∃ φ : D ≃+* ℝ, ∀ c, φ (star c) = star (φ c)) ∨
    (∃ φ : D ≃+* ℂ, ∀ c, φ (star c) = star (φ c)) ∨
    (∃ φ : D ≃+* ℍ, ∀ c, φ (star c) = star (φ c)) :=
  haveI : Fact (SymCentral D) := ⟨A.symCentral_short⟩
  A.field_central

end Prestel33

end HForm

end KreinLattice
