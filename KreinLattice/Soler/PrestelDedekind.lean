import KreinLattice.Soler.PrestelReal
import KreinLattice.Soler.Lemma5

/-!
# Prestel, Lemma 4.2: F is all of ℝ

The embedding φ : F → ℝ of `KreinLattice.Soler.PrestelReal` is surjective, so F ≅ ℝ
(`isoR`).

Proof (Prestel's, with a small variation):
1. x = Σ 2⁻ⁿeₙ exists (`half_seq`) and has length 4/3.
2. For M ⊆ ℕ split x = y + z with y in the closure of the eₙ (n ∈ M) and z orthogonal to
   it (`part`); y has the coefficients 2⁻ⁿ on M, z on the complement.
3. Lower bound (`below`): for finite S with ⟨v, eₙ⟩ = cⁿ (n ∈ S), ⟨v, v⟩ ≥ Σ_S c²ⁿ, the
   difference being the length of v − Σ_S cⁿeₙ. Hence
   Σ_{n<N, n∈M} 4⁻ⁿ ≤ φ⟨y,y⟩ ≤ Σ_{n<N, n∈M} 4⁻ⁿ + (4/3)·4⁻ᴺ (`part_real`).
4. Write r ∈ ℝ in base 4 with digits dₙ = ⌊4ⁿ⁺¹r⌋ − 4⌊4ⁿr⌋ ∈ {0, 1, 2, 3}. With
   Mₖ = {n : dₙ ≥ k} (k = 1, 2, 3) the sum L of the three lengths ⟨yₖ, yₖ⟩ satisfies
   φ(L) = 4(r − ⌊r⌋) (`toR_surj`).

Prestel takes α = 3/4 and a single set M, which requires writing every number as a
greedy subsum Σ_{n∈M} (9/16)ⁿ. Taking α = 1/2 and three sets, explicit base-4 digits
suffice.

This holds over any division ring: the lengths ⟨y, y⟩ of step 3 are central because their
coefficients 2⁻ⁿ or 0 are (Solèr's Lemma 5, `length_central`), so they lie in F (`mkF`).
-/

namespace KreinLattice

namespace HForm

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable {B : HForm D E}

/-- B is additive in the first argument over finite sums. -/
theorem sum_left {ι : Type*} (s : Finset ι) (f : ι → E) (y : E) :
    B (∑ i ∈ s, f i) y = ∑ i ∈ s, B (f i) y := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty]; exact B.zero_left y
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, B.add_left, ih]

/-- B is additive in the second argument over finite sums. -/
theorem sum_right {ι : Type*} (s : Finset ι) (f : ι → E) (x : E) :
    B x (∑ i ∈ s, f i) = ∑ i ∈ s, B x (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty]; exact B.zero_right x
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, B.add_right, ih]

namespace Prestel33

variable (A : Prestel33 B)

/-! ### Steps 2 and 3: splitting and estimating -/

include A in
/-- **Lower bound (Bessel).** If ⟨v, eₙ⟩ = cⁿ for n in a finite S, then
⟨v, v⟩ − Σ_S cⁿcⁿ ∈ P: it is the length of v − u with u = Σ_S cⁿeₙ. -/
theorem below {c : D} (hc : star c = c) (S : Finset ℕ) {v : E}
    (hv : ∀ n ∈ S, B v (A.e n) = c ^ n) :
    B v v - ∑ n ∈ S, c ^ n * c ^ n ∈ B.Lengths := by
  have hcs : ∀ n, star (c ^ n) = c ^ n := fun n ↦ by rw [star_pow, hc]
  obtain ⟨u, hu⟩ : ∃ u : E, u = ∑ n ∈ S, c ^ n • A.e n := ⟨_, rfl⟩
  -- ⟨eₘ, u⟩ = cᵐ for m ∈ S (orthonormality)
  have heu : ∀ m ∈ S, B (A.e m) u = c ^ m := by
    intro m hm
    rw [hu, sum_right, Finset.sum_eq_single m]
    · rw [B.smul_right, A.on.1, one_mul, hcs]
    · intro n _ hnm
      rw [B.smul_right, A.on.2 m n (Ne.symm hnm), zero_mul]
    · intro h; exact absurd hm h
  have hvu : B v u = ∑ n ∈ S, c ^ n * c ^ n := by
    rw [hu, sum_right]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [B.smul_right, hv n hn, hcs]
  have huv : B u v = ∑ n ∈ S, c ^ n * c ^ n := by
    rw [B.herm' v u, hvu, star_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [star_mul, hcs]
  have huu : B u u = ∑ n ∈ S, c ^ n * c ^ n := by
    rw [hu, sum_left, ← hu]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [B.smul_left, heu n hn]
  refine ⟨v - u, ?_⟩
  rw [sub_left, sub_right', sub_right', hvu, huv, huu]
  abel

include A in
/-- **Splitting along M = {n | p n}** (proof of Prestel 4.2): x = y + z with y in the
closure of the eₙ (n ∈ M) and z orthogonal to it. Then ⟨x,x⟩ = ⟨y,y⟩ + ⟨z,z⟩; y has the
coefficients of x on M and 0 elsewhere, z the coefficients of x off M and 0 on M. -/
theorem part {x : E} (p : ℕ → Prop) :
    ∃ y z : E, B x x = B y y + B z z ∧
      (∀ n, p n → B y (A.e n) = B x (A.e n)) ∧ (∀ n, ¬ p n → B z (A.e n) = B x (A.e n)) ∧
      (∀ n, ¬ p n → B y (A.e n) = 0) ∧ (∀ n, p n → B z (A.e n) = 0) := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : ℕ → E, ∀ n, f n = if p n then A.e n else 0 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨a, ha, b, hb, hab⟩ := split A.om (Submodule.span D (Set.range f)) x
  have hb' := (mem_perp_seq).1 hb
  -- b ⊥ eₙ for n ∈ M
  have hbn : ∀ n, p n → B b (A.e n) = 0 := fun n hn ↦ by
    have := hb' n
    rw [hf, ite_eq_left hn] at this
    exact (B.orth_symm).1 this
  -- a ⊥ eₙ for n ∉ M
  have han : ∀ n, ¬ p n → B a (A.e n) = 0 := fun n hn ↦ by
    have hen : A.e n ∈ B.perp (Submodule.span D (Set.range f)) :=
      (mem_perp_seq).2 fun m ↦ by
        rw [hf]
        by_cases hm : p m
        · rw [ite_eq_left hm]
          exact A.on.2 m n (fun h ↦ hn (h ▸ hm))
        · rw [ite_eq_right hm]; exact B.zero_left _
    exact (B.orth_symm).1 ((B.mem_perp).1 ha _ hen)
  have hba : B b a = 0 := (B.mem_perp).1 ha b hb
  have hab0 : B a b = 0 := (B.orth_symm).2 hba
  refine ⟨a, b, ?_, fun n hn ↦ ?_, fun n hn ↦ ?_, han, hbn⟩
  · rw [hab, B.add_left, B.add_right, B.add_right, hab0, hba]
    abel
  · rw [hab, B.add_left, hbn n hn, add_zero]
  · rw [hab, B.add_left, han n hn, zero_add]

/-! ### Computing in F -/

variable {A}

/-- The element of F given by a symmetric central scalar. -/
def mkF (d : D) (h : star d = d) (hc : ∀ x : D, Commute x d) : Fsym A :=
  show symPart D from ⟨⟨d, Subring.mem_center_iff.2 fun x ↦ (hc x).eq⟩, h⟩

/-- The value of `mkF d` is d. -/
theorem value_mkF (d : D) (h : star d = d) (hc : ∀ x : D, Commute x d) :
    value (mkF (A := A) d h hc) = d := rfl

/-- The element of F given by a symmetric scalar, when all symmetric scalars are central. -/
def mkS [Fact (SymCentral D)] (d : D) (h : star d = d) : Fsym A :=
  mkF d h fun x ↦ (Fact.out (p := SymCentral D)) d h x

/-- The value of `mkS d` is d. -/
theorem value_mkS [Fact (SymCentral D)] (d : D) (h : star d = d) :
    value (mkS (A := A) d h) = d := rfl

/-- `value` commutes with casts from ℕ. -/
theorem value_natCast (n : ℕ) : value (n : Fsym A) = n := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, value_zero]
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, value_add, ih, value_one]

/-- `value` commutes with powers. -/
theorem value_pow (x : Fsym A) (n : ℕ) : value (x ^ n) = value x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, value_one]
  | succ n ih => rw [pow_succ, pow_succ, value_mul, ih]

/-- `value` commutes with inverses. -/
theorem value_inv (x : Fsym A) : value x⁻¹ = (value x)⁻¹ := rfl

/-- `value` commutes with finite sums. -/
theorem value_sum (s : Finset ℕ) (f : ℕ → Fsym A) :
    value (∑ n ∈ s, f n) = ∑ n ∈ s, value (f n) := by
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, value_zero]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, value_add, ih]

variable (A)

/-- φ is monotone (stated for `toRHom`). -/
theorem toRHom_mono {x y : Fsym A} (h : x ≤ y) : toRHom A x ≤ toRHom A y :=
  (toR A).monotone' h

/-- **Step 3 in ℝ.** For every M = {n | p n} there is Y ∈ F with, for all N,
Σ_{n<N, n∈M} 4⁻ⁿ ≤ φ(Y) ≤ Σ_{n<N, n∈M} 4⁻ⁿ + (4/3)·4⁻ᴺ. -/
theorem part_real (p : ℕ → Prop) [DecidablePred p] : ∃ Y : Fsym A, ∀ N : ℕ,
    (∑ n ∈ Finset.range N, if p n then (4⁻¹ : ℝ) ^ n else 0) ≤ toRHom A Y ∧
    toRHom A Y ≤ (∑ n ∈ Finset.range N, if p n then (4⁻¹ : ℝ) ^ n else 0)
      + 4 / 3 * (4⁻¹ : ℝ) ^ N := by
  have h2 : (2 : D) ≠ 0 := two_ne A.om A.on
  have hs2 : star (2 : D) = 2 := by
    rw [show (2 : D) = 1 + 1 by norm_num, star_add, star_one]
  have hc : star ((2 : D)⁻¹) = 2⁻¹ := by rw [star_inv₀, hs2]
  obtain ⟨x, hx⟩ := A.half_seq
  obtain ⟨y, z, hxyz, hy, hz, hy0, hz0⟩ := A.part (x := x) p
  have hsym : ∀ v : E, star (B v v) = B v v := fun v ↦ (B.herm' v v).symm
  -- the elements of F
  obtain ⟨w, hw⟩ : ∃ w : Fsym A, w = ((4 : ℕ) : Fsym A)⁻¹ := ⟨_, rfl⟩
  have hcw : ∀ n, (2 : D)⁻¹ ^ n * (2 : D)⁻¹ ^ n = value (w ^ n) := fun n ↦ by
    rw [hw, value_pow, value_inv, value_natCast, ← (Commute.refl _).mul_pow, ← mul_inv_rev]
    norm_num
  have hφw : toRHom A w = 4⁻¹ := by rw [hw, map_inv₀, map_natCast]; norm_num
  -- ⟨y, y⟩ and ⟨z, z⟩ are central (Solèr, Lemma 5): the coefficients are 2⁻ⁿ or 0
  have hc2 : ∀ (n : ℕ) (u : D), Commute u ((2 : D)⁻¹ ^ n) := fun n u ↦
    ((Commute.ofNat_right u 2).inv_right₀).pow_right n
  have hyc : ∀ x : D, Commute x (B y y) := A.length_central fun n u ↦ by
    by_cases hn : p n
    · rw [hy n hn, hx n]; exact hc2 n u
    · rw [hy0 n hn]; exact Commute.zero_right u
  have hzc : ∀ x : D, Commute x (B z z) := A.length_central fun n u ↦ by
    by_cases hn : p n
    · rw [hz0 n hn]; exact Commute.zero_right u
    · rw [hz n hn, hx n]; exact hc2 n u
  set Y := mkF (A := A) (B y y) (hsym y) hyc
  set Z := mkF (A := A) (B z z) (hsym z) hzc
  -- lower bounds in F
  have hlower : ∀ (q : ℕ → Prop) [DecidablePred q] (v : E) (V : Fsym A), value V = B v v →
      (∀ n, q n → B v (A.e n) = (2 : D)⁻¹ ^ n) → ∀ N,
      (∑ n ∈ Finset.range N, if q n then (4⁻¹ : ℝ) ^ n else 0) ≤ toRHom A V := by
    intro q _ v V hV hq N
    have hle : ∑ n ∈ (Finset.range N).filter q, w ^ n ≤ V := by
      rw [le_iff, hV, value_sum]
      have := A.below hc ((Finset.range N).filter q) (v := v)
        (fun n hn ↦ hq n (Finset.mem_filter.1 hn).2)
      simpa only [hcw] using this
    have := toRHom_mono A hle
    rw [map_sum] at this
    simp only [map_pow, hφw] at this
    rwa [Finset.sum_filter] at this
  -- the total length: φ(Y) + φ(Z) = 4/3
  have htot : toRHom A Y + toRHom A Z = 4 / 3 := by
    have hT : Y + Z = ((4 : ℕ) : Fsym A) / ((3 : ℕ) : Fsym A) := by
      apply value_inj
      rw [value_add, value_mkF, value_mkF, ← hxyz,
        A.length_geometric hc (fun x ↦ (Commute.ofNat_right x 2).inv_right₀) hx,
        div_eq_mul_inv, value_mul, value_inv, value_natCast, value_natCast]
      -- (1 − 1/4)⁻¹ = 4/3, by hand (D need not be commutative)
      have h4 : (4 : D) ≠ 0 := by exact_mod_cast A.nat_ne_zero (D := D) (n := 4) (by norm_num)
      have e1 : (1 : D) - 2⁻¹ ^ 2 = 3 * 4⁻¹ := by
        rw [inv_pow, show (2 : D) ^ 2 = 4 by norm_num]
        calc (1 : D) - 4⁻¹ = (4 - 1) * 4⁻¹ := by rw [sub_mul, mul_inv_cancel₀ h4, one_mul]
          _ = 3 * 4⁻¹ := by norm_num
      rw [e1, mul_inv_rev, inv_inv]
      norm_num
    rw [← map_add, hT, map_div₀, map_natCast, map_natCast]
    norm_num
  refine ⟨Y, fun N ↦ ⟨hlower p y Y rfl (fun n hn ↦ (hy n hn).trans (hx n)) N, ?_⟩⟩
  have hZ := hlower (fun n ↦ ¬ p n) z Z rfl (fun n hn ↦ (hz n hn).trans (hx n)) N
  -- Σ_M + Σ_{not M} = Σ_{n<N} 4⁻ⁿ = (4/3)(1 − 4⁻ᴺ)
  have hsplit : (∑ n ∈ Finset.range N, if p n then (4⁻¹ : ℝ) ^ n else 0)
      + (∑ n ∈ Finset.range N, if ¬ p n then (4⁻¹ : ℝ) ^ n else 0)
      = 4 / 3 * (1 - (4⁻¹ : ℝ) ^ N) := by
    rw [← Finset.sum_add_distrib]
    have : ∀ n ∈ Finset.range N, ((if p n then (4⁻¹ : ℝ) ^ n else 0)
        + if ¬ p n then (4⁻¹ : ℝ) ^ n else 0) = (4⁻¹ : ℝ) ^ n := fun n _ ↦ by
      by_cases h : p n <;> simp [h]
    rw [Finset.sum_congr rfl this, geom_sum_eq (by norm_num)]
    ring
  linarith

/-! ### Step 4: every real number -/

/-- The base-4 digits of r lie between 0 and 3. -/
theorem digit (r : ℝ) (n : ℕ) :
    0 ≤ ⌊(4 : ℝ) ^ (n + 1) * r⌋ - 4 * ⌊(4 : ℝ) ^ n * r⌋ ∧
    ⌊(4 : ℝ) ^ (n + 1) * r⌋ - 4 * ⌊(4 : ℝ) ^ n * r⌋ ≤ 3 := by
  have e : (4 : ℝ) ^ (n + 1) * r = 4 * ((4 : ℝ) ^ n * r) := by ring
  have h1 := Int.floor_le ((4 : ℝ) ^ n * r)
  have h2 := Int.lt_floor_add_one ((4 : ℝ) ^ n * r)
  have a : 4 * ⌊(4 : ℝ) ^ n * r⌋ ≤ ⌊(4 : ℝ) ^ (n + 1) * r⌋ := by
    rw [Int.le_floor, e]; push_cast; linarith
  have b : ⌊(4 : ℝ) ^ (n + 1) * r⌋ < 4 * ⌊(4 : ℝ) ^ n * r⌋ + 4 := by
    rw [Int.floor_lt, e]; push_cast; linarith
  omega

/-- The digits sum to the truncation: Σ_{n<N} dₙ·4⁻ⁿ = 4(⌊4ᴺr⌋·4⁻ᴺ − ⌊r⌋). -/
theorem digit_sum (r : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N,
      ((⌊(4 : ℝ) ^ (n + 1) * r⌋ - 4 * ⌊(4 : ℝ) ^ n * r⌋ : ℤ) : ℝ) * (4⁻¹ : ℝ) ^ n =
    4 * (⌊(4 : ℝ) ^ N * r⌋ * (4⁻¹ : ℝ) ^ N - ⌊r⌋) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Prestel, Lemma 4.2: φ is surjective.** -/
theorem toR_surj : Function.Surjective (toRHom A) := by
  intro r
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℤ,
      ∀ n, d n = ⌊(4 : ℝ) ^ (n + 1) * r⌋ - 4 * ⌊(4 : ℝ) ^ n * r⌋ := ⟨_, fun _ ↦ rfl⟩
  have hd03 : ∀ n, d n = 0 ∨ d n = 1 ∨ d n = 2 ∨ d n = 3 := fun n ↦ by
    have := digit r n; rw [← hd] at this; omega
  -- three sets Mₖ = {n : dₙ ≥ k}
  obtain ⟨Y1, h1⟩ := A.part_real (fun n ↦ 1 ≤ d n)
  obtain ⟨Y2, h2⟩ := A.part_real (fun n ↦ 2 ≤ d n)
  obtain ⟨Y3, h3⟩ := A.part_real (fun n ↦ 3 ≤ d n)
  -- the three partial sums add up to the digit sum
  have hsum : ∀ N, (∑ n ∈ Finset.range N, if 1 ≤ d n then (4⁻¹ : ℝ) ^ n else 0)
      + (∑ n ∈ Finset.range N, if 2 ≤ d n then (4⁻¹ : ℝ) ^ n else 0)
      + (∑ n ∈ Finset.range N, if 3 ≤ d n then (4⁻¹ : ℝ) ^ n else 0)
      = 4 * (⌊(4 : ℝ) ^ N * r⌋ * (4⁻¹ : ℝ) ^ N - ⌊r⌋) := fun N ↦ by
    rw [← digit_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← hd]
    rcases hd03 n with h | h | h | h <;> simp [h] <;> ring
  -- φ(L) is squeezed around 4(r − ⌊r⌋)
  set L := Y1 + Y2 + Y3
  have hq : ∀ N, (4 : ℝ) ^ N * (4⁻¹ : ℝ) ^ N = 1 := fun N ↦ by
    rw [← mul_pow]; norm_num
  have hsqueeze : ∀ N, |toRHom A L - 4 * (r - ⌊r⌋)| ≤ 4 * (4⁻¹ : ℝ) ^ N := fun N ↦ by
    have a1 := Int.floor_le ((4 : ℝ) ^ N * r)
    have a2 := Int.lt_floor_add_one ((4 : ℝ) ^ N * r)
    have hp : (0 : ℝ) ≤ (4⁻¹ : ℝ) ^ N := by positivity
    have b1 := mul_le_mul_of_nonneg_right a1 hp
    have b2 := mul_le_mul_of_nonneg_right a2.le hp
    have hr : (4 : ℝ) ^ N * r * (4⁻¹ : ℝ) ^ N = r := by
      rw [mul_comm ((4 : ℝ) ^ N), mul_assoc, hq, mul_one]
    rw [hr] at b1 b2
    have := hsum N
    obtain ⟨l1, u1⟩ := h1 N
    obtain ⟨l2, u2⟩ := h2 N
    obtain ⟨l3, u3⟩ := h3 N
    simp only [L, map_add]
    rw [abs_le]
    constructor <;> nlinarith
  have hL : toRHom A L = 4 * (r - ⌊r⌋) := by
    by_contra hne
    have hε : 0 < |toRHom A L - 4 * (r - ⌊r⌋)| / 4 := by
      have := abs_pos.2 (sub_ne_zero.2 hne); positivity
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (4⁻¹ : ℝ) < 1 by norm_num)
    have := hsqueeze N
    linarith
  -- the preimage: L/4 + ⌊r⌋
  refine ⟨L * ((4 : ℕ) : Fsym A)⁻¹ + ((⌊r⌋ : ℤ) : Fsym A), ?_⟩
  rw [map_add, map_mul, map_inv₀, map_natCast, map_intCast, hL]
  push_cast
  ring

/-- **F ≅ ℝ** (Prestel, Lemma 4.2): the symmetric central scalars, ordered by P, form
exactly the real numbers. -/
noncomputable def isoR : Fsym A ≃+* ℝ :=
  RingEquiv.ofBijective (toRHom A) ⟨toRHom_inj A, toR_surj A⟩

end Prestel33

end HForm

end KreinLattice
