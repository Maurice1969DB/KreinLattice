import KreinLattice.Soler.PrestelLemma38

/-!
# Prestel, Lemma 4.1: the ordering is archimedean

For every symmetric central γ there is a natural number n with n − γ ∈ P (`archimedean`).

Prestel's proof: suppose γ − n ∈ P for all n. Let tₙ = γ/2ⁿ and αₙ = 1/tₙ = 2ⁿ/γ.
1. Lemma 3.8 gives aₙ = Σₖ αₙᵏeₖ with length (1 − αₙ²)⁻¹ (the other case, Σ tₙᵏeₖ,
   would have the negative length (1 − tₙ²)⁻¹).
2. Corollary 3.6(a) gives mutually orthogonal copies of E. Put hₙ = (1 − αₙ²)aₙ in copy
   n + 1 and e′ₙ = eₙ in copy 0; then fₙ = hₙ + αₙe′ₙ is orthonormal.
3. x′ = Σ 2⁻ⁿe′ₙ exists (Lemma 3.8 with α = 1/2), and ⟨x′, fₙ⟩ = 2⁻ⁿαₙ = 1/γ.
4. The component of x′ in closure f, times γ, has all coefficients 1, contradicting
   Corollary 3.6(b) (`no_one`).

Instead of the laws of semi-orderings (Prestel, Lecture Notes in Math. 1093, Lemma 1.18)
we only need tₙ − 1 ∈ P and tₙ² − 1 ∈ P, which follow from tₙ − 1 = (γ − 2ⁿ)/2ⁿ and
t² − 1 = (t − 1)² + 2(t − 1).

The proof works over a division ring: γ, tₙ and αₙ are central, and one-variable
identities are handled by `noncomm_ring`. The file also defines `SymCentral` (all
symmetric scalars are central).
-/

namespace KreinLattice

namespace HForm

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable {B : HForm D E}

/-- 0 ∈ P, since ⟨0, 0⟩ = 0. -/
theorem zero_length : (0 : D) ∈ B.Lengths := ⟨0, B.zero_left 0⟩

/-- p ∈ P implies p⁻¹ ∈ P, since p⁻¹ = p⁻¹ · p · (p⁻¹)* ((3.7)(ii)). -/
theorem inv_length {p : D} (hp : p ∈ B.Lengths) : p⁻¹ ∈ B.Lengths := by
  by_cases h : p = 0
  · rw [h, inv_zero]; exact zero_length
  · have := length_smul hp p⁻¹
    rwa [star_inv₀, length_symm hp, inv_mul_cancel₀ h, one_mul] at this

namespace Prestel33

variable (A : Prestel33 B)

include A in
/-- **Corollary 3.6(b) for any orthonormal sequence f**: no y ∈ closure f has all
⟨y, fₙ⟩ = 1. Lemma 3.4 moves such a y to closure e. -/
theorem no_one {f : ℕ → E} (hf : B.OrthonormalSeq f) :
    ¬ ∃ y ∈ B.sharpClosure f, ∀ n, B y (f n) = 1 := by
  rintro ⟨y, hy, h1⟩
  obtain ⟨z, -, hz, -⟩ := lemma34 A.om A.on A.full hf A.on y hy
  exact A.cor36b ⟨z, fun n ↦ (hz n).trans (h1 n)⟩

include A in
/-- −1 ∉ P, since otherwise 1 and −1 both lie in P ((3.7)(iii)). -/
theorem neg_one : (-1 : D) ∉ B.Lengths := fun h ↦ one_ne_zero (A.length_neg A.one_length h)

include A in
/-- Natural numbers lie in P: n = 1 + ⋯ + 1. -/
theorem nat_length (n : ℕ) : (n : D) ∈ B.Lengths := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact zero_length
  | succ n ih => rw [Nat.cast_succ]; exact A.length_add ih A.one_length

include A in
/-- n·p ∈ P for p ∈ P: p + ⋯ + p. -/
theorem nat_mul_length {p : D} (hp : p ∈ B.Lengths) (n : ℕ) : (n : D) * p ∈ B.Lengths := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul]; exact zero_length
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul]; exact A.length_add ih hp

include A in
/-- **Characteristic 0**: n ≠ 0 in D for n ≥ 1, since otherwise −1 = n − 1 ∈ P. -/
theorem nat_ne_zero {n : ℕ} (hn : n ≠ 0) : (n : D) ≠ 0 := by
  intro h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.cast_succ] at h
  apply A.neg_one
  rw [(eq_neg_of_add_eq_zero_left h).symm]
  exact A.nat_length m

end Prestel33

/-- All symmetric scalars (c* = c) are central. This holds in every field, and in ℍ with
the usual conjugation, where the symmetric scalars are the reals. -/
def SymCentral (D : Type*) [Ring D] [StarRing D] : Prop :=
  ∀ c : D, star c = c → ∀ x : D, Commute x c

namespace Prestel33

variable (A : Prestel33 B)

include A in
/-- Squares of symmetric scalars lie in P: f² = f · 1 · f*. -/
theorem sq_length {f : D} (hf : star f = f) : f ^ 2 ∈ B.Lengths := by
  have := length_smul A.one_length f
  rwa [hf, mul_one, ← sq] at this

include A in
/-- p/m ∈ P for p ∈ P and m natural: p/m = m⁻¹ · (m·p) · m⁻¹. -/
theorem part_nat {p : D} (hp : p ∈ B.Lengths) (m : ℕ) : p * (m : D)⁻¹ ∈ B.Lengths := by
  by_cases hm : m = 0
  · rw [hm, Nat.cast_zero, inv_zero, mul_zero]; exact zero_length
  have h0 := A.nat_ne_zero (D := D) hm
  have := length_smul (A.nat_mul_length hp m) (m : D)⁻¹
  rwa [star_inv₀, star_natCast, ← mul_assoc, inv_mul_cancel₀ h0, one_mul] at this

include A in
/-- **Σ 2⁻ᵏeₖ exists** (Lemma 3.8 with α = 1/2); the other case, Σ 2ᵏeₖ, would have the
negative length (1 − 4)⁻¹ = −1/3. -/
theorem half_seq : ∃ x : E, ∀ k, B x (A.e k) = (2 : D)⁻¹ ^ k := by
  have h2 : (2 : D) ≠ 0 := two_ne A.om A.on
  have hs2 : star (2 : D) = 2 := by
    rw [show (2 : D) = 1 + 1 by norm_num, star_add, star_one]
  have hs : star ((2 : D)⁻¹) = 2⁻¹ := by rw [star_inv₀, hs2]
  -- 2 and 1/2 are central in every division ring
  have hc : ∀ x : D, Commute x 2⁻¹ := fun x ↦ (Commute.ofNat_right x 2).inv_right₀
  have n1 : (2 : D)⁻¹ ≠ 1 := fun h ↦ one_ne_zero (by
    calc (1 : D) = 2 - 1 := by norm_num
      _ = 0 := by rw [inv_eq_one.1 h, sub_self])
  have h3 : (3 : D) ≠ 0 := by exact_mod_cast A.nat_ne_zero (D := D) (n := 3) (by norm_num)
  have nm1 : (2 : D)⁻¹ ≠ -1 := fun h ↦ h3 (by
    have e := mul_inv_cancel₀ h2
    rw [h, mul_neg_one] at e
    calc (3 : D) = 1 - -2 := by norm_num
      _ = 0 := by rw [e, sub_self])
  rcases A.lemma38 hs hc (inv_ne_zero h2) n1 nm1 with h | ⟨b, hb⟩
  · exact h
  · exfalso
    simp only [inv_inv] at hb
    have hL := A.length_geometric hs2 (fun x ↦ Commute.ofNat_right x 2) hb
    have e3 : (1 - (2 : D) ^ 2)⁻¹ = -(3 : D)⁻¹ := by
      rw [← inv_neg]; congr 1; norm_num
    rw [e3] at hL
    have h3P : (3 : D) ∈ B.Lengths := by exact_mod_cast A.nat_length (D := D) 3
    exact h3 (inv_eq_zero.1 (A.length_neg (inv_length h3P) ⟨b, hL⟩))

include A in
/-- **Prestel, Lemma 4.1: the ordering is archimedean.** For every symmetric central γ
there is a natural number n with n − γ ∈ P. -/
theorem archimedean {γ : D} (hγc : ∀ x : D, Commute x γ) (hγ : star γ = γ) :
    ∃ n : ℕ, (n : D) - γ ∈ B.Lengths := by
  by_contra hna
  push Not at hna
  -- suppose γ − n ∈ P for every n
  have hg : ∀ n : ℕ, γ - n ∈ B.Lengths := fun n ↦ by
    have hsym : star ((n : D) - γ) = (n : D) - γ := by rw [star_sub, star_natCast, hγ]
    rcases A.linear hsym (fun x ↦ (Nat.cast_commute n x).symm.sub_right (hγc x)) with h | h
    · exact absurd h (hna n)
    · rwa [neg_sub] at h
  have h2 : (2 : D) ≠ 0 := two_ne A.om A.on
  have hs2 : star (2 : D) = 2 := by
    rw [show (2 : D) = 1 + 1 by norm_num, star_add, star_one]
  have hp2 : ∀ n, ((2 : D) ^ n) ≠ 0 := fun n ↦ pow_ne_zero n h2
  have hγ0 : γ ≠ 0 := fun h ↦ A.neg_one (by simpa [h] using hg 1)
  -- tₙ = γ/2ⁿ
  obtain ⟨t, ht⟩ : ∃ t : ℕ → D, ∀ n, t n = γ * ((2 : D) ^ n)⁻¹ := ⟨_, fun _ ↦ rfl⟩
  have ht1 : ∀ n, t n - 1 ∈ B.Lengths := fun n ↦ by
    have := A.part_nat (hg (2 ^ n)) (2 ^ n)
    push_cast at this
    rwa [sub_mul, mul_inv_cancel₀ (hp2 n), ← ht] at this
  have htne : ∀ n, t n - 1 ≠ 0 := fun n h ↦ by
    rw [ht, sub_eq_zero, mul_inv_eq_one₀ (hp2 n)] at h
    apply A.neg_one
    have := hg (2 ^ n + 1)
    push_cast at this
    rw [h] at this
    convert this using 1
    abel
  have hts : ∀ n, star (t n) = t n := fun n ↦ by
    rw [ht, star_mul, star_inv₀, star_pow, hs2, hγ]
    exact (hγc _).eq
  have ht0 : ∀ n, t n ≠ 0 := fun n h ↦ A.neg_one (by have := ht1 n; rwa [h, zero_sub] at this)
  have h2P : (2 : D) ∈ B.Lengths := by exact_mod_cast A.nat_length (D := D) 2
  have htm1 : ∀ n, t n ≠ -1 := fun n h ↦ by
    have := ht1 n
    rw [h] at this
    exact h2 (A.length_neg h2P (by convert this using 1; norm_num))
  -- t² − 1 = (t − 1)² + 2(t − 1) ∈ P, and ≠ 0
  have hsqP : ∀ n, (t n - 1) ^ 2 ∈ B.Lengths := fun n ↦
    A.sq_length (by rw [star_sub, star_one, hts])
  have hsq : ∀ n, t n ^ 2 - 1 ∈ B.Lengths := fun n ↦ by
    have := A.length_add (hsqP n) (A.nat_mul_length (ht1 n) 2)
    convert this using 1
    push_cast
    noncomm_ring
  have hsqne : ∀ n, t n ^ 2 - 1 ≠ 0 := fun n h ↦ by
    have hneg : -(t n - 1) ^ 2 ∈ B.Lengths := by
      have a2 := A.nat_mul_length (ht1 n) 2
      convert a2 using 1
      push_cast
      rw [show -(t n - 1) ^ 2 = 2 * (t n - 1) - (t n ^ 2 - 1) by noncomm_ring, h, sub_zero]
    exact htne n ((pow_eq_zero_iff two_ne_zero).1 (A.length_neg (hsqP n) hneg))
  -- αₙ = 1/tₙ
  have hαs : ∀ n, star (t n)⁻¹ = (t n)⁻¹ := fun n ↦ by rw [star_inv₀, hts]
  have hα0 : ∀ n, (t n)⁻¹ ≠ 0 := fun n ↦ inv_ne_zero (ht0 n)
  have hα1 : ∀ n, (t n)⁻¹ ≠ 1 := fun n h ↦ htne n (by rw [inv_eq_one.1 h, sub_self])
  have hαm1 : ∀ n, (t n)⁻¹ ≠ -1 := fun n h ↦
    htm1 n (by rw [← inv_inv (t n), h, inv_neg, inv_one])
  -- tₙ and αₙ are central, since γ and 2ⁿ are
  have htc : ∀ n, ∀ x : D, Commute x (t n) := fun n x ↦ by
    rw [ht]
    exact (hγc x).mul_right (((Commute.ofNat_right x 2).pow_right n).inv_right₀)
  have hαc : ∀ n, ∀ x : D, Commute x (t n)⁻¹ := fun n x ↦ (htc n x).inv_right₀
  -- step 1: aₙ = Σₖ αₙᵏeₖ exists
  have hexists : ∀ n, ∃ a : E, ∀ k, B a (A.e k) = (t n)⁻¹ ^ k := fun n ↦ by
    rcases A.lemma38 (hαs n) (hαc n) (hα0 n) (hα1 n) (hαm1 n) with h | ⟨a, ha⟩
    · exact h
    · exfalso
      simp only [inv_inv] at ha
      have h1 : (1 - t n ^ 2)⁻¹ ∈ B.Lengths :=
        ⟨a, A.length_geometric (hts n) (htc n) ha⟩
      have h1' : -(1 - t n ^ 2)⁻¹ ∈ B.Lengths := by
        rw [← inv_neg, neg_sub]; exact inv_length (hsq n)
      have := A.length_neg h1 h1'
      rw [inv_eq_zero] at this
      exact hsqne n (by rw [← neg_sub, this, neg_zero])
  choose a ha using hexists
  have hc : ∀ n, 1 - (t n)⁻¹ ^ 2 ≠ 0 := fun n ↦ one_sub_sq (hα1 n) (hαm1 n)
  -- hₙ = (1 − αₙ²)aₙ has length 1 − αₙ²
  have hhh : ∀ n, B ((1 - (t n)⁻¹ ^ 2) • a n) ((1 - (t n)⁻¹ ^ 2) • a n) =
      1 - (t n)⁻¹ ^ 2 := fun n ↦ by
    rw [B.smul_left, B.smul_right, A.length_geometric (hαs n) (hαc n) (ha n), star_sub,
      star_one, star_pow, hαs, inv_mul_cancel₀ (hc n), mul_one]
  -- x₀ = Σ 2⁻ᵏeₖ exists (Lemma 3.8 with α = 1/2)
  obtain ⟨x0, hx0⟩ := A.half_seq
  -- step 2: mutually orthogonal copies (Corollary 3.6(a))
  obtain ⟨T, hT, hTo⟩ := A.cor36a
  have hT' : ∀ m z w, B (T m z) (T m w) = B z w := fun m ↦ hT m
  obtain ⟨fs, hfs⟩ : ∃ fs : ℕ → E,
      ∀ n, fs n = T (n + 1) ((1 - (t n)⁻¹ ^ 2) • a n) + (t n)⁻¹ • T 0 (A.e n) :=
    ⟨_, fun _ ↦ rfl⟩
  have hf : B.OrthonormalSeq fs := by
    refine ⟨fun n ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hfs, B.add_left, B.add_right, B.add_right, hT', hhh]
      simp only [B.smul_left, B.smul_right, hT', A.on.1, hTo (n + 1) 0 (by omega),
        hTo 0 (n + 1) (by omega), hαs]
      noncomm_ring
    · rw [hfs, hfs, B.add_left, B.add_right, B.add_right]
      simp only [B.smul_left, B.smul_right, hT', hTo (i + 1) (j + 1) (by omega),
        hTo (i + 1) 0 (by omega), hTo 0 (j + 1) (by omega), A.on.2 i j hij]
      noncomm_ring
  -- step 3: x′ = T₀x₀ has ⟨x′, fₙ⟩ = 2⁻ⁿαₙ = 1/γ
  have hcoef : ∀ n, B (T 0 x0) (fs n) = γ⁻¹ := fun n ↦ by
    rw [hfs, B.add_right, B.smul_right, hTo 0 (n + 1) (by omega), hT', hx0, star_inv₀, hts,
      zero_add, ht, mul_inv_rev, inv_inv, inv_pow, ← mul_assoc,
      inv_mul_cancel₀ (hp2 n), one_mul]
  -- step 4: the component of x′ in closure f, times γ, has all coefficients 1
  obtain ⟨u, hu, w, hw, hx⟩ := split A.om (Submodule.span D (Set.range fs)) (T 0 x0)
  refine A.no_one hf ⟨γ • u, Submodule.smul_mem _ _ hu, fun n ↦ ?_⟩
  have hwn : B w (fs n) = 0 := (B.orth_symm).1 ((mem_perp_seq).1 hw n)
  have hun : B u (fs n) = γ⁻¹ := by
    have := hcoef n
    rwa [hx, B.add_left, hwn, add_zero] at this
  rw [B.smul_left, hun, mul_inv_cancel₀ hγ0]

end Prestel33

end HForm

end KreinLattice
