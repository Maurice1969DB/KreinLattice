import KreinLattice.Soler.Cone
import KreinLattice.Soler.Lemma4
import KreinLattice.Soler.PrestelField

/-!
# Solèr's Lemma 6: every symmetric scalar is real, hence central

M. P. Solèr, Comm. Algebra 23 (1995), Lemma 6. The result `symCentral` needs only `Prestel33`
(an orthomodular space with an orthonormal sequence whose double orthogonal is everything).

1. `no_small` (in D): if the αₘ are symmetric with 2⁻ᵐαₘ = U ≠ 0 for all m, then 1 − αₘ² cannot
   be a length for every m. As at the end of `archimedean`: orthogonal copies give the
   orthonormal sequence fₘ = hₘ + αₘ·e′ₘ (⟨hₘ, hₘ⟩ = 1 − αₘ²), and x = Σ 2⁻ᵐeₘ gives a vector
   with all coefficients U against fₘ, contradicting `no_one`.
2. `arch` (in `bicomm γ`, for a semi-ordering S containing the lengths): for every x there is
   n with n − x ∈ S. Otherwise x is infinitely large; put αₘ = 2ᵐ/x². Then 1 ± αₘ are positive,
   hence so is 1 − αₘ² (`one_sub_sq_pos`). Of the two alternatives of Lemma 4 for αₘ, the length
   (1 − αₘ⁻²)⁻¹ is negative and so impossible; the other makes 1 − αₘ² a length, contradicting
   step 1.
3. `symCentral`: for symmetric γ, r = sup {t : ι(t) ≤ γ} is a real number (step 2 bounds the
   set). Then d = γ − ι(r) lies between −ε and ε for all ε > 0. If d ≠ 0, step 2 applied to
   1/d² gives n with d² ≥ 1/n, contradicting d² ≤ ε². So γ = ι(r) is central.

**Deviation from Solèr.** Solèr uses an ordering (via his Corollary 7) with αₙ = nδ and
x = Σ (1/n)eₙ. Here a semi-ordering is used, with αₘ = 2ᵐ/x² (so that only squares are
multiplied in) and x = Σ 2⁻ᵐeₘ (`half_seq`); a supremum in ℝ replaces Hölder's theorem.
-/

namespace KreinLattice

namespace HForm

open KreinLattice.Orderings

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable {B : HForm D E}

namespace Prestel33

variable (A : Prestel33 B)

include A

/-- **Step 1.** If the αₘ are symmetric with 2⁻ᵐαₘ = U ≠ 0, then 1 − αₘ² is not a length for
every m. -/
theorem no_small {U : D} (hU0 : U ≠ 0) {α : ℕ → D} (hαs : ∀ m, star (α m) = α m)
    (hU : ∀ m, (2 : D)⁻¹ ^ m * α m = U) (hL : ∀ m, ∃ h : E, B h h = 1 - α m ^ 2) :
    False := by
  choose h hh using hL
  -- x₀ = Σ 2⁻ᵏeₖ exists
  obtain ⟨x0, hx0⟩ := A.half_seq
  -- mutually orthogonal copies (Prestel, Corollary 3.6(a))
  obtain ⟨T, hT, hTo⟩ := A.cor36a
  have hT' : ∀ m z w, B (T m z) (T m w) = B z w := fun m ↦ hT m
  -- fₘ = hₘ + αₘ·e′ₘ is orthonormal
  obtain ⟨fs, hfs⟩ : ∃ fs : ℕ → E, ∀ n, fs n = T (n + 1) (h n) + α n • T 0 (A.e n) :=
    ⟨_, fun _ ↦ rfl⟩
  have hf : B.OrthonormalSeq fs := by
    refine ⟨fun n ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hfs, B.add_left, B.add_right, B.add_right, hT', hh]
      simp only [B.smul_left, B.smul_right, hT', A.on.1, hTo (n + 1) 0 (by omega),
        hTo 0 (n + 1) (by omega), hαs]
      noncomm_ring
    · rw [hfs, hfs, B.add_left, B.add_right, B.add_right]
      simp only [B.smul_left, B.smul_right, hT', hTo (i + 1) (j + 1) (by omega),
        hTo (i + 1) 0 (by omega), hTo 0 (j + 1) (by omega), A.on.2 i j hij]
      noncomm_ring
  -- x′ = T₀x₀ has ⟨x′, fₘ⟩ = 2⁻ᵐαₘ = U
  have hcoef : ∀ n, B (T 0 x0) (fs n) = U := fun n ↦ by
    rw [hfs, B.add_right, B.smul_right, hTo 0 (n + 1) (by omega), hT', hx0, hαs, zero_add,
      hU]
  -- U⁻¹ times the component of x′ in the closure of f has all coefficients 1
  obtain ⟨u, hu, w, hw, hx⟩ := split A.om (Submodule.span D (Set.range fs)) (T 0 x0)
  refine A.no_one hf ⟨U⁻¹ • u, Submodule.smul_mem _ _ hu, fun n ↦ ?_⟩
  have hwn : B w (fs n) = 0 := (B.orth_symm).1 ((mem_perp_seq).1 hw n)
  have hun : B u (fs n) = U := by
    have := hcoef n
    rwa [hx, B.add_left, hwn, add_zero] at this
  rw [B.smul_left, hun, inv_mul_cancel₀ hU0]

/-! ### The reals in `bicomm γ` -/

/-- **ι into `bicomm γ`**: the reals lie in every `bicomm γ`, being symmetric and central. -/
noncomputable def iotaK (γ : D) : ℝ →+* bicomm γ :=
  (A.iota).codRestrict (bicomm γ) fun t ↦ central_mem γ (A.iota_star t) (A.iota_central t)

section Semi

variable {γ : D} {S : Set (bicomm γ)}

/-- A nonnegative real times a positive element is positive, as t = (√t)² is a square. -/
theorem pos_mul (hS : IsSemiOrdering S) {t : ℝ} (ht : 0 ≤ t) {z : bicomm γ} (hz : z ∈ S) :
    A.iotaK γ t * z ∈ S := by
  have e : A.iotaK γ t = A.iotaK γ √t * A.iotaK γ √t := by
    rw [← map_mul, Real.mul_self_sqrt ht]
  rw [e]
  exact hS.sq_mul _ _ hz

/-- Nonnegative reals are positive. -/
theorem pos_mem (hS : IsSemiOrdering S) {t : ℝ} (ht : 0 ≤ t) : A.iotaK γ t ∈ S := by
  simpa using A.pos_mul hS ht hS.one_mem

/-- Negative reals are not positive. -/
theorem neg_not (hS : IsSemiOrdering S) {t : ℝ} (ht : t < 0) : A.iotaK γ t ∉ S := by
  intro h
  have h' : -A.iotaK γ t ∈ S := by
    rw [← map_neg]; exact A.pos_mem hS (by linarith)
  have h0 := hS.anti h h'
  have : t = 0 := (A.iotaK γ).injective (by rw [h0, map_zero])
  linarith

/-- If 1 ± a are positive, so is 1 − a², as 2(1 − a²) = (1 − a)²(1 + a) + (1 + a)²(1 − a). -/
theorem one_sub_sq_pos (hS : IsSemiOrdering S) {a : bicomm γ} (h1 : 1 - a ∈ S)
    (h2 : 1 + a ∈ S) : 1 - a ^ 2 ∈ S := by
  have h2ne : (2 : bicomm γ) ≠ 0 := hS.sq_two_ne
  have hz := hS.add _ (hS.sq_mul (1 - a) _ h2) _ (hS.sq_mul (1 + a) _ h1)
  have e : 1 - a ^ 2 = A.iotaK γ 2⁻¹ *
      ((1 - a) * (1 - a) * (1 + a) + (1 + a) * (1 + a) * (1 - a)) := by
    rw [map_inv₀, map_ofNat]
    field_simp
    ring
  rw [e]
  exact A.pos_mul hS (by norm_num) hz

/-- **Step 2: the semi-ordering is Archimedean.** If S contains the lengths, then for every x
there is n with n − x ∈ S. -/
theorem arch (hS : IsSemiOrdering S) (hPS : lengthsIn B γ ⊆ S) (x : bicomm γ) :
    ∃ n : ℕ, (n : bicomm γ) - x ∈ S := by
  by_contra hn
  push Not at hn
  -- x is infinitely large: x − n ∈ S for all n
  have hx : ∀ n : ℕ, x - n ∈ S := fun n ↦ by
    have := (hS.total ((n : bicomm γ) - x)).resolve_left (hn n)
    rwa [neg_sub] at this
  have hx0 : x ≠ 0 := fun h ↦ hS.neg_one (by simpa [h] using hx 1)
  -- hence x² − N ∈ S: x² − N = (x − N)² + N((x − N) + (x − 1))
  have hsq : ∀ N : ℕ, x * x - N ∈ S := fun N ↦ by
    have := hS.add _ (hS.sq_mem (x - N)) _
      (A.pos_mul hS (t := N) (Nat.cast_nonneg N) (hS.add _ (hx N) _ (hx 1)))
    rw [map_natCast] at this
    convert this using 1
    push_cast
    ring
  -- αₘ = 2ᵐ/x²
  set u := x⁻¹ with hud
  have hu0 : u ≠ 0 := inv_ne_zero hx0
  have hux : u * u * (x * x) = 1 := by rw [hud]; field_simp
  obtain ⟨α, hα⟩ : ∃ α : ℕ → bicomm γ, ∀ m, α m = A.iotaK γ (2 ^ m) * (u * u) :=
    ⟨_, fun _ ↦ rfl⟩
  have hα2 : ∀ m, α m = 2 ^ m * (u * u) := fun m ↦ by rw [hα, map_pow, map_ofNat]
  have hαS : ∀ m, α m ∈ S := fun m ↦ by
    rw [hα]; exact A.pos_mul hS (by positivity) (hS.sq_mem u)
  have hm : ∀ m, 1 - α m ∈ S := fun m ↦ by
    have := hS.sq_mul u _ (hsq (2 ^ m))
    convert this using 1
    rw [hα2, mul_sub, hux]
    push_cast
    ring
  have hp : ∀ m, 1 + α m ∈ S := fun m ↦ hS.add _ hS.one_mem _ (hαS m)
  have hα0 : ∀ m, α m ≠ 0 := fun m ↦ by
    rw [hα2]; exact mul_ne_zero (pow_ne_zero _ hS.sq_two_ne) (mul_ne_zero hu0 hu0)
  have hα1 : ∀ m, α m ≠ 1 := fun m h ↦ by
    -- then u²(x² − (2ᵐ + 1)) = −u² ∈ S
    have h' := hS.sq_mul u _ (hsq (2 ^ m + 1))
    have e : u * u * (x * x - ((2 ^ m + 1 : ℕ) : bicomm γ)) = -(u * u) := by
      have : u * u * (x * x) - α m - u * u = -(u * u) := by rw [hux, h]; ring
      rw [← this, hα2]; push_cast; ring
    rw [e] at h'
    exact hu0 (mul_self_eq_zero.1 (hS.anti (hS.sq_mem u) h'))
  have hαm1 : ∀ m, α m ≠ -1 := fun m h ↦ hS.neg_one (h ▸ hαS m)
  have hα2' : ∀ m, 1 + α m ^ 2 ≠ 0 := fun m h ↦ hS.neg_one <| by
    rw [show (-1 : bicomm γ) = α m * α m by linear_combination -h]
    exact hS.sq_mem _
  have hL : ∀ m, 1 - α m ^ 2 ∈ S := fun m ↦ A.one_sub_sq_pos hS (hm m) (hp m)
  have hL0 : ∀ m, 1 - α m ^ 2 ≠ 0 := fun m h ↦ by
    have : (1 - α m) * (1 + α m) = 0 := by rw [← h]; ring
    rcases mul_eq_zero.1 this with h' | h'
    · exact hα1 m (sub_eq_zero.1 h').symm
    · exact hαm1 m (eq_neg_of_add_eq_zero_right h')
  -- apply step 1 in D, with U = 1/x²
  refine A.no_small (U := ((u * u : bicomm γ) : D)) (α := fun m ↦ ((α m : bicomm γ) : D))
    (fun h ↦ mul_ne_zero hu0 hu0 (Subtype.ext h)) (fun m ↦ bicomm_star (α m)) (fun m ↦ ?_)
    (fun m ↦ ?_)
  · -- 2⁻ᵐαₘ = 1/x²
    have h2 : (2 : D) ≠ 0 := two_ne A.om A.on
    have e2 : ((2 : bicomm γ) : D) = 2 := map_ofNat (bicomm γ).subtype 2
    rw [hα2]
    push_cast
    rw [e2, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero m h2), one_mul]
  · -- Lemma 4 for αₘ; the second alternative is impossible
    have hs : star ((α m : bicomm γ) : D) = α m := bicomm_star (α m)
    have c0 : ((α m : bicomm γ) : D) ≠ 0 := fun h ↦ hα0 m (Subtype.ext h)
    have c1 : ((α m : bicomm γ) : D) ≠ 1 := fun h ↦ hα1 m (Subtype.ext h)
    have cm1 : ((α m : bicomm γ) : D) ≠ -1 := fun h ↦ hαm1 m (Subtype.ext h)
    have c2 : 1 + ((α m : bicomm γ) : D) ^ 2 ≠ 0 := fun h ↦ hα2' m (Subtype.ext (by
      push_cast; exact h))
    rcases A.lemma4 hs c0 c1 cm1 c2 with ⟨a, -, ha⟩ | ⟨a, -, ha⟩
    · -- (1 − α²)·a has length 1 − α²
      refine ⟨(1 - ((α m : bicomm γ) : D) ^ 2) • a, ?_⟩
      have hL0' : 1 - ((α m : bicomm γ) : D) ^ 2 ≠ 0 := fun h ↦ hL0 m (Subtype.ext (by
        push_cast; exact h))
      rw [B.smul_left, B.smul_right, ha, star_sub, star_one, star_pow, hs,
        inv_mul_cancel₀ hL0', mul_one]
    · -- w = (1 − α⁻²)⁻¹ is a length, but −w is positive
      exfalso
      set w : bicomm γ := (1 - (α m)⁻¹ ^ 2)⁻¹ with hwd
      have hw : w ∈ S := hPS (show ((w : bicomm γ) : D) ∈ B.Lengths from ⟨a, by
        rw [ha, hwd]; push_cast; rfl⟩)
      set v : bicomm γ := (α m)⁻¹ * (α m)⁻¹ * (1 - α m ^ 2) with hvd
      have hvS : v ∈ S := hS.sq_mul _ _ (hL m)
      have hv : v = -(1 - (α m)⁻¹ ^ 2) := by
        have := hα0 m
        rw [hvd]
        field_simp
        ring
      have hv0 : v ≠ 0 := by
        rw [hvd]
        exact mul_ne_zero (mul_ne_zero (inv_ne_zero (hα0 m)) (inv_ne_zero (hα0 m))) (hL0 m)
      have hvi : v⁻¹ ∈ S := by
        have := hS.sq_mul v⁻¹ _ hvS
        rwa [mul_assoc, inv_mul_cancel₀ hv0, mul_one] at this
      have hnw : -w ∈ S := by rwa [hwd, ← inv_neg, ← hv]
      have := hS.anti hw hnw
      rw [hwd, inv_eq_zero] at this
      exact hv0 (by rw [hv, this, neg_zero])

end Semi

/-- **Solèr, Lemma 6: every symmetric scalar is central.** For symmetric γ take a semi-ordering
S of `bicomm γ` containing the lengths (`semi_lengths`). With r = sup {t ∈ ℝ : γ − ι(t) ∈ S},
d = γ − ι(r) lies between −ε and ε for every ε > 0. If d ≠ 0, `arch` applied to 1/d² gives n
with nd² − 1 ∈ S, and d² ≤ ε² for ε = 1/(n+1) makes the negative real nε² − 1 positive. So
γ = ι(r), which is central. -/
theorem symCentral : SymCentral D := by
  intro c hc y
  obtain ⟨S, hPS, hS⟩ := A.semi_lengths c
  set g : bicomm c := ⟨c, gamma_mem hc⟩
  set ι := A.iotaK c with hιd
  -- the set M = {t : ι(t) ≤ γ}
  set M : Set ℝ := {t | g - ι t ∈ S}
  have hne : M.Nonempty := by
    obtain ⟨n, hn⟩ := A.arch hS hPS (-g)
    refine ⟨-n, ?_⟩
    change g - ι (-n) ∈ S
    rw [map_neg, map_natCast]
    convert hn using 1
    ring
  have hbdd : BddAbove M := by
    obtain ⟨n, hn⟩ := A.arch hS hPS g
    refine ⟨n, fun t ht ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    apply A.neg_not hS (t := n - t) (by linarith)
    have := hS.add _ hn _ ht
    rw [map_sub, map_natCast]
    convert this using 1
    ring
  set r := sSup M
  set d := g - ι r with hdd
  -- d lies between −ε and ε
  have hd1 : ∀ ε : ℝ, 0 < ε → ι ε + d ∈ S := fun ε hε ↦ by
    obtain ⟨t, htM, hrt⟩ := exists_lt_of_lt_csSup hne (show r - ε < r by linarith)
    have := hS.add _ htM _ (A.pos_mem hS (show 0 ≤ t - r + ε by linarith))
    convert this using 1
    rw [hdd, map_add, map_sub]
    ring
  have hd2 : ∀ ε : ℝ, 0 < ε → ι ε - d ∈ S := fun ε hε ↦ by
    by_contra h
    have h' := (hS.total (ι ε - d)).resolve_left h
    have hM : r + ε ∈ M := by
      change g - ι (r + ε) ∈ S
      convert h' using 1
      rw [hdd, map_add]
      ring
    have := le_csSup hbdd hM
    linarith
  -- d = 0
  have hd0 : d = 0 := by
    by_contra hd0
    obtain ⟨n, hn⟩ := A.arch hS hPS (d⁻¹ * d⁻¹)
    -- n·d² − 1 ∈ S
    have h1 : (n : bicomm c) * (d * d) - 1 ∈ S := by
      have := hS.sq_mul d _ hn
      convert this using 1
      field_simp
    -- d² ≤ ε², with ε = 1/(n+1)
    set ε : ℝ := 1 / (n + 1) with hεd
    have hε : 0 < ε := by positivity
    have hz := hS.add _ (hS.sq_mul (ι ε - d) _ (hd1 ε hε)) _
      (hS.sq_mul (ι ε + d) _ (hd2 ε hε))
    have h2 : ι (ε * ε) - d * d ∈ S := by
      have := A.pos_mul hS (t := (2 * ε)⁻¹) (by positivity) hz
      convert this using 1
      have h2K : (2 : bicomm c) ≠ 0 := hS.sq_two_ne
      have hιε : ι ε ≠ 0 := fun h ↦ by
        have := ι.injective (h.trans (map_zero ι).symm)
        linarith
      rw [← hιd, map_mul, map_inv₀, map_mul, map_ofNat]
      field_simp
      ring
    -- together: nε² − 1 ∈ S, but it is negative
    have h3 := hS.add _ (A.pos_mul hS (t := n) (Nat.cast_nonneg n) h2) _ h1
    apply A.neg_not hS (t := n * (ε * ε) - 1) (by
      rw [hεd]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      field_simp
      nlinarith)
    convert h3 using 1
    rw [map_sub, map_mul, map_natCast, map_one]
    ring
  -- γ = ι(r) is central
  have hgr : c = A.iota r := congrArg Subtype.val (sub_eq_zero.1 hd0 : g = ι r)
  rw [hgr]
  exact A.iota_central r y

end Prestel33

end HForm

end KreinLattice
