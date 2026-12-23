import KreinLattice.Soler.PrestelBridge

/-!
# Solèr's Lemma 4: Prestel's Lemma 3.8 for a non-central symmetric α

M. P. Solèr, Comm. Algebra 23 (1995), Lemma 4 (`lemma4`): if α is symmetric, α ≠ 0 and
α² ≠ ±1, then Σ αⁿeₙ exists with length (1 − α²)⁻¹, or Σ α⁻ⁿeₙ exists with length
(1 − α⁻²)⁻¹. Unlike Prestel's Lemma 3.8, α need not be central.

* **Solèr's Corollary 6** (`no_oneSeq`, `no_Lseq`): for a sequence of mutually orthogonal vectors
  of equal length L ≠ 0, no vector in its closure has all coefficients equal to some c ≠ 0.
  This is `cor36b` on the closure, after rescaling the form by L⁻¹.
* `both_opposite`: Σ αⁿeₙ and Σ α⁻ⁿeₙ do not both exist.
* `core4`: Prestel's vector q, with the recursion for γₖ = ⟨q, eₖ⟩ and ⟨q, q⟩ = γ₀(1 − α²)⁻¹;
  `ortho_partialSum` does not need α central.
* `xi_step`, `xi_one`: Solèr's ξ = αε₀α⁻¹ε₀⁻¹ with εₖ = γₖ − αᵏ. If ξ ≠ 1, Solèr's vectors
  zₙ = Σ_{i≤2n+1} (−1)ⁱα⁻ⁱeᵢ give a splitting producing both Σ αⁿeₙ and Σ α⁻ⁿeₙ, a
  contradiction. So ξ = 1 and α commutes with every γₖ; this uses 1 + α² ≠ 0.
* `tail`: the end of Prestel's proof, using only that commutation.
* Finite sums: `seqSum`, `psum` and lemmas about them.

The hypothesis α² ≠ −1 is also in Solèr. It is needed: for a non-standard involution a
symmetric scalar can square to −1 (in ℍ with c ↦ i c* i⁻¹, j is symmetric). Where Lemma 4 is
used (Lemma 6), α² is positive for a semi-ordering, so the hypothesis holds.
-/

namespace KreinLattice

namespace HForm

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]

/-! ### Solèr's Corollary 6 -/

/-- An orthomodular form is orthomodular inside all of E. -/
theorem orthomodularIn_top {C : HForm D E} (hO : C.Orthomodular) : C.OrthomodularIn ⊤ := by
  intro X _ hX
  simp only [top_inf_eq] at hX ⊢
  have h := (hO X).sup_eq_top
  rwa [hX, sup_comm] at h

/-- **Solèr, Corollary 6 (orthonormal case).** If f is an orthonormal sequence in an
orthomodular space, no x in the closure of f has ⟨x, fₙ⟩ = 1 for all n. The closure with the
restricted form satisfies Prestel's hypothesis 3.3 for f, where this is `cor36b`. -/
theorem no_oneSeq {C : HForm D E} (hO : C.Orthomodular) {f : ℕ → E}
    (hf : C.OrthonormalSeq f) {x : E} (hx : x ∈ C.sharpClosure f) (h1 : ∀ n, C x (f n) = 1) :
    False := by
  set W := C.sharpClosure f
  have hW : ⊤ ⊓ C.perp (⊤ ⊓ C.perp W) = W := by
    simpa only [top_inf_eq] using C.sharpClosure_closed f
  have hfW : ∀ n, f n ∈ W := fun n ↦ C.mem_sharpClosure f n
  -- Prestel 3.3 for the form restricted to W, with the sequence f
  let A : Prestel33 (C.restrict W) :=
    { om := restrict_orthomodular
        (fun U hU ↦ part_orthomodular (orthomodularIn_top hO) le_top hW hU)
        (fun _ _ h ↦ aniso hO h)
      e := fun n ↦ ⟨f n, hfW n⟩
      on := ⟨fun n ↦ hf.1 n, fun i j hij ↦ hf.2 i j hij⟩
      full := by
        refine eq_top_iff.2 fun v _ ↦ ?_
        change v ∈ (C.restrict W).perp ((C.restrict W).perp _)
        refine ((C.restrict W).mem_perp).2 fun m hm ↦ ?_
        have hm' : (m : E) ∈ C.perp (Submodule.span D (Set.range f)) :=
          (mem_perp_seq (B := C)).2 fun n ↦ (mem_perp_seq (B := C.restrict W)).1 hm n
        exact (C.mem_perp).1 v.property m hm' }
  exact A.cor36b ⟨⟨x, hx⟩, fun n ↦ h1 n⟩

variable {B : HForm D E}

/-- **Solèr, Corollary 6 (equal lengths).** If f is a sequence of mutually orthogonal vectors
with ⟨fₙ, fₙ⟩ = L ≠ 0, no x in the closure of f has ⟨x, fₙ⟩ = c ≠ 0 for all n.

The form [x, y] = ⟨x, y⟩L⁻¹ (`rescaleForm`) has the same orthogonal complements, so it is
orthomodular and f is orthonormal for it; and [Lc⁻¹x, fₙ] = 1 contradicts `no_oneSeq`. -/
theorem no_Lseq (hO : B.Orthomodular) {f : ℕ → E} {L : D} (hL0 : L ≠ 0)
    (hfL : ∀ n, B (f n) (f n) = L) (hfo : ∀ i j, i ≠ j → B (f i) (f j) = 0)
    {x : E} (hx : x ∈ B.sharpClosure f) {c : D} (hc0 : c ≠ 0) (hc : ∀ n, B x (f n) = c) :
    False := by
  have hL : star L = L := by rw [← hfL 0]; exact (B.herm' _ _).symm
  have hperp := rescale_perp (B := B) hL hL0
  refine @no_oneSeq D E _ (rescaleStar hL hL0) _ _ (rescaleForm B hL hL0) ?_ f ?_
    ((L * c⁻¹) • x) ?_ ?_
  · -- same complements, hence orthomodular
    intro U
    rw [hperp, hperp]
    exact hO U
  · -- f is orthonormal for the new form
    refine ⟨fun n ↦ ?_, fun i j hij ↦ ?_⟩
    · change B (f n) (f n) * L⁻¹ = 1
      rw [hfL, mul_inv_cancel₀ hL0]
    · change B (f i) (f j) * L⁻¹ = 0
      rw [hfo i j hij, zero_mul]
  · -- Lc⁻¹·x lies in the (same) closure
    unfold sharpClosure
    rw [hperp, hperp]
    exact Submodule.smul_mem _ _ hx
  · -- all coefficients are 1
    intro n
    change B ((L * c⁻¹) • x) (f n) * L⁻¹ = 1
    rw [B.smul_left, hc, mul_assoc L, inv_mul_cancel₀ hc0, mul_one, mul_inv_cancel₀ hL0]

namespace Prestel33

variable (A : Prestel33 B)

/-- **Σ αⁿeₙ and Σ α⁻ⁿeₙ do not both exist** for symmetric α ≠ 0 (end of Solèr's Lemma 4).

Suppose u = Σ αⁿeₙ and w = Σ α⁻ⁿeₙ exist, and let L = ⟨u, u⟩ ≠ 0. With mutually orthogonal
copies Tₘ of E (`cor36a`) put hₙ = Tₙ₊₁(u − αⁿeₙ) (length L − α²ⁿ), e′ₙ = T₀(eₙ) and
fₙ = hₙ + αⁿe′ₙ: these are mutually orthogonal of length L. Then w′ = T₀(w) has
⟨w′, fₖ⟩ = 1, and so has its component in the closure of f, contradicting `no_Lseq`. -/
theorem both_opposite {α : D} (hα : star α = α) (h0 : α ≠ 0) {u w : E}
    (hu : ∀ n, B u (A.e n) = α ^ n) (hw : ∀ n, B w (A.e n) = α⁻¹ ^ n) : False := by
  have hst : ∀ n, star (α ^ n) = α ^ n := fun n ↦ by rw [star_pow, hα]
  -- L = ⟨u, u⟩ ≠ 0, since u ≠ 0
  have hu0 : u ≠ 0 := fun h ↦ by
    have := hu 0
    rw [h, B.zero_left, pow_zero] at this
    exact zero_ne_one this
  have hL0 : B u u ≠ 0 := fun h ↦ hu0 (aniso A.om h)
  -- ⟨eₙ, u⟩ = αⁿ
  have hu' : ∀ n, B (A.e n) u = α ^ n := fun n ↦ by rw [B.herm', hu, hst]
  -- the length of u − αⁿeₙ is L − αⁿαⁿ
  have hlen : ∀ n, B (u - α ^ n • A.e n) (u - α ^ n • A.e n) = B u u - α ^ n * α ^ n := by
    intro n
    rw [B.sub_left, B.sub_right', B.sub_right', B.smul_left, B.smul_left, B.smul_right,
      B.smul_right, hu, hu', A.on.1, hst, one_mul]
    abel
  -- mutually orthogonal copies
  obtain ⟨T, hT, hTo⟩ := A.cor36a
  set h : ℕ → E := fun n ↦ T (n + 1) (u - α ^ n • A.e n) with hh
  set e' : ℕ → E := fun n ↦ T 0 (A.e n) with he'
  set f : ℕ → E := fun n ↦ h n + α ^ n • e' n with hf
  -- the sequence f: mutually orthogonal, length L
  have hhe : ∀ i j, B (h i) (e' j) = 0 := fun i j ↦ hTo (i + 1) 0 (by omega) _ _
  have heh : ∀ i j, B (e' i) (h j) = 0 := fun i j ↦ hTo 0 (j + 1) (by omega) _ _
  have hT' : ∀ m z w, B (T m z) (T m w) = B z w := fun m ↦ hT m
  have hfL : ∀ n, B (f n) (f n) = B u u := by
    intro n
    simp only [hf, B.add_left, B.add_right, B.smul_left, B.smul_right, hhe, heh]
    simp only [hh, he']
    rw [hT', hT', hlen, A.on.1, hst]
    simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul]
    abel
  have hfo : ∀ i j, i ≠ j → B (f i) (f j) = 0 := by
    intro i j hij
    simp only [hf, B.add_left, B.add_right, B.smul_left, B.smul_right, hhe, heh]
    simp only [hh, he']
    rw [hTo (i + 1) (j + 1) (by omega), hT', A.on.2 i j hij]
    simp only [zero_mul, mul_zero, add_zero]
  -- w′ = T₀(w) has coefficient 1 against every fₖ
  have hw1 : ∀ k, B (T 0 w) (f k) = 1 := by
    intro k
    simp only [hf, B.add_right, B.smul_right]
    simp only [hh, he']
    rw [hTo 0 (k + 1) (by omega), hT', hw, hst, zero_add, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero k h0)]
  -- split w′ along the closure of f
  obtain ⟨a, ha, b, hb, hab⟩ := split A.om (Submodule.span D (Set.range f)) (T 0 w)
  have hb0 : ∀ k, B b (f k) = 0 := fun k ↦
    (B.orth_symm).1 ((mem_perp_seq).1 hb k)
  refine no_Lseq A.om hL0 hfL hfo ha one_ne_zero fun k ↦ ?_
  have := hw1 k
  rwa [hab, B.add_left, hb0, add_zero] at this

/-- **The core of Prestel 3.8 / Solèr 4, without centrality.** For symmetric α ≠ ±1 there is
a q (Prestel's q, Solèr's a) with ⟨q, q⟩ = γ₀(1 − α²)⁻¹, where γₖ = ⟨q, eₖ⟩, and
γₖ₊₁αᵏ⁺¹ − γₖαᵏ⁺² = (−1)ᵏ(1 − γ₀). Same proof as `lemma38`; `ortho_partialSum` needs no
central α. The length comes from q = (1 − α²)⁻¹e₀ − p with p ⊥ q. -/
theorem core4 {α : D} (hα : star α = α) (h1 : α ≠ 1) (hm1 : α ≠ -1) :
    ∃ q : E, B q q = B q (A.e 0) * (1 - α ^ 2)⁻¹ ∧
      ∀ k, B q (A.e (k + 1)) * α ^ (k + 1) - B q (A.e k) * α ^ (k + 2) =
        (-1) ^ k * (1 - B q (A.e 0)) := by
  have hst : ∀ k, star (α ^ k) = α ^ k := fun k ↦ by rw [star_pow, hα]
  have hc2 := one_sub_sq h1 hm1
  let Av : ℕ → E := fun k ↦ partialSum A.e α (k + 1) - α ^ 2 • partialSum A.e α k
  let bv : ℕ → E := fun m ↦ Av (2 * m + 1) - A.e 0
  have hort : ∀ k l, k ≠ l → B (Av k) (Av l - A.e 0) = 0 :=
    fun k l h ↦ ortho_partialSum A.on hst k l h
  have hAperp : ∀ k, Even k → Av k ∈ B.perp (Submodule.span D (Set.range bv)) := fun k hk ↦
    (mem_perp_seq).2 fun m ↦ (B.orth_symm).1
      (hort k (2 * m + 1) fun h ↦ (Nat.not_even_iff_odd.2 ⟨m, h⟩) hk)
  obtain ⟨p, hp, q, hq, hpq⟩ :=
    split A.om (Submodule.span D (Set.range bv)) ((1 - α ^ 2)⁻¹ • A.e 0)
  have hqe : q = (1 - α ^ 2)⁻¹ • A.e 0 - p := eq_sub_of_add_eq' hpq.symm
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
  have hDe : ∀ k, Even k →
      B q (partialSum A.e α (k + 1)) - B q (partialSum A.e α k) * α ^ 2 = 1 := by
    intro k hk
    have hpA : B p (Av k) = 0 := (B.orth_symm).1 ((B.mem_perp).1 hp _ (hAperp k hk))
    have he0 : B (A.e 0) (Av k) = 1 - α ^ 2 := by
      change B (A.e 0) (partialSum A.e α (k + 1) - α ^ 2 • partialSum A.e α k) = _
      rw [B.sub_right', B.smul_right, hBe0, hBe0, hst, one_mul]
    rw [← hqA k, hqe, B.sub_left, B.smul_left, hpA, he0, sub_zero, inv_mul_cancel₀ hc2]
  have hDo : ∀ k, Odd k →
      B q (partialSum A.e α (k + 1)) - B q (partialSum A.e α k) * α ^ 2 = B q (A.e 0) := by
    rintro k ⟨m, rfl⟩
    have h' := (B.orth_symm).1 ((mem_perp_seq).1 hq m)
    change B q (Av (2 * m + 1) - A.e 0) = 0 at h'
    rwa [B.sub_right', sub_eq_zero, hqA] at h'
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
  refine ⟨q, ?_, R⟩
  -- the length: ⟨q, p⟩ = 0, so ⟨q, q⟩ = ⟨q, (1 − α²)⁻¹e₀⟩
  have hqp : B q p = 0 := (B.mem_perp).1 hp q hq
  have e1 : B q q = B q ((1 - α ^ 2)⁻¹ • A.e 0 - p) := by rw [← hqe]
  rw [e1, B.sub_right', B.smul_right, hqp, sub_zero, star_inv₀, star_sub, star_one, star_pow,
    hα]

end Prestel33

/-! ### Solèr's ξ -/

omit [StarRing D] in
/-- **Solèr's ξ.** If the error terms εₖ satisfy εₖ₊₁αᵏ⁺¹ − εₖαᵏ⁺² = (−1)ᵏ⁺¹ε₀ and ε₀ ≠ 0,
then ξ = αε₀α⁻¹ε₀⁻¹ satisfies ξεₙα = αεₙ for all n.

By induction: for n = 0, ξε₀α = αε₀. For the step multiply on the right by P = αᵏ⁺¹, which
commutes with α; the recursion reads εₖ₊₁P = εₖPα + sε₀ with s = (−1)ᵏ⁺¹ central. -/
theorem xi_step {α : D} {ε : ℕ → D} (h0 : α ≠ 0) (hε0 : ε 0 ≠ 0)
    (hrec : ∀ k, ε (k + 1) * α ^ (k + 1) - ε k * α ^ (k + 2) = (-1) ^ (k + 1) * ε 0) :
    ∀ n, α * ε 0 * α⁻¹ * (ε 0)⁻¹ * ε n * α = α * ε n := by
  set ξ := α * ε 0 * α⁻¹ * (ε 0)⁻¹ with hξ
  have base : ξ * ε 0 * α = α * ε 0 := by
    rw [hξ, mul_assoc _ (ε 0)⁻¹, inv_mul_cancel₀ hε0, mul_one, mul_assoc, inv_mul_cancel₀ h0,
      mul_one]
  intro n
  induction n with
  | zero => exact base
  | succ k ih =>
    set P := α ^ (k + 1) with hPd
    set s : D := (-1) ^ (k + 1) with hsd
    have hP : α * P = P * α := (Commute.self_pow α (k + 1)).eq
    have hs : ∀ x : D, s * x = x * s := fun x ↦ ((Commute.neg_one_left x).pow_left (k + 1)).eq
    have hα2 : α ^ (k + 2) = P * α := pow_succ α (k + 1)
    have r : ε (k + 1) * P = ε k * P * α + s * ε 0 := by
      have hk := hrec k
      rw [← hPd, hα2, ← hsd] at hk
      rw [mul_assoc (ε k) P α]
      linear_combination (norm := abel) hk
    apply mul_right_cancel₀ (pow_ne_zero (k + 1) h0)
    rw [← hPd]
    calc ξ * ε (k + 1) * α * P = ξ * (ε (k + 1) * P) * α := by
          rw [mul_assoc (ξ * ε (k + 1)), hP, ← mul_assoc, mul_assoc ξ]
      _ = ξ * ε k * α * P * α + s * (ξ * ε 0 * α) := by
          have t1 : ξ * (ε k * P * α) * α = ξ * ε k * α * P * α := by
            rw [mul_assoc (ε k) P α, ← hP]
            simp only [mul_assoc]
          have t2 : ξ * (s * ε 0) * α = s * (ξ * ε 0 * α) := by
            rw [← mul_assoc ξ s, ← hs ξ]
            simp only [mul_assoc]
          rw [r, mul_add, add_mul, t1, t2]
      _ = α * ε k * P * α + s * (α * ε 0) := by rw [ih, base]
      _ = α * (ε (k + 1) * P) := by
          rw [r, mul_add, ← mul_assoc α s, ← hs α]
          simp only [mul_assoc]
      _ = α * ε (k + 1) * P := by rw [mul_assoc]

/-! ### Finite sums -/

/-- The finite sum c₀e₀ + c₁e₁ + … + cₖeₖ. -/
def seqSum (e : ℕ → E) (c : ℕ → D) : ℕ → E
  | 0 => c 0 • e 0
  | k + 1 => seqSum e c k + c (k + 1) • e (k + 1)

omit [StarRing D] in
/-- The partial sum g₀ + g₁ + … + gₖ in D. -/
def psum (g : ℕ → D) : ℕ → D
  | 0 => g 0
  | k + 1 => psum g k + g (k + 1)

omit [StarRing D] in
/-- A partial sum up to k depends only on the terms up to k. -/
theorem psum_ext {g h : ℕ → D} {k : ℕ} (hgh : ∀ i ≤ k, g i = h i) : psum g k = psum h k := by
  induction k with
  | zero => exact hgh 0 le_rfl
  | succ k ih =>
    change psum g k + g (k + 1) = psum h k + h (k + 1)
    rw [ih fun i hi ↦ hgh i (by omega), hgh (k + 1) le_rfl]

omit [StarRing D] in
/-- Partial sums are additive. -/
theorem psum_add (g h : ℕ → D) (k : ℕ) :
    psum (fun i ↦ g i + h i) k = psum g k + psum h k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change psum (fun i ↦ g i + h i) k + (g (k + 1) + h (k + 1)) =
      psum g k + g (k + 1) + (psum h k + h (k + 1))
    rw [ih]
    abel

omit [StarRing D] in
/-- If all terms up to k vanish, so does the partial sum. -/
theorem psum_zero {g : ℕ → D} {k : ℕ} (h : ∀ i ≤ k, g i = 0) : psum g k = 0 := by
  induction k with
  | zero => exact h 0 le_rfl
  | succ k ih =>
    change psum g k + g (k + 1) = 0
    rw [ih fun i hi ↦ h i (by omega), h (k + 1) le_rfl, add_zero]

omit [StarRing D] in
/-- If the terms before 2n vanish, the sum up to 2n + 1 is the sum of the last two terms. -/
theorem psum_pair {g : ℕ → D} {n : ℕ} (h : ∀ i < 2 * n, g i = 0) :
    psum g (2 * n + 1) = g (2 * n) + g (2 * n + 1) := by
  cases n with
  | zero => rfl
  | succ n =>
    change psum g (2 * n + 1) + g (2 * n + 1 + 1) + g (2 * n + 1 + 1 + 1) = _
    rw [psum_zero fun i hi ↦ h i (by omega), zero_add]
    rfl

omit [StarRing D] in
/-- The alternating sum y − y + y − … − y with 2m + 2 terms is 0. -/
theorem psum_alt (y : D) (m : ℕ) : psum (fun i ↦ (-1) ^ i * y) (2 * m + 1) = 0 := by
  induction m with
  | zero =>
    change (-1) ^ 0 * y + (-1) ^ 1 * y = 0
    rw [pow_zero, pow_one, one_mul, neg_one_mul, add_neg_cancel]
  | succ m ih =>
    change psum (fun i ↦ (-1) ^ i * y) (2 * m + 1) + (-1) ^ (2 * m + 1 + 1) * y +
      (-1) ^ (2 * m + 1 + 1 + 1) * y = 0
    rw [ih, zero_add, pow_succ ((-1 : D)) (2 * m + 1 + 1), mul_neg_one, neg_mul, add_neg_cancel]

omit [StarRing D] in
/-- The truncated alternating sum (terms (−1)ⁱ up to 2n + 1, then 0) vanishes up to any odd
index. -/
theorem psum_alt_cap (n m : ℕ) :
    psum (fun i ↦ if i ≤ 2 * n + 1 then (-1 : D) ^ i else 0) (2 * m + 1) = 0 := by
  induction m with
  | zero =>
    change (if 0 ≤ 2 * n + 1 then (-1 : D) ^ 0 else 0) +
      (if 1 ≤ 2 * n + 1 then (-1 : D) ^ 1 else 0) = 0
    rw [ite_eq_left (by omega), ite_eq_left (by omega), pow_zero, pow_one, add_neg_cancel]
  | succ m ih =>
    change psum (fun i ↦ if i ≤ 2 * n + 1 then (-1 : D) ^ i else 0) (2 * m + 1) +
      (if 2 * m + 1 + 1 ≤ 2 * n + 1 then (-1 : D) ^ (2 * m + 1 + 1) else 0) +
      (if 2 * m + 1 + 1 + 1 ≤ 2 * n + 1 then (-1 : D) ^ (2 * m + 1 + 1 + 1) else 0) = 0
    rw [ih, zero_add]
    by_cases hm : m + 1 ≤ n
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), pow_succ ((-1 : D)) (2 * m + 1 + 1),
        mul_neg_one, add_neg_cancel]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- Coefficients of a finite sum: ⟨Σ cᵢeᵢ, eⱼ⟩ = cⱼ if j ≤ k, and 0 otherwise. -/
theorem seqSum_coef {e : ℕ → E} {B : HForm D E} (he : B.OrthonormalSeq e) (c : ℕ → D)
    (k j : ℕ) :
    B (seqSum e c k) (e j) = if j ≤ k then c j else 0 := by
  induction k with
  | zero =>
    change B (c 0 • e 0) (e j) = _
    rw [B.smul_left]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [he.1, ite_eq_left le_rfl, mul_one]
    · rw [he.2 0 j (by omega), ite_eq_right (by omega), mul_zero]
  | succ k ih =>
    change B (seqSum e c k + c (k + 1) • e (k + 1)) (e j) = _
    rw [B.add_left, B.smul_left, ih]
    rcases lt_trichotomy j (k + 1) with h | rfl | h
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), he.2 (k + 1) j (by omega), mul_zero,
        add_zero]
    · rw [ite_eq_right (by omega), ite_eq_left le_rfl, he.1, mul_one, zero_add]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), he.2 (k + 1) j (by omega), mul_zero,
        add_zero]

/-- ⟨x, Σ cᵢeᵢ⟩ = Σ ⟨x, eᵢ⟩cᵢ*. -/
theorem right_seqSum {B : HForm D E} (e : ℕ → E) (c : ℕ → D) (x : E) (k : ℕ) :
    B x (seqSum e c k) = psum (fun i ↦ B x (e i) * star (c i)) k := by
  induction k with
  | zero => exact B.smul_right _ _ _
  | succ k ih =>
    change B x (seqSum e c k + c (k + 1) • e (k + 1)) = _
    rw [B.add_right, B.smul_right, ih]
    rfl

namespace Prestel33

variable (A : Prestel33 B)

/-- **ξ = 1** (the heart of Solèr's Lemma 4). If γ₀ = ⟨q, e₀⟩ ≠ 1 and 1 + α² ≠ 0, then α
commutes with every coefficient γₙ = ⟨q, eₙ⟩.

With εₙ = γₙ − αⁿ and ξ = αε₀α⁻¹ε₀⁻¹ we have ξεₙα = αεₙ (`xi_step`), so it suffices that
ξ = 1. Suppose ξ ≠ 1.
* v = (ξ − 1)⁻¹(ξq − αs − e₀), with s the shifted q, has coefficients αⁿ + (−1)ⁿνα⁻ⁿ with
  ν = (ξ − 1)⁻¹ξε₀ ≠ 0.
* zₙ = Σ_{i≤2n+1} (−1)ⁱα⁻ⁱeᵢ is orthogonal to x₂ₘ₊₁ = Σ_{i≤2m+1} αⁱeᵢ.
* Split v = a + b with b ⊥ all zₙ and a ⊥ all x₂ₘ₊₁, and write ⟨b, eᵢ⟩ = αⁱ + δᵢ. The two
  conditions give δ₂ₙα⁻²ⁿ − δ₂ₙ₊₁α⁻²ⁿ⁻¹ = 0 and δ₂ₙα²ⁿ + δ₂ₙ₊₁α²ⁿ⁺¹ = 0, hence
  δ₂ₙ(1 + α²) = 0, so all δᵢ vanish.
* Then b = Σ αⁿeₙ and a yields Σ α⁻ⁿeₙ, contradicting `both_opposite`. -/
theorem xi_one {α : D} (hα : star α = α) (h0 : α ≠ 0) (h2 : 1 + α ^ 2 ≠ 0) {q : E}
    (R : ∀ k, B q (A.e (k + 1)) * α ^ (k + 1) - B q (A.e k) * α ^ (k + 2) =
      (-1) ^ k * (1 - B q (A.e 0)))
    (hg0 : B q (A.e 0) ≠ 1) : ∀ n, B q (A.e n) * α = α * B q (A.e n) := by
  -- the error terms εₙ = γₙ − αⁿ
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ → D, ∀ n, ε n = B q (A.e n) - α ^ n := ⟨_, fun _ ↦ rfl⟩
  have hγ : ∀ n, B q (A.e n) = ε n + α ^ n := fun n ↦ by rw [hε]; abel
  have hε00 : ε 0 ≠ 0 := by rw [hε, pow_zero, sub_ne_zero]; exact hg0
  have hrec : ∀ k, ε (k + 1) * α ^ (k + 1) - ε k * α ^ (k + 2) = (-1) ^ (k + 1) * ε 0 := by
    intro k
    have hp : α ^ (k + 1) * α ^ (k + 1) = α ^ k * α ^ (k + 2) := by
      rw [← pow_add, ← pow_add, show k + 1 + (k + 1) = k + (k + 2) by omega]
    have hs : (-1 : D) ^ (k + 1) * ε 0 = (-1) ^ k * (1 - B q (A.e 0)) := by
      rw [hε 0, pow_zero, pow_succ, mul_neg_one, neg_mul, ← mul_neg, neg_sub]
    rw [hs, hε, hε, sub_mul, sub_mul]
    linear_combination (norm := abel) R k - hp
  have hxs := xi_step h0 hε00 hrec
  obtain ⟨ξ, hξd⟩ : ∃ ξ : D, ξ = α * ε 0 * α⁻¹ * (ε 0)⁻¹ := ⟨_, rfl⟩
  rw [← hξd] at hxs
  by_cases hξ : ξ = 1
  · -- ξ = 1: α commutes with every εₙ, hence with every γₙ
    intro n
    have h := hxs n
    rw [hξ, one_mul] at h
    rw [hγ, add_mul, mul_add, h, (Commute.self_pow α n).eq]
  exfalso
  have hξ1 : ξ - 1 ≠ 0 := sub_ne_zero.2 hξ
  have hξ0 : ξ ≠ 0 := by
    rw [hξd]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h0 hε00) (inv_ne_zero h0)) (inv_ne_zero hε00)
  -- β = α⁻¹
  have hab : ∀ m, α ^ m * α⁻¹ ^ m = 1 := fun m ↦ by
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero m h0)]
  have hba : ∀ m, α⁻¹ ^ m * α ^ m = 1 := fun m ↦ by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero m h0)]
  have hsc : ∀ (m : ℕ) (x : D), (-1 : D) ^ m * x = x * (-1) ^ m := fun m x ↦
    ((Commute.neg_one_left x).pow_left m).eq
  -- εₖ₊₁ = εₖα + (−1)ᵏ⁺¹ε₀α⁻⁽ᵏ⁺¹⁾
  have eps : ∀ k, ε (k + 1) = ε k * α + (-1) ^ (k + 1) * ε 0 * α⁻¹ ^ (k + 1) := by
    intro k
    apply mul_right_cancel₀ (pow_ne_zero (k + 1) h0)
    rw [add_mul, mul_assoc (ε k), ← pow_succ', mul_assoc _ (α⁻¹ ^ (k + 1)), hba, mul_one]
    linear_combination (norm := abel) hrec k
  -- the vector v
  obtain ⟨ν, hνd⟩ : ∃ ν : D, ν = (ξ - 1)⁻¹ * ξ * ε 0 := ⟨_, rfl⟩
  have hν : (ξ - 1) * ν = ξ * ε 0 := by
    rw [hνd, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hξ1, one_mul]
  have hν0 : ν ≠ 0 := by
    rw [hνd]; exact mul_ne_zero (mul_ne_zero (inv_ne_zero hξ1) hξ0) hε00
  obtain ⟨sv, hs0, hs, -⟩ := A.seq_shift q
  set v := (ξ - 1)⁻¹ • (ξ • q - α • sv - A.e 0) with hvd
  have hv : ∀ n, B v (A.e n) = α ^ n + (-1) ^ n * ν * α⁻¹ ^ n := by
    intro n
    rw [hvd, B.smul_left, B.sub_left, B.sub_left, B.smul_left, B.smul_left]
    cases n with
    | zero =>
      rw [hs0, A.on.1, hγ 0, pow_zero, pow_zero, pow_zero, mul_zero, sub_zero, one_mul, mul_one]
      have e1 : ξ * (ε 0 + 1) - 1 = ξ * ε 0 + (ξ - 1) := by noncomm_ring
      rw [e1, mul_add, inv_mul_cancel₀ hξ1, hνd, ← mul_assoc]
      abel
    | succ k =>
      rw [hs k, A.on.2 0 (k + 1) (by omega), sub_zero, hγ, hγ, eps k]
      have t : (ξ - 1) * ((-1) ^ (k + 1) * ν * α⁻¹ ^ (k + 1)) =
          (-1) ^ (k + 1) * (ξ * ε 0) * α⁻¹ ^ (k + 1) := by
        rw [← mul_assoc, ← mul_assoc, ← hsc, mul_assoc ((-1) ^ (k + 1)), hν]
      have ts : ξ * ((-1) ^ (k + 1) * ε 0 * α⁻¹ ^ (k + 1)) =
          (-1) ^ (k + 1) * (ξ * ε 0) * α⁻¹ ^ (k + 1) := by
        rw [← mul_assoc, ← mul_assoc, ← hsc (k + 1) ξ, mul_assoc ((-1) ^ (k + 1)) ξ]
      have key : ξ * (ε k * α + (-1) ^ (k + 1) * ε 0 * α⁻¹ ^ (k + 1) + α ^ (k + 1)) -
          α * (ε k + α ^ k) =
          (ξ - 1) * (α ^ (k + 1) + (-1) ^ (k + 1) * ν * α⁻¹ ^ (k + 1)) := by
        rw [mul_add (ξ - 1), t, mul_add, mul_add, ← mul_assoc ξ (ε k) α, hxs k, ts, mul_add,
          ← pow_succ', sub_mul, one_mul]
        abel
      rw [key, ← mul_assoc, inv_mul_cancel₀ hξ1, one_mul]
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

/-- **The end of Prestel's proof**, assuming only that α commutes with the coefficients
γₖ = ⟨q, eₖ⟩ (given by `xi_one`). If γ₀ ≠ 1 then Σ α⁻ⁿeₙ exists: the recursion gives
γₖ₊₁ − αγₖ = −(1 − γ₀)(−α⁻¹)ᵏ⁺¹, so e₀ − (1 − γ₀)⁻¹((q − γ₀e₀) − α·s) has coefficients
(−α⁻¹)ⁿ, and a sign change turns these into α⁻ⁿ. -/
theorem tail {α : D} (h0 : α ≠ 0) {q : E}
    (R : ∀ k, B q (A.e (k + 1)) * α ^ (k + 1) - B q (A.e k) * α ^ (k + 2) =
      (-1) ^ k * (1 - B q (A.e 0)))
    (hcom : ∀ n, B q (A.e n) * α = α * B q (A.e n)) (hg0 : B q (A.e 0) ≠ 1) :
    ∃ a : E, ∀ n, B a (A.e n) = α⁻¹ ^ n := by
  obtain ⟨s, hs0, hs, -⟩ := A.seq_shift q
  have hne : 1 - B q (A.e 0) ≠ 0 := sub_ne_zero.2 (Ne.symm hg0)
  have hβα : -α⁻¹ * α = -1 := by rw [neg_mul, inv_mul_cancel₀ h0]
  have T : ∀ k, B q (A.e (k + 1)) - α * B q (A.e k) =
      -(1 - B q (A.e 0)) * (-α⁻¹) ^ (k + 1) := fun k ↦ by
    apply mul_right_cancel₀ (pow_ne_zero (k + 1) h0)
    have hp : (-α⁻¹) ^ (k + 1) * α ^ (k + 1) = (-1) ^ (k + 1) := by
      rw [← ((Commute.refl α).inv_left₀.neg_left).mul_pow, hβα]
    rw [sub_mul, ← hcom k, mul_assoc (B q (A.e k)), ← pow_succ',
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
  obtain ⟨z', hz'⟩ := A.sign_alt hz
  refine ⟨z', fun n ↦ ?_⟩
  rw [hz', ← ((Commute.neg_one_right _).neg_left).mul_pow, neg_mul_neg, mul_one]

/-- **One half of Lemma 4.** Either Σ αⁿeₙ exists with length (1 − α²)⁻¹, or Σ α⁻ⁿeₙ exists.
Take q from `core4`: if γ₀ = 1 then q = Σ αⁿeₙ with the right length; otherwise α commutes with
the γₖ (`xi_one`) and `tail` gives Σ α⁻ⁿeₙ. -/
theorem one_side {α : D} (hα : star α = α) (h0 : α ≠ 0) (h1 : α ≠ 1) (hm1 : α ≠ -1)
    (h2 : 1 + α ^ 2 ≠ 0) :
    (∃ a : E, (∀ n, B a (A.e n) = α ^ n) ∧ B a a = (1 - α ^ 2)⁻¹) ∨
      ∃ a : E, ∀ n, B a (A.e n) = α⁻¹ ^ n := by
  obtain ⟨q, hqq, R⟩ := A.core4 hα h1 hm1
  by_cases hg0 : B q (A.e 0) = 1
  · left
    refine ⟨q, fun n ↦ ?_, by rw [hqq, hg0, one_mul]⟩
    induction n with
    | zero => rw [hg0, pow_zero]
    | succ n ih =>
      have r := R n
      rw [hg0, sub_self, mul_zero, ih, sub_eq_zero, ← pow_add,
        show n + (n + 2) = (n + 1) + (n + 1) by omega, pow_add α (n + 1) (n + 1)] at r
      exact mul_right_cancel₀ (pow_ne_zero (n + 1) h0) r
  · right
    exact A.tail h0 R (A.xi_one hα h0 h2 R hg0) hg0

/-- **Solèr, Lemma 4.** If α is symmetric (not necessarily central), α ≠ 0 and α² ≠ ±1, then
Σ αⁿeₙ exists with length (1 − α²)⁻¹, or Σ α⁻ⁿeₙ exists with length (1 − α⁻²)⁻¹.

Apply `one_side` to α and to α⁻¹. If neither gives the length, then Σ α⁻ⁿeₙ and Σ αⁿeₙ both
exist, contradicting `both_opposite`. -/
theorem lemma4 {α : D} (hα : star α = α) (h0 : α ≠ 0) (h1 : α ≠ 1) (hm1 : α ≠ -1)
    (h2 : 1 + α ^ 2 ≠ 0) :
    (∃ a : E, (∀ n, B a (A.e n) = α ^ n) ∧ B a a = (1 - α ^ 2)⁻¹) ∨
      ∃ a : E, (∀ n, B a (A.e n) = α⁻¹ ^ n) ∧ B a a = (1 - α⁻¹ ^ 2)⁻¹ := by
  have hβ : star α⁻¹ = α⁻¹ := by rw [star_inv₀, hα]
  have hβ0 : α⁻¹ ≠ 0 := inv_ne_zero h0
  have hβ1 : α⁻¹ ≠ 1 := fun h ↦ h1 (inv_eq_one.1 h)
  have hβm1 : α⁻¹ ≠ -1 := fun h ↦ hm1 (by rw [← inv_inv α, h, inv_neg, inv_one])
  have hβ2 : 1 + α⁻¹ ^ 2 ≠ 0 := fun h ↦ h2 <| by
    have e : α ^ 2 * (1 + α⁻¹ ^ 2) = α ^ 2 + 1 := by
      rw [mul_add, mul_one, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 h0)]
    rw [h, mul_zero] at e
    rw [add_comm, ← e]
  rcases A.one_side hα h0 h1 hm1 h2 with h | ⟨w, hw⟩
  · exact Or.inl h
  rcases A.one_side hβ hβ0 hβ1 hβm1 hβ2 with h | ⟨u, hu⟩
  · exact Or.inr h
  exact (A.both_opposite hα h0 (u := u) (w := w) (fun n ↦ by rw [hu, inv_inv]) hw).elim

end Prestel33

end HForm

end KreinLattice
