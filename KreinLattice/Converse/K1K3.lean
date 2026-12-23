import KreinLattice.Converse.Atoms
import KreinLattice.Form.HHarmBridge
import KreinLattice.Soler.PrestelBasic

/-!
# The converse, part 2: K1 and K3 in `L(E)`

For a space `E` with a non-degenerate hermitian form, the lattice `L(E)` of closed subspaces
(`M′′ = M`) is a `RelLattice` with (A) and (I) (`Converse.Atoms`). This file adds two of the
three Krein axioms:

* **K1** (`k1`): if the form is anisotropic on `P` (`⟨x, x⟩ = 0` only for `x = 0`), then
  `P ⋏ P′ = 0`.
* **K3** (`k3`): a Solèr sequence of vectors (`SolerSeqVec`: mutually orthogonal `eₙ ≠ 0` in `P`
  of equal length `λ ≠ 0`) gives a Solèr sequence in the lattice, with `aₙ = D eₙ` and
  `cₙ = D (eₙ + eₙ₊₁)`. The harmonic conjugate of `cₙ` is `D (eₙ − eₙ₊₁)` (`harm_vector`, with
  `L(E)` as its own coordinatization `ident`), which equals `cₙ′ ⋏ (aₙ ⋎ aₙ₊₁)`
  (`harm_point`); `harm_indep` makes this independent of the auxiliary points.
* For this `L(E)` needs **`DimThree`** (`dimThree`): four mutually orthogonal non-isotropic
  atoms never lie in one plane (as in `KreinLatticeK3.dimThree`).

K2 (the orthomodular law below `P` and `P′`) is in `Converse.K2`.
-/

namespace KreinLattice.HForm

open RelLattice

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable (B : HForm D E) (hN : B.NonDegenerate)

/-! ### Points -/

/-- The join of two points is the sum of the lines: `D u ⋎ D v = D u + D v`. -/
theorem join_point_point (u v : E) :
    (@RelLattice.join _ (B.relLattice hN) (B.point hN u) (B.point hN v)).val = D ∙ u ⊔ D ∙ v :=
  B.join_point_val (B.point hN u) v

/-- Two points differ if `v` is not a multiple of `u`. -/
theorem point_ne {u v : E} (h : ∀ d : D, v ≠ d • u) : B.point hN u ≠ B.point hN v := by
  intro he
  have hv : v ∈ D ∙ u := by
    have : v ∈ (B.point hN v).val := Submodule.mem_span_singleton_self v
    rwa [← he] at this
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hv
  exact h d hd.symm

/-- The points of `u` and `v ≠ 0` differ if some `w` has `B w u ≠ 0` and `B w v = 0`. -/
theorem point_ne_of_inner {u v w : E} (hwu : B w u ≠ 0) (hwv : B w v = 0) (hv : v ≠ 0) :
    B.point hN u ≠ B.point hN v := B.point_ne hN fun d hd ↦ by
  rw [hd, B.smul_right] at hwv
  rcases mul_eq_zero.1 hwv with h0 | h0
  · exact hwu h0
  · rw [star_eq_zero] at h0
    exact hv (by rw [hd, h0, zero_smul])

/-- If `⟨u, v⟩ = 0`, then `D u` lies below `vᗮ`. -/
theorem point_orth {u v : E} (h : B u v = 0) :
    D ∙ u ≤ B.perp (D ∙ v) := by
  rw [Submodule.span_singleton_le_iff_mem]
  refine (B.mem_perp).2 fun m hm ↦ ?_
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hm
  rw [B.smul_left, (B.orth_symm).1 h, mul_zero]

/-- A point `D v` with `⟨v, v⟩ ≠ 0` is not isotropic: `D v` does not lie below `vᗮ`. -/
theorem point_not_iso {v : E} (h : B v v ≠ 0) : ¬ D ∙ v ≤ B.perp (D ∙ v) := by
  intro hle
  have hv : v ∈ B.perp (D ∙ v) := hle (Submodule.mem_span_singleton_self v)
  exact h ((B.mem_perp).1 hv v (Submodule.mem_span_singleton_self v))

/-! ### K1 -/

/-- **K1 in `L(E)`.** If the form is anisotropic on `P`, then `P ⋏ P′ = 0`: a vector `x` in
`P` and in `P′` has `⟨x, x⟩ = 0`, so `x = 0`. -/
theorem k1 (P : B.Closed) (hP : ∀ x ∈ P.val, B x x = 0 → x = 0) :
    letI := B.relLattice hN
    P ⋏ P′ = 𝟎 := by
  let _ := B.relLattice hN
  apply Subtype.ext
  change P.val ⊓ B.perp P.val = ⊥
  refine eq_bot_iff.2 fun x ⟨hx, hx'⟩ ↦ ?_
  exact (Submodule.mem_bot D).2 (hP x hx ((B.mem_perp).1 hx' x hx))

/-! ### `DimThree` -/

/-- `L(E)` satisfies `DimThree` if there are four mutually orthogonal vectors with
`⟨eᵢ, eᵢ⟩ ≠ 0`. Suppose every point lies in the plane `π = a ⋎ b ⋎ c`. `D e₂` is not on
`D e₀ ⋎ D e₁` (it would lie below its own orthogonal), so `D e₀ ⋎ D e₁ ⋎ D e₂ = π`
(`flat_eq`). Then `D e₃` lies in `π ≤ e₃ᗮ`, so `D e₃` is isotropic, a contradiction. -/
theorem dimThree {e : ℕ → E} (hon : ∀ i j, i ≠ j → B (e i) (e j) = 0)
    (hl : ∀ n, B (e n) (e n) ≠ 0) : @DimThree _ (B.relLattice hN) := by
  let _ := B.relLattice hN
  let _ := B.ac hN
  have he0 : ∀ n, e n ≠ 0 := fun n h ↦ hl n (by rw [h, B.zero_left])
  have hat : ∀ n, IsLatAtom (B.point hN (e n)) := fun n ↦ B.point_atom hN (he0 n)
  -- distinct points of the sequence are orthogonal
  have hlr : ∀ i j, i ≠ j → B.point hN (e i) ≼ (B.point hN (e j))′ := fun i j h ↦
    B.point_orth (hon i j h)
  have iso : ∀ n, ¬ B.point hN (e n) ≼ (B.point hN (e n))′ := fun n ↦ B.point_not_iso (hl n)
  refine ⟨fun a b c ha hb hc ↦ ?_⟩
  rcases Classical.em (∃ q, IsLatAtom q ∧ ¬ q ≼ a ⋎ b ⋎ c) with h | h
  · exact h
  exfalso
  have hπ : ∀ q, IsLatAtom q → q ≼ a ⋎ b ⋎ c := fun q hq ↦
    Classical.byContradiction fun hn ↦ h ⟨q, hq, hn⟩
  have h01 : B.point hN (e 0) ≠ B.point hN (e 1) :=
    B.point_ne_of_inner hN (hl 0) (hon 0 1 (by decide)) (he0 1)
  have h2 : ¬ B.point hN (e 2) ≼ B.point hN (e 0) ⋎ B.point hN (e 1) := fun h2 ↦
    iso 2 (rle_trans _ _ _ h2 (join_rle _ _ _ (hlr 0 2 (by decide)) (hlr 1 2 (by decide))))
  have hplane := flat_eq ha hb hc (hat 0) (hat 1) h01 h2
    (hπ _ (hat 0)) (hπ _ (hat 1)) (hπ _ (hat 2))
  have h3 := hπ _ (hat 3)
  rw [← hplane] at h3
  exact iso 3 (rle_trans _ _ _ h3 (join_rle _ _ _
    (join_rle _ _ _ (hlr 0 3 (by decide)) (hlr 1 3 (by decide))) (hlr 2 3 (by decide))))

/-! ### K3 -/

/-- `L(E)` is its own coordinatization, with the identity map. -/
def ident : @Coordinatization B.Closed (B.relLattice hN) D E _ _ _ _ B :=
  @Coordinatization.mk B.Closed (B.relLattice hN) D E _ _ _ _ B id
    Function.surjective_id (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl)

/-- **Harmonic conjugate in vectors.** If `x ⊥ y` have equal length `λ ≠ 0`, then
`(x + y)ᗮ ∩ (D x + D y) = D (x − y)`: `z = α x + β y` is orthogonal to `x + y` iff
`λ (α* + β*) = 0`, i.e. `β = −α`. -/
theorem harm_point {x y : E} (hxy : B x y = 0) (hl : B y y = B x x) (hl0 : B x x ≠ 0) :
    B.perp (D ∙ (x + y)) ⊓ (D ∙ x ⊔ D ∙ y) = D ∙ (x - y) := by
  have hyx : B y x = 0 := (B.orth_symm).1 hxy
  apply le_antisymm
  · rintro z ⟨hz, hz'⟩
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hz'
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.1 hu
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have h := (B.mem_perp).1 hz (x + y) (Submodule.mem_span_singleton_self _)
    rw [B.add_right, B.add_left, B.add_left, B.smul_right, B.smul_right, B.smul_right,
      B.smul_right, hxy, hyx, hl, zero_mul, zero_mul, add_zero, zero_add, ← mul_add] at h
    have hb : β = -α := by
      have h' := (mul_eq_zero.1 h).resolve_left hl0
      rw [← star_add, star_eq_zero] at h'
      exact eq_neg_of_add_eq_zero_right h'
    rw [hb, neg_smul, ← sub_eq_add_neg, ← smul_sub]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨(B.mem_perp).2 fun m hm ↦ ?_, Submodule.sub_mem _
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))⟩
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hm
    rw [B.smul_left, B.add_left, B.sub_right', B.sub_right', hxy, hyx, hl, sub_zero,
      zero_sub, add_neg_cancel, mul_zero]

/-- **K3 in `L(E)`.** A Solèr sequence of vectors in `P` gives a Solèr sequence in the lattice:
`aₙ = D eₙ`, `cₙ = D (eₙ + eₙ₊₁)`, and the harmonic conjugate of `cₙ` is
`D (eₙ − eₙ₊₁) = cₙ′ ⋏ (aₙ ⋎ aₙ₊₁)`. -/
theorem k3 (P : B.Closed) {e : ℕ → E} (hS : B.SolerSeqVec P.val e) (hl0 : B (e 0) (e 0) ≠ 0) :
    letI := B.relLattice hN
    Nonempty (_root_.KreinLattice.SolerSeq P) := by
  let _ := B.relLattice hN
  let _ := B.ac hN
  let _ := B.thirdAtom hN
  have hl : ∀ n, B (e n) (e n) ≠ 0 := fun n ↦ by rw [hS.2.2 n]; exact hl0
  let _ := B.dimThree hN hS.2.1 hl
  have he0 : ∀ n, e n ≠ 0 := fun n ↦ (hS.1 n).2
  have hon := hS.2.1
  -- `cₙ = D (eₙ + eₙ₊₁)` is a point
  have hc0 : ∀ n, e n + e (n + 1) ≠ 0 := fun n h ↦ by
    have := hon n (n + 1) (by omega)
    rw [eq_neg_of_add_eq_zero_right h, B.neg_right, neg_eq_zero] at this
    exact hl n this
  have hop : ∀ n, OnLine (B.point hN (e n)) (B.point hN (e (n + 1)))
      (B.point hN (e n + e (n + 1))) := fun n ↦ by
    have hyx : B (e (n + 1)) (e n) = 0 := hon (n + 1) n (by omega)
    refine ⟨B.point_atom hN (he0 n), B.point_atom hN (he0 (n + 1)), B.point_atom hN (hc0 n),
      B.point_ne_of_inner hN (hl n) (hon n (n + 1) (by omega)) (he0 (n + 1)), ?_, ?_, ?_⟩
    · -- `D (eₙ + eₙ₊₁)` lies in `D eₙ + D eₙ₊₁`
      change D ∙ (e n + e (n + 1)) ≤ (B.point hN (e n) ⋎ B.point hN (e (n + 1))).val
      rw [B.join_point_point hN, Submodule.span_singleton_le_iff_mem]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    · -- `cₙ ≠ aₙ`, tested against `eₙ₊₁`
      have h : B (e (n + 1)) (e n + e (n + 1)) ≠ 0 := by
        rw [B.add_right, hyx, zero_add]; exact hl (n + 1)
      exact B.point_ne_of_inner hN h hyx (he0 n)
    · -- `cₙ ≠ aₙ₊₁`, tested against `eₙ`
      have h : B (e n) (e n + e (n + 1)) ≠ 0 := by
        rw [B.add_right, hon n (n + 1) (by omega), add_zero]; exact hl n
      exact B.point_ne_of_inner hN h (hon n (n + 1) (by omega)) (he0 (n + 1))
  refine ⟨{ a := fun n ↦ B.point hN (e n)
            c := fun n ↦ B.point hN (e n + e (n + 1))
            a_atom := fun n ↦ B.point_atom hN (he0 n)
            a_le := fun n ↦ (Submodule.span_singleton_le_iff_mem _ _).2 (hS.1 n).1
            orth := fun i j h ↦ B.point_orth (hon i j h)
            c_on_line := hop
            harmonic_conj := fun n r s h ↦ ?_ }⟩
  -- for one choice of auxiliary points, `harm = D (eₙ − eₙ₊₁)` (`harm_vector`)
  obtain ⟨r₀, s₀, h₀, hv⟩ := (B.ident hN).harm_vector hN (hop n)
    (x := e n) (y := e (n + 1)) (Submodule.mem_span_singleton_self _)
    (Submodule.mem_span_singleton_self _) (he0 n) (he0 (n + 1)) rfl
  -- every choice gives the same (`harm_indep`)
  rw [harm_indep _ _ _ r s r₀ s₀ (hop n) h h₀]
  apply Subtype.ext
  change (harm _ _ r₀ s₀).val = B.perp (D ∙ (e n + e (n + 1))) ⊓
    (B.point hN (e n) ⋎ B.point hN (e (n + 1))).val
  rw [B.join_point_point hN, B.harm_point (hon n (n + 1) (by omega))
    (by rw [hS.2.2 (n + 1), hS.2.2 n]) (hl n)]
  exact hv

end KreinLattice.HForm
