import KreinLattice.Amemiya.Complete
import KreinLattice.Soler.PrestelBasic

/-!
# Amemiya–Araki over the quaternions, part 1: shift lemma and core

Setting: `S` is a real inner product space and an `ℍ`-module, with a hermitian form `C` over
`ℍ` whose real part is the inner product: `⟨x, y⟩ = Re C(x, y)`. Orthomodularity refers to `C`
and `ℍ`-subspaces (`HForm.Orthomodular`); over `ℝ` the space need not be orthomodular, so
`complete_om` does not apply directly.

The shift lemma needs orthomodularity for only one subspace, `A = {q}′`, which we take as an
`ℍ`-complement. The rotation lemma (over `ℝ`) produces vectors in the real span of `y` and `z`;
if all values of `C` on that span are real, the new vectors stay `ℍ`-orthonormal.

* `HON`: `ℍ`-orthonormal, `C(eᵢ, eⱼ) = δᵢⱼ`; this implies real orthonormality.
* `span_real`, `span_orth`: on a real span, `C` stays real and orthogonality is preserved.
* `shift_H`: the shift lemma over `ℍ`.
* `core_H`: `Σ ηₖ vₖ ∈ S` if there is a second `ℍ`-orthonormal sequence `w ⊥ v`.
-/

namespace KreinLattice.Amemiya

open UniformSpace (Completion)
open UniformSpace.Completion
open Quaternion

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [Module ℍ S]
  [IsScalarTower ℝ ℍ S] {C : HForm ℍ S}

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- A real scalar `r` acts on `S` as the quaternion `r`. -/
theorem real_smul (r : ℝ) (x : S) : r • x = (r : ℍ) • x := by
  rw [← algebraMap_smul ℍ r x]; rfl

/-- `C(r x, y) = r C(x, y)` for real `r`. -/
theorem C_real_left (r : ℝ) (x y : S) : C (r • x) y = (r : ℍ) * C x y := by
  rw [real_smul, C.smul_left]

/-- `C(x, r y) = C(x, y) r` for real `r`. -/
theorem C_real_right (r : ℝ) (x y : S) : C x (r • y) = C x y * (r : ℍ) := by
  rw [real_smul, C.smul_right, star_coe]

variable (C) in
/-- `e` is `ℍ`-orthonormal: `C(eᵢ, eⱼ) = 1` if `i = j` and `0` otherwise. -/
def HON (e : ℕ → S) : Prop := ∀ i j, C (e i) (e j) = if i = j then 1 else 0

omit [IsScalarTower ℝ ℍ S] in
/-- An `ℍ`-orthonormal sequence is orthonormal for the real inner product. -/
theorem HON.real (hre : ∀ x y : S, ⟪x, y⟫ = (C x y).re) {e : ℕ → S} (h : HON C e) :
    Orthonormal ℝ e := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [hre, h i j]
  split_ifs <;> simp

omit [IsScalarTower ℝ ℍ S] in
/-- A real orthonormal sequence on which all values of `C` are real is `ℍ`-orthonormal. -/
theorem hon_of (hre : ∀ x y : S, ⟪x, y⟫ = (C x y).re) {u : ℕ → S} (hu : Orthonormal ℝ u)
    (hr : ∀ i j, star (C (u i) (u j)) = C (u i) (u j)) : HON C u := by
  intro i j
  rw [star_eq_self.1 (hr i j), ← hre, orthonormal_iff_ite.1 hu i j]
  split_ifs <;> simp

/-- If all `C(g, g′)` with `g, g′ ∈ G` are real, so is `C(a, b)` for `a, b` in the real span
of `G`. -/
theorem span_real {G : Set S} (hG : ∀ g ∈ G, ∀ g' ∈ G, star (C g g') = C g g') {a b : S}
    (ha : a ∈ Submodule.span ℝ G) (hb : b ∈ Submodule.span ℝ G) :
    star (C a b) = C a b := by
  -- first `b ∈ G`, by induction on `a`
  have h1 : ∀ g ∈ G, ∀ a ∈ Submodule.span ℝ G, star (C a g) = C a g := by
    intro g hg a ha
    induction ha using Submodule.span_induction with
    | mem x hx => exact hG x hx g hg
    | zero => rw [C.zero_left, star_zero]
    | add x y _ _ hx hy => rw [C.add_left, star_add, hx, hy]
    | smul r x _ hx => rw [C_real_left, star_mul, hx, star_coe, coe_commutes]
  -- then induction on `b`
  induction hb using Submodule.span_induction with
  | mem x hx => exact h1 x hx a ha
  | zero => rw [C.zero_right, star_zero]
  | add x y _ _ hx hy => rw [C.add_right, star_add, hx, hy]
  | smul r x _ hx => rw [C_real_right, star_mul, hx, star_coe, coe_commutes]

/-- If `t` is `C`-orthogonal to `G`, it is `C`-orthogonal to the real span of `G`. -/
theorem span_orth {G : Set S} {t : S} (hG : ∀ g ∈ G, C g t = 0) {a : S}
    (ha : a ∈ Submodule.span ℝ G) : C a t = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx => exact hG x hx
  | zero => exact C.zero_left t
  | add x y _ _ hx hy => rw [C.add_left, hx, hy, add_zero]
  | smul r x _ hx => rw [C_real_left, hx, mul_zero]

/-- **Shift lemma over `ℍ`.** If `u` and `v` are `ℍ`-orthonormal and mutually orthogonal for
`C`, and `Σ ηₖ uₖ` (real `ηₖ`) lies in `S`, then so does `Σ ηₖ vₖ`. Orthomodularity for `C`
splits `y` along `A = {uₖ − vₖ}′`. -/
theorem shift_H (hre : ∀ x y : S, ⟪x, y⟫ = (C x y).re) (hO : C.Orthomodular)
    {u v : ℕ → S} (hu : HON C u) (hv : HON C v) (huv : ∀ i j, C (u i) (v j) = 0)
    {η : ℕ → ℝ} (hη : Summable fun k ↦ η k ^ 2) {y : S}
    (hy : HasSum (fun k ↦ η k • (u k : Completion S)) (y : Completion S)) :
    ∃ z : S, HasSum (fun k ↦ η k • (v k : Completion S)) (z : Completion S) := by
  set U := Submodule.span ℍ (Set.range fun k ↦ u k - v k)
  -- `A = U′`, as a real subspace
  set A := (C.perp U).restrictScalars ℝ with hA
  have hpA : ∀ k, u k + v k ∈ A := fun k ↦ by
    rw [hA, Submodule.restrictScalars_mem, HForm.mem_perp_seq]
    intro n
    rw [HForm.sub_left, C.add_right, C.add_right, hu, hv, huv, C.herm' (u k) (v n), huv,
      star_zero]
    simp
  have hqA : ∀ m ∈ A, ∀ k, ⟪m, u k - v k⟫ = 0 := fun m hm k ↦ by
    rw [hA, Submodule.restrictScalars_mem, HForm.mem_perp_seq] at hm
    rw [hre, C.herm' (u k - v k) m, hm k, star_zero, Quaternion.re_zero]
  -- orthomodularity: `y = b + a` with `b ∈ U′`, `a ∈ U′′`
  obtain ⟨a, ha, b, hb, hyab⟩ := HForm.split hO U y
  refine shift_alg (hv.real hre) (by simpa using hη) hy A hpA hqA (y1 := b) (y2 := a)
    ((Submodule.restrictScalars_mem _ _ _).2 hb) (fun m hm ↦ ?_) (by rw [hyab, add_comm])
  rw [hre, (C.mem_perp).1 ha m ((Submodule.restrictScalars_mem _ _ _).1 hm), Quaternion.re_zero]

/-- **Core over `ℍ`.** If `v` and `w` are `ℍ`-orthonormal and mutually orthogonal for `C`,
all `ηₖ > 0` and `Σ ηₖ² < ∞`, then `Σ ηₖ vₖ` lies in `S`. -/
theorem core_H (hre : ∀ x y : S, ⟪x, y⟫ = (C x y).re) (hO : C.Orthomodular)
    {v w : ℕ → S} (hv : HON C v) (hw : HON C w) (hvw : ∀ i j, C (v i) (w j) = 0)
    {η : ℕ → ℝ} (hpos : ∀ k, 0 < η k) (hs : Summable fun k ↦ η k ^ 2) :
    ∃ s : S, HasSum (fun k ↦ η k • (v k : Completion S)) (s : Completion S) := by
  have hwr := hw.real hre
  -- `y = √L w₀` with `L = Σ ηₖ²`, and `zₖ = wₖ₊₁`
  set L := ∑' k, η k ^ 2
  have hLpos : 0 < L := hs.tsum_pos (fun k ↦ sq_nonneg _) 0 (pow_pos (hpos 0) 2)
  obtain ⟨y, hy⟩ : ∃ y : S, y = Real.sqrt L • w 0 := ⟨_, rfl⟩
  have hyn : ‖y‖ ^ 2 = L := by
    rw [hy, norm_smul, hwr.1 0, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hLpos.le]
  have hz : Orthonormal ℝ (fun k ↦ w (k + 1)) :=
    hwr.comp (fun k ↦ k + 1) (fun a b h ↦ by simpa using h)
  have hzy : ∀ k, ⟪w (k + 1), y⟫ = 0 := fun k ↦ by
    rw [hy, inner_smul_right, orthonormal_iff_ite.1 hwr, ite_eq_right (by omega), mul_zero]
  -- the rotation lemma, over `ℝ`
  obtain ⟨u, hu, huspan, husum⟩ := rotate (𝕜 := ℝ) (η := η) hpos
    (by rw [hyn]; exact hs.hasSum) hz hzy
  -- everything lies in the real span of `w`
  have hspan : Submodule.span ℝ (insert y (Set.range fun k ↦ w (k + 1))) ≤
      Submodule.span ℝ (Set.range w) := by
    rw [Submodule.span_le]
    rintro a (rfl | ⟨k, rfl⟩)
    · rw [hy]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.subset_span ⟨k + 1, rfl⟩
  -- hence `u` is `ℍ`-orthonormal and `C`-orthogonal to `v`
  have hu' : HON C u := hon_of hre hu fun i j ↦ by
    refine span_real ?_ (hspan (huspan i)) (hspan (huspan j))
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [hw a b]
    split_ifs <;> simp
  have huv : ∀ i j, C (u i) (v j) = 0 := fun i j ↦ by
    refine span_orth ?_ (hspan (huspan i))
    rintro _ ⟨a, rfl⟩
    rw [C.herm' (v j) (w a), hvw, star_zero]
  exact shift_H hre hO hu' hv huv hs husum

end KreinLattice.Amemiya
