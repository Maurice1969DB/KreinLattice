import KreinLattice.Form.HHilbert

/-!
# Solèr sequences in vectors over a division ring

The Solèr step in the proof of Theorem 5.1 of the paper for a hermitian form over a division ring
with involution. The
computation works without commutativity:

* `soler_length`: if `x ⊥ y`, then `B(x + y, x − y) = B(x,x) − B(y,y)`;
* `soler_scale`: `B(κ·e, κ·e) = κ·B(e,e)·κ*`;
* `SolerSeq.step`: with `xₙ = κ·e` and `e′ = κ⁻¹·yₙ`,
  `B(e′,e′) = κ⁻¹·κ·B(e,e)·κ*·(κ*)⁻¹ = B(e,e)`; the factors cancel from the inside out.

So a Solèr sequence of lines gives orthogonal vectors of equal length (`SolerSeq.seq`). The
hypothesis `SolerField` (Solèr's theorem) then has three outcomes: ℝ, ℂ or ℍ.
-/

namespace KreinLattice.HForm

open Quaternion

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable (B : HForm D E)

/-- `B(x, y − z) = B(x, y) − B(x, z)`. -/
theorem sub_right (x y z : E) : B x (y - z) = B x y - B x z := by
  have h := B.sub_smul_right x y z 1
  rwa [one_smul, star_one, mul_one] at h

/-- If `x ⊥ y`, then `B(x + y, x − y) = B(x,x) − B(y,y)`; so if moreover `x − y ⊥ x + y`,
then `x` and `y` have the same length. -/
theorem soler_length {x y : E} (hxy : B x y = 0) (h : B (x + y) (x - y) = 0) :
    B x x = B y y := by
  have hyx : B y x = 0 := (B.orth_symm).mp hxy
  rw [B.sub_right, B.add_left, B.add_left, hxy, hyx, add_zero, zero_add] at h
  exact sub_eq_zero.mp h

/-- `B(κ·e, κ·e) = κ·B(e,e)·κ*`. -/
theorem soler_scale (κ : D) (e : E) : B (κ • e) (κ • e) = κ * (B e e * star κ) := by
  rw [B.smul_left, B.smul_right]

omit [StarRing D] in
/-- A nonzero `e` on the line `D·f` spans it: `D·e = D·f`. -/
theorem soler_span {e f : E} (he : e ∈ D ∙ f) (he0 : e ≠ 0) : D ∙ e = D ∙ f := by
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp he
  have hα : α ≠ 0 := by rintro rfl; exact he0 (zero_smul D f)
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 α hα) f

/-- A Solèr sequence below `P`, in vectors (as `Form.SolerSeq`): mutually orthogonal lines
`aₙ = D·fₙ`, points `cₙ = D·(xₙ + yₙ)`, and the harmonic conjugate `D·(xₙ − yₙ)` equals
`cₙ′ ⋏ (aₙ ⋎ aₙ₊₁)`. -/
structure SolerSeq (P : Submodule D E) where
  /-- the vectors spanning the atoms `aₙ` -/
  f : ℕ → E
  in_P : ∀ n, f n ∈ P
  ne_zero : ∀ n, f n ≠ 0
  orth : ∀ i j, i ≠ j → B (f i) (f j) = 0
  /-- the component of `cₙ` in `aₙ` -/
  x : ℕ → E
  /-- the component of `cₙ` in `aₙ₊₁` -/
  y : ℕ → E
  x_mem : ∀ n, x n ∈ D ∙ f n
  y_mem : ∀ n, y n ∈ D ∙ f (n + 1)
  x_ne : ∀ n, x n ≠ 0
  y_ne : ∀ n, y n ≠ 0
  harmonic_conj : ∀ n, D ∙ (x n - y n) = B.perp (D ∙ (x n + y n)) ⊓ (D ∙ f n ⊔ D ∙ f (n + 1))

namespace SolerSeq

variable {B} {P : Submodule D E} (R : SolerSeq B P)

/-- Vectors on different lines `aᵢ`, `aⱼ` are orthogonal. -/
theorem lines_orth {i j : ℕ} (hij : i ≠ j) {u v : E} (hu : u ∈ D ∙ R.f i)
    (hv : v ∈ D ∙ R.f j) : B u v = 0 := by
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨γ, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [B.smul_left, B.smul_right, R.orth i j hij, zero_mul, mul_zero]

/-- `xₙ` and `yₙ` have the same length. -/
theorem x_y_length (n : ℕ) : B (R.x n) (R.x n) = B (R.y n) (R.y n) := by
  have hmem : R.x n - R.y n ∈ B.perp (D ∙ (R.x n + R.y n)) := by
    have h := Submodule.mem_span_singleton_self (R := D) (R.x n - R.y n)
    rw [R.harmonic_conj n] at h
    exact h.1
  have hxy : B (R.x n) (R.y n) = 0 :=
    R.lines_orth (Nat.succ_ne_self n).symm (R.x_mem n) (R.y_mem n)
  exact B.soler_length hxy ((B.mem_perp_span).mp hmem)

/-- For `e ≠ 0` in `aₙ` there is `e′ ≠ 0` in `aₙ₊₁` of the same length: write `xₙ = κ·e` and
take `e′ = κ⁻¹·yₙ`. -/
theorem step (n : ℕ) {e : E} (he : e ∈ D ∙ R.f n) (he0 : e ≠ 0) :
    ∃ e' : E, e' ∈ D ∙ R.f (n + 1) ∧ e' ≠ 0 ∧ B e' e' = B e e := by
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp he
  obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp (R.x_mem n)
  have hα0 : α ≠ 0 := by rintro rfl; exact he0 (by rw [← hα, zero_smul])
  have hβ0 : β ≠ 0 := by rintro rfl; exact R.x_ne n (by rw [← hβ, zero_smul])
  -- `xₙ = κ·e` with `κ = β·α⁻¹`
  set κ := β * α⁻¹ with hκ
  have hκ0 : κ ≠ 0 := mul_ne_zero hβ0 (inv_ne_zero hα0)
  have hs0 : star κ ≠ 0 := star_ne_zero.mpr hκ0
  have hxe : R.x n = κ • e := by
    rw [← hα, ← hβ, smul_smul, hκ, mul_assoc, inv_mul_cancel₀ hα0, mul_one]
  refine ⟨κ⁻¹ • R.y n, Submodule.smul_mem _ _ (R.y_mem n),
    smul_ne_zero (inv_ne_zero hκ0) (R.y_ne n), ?_⟩
  -- `κ⁻¹·(κ·B(e,e)·κ*)·(κ*)⁻¹ = B(e,e)`
  rw [B.soler_scale, ← R.x_y_length n, hxe, B.soler_scale, star_inv₀,
    mul_assoc κ, mul_inv_cancel_right₀ hs0, inv_mul_cancel_left₀ hκ0]

/-- The vectors `eₙ ∈ aₙ`, `eₙ ≠ 0`, with `B(eₙ, eₙ) = B(f₀, f₀)`. -/
noncomputable def eSeq :
    (n : ℕ) → {v : E // v ∈ D ∙ R.f n ∧ v ≠ 0 ∧ B v v = B (R.f 0) (R.f 0)}
  | 0 => ⟨R.f 0, Submodule.mem_span_singleton_self _, R.ne_zero 0, rfl⟩
  | n + 1 =>
    let v := eSeq n
    let h := R.step n v.property.1 v.property.2.1
    ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1,
      (Classical.choose_spec h).2.2.trans v.property.2.2⟩

include R in
/-- A Solèr sequence gives a `SolerSeqVec`: the rescaled vectors `eₙ` lie in `P`, are mutually
orthogonal and have equal length. -/
theorem seq : ∃ e, B.SolerSeqVec P e := by
  refine ⟨fun n ↦ (R.eSeq n).val, fun n ↦ ⟨?_, (R.eSeq n).property.2.1⟩,
    fun i j hij ↦ ?_, fun n ↦ ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ P).mpr (R.in_P n) (R.eSeq n).property.1
  · exact R.lines_orth hij (R.eSeq i).property.1 (R.eSeq j).property.1
  · change B (R.eSeq n).val (R.eSeq n).val = B (R.eSeq 0).val (R.eSeq 0).val
    rw [(R.eSeq n).property.2.2, (R.eSeq 0).property.2.2]

end SolerSeq

/-- Solèr's theorem (the division ring), as a hypothesis: if `Q ∩ Q′ = 0`, `Q` is orthomodular
and contains a Solèr sequence, then `D` is ℝ, ℂ or ℍ with its standard involution, via an
isomorphism `φ` with `φ(c*) = φ(c)*`. M. P. Solèr, Comm. Algebra 23 (1995) 219–243; Holland,
Bull. AMS 32 (1995), Theorem 1.3 and the remark after it. That remark treats an orthogonal
sequence with equal `⟨eᵢ, eᵢ⟩ = λ` (as `SolerSeqVec`): with `ρ^♯ = λρ*λ⁻¹` one first gets
`K(♯) = ℝ, ℂ` or `ℍ`, then that `λ` is real, so `♯ = *`; that `*` is the standard involution
follows since `±⟨·,·⟩` is a Hilbert space inner product. The theorem is applied to `Q` with
the restricted form. -/
def SolerField : Prop :=
  ∀ Q : Submodule D E, Q ⊓ B.perp Q = ⊥ → B.OrthomodularIn Q → (∃ e, B.SolerSeqVec Q e) →
    (∃ φ : D ≃+* ℝ, ∀ c, φ (star c) = star (φ c)) ∨
      (∃ φ : D ≃+* ℂ, ∀ c, φ (star c) = star (φ c)) ∨
      (∃ φ : D ≃+* ℍ, ∀ c, φ (star c) = star (φ c))

/-- Step 3: for an ordinary `P` (closed, K1, orthomodular law) with a Solèr sequence below
`P`, the division ring is ℝ, ℂ or ℍ, given `SolerField`. -/
theorem step4_field {P : Submodule D E} (hP : B.perp (B.perp P) = P)
    (hK1 : P ⊓ B.perp P = ⊥) (hOML : B.OMLin P) (R : SolerSeq B P)
    (hS : B.SolerField) :
    (∃ φ : D ≃+* ℝ, ∀ c, φ (star c) = star (φ c)) ∨
      (∃ φ : D ≃+* ℂ, ∀ c, φ (star c) = star (φ c)) ∨
      (∃ φ : D ≃+* ℍ, ∀ c, φ (star c) = star (φ c)) :=
  hS P hK1 (B.complement_inside hP hK1 hOML) R.seq

end KreinLattice.HForm
