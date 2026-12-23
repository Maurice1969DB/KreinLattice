import KreinLattice.Form.Basic
import Mathlib

/-!
# Hermitian forms over a division ring

Mathlib's sesquilinear forms `E →ₛₗ[I] E →ₗ[K] K` require a commutative ring, which excludes
the quaternions ℍ. This file defines hermitian forms over an arbitrary division ring `D` with
involution `*` (`StarRing D`):

* `HForm D E`: a map `B : E → E → D`, additive and linear in the first argument,
  `B (a • x) y = a * B x y`, and hermitian, `B y x = star (B x y)`; consequently
  `B x (a • y) = B x y * star a` (`smul_right`);
* `HForm.perp`: the orthogonal complement `M′`;
* `HForm.relLattice`: the closed subspaces (`M′′ = M`) of a non-degenerate hermitian form form a
  `RelLattice`.

Over ℝ and ℂ the Mathlib notion is used instead (`Form.Basic`).
-/

namespace KreinLattice

open RelLattice

/-- A hermitian form over a division ring with involution: additive and linear in the first
argument, and `B y x = star (B x y)`. -/
structure HForm (D E : Type*) [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E] where
  /-- the value `B x y` -/
  toFun : E → E → D
  add_left : ∀ x x' y, toFun (x + x') y = toFun x y + toFun x' y
  smul_left : ∀ (a : D) x y, toFun (a • x) y = a * toFun x y
  herm : ∀ x y, toFun y x = star (toFun x y)

namespace HForm

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]

instance : CoeFun (HForm D E) (fun _ ↦ E → E → D) := ⟨HForm.toFun⟩

variable (B : HForm D E)

/-! ### Basic identities -/

/-- Hermitian symmetry, stated for the coercion. -/
theorem herm' (x y : E) : B y x = star (B x y) := B.herm x y

/-- Additivity in the second argument. -/
theorem add_right (x y y' : E) : B x (y + y') = B x y + B x y' := by
  rw [B.herm' (y + y') x, B.add_left, star_add, ← B.herm', ← B.herm']

/-- Semilinearity in the second argument: `B(x, a·y) = (a·B(y, x))* = B(x, y)·a*`. -/
theorem smul_right (a : D) (x y : E) : B x (a • y) = B x y * star a := by
  rw [B.herm' (a • y) x, B.smul_left, star_mul, ← B.herm']

/-- `B(0, y) = 0`. -/
theorem zero_left (y : E) : B 0 y = 0 := by
  simpa using B.smul_left 0 0 y

/-- `B(x, 0) = 0`. -/
theorem zero_right (x : E) : B x 0 = 0 := by
  rw [B.herm' 0 x, zero_left, star_zero]

/-- Orthogonality is symmetric. -/
theorem orth_symm {x y : E} : B x y = 0 ↔ B y x = 0 := by
  rw [B.herm' x y, star_eq_zero]

/-! ### The orthogonal complement -/

/-- The orthogonal complement `M′ = {y | ∀ m ∈ M, B m y = 0}`. -/
def perp (M : Submodule D E) : Submodule D E where
  carrier := {y | ∀ m ∈ M, B m y = 0}
  add_mem' {y y'} hy hy' m hm := by
    change B m (y + y') = 0
    rw [B.add_right, hy m hm, hy' m hm, add_zero]
  zero_mem' m _ := B.zero_right m
  smul_mem' a y hy m hm := by
    change B m (a • y) = 0
    rw [B.smul_right, hy m hm, zero_mul]

/-- Membership in `M′`. -/
theorem mem_perp {M : Submodule D E} {y : E} : y ∈ B.perp M ↔ ∀ m ∈ M, B m y = 0 := Iff.rfl

/-- `′` is antitone (R2). -/
theorem perp_anti {M N : Submodule D E} (h : M ≤ N) : B.perp N ≤ B.perp M :=
  fun _ hy m hm ↦ hy m (h hm)

/-- `M ≤ M′′`. -/
theorem le_perp_perp (M : Submodule D E) : M ≤ B.perp (B.perp M) :=
  fun m hm _ hz ↦ (B.orth_symm).mp (hz m hm)

/-- `M′′′ = M′`. -/
theorem perp_perp_perp (M : Submodule D E) : B.perp (B.perp (B.perp M)) = B.perp M :=
  le_antisymm (B.perp_anti (B.le_perp_perp M)) (B.le_perp_perp (B.perp M))

/-- `(M + N)′ = M′ ∩ N′`. -/
theorem perp_sup (M N : Submodule D E) : B.perp (M ⊔ N) = B.perp M ⊓ B.perp N := by
  apply le_antisymm
  · exact le_inf (B.perp_anti le_sup_left) (B.perp_anti le_sup_right)
  · rintro y ⟨hM, hN⟩ m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hm
    rw [B.add_left, hM a ha, hN b hb, add_zero]

/-- Non-degenerate: only `0` is orthogonal to everything. -/
def NonDegenerate : Prop := ∀ x : E, (∀ y, B x y = 0) → x = 0

/-- `{0}` is closed: `{0}′ = E` and `E′ = {0}` for a non-degenerate form. -/
theorem bot_closed (hN : B.NonDegenerate) : B.perp (B.perp ⊥) = ⊥ := by
  apply le_antisymm _ bot_le
  intro y hy
  rw [Submodule.mem_bot]
  apply hN y
  intro z
  apply (B.orth_symm).mp
  exact hy z (fun m hm ↦ by rw [(Submodule.mem_bot D).mp hm, zero_left])

/-! ### The lattice of closed subspaces -/

/-- A subspace is *closed* if `M′′ = M`. -/
abbrev Closed : Type _ := {M : Submodule D E // B.perp (B.perp M) = M}

/-- An orthogonal complement, as a closed subspace. -/
def asClosed (N : Submodule D E) : B.Closed := ⟨B.perp N, B.perp_perp_perp N⟩

/-- The intersection of closed subspaces is closed: `M ∩ N = (M′ + N′)′`. -/
theorem inf_closed (M N : B.Closed) :
    B.perp (B.perp (M.val ⊓ N.val)) = M.val ⊓ N.val := by
  have h : M.val ⊓ N.val = B.perp (B.perp M.val ⊔ B.perp N.val) := by
    rw [perp_sup, M.property, N.property]
  rw [h, perp_perp_perp]

/-- The closed subspaces of a non-degenerate hermitian form form a `RelLattice`: order `⊆`,
meet `∩`, join `(M′ ∩ N′)′`, and `′` the orthogonal complement (as in `Form.relLattice`). -/
@[instance_reducible]
def relLattice (hN : B.NonDegenerate) : RelLattice B.Closed where
  rle M N := M.val ≤ N.val
  rle_refl _ := le_refl _
  rle_trans _ _ _ h1 h2 := le_trans h1 h2
  rle_antisymm _ _ h1 h2 := Subtype.ext (le_antisymm h1 h2)
  meet M N := ⟨M.val ⊓ N.val, B.inf_closed M N⟩
  join M N := B.asClosed (B.perp M.val ⊓ B.perp N.val)
  meet_rle_left _ _ := inf_le_left
  meet_rle_right _ _ := inf_le_right
  rle_meet _ _ _ h1 h2 := le_inf h1 h2
  rle_join_left M N := by
    change M.val ≤ B.perp (B.perp M.val ⊓ B.perp N.val)
    calc M.val = B.perp (B.perp M.val) := M.property.symm
      _ ≤ _ := B.perp_anti inf_le_left
  rle_join_right M N := by
    change N.val ≤ B.perp (B.perp M.val ⊓ B.perp N.val)
    calc N.val = B.perp (B.perp N.val) := N.property.symm
      _ ≤ _ := B.perp_anti inf_le_right
  join_rle M N C h1 h2 := by
    change B.perp (B.perp M.val ⊓ B.perp N.val) ≤ C.val
    calc B.perp (B.perp M.val ⊓ B.perp N.val) ≤ B.perp (B.perp C.val) :=
          B.perp_anti (le_inf (B.perp_anti h1) (B.perp_anti h2))
      _ = C.val := C.property
  bot := ⟨⊥, B.bot_closed hN⟩
  zero_rle _ := bot_le
  compl M := B.asClosed M.val
  R1 M := Subtype.ext M.property
  R2 _ _ h := B.perp_anti h
  sup_exists S := ⟨B.asClosed (⨅ (N : B.Closed) (_ : S N), B.perp N.val),
    fun M hM ↦ by
      change M.val ≤ B.perp (⨅ (N : B.Closed) (_ : S N), B.perp N.val)
      calc M.val = B.perp (B.perp M.val) := M.property.symm
        _ ≤ _ := B.perp_anti (iInf₂_le M hM),
    fun C hC ↦ by
      change B.perp (⨅ (N : B.Closed) (_ : S N), B.perp N.val) ≤ C.val
      calc _ ≤ B.perp (B.perp C.val) :=
            B.perp_anti (le_iInf₂ fun N hN ↦ B.perp_anti (hC N hN))
        _ = C.val := C.property⟩

end HForm

end KreinLattice
