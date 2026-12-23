import KreinLattice.Form.Standard
import KreinLattice.Lattice.KreinLattice
import Mathlib

/-!
# Coordinatizations `L ≅ L(E)`

* `Coordinatization α B`: a surjective map `f` from the lattice `α` to the closed subspaces of
  `E` with `x ≼ y ↔ f x ≤ f y` and `f (x′) = (f x)′`, i.e. an isomorphism `L ≅ L(E)`.
* `f_meet`, `f_join`, `f_bot`, `oml`: `f` preserves meets, joins, `0` and the orthomodular law.
* `compl_swap`, `rle_of_atoms`: two lattice lemmas used for the coordinatization.

This connects the lattice side with the vector space side. The existence of such an `f`
(Lemma 5.3 of the paper, Holland 1995, Theorems 3.5 and 3.6) is proved in
`KreinLattice.Form.HBridge` and `KreinLattice.Holland.Theorem`.
-/

namespace KreinLattice.Form

open RelLattice

universe w

section Field

variable {α : Type w} [RelLattice α]
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {I : K →+* K}
variable {B : E →ₛₗ[I] E →ₗ[K] K}

variable (α B) in
/-- **A coordinatization `L ≅ L(E)`**: a surjective map from the lattice to the closed subspaces
that preserves and reflects the order and commutes with `′` (injectivity follows from the
order). This is what Lemma 5.3 of the paper (Holland 1995, Theorems 3.5 and 3.6)
provides. -/
structure Coordinatization where
  /-- The map. -/
  f : α → Closed B
  /-- Every closed subspace is attained. -/
  surj : Function.Surjective f
  /-- `x ≼ y` iff `f x ≤ f y`. -/
  rle_iff : ∀ x y : α, x ≼ y ↔ (f x).val ≤ (f y).val
  /-- `f (x′) = (f x)′`. -/
  compl : ∀ x : α, (f (x′)).val = perp B (f x).val

variable (c : Coordinatization α B)

/-- `f (x ⋏ y) = f x ⊓ f y`: both are the greatest closed lower bound. -/
theorem Coordinatization.f_meet (hR : B.IsRefl) (x y : α) :
    (c.f (x ⋏ y)).val = (c.f x).val ⊓ (c.f y).val := by
  apply le_antisymm
  · exact le_inf ((c.rle_iff _ _).mp (meet_rle_left x y))
      ((c.rle_iff _ _).mp (meet_rle_right x y))
  · -- `f x ⊓ f y` is closed, so it is `f z` for some `z`
    obtain ⟨z, hz⟩ := c.surj ⟨_, inf_closed hR (c.f x) (c.f y)⟩
    have hzv : (c.f z).val = (c.f x).val ⊓ (c.f y).val := by rw [hz]
    have hzx : z ≼ x := (c.rle_iff _ _).mpr (by rw [hzv]; exact inf_le_left)
    have hzy : z ≼ y := (c.rle_iff _ _).mpr (by rw [hzv]; exact inf_le_right)
    have h := (c.rle_iff _ _).mp (rle_meet x y z hzx hzy)
    rwa [hzv] at h

/-- `f (x ⋎ y) = (f x ⊔ f y)′′`, the closure of the sum: both are the least closed upper
bound. -/
theorem Coordinatization.f_join (hR : B.IsRefl) (x y : α) :
    (c.f (x ⋎ y)).val = perp B (perp B ((c.f x).val ⊔ (c.f y).val)) := by
  set S := (c.f x).val ⊔ (c.f y).val
  apply le_antisymm
  · -- `S′′` is closed, so it is `f z` for some `z`
    obtain ⟨z, hz⟩ := c.surj (asClosed hR (perp B S))
    have hzv : (c.f z).val = perp B (perp B S) := by rw [hz]; rfl
    have hxz : x ≼ z := (c.rle_iff _ _).mpr
      (by rw [hzv]; exact le_trans le_sup_left (le_perp_perp hR S))
    have hyz : y ≼ z := (c.rle_iff _ _).mpr
      (by rw [hzv]; exact le_trans le_sup_right (le_perp_perp hR S))
    have h := (c.rle_iff _ _).mp (join_rle x y z hxz hyz)
    rwa [hzv] at h
  · -- `S ≤ f (x ⋎ y)`, which is closed
    have hS : S ≤ (c.f (x ⋎ y)).val :=
      sup_le ((c.rle_iff _ _).mp (rle_join_left x y)) ((c.rle_iff _ _).mp (rle_join_right x y))
    calc perp B (perp B S) ≤ perp B (perp B (c.f (x ⋎ y)).val) :=
          perp_anti B (perp_anti B hS)
      _ = (c.f (x ⋎ y)).val := (c.f (x ⋎ y)).property

/-- `f 𝟎 = ⊥`, using that `⊥` is closed (non-degeneracy). -/
theorem Coordinatization.f_bot (hR : B.IsRefl) (hN : LinearMap.ker B = ⊥) :
    (c.f 𝟎).val = ⊥ := by
  have h0 : perp B (perp B (⊥ : Submodule K E)) = ⊥ := by
    unfold perp
    rw [Submodule.orthogonalBilin_bot, Submodule.orthogonalBilin_top_eq_ker]
    exact hR.ker_flip_eq_bot hN
  obtain ⟨z, hz⟩ := c.surj ⟨⊥, h0⟩
  apply le_antisymm _ bot_le
  have h := (c.rle_iff _ _).mp (zero_rle z)
  rwa [hz] at h

/-- The orthomodular law below `q` in the lattice gives the orthomodular law below `f q`. -/
theorem Coordinatization.oml (hR : B.IsRefl) {q : α} (hq : OMLbelow q) :
    OMLin B (c.f q).val := by
  intro X Y hX hY hXY hYP
  obtain ⟨x, hx⟩ := c.surj ⟨X, hX⟩
  obtain ⟨y, hy⟩ := c.surj ⟨Y, hY⟩
  have hxv : (c.f x).val = X := by rw [hx]
  have hyv : (c.f y).val = Y := by rw [hy]
  have hxy : x ≼ y := (c.rle_iff _ _).mpr (by rw [hxv, hyv]; exact hXY)
  have hyq : y ≼ q := (c.rle_iff _ _).mpr (by rw [hyv]; exact hYP)
  -- apply `f` to `x ⋎ (y ⋏ x′) = y`
  have h := congrArg (fun z ↦ (c.f z).val) (hq x y hxy hyq)
  rwa [c.f_join hR, c.f_meet hR, c.compl, hxv, hyv] at h

end Field

end KreinLattice.Form

/-! ### Two lattice lemmas -/

namespace KreinLattice

open RelLattice

variable {α : Type w} [RelLattice α]

/-- `a ≼ b′` implies `b ≼ a′` (by R2 and R1). -/
theorem compl_swap {a b : α} (h : a ≼ b′) : b ≼ a′ := by
  simpa only [R1] using R2 _ _ h

/-- If every atom below `x` is below `y`, then `x ≼ y` (atomisticity). -/
theorem rle_of_atoms [AC α] {x y : α} (h : ∀ a, IsLatAtom a → a ≼ x → a ≼ y) : x ≼ y := by
  apply Classical.byContradiction; intro hxy
  obtain ⟨b, hb, hbx, hby⟩ := AC.atomistic x y hxy
  exact hby (h b hb hbx)

end KreinLattice
