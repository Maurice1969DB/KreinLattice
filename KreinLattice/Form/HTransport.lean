import KreinLattice.Form.HBridge
import Mathlib
import KreinLattice.Form.Coordinatization
import KreinLattice.Coord.Homogeneous
import KreinLattice.Lattice.SpaceOfLattice

/-!
# Transport along an isomorphism of division rings

`hcoordinatization` (in `Form.HBridge`) coordinatizes the lattice over its own division ring
`Dᵐᵒᵖ`, while the results over ℍ concern a space over ℍ. An isomorphism `φ : D ≃+* S` with
`φ(c*) = φ(c)*` bridges the gap, for any target division ring `S` with involution:

* `Transported φ E`: the same vectors as an `S`-module, `c • x := φ⁻¹(c) • x`;
* `formOver φ B hφ`: `B′(x, y) = φ(B(x, y))`, again an `HForm`;
* `subTo`, `subBack`, `subTo_perp`: the same subspaces, with the same orthogonality;
* `nonDegenerate_over`, `Coordinatization.transport`.

It also fixes a unit point `Kt.unitPoint` of a Krein lattice, which determines the division
ring and the vector space.
-/

universe w

namespace KreinLattice

/-! ### The unit point of a Krein lattice -/

namespace KreinLattice

variable {α : Type w} [RelLattice α]

set_option linter.dupNamespace false in
/-- A chosen unit point `E ≠ o` in the space of a Krein lattice (`Space.unitPoint_exists`). -/
noncomputable def unitPoint [AC α] [ThirdAtom α] [DimThree α] (Kt : KreinLattice α) {b : α}
    (hb : IsLatAtom b) : (Kt.space hb).UnitPoint :=
  ⟨Classical.choose (Kt.space hb).unitPoint_exists,
    (Classical.choose_spec (Kt.space hb).unitPoint_exists).1,
    (Classical.choose_spec (Kt.space hb).unitPoint_exists).2⟩

end KreinLattice

end KreinLattice

namespace KreinLattice

open RelLattice

namespace HForm

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable {S : Type*} [DivisionRing S] [StarRing S]

/-- `E` as a space over `S` via `φ : D ≃+* S`: the same vectors with a new scalar action. -/
@[nolint unusedArguments]
def Transported (_φ : D ≃+* S) (E : Type*) : Type _ := E

variable (φ : D ≃+* S)

instance : AddCommGroup (Transported φ E) := inferInstanceAs (AddCommGroup E)

/-- `c • x := φ⁻¹(c) • x`. -/
noncomputable instance : Module S (Transported φ E) := Module.compHom E φ.symm.toRingHom

/-- A vector of `E` as a vector of `Transported φ E`. -/
def toV (x : E) : Transported φ E := x

/-- A vector of `Transported φ E` as a vector of `E`. -/
def ofV (x : Transported φ E) : E := x

/-- The form over `S`, `B′(x, y) = φ(B(x, y))`; hermitian since `φ` respects the involution
(`hφ`). -/
noncomputable def formOver (B : HForm D E) (hφ : ∀ c : D, φ (star c) = star (φ c)) :
    HForm S (Transported φ E) where
  toFun x y := φ (B (ofV φ x) (ofV φ y))
  add_left x x' y := by
    change φ (B (ofV φ x + ofV φ x') (ofV φ y)) = _
    rw [B.add_left, map_add]
  smul_left a x y := by
    change φ (B (φ.symm a • ofV φ x) (ofV φ y)) = _
    rw [B.smul_left, map_mul, RingEquiv.apply_symm_apply]
  herm x y := by
    rw [B.herm', hφ]

/-- A subspace over `D`, seen over `S`. -/
def subTo (M : Submodule D E) : Submodule S (Transported φ E) where
  carrier := {x | ofV φ x ∈ M}
  add_mem' ha hb := M.add_mem ha hb
  zero_mem' := M.zero_mem
  smul_mem' c _ hx := M.smul_mem (φ.symm c) hx

/-- A subspace over `S`, seen over `D`. -/
def subBack (N : Submodule S (Transported φ E)) : Submodule D E where
  carrier := {x | toV φ x ∈ N}
  add_mem' ha hb := N.add_mem ha hb
  zero_mem' := N.zero_mem
  smul_mem' a x hx := by
    have e : (φ a • toV φ x : Transported φ E) = toV φ (a • x) := by
      change φ.symm (φ a) • x = a • x
      rw [RingEquiv.symm_apply_apply]
    change toV φ (a • x) ∈ N
    exact e ▸ N.smul_mem _ hx

omit [StarRing D] [StarRing S] in
/-- `subTo` preserves and reflects the order. -/
theorem subTo_le_iff (M N : Submodule D E) : subTo φ M ≤ subTo φ N ↔ M ≤ N :=
  ⟨fun h x hx ↦ h (x := toV φ x) hx, fun h _ hx ↦ h hx⟩

omit [StarRing D] [StarRing S] in
/-- `subTo φ (subBack φ N) = N`. -/
theorem subTo_back (N : Submodule S (Transported φ E)) : subTo φ (subBack φ N) = N := by
  ext x; exact Iff.rfl

omit [StarRing D] [StarRing S] in
/-- `subBack φ (subTo φ M) = M`. -/
theorem subBack_to (M : Submodule D E) : subBack φ (subTo φ M) = M := by
  ext x; exact Iff.rfl

/-- `subTo` commutes with orthogonal complements. -/
theorem subTo_perp (B : HForm D E) (hφ : ∀ c : D, φ (star c) = star (φ c))
    (M : Submodule D E) : subTo φ (B.perp M) = (formOver φ B hφ).perp (subTo φ M) := by
  ext x
  change (∀ m ∈ M, B m (ofV φ x) = 0) ↔ ∀ y ∈ subTo φ M, φ (B (ofV φ y) (ofV φ x)) = 0
  constructor
  · intro h y hy
    rw [h (ofV φ y) hy, map_zero]
  · intro h m hm
    exact (map_eq_zero_iff φ φ.injective).1 (h (toV φ m) hm)

/-- A closed subspace stays closed over `S`. -/
theorem subTo_closed (B : HForm D E) (hφ : ∀ c : D, φ (star c) = star (φ c))
    (M : Submodule D E) (hM : B.perp (B.perp M) = M) :
    (formOver φ B hφ).perp ((formOver φ B hφ).perp (subTo φ M)) = subTo φ M := by
  rw [← subTo_perp φ B hφ, ← subTo_perp φ B hφ, hM]

/-- Non-degeneracy is preserved. -/
theorem nonDegenerate_over (B : HForm D E) (hφ : ∀ c : D, φ (star c) = star (φ c))
    (hN : B.NonDegenerate) : (formOver φ B hφ).NonDegenerate := by
  exact fun x hx ↦ hN (ofV φ x) fun y ↦ (map_eq_zero_iff φ φ.injective).1 (hx (toV φ y))

variable {α : Type w} [RelLattice α]

/-- A coordinatization over `D` gives one over `S`: the same map, with each subspace read over
`S`. -/
noncomputable def Coordinatization.transport {B : HForm D E} (c : Coordinatization α B)
    (hφ : ∀ c : D, φ (star c) = star (φ c)) : Coordinatization α (formOver φ B hφ) where
  f x := ⟨subTo φ (c.f x).val, subTo_closed φ B hφ _ (c.f x).property⟩
  surj N := by
    have hT : B.perp (B.perp (subBack φ N.val)) = subBack φ N.val := by
      rw [← subBack_to φ (B.perp (B.perp (subBack φ N.val))), subTo_perp φ B hφ,
        subTo_perp φ B hφ, subTo_back, N.property]
    obtain ⟨x, hx⟩ := c.surj ⟨_, hT⟩
    refine ⟨x, Subtype.ext ?_⟩
    change subTo φ (c.f x).val = N.val
    rw [hx, subTo_back]
  rle_iff x y := by
    rw [c.rle_iff]
    exact (subTo_le_iff φ _ _).symm
  compl x := by
    change subTo φ (c.f (x′)).val = _
    rw [c.compl, subTo_perp φ B hφ]

end HForm

end KreinLattice
