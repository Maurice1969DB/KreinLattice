import KreinLattice.Form.HFinite
import KreinLattice.Lattice.ProjGeom

/-!
# The converse, part 1: `L(E)` satisfies (A) and (I)

For a non-degenerate hermitian form `B` on `E` over a division ring with involution (covering
`ℝ`, `ℂ` and `ℍ` at once), the closed subspaces form a `RelLattice` (`HForm.relLattice`). This
file shows that this lattice is atomistic with the covering law (`AC`) and has a third atom on
every line (`ThirdAtom`).

The key facts are that finite-dimensional subspaces are closed (`finite_closed`) and that
`M + D v` is closed when `M` is (`sup_span_closed`). Hence the atoms are exactly the lines
`D v` (`point`), and the join with an atom is the sum `M + D v`.
-/

namespace KreinLattice.HForm

open RelLattice

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable (B : HForm D E) (hN : B.NonDegenerate)

/-- The point of a vector: the line `D v` as a closed subspace. -/
def point (v : E) : B.Closed :=
  ⟨D ∙ v, B.finite_closed hN (Submodule.fg_span_singleton v)⟩

/-- Every line `D v` with `v ≠ 0` is an atom: a closed subspace below `D v` is `0` or contains
some `a v` with `a ≠ 0`, hence also `v = a⁻¹ (a v)`. -/
theorem point_atom {v : E} (hv : v ≠ 0) : @IsLatAtom _ (B.relLattice hN) (B.point hN v) := by
  let _ : RelLattice B.Closed := B.relLattice hN
  refine ⟨fun h ↦ hv ?_, fun X hX ↦ ?_⟩
  · -- `v ∈ D v`, so `D v = 0` would give `v = 0`
    have h1 : v ∈ (B.point hN v).val := Submodule.mem_span_singleton_self v
    rw [h] at h1
    exact (Submodule.mem_bot D).1 h1
  · have hX' : X.val ≤ D ∙ v := hX
    by_cases h0 : X.val = ⊥
    · exact Or.inl (Subtype.ext h0)
    · right
      apply Subtype.ext
      apply le_antisymm hX'
      -- `X` contains some `w = a v ≠ 0`
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hX' hw)
      have ha : a ≠ 0 := by rintro rfl; exact hw0 (zero_smul _ _)
      -- hence `v = a⁻¹ (a v) ∈ X`
      have hv' : v = a⁻¹ • (a • v) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      change D ∙ v ≤ X.val
      rw [Submodule.span_singleton_le_iff_mem, hv']
      exact X.val.smul_mem _ hw

/-- Every atom is a line `D v` with `v ≠ 0`: for nonzero `v` in the atom, `D v` is a nonzero
element below it. -/
theorem atom_point {X : B.Closed} (hX : @IsLatAtom _ (B.relLattice hN) X) :
    ∃ v, v ≠ 0 ∧ X = B.point hN v := by
  let _ : RelLattice B.Closed := B.relLattice hN
  have h0 : X.val ≠ ⊥ := fun h ↦ hX.1 (Subtype.ext h)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hle : B.point hN v ≼ X := (Submodule.span_singleton_le_iff_mem v X.val).2 hv
  rcases hX.2 _ hle with h | h
  · exact absurd h (B.point_atom hN hv0).1
  · exact ⟨v, hv0, h.symm⟩

/-- If the points of `u` and `v` differ, then `u ∉ D v`. -/
theorem not_mem_point {u v : E} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (h : B.point hN u ≠ B.point hN v) : u ∉ D ∙ v := by
  let _ : RelLattice B.Closed := B.relLattice hN
  intro huv
  have hle : B.point hN u ≼ B.point hN v := (Submodule.span_singleton_le_iff_mem u _).2 huv
  rcases (B.point_atom hN hv0).2 _ hle with h0 | h0
  · exact (B.point_atom hN hu0).1 h0
  · exact h h0

/-- The join with a point is the sum: `M ⋎ D v = M + D v`, since `M + D v` is already closed
(`sup_span_closed`). -/
theorem join_point_val (M : B.Closed) (v : E) :
    B.perp (B.perp M.val ⊓ B.perp (D ∙ v)) = M.val ⊔ D ∙ v := by
  rw [← B.perp_sup, B.sup_span_closed M.property v]

/-- `L(E)` is atomistic and has the covering law (axiom (A) without infinite height).
* Atomistic: if `x ≰ y`, take `v ∈ x \ y`; then `D v` is an atom below `x` and not below `y`.
* Covering law: let `p = D v ≰ x` and `x ≤ z ≤ x + D v`. If `z ≰ x`, take `w = m + a v` in
  `z \ x` (`m ∈ x`); then `a ≠ 0`, so `v = a⁻¹ (w − m) ∈ z` and `z = x + D v`. -/
theorem ac : @AC _ (B.relLattice hN) := by
  let _ : RelLattice B.Closed := B.relLattice hN
  refine ⟨fun x y hxy ↦ ?_, fun p x z hp hpx hxz hzx ↦ ?_⟩
  · -- atomistic
    have hxy' : ¬ x.val ≤ y.val := hxy
    obtain ⟨v, hvx, hvy⟩ := (not_le_iff_exists_mem_notMem).1 hxy'
    have hv0 : v ≠ 0 := by rintro rfl; exact hvy y.val.zero_mem
    refine ⟨B.point hN v, B.point_atom hN hv0, ?_, ?_⟩
    · exact (Submodule.span_singleton_le_iff_mem v x.val).2 hvx
    · intro h
      exact hvy ((Submodule.span_singleton_le_iff_mem v y.val).1 h)
  · -- covering law: `p` is a point `D v`
    obtain ⟨v, _, rfl⟩ := B.atom_point hN hp
    have hxz' : x.val ≤ z.val := hxz
    have hzx' : z.val ≤ x.val ⊔ D ∙ v := by
      have h : z.val ≤ B.perp (B.perp x.val ⊓ B.perp (D ∙ v)) := hzx
      rwa [B.join_point_val] at h
    by_cases hz : z.val ≤ x.val
    · exact Or.inl (Subtype.ext (le_antisymm hz hxz'))
    · right
      apply Subtype.ext
      change z.val = B.perp (B.perp x.val ⊓ B.perp (D ∙ v))
      rw [B.join_point_val]
      apply le_antisymm hzx'
      -- some `w = m + a v` in `z \ x`
      obtain ⟨w, hwz, hwx⟩ := (not_le_iff_exists_mem_notMem).1 hz
      obtain ⟨m, hm, s, hs, rfl⟩ := Submodule.mem_sup.1 (hzx' hwz)
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hs
      have ha : a ≠ 0 := by
        rintro rfl
        exact hwx (by simpa using hm)
      -- `v = a⁻¹ (w − m) ∈ z`
      have hvz : v ∈ z.val := by
        have e : v = a⁻¹ • ((m + a • v) - m) := by
          rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha, one_smul]
        rw [e]
        exact z.val.smul_mem _ (z.val.sub_mem hwz (hxz' hm))
      exact sup_le hxz' ((Submodule.span_singleton_le_iff_mem v z.val).2 hvz)

/-- Axiom (I) in `L(E)`: the line through distinct points `D u` and `D v` contains the third
point `D (u + v)`. -/
theorem thirdAtom : @ThirdAtom _ (B.relLattice hN) := by
  let _ : RelLattice B.Closed := B.relLattice hN
  refine ⟨fun a b ha hb hab ↦ ?_⟩
  obtain ⟨u, hu0, rfl⟩ := B.atom_point hN ha
  obtain ⟨v, hv0, rfl⟩ := B.atom_point hN hb
  have hvu : v ∉ D ∙ u := B.not_mem_point hN hv0 hu0 (Ne.symm hab)
  have huv : u ∉ D ∙ v := B.not_mem_point hN hu0 hv0 hab
  -- `u + v ≠ 0`, otherwise `v = −u ∈ D u`
  have hs0 : u + v ≠ 0 := by
    intro h
    apply hvu
    rw [eq_neg_of_add_eq_zero_right h]
    exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self u)
  refine ⟨B.point hN (u + v), B.point_atom hN hs0, ?_, ?_, ?_⟩
  · -- `D (u + v)` lies below `D u + D v`
    change D ∙ (u + v) ≤ B.perp (B.perp (D ∙ u) ⊓ B.perp (D ∙ v))
    rw [← B.perp_sup, B.sup_span_closed (M := D ∙ u) (B.point hN u).property v,
      Submodule.span_singleton_le_iff_mem]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self u)
      (Submodule.mem_span_singleton_self v)
  · -- not `D u`: otherwise `v = (u + v) − u ∈ D u`
    intro h
    have h1 : u + v ∈ (B.point hN (u + v)).val := Submodule.mem_span_singleton_self _
    rw [h] at h1
    apply hvu
    rw [show v = (u + v) - u by abel]
    exact Submodule.sub_mem _ h1 (Submodule.mem_span_singleton_self u)
  · -- not `D v`: otherwise `u = (u + v) − v ∈ D v`
    intro h
    have h1 : u + v ∈ (B.point hN (u + v)).val := Submodule.mem_span_singleton_self _
    rw [h] at h1
    apply huv
    rw [show u = (u + v) - v by abel]
    exact Submodule.sub_mem _ h1 (Submodule.mem_span_singleton_self v)

end KreinLattice.HForm
