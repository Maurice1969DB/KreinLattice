import KreinLattice.Main.Isomorphism
import KreinLattice.Lattice.Reduction
import KreinLattice.Form.HForm
import KreinLattice.Converse.K2

/-!
# The interval `[n, n′]` is the lattice of the quotient `N′ / N`

Let `B` be a non-degenerate hermitian form on `E` over a division ring with involution, and
`N` a closed subspace with `N ≤ N′`. On the quotient space `N′ / N` the form
`B̄([x], [y]) = B(x, y)` is well defined and non-degenerate. The closed subspaces `X` with
`N ≤ X ≤ N′` correspond to the closed subspaces of `N′ / N`, by `X ↦ X / N`, and this
correspondence respects the order and `′`.

This is pure algebra: no topology, and any division ring (so `ℝ`, `ℂ` and `ℍ`).

## Main definitions and results

* `HForm.RedSpace`: the quotient `N′ / N`;
* `HForm.redForm`: the form on it, with `redForm_mk`;
* `HForm.redForm_nonDegenerate`: it is non-degenerate when `N` is closed;
* `HForm.perp_bar`: `(X / N)′ = X′ / N` for `X ≤ N′`;
* `HForm.bar_surj`: every closed subspace of `N′ / N` is `T / N` with `T` closed;
* `HForm.redForm_k1k2`: (K1) and (K2) pass to the quotient;
* `HForm.intervalIso`: the isomorphism of `[n, n′]` with the lattice of `N′ / N`.
-/

namespace KreinLattice.HForm

open RelLattice

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable (B : HForm D E) (N : Submodule D E)

/-! ### The quotient and its form -/

/-- `N`, as a subspace of `N′` (only its part inside `N′`; all of `N` when `N ≤ N′`). -/
abbrev redKer : Submodule D (B.perp N) := N.comap (B.perp N).subtype

/-- The reduced space `N′ / N`. -/
abbrev RedSpace : Type _ := (B.perp N) ⧸ B.redKer N

/-- `B(x, y)` for `x, y ∈ N′` depends only on the classes of `x` and `y` modulo `N`. -/
theorem red_wd (a₁ a₂ b₁ b₂ : B.perp N) (h₁ : a₁ - b₁ ∈ B.redKer N)
    (h₂ : a₂ - b₂ ∈ B.redKer N) : B a₁.val a₂.val = B b₁.val b₂.val := by
  -- `a₁ − b₁ ∈ N` is orthogonal to `a₂ ∈ N′`, and `a₂ − b₂ ∈ N` to `b₁ ∈ N′`
  have e1 : B (a₁.val - b₁.val) a₂.val = 0 := a₂.property _ h₁
  have e2 : B b₁.val (a₂.val - b₂.val) = 0 := B.orth_symm.mp (b₁.property _ h₂)
  calc B a₁.val a₂.val = B ((a₁.val - b₁.val) + b₁.val) a₂.val := by rw [sub_add_cancel]
    _ = B b₁.val a₂.val := by rw [B.add_left, e1, zero_add]
    _ = B b₁.val ((a₂.val - b₂.val) + b₂.val) := by rw [sub_add_cancel]
    _ = B b₁.val b₂.val := by rw [B.add_right, e2, zero_add]

/-- **The form on `N′ / N`**: `B̄([x], [y]) = B(x, y)`. -/
def redForm : HForm D (B.RedSpace N) where
  toFun q₁ q₂ := Quotient.liftOn₂' q₁ q₂ (fun x y ↦ B x.val y.val)
    (fun a₁ a₂ b₁ b₂ h₁ h₂ ↦ B.red_wd N a₁ a₂ b₁ b₂
      ((Submodule.quotientRel_def _).mp h₁) ((Submodule.quotientRel_def _).mp h₂))
  add_left q q' r := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨x', rfl⟩ := Submodule.Quotient.mk_surjective _ q'
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ r
    exact B.add_left x.val x'.val y.val
  smul_left a q r := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ r
    exact B.smul_left a x.val y.val
  herm q r := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ r
    exact B.herm x.val y.val

/-- The form on classes. -/
theorem redForm_mk (x y : B.perp N) :
    B.redForm N (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x.val y.val := rfl

/-- **The form on `N′ / N` is non-degenerate** when `N` is closed: if `[x]` is orthogonal to
everything, then `x ∈ N′′ = N`. -/
theorem redForm_nonDegenerate (hNc : B.perp (B.perp N) = N) : (B.redForm N).NonDegenerate := by
  intro q hq
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.Quotient.mk_eq_zero]
  have hx : x.val ∈ B.perp (B.perp N) := fun m hm ↦
    B.orth_symm.mp (hq (Submodule.Quotient.mk ⟨m, hm⟩))
  rw [hNc] at hx
  exact hx

/-! ### Subspaces of the quotient -/

/-- The image `X / N` of a subspace `X` in `N′ / N` (of its part inside `N′`). -/
def bar (X : Submodule D E) : Submodule D (B.RedSpace N) :=
  (X.comap (B.perp N).subtype).map (B.redKer N).mkQ

/-- For `N ≤ X`: the class of `x` lies in `X / N` iff `x ∈ X`. -/
theorem mk_mem_bar {X : Submodule D E} (hNX : N ≤ X) (x : B.perp N) :
    Submodule.Quotient.mk x ∈ B.bar N X ↔ x.val ∈ X := by
  constructor
  · rintro ⟨x', hx', h⟩
    -- `x′ ∈ X` has the same class, so `x′ − x ∈ N ≤ X`
    have hk : x' - x ∈ B.redKer N := (Submodule.Quotient.eq _).mp h
    have hk' : x'.val - x.val ∈ X := hNX hk
    have : x.val = x'.val - (x'.val - x.val) := by abel
    rw [this]
    exact X.sub_mem hx' hk'
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- For `X ≤ N′`: the class of `y` is orthogonal to `X / N` iff `y ⊥ X`. -/
theorem mk_mem_perp_bar {X : Submodule D E} (hXG : X ≤ B.perp N) (y : B.perp N) :
    Submodule.Quotient.mk y ∈ (B.redForm N).perp (B.bar N X) ↔ y.val ∈ B.perp X := by
  constructor
  · intro h x hx
    exact h (Submodule.Quotient.mk ⟨x, hXG hx⟩) ⟨⟨x, hXG hx⟩, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x.val hx

/-- **`(X / N)′ = X′ / N`** for `X ≤ N′`. -/
theorem perp_bar {X : Submodule D E} (hXG : X ≤ B.perp N) :
    (B.redForm N).perp (B.bar N X) = B.bar N (B.perp X) := by
  ext q
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [B.mk_mem_perp_bar N hXG,
    B.mk_mem_bar N ((B.le_perp_perp N).trans (B.perp_anti hXG))]

/-- `X / N ≤ Y / N` iff `X ≤ Y`, for `X ≤ N′` and `N ≤ Y`. -/
theorem bar_le_iff {X Y : Submodule D E} (hNY : N ≤ Y) (hXG : X ≤ B.perp N) :
    B.bar N X ≤ B.bar N Y ↔ X ≤ Y := by
  constructor
  · intro h x hx
    have : Submodule.Quotient.mk (⟨x, hXG hx⟩ : B.perp N) ∈ B.bar N Y :=
      h ⟨⟨x, hXG hx⟩, hx, rfl⟩
    exact (B.mk_mem_bar N hNY _).mp this
  · intro h
    exact Submodule.map_mono (Submodule.comap_mono h)

/-- **Every closed subspace of `N′ / N` is `T / N`** for a closed `T` with `N ≤ T ≤ N′`:
take for `T` the vectors of `N′` whose class lies in `Y`. It is closed because
`T′′ / N = (T / N)′′ = Y′′ = Y = T / N`. -/
theorem bar_surj (hNn : N ≤ B.perp N) {Y : Submodule D (B.RedSpace N)}
    (hY : (B.redForm N).perp ((B.redForm N).perp Y) = Y) :
    ∃ T : Submodule D E, N ≤ T ∧ T ≤ B.perp N ∧ B.perp (B.perp T) = T ∧ B.bar N T = Y := by
  let T : Submodule D E := (Y.comap (B.redKer N).mkQ).map (B.perp N).subtype
  have hTG : T ≤ B.perp N := by
    rintro _ ⟨y, -, rfl⟩
    exact y.property
  have hNT : N ≤ T := fun m hm ↦ by
    refine ⟨⟨m, hNn hm⟩, ?_, rfl⟩
    change Submodule.Quotient.mk (⟨m, hNn hm⟩ : B.perp N) ∈ Y
    rw [(Submodule.Quotient.mk_eq_zero _).mpr (show (⟨m, hNn hm⟩ : B.perp N) ∈
      B.redKer N from hm)]
    exact Y.zero_mem
  -- `T / N = Y`
  have hbar : B.bar N T = Y := by
    ext q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [B.mk_mem_bar N hNT]
    constructor
    · rintro ⟨y', hy', h⟩
      have : y' = y := Subtype.ext h
      subst this
      exact hy'
    · intro h
      exact ⟨y, h, rfl⟩
  -- `T` is closed
  have hTc : B.perp (B.perp T) = T := by
    apply le_antisymm _ (B.le_perp_perp T)
    have hZG : B.perp (B.perp T) ≤ B.perp N :=
      B.perp_anti ((B.le_perp_perp N).trans (B.perp_anti hTG))
    refine (B.bar_le_iff N hNT hZG).mp ?_
    rw [← B.perp_bar N (B.perp_anti hNT), ← B.perp_bar N hTG, hbar, hY]
  exact ⟨T, hNT, hTG, hTc, hbar⟩

/-- **The projection property passes to the quotient.** If below `A` (with `N ≤ A ≤ N′`)
every closed `X ≥ N` has the projection property, then `A / N` has the projection property
in `N′ / N`. -/
theorem projection_bar (hNn : N ≤ B.perp N) {A : Submodule D E} (hNA : N ≤ A)
    (h : ∀ X : Submodule D E, B.perp (B.perp X) = X → N ≤ X → X ≤ A →
      ∀ z ∈ A, ∃ a ∈ X, z - a ∈ B.perp X) :
    (B.redForm N).Projection (B.bar N A) := by
  intro Xb hXb hXbA q hq
  -- lift the closed subspace and the vector
  obtain ⟨T, hNT, hTG, hTc, rfl⟩ := B.bar_surj N hNn hXb
  have hTA : T ≤ A := (B.bar_le_iff N hNA hTG).mp hXbA
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hz : z.val ∈ A := (B.mk_mem_bar N hNA z).mp hq
  obtain ⟨a, ha, hb⟩ := h T hTc hNT hTA z.val hz
  refine ⟨Submodule.Quotient.mk ⟨a, hTG ha⟩, (B.mk_mem_bar N hNT _).mpr ha, ?_⟩
  rw [← Submodule.Quotient.mk_sub]
  exact (B.mk_mem_perp_bar N hTG _).mpr hb

/-- **(K1) and (K2) in the quotient.** Let `A`, `C` lie between `N` and `N′` with `A′ = C`,
`C′ = A`, `A ∩ C ≤ N`, and the projection property below `A` and below `C`. Then in
`N′ / N` the subspace `A / N` is closed, meets its orthogonal complement in `0`, and the
orthomodular law holds below it and below its complement. -/
theorem redForm_k1k2 (hNn : N ≤ B.perp N) {A C : Submodule D E}
    (hNA : N ≤ A) (hAG : A ≤ B.perp N) (hNC : N ≤ C) (hCG : C ≤ B.perp N)
    (hAC : B.perp A = C) (hCA : B.perp C = A) (hK : A ⊓ C ≤ N)
    (hpA : ∀ X : Submodule D E, B.perp (B.perp X) = X → N ≤ X → X ≤ A →
      ∀ z ∈ A, ∃ a ∈ X, z - a ∈ B.perp X)
    (hpC : ∀ X : Submodule D E, B.perp (B.perp X) = X → N ≤ X → X ≤ C →
      ∀ z ∈ C, ∃ a ∈ X, z - a ∈ B.perp X) :
    (B.redForm N).perp ((B.redForm N).perp (B.bar N A)) = B.bar N A ∧
    B.bar N A ⊓ (B.redForm N).perp (B.bar N A) = ⊥ ∧
    (B.redForm N).OMLin (B.bar N A) ∧
    (B.redForm N).OMLin ((B.redForm N).perp (B.bar N A)) := by
  have hperpA : (B.redForm N).perp (B.bar N A) = B.bar N C := by
    rw [B.perp_bar N hAG, hAC]
  have hperpC : (B.redForm N).perp (B.bar N C) = B.bar N A := by
    rw [B.perp_bar N hCG, hCA]
  refine ⟨by rw [hperpA, hperpC], ?_, ?_, ?_⟩
  · -- a class in `A / N` and `C / N` comes from `A ∩ C ≤ N`
    rw [hperpA]
    refine le_antisymm ?_ bot_le
    rintro q ⟨hqA, hqC⟩
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have h1 := (B.mk_mem_bar N hNA g).mp hqA
    have h2 := (B.mk_mem_bar N hNC g).mp hqC
    exact (Submodule.mem_bot _).2 ((Submodule.Quotient.mk_eq_zero _).mpr (hK ⟨h1, h2⟩))
  · exact (B.redForm N).oml_of_projection (B.projection_bar N hNn hNA hpA)
  · rw [hperpA]
    exact (B.redForm N).oml_of_projection (B.projection_bar N hNn hNC hpC)

/-! ### The isomorphism -/

/-- **The interval `[n, n′]` is the lattice of `N′ / N`.** For a closed `N ≤ N′`, the map
`X ↦ X / N` is an isomorphism from the interval `[n, n′]` of `L(E)` onto the lattice of
closed subspaces of `N′ / N` with the form `B̄`: it is onto, respects the order both ways,
and `(X′) / N = (X / N)′`. -/
def intervalIso (hN : B.NonDegenerate) (n : B.Closed) (hn : n.val ≤ B.perp n.val) :
    letI := B.relLattice hN
    @LatIso (Interval n) (B.redForm n.val).Closed (Interval.relLattice n hn)
      ((B.redForm n.val).relLattice (B.redForm_nonDegenerate n.val n.property)) :=
  letI := B.relLattice hN
  letI := Interval.relLattice n hn
  letI := (B.redForm n.val).relLattice (B.redForm_nonDegenerate n.val n.property)
  { g := fun x ↦ ⟨B.bar n.val x.val.val, by
      -- `(X/N)′′ = X′′/N = X/N`
      have hNX : n.val ≤ x.val.val := x.property.1
      have hXG : x.val.val ≤ B.perp n.val := x.property.2
      rw [B.perp_bar n.val hXG, B.perp_bar n.val (B.perp_anti hNX), x.val.property]⟩
    surj := fun Y ↦ by
      obtain ⟨T, hNT, hTG, hTc, hbar⟩ := B.bar_surj n.val hn Y.property
      exact ⟨⟨⟨T, hTc⟩, hNT, hTG⟩, Subtype.ext hbar⟩
    rle_iff := fun x y ↦ (B.bar_le_iff n.val y.property.1 x.property.2).symm
    compl := fun x ↦ Subtype.ext (B.perp_bar n.val x.property.2).symm }

end KreinLattice.HForm
