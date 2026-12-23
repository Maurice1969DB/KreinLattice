import KreinLattice.Form.HStep6
import KreinLattice.Form.Coordinatization
import KreinLattice.Coord.Homogeneous

/-!
# Coordinatization by a hermitian form over a division ring

Mathlib's sesquilinear forms need a commutative ring, so for ℍ the bridge from the lattice to
the vector space goes through `HForm`, over any division ring with involution.

* `Coordinatization α B`: an isomorphism `L ≅ L(E)` for a hermitian form `B`; meet, join, `0`
  and the orthomodular law are preserved (`f_meet`, `f_join`, `f_bot`, `oml`).
* `PointSystem`, `PointSystem.PolarVia` (Holland 1995, Theorem 3.6), `compl_eq`, `closed`,
  `surj`, `coordinatization`: a point system compatible with the form gives a
  coordinatization.
* `Space.UnitPoint.hpointSystem`: `flat` is a point system over the division ring `Dᵐᵒᵖ`;
  `hcoordinatization`.
* `krein_lattice`: a Krein lattice with `L ≅ L(E)` over ℍ gives `E = P ⊕ P′` with `P`, `P′`
  definite and complete, and the `J`-structure (`KreinWithJ`).
-/

namespace KreinLattice

open RelLattice

universe w

namespace HForm

variable {α : Type w} [RelLattice α]
variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable (B : HForm D E)

/-! ### Coordinatization -/

variable (α) in
/-- A coordinatization `L ≅ L(E)` for a hermitian form over a division ring: a surjective
order embedding onto the closed subspaces that sends `′` to the orthogonal complement. -/
structure Coordinatization where
  /-- the map -/
  f : α → B.Closed
  /-- every closed subspace is attained -/
  surj : Function.Surjective f
  /-- `x ≼ y` iff `f x ⊆ f y` -/
  rle_iff : ∀ x y : α, x ≼ y ↔ (f x).val ≤ (f y).val
  /-- `f(x′) = (f x)′` -/
  compl : ∀ x : α, (f (x′)).val = B.perp (f x).val

variable {B}
variable (c : Coordinatization α B)

/-- `f(x ⋏ y) = f x ∩ f y`. -/
theorem Coordinatization.f_meet (x y : α) :
    (c.f (x ⋏ y)).val = (c.f x).val ⊓ (c.f y).val := by
  apply le_antisymm
  · exact le_inf ((c.rle_iff _ _).mp (meet_rle_left x y))
      ((c.rle_iff _ _).mp (meet_rle_right x y))
  · obtain ⟨z, hz⟩ := c.surj ⟨_, B.inf_closed (c.f x) (c.f y)⟩
    have hzv : (c.f z).val = (c.f x).val ⊓ (c.f y).val := by rw [hz]
    have hzx : z ≼ x := (c.rle_iff _ _).mpr (by rw [hzv]; exact inf_le_left)
    have hzy : z ≼ y := (c.rle_iff _ _).mpr (by rw [hzv]; exact inf_le_right)
    have h := (c.rle_iff _ _).mp (rle_meet x y z hzx hzy)
    rwa [hzv] at h

/-- `f(x ⋎ y) = (f x + f y)′′`. -/
theorem Coordinatization.f_join (x y : α) :
    (c.f (x ⋎ y)).val = B.perp (B.perp ((c.f x).val ⊔ (c.f y).val)) := by
  set S := (c.f x).val ⊔ (c.f y).val
  apply le_antisymm
  · obtain ⟨z, hz⟩ := c.surj (B.asClosed (B.perp S))
    have hzv : (c.f z).val = B.perp (B.perp S) := by rw [hz]; rfl
    have hxz : x ≼ z := (c.rle_iff _ _).mpr
      (by rw [hzv]; exact le_trans le_sup_left (B.le_perp_perp S))
    have hyz : y ≼ z := (c.rle_iff _ _).mpr
      (by rw [hzv]; exact le_trans le_sup_right (B.le_perp_perp S))
    have h := (c.rle_iff _ _).mp (join_rle x y z hxz hyz)
    rwa [hzv] at h
  · have hS : S ≤ (c.f (x ⋎ y)).val :=
      sup_le ((c.rle_iff _ _).mp (rle_join_left x y)) ((c.rle_iff _ _).mp (rle_join_right x y))
    calc B.perp (B.perp S) ≤ B.perp (B.perp (c.f (x ⋎ y)).val) :=
          B.perp_anti (B.perp_anti hS)
      _ = (c.f (x ⋎ y)).val := (c.f (x ⋎ y)).property

/-- `f(𝟎) = {0}` for a non-degenerate form. -/
theorem Coordinatization.f_bot (hN : B.NonDegenerate) : (c.f 𝟎).val = ⊥ := by
  obtain ⟨z, hz⟩ := c.surj ⟨⊥, B.bot_closed hN⟩
  apply le_antisymm _ bot_le
  have h := (c.rle_iff _ _).mp (zero_rle z)
  rwa [hz] at h

/-- The orthomodular law below `q` gives the orthomodular law below `f q`. -/
theorem Coordinatization.oml {q : α} (hq : OMLbelow q) : B.OMLin (c.f q).val := by
  intro X Y hX hY hXY hYP
  obtain ⟨x, hx⟩ := c.surj ⟨X, hX⟩
  obtain ⟨y, hy⟩ := c.surj ⟨Y, hY⟩
  have hxv : (c.f x).val = X := by rw [hx]
  have hyv : (c.f y).val = Y := by rw [hy]
  have hxy : x ≼ y := (c.rle_iff _ _).mpr (by rw [hxv, hyv]; exact hXY)
  have hyq : y ≼ q := (c.rle_iff _ _).mpr (by rw [hyv]; exact hYP)
  have h := congrArg (fun z ↦ (c.f z).val) (hq x y hxy hyq)
  rwa [c.f_join, c.f_meet, c.compl, hxv, hyv] at h

/-- K1 and K2 are preserved: for a Krein lattice and `P := f p`, `P` is closed, `P ∩ P′ = 0`,
and the orthomodular law holds below `P` and below `P′`. -/
theorem Coordinatization.krein (hN : B.NonDegenerate) (Kt : KreinLattice α) :
    B.perp (B.perp (c.f Kt.p).val) = (c.f Kt.p).val ∧
    (c.f Kt.p).val ⊓ B.perp (c.f Kt.p).val = ⊥ ∧
    B.OMLin (c.f Kt.p).val ∧ B.OMLin (B.perp (c.f Kt.p).val) := by
  have hP' : B.perp (c.f Kt.p).val = (c.f (Kt.p′)).val := (c.compl Kt.p).symm
  refine ⟨(c.f Kt.p).property, ?_, c.oml Kt.K2, ?_⟩
  · rw [hP', ← c.f_meet, Kt.K1, c.f_bot hN]
  · rw [hP']; exact c.oml Kt.K2'

/-! ### Point systems -/

variable (α D E) in
/-- A point system over a division ring: an order embedding `g` such that every
one-dimensional subspace is `g c` for an atom `c`. -/
structure PointSystem where
  /-- the map -/
  g : α → Submodule D E
  /-- `x ≼ y` iff `g x ⊆ g y` -/
  rle_iff : ∀ x y : α, x ≼ y ↔ g x ≤ g y
  /-- every `span {w}`, `w ≠ 0`, is `g c` for an atom `c` -/
  all : ∀ w : E, w ≠ 0 → ∃ c : α, IsLatAtom c ∧ g c = Submodule.span D {w}

variable (G : PointSystem α D E)

/-- The polarity `′` is induced by `B`: for atoms `a`, `c`, `c ≼ a′` iff `g c ⊥ g a`.

This is the conclusion of Holland (1995), Theorem 3.6, case (H): for a polarity (Definition
3.2; isotropic vectors allowed) with a non-isotropic point, in characteristic `≠ 2` and
dimension `≥ 3`, the division ring has an involution and `E` carries a hermitian form with
the same orthogonality, linear in the first argument (Definition 1.1, as `HForm`). See also
Birkhoff–von Neumann (1936, §14), Baer, *Linear Algebra and Projective Geometry* (1952),
Ch. IV, and Maeda–Maeda, *Theory of Symmetric Lattices* (1970), Theorem 34.5. It is proved
for our lattices in `Holland.Theorem` (`holland_36`, `holland_36_lattice`). -/
def PointSystem.PolarVia (B : HForm D E) : Prop :=
  ∀ a c : α, IsLatAtom a → IsLatAtom c → (c ≼ a′ ↔ G.g c ≤ B.perp (G.g a))

omit [StarRing D] in
/-- Subspaces are compared through their points. -/
theorem PointSystem.le_of_points {M N : Submodule D E}
    (h : ∀ c, IsLatAtom c → G.g c ≤ M → G.g c ≤ N) : M ≤ N := by
  intro w hw
  rcases eq_or_ne w 0 with rfl | hw0
  · exact N.zero_mem
  obtain ⟨c, hc, e⟩ := G.all w hw0
  have h1 : G.g c ≤ M := by rwa [e, Submodule.span_singleton_le_iff_mem]
  have h2 := h c hc h1
  rwa [e, Submodule.span_singleton_le_iff_mem] at h2

omit [RelLattice α] in
/-- Orthogonality of subspaces is symmetric. -/
theorem le_perp_comm {M N : Submodule D E} (h : M ≤ B.perp N) : N ≤ B.perp M :=
  le_trans (B.le_perp_perp N) (B.perp_anti h)

/-- `g(x′) = (g x)′` (as `Form.PointSystem.compl_eq`). -/
theorem PointSystem.compl_eq [AC α] (hP : G.PolarVia B) (x : α) :
    G.g (x′) = B.perp (G.g x) := by
  have key : ∀ c, IsLatAtom c → (G.g c ≤ G.g (x′) ↔ G.g c ≤ B.perp (G.g x)) := by
    intro c hc
    rw [← G.rle_iff]
    constructor
    · intro h
      apply le_perp_comm
      apply G.le_of_points
      intro a ha hax
      have hca : c ≼ a′ := rle_trans _ _ _ h (R2 _ _ ((G.rle_iff a x).2 hax))
      exact le_perp_comm ((hP a c ha hc).1 hca)
    · intro h
      apply compl_swap
      apply rle_of_atoms
      intro a ha hax
      have h1 : G.g c ≤ B.perp (G.g a) := le_trans h (B.perp_anti ((G.rle_iff a x).1 hax))
      exact compl_swap ((hP a c ha hc).2 h1)
  exact le_antisymm (G.le_of_points fun c hc h ↦ (key c hc).1 h)
    (G.le_of_points fun c hc h ↦ (key c hc).2 h)

/-- Every `g x` is closed. -/
theorem PointSystem.closed [AC α] (hP : G.PolarVia B) (x : α) :
    B.perp (B.perp (G.g x)) = G.g x := by
  rw [← G.compl_eq hP x, ← G.compl_eq hP (x′), R1]

/-- Every closed subspace is some `g x`. -/
theorem PointSystem.surj [AC α] (hP : G.PolarVia B)
    (M : Submodule D E) (hM : B.perp (B.perp M) = M) : ∃ x, G.g x = M := by
  obtain ⟨x, hub, hlub⟩ := RelLattice.sup_exists (fun c ↦ IsLatAtom c ∧ G.g c ≤ M)
  refine ⟨x, le_antisymm ?_ ?_⟩
  · rw [← hM]
    apply le_perp_comm
    rw [← G.compl_eq hP x]
    apply G.le_of_points
    intro d hd hdM
    rw [← G.rle_iff]
    apply compl_swap
    apply hlub
    intro c ⟨hc, hcM⟩
    exact compl_swap ((hP c d hc hd).2 (le_trans hdM (B.perp_anti hcM)))
  · apply G.le_of_points
    intro c hc hcM
    exact (G.rle_iff c x).1 (hub c ⟨hc, hcM⟩)

/-- The coordinatization `L ≅ L(E)` given by a point system. -/
noncomputable def PointSystem.coordinatization [AC α] (hP : G.PolarVia B) :
    Coordinatization α B where
  f x := ⟨G.g x, G.closed hP x⟩
  surj M := by
    obtain ⟨x, hx⟩ := G.surj hP M.val M.property
    exact ⟨x, Subtype.ext hx⟩
  rle_iff := G.rle_iff
  compl x := G.compl_eq hP x

end HForm

/-! ### The coordinatization of the lattice itself -/

namespace Space

variable {α : Type w} [RelLattice α] {V : Space α}

namespace UnitPoint

variable [AC α] [ThirdAtom α] [DimThree α]

/-- `flat` is a point system over the (not necessarily commutative) division ring `Dᵐᵒᵖ`. -/
noncomputable def hpointSystem (U : V.UnitPoint) : HForm.PointSystem α U.Dᵐᵒᵖ U.Hom where
  g := U.flat
  rle_iff x y := (U.flat_le_iff x y).symm
  all := U.flat_all

/-- If `Dᵐᵒᵖ` has an involution and `′` is induced by a hermitian form `B` (Holland 3.6), then
`x ↦ flat x` is a coordinatization. -/
noncomputable def hcoordinatization (U : V.UnitPoint) [StarRing U.Dᵐᵒᵖ]
    (B : HForm U.Dᵐᵒᵖ U.Hom) (hP : U.hpointSystem.PolarVia B) :
    HForm.Coordinatization α B :=
  U.hpointSystem.coordinatization hP

end UnitPoint

end Space

/-! ### The Krein structure over ℍ -/

namespace HForm

open Quaternion

variable {E : Type*} [AddCommGroup E] [Module ℍ E]

variable (B : HForm ℍ E) in
/-- The Krein structure over ℍ: there are `P` with `E = P ⊕ P′` and signs `σ, τ = ±1` such
that `P` is definite and complete for `σ·B` and `P′` for `τ·B`, and for `J` (`σ` on `P`, `τ`
on `P′`) the form `⟨x, y⟩_J = B(Jx, y)` is positive definite and complete, with
`M′ = (JM)^⊥` and `M′′ = M^⊥⊥` for every `M`. -/
def KreinWithJ : Prop :=
  ∃ (P : Submodule ℍ E) (hC : IsCompl P (B.perp P)) (σ τ : ℝ),
    (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
    B.DefiniteWith P σ ∧ B.Complete P σ ∧
    B.DefiniteWith (B.perp P) τ ∧ B.Complete (B.perp P) τ ∧
    (B.formJ hC σ τ).DefiniteWith ⊤ 1 ∧ (B.formJ hC σ τ).Complete ⊤ 1 ∧
    (∀ M : Submodule ℍ E, B.perp M = (B.formJ hC σ τ).perp (M.map (B.jOp hC σ τ))) ∧
    ∀ M : Submodule ℍ E, B.perp (B.perp M) = (B.formJ hC σ τ).perp ((B.formJ hC σ τ).perp M)

/-- From an ordinary `P` to the Krein structure over ℍ (Steps 2, 4 and 5). -/
theorem krein_of_soler {B : HForm ℍ E} (hN : B.NonDegenerate) {P : Submodule ℍ E}
    (hP : B.perp (B.perp P) = P) (hK1 : P ⊓ B.perp P = ⊥)
    (hOML : B.OMLin P) (hOML' : B.OMLin (B.perp P)) (hS : B.SolerComplete) :
    B.KreinWithJ := by
  obtain ⟨⟨σ, hσ, hdP, hvP⟩, ⟨τ, hτ, hdQ, hvQ⟩⟩ := B.step5_complete hN hP hK1 hOML hOML' hS
  have hC := B.step2 hP hK1 hOML
  obtain ⟨hd, hv⟩ := B.formJ_hilbert hC hσ hdP hvP hdQ hvQ
  exact ⟨P, hC, σ, τ, hσ, hτ, hdP, hvP, hdQ, hvQ, hd, hv,
    B.perp_eq_map hC hσ hτ, B.closed_eq hC hσ hτ⟩

variable {α : Type w} [RelLattice α]

/-- If `(α, ′)` is a Krein lattice (K1, K2) and `α ≅ L(E)` for a non-degenerate hermitian form
over ℍ, then `E` has the Krein structure `KreinWithJ`, given Solèr's theorem (`hS`). -/
theorem krein_lattice {B : HForm ℍ E} (hN : B.NonDegenerate) (Kt : KreinLattice α)
    (c : Coordinatization α B) (hS : B.SolerComplete) : B.KreinWithJ := by
  obtain ⟨hP, hK1, hOML, hOML'⟩ := c.krein hN Kt
  exact krein_of_soler hN hP hK1 hOML hOML' hS

end HForm

end KreinLattice
