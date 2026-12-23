import KreinLattice.Holland.Birkhoff
import KreinLattice.Form.HMain

/-!
# Holland's Theorem 3.6

* `HForm.PointSystem.holland_36`: Holland's Theorem 3.6 (Bull. AMS 32 (1995)), case (H), for
  a point system: given a gauge and a point not contained in its polar, there is an
  involution on `D` and a non-degenerate hermitian form `B` inducing ′ (`PolarVia`).
* For the lattice itself: dimension ≥ 3 from `DimThree` (`hdim`), a gauge (`gauge_lattice`),
  and `holland_36_lattice`: for a lattice with a splitting element `p` (K1, K2) the
  involution and the form exist. This is the second half of Lemma 5.3 of the paper.
-/

namespace KreinLattice

open RelLattice

universe w

namespace HForm

namespace PointSystem

variable {D E : Type*} [DivisionRing D] [AddCommGroup E] [Module D E]
variable {α : Type w} [RelLattice α] [AC α] {G : PointSystem α D E}

/-- **Holland's Theorem 3.6, case (H).** Given a gauge (joins with atoms are sums, dimension
≥ 3) and a point `D·w` not contained in its own polar, `D` has an involution `*` and there is
a non-degenerate hermitian form `B` with `c ≼ a′ ↔ g c ⊥ g a` for all atoms (`PolarVia`).

`hermitian` gives `B` with `B y x = 0 ↔ y ∈ pol (D·x)`. For atoms with `g a = D·x`,
`g c = D·y`: `c ≼ a′ ↔ y ∈ g (a′) = pol (D·x) ↔ B x y = 0 ↔ D·y ⊥ D·x`, using the symmetry
of the polarity (`pol_symm`). -/
theorem holland_36 (I : G.Gauge) {w : E} (hw : ¬ D ∙ w ≤ G.pol (D ∙ w)) :
    ∃ (_s : StarRing D) (B : HForm D E), B.NonDegenerate ∧ G.PolarVia B := by
  obtain ⟨s, B, hB⟩ := I.hermitian hw
  refine ⟨s, B, ?_, ?_⟩
  · -- non-degenerate: otherwise all of `E` would lie in the hyperplane `pol (D·x)`
    intro x hx
    by_contra hx0
    apply (G.pol_span_isHyperplane I.hjoin hx0).1
    rw [eq_top_iff]
    intro y _
    rw [← hB x y hx0, B.herm' x y, hx y, star_zero]
  · intro a c ha hc
    obtain ⟨x, hx0, ex⟩ := G.atom_vector ha
    obtain ⟨y, hy0, ey⟩ := G.atom_vector hc
    rw [G.rle_iff c (a′), ← G.pol_g a, ← ex, ← ey,
      Submodule.span_singleton_le_iff_mem, Submodule.span_singleton_le_iff_mem, B.mem_perp]
    constructor
    · intro h m hm
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hm
      have hxy : B.toFun x y = 0 := (hB y x hy0).2 (Gauge.pol_symm hx0 h)
      change B.toFun (r • x) y = 0
      rw [B.smul_left, hxy, mul_zero]
    · intro h
      have h1 : B.toFun x y = 0 := h x (Submodule.mem_span_singleton_self x)
      exact Gauge.pol_symm hy0 ((hB y x hy0).1 h1)

end PointSystem

end HForm

namespace Space

variable {α : Type w} [RelLattice α] {V : Space α}

namespace UnitPoint

variable [AC α] [ThirdAtom α] [DimThree α]

/-- Every `D·u` lies in `g a` for some atom `a` (any atom if `u = 0`). -/
theorem in_atom (U : V.UnitPoint) {b : α} (hb : IsLatAtom b) (u : U.Hom) :
    ∃ a, IsLatAtom a ∧ U.Dᵐᵒᵖ ∙ u ≤ U.hpointSystem.g a := by
  rcases eq_or_ne u 0 with rfl | hu
  · exact ⟨b, hb, by simp⟩
  · obtain ⟨c, hc, ec⟩ := U.hpointSystem.all u hu
    exact ⟨c, hc, ec.ge⟩

/-- Dimension ≥ 3: two vectors never span the whole space. Otherwise the top element would
lie below the join of two atoms, and `DimThree` gives an atom outside it. -/
theorem hdim (U : V.UnitPoint) {b : α} (hb : IsLatAtom b) (u v : U.Hom) :
    U.Dᵐᵒᵖ ∙ u ⊔ U.Dᵐᵒᵖ ∙ v ≠ ⊤ := by
  intro h
  obtain ⟨a, ha, hua⟩ := U.in_atom hb u
  obtain ⟨a', ha', hva⟩ := U.in_atom hb v
  have hle : U.hpointSystem.g (𝟎′) ≤ U.hpointSystem.g (a ⋎ a') := by
    rw [U.hpointSystem.g_one, ← h]
    exact sup_le (le_trans hua (U.hpointSystem.g_mono (rle_join_left a a')))
      (le_trans hva (U.hpointSystem.g_mono (rle_join_right a a')))
  have h1 := (U.hpointSystem.rle_iff _ _).2 hle
  obtain ⟨q, _, hnq⟩ := DimThree.outside a a' a' ha ha' ha'
  exact hnq (rle_trans _ _ _ (HForm.rle_one q) (rle_trans _ _ _ h1 (rle_join_left _ _)))

/-- A gauge for the lattice, from `flat_join_atom` and `hdim`. -/
theorem gauge_lattice (U : V.UnitPoint) {b : α} (hb : IsLatAtom b) :
    Nonempty U.hpointSystem.Gauge := by
  obtain ⟨e, he, _⟩ := U.hpointSystem.atom_vector hb
  exact U.hpointSystem.gauge_exists (fun x d hd ↦ U.flat_join_atom x hd)
    (U.hdim hb) he

/-- **Holland 3.6 for the lattice.** There is an involution on the scalars `Dᵐᵒᵖ` and a
non-degenerate hermitian form `B` on the space inducing ′. The non-isotropic point comes from
an atom below `p` (`KreinLattice.not_isotropic`). -/
theorem holland_36_lattice (U : V.UnitPoint) (Kt : KreinLattice α) {b : α}
    (hb : IsLatAtom b) :
    ∃ (_s : StarRing U.Dᵐᵒᵖ) (B : HForm U.Dᵐᵒᵖ U.Hom),
      B.NonDegenerate ∧ U.hpointSystem.PolarVia B := by
  obtain ⟨I⟩ := U.gauge_lattice hb
  obtain ⟨a, ha, hna⟩ := Kt.not_isotropic hb
  obtain ⟨w, _, hw⟩ := U.hpointSystem.hermitian_of_atom ha hna
  exact HForm.PointSystem.holland_36 I hw

end UnitPoint

end Space

end KreinLattice
