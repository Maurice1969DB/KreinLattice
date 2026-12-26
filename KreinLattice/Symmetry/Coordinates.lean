import KreinLattice.Symmetry.Defs
import KreinLattice.Holland.Theorem

/-!
# Coordinates with a unit vector on a given atom

Coordinatization needs only one non-isotropic atom `a` (no `K1`, `K2`). The form constructed for
the Birkhoff–von Neumann theorem is normalized by `B w w = 1` for the chosen vector `w`. Here
that fact becomes part of the statement, with `w` on `a` (`coordinates_unit`).
-/

universe w

namespace KreinLattice

open RelLattice

namespace HForm.PointSystem

variable {D E : Type*} [DivisionRing D] [AddCommGroup E] [Module D E]
variable {α : Type w} [RelLattice α] [AC α] {G : PointSystem α D E}

/-- `holland_36` with the normalization `B w w = 1`. The proof is the same; the extra fact is
`Gauge.Bh_w` for the scalar `1`. -/
theorem holland_36_unit (I : G.Gauge) {w : E} (hw : ¬ D ∙ w ≤ G.pol (D ∙ w)) :
    ∃ (_s : StarRing D) (B : HForm D E), B.NonDegenerate ∧ G.PolarVia B ∧ B w w = 1 := by
  have hw0 := I.B₀_anisotropic hw
  have hB := fun x y (hx : x ≠ 0) ↦ I.Bh_eq_zero_iff x y hx hw0
  let _ := I.starRing' hw0
  let B : HForm D E := I.hform hw0
  have hB' : ∀ x y, x ≠ 0 → (B y x = 0 ↔ y ∈ G.pol (D ∙ x)) := hB
  refine ⟨I.starRing' hw0, B, ?_, ?_, ?_⟩
  · intro x hx
    by_contra hx0
    apply (G.pol_span_isHyperplane I.hjoin hx0).1
    rw [eq_top_iff]
    intro y _
    rw [← hB' x y hx0, B.herm' x y, hx y, star_zero]
  · intro a c ha hc
    obtain ⟨x, hx0, ex⟩ := G.atom_vector ha
    obtain ⟨y, hy0, ey⟩ := G.atom_vector hc
    rw [G.rle_iff c (a′), ← G.pol_g a, ← ex, ← ey,
      Submodule.span_singleton_le_iff_mem, Submodule.span_singleton_le_iff_mem, B.mem_perp]
    constructor
    · intro h m hm
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hm
      rw [B.smul_left, (hB' y x hy0).2 (Gauge.pol_symm hx0 h), mul_zero]
    · intro h
      exact Gauge.pol_symm hy0 ((hB' y x hy0).1 (h x (Submodule.mem_span_singleton_self x)))
  · have h := I.Bh_w hw0 1
    rwa [one_smul] at h

end HForm.PointSystem

/-- **Coordinates with a unit vector on `a`.** A lattice with (A), (I) and dimension at least 4
is the lattice of closed subspaces of a hermitian space, for any non-isotropic atom `a` with a
vector `u` on `a` of length `B u u = 1`. -/
theorem coordinates_unit {α : Type w} [RelLattice α] [AC α] [ThirdAtom α] [DimThree α] {a : α}
    (ha : IsLatAtom a) (hna : ¬ a ≼ a′) :
    ∃ (D : Type w) (_ : DivisionRing D) (_ : StarRing D) (E : Type w) (_ : AddCommGroup E)
      (_ : Module D E) (B : HForm D E) (c : HForm.Coordinatization α B) (u : E),
      B.NonDegenerate ∧ (c.f a).val = D ∙ u ∧ B u u = 1 := by
  obtain ⟨e, he, heo⟩ := (spaceOf ha hna).unitPoint_exists
  let U : (spaceOf ha hna).UnitPoint := ⟨e, he, heo⟩
  obtain ⟨I⟩ := U.gauge_lattice ha
  obtain ⟨u, -, eu⟩ := U.hpointSystem.atom_vector ha
  have hu : ¬ U.Dᵐᵒᵖ ∙ u ≤ U.hpointSystem.pol (U.Dᵐᵒᵖ ∙ u) := by
    rw [eu, U.hpointSystem.pol_g]
    exact fun h ↦ hna ((U.hpointSystem.rle_iff _ _).2 h)
  obtain ⟨s, B, hN, hP, h1⟩ := HForm.PointSystem.holland_36_unit I hu
  exact ⟨_, _, s, _, _, _, B, U.hcoordinatization B hP, u, hN, eu.symm, h1⟩

/-- **Lemma 5.3 of the paper (coordinatization), with the hypothesis as stated there.** A
relative lattice with (A) and (I) that contains four mutually orthogonal non-isotropic atoms is
the lattice of closed subspaces of a non-degenerate hermitian space over a division ring with
involution. The four atoms give dimension at least 4 (`FourOrth.dimThree`); the first of them
is the non-isotropic point that `coordinates_unit` needs. -/
theorem coordinatization_of_fourOrth {α : Type w} [RelLattice α] [AC α] [ThirdAtom α]
    (h : FourOrth α) :
    ∃ (D : Type w) (_ : DivisionRing D) (_ : StarRing D) (E : Type w) (_ : AddCommGroup E)
      (_ : Module D E) (B : HForm D E),
      B.NonDegenerate ∧ Nonempty (HForm.Coordinatization α B) := by
  -- step 1: the four atoms do not lie in one plane
  have _ : DimThree α := h.dimThree
  -- step 2: take the first atom as the non-isotropic point
  obtain ⟨a, ha, hiso, -⟩ := h
  -- step 3: coordinates with a unit vector on that atom; we forget the unit vector
  obtain ⟨D, iD, iS, E, iA, iM, B, c, -, hN, -, -⟩ := coordinates_unit (ha 0) (hiso 0)
  exact ⟨D, iD, iS, E, iA, iM, B, hN, ⟨c⟩⟩

end KreinLattice
