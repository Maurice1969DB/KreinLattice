import KreinLattice.Main.Isomorphism
import KreinLattice.Main.Forward
import KreinLattice.Converse.RC

/-!
# The main theorem

A complete lattice `α` with an involution ′ is a Krein lattice (axioms (A), (I), K1, K2, K3)
if and only if it is isomorphic to the lattice `L(E)` of closed subspaces of an
infinite-dimensional Krein space `E` over ℝ, ℂ or ℍ (`krein_theorem`).

* Forward: `final_theorem` gives the space and the coordinatization; the dimension is
  infinite because the atoms of a Solèr sequence give infinitely many orthogonal
  non-isotropic vectors, which are linearly independent (`HForm.infinite`).
* Converse: `L(E)` is a Krein lattice (`krein_lattice_rc`, `krein_lattice_ℍ`) satisfying
  (A) and (I) (`HForm.ac`, `HForm.thirdAtom`), and a lattice isomorphism transports all of
  this back to `α` (`LatIso`).
-/

universe w

namespace KreinLattice

open RelLattice Quaternion

namespace HForm

/-! ### Infinite dimension -/

section Infinite

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable (B : HForm D E)

/-- Pairwise orthogonal non-isotropic vectors are linearly independent: applying `B(·, vⱼ)`
to `Σ gᵢvᵢ = 0` leaves `gⱼ B(vⱼ, vⱼ) = 0`. -/
theorem lin_indep {v : ℕ → E} (hon : ∀ i j, i ≠ j → B (v i) (v j) = 0)
    (hl : ∀ n, B (v n) (v n) ≠ 0) : LinearIndependent D v := by
  rw [linearIndependent_iff']
  intro s g hs j hj
  have h := congrArg (fun x ↦ B x (v j)) hs
  simp only [B.sum_left, B.smul_left, B.zero_left] at h
  rw [Finset.sum_eq_single_of_mem j hj (fun i _ hij ↦ by rw [hon i j hij, mul_zero])] at h
  exact (mul_eq_zero.1 h).resolve_right (hl j)

/-- If `L(E)` contains atoms `Aₙ` with `Aᵢ ≼ Aⱼ′` for `i ≠ j` and `Aₙ ⋠ Aₙ′`, then `E` is
infinite-dimensional: writing `Aₙ = D·vₙ`, the vectors `vₙ` are orthogonal and non-isotropic. -/
theorem infinite (hN : B.NonDegenerate) (A : ℕ → B.Closed)
    (hA : ∀ n, @IsLatAtom _ (B.relLattice hN) (A n))
    (hlr : ∀ i j, i ≠ j → @RelLattice.rle _ (B.relLattice hN) (A i)
      (@RelLattice.compl _ (B.relLattice hN) (A j)))
    (hiso : ∀ n, ¬ @RelLattice.rle _ (B.relLattice hN) (A n)
      (@RelLattice.compl _ (B.relLattice hN) (A n))) :
    ¬ FiniteDimensional D E := by
  -- choose `vₙ` with `Aₙ = D·vₙ`
  have hv : ∀ n, ∃ v, v ≠ 0 ∧ A n = B.point hN v := fun n ↦ B.atom_point hN (hA n)
  choose v hv0 hvA using hv
  have hl : ∀ n, B (v n) (v n) ≠ 0 := fun n h ↦ hiso n (by
    rw [hvA n]; exact B.point_orth h)
  have hon : ∀ i j, i ≠ j → B (v i) (v j) = 0 := fun i j hij ↦ by
    have h := hlr j i (Ne.symm hij)
    rw [hvA i, hvA j] at h
    exact (B.mem_perp).1 (h (Submodule.mem_span_singleton_self (v j))) (v i)
      (Submodule.mem_span_singleton_self _)
  intro _
  have := (B.lin_indep hon hl).finite
  exact not_finite ℕ

end Infinite

/-! ### From a coordinatization to an isomorphism -/

section Iso

variable {α : Type w} [RelLattice α]
variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable {B : HForm D E}

/-- A coordinatization is a lattice isomorphism `α ≅ L(E)`. -/
def Coordinatization.iso (c : Coordinatization α B) (hN : B.NonDegenerate) :
    @LatIso α B.Closed _ (B.relLattice hN) :=
  @LatIso.mk α B.Closed _ (B.relLattice hN) c.f c.surj c.rle_iff
    (fun x ↦ Subtype.ext (c.compl x))

/-- If a Krein lattice is coordinatized by `L(E)`, then `E` is infinite-dimensional: the atoms
of the Solèr sequence are orthogonal and non-isotropic (Lemma 2.3(1)), and so are their images. -/
theorem infinite_of_krein [AC α] (K : KreinLatticeK3 α) (c : Coordinatization α B)
    (hN : B.NonDegenerate) : ¬ FiniteDimensional D E := by
  let i := c.iso hN
  let _ := B.relLattice hN
  have iso : ∀ n, ¬ K.soler.a n ≼ (K.soler.a n)′ := fun n ↦
    no_isotropic_atom K.toKreinLattice.p_ordinary (K.soler.a_atom n) (K.soler.a_le n)
  refine B.infinite hN (fun n ↦ i.g (K.soler.a n)) (fun n ↦ i.atom_iff.2 (K.soler.a_atom n))
    (fun j k h ↦ ?_) (fun n h ↦ iso n ?_)
  · rw [← i.compl]; exact (i.rle_iff _ _).1 (K.soler.orth j k h)
  · rw [← i.compl] at h; exact (i.rle_iff _ _).2 h

/-- The converse transported along a coordinatization: if `L(E)` is a Krein lattice, then `α`
satisfies (A), (I) and K1–K3. -/
theorem krein_of_coordinatization (c : Coordinatization α B) (hN : B.NonDegenerate)
    (K : @KreinLatticeK3 _ (B.relLattice hN)) :
    AC α ∧ ThirdAtom α ∧ Nonempty (KreinLatticeK3 α) :=
  let i := c.iso hN
  ⟨@LatIso.ac _ _ _ (B.relLattice hN) i (B.ac hN),
    @LatIso.thirdAtom _ _ _ (B.relLattice hN) i (B.thirdAtom hN),
    ⟨@LatIso.krein _ _ _ (B.relLattice hN) i K⟩⟩

end Iso

/-! ### Over ℝ and ℂ: from Mathlib forms to `HForm` -/

section RC

variable {α : Type w} [RelLattice α]
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- `ofLin (toLin H) = H`. -/
theorem ofLin_toLin (H : HForm 𝕜 E) (hH : (toLin H).IsSymm) :
    ofLin (toLin H) hH = H := by
  cases H; rfl

/-- A coordinatization for the Mathlib form `toLin H` is one for `H`: both have the same
closed subspaces (`perp_toLin`). -/
noncomputable def coordOfLin (H : HForm 𝕜 E) (c : Form.Coordinatization α (toLin H)) :
    Coordinatization α H where
  f x := ⟨(c.f x).val, by rw [← perp_toLin, ← perp_toLin]; exact (c.f x).property⟩
  surj M := by
    obtain ⟨x, hx⟩ := c.surj ⟨M.val, by rw [perp_toLin, perp_toLin]; exact M.property⟩
    have h := congrArg Subtype.val hx
    exact ⟨x, Subtype.ext h⟩
  rle_iff x y := c.rle_iff x y
  compl x := by
    change (c.f (x′)).val = H.perp (c.f x).val
    rw [c.compl x, perp_toLin]

/-- The converse for an `HForm` over ℝ or ℂ: if `toLin H` makes `E` an infinite-dimensional
Krein space, then `L(E)` is a Krein lattice. -/
theorem krein_lattice_rc' (H : HForm 𝕜 E) (hN : H.NonDegenerate)
    (k : Form.KreinSpaceStd (toLin H)) (hinf : ¬ FiniteDimensional 𝕜 E) :
    Nonempty (@KreinLatticeK3 _ (H.relLattice hN)) := by
  obtain ⟨hN', K⟩ := krein_lattice_rc k hinf
  revert hN' K
  rw [ofLin_toLin H k.hermitian]
  exact fun _ K ↦ K

end RC

end HForm

/-! ### The theorem -/

/-- `α ≅ L(E)` for an infinite-dimensional Krein space `E` over `𝕜 = ℝ` or `ℂ`: `E` carries a
non-degenerate hermitian form `H`, which as a Mathlib form (`toLin H`) makes `E` a Krein space
in the standard sense (`Form.KreinSpaceStd`), and `α` is coordinatized by `L(E)`. -/
def KreinModelRC (𝕜 : Type) [RCLike 𝕜] (α : Type w) [RelLattice α] : Prop :=
  ∃ (E : Type w) (_ : AddCommGroup E) (_ : Module 𝕜 E) (H : HForm 𝕜 E),
    H.NonDegenerate ∧ Form.KreinSpaceStd (HForm.toLin H) ∧
      ¬ FiniteDimensional 𝕜 E ∧ Nonempty (HForm.Coordinatization α H)

/-- `α ≅ L(E)` for an infinite-dimensional Krein space `E` over ℍ (`HForm.KreinWithJ`:
`E = P ⊕ P′` with signs `σ, τ = ±1` such that `σH` is definite and complete on `P` and `τH` on
`P′`, and the fundamental symmetry `J`), and `α` is coordinatized by `L(E)`. -/
def KreinModelℍ (α : Type w) [RelLattice α] : Prop :=
  ∃ (E : Type w) (_ : AddCommGroup E) (_ : Module ℍ E) (H : HForm ℍ E),
    H.NonDegenerate ∧ H.KreinWithJ ∧
      ¬ FiniteDimensional ℍ E ∧ Nonempty (HForm.Coordinatization α H)

/-- **Main theorem.** Let `α` be a complete lattice with a map ′ such that `x′′ = x` and
`x ≼ y → y′ ≼ x′` (`RelLattice`); `x ⋏ x′ = 0` is not assumed. Then the following are
equivalent:

1. `α` satisfies (A) and (I) and is a Krein lattice:
   * (A) `α` is atomistic and satisfies the covering law (`AC`);
   * (I) the join of two distinct atoms lies above a third atom (`ThirdAtom`);
   * there is an element `p` with (K1) `p ⋏ p′ = 0`, (K2) the orthomodular law below `p` and
     below `p′`, and (K3) a Solèr sequence below `p` (`KreinLatticeK3`).
2. `α` is isomorphic, as a lattice with ′, to the lattice `L(E)` of closed subspaces
   (`M′′ = M`, with `M′` the orthogonal complement) of an infinite-dimensional Krein space `E`
   over ℝ, ℂ or the quaternions ℍ (`KreinModelRC`, `KreinModelℍ`).

No results from the literature are assumed: the Birkhoff–von Neumann theorem on polarities
(Holland's Theorem 3.6), Solèr's theorem and the
Amemiya–Araki theorem are proved in this library. -/
theorem krein_theorem (α : Type w) [RelLattice α] :
    (AC α ∧ ThirdAtom α ∧ Nonempty (KreinLatticeK3 α)) ↔
      (KreinModelRC ℝ α ∨ KreinModelRC ℂ α ∨ KreinModelℍ α) := by
  constructor
  · -- forward: `final_theorem`
    rintro ⟨hAC, hI, ⟨Kt⟩⟩
    have := hAC
    have := hI
    let _ : DimThree α := Kt.dimThree
    have hb := Kt.soler.a_atom 0
    obtain ⟨s, B, hN, -, h⟩ := final_theorem Kt hb
    rcases h with ⟨φ, hφ, ⟨c⟩, hk, -⟩ | ⟨φ, hφ, ⟨c⟩, hk, -⟩ | ⟨φ, hφ, ⟨c⟩, hk⟩
    · have hNH := HForm.nonDegenerate_over φ B hφ hN
      have c' := HForm.coordOfLin _ c
      exact Or.inl ⟨_, _, _, _, hNH, hk, HForm.infinite_of_krein Kt c' hNH, ⟨c'⟩⟩
    · have hNH := HForm.nonDegenerate_over φ B hφ hN
      have c' := HForm.coordOfLin _ c
      exact Or.inr (Or.inl ⟨_, _, _, _, hNH, hk, HForm.infinite_of_krein Kt c' hNH, ⟨c'⟩⟩)
    · have hNH := HForm.nonDegenerate_over φ B hφ hN
      exact Or.inr (Or.inr ⟨_, _, _, _, hNH, hk, HForm.infinite_of_krein Kt c hNH, ⟨c⟩⟩)
  · -- converse: `L(E)` is a Krein lattice, and the isomorphism transports this to `α`
    rintro (⟨E, _, _, H, hN, hk, hinf, ⟨c⟩⟩ | ⟨E, _, _, H, hN, hk, hinf, ⟨c⟩⟩ |
      ⟨E, _, _, H, hN, hk, hinf, ⟨c⟩⟩)
    · obtain ⟨K⟩ := HForm.krein_lattice_rc' H hN hk hinf
      exact HForm.krein_of_coordinatization c hN K
    · obtain ⟨K⟩ := HForm.krein_lattice_rc' H hN hk hinf
      exact HForm.krein_of_coordinatization c hN K
    · obtain ⟨K⟩ := H.krein_lattice_ℍ hN hk hinf
      exact HForm.krein_of_coordinatization c hN K

end KreinLattice
