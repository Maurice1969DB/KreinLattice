import KreinLattice.Symmetry.Collineation
import KreinLattice.Soler.PrestelDedekind

/-!
# Spaces with a basis of vectors of length `+1` and `−1`

The vector side of the theorem, for a hermitian form `B` over a division ring `D`:

* `Pyt D`: every `1 + x x*` is `y y*` for some `y ≠ 0`;
* `SplitForm B P`: `E = P ⊕ P′`, every nonzero vector of `P` can be scaled to length `1` and
  every nonzero vector of `P′` to length `−1`;
* `SignedBasis B b`: the basis `b`, indexed by `Fin m ⊕ Fin k`, is orthogonal, with `m` vectors
  of length `1` and `k` of length `−1`.

`SplitForm.exists_basis` goes from the second to the third (Gram–Schmidt), and
`SignedBasis.split` back, using `Pyt`.
-/

namespace KreinLattice

open Module

/-- Every `1 + x x*` equals `y y*` for some `y ≠ 0` (a Pythagorean ring with involution). -/
def Pyt (D : Type*) [DivisionRing D] [StarRing D] : Prop :=
  ∀ x : D, ∃ y : D, y ≠ 0 ∧ 1 + x * star x = y * star y

namespace HForm

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable (B : HForm D E)

/-- `E = P ⊕ P′`, with every nonzero vector of `P` proportional to one of length `1`, and every
nonzero vector of `P′` to one of length `−1`. -/
structure SplitForm (P : Submodule D E) : Prop where
  compl : IsCompl P (B.perp P)
  pos : ∀ v ∈ P, v ≠ 0 → ∃ c : D, B (c • v) (c • v) = 1
  neg : ∀ v ∈ B.perp P, v ≠ 0 → ∃ c : D, B (c • v) (c • v) = -1

/-- The sign belonging to an index: `1` on the left, `−1` on the right. -/
def sgn {m k : ℕ} : Fin m ⊕ Fin k → D := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)

/-- An orthogonal basis with `m` vectors of length `1` and `k` of length `−1`. -/
def SignedBasis {m k : ℕ} (b : Basis (Fin m ⊕ Fin k) D E) : Prop :=
  ∀ i j, B (b i) (b j) = if i = j then sgn i else 0

variable {B}

/-- The value on two scaled copies of one vector: `B (c•v) (c•v) = c · B v v · c*`. -/
theorem smul_smul' (c : D) (v : E) : B (c • v) (c • v) = c * B v v * star c := by
  rw [B.smul_left, B.smul_right, mul_assoc]

/-- A finite-dimensional subspace with `F ∩ F′ = 0` splits the space: `E = F ⊕ F′`. -/
theorem compl_of_fg (hN : B.NonDegenerate) {F : Submodule D E} (hF : F.FG)
    (h0 : F ⊓ B.perp F = ⊥) : IsCompl F (B.perp F) := by
  refine IsCompl.of_eq h0 ?_
  have h1 := B.sup_finite_closed (B.perp_perp_perp F) hF
  rw [B.perp_sup, B.finite_closed hN hF, h0] at h1
  rw [sup_comm, ← h1, eq_top_iff]
  intro y _ m hm
  rw [(Submodule.mem_bot D).1 hm, B.zero_left]

/-- An anisotropic subspace meets its complement in `0`. -/
theorem inf_perp_of_aniso {F : Submodule D E} (h : ∀ v ∈ F, B v v = 0 → v = 0) :
    F ⊓ B.perp F = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro v ⟨hv, hv'⟩
  exact h v hv (hv' v hv)

/-- Orthogonal non-isotropic vectors are linearly independent. -/
theorem orth_indep {ι : Type*} {v : ι → E} (hon : ∀ i j, i ≠ j → B (v i) (v j) = 0)
    (hl : ∀ i, B (v i) (v i) ≠ 0) : LinearIndependent D v := by
  classical
  rw [linearIndependent_iff']
  intro s g hs j hj
  have h := congrArg (fun x ↦ B x (v j)) hs
  simp only [B.sum_left, B.smul_left, B.zero_left] at h
  rw [Finset.sum_eq_single_of_mem j hj (fun i _ hij ↦ by rw [hon i j hij, mul_zero])] at h
  exact (mul_eq_zero.1 h).resolve_right (hl j)

/-! ### Gram–Schmidt -/

/-- **Gram–Schmidt.** If every nonzero vector of `Q` can be scaled to length `ε = ±1`, then `Q`
contains `n` orthogonal vectors of length `ε`, for every `n ≤ dim Q`. -/
theorem gram_schmidt {Q : Submodule D E} [FiniteDimensional D Q] {ε : D} (hε : ε * ε = 1)
    (hQ : ∀ v ∈ Q, v ≠ 0 → ∃ c : D, B (c • v) (c • v) = ε) :
    ∀ n ≤ finrank D Q, ∃ v : Fin n → Q, ∀ i j, B (v i) (v j) = if i = j then ε else 0 := by
  intro n
  induction n with
  | zero => exact fun _ ↦ ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro hn
    obtain ⟨v, hv⟩ := ih (by omega)
    -- some `q ∈ Q` lies outside the span of the vectors found so far
    have hlt : Submodule.span D (Set.range v) ≠ ⊤ := by
      intro h
      have h1 := finrank_range_le_card (R := D) v
      rw [Set.finrank, h, finrank_top, Fintype.card_fin] at h1
      omega
    obtain ⟨q, -, hq⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.2 hlt)
    -- subtract the projections
    let r : Q := q - ∑ i, (B q (v i) * ε) • v i
    have hr0 : r ≠ 0 := by
      intro h
      apply hq
      rw [sub_eq_zero.1 h]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hr : ∀ j, B r (v j) = 0 := by
      intro j
      have e : (r : E) = q - ∑ i, (B q (v i) * ε) • (v i : E) := by simp [r]
      rw [e, B.sub_left, B.sum_left, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
        (fun i _ hij ↦ by rw [B.smul_left, hv, ite_eq_right hij, mul_zero]), B.smul_left, hv,
        ite_eq_left rfl, mul_assoc, hε, mul_one, sub_self]
    -- scale the remainder to length `ε`
    obtain ⟨c, hc⟩ := hQ r r.property (fun h ↦ hr0 (Subtype.ext h))
    refine ⟨Fin.snoc v (c • r), fun i j ↦ ?_⟩
    have h1 : ∀ j, B (c • r : E) (v j) = 0 := fun j ↦ by rw [B.smul_left, hr, mul_zero]
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simpa using hc
    · simpa [(Fin.castSucc_lt_last j).ne'] using h1 j
    · simpa [(Fin.castSucc_lt_last i).ne] using B.orth_symm.1 (h1 i)
    · simpa using hv i j

/-- An orthogonal basis of `Q` with all lengths `ε`. -/
theorem exists_basis_sign {Q : Submodule D E} [FiniteDimensional D Q] {ε : D} (hε : ε * ε = 1)
    (hQ : ∀ v ∈ Q, v ≠ 0 → ∃ c : D, B (c • v) (c • v) = ε) :
    ∃ b : Basis (Fin (finrank D Q)) D Q, ∀ i j, B (b i) (b j) = if i = j then ε else 0 := by
  obtain ⟨v, hv⟩ := gram_schmidt hε hQ _ le_rfl
  have hε0 : ε ≠ 0 := by rintro rfl; simp at hε
  have hi : LinearIndependent D v := by
    have h : LinearIndependent D (Q.subtype ∘ v) :=
      orth_indep (B := B) (fun i j hij ↦ (hv i j).trans (ite_eq_right hij))
        (fun i ↦ by rw [Function.comp, Submodule.subtype_apply, hv, ite_eq_left rfl]; exact hε0)
    exact LinearIndependent.of_comp _ h
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hi (Fintype.card_fin _), fun i j ↦ ?_⟩
  simpa using hv i j

/-- **From the splitting to a basis.** In finite dimension a split form has an orthogonal basis
of vectors of length `±1`, the positive ones spanning `P`. -/
theorem SplitForm.exists_basis [FiniteDimensional D E] {P : Submodule D E}
    (h : B.SplitForm P) :
    ∃ b : Basis (Fin (finrank D P) ⊕ Fin (finrank D (B.perp P))) D E,
      B.SignedBasis b ∧ P = Submodule.span D (Set.range (b ∘ Sum.inl)) := by
  obtain ⟨b₁, h₁⟩ := exists_basis_sign (B := B) (Q := P) (one_mul (1 : D)) h.pos
  obtain ⟨b₂, h₂⟩ := exists_basis_sign (B := B) (Q := B.perp P) (ε := (-1 : D)) (by simp) h.neg
  let b := (b₁.prod b₂).map (Submodule.prodEquivOfIsCompl P (B.perp P) h.compl)
  have hl : ∀ i, b (Sum.inl i) = b₁ i := fun i ↦ by simp [b]
  have hr : ∀ i, b (Sum.inr i) = b₂ i := fun i ↦ by simp [b]
  have h12 : ∀ i j, B (b₁ i : E) (b₂ j) = 0 := fun i j ↦ (b₂ j).property _ (b₁ i).property
  refine ⟨b, ?_, ?_⟩
  · rintro (i | i) (j | j)
    · simp [hl, h₁, sgn]
    · simp [hl, hr, h12]
    · simpa [hl, hr] using B.orth_symm.1 (h12 j i)
    · simp [hr, h₂, sgn]
  · have e : b ∘ Sum.inl = P.subtype ∘ b₁ := funext hl
    rw [e, Set.range_comp, ← Submodule.map_span, b₁.span_eq, Submodule.map_top,
      Submodule.range_subtype]

/-! ### From the basis back to the splitting -/

/-- Under `Pyt` a sum `Σ aᵢ aᵢ*` is `y y*` with `y ≠ 0`, unless all `aᵢ` are `0`. -/
theorem pyt_sum (hD : Pyt D) {ι : Type*} (s : Finset ι) (a : ι → D) :
    (∀ i ∈ s, a i = 0) ∨ ∃ y : D, y ≠ 0 ∧ ∑ i ∈ s, a i * star (a i) = y * star y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rcases ih with h | ⟨z, hz, e⟩
    · have h0 : ∑ j ∈ s, a j * star (a j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [h j hj, zero_mul]
      by_cases hai : a i = 0
      · exact Or.inl fun j hj ↦ (Finset.mem_insert.1 hj).elim (fun e ↦ e ▸ hai) (h j)
      · exact Or.inr ⟨a i, hai, by rw [h0, add_zero]⟩
    · -- `aa* + zz* = z (1 + (z⁻¹a)(z⁻¹a)*) z* = (zy)(zy)*`
      right
      obtain ⟨y, hy, e'⟩ := hD (z⁻¹ * a i)
      refine ⟨z * y, mul_ne_zero hz hy, ?_⟩
      have hz' : star z ≠ 0 := star_ne_zero.2 hz
      calc a i * star (a i) + ∑ j ∈ s, a j * star (a j)
          = z * (1 + z⁻¹ * a i * star (z⁻¹ * a i)) * star z := by
            rw [e, mul_add, add_mul, mul_one, add_comm, star_mul, star_inv₀]
            simp only [mul_assoc]
            rw [inv_mul_cancel₀ hz', mul_one, mul_inv_cancel_left₀ hz]
        _ = z * y * star (z * y) := by rw [e', star_mul]; simp only [mul_assoc]

namespace SignedBasis

variable {m k : ℕ} {b : Basis (Fin m ⊕ Fin k) D E} (hb : B.SignedBasis b)

include hb in
/-- `B x bᵢ = xᵢ εᵢ`. -/
theorem apply_basis (x : E) (i : Fin m ⊕ Fin k) : B x (b i) = b.repr x i * sgn i := by
  conv_lhs => rw [← b.sum_repr x]
  rw [B.sum_left, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun j _ hj ↦ by rw [B.smul_left, hb, ite_eq_right hj, mul_zero]), B.smul_left, hb,
    ite_eq_left rfl]

omit [StarRing D] [AddCommGroup E] [Module D E] in
/-- The signs are not zero. -/
theorem sgn_ne_zero (i : Fin m ⊕ Fin k) : (sgn i : D) ≠ 0 := by
  rcases i with i | i <;> simp [sgn]

include hb in
/-- A form with a signed basis is non-degenerate. -/
theorem nonDegenerate : B.NonDegenerate := by
  intro x hx
  apply b.repr.map_eq_zero_iff.1
  ext i
  have h := hb.apply_basis x i
  rw [hx] at h
  simpa using (mul_eq_zero.1 h.symm).resolve_right (sgn_ne_zero i)

include hb in
/-- The value `B x x` as a sum over the coordinates. -/
theorem self_eq (x : E) : B x x = ∑ i, b.repr x i * sgn i * star (b.repr x i) := by
  conv_lhs => rw [← b.sum_repr x]
  rw [B.sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [b.sum_repr x, B.smul_left, B.herm' x (b i), hb.apply_basis, star_mul, mul_assoc]
  congr 2
  rcases i with i | i <;> simp [sgn]

include hb in
/-- **From the basis to the splitting.** With `Pyt`, a signed basis gives a split form for the
span of the positive vectors: `B v v = Σ aᵢaᵢ* = y y*`, so `y⁻¹ • v` has length `1`; the same
with a minus sign on `P′`. -/
theorem split (hD : Pyt D) : B.SplitForm (Submodule.span D (Set.range (b ∘ Sum.inl))) := by
  set P := Submodule.span D (Set.range (b ∘ Sum.inl)) with hP
  have hN := hb.nonDegenerate
  -- coordinates of vectors in `P` and in `P′`
  have hPc : ∀ v ∈ P, ∀ j, b.repr v (Sum.inr j) = 0 := by
    intro v hv j
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩; simp
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro a x _ hx; simp [hx]
  have hQc : ∀ v ∈ B.perp P, ∀ i, b.repr v (Sum.inl i) = 0 := by
    intro v hv i
    have h := B.orth_symm.1 (hv (b (Sum.inl i)) (Submodule.subset_span ⟨i, rfl⟩))
    rw [hb.apply_basis] at h
    exact (mul_eq_zero.1 h).resolve_right (sgn_ne_zero _)
  -- scaling: if `B v v = ε y y*` with `y ≠ 0`, then `y⁻¹ v` has length `ε`
  have scale : ∀ {y : D}, y ≠ 0 → y⁻¹ * (y * star y) * star y⁻¹ = 1 := by
    intro y hy
    rw [inv_mul_cancel_left₀ hy, star_inv₀, mul_inv_cancel₀ (star_ne_zero.2 hy)]
  have pos : ∀ v ∈ P, v ≠ 0 → ∃ c : D, B (c • v) (c • v) = 1 := by
    intro v hv hv0
    have e : B v v = ∑ i, b.repr v (Sum.inl i) * star (b.repr v (Sum.inl i)) := by
      rw [hb.self_eq, Fintype.sum_sum_type]
      simp [hPc v hv, sgn]
    rcases pyt_sum hD Finset.univ (fun i ↦ b.repr v (Sum.inl i)) with h | ⟨y, hy, ey⟩
    · refine absurd (b.repr.map_eq_zero_iff.1 ?_) hv0
      ext (i | j)
      · simpa using h i (Finset.mem_univ i)
      · simpa using hPc v hv j
    · exact ⟨y⁻¹, by rw [smul_smul', e, ey, scale hy]⟩
  have neg : ∀ v ∈ B.perp P, v ≠ 0 → ∃ c : D, B (c • v) (c • v) = -1 := by
    intro v hv hv0
    have e : B v v = -∑ i, b.repr v (Sum.inr i) * star (b.repr v (Sum.inr i)) := by
      rw [hb.self_eq, Fintype.sum_sum_type]
      simp [hQc v hv, sgn]
    rcases pyt_sum hD Finset.univ (fun i ↦ b.repr v (Sum.inr i)) with h | ⟨y, hy, ey⟩
    · refine absurd (b.repr.map_eq_zero_iff.1 ?_) hv0
      ext (i | j)
      · simpa using hQc v hv i
      · simpa using h j (Finset.mem_univ j)
    · exact ⟨y⁻¹, by rw [smul_smul', e, ey, mul_neg, neg_mul, scale hy]⟩
  refine ⟨compl_of_fg hN (Submodule.fg_span (Set.finite_range _)) (inf_perp_of_aniso ?_),
    pos, neg⟩
  intro v hv h0
  by_contra hv0
  obtain ⟨c, hc⟩ := pos v hv hv0
  rw [smul_smul', h0, mul_zero, zero_mul] at hc
  exact zero_ne_one hc

end SignedBasis

end HForm

end KreinLattice
