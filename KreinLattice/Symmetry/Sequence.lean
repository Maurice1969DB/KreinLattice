import KreinLattice.Symmetry.Converse
import KreinLattice.Form.HHarmBridge

/-!
# (K3) as a symmetry condition

Axiom (K3) asks for a sequence of mutually orthogonal atoms `aₙ ≤ p` and, on each line
`aₙ ⋎ aₙ₊₁`, a point orthogonal to its harmonic conjugate. In vectors this says that the `aₙ`
carry vectors of equal length. Here the harmonic condition is replaced by a symmetry:

* `SymSeq p`: mutually orthogonal atoms `aₙ ≤ p` and, for every `n`, an automorphism of the
  lattice that maps `aₙ` to `aₙ₊₁` and fixes every atom orthogonal to the line `aₙ ⋎ aₙ₊₁`.

For a lattice with (A), (I) and an element `p` with (K1), (K2), the two conditions are equivalent
(`soler_iff_symSeq`), so the main theorem holds with `SymSeq` in place of (K3)
(`krein_theorem_sym`).

* From the symmetry to (K3): the automorphism is a linear isometry on the line (`exists_lift`),
  so it carries a unit vector on `aₙ` to a unit vector on `aₙ₊₁` (`unit_move`).
* From (K3) to the symmetry: the unit vectors `eₙ`, `eₙ₊₁` can be swapped by an isometry that
  fixes everything orthogonal to both (`exists_swap`).

These results are not part of the paper.
-/

universe u w

namespace KreinLattice

open RelLattice

/-- **Symmetric sequence below `q`.** Mutually orthogonal atoms `aₙ ≤ q`, and for each `n` an
automorphism that maps `aₙ` to `aₙ₊₁` and fixes every atom orthogonal to the line
`aₙ ⋎ aₙ₊₁`. -/
structure SymSeq {α : Type u} [RelLattice α] (q : α) where
  /-- The atoms `aₙ`. -/
  a : ℕ → α
  a_atom : ∀ n, IsLatAtom (a n)
  a_le : ∀ n, a n ≼ q
  /-- Distinct `aᵢ` and `aⱼ` are orthogonal. -/
  orth : ∀ i j, i ≠ j → a i ≼ (a j)′
  /-- A symmetry moving `aₙ` to `aₙ₊₁`. -/
  move : ∀ n, ∃ g : LatIso α α, FixesBelow g ((a n ⋎ a (n + 1))′) ∧ g.g (a n) = a (n + 1)

/-- A Solèr sequence is transported back along an isomorphism (as in `LatIso.krein`). -/
noncomputable def LatIso.solerSeq {α : Type u} {β : Type w} [RelLattice α] [RelLattice β]
    (i : LatIso α β) {q : α} (S : SolerSeq (i.g q)) : SolerSeq q where
  a := fun n ↦ i.back (S.a n)
  c := fun n ↦ i.back (S.c n)
  a_atom := fun n ↦ i.atom_iff.1 (by rw [i.g_back]; exact S.a_atom n)
  a_le := fun n ↦ (i.rle_iff _ _).2 (by rw [i.g_back]; exact S.a_le n)
  orth := fun j k h ↦ (i.rle_iff _ _).2 (by rw [i.compl, i.g_back, i.g_back]; exact S.orth j k h)
  c_on_line := fun n ↦ i.onLine_iff.1
    (by rw [i.g_back, i.g_back, i.g_back]; exact S.c_on_line n)
  harmonic_conj := fun n r s h ↦ i.inj (by
    have h' := i.auxPoints_iff.2 h
    rw [i.g_back, i.g_back, i.g_back] at h'
    rw [i.g_harm, i.g_back, i.g_back, i.g_meet, i.compl, i.g_join, i.g_back, i.g_back,
      i.g_back]
    exact S.harmonic_conj n _ _ h')

namespace HForm

variable {α : Type u} [RelLattice α]
variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable {B : HForm D E} (c : Coordinatization α B) (hN : B.NonDegenerate)

/-! ### From a symmetry to equal lengths -/

include hN in
/-- **A symmetry carries unit vectors.** Let `a, b` be atoms below `p`, where `P = c p` has no
isotropic vectors. If an automorphism fixing every atom orthogonal to `a ⋎ b` maps `a` to `b`,
and `a` carries a vector of length `1`, then so does `b`. -/
theorem unit_move [DimThree α] {p a b : α} (hP : ∀ x ∈ (c.f p).val, B x x = 0 → x = 0)
    (hb : IsLatAtom b) (hap : a ≼ p) (hbp : b ≼ p)
    {g : LatIso α α} (hg : FixesBelow g ((a ⋎ b)′)) (hgab : g.g a = b)
    {u : E} (hu : (c.f a).val = D ∙ u) (hu1 : B u u = 1) :
    ∃ v, (c.f b).val = D ∙ v ∧ B v v = 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; rw [B.zero_left] at hu1; exact zero_ne_one hu1
  -- write `a` and `b` as points of vectors
  have ea : a = pt c hN u := val_inj c (hu.trans (pt_val c hN u).symm)
  obtain ⟨v, hv0, rfl⟩ := atom_eq_pt c hN hb
  subst ea
  rw [pt_le] at hap hbp
  -- the line splits the space, and there is room outside it
  have hC := line_compl hN hP hap hbp
  obtain ⟨w₁, hw₁, w₂, hw₂, h₁, h₂⟩ := room c hN hu0 hv0 hC
  rw [← line_val c hN u v] at hC hw₁ hw₂
  -- so the automorphism is a linear isometry `U` on the line
  obtain ⟨U, hU⟩ := exists_lift c hN hC hw₁ hw₂ h₁ h₂ hg
  let u' : (c.f (pt c hN u ⋎ pt c hN v)).val := ⟨u, (pt_le c hN).1 (rle_join_left _ _)⟩
  refine ⟨U u', ?_, (hU.isom u' u').trans hu1⟩
  rw [← hU.on u', hgab]

/-! ### From equal lengths to a symmetry -/

/-- Swapping the two vectors of a unit pair twice gives the identity. -/
theorem turn_swap {e f : E} (h : B.UnitPair e f) (x : E) :
    B.turn e f f e (B.turn e f f e x) = x := by
  have he : e ∈ D ∙ e ⊔ D ∙ f := Submodule.mem_sup_left (Submodule.mem_span_singleton_self e)
  have hf : f ∈ D ∙ e ⊔ D ∙ f := Submodule.mem_sup_right (Submodule.mem_span_singleton_self f)
  -- the swap exchanges the two coordinates
  have h1 : B (B.turn e f f e x) e = B x f := by
    rw [turn_apply]
    simp [B.add_left, B.smul_left, rest_orth h x he, h.ee, B.orth_symm.1 h.ef]
  have h2 : B (B.turn e f f e x) f = B x e := by
    rw [turn_apply]
    simp [B.add_left, B.smul_left, rest_orth h x hf, h.ff, h.ef]
  -- and leaves the part orthogonal to the pair unchanged
  have h3 : B.rest e f (B.turn e f f e x) = B.rest e f x := by
    rw [rest, h1, h2, turn_apply, rest]; abel
  rw [turn_apply, h1, h2, h3, rest]
  abel

include hN in
/-- **The swap as an automorphism.** For a unit pair `e, f` there is an automorphism of the
lattice given by the isometry that exchanges `e` and `f` and fixes everything orthogonal to
both. No finiteness is needed, since the swap is its own inverse. -/
theorem exists_swap {e f : E} (h : B.UnitPair e f) :
    ∃ g : LatIso α α, ∀ x, (c.f (g.g x)).val = (c.f x).val.map (B.turn e f f e) := by
  let V : E ≃ₗ[D] E := LinearEquiv.ofInvolutive (B.turn e f f e) (turn_swap h)
  have hV : B.IsIsometryUpTo V 1 := fun x y ↦ by
    rw [one_mul]
    exact turn_isometry h ⟨h.ff, h.ee, B.orth_symm.1 h.ef⟩
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self f))
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self e)) x y
  refine ⟨autOf c hN hV one_ne_zero, fun x ↦ ?_⟩
  rw [autOf_f]
  rfl

include hN in
/-- **The harmonic condition carries unit vectors.** If `a ⊥ b`, the point `cc` of the line
`a ⋎ b` has harmonic conjugate `cc′ ⋏ (a ⋎ b)`, and `a` carries a vector of length `1`, then so
does `b`. Write `cc = D·(x + y)`; then `x − y ⊥ x + y`, so `x` and `y` have equal length. -/
theorem unit_next [AC α] [DimThree α] {a b cc : α} (hl : OnLine a b cc) (hab : a ≼ b′)
    (hh : ∀ r s, AuxPoints a b cc r s → harm a b r s = cc′ ⋏ (a ⋎ b))
    {e : E} (he : (c.f a).val = D ∙ e) (he1 : B e e = 1) :
    ∃ e', (c.f b).val = D ∙ e' ∧ B e' e' = 1 := by
  obtain ⟨x, y, hx, hy, hx0, hy0, hc⟩ := c.line_split hN hl
  obtain ⟨r, s, hrs, hv⟩ := c.harm_vector hN hl hx hy hx0 hy0 hc
  -- `D·(x − y) = (x + y)′ ∩ (line)`
  have h : (c.f (harm a b r s)).val = (c.f (cc′ ⋏ (a ⋎ b))).val := by rw [hh r s hrs]
  rw [hv, c.f_meet, c.compl, hc] at h
  have h1 := Submodule.mem_span_singleton_self (R := D) (x - y)
  rw [h] at h1
  -- `x ⊥ y`, since `a ⊥ b`
  have hxy : B x y = 0 := by
    have h2 := (c.rle_iff _ _).1 hab hx
    rw [c.compl] at h2
    exact B.orth_symm.1 (h2 y hy)
  have hlen : B x x = B y y := B.soler_length hxy (B.mem_perp_span.1 h1.1)
  -- `x = κ e`, and `e' = κ⁻¹ y` has the length of `e`
  rw [he] at hx
  obtain ⟨κ, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have hκ : κ ≠ 0 := by rintro rfl; exact hx0 (zero_smul _ _)
  refine ⟨κ⁻¹ • y, c.span_of_atom hN hl.2.1 (Submodule.smul_mem _ _ hy)
    (smul_ne_zero (inv_ne_zero hκ) hy0), ?_⟩
  rw [B.soler_scale, ← hlen, B.soler_scale, he1, one_mul, star_inv₀,
    mul_inv_cancel_right₀ (star_ne_zero.2 hκ), inv_mul_cancel₀ hκ]

end HForm

open HForm

variable {α : Type w} [RelLattice α]

/-- **From a symmetric sequence to (K3).** Coordinates with a unit vector on `a₀`; the
symmetries carry it along the sequence (`unit_move`), so all `aₙ` carry unit vectors. These
form a Solèr sequence in `L(E)` (`HForm.k3`), which is transported back to the lattice. -/
theorem SymSeq.soler [AC α] [ThirdAtom α] (Kt : KreinLattice α) (S : SymSeq Kt.p) :
    Nonempty (SolerSeq Kt.p) := by
  have hiso : ∀ n, ¬ S.a n ≼ (S.a n)′ := fun n ↦
    no_isotropic_atom Kt.p_ordinary (S.a_atom n) (S.a_le n)
  have _ : DimThree α := FourOrth.dimThree ⟨fun i ↦ S.a i, fun i ↦ S.a_atom i,
    fun i ↦ hiso i, fun i j hij ↦ S.orth i j fun h ↦ hij (Fin.ext h)⟩
  obtain ⟨D, _, _, E, _, _, B, c, u, hN, eu, hu1⟩ := coordinates_unit (S.a_atom 0) (hiso 0)
  have hP := aniso_of_atoms c hN fun a ha hap ↦ no_isotropic_atom Kt.p_ordinary ha hap
  -- every `aₙ` carries a unit vector
  have key : ∀ n, ∃ e, (c.f (S.a n)).val = D ∙ e ∧ B e e = 1 := by
    intro n
    induction n with
    | zero => exact ⟨u, eu, hu1⟩
    | succ n ih =>
      obtain ⟨e, he, he1⟩ := ih
      obtain ⟨g, hg, hga⟩ := S.move n
      exact unit_move c hN hP (S.a_atom (n + 1)) (S.a_le n) (S.a_le (n + 1)) hg hga he he1
  choose e he he1 using key
  have hmem : ∀ n, e n ∈ (c.f (S.a n)).val := fun n ↦ by
    rw [he n]; exact Submodule.mem_span_singleton_self _
  have he0 : ∀ n, e n ≠ 0 := fun n h ↦ by
    have := he1 n
    rw [h, B.zero_left] at this
    exact zero_ne_one this
  -- the vectors form a Solèr sequence in `P`
  have hS : B.SolerSeqVec (c.f Kt.p).val e := by
    refine ⟨fun n ↦ ⟨(c.rle_iff _ _).1 (S.a_le n) (hmem n), he0 n⟩, fun i j hij ↦ ?_,
      fun n ↦ (he1 n).trans (he1 0).symm⟩
    have h := (c.rle_iff _ _).1 (S.orth j i (Ne.symm hij)) (hmem j)
    rw [c.compl] at h
    exact h (e i) (hmem i)
  let _ := B.relLattice hN
  obtain ⟨T⟩ := B.k3 hN (c.f Kt.p) hS (by rw [he1 0]; exact one_ne_zero)
  exact ⟨(c.iso hN).solerSeq T⟩

/-- **From (K3) to a symmetric sequence.** The harmonic condition gives unit vectors `eₙ` on
all `aₙ` (`unit_next`); the swap of `eₙ` and `eₙ₊₁` is the required symmetry. -/
theorem symSeq_of_soler [AC α] [ThirdAtom α] (K : KreinLatticeK3 α) : Nonempty (SymSeq K.p) := by
  let _ : DimThree α := K.dimThree
  have hiso : ∀ n, ¬ K.soler.a n ≼ (K.soler.a n)′ := fun n ↦
    no_isotropic_atom K.toKreinLattice.p_ordinary (K.soler.a_atom n) (K.soler.a_le n)
  obtain ⟨D, _, _, E, _, _, B, c, u, hN, eu, hu1⟩ :=
    coordinates_unit (K.soler.a_atom 0) (hiso 0)
  have key : ∀ n, ∃ e, (c.f (K.soler.a n)).val = D ∙ e ∧ B e e = 1 := by
    intro n
    induction n with
    | zero => exact ⟨u, eu, hu1⟩
    | succ n ih =>
      obtain ⟨e, he, he1⟩ := ih
      exact unit_next c hN (K.soler.c_on_line n) (K.soler.orth n (n + 1) (by omega))
        (K.soler.harmonic_conj n) he he1
  choose e he he1 using key
  have hmem : ∀ n, e n ∈ (c.f (K.soler.a n)).val := fun n ↦ by
    rw [he n]; exact Submodule.mem_span_singleton_self _
  have hon : ∀ i j, i ≠ j → B (e i) (e j) = 0 := by
    intro i j hij
    have h := (c.rle_iff _ _).1 (K.soler.orth j i (Ne.symm hij)) (hmem j)
    rw [c.compl] at h
    exact h (e i) (hmem i)
  refine ⟨{ a := K.soler.a, a_atom := K.soler.a_atom, a_le := K.soler.a_le,
            orth := K.soler.orth, move := fun n ↦ ?_ }⟩
  have hp : B.UnitPair (e n) (e (n + 1)) := ⟨he1 n, he1 (n + 1), hon n (n + 1) (by omega)⟩
  obtain ⟨g, hg⟩ := exists_swap c hN hp
  refine ⟨g, turn_fixes c hN ((c.rle_iff _ _).1 (rle_join_left _ _) (hmem n))
    ((c.rle_iff _ _).1 (rle_join_right _ _) (hmem (n + 1))) hg, ?_⟩
  have e1 : K.soler.a n = pt c hN (e n) := val_inj c ((he n).trans (pt_val c hN _).symm)
  rw [e1, aut_pt c hN hg, turn_e hp]
  exact val_inj c ((pt_val c hN _).trans (he (n + 1)).symm)

/-- **(K3) is a symmetry condition.** Given (A), (I), (K1) and (K2), there is a Solèr sequence
below `p` if and only if there is a symmetric sequence below `p`. -/
theorem soler_iff_symSeq [AC α] [ThirdAtom α] (Kt : KreinLattice α) :
    Nonempty (SolerSeq Kt.p) ↔ Nonempty (SymSeq Kt.p) :=
  ⟨fun ⟨T⟩ ↦ symSeq_of_soler ⟨Kt, T⟩, fun ⟨S⟩ ↦ S.soler Kt⟩

/-- **The main theorem with a symmetry in place of (K3).** A lattice with (A), (I) and an
element `p` with (K1), (K2) and a symmetric sequence below it is the lattice of closed subspaces
of an infinite-dimensional Krein space over ℝ, ℂ or ℍ, and conversely. -/
theorem krein_theorem_sym (α : Type w) [RelLattice α] :
    (AC α ∧ ThirdAtom α ∧ ∃ Kt : KreinLattice α, Nonempty (SymSeq Kt.p)) ↔
      (KreinModelRC ℝ α ∨ KreinModelRC ℂ α ∨ KreinModelℍ α) := by
  rw [← krein_theorem]
  constructor
  · rintro ⟨hA, hI, Kt, ⟨S⟩⟩
    obtain ⟨T⟩ := @SymSeq.soler α _ hA hI Kt S
    exact ⟨hA, hI, ⟨⟨Kt, T⟩⟩⟩
  · rintro ⟨hA, hI, ⟨K⟩⟩
    exact ⟨hA, hI, K.toKreinLattice, @symSeq_of_soler α _ hA hI K⟩

end KreinLattice
