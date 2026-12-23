import KreinLattice.Form.HSolerSeq
import KreinLattice.Form.HBridge
import KreinLattice.Lattice.Harmonic

/-!
# From Solèr sequences in the lattice to vectors, over a division ring

As `Form.HarmBridge`, for a coordinatization by an `HForm`. The argument never uses
commutativity: only sums and differences of vectors, and the fact that an atom containing a
vector `u ≠ 0` is `D·u`.

* `f_atom`, `atom_of_span`, `span_of_atom`, `f_join_fg`: atoms are lines, and a join of lines
  is their sum.
* `harm_vector`: with auxiliary points `r = D·w` and `s = D·(w + x + y)` the harmonic
  conjugate of `D·(x + y)` is `D·(x − y)`.
* `seq_to_vectors`: K3 in the lattice gives a `SolerSeq` in vectors.
* `step4_of_lattice`: the division ring of a Krein lattice with K3 is ℝ, ℂ or ℍ (the Solèr step in
  the proof of Theorem 5.1 of the paper, given Solèr's theorem).
-/

namespace KreinLattice.HForm

open RelLattice

universe w

variable {α : Type w} [RelLattice α]
variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable {B : HForm D E}

omit [StarRing D] in
/-- A subspace of a line `D·v` is `0` or the whole line. -/
theorem le_line {X : Submodule D E} {v : E} (h : X ≤ D ∙ v) : X = ⊥ ∨ X = D ∙ v := by
  by_cases hX : X = ⊥
  · exact Or.inl hX
  · right
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX
    apply le_antisymm h
    rw [← soler_span (h hu) hu0]
    exact (Submodule.span_singleton_le_iff_mem u X).mpr hu

omit [StarRing D] in
/-- If `w ∉ S`, `z ∈ S` and `w + z ∈ D·w`, then `z = 0`. -/
theorem same_line_zero {S : Submodule D E} {w z : E} (hw : w ∉ S) (hz : z ∈ S)
    (h : w + z ∈ D ∙ w) : z = 0 := by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h
  have hz' : z = (t - 1) • w := by rw [sub_smul, one_smul, ht]; abel
  by_contra hz0
  have ht1 : t - 1 ≠ 0 := by rintro h1; rw [h1, zero_smul] at hz'; exact hz0 hz'
  apply hw
  rw [show w = (t - 1)⁻¹ • z by rw [hz', smul_smul, inv_mul_cancel₀ ht1, one_smul]]
  exact S.smul_mem _ hz

namespace Coordinatization

variable (c : Coordinatization α B) (hN : B.NonDegenerate)

/-- `f` is injective. -/
theorem inj {x y : α} (h : (c.f x).val = (c.f y).val) : x = y :=
  rle_antisymm _ _ ((c.rle_iff _ _).mpr h.le) ((c.rle_iff _ _).mpr h.ge)

include hN in
/-- Every finitely generated subspace is `f x` for some `x`. -/
theorem of_fg {F : Submodule D E} (hF : F.FG) : ∃ x, (c.f x).val = F := by
  obtain ⟨x, hx⟩ := c.surj ⟨F, B.finite_closed hN hF⟩
  exact ⟨x, by rw [hx]⟩

include hN in
/-- The join of finite-dimensional elements is the sum of their images. -/
theorem f_join_fg {x y : α} (hx : (c.f x).val.FG) (hy : (c.f y).val.FG) :
    (c.f (x ⋎ y)).val = (c.f x).val ⊔ (c.f y).val := by
  rw [c.f_join, B.finite_closed hN (hx.sup hy)]

include hN in
/-- An atom is sent to a line `D·v`, `v ≠ 0`. -/
theorem f_atom {a : α} (ha : IsLatAtom a) : ∃ v : E, v ≠ 0 ∧ (c.f a).val = D ∙ v := by
  have hne : (c.f a).val ≠ ⊥ := fun h0 ↦ ha.1 (c.inj (by rw [h0, c.f_bot hN]))
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨z, hz⟩ := c.of_fg hN (Submodule.fg_span_singleton v)
  have hza : z ≼ a := (c.rle_iff _ _).mpr (by
    rw [hz]; exact (Submodule.span_singleton_le_iff_mem v _).mpr hv)
  rcases ha.2 z hza with h0 | h1
  · exfalso
    apply hv0
    rw [← Submodule.span_singleton_eq_bot (R := D), ← hz, h0, c.f_bot hN]
  · exact ⟨v, hv0, by rw [← h1, hz]⟩

include hN in
/-- Every line comes from an atom. -/
theorem atom_of_span {v : E} (hv : v ≠ 0) : ∃ a : α, IsLatAtom a ∧ (c.f a).val = D ∙ v := by
  obtain ⟨a, ha⟩ := c.of_fg hN (Submodule.fg_span_singleton v)
  refine ⟨a, ⟨?_, fun x hx ↦ ?_⟩, ha⟩
  · intro h0
    apply hv
    rw [← Submodule.span_singleton_eq_bot (R := D), ← ha, h0, c.f_bot hN]
  · have hle : (c.f x).val ≤ D ∙ v := by rw [← ha]; exact (c.rle_iff _ _).mp hx
    rcases le_line hle with h0 | h1
    · left; exact c.inj (by rw [h0, c.f_bot hN])
    · right; exact c.inj (by rw [h1, ha])

include hN in
/-- An atom containing `u ≠ 0` is sent to `D·u`. -/
theorem span_of_atom {a : α} (ha : IsLatAtom a) {u : E} (hu : u ∈ (c.f a).val) (hu0 : u ≠ 0) :
    (c.f a).val = D ∙ u := by
  obtain ⟨v, -, hv⟩ := c.f_atom hN ha
  rw [hv] at hu ⊢
  exact (soler_span hu hu0).symm

include hN in
/-- A third point on the line `a ⋎ b` is `D·(x + y)` with `x ≠ 0` in `f a` and `y ≠ 0` in
`f b`. -/
theorem line_split [AC α] {a b cc : α} (hl : OnLine a b cc) :
    ∃ x y : E, x ∈ (c.f a).val ∧ y ∈ (c.f b).val ∧ x ≠ 0 ∧ y ≠ 0 ∧
      (c.f cc).val = D ∙ (x + y) := by
  obtain ⟨ha, hb, hc, _, hcl, hca, hcb⟩ := hl
  obtain ⟨va, -, hva⟩ := c.f_atom hN ha
  obtain ⟨vb, -, hvb⟩ := c.f_atom hN hb
  obtain ⟨u, hu0, hu⟩ := c.f_atom hN hc
  have hab : (c.f (a ⋎ b)).val = (c.f a).val ⊔ (c.f b).val := by
    apply c.f_join_fg hN
    · rw [hva]; exact Submodule.fg_span_singleton va
    · rw [hvb]; exact Submodule.fg_span_singleton vb
  have huab : u ∈ (c.f a).val ⊔ (c.f b).val := by
    rw [← hab]; exact (c.rle_iff _ _).mp hcl (by rw [hu]; exact Submodule.mem_span_singleton_self u)
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp huab
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hcb
    apply atom_le_atom hb hc
    apply (c.rle_iff _ _).mpr
    rw [hu, ← hxy, zero_add]
    exact (Submodule.span_singleton_le_iff_mem y _).mpr hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hca
    apply atom_le_atom ha hc
    apply (c.rle_iff _ _).mpr
    rw [hu, ← hxy, add_zero]
    exact (Submodule.span_singleton_le_iff_mem x _).mpr hx
  exact ⟨x, y, hx, hy, hx0, hy0, by rw [hu, hxy]⟩

include hN in
/-- The harmonic conjugate in vectors: if `c = D·(x + y)` with nonzero `x ∈ f a`, `y ∈ f b`,
there are auxiliary points `r, s` with `f(harm a b r s) = D·(x − y)`. As in
`Form.Coordinatization.harm_vector`: `r = D·w`, `s = D·(w + x + y)`, the corners contain
`w + x` and `w + y`, and the harmonic conjugate contains their difference `x − y`. -/
theorem harm_vector [AC α] [DimThree α] {a b cc : α} (hl : OnLine a b cc) {x y : E}
    (hx : x ∈ (c.f a).val) (hy : y ∈ (c.f b).val) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hc : (c.f cc).val = D ∙ (x + y)) :
    ∃ r s : α, AuxPoints a b cc r s ∧ (c.f (harm a b r s)).val = D ∙ (x - y) := by
  have hl' := hl
  obtain ⟨ha, hb, hcA, hab, _, _, _⟩ := hl'
  have hfa := c.span_of_atom hN ha hx hx0
  have hfb := c.span_of_atom hN hb hy hy0
  have hjoin : ∀ {p q : α} {u v : E}, (c.f p).val = D ∙ u → (c.f q).val = D ∙ v →
      (c.f (p ⋎ q)).val = D ∙ u ⊔ D ∙ v := by
    intro p q u v hp hq
    rw [c.f_join_fg hN (by rw [hp]; exact Submodule.fg_span_singleton u)
      (by rw [hq]; exact Submodule.fg_span_singleton v), hp, hq]
  set S := D ∙ x ⊔ D ∙ y
  have hfab : (c.f (a ⋎ b)).val = S := hjoin hfa hfb
  obtain ⟨r, hr, hrπ⟩ := DimThree.outside a b cc ha hb hcA
  have hrl : ¬ r ≼ a ⋎ b := fun h ↦ hrπ (rle_trans _ _ _ h (rle_join_left _ _))
  obtain ⟨w, hw0, hfr⟩ := c.f_atom hN hr
  have hwS : w ∉ S := by
    intro h
    apply hrl
    apply (c.rle_iff _ _).mpr
    rw [hfr, hfab]
    exact (Submodule.span_singleton_le_iff_mem w S).mpr h
  have hxS : x ∈ S := Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)
  have hyS : y ∈ S := Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
  have hne : ∀ z ∈ S, w + z ≠ 0 := by
    intro z hz h0
    apply hwS
    rw [eq_neg_of_add_eq_zero_left h0]; exact S.neg_mem hz
  have hxy0 : x + y ≠ 0 := by
    intro h0
    apply hab
    apply (atom_le_atom ha hb _).symm
    apply (c.rle_iff _ _).mpr
    rw [hfb, hfa]
    rw [eq_neg_of_add_eq_zero_right h0]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      (Submodule.neg_mem _ (Submodule.mem_span_singleton_self x))
  have hxmy0 : x - y ≠ 0 := by
    intro h0
    apply hab
    exact c.inj (by rw [hfa, hfb, sub_eq_zero.mp h0])
  have hwxy0 : w + (x + y) ≠ 0 := hne _ (S.add_mem hxS hyS)
  obtain ⟨s, hs, hfs⟩ := c.atom_of_span hN hwxy0
  have hfrc : (c.f (r ⋎ cc)).val = D ∙ w ⊔ D ∙ (x + y) := hjoin hfr hc
  have haux : AuxPoints a b cc r s := by
    refine ⟨hr, hrl, hs, ?_, ?_, ?_⟩
    · apply (c.rle_iff _ _).mpr
      rw [hfs, hfrc]
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.add_mem_sup
        (Submodule.mem_span_singleton_self w) (Submodule.mem_span_singleton_self _))
    · intro e
      apply hxy0
      apply same_line_zero hwS (S.add_mem hxS hyS)
      rw [← hfr, ← e, hfs]
      exact Submodule.mem_span_singleton_self _
    · intro e
      apply hwS
      have h1 : w + (x + y) ∈ D ∙ (x + y) := by
        rw [← hc, ← e, hfs]; exact Submodule.mem_span_singleton_self _
      have h2 : D ∙ (x + y) ≤ S :=
        (Submodule.span_singleton_le_iff_mem _ S).mpr (S.add_mem hxS hyS)
      rw [show w = (w + (x + y)) - (x + y) by abel]
      exact S.sub_mem (h2 h1) (S.add_mem hxS hyS)
  obtain ⟨hE, hF, -, -, -⟩ := quadrangle hl haux
  have hH := harm_atom hl haux
  have hfE : (c.f (cornerE a b r s)).val = D ∙ (w + x) := by
    apply c.span_of_atom hN hE _ (hne x hxS)
    change w + x ∈ (c.f ((b ⋎ s) ⋏ (a ⋎ r))).val
    rw [c.f_meet, hjoin hfb hfs, hjoin hfa hfr]
    refine ⟨?_, ?_⟩
    · rw [show w + x = (w + (x + y)) - y by abel]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    · rw [add_comm]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
        (Submodule.mem_span_singleton_self _)
  have hfF : (c.f (cornerF a b r s)).val = D ∙ (w + y) := by
    apply c.span_of_atom hN hF _ (hne y hyS)
    change w + y ∈ (c.f ((a ⋎ s) ⋏ (b ⋎ r))).val
    rw [c.f_meet, hjoin hfa hfs, hjoin hfb hfr]
    refine ⟨?_, ?_⟩
    · rw [show w + y = (w + (x + y)) - x by abel]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    · rw [add_comm]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
        (Submodule.mem_span_singleton_self _)
  refine ⟨r, s, haux, ?_⟩
  apply c.span_of_atom hN hH _ hxmy0
  change x - y ∈ (c.f ((cornerE a b r s ⋎ cornerF a b r s) ⋏ (a ⋎ b))).val
  rw [c.f_meet, hjoin hfE hfF, hfab]
  refine ⟨?_, ?_⟩
  · rw [show x - y = (w + x) - (w + y) by abel]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · exact S.sub_mem hxS hyS

end Coordinatization

/-- A Solèr sequence below `q` in the lattice gives a Solèr sequence in vectors below
`P = f q`. -/
theorem seq_to_vectors [AC α] [DimThree α] (c : Coordinatization α B)
    (hN : B.NonDegenerate) {q : α} (S : _root_.KreinLattice.SolerSeq q) :
    Nonempty (SolerSeq B (c.f q).val) := by
  choose v hv0 hv using fun n ↦ c.f_atom hN (S.a_atom n)
  choose x y hx hy hx0 hy0 hc using fun n ↦ c.line_split hN (S.c_on_line n)
  refine ⟨⟨v, ?_, hv0, ?_, x, y, ?_, ?_, hx0, hy0, ?_⟩⟩
  · intro n
    apply (c.rle_iff _ _).mp (S.a_le n)
    rw [hv n]; exact Submodule.mem_span_singleton_self _
  · -- `aⱼ ≼ aᵢ′`: `vⱼ ∈ (D·vᵢ)′`, so `B(vᵢ, vⱼ) = 0`
    intro i j hij
    have h := (c.rle_iff _ _).mp (S.orth j i (Ne.symm hij))
    rw [c.compl, hv i] at h
    have hj : v j ∈ (c.f (S.a j)).val := by rw [hv j]; exact Submodule.mem_span_singleton_self _
    exact (B.mem_perp_span).mp (h hj)
  · intro n; rw [← hv n]; exact hx n
  · intro n; rw [← hv (n + 1)]; exact hy n
  · intro n
    obtain ⟨r, s, hrs, hh⟩ := c.harm_vector hN (S.c_on_line n) (hx n) (hy n) (hx0 n)
      (hy0 n) (hc n)
    have h : (c.f (harm (S.a n) (S.a (n + 1)) r s)).val =
        (c.f ((S.c n)′ ⋏ (S.a n ⋎ S.a (n + 1)))).val := by rw [S.harmonic_conj n r s hrs]
    rw [hh, c.f_meet, c.compl, hc n,
      c.f_join_fg hN (by rw [hv n]; exact Submodule.fg_span_singleton _)
        (by rw [hv (n + 1)]; exact Submodule.fg_span_singleton _), hv n, hv (n + 1)] at h
    exact h

/-- Step 3 from the lattice: for a Krein lattice with K3 and `L ≅ L(E)` for a non-degenerate
hermitian form over `D`, the division ring is ℝ, ℂ or ℍ. K1 and K2 make `P = f p` ordinary,
K3 gives a Solèr sequence in vectors, and Solèr's theorem (`hS`) does the rest. -/
theorem step4_of_lattice [AC α] [DimThree α] (Kt : KreinLatticeK3 α)
    (c : Coordinatization α B) (hN : B.NonDegenerate) (hS : B.SolerField) :
    (∃ φ : D ≃+* ℝ, ∀ t, φ (star t) = star (φ t)) ∨
      (∃ φ : D ≃+* ℂ, ∀ t, φ (star t) = star (φ t)) ∨
      (∃ φ : D ≃+* Quaternion ℝ, ∀ t, φ (star t) = star (φ t)) := by
  obtain ⟨hP, hK1, hOML, -⟩ := c.krein hN Kt.toKreinLattice
  obtain ⟨R⟩ := seq_to_vectors c hN Kt.soler
  exact B.step4_field hP hK1 hOML R hS

end KreinLattice.HForm
