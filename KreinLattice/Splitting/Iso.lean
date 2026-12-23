import KreinLattice.Splitting.Basic
import KreinLattice.Main.Theorem

/-!
# From an isometry to a lattice automorphism

If `U : E → E` is a linear bijection with `[Ux, Uy] = s·[x, y]` for some `s ≠ 0`, then
`M ↦ U M` maps closed subspaces to closed subspaces and preserves `≤` and `′`: it is an
automorphism of `L(E)` (`isoOf`). Through a coordinatization `c : α ≅ L(E)` it becomes an
automorphism of `α` (`autOf`). For `s = −1` the map `U` exchanges positive and negative
vectors.

`build_alg` constructs such a `U = V ⊕ W` from maps `V : P → Q` and `W : P′ → Q′`
(Section 6 of the paper). The last section relates atoms below `q` to vectors in `c q`.
-/

universe u v w

namespace KreinLattice

open RelLattice Cardinal

/-! ### Inverse and composition of isomorphisms -/

namespace LatIso

variable {α : Type u} {β : Type v} {γ : Type w} [RelLattice α] [RelLattice β] [RelLattice γ]

/-- The inverse isomorphism, through a right inverse of the surjection `g`. -/
noncomputable def symm (i : LatIso α β) : LatIso β α where
  g := Function.surjInv i.surj
  surj := fun x ↦ ⟨i.g x, i.inj (Function.surjInv_eq i.surj _)⟩
  rle_iff := fun x y ↦ by
    rw [i.rle_iff, Function.surjInv_eq i.surj, Function.surjInv_eq i.surj]
  compl := fun y ↦ by
    apply i.inj
    rw [i.compl, Function.surjInv_eq i.surj, Function.surjInv_eq i.surj]

/-- `g⁻¹ (g x) = x`. -/
@[simp] theorem g_symm_g (i : LatIso α β) (x : α) : i.symm.g (i.g x) = x :=
  i.inj (Function.surjInv_eq i.surj _)

/-- `g (g⁻¹ y) = y`. -/
@[simp] theorem g_g_symm (i : LatIso α β) (y : β) : i.g (i.symm.g y) = y :=
  Function.surjInv_eq i.surj _

/-- The composition of two isomorphisms. -/
def trans (i : LatIso α β) (j : LatIso β γ) : LatIso α γ where
  g := j.g ∘ i.g
  surj := j.surj.comp i.surj
  rle_iff := fun x y ↦ (i.rle_iff x y).trans (j.rle_iff _ _)
  compl := fun x ↦ by simp only [Function.comp, i.compl, j.compl]

/-- The composition acts as `j ∘ i`. -/
@[simp] theorem trans_g (i : LatIso α β) (j : LatIso β γ) (x : α) :
    (i.trans j).g x = j.g (i.g x) := rfl

end LatIso

/-! ### An isometry of `E` gives an automorphism of `L(E)` -/

namespace HForm

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable (B : HForm D E)

/-- `U` is an isometry up to the factor `s`: `[Ux, Uy] = s·[x, y]`. -/
def IsIsometryUpTo (U : E ≃ₗ[D] E) (s : D) : Prop :=
  ∀ x y : E, B (U x) (U y) = s * B x y

variable {B}

/-- `U` commutes with `′`: `(U M)′ = U (M′)`, since `[Um, Uz] = s·[m, z]` with `s ≠ 0`. -/
theorem perp_map {U : E ≃ₗ[D] E} {s : D} (hU : B.IsIsometryUpTo U s) (hs : s ≠ 0)
    (M : Submodule D E) :
    B.perp (M.map (U : E →ₗ[D] E)) = (B.perp M).map (U : E →ₗ[D] E) := by
  ext y
  obtain ⟨z, rfl⟩ := U.surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, B.mem_perp, B.mem_perp]
  constructor
  · intro h m hm
    have := h (U m) (Submodule.mem_map_of_mem hm)
    rw [hU] at this
    exact (mul_eq_zero.mp this).resolve_left hs
  · rintro h _ ⟨m, hm, rfl⟩
    change B (U m) (U z) = 0
    rw [hU, h m hm, mul_zero]

/-- `U` maps closed subspaces to closed subspaces: `(U M)′′ = U (M′′) = U M`. -/
theorem map_closed {U : E ≃ₗ[D] E} {s : D} (hU : B.IsIsometryUpTo U s) (hs : s ≠ 0)
    (M : B.Closed) :
    B.perp (B.perp (M.val.map (U : E →ₗ[D] E))) = M.val.map (U : E →ₗ[D] E) := by
  rw [perp_map hU hs, perp_map hU hs, M.property]

/-- **The automorphism `M ↦ U M` of `L(E)`.** It is surjective since `N = U (U⁻¹ N)` and
`U⁻¹` is an isometry up to `s⁻¹`; it preserves `≤` since `U` is injective, and `′` by
`perp_map`. -/
def isoOf (hN : B.NonDegenerate) {U : E ≃ₗ[D] E} {s : D} (hU : B.IsIsometryUpTo U s)
    (hs : s ≠ 0) : @LatIso B.Closed B.Closed (B.relLattice hN) (B.relLattice hN) :=
  @LatIso.mk B.Closed B.Closed (B.relLattice hN) (B.relLattice hN)
    (fun M ↦ ⟨M.val.map (U : E →ₗ[D] E), map_closed hU hs M⟩)
    (fun N ↦ by
      refine ⟨⟨N.val.map (U.symm : E →ₗ[D] E), ?_⟩, ?_⟩
      · have hV : B.IsIsometryUpTo U.symm s⁻¹ := fun x y ↦ by
          obtain ⟨x, rfl⟩ := U.surjective x
          obtain ⟨y, rfl⟩ := U.surjective y
          rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hU,
            ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
        exact map_closed hV (inv_ne_zero hs) N
      · apply Subtype.ext
        change (N.val.map (U.symm : E →ₗ[D] E)).map (U : E →ₗ[D] E) = N.val
        rw [← Submodule.map_comp]
        simp)
    (fun M M' ↦ (Submodule.map_le_map_iff_of_injective U.injective _ _).symm)
    (fun M ↦ Subtype.ext (perp_map hU hs M.val).symm)

/-- `isoOf` acts as `M ↦ U M`. -/
@[simp] theorem isoOf_val (hN : B.NonDegenerate) {U : E ≃ₗ[D] E} {s : D}
    (hU : B.IsIsometryUpTo U s) (hs : s ≠ 0) (M : B.Closed) :
    (@LatIso.g _ _ (B.relLattice hN) (B.relLattice hN) (isoOf hN hU hs) M).val =
      M.val.map (U : E →ₗ[D] E) := rfl

/-- **The automorphism of `α` given by `U`**: `x ↦ c⁻¹ (U (c x))` for a coordinatization
`c : α ≅ L(E)`. -/
noncomputable def autOf {α : Type u} [RelLattice α] (c : Coordinatization α B)
    (hN : B.NonDegenerate) {U : E ≃ₗ[D] E} {s : D} (hU : B.IsIsometryUpTo U s) (hs : s ≠ 0) :
    LatIso α α :=
  let _ := B.relLattice hN
  ((c.iso hN).trans (isoOf hN hU hs)).trans (c.iso hN).symm

/-- The coordinates of the image under `autOf` are `U (c x)`. -/
theorem autOf_f {α : Type u} [RelLattice α] (c : Coordinatization α B)
    (hN : B.NonDegenerate) {U : E ≃ₗ[D] E} {s : D} (hU : B.IsIsometryUpTo U s) (hs : s ≠ 0)
    (x : α) : (c.f ((autOf c hN hU hs).g x)).val = (c.f x).val.map (U : E →ₗ[D] E) := by
  let _ := B.relLattice hN
  change ((c.iso hN).g ((c.iso hN).symm.g _)).val = _
  rw [LatIso.g_g_symm]
  rfl

/-! ### `U = V ⊕ W` (any division ring) -/

/-- **Construction of `U`.** Let `E = P ⊕ P′ = Q ⊕ Q′` with `P′ = P^⊥` and `Q′ = Q^⊥`, and let
`V : P → Q`, `W : P′ → Q′` be linear bijections multiplying the form by the same factor `s`.
Then `U = V ⊕ W` satisfies `[Ux, Uy] = s·[x, y]` and `U P = Q`; the cross terms vanish since
`Q ⊥ Q′`. -/
theorem build_alg {H : HForm D E} {P P' Q Q' : Submodule D E}
    (hP : IsCompl P P') (hQ : IsCompl Q Q') (hP' : P' = H.perp P) (hQ' : Q' = H.perp Q)
    (V' : P ≃ₗ[D] Q) (W' : P' ≃ₗ[D] Q') {s : D}
    (hV : ∀ a b : P, H (V' a) (V' b) = s * H a b)
    (hW : ∀ a b : P', H (W' a) (W' b) = s * H a b) :
    ∃ U : E ≃ₗ[D] E, H.IsIsometryUpTo U s ∧ P.map (U : E →ₗ[D] E) = Q := by
  let π := (Submodule.prodEquivOfIsCompl P P' hP).symm
  let U : E ≃ₗ[D] E :=
    π.trans ((V'.prodCongr W').trans (Submodule.prodEquivOfIsCompl Q Q' hQ))
  -- `x = a + a′`
  have hdec : ∀ x : E, x = (π x).1 + (π x).2 := fun x ↦
    ((Submodule.prodEquivOfIsCompl P P' hP).apply_symm_apply x).symm
  have hU : ∀ x : E, U x = (V' (π x).1 : E) + W' (π x).2 := fun x ↦ rfl
  -- vectors of `M` and of `M′ = M^⊥` are orthogonal, in both orders
  have horth : ∀ {M M' : Submodule D E}, M' = H.perp M → ∀ m ∈ M, ∀ m' ∈ M',
      H m m' = 0 ∧ H m' m = 0 := by
    rintro M M' rfl m hm m' hm'
    have h := H.mem_perp.1 hm' m hm
    exact ⟨h, H.orth_symm.1 h⟩
  refine ⟨U, fun x y ↦ ?_, ?_⟩
  · -- `[Ux, Uy] = s·[x, y]`
    have h1 := horth hQ' _ (V' (π x).1).property _ (W' (π y).2).property
    have h2 := horth hQ' _ (V' (π y).1).property _ (W' (π x).2).property
    have h3 := horth hP' _ (π x).1.property _ (π y).2.property
    have h4 := horth hP' _ (π y).1.property _ (π x).2.property
    conv_rhs => rw [hdec x, hdec y]
    rw [hU x, hU y]
    simp only [H.add_left, H.add_right]
    rw [h1.1, h2.2, h3.1, h4.2, hV, hW]
    simp only [add_zero, zero_add, mul_add]
  · -- `U P = Q`
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change U x ∈ Q
      rw [hU x, show x = ((⟨x, hx⟩ : P) : E) from rfl,
        Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hP]
      simp
    · intro hy
      refine ⟨V'.symm ⟨y, hy⟩, (V'.symm ⟨y, hy⟩).property, ?_⟩
      change U (V'.symm ⟨y, hy⟩ : E) = y
      rw [hU, Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hP]
      simp

/-! ### Atoms and vectors (any division ring) -/

section Atoms

variable {H : HForm D E} {α : Type u} [RelLattice α] (c : Coordinatization α H)

/-- Every atom `a ≼ q` has coordinates `D·v` for a vector `v ≠ 0` in `Q = c q`. -/
theorem atom_vec (hN : H.NonDegenerate) {q a : α} (ha : IsLatAtom a) (haq : a ≼ q) :
    ∃ v : E, v ≠ 0 ∧ v ∈ (c.f q).val ∧ (c.f a).val = D ∙ v := by
  let _ := H.relLattice hN
  have hat : IsLatAtom (c.f a) := ((c.iso hN).atom_iff (x := a)).2 ha
  obtain ⟨v, hv0, hv⟩ := H.atom_point hN hat
  have hva : (c.f a).val = D ∙ v := by rw [hv]; rfl
  exact ⟨v, hv0, (c.rle_iff a q).1 haq (hva ▸ Submodule.mem_span_singleton_self v), hva⟩

/-- An atom has nonzero coordinates. -/
theorem atom_ne_bot (hN : H.NonDegenerate) (c : Coordinatization α H) {x : α}
    (hx : IsLatAtom x) : (c.f x).val ≠ ⊥ := by
  let _ := H.relLattice hN
  exact fun h ↦ hx.1 ((c.iso hN).g_eq_bot.1 (Subtype.ext h))

/-- If there is an atom below `q`, then `c q ≠ 0`. -/
theorem ne_bot_of_atom (hN : H.NonDegenerate) (c : Coordinatization α H) {q a : α}
    (ha : IsLatAtom a) (haq : a ≼ q) : (c.f q).val ≠ ⊥ := fun h ↦
  atom_ne_bot hN c ha (le_bot_iff.1 (h ▸ (c.rle_iff a q).1 haq))

/-- The point `D·v` of a vector `v ≠ 0` in `c q` is an atom below `q`. -/
theorem atom_of_vec (hN : H.NonDegenerate) (c : Coordinatization α H) {q : α} {v : E}
    (hv : v ∈ (c.f q).val) (hv0 : v ≠ 0) :
    ∃ x, IsLatAtom x ∧ x ≼ q ∧ (c.f x).val = D ∙ v := by
  let _ := H.relLattice hN
  obtain ⟨x, hx⟩ := c.surj (H.point hN v)
  have hxv : (c.f x).val = D ∙ v := by rw [hx]; rfl
  refine ⟨x, ((c.iso hN).atom_iff (x := x)).1
    (show IsLatAtom (c.f x) by rw [hx]; exact H.point_atom hN hv0),
    (c.rle_iff x q).2 ?_, hxv⟩
  rw [hxv, Submodule.span_singleton_le_iff_mem]
  exact hv

/-- If `c q ≠ 0`, then there is an atom below `q`. -/
theorem atom_of_ne_bot (hN : H.NonDegenerate) (c : Coordinatization α H) {q : α}
    (h : (c.f q).val ≠ ⊥) : ∃ a, IsLatAtom a ∧ a ≼ q := by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨x, hx, hxq, -⟩ := atom_of_vec hN c hu hu0
  exact ⟨x, hx, hxq⟩

/-- A maximal family below `q` is nonempty if there is an atom `a` below `q`; otherwise
`{a}` would be a larger family. -/
theorem MaxOrthFam.nonempty {q : α} {S : Set α} (hS : MaxOrthFam q S) {a : α}
    (ha : IsLatAtom a) (haq : a ≼ q) : S.Nonempty := by
  rw [← Set.ne_empty_iff_nonempty]
  intro h
  have hT : OrthFam q {a} :=
    ⟨fun b hb ↦ hb ▸ ⟨ha, haq⟩, fun b hb b' hb' hbb' ↦ absurd (hb.trans hb'.symm) hbb'⟩
  exact (Set.singleton_nonempty a).ne_empty (h ▸ hS.2 {a} hT (h ▸ Set.empty_subset _))

/-- If maximal families below `x` and `y` have the same size and `c x ≠ 0`, then
`c y ≠ 0`. -/
theorem ne_bot_of_card (hN : H.NonDegenerate) (c : Coordinatization α H) {x y : α}
    {S T : Set α} (hS : MaxOrthFam x S) (hT : MaxOrthFam y T) (hST : #S = #T)
    (h : (c.f x).val ≠ ⊥) : (c.f y).val ≠ ⊥ := by
  obtain ⟨a, ha, hax⟩ := atom_of_ne_bot hN c h
  have hS0 : #S ≠ 0 := mk_ne_zero_iff.2 (MaxOrthFam.nonempty hS ha hax).to_subtype
  obtain ⟨⟨t, ht⟩⟩ := mk_ne_zero_iff.1 (hST ▸ hS0)
  exact ne_bot_of_atom hN c (hT.1.1 t ht).1 (hT.1.1 t ht).2

/-- The vectors of an orthogonal family of atoms are orthogonal: if `c s = D·e_s`, then
`[e_s, e_s'] = 0` for `s ≠ s'`. -/
theorem vec_orth (c : Coordinatization α H) {x : α} {S : Set α} (hS : OrthFam x S)
    (e : S → E) (he : ∀ s : S, (c.f s).val = D ∙ e s) (s s' : S) (h : s ≠ s') :
    H (e s) (e s') = 0 := by
  have h1 := (c.rle_iff _ _).1 (hS.2 s s.property s' s'.property fun h' ↦ h (Subtype.ext h'))
  rw [c.compl, he s'] at h1
  have h2 : e s ∈ H.perp (D ∙ e s') := h1 (he s ▸ Submodule.mem_span_singleton_self _)
  exact H.orth_symm.1 (H.mem_perp.1 h2 _ (Submodule.mem_span_singleton_self _))

/-- **A maximal family leaves nothing out.** If `a ∈ c x` is orthogonal to all vectors `e_s`
of a maximal family below `x` and `c x` has no isotropic vectors, then `a = 0`. Otherwise the
point `D·a` would be an atom below `x`, orthogonal to the whole family and not in it (else
`[a, a] = 0`): a larger family. -/
theorem max_orth_zero (hN : H.NonDegenerate) (c : Coordinatization α H) {x : α} {S : Set α}
    (hS : MaxOrthFam x S) (haniso : ∀ v ∈ (c.f x).val, H v v = 0 → v = 0)
    (e : S → E) (he : ∀ s : S, (c.f s).val = D ∙ e s)
    {a : E} (ha : a ∈ (c.f x).val) (h0 : ∀ s, H (e s) a = 0) : a = 0 := by
  by_contra ha0
  obtain ⟨⟨hSat, hSorth⟩, -⟩ := id hS
  obtain ⟨y, hyat, hyx, hyv⟩ := atom_of_vec hN c ha ha0
  -- `y` is orthogonal to the whole family
  have hsy : ∀ s ∈ S, s ≼ y′ := by
    intro s hs
    rw [c.rle_iff, c.compl, hyv, he ⟨s, hs⟩, Submodule.span_singleton_le_iff_mem, H.mem_perp]
    intro m hm
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hm
    rw [H.smul_left, H.orth_symm.1 (h0 ⟨s, hs⟩), mul_zero]
  -- `y` is not in the family, since `[a, a] ≠ 0`
  have hyS : y ∉ S := by
    intro hyS
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1
      (show a ∈ D ∙ e ⟨y, hyS⟩ by rw [← he, hyv]; exact Submodule.mem_span_singleton_self _)
    have h4 : H a (t • e ⟨y, hyS⟩) = 0 := by
      rw [H.smul_right, H.orth_symm.1 (h0 ⟨y, hyS⟩), zero_mul]
    exact ha0 (haniso a ha (ht ▸ h4))
  -- so `insert y S` is a larger orthogonal family
  have hT : OrthFam x (insert y S) := by
    refine ⟨?_, ?_⟩
    · rintro b (rfl | hb)
      · exact ⟨hyat, hyx⟩
      · exact hSat b hb
    · rintro a' (rfl | ha') b (rfl | hb) hab
      · exact absurd rfl hab
      · exact KreinLattice.orth_symm (hsy b hb)
      · exact hsy a' ha'
      · exact hSorth a' ha' b hb hab
  exact hyS ((hS.2 _ hT (Set.subset_insert y S)) ▸ Set.mem_insert y S)

end Atoms

end HForm

end KreinLattice
