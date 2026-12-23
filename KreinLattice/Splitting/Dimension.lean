import KreinLattice.Splitting.Iso

/-!
# The dimension does not depend on the splitting element

Let `E = X ⊕ X′ = Y ⊕ Y′` with `Y ∩ X′ = 0`. Then a maximal orthogonal family of atoms below
`y` is not larger than one below `x` (`fam_le`). Applied in both directions this gives equal
dimensions (`fam_eq`, `dims_same`, `dims_opposite`), used for the Corollary in Section 6 of the
paper.

The proof is a counting argument, algebraic except at one point:

* let `e_s` (`s ∈ S`) be the vectors of the atoms below `x`, `f_t` (`t ∈ T`) those below `y`.
  A `w ∈ Y` orthogonal to all `e_s` is `0` (`max_orth_zero` and `Y ∩ X′ = 0`), so every `f_t`
  has an `s` with `[e_s, f_t] ≠ 0`;
* for fixed `s` only countably many `t` have `[e_s, f_t] ≠ 0`. This is Bessel's inequality in
  the Hilbert space `Y`, the only analytic input, taken as a hypothesis (`Bessel`) and proved
  for each division ring in `Splitting/Corollaries`;
* if `S` is infinite, `#T ≤ #S · ℵ₀ = #S`;
* if `S` is finite, `w ↦ ([w, e_s])_s` is an injective linear map `Y → D^S` and the `f_t` are
  independent, so `#T ≤ #S`.
-/

universe u

namespace KreinLattice

open RelLattice Cardinal

namespace HForm

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable {H : HForm D E} {α : Type u} [RelLattice α]

/-- The linear map `y ↦ [y, w]` on a subspace `Y`. -/
def linTo (H : HForm D E) (Y : Submodule D E) (w : E) : Y →ₗ[D] D where
  toFun y := H y w
  map_add' _ _ := H.add_left _ _ _
  map_smul' r a := H.smul_left r a w

/-- **The counting argument.** Let `f_t` be mutually orthogonal non-isotropic vectors in `Y`,
suppose only `0 ∈ Y` is orthogonal to all `e_s` (`hK`), and for each `z ∈ Y` only countably
many `t` have `[z, f_t] ≠ 0` (`hcount`, Bessel). Then `#T ≤ #S`. -/
theorem card_le {Y : Submodule D E} {S T : Type u} (hY : IsCompl Y (H.perp Y))
    (e : S → E) (f : T → E) (hf : ∀ t, f t ∈ Y) (hf0 : ∀ t, H (f t) (f t) ≠ 0)
    (hfl : ∀ t t', t ≠ t' → H (f t) (f t') = 0)
    (hK : ∀ y ∈ Y, (∀ s, H (e s) y = 0) → y = 0)
    (hcount : ∀ z ∈ Y, {t | H z (f t) ≠ 0}.Countable) : #T ≤ #S := by
  rcases finite_or_infinite S with hS | hS
  · -- `S` finite: linear algebra in `D^S`
    have := Fintype.ofFinite S
    let L : Y →ₗ[D] (S → D) := LinearMap.pi fun s ↦ linTo H Y (e s)
    let g : T → (S → D) := fun t ↦ L ⟨f t, hf t⟩
    have hg : LinearIndependent D g := by
      rw [linearIndependent_iff']
      intro F c hc j hj
      -- `y = Σ cᵢ fᵢ` is orthogonal to all `e_s`, hence `y = 0`
      let y : Y := ∑ i ∈ F, c i • (⟨f i, hf i⟩ : Y)
      have hLy : L y = 0 := by
        simp only [y, map_sum, map_smul]
        exact hc
      have hy0 : (y : E) = 0 := hK y y.property fun s ↦ H.orth_symm.1 (congrFun hLy s)
      -- `[y, f_j] = c_j·[f_j, f_j]`
      have h1 : linTo H Y (f j) y = c j * H (f j) (f j) := by
        simp only [y, map_sum, map_smul, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · rfl
        · intro i _ hij
          change c i * H (f i) (f j) = 0
          rw [hfl i j hij, mul_zero]
        · exact fun h ↦ absurd hj h
      have h2 : linTo H Y (f j) y = 0 := by
        change H (y : E) (f j) = 0
        rw [hy0, H.zero_left]
      rw [h2] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_right (hf0 j)
    have h1 := hg.cardinalMk_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, ← Cardinal.mk_fintype] at h1
    exact h1
  · -- `S` infinite: `T` is a union over `S` of countable sets
    let Ts : S → Set T := fun s ↦ {t | H (e s) (f t) ≠ 0}
    -- every `t` lies in some `Ts s`
    have hcov : ∀ t, ∃ s, t ∈ Ts s := by
      intro t
      by_contra h
      push Not at h
      have := hK (f t) (hf t) fun s ↦ by simpa [Ts] using h s
      exact hf0 t (by rw [this, H.zero_left])
    -- every `Ts s` is countable (Bessel, after writing `e_s = z + z′`)
    have hTs : ∀ s, (Ts s).Countable := by
      intro s
      obtain ⟨z, hz, z', hz', hzz⟩ :=
        Submodule.mem_sup.1 (hY.sup_eq_top ▸ Submodule.mem_top (x := e s))
      have : Ts s = {t | H z (f t) ≠ 0} := by
        ext t
        simp only [Ts, Set.mem_ofPred_eq]
        rw [← hzz, H.add_left, H.orth_symm.1 (H.mem_perp.1 hz' _ (hf t)), add_zero]
      rw [this]
      exact hcount z hz
    choose σ hσ using hcov
    let φ : (Σ s : S, Ts s) → T := fun p ↦ p.2.val
    have hφ : Function.Surjective φ := fun t ↦ ⟨⟨σ t, ⟨t, hσ t⟩⟩, rfl⟩
    calc #T ≤ #(Σ s : S, Ts s) := Cardinal.mk_le_of_surjective hφ
      _ = Cardinal.sum fun s ↦ #(Ts s) := Cardinal.mk_sigma _
      _ ≤ Cardinal.sum fun _ : S ↦ ℵ₀ :=
          Cardinal.sum_le_sum _ _ fun s ↦ Cardinal.mk_le_aleph0_iff.2 (hTs s).to_subtype
      _ = #S * ℵ₀ := Cardinal.sum_const' _ _
      _ = #S := Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk S)

/-- **Comparing families below two elements.** Let `E = X ⊕ X′ = Y ⊕ Y′` (`X = c x`,
`Y = c y`) with no isotropic vectors in `X` and `Y`, and `Y ∩ X′ = 0`. Then a maximal
orthogonal family below `y` is not larger than one below `x`. `hcount` is Bessel's inequality
in `Y`. -/
theorem fam_le (hN : H.NonDegenerate) (c : Coordinatization α H) {x y : α}
    {S T : Set α} (hS : MaxOrthFam x S) (hT : MaxOrthFam y T)
    (hX : IsCompl (c.f x).val (H.perp (c.f x).val))
    (hY : IsCompl (c.f y).val (H.perp (c.f y).val))
    (hXa : ∀ v ∈ (c.f x).val, H v v = 0 → v = 0)
    (hYa : ∀ v ∈ (c.f y).val, H v v = 0 → v = 0)
    (hYX : (c.f y).val ⊓ H.perp (c.f x).val = ⊥)
    (hcount : ∀ f : T → E, (∀ t, f t ∈ (c.f y).val) → (∀ t, f t ≠ 0) →
      (∀ t t', t ≠ t' → H (f t) (f t') = 0) →
      ∀ z ∈ (c.f y).val, {t | H z (f t) ≠ 0}.Countable) :
    #T ≤ #S := by
  obtain ⟨⟨hSat, -⟩, -⟩ := id hS
  obtain ⟨⟨hTat, -⟩, -⟩ := id hT
  choose e he0 hex hev using fun s : S ↦
    atom_vec c hN (hSat s s.property).left (hSat s s.property).right
  choose f hf0 hfy hfv using fun t : T ↦
    atom_vec c hN (hTat t t.property).left (hTat t t.property).right
  have hfl := vec_orth c hT.1 f hfv
  -- only `0 ∈ Y` is orthogonal to all `e_s`
  have hK : ∀ w ∈ (c.f y).val, (∀ s, H (e s) w = 0) → w = 0 := by
    intro w hw h0
    obtain ⟨a, ha, a', ha', haa⟩ :=
      Submodule.mem_sup.1 (hX.sup_eq_top ▸ Submodule.mem_top (x := w))
    have ha0 : a = 0 := max_orth_zero hN c hS hXa e hev ha fun s ↦ by
      have h1 := h0 s
      rwa [← haa, H.add_right, H.mem_perp.1 ha' _ (hex s), add_zero] at h1
    rw [ha0, zero_add] at haa
    exact (Submodule.mem_bot D).1 (hYX ▸ ⟨hw, haa ▸ ha'⟩)
  exact card_le hY e f hfy (fun t h ↦ hf0 t (hYa _ (hfy t) h)) hfl hK
    (hcount f hfy hf0 hfl)

/-- **Bessel's inequality in `M`**, in the form used here: for an orthogonal family of vectors
`f_t ≠ 0` in `M` and `z ∈ M`, only countably many `t` have `[z, f_t] ≠ 0`. Proved in
`Splitting/Corollaries` for definite subspaces over `ℝ`, `ℂ`, `ℍ`. -/
def Bessel (α : Type u) (H : HForm D E) (M : Submodule D E) : Prop :=
  ∀ (T : Set α) (f : T → E), (∀ t, f t ∈ M) → (∀ t, f t ≠ 0) →
    (∀ t t', t ≠ t' → H (f t) (f t') = 0) → ∀ z ∈ M, {t | H z (f t) ≠ 0}.Countable

/-- **Maximal families have equal size.** Under the hypotheses of `fam_le` in both directions
(`Y ∩ X′ = 0` and `X ∩ Y′ = 0`), maximal families below `x` and below `y` have the same size.
For `x = y`: the dimension `κ(x)` is well defined. -/
theorem fam_eq (hN : H.NonDegenerate) (c : Coordinatization α H) {x y : α}
    {S T : Set α} (hS : MaxOrthFam x S) (hT : MaxOrthFam y T)
    (hX : IsCompl (c.f x).val (H.perp (c.f x).val))
    (hY : IsCompl (c.f y).val (H.perp (c.f y).val))
    (hXa : ∀ v ∈ (c.f x).val, H v v = 0 → v = 0)
    (hYa : ∀ v ∈ (c.f y).val, H v v = 0 → v = 0)
    (hYX : (c.f y).val ⊓ H.perp (c.f x).val = ⊥)
    (hXY : (c.f x).val ⊓ H.perp (c.f y).val = ⊥)
    (hbX : Bessel α H (c.f x).val) (hbY : Bessel α H (c.f y).val) : #S = #T :=
  le_antisymm (fam_le hN c hT hS hY hX hYa hXa hXY (hbX S))
    (fam_le hN c hS hT hX hY hXa hYa hYX (hbY T))

/-- **Below an element with a Solèr sequence there is an infinite maximal family.** The atoms
`aₙ` of the sequence are distinct (if `aᵢ = aⱼ`, the vector of `aᵢ` would be isotropic), so
they form an infinite orthogonal family, which extends to a maximal one. -/
theorem fam_infinite (hN : H.NonDegenerate) (c : Coordinatization α H) {p : α}
    (rp : KreinLattice.SolerSeq p) (hPa : ∀ v ∈ (c.f p).val, H v v = 0 → v = 0) :
    ∃ S, MaxOrthFam p S ∧ ℵ₀ ≤ #S := by
  -- the atoms of the sequence are distinct
  have hinj : Function.Injective rp.a := by
    intro i j hij
    by_contra hne
    have h := (c.rle_iff _ _).1 (rp.orth i j hne)
    rw [hij, c.compl] at h
    obtain ⟨v, hv0, hvp, hva⟩ := atom_vec c hN (rp.a_atom j) (rp.a_le j)
    rw [hva] at h
    have h1 : v ∈ H.perp (D ∙ v) := h (Submodule.mem_span_singleton_self v)
    exact hv0 (hPa v hvp (H.mem_perp.1 h1 v (Submodule.mem_span_singleton_self v)))
  -- the sequence is an orthogonal family
  have h₀ : OrthFam p (Set.range rp.a) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact ⟨rp.a_atom n, rp.a_le n⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact rp.orth i j fun h ↦ hij (h ▸ rfl)
  obtain ⟨S, hS0, hS⟩ := max_contains h₀
  refine ⟨S, hS, ?_⟩
  rw [Cardinal.aleph0_le_mk_iff]
  exact ((Set.infinite_range_of_injective hinj).mono hS0).to_subtype

/-- `X′′ = X` as subspaces. -/
theorem perp_prime (c : Coordinatization α H) (x : α) :
    H.perp (c.f (x′)).val = (c.f x).val := by
  rw [c.compl]; exact (c.f x).property

/-- If `E = X ⊕ X′`, then also `E = X′ ⊕ X′′`, since `X′′ = X`. -/
theorem compl_prime (c : Coordinatization α H) {x : α}
    (hX : IsCompl (c.f x).val (H.perp (c.f x).val)) :
    IsCompl (c.f (x′)).val (H.perp (c.f (x′)).val) := by
  rw [perp_prime, c.compl]
  exact hX.symm

/-- **Same sign: equal dimensions.** If `Q ∩ P′ = 0` and `P ∩ Q′ = 0` (as when `P` and `Q`
have the same sign and `P′`, `Q′` the other one), then maximal families below `p` and `q`
have the same size, and so do those below `p′` and `q′`. -/
theorem dims_same (hN : H.NonDegenerate) (c : Coordinatization α H) {p q : α}
    (hP : IsCompl (c.f p).val (H.perp (c.f p).val))
    (hQ : IsCompl (c.f q).val (H.perp (c.f q).val))
    (hPa : ∀ v ∈ (c.f p).val, H v v = 0 → v = 0)
    (hP'a : ∀ v ∈ (c.f (p′)).val, H v v = 0 → v = 0)
    (hQa : ∀ v ∈ (c.f q).val, H v v = 0 → v = 0)
    (hQ'a : ∀ v ∈ (c.f (q′)).val, H v v = 0 → v = 0)
    (hbP : Bessel α H (c.f p).val) (hbP' : Bessel α H (c.f (p′)).val)
    (hbQ : Bessel α H (c.f q).val) (hbQ' : Bessel α H (c.f (q′)).val)
    (h1 : (c.f q).val ⊓ (c.f (p′)).val = ⊥) (h2 : (c.f p).val ⊓ (c.f (q′)).val = ⊥) :
    (∃ S T, MaxOrthFam p S ∧ MaxOrthFam q T ∧ #S = #T) ∧
    (∃ S T, MaxOrthFam (p′) S ∧ MaxOrthFam (q′) T ∧ #S = #T) := by
  obtain ⟨S, hS⟩ := max_exists p
  obtain ⟨T, hT⟩ := max_exists q
  obtain ⟨S', hS'⟩ := max_exists (p′)
  obtain ⟨T', hT'⟩ := max_exists (q′)
  refine ⟨⟨S, T, hS, hT, ?_⟩, ⟨S', T', hS', hT', ?_⟩⟩
  · apply fam_eq hN c hS hT hP hQ hPa hQa _ _ hbP hbQ
    · rw [← c.compl]; exact h1
    · rw [← c.compl]; exact h2
  · apply fam_eq hN c hS' hT' (compl_prime c hP) (compl_prime c hQ) hP'a hQ'a _ _ hbP' hbQ'
    · rw [perp_prime, inf_comm]; exact h2
    · rw [perp_prime, inf_comm]; exact h1

/-- **Opposite sign, separable: all dimensions are `ℵ₀`.** If `Q ∩ P = 0` and `P′ ∩ Q′ = 0`
(as when `Q` has the sign of `P′`) and the orthogonal families below `p` and `q` are
countable, then all four
maximal families are countably infinite: below `p` and `q` lies a Solèr sequence, the family
below `p′` has the size of that below `q`, and the one below `q′` that of the one below `p`. -/
theorem dims_opposite (hN : H.NonDegenerate) (c : Coordinatization α H) {p q : α}
    (rp : KreinLattice.SolerSeq p) (rq : KreinLattice.SolerSeq q)
    (hP : IsCompl (c.f p).val (H.perp (c.f p).val))
    (hQ : IsCompl (c.f q).val (H.perp (c.f q).val))
    (hPa : ∀ v ∈ (c.f p).val, H v v = 0 → v = 0)
    (hP'a : ∀ v ∈ (c.f (p′)).val, H v v = 0 → v = 0)
    (hQa : ∀ v ∈ (c.f q).val, H v v = 0 → v = 0)
    (hQ'a : ∀ v ∈ (c.f (q′)).val, H v v = 0 → v = 0)
    (hbP : Bessel α H (c.f p).val) (hbP' : Bessel α H (c.f (p′)).val)
    (hbQ : Bessel α H (c.f q).val) (hbQ' : Bessel α H (c.f (q′)).val)
    (h1 : (c.f q).val ⊓ (c.f p).val = ⊥) (h2 : (c.f (p′)).val ⊓ (c.f (q′)).val = ⊥)
    (hcp : ∀ S : Set α, OrthFam p S → S.Countable)
    (hcq : ∀ S : Set α, OrthFam q S → S.Countable) :
    (∃ S T, MaxOrthFam p S ∧ MaxOrthFam q T ∧ #S = #T) ∧
    (∃ S T, MaxOrthFam (p′) S ∧ MaxOrthFam (q′) T ∧ #S = #T) := by
  -- below `p` and `q`: countably infinite
  obtain ⟨S, hS, hSinf⟩ := fam_infinite hN c rp hPa
  obtain ⟨T, hT, hTinf⟩ := fam_infinite hN c rq hQa
  have hSc : #S = ℵ₀ :=
    le_antisymm (Cardinal.mk_le_aleph0_iff.2 (hcp S hS.1).to_subtype) hSinf
  have hTc : #T = ℵ₀ :=
    le_antisymm (Cardinal.mk_le_aleph0_iff.2 (hcq T hT.1).to_subtype) hTinf
  obtain ⟨S', hS'⟩ := max_exists (p′)
  obtain ⟨T', hT'⟩ := max_exists (q′)
  -- compare `p′` with `q`, and `q′` with `p`
  have hS'T : #S' = #T := by
    apply fam_eq hN c hS' hT (compl_prime c hP) hQ hP'a hQa _ _ hbP' hbQ
    · rw [perp_prime]; exact h1
    · rw [← c.compl]; exact h2
  have hT'S : #T' = #S := by
    apply fam_eq hN c hT' hS (compl_prime c hQ) hP hQ'a hPa _ _ hbQ' hbP
    · rw [perp_prime, inf_comm]; exact h1
    · rw [← c.compl, inf_comm]; exact h2
  refine ⟨⟨S, T, hS, hT, hSc.trans hTc.symm⟩, ⟨S', T', hS', hT', ?_⟩⟩
  rw [hS'T, hTc, hT'S, hSc]

end HForm

end KreinLattice
