import KreinLattice.Main.Theorem

/-!
# Krein lattices as Hilbert lattices with a fundamental symmetry

Corollary 5.8 of the paper: a relative lattice satisfies the conditions of the main theorem if and
only if it is the lattice of closed subspaces of an infinite-dimensional Hilbert space `H` over ℝ,
ℂ or ℍ, with `M′ = (JM)^⊥` for a linear `J` with `J = J*` and `J² = 1` (`krein_iff_hilbert`).

The two forms determine each other: `B(x, y) = G(Jx, y)` and `G(x, y) = B(Jx, y)`, because
`J² = 1`. We call this passage `HForm.twist`.

* Krein to Hilbert: `J` is `1` on `E₊` and `-1` on `E₋`; the space `(E, G)` is a Hilbert space by
  `formJ_hilbert`.
* Hilbert to Krein: `E₊ = {x | Jx = x}` and `E₋ = {x | Jx = -x}`.
-/

universe w

namespace KreinLattice

open RelLattice Quaternion

namespace HForm

section Twist

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable (G : HForm D E) (J : E →ₗ[D] E)

/-! ### The form `G(Jx, y)` -/

/-- The form `(x, y) ↦ G(Jx, y)`, hermitian because `J` is self-adjoint for `G`. -/
def twist (hJ : ∀ x y, G (J x) y = G x (J y)) : HForm D E where
  toFun x y := G (J x) y
  add_left x x' y := by rw [map_add, G.add_left]
  smul_left a x y := by rw [map_smul, G.smul_left]
  herm x y := by rw [hJ y x, G.herm' (J x) y]

variable {G J} (hJ : ∀ x y, G (J x) y = G x (J y)) (hJJ : ∀ x, J (J x) = x)

/-- The defining formula of `twist`. -/
theorem twist_apply (x y : E) : G.twist J hJ x y = G (J x) y := rfl

/-- `M′ = (JM)^⊥`: orthogonality for `G(Jx, y)` is `G`-orthogonality to `JM`. -/
theorem perp_twist (M : Submodule D E) : (G.twist J hJ).perp M = G.perp (M.map J) := by
  ext y
  constructor
  · rintro h _ ⟨m, hm, rfl⟩
    exact h m hm
  · intro h m hm
    exact h _ ⟨m, hm, rfl⟩

/-- `J` is also self-adjoint for the new form. -/
theorem twist_selfAdjoint (x y : E) : G.twist J hJ (J x) y = G.twist J hJ x (J y) := by
  rw [twist_apply, twist_apply, hJ (J x) y]

include hJJ in
/-- `(JM)^⊥` for the new form is `M^⊥` for the old one, since `J² = 1`. -/
theorem perp_twist_map (M : Submodule D E) : (G.twist J hJ).perp (M.map J) = G.perp M := by
  rw [perp_twist]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    rw [hJJ]; exact hm
  · intro hy
    exact ⟨J y, ⟨y, hy, rfl⟩, hJJ y⟩

include hJJ in
/-- Both forms have the same double orthogonal complements, hence the same closed subspaces. -/
theorem closed_twist (M : Submodule D E) :
    (G.twist J hJ).perp ((G.twist J hJ).perp M) = G.perp (G.perp M) := by
  -- `z ∈ M^⊥` iff `Jz ∈ M′`, since `G(Jm, Jz) = G(m, J²z)`
  have key : ∀ z, z ∈ G.perp M ↔ J z ∈ (G.twist J hJ).perp M := fun z ↦
    forall₂_congr fun m _ ↦ by rw [twist_apply, hJ, hJJ]
  ext y
  constructor
  · intro h z hz
    have h1 : G (J (J z)) y = 0 := h _ ((key z).1 hz)
    rwa [hJJ] at h1
  · intro h z hz
    exact h _ ((key (J z)).2 (by rwa [hJJ]))

include hJJ in
/-- The new form is non-degenerate if the old one is. -/
theorem twist_nonDegenerate (hN : G.NonDegenerate) : (G.twist J hJ).NonDegenerate := by
  intro x hx
  rw [← hJJ x, hN (J x) hx, map_zero]

/-! ### The eigenspaces of `J` -/

variable (J) in
/-- `E₊ = {x | Jx = x}`. -/
def plus : Submodule D E where
  carrier := {x | J x = x}
  add_mem' {x y} hx hy := by
    change J (x + y) = x + y
    rw [map_add, show J x = x from hx, show J y = y from hy]
  zero_mem' := map_zero J
  smul_mem' a x hx := by
    change J (a • x) = a • x
    rw [map_smul, show J x = x from hx]

variable (J) in
/-- `E₋ = {x | Jx = -x}`. -/
def minus : Submodule D E where
  carrier := {x | J x = -x}
  add_mem' {x y} hx hy := by
    change J (x + y) = -(x + y)
    rw [map_add, show J x = -x from hx, show J y = -y from hy, neg_add]
  zero_mem' := by
    change J 0 = -0
    rw [map_zero, neg_zero]
  smul_mem' a x hx := by
    change J (a • x) = -(a • x)
    rw [map_smul, show J x = -x from hx, smul_neg]

/-- `G(x, -y) = -G(x, y)`. -/
theorem neg_right' (x y : E) : G x (-y) = -G x y := by
  rw [← neg_one_smul D y, G.smul_right, star_neg, star_one, mul_neg_one]

include hJ in
/-- `E₊` and `E₋` are orthogonal: `G(a, b) = G(Ja, b) = G(a, Jb) = -G(a, b)`. -/
theorem plus_minus (h2 : (2 : D) ≠ 0) {a b : E} (ha : a ∈ plus J) (hb : b ∈ minus J) :
    G a b = 0 := by
  have h : G a b = -G a b := by
    have h1 := hJ a b
    rwa [show J a = a from ha, show J b = -b from hb, neg_right'] at h1
  have h3 : (2 : D) * G a b = 0 := by
    rw [two_mul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  exact (mul_eq_zero.1 h3).resolve_left h2

omit [StarRing D] in
include hJJ in
/-- `E = E₊ ⊕ E₋`, by `x = ½(x + Jx) + ½(x - Jx)`. -/
theorem isCompl_plus_minus (h2 : (2 : D) ≠ 0) : IsCompl (plus J) (minus J) := by
  constructor
  · -- `x = Jx = -x` gives `2x = 0`
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have h : x = -x := (show J x = x from hx).symm.trans hx'
    have h3 : (2 : D) • x = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h3).resolve_left h2
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    refine Submodule.mem_sup.2 ⟨(2 : D)⁻¹ • (x + J x), ?_, (2 : D)⁻¹ • (x - J x), ?_, ?_⟩
    · refine (plus J).smul_mem _ ?_
      change J (x + J x) = x + J x
      rw [map_add, hJJ, add_comm]
    · refine (minus J).smul_mem _ ?_
      change J (x - J x) = -(x - J x)
      rw [map_sub, hJJ, neg_sub]
    · rw [← smul_add, add_add_sub_cancel, ← two_smul D x, smul_smul, inv_mul_cancel₀ h2, one_smul]

include hJJ in
/-- For the new form `E₋` is the orthogonal complement of `E₊`, if `G` is anisotropic. For
`y ∈ E₊′` the vector `u = y + Jy` lies in `E₊`, and `G(u, u) = G(u, y) + G(Ju, y) = 0`. -/
theorem perp_plus (h2 : (2 : D) ≠ 0) (han : ∀ v, G v v = 0 → v = 0) :
    (G.twist J hJ).perp (plus J) = minus J := by
  ext y
  constructor
  · intro hy
    have hu : J (y + J y) = y + J y := by rw [map_add, hJJ, add_comm]
    have h1 : G (J (y + J y)) y = 0 := hy _ hu
    have h2' : G (y + J y) (J y) = 0 := by rw [← hJ]; exact h1
    rw [hu] at h1
    have h0 : y + J y = 0 := han _ (by rw [G.add_right, h1, h2', add_zero])
    exact eq_neg_of_add_eq_zero_right h0
  · intro hy a ha
    change G (J a) y = 0
    rw [show J a = a from ha]
    exact plus_minus hJ h2 ha hy

/-! ### Completeness of the two parts -/

/-- If `G` is positive and complete on `E = S + T` with `S ⊥ T`, then `S` is complete: the
`S`-component of a limit is a limit too. Here `r` is the real part `D → ℝ`. -/
theorem complete_part (r : D →+ ℝ) (hpos : ∀ v, 0 ≤ r (G v v)) {S T : Submodule D E}
    (hST : ∀ a ∈ S, ∀ b ∈ T, G a b = 0) (hsup : S ⊔ T = ⊤) {x : ℕ → E} (hx : ∀ n, x n ∈ S)
    {v : E} (hv : ∀ ε > 0, ∃ N, ∀ n ≥ N, r (G (x n - v) (x n - v)) < ε) :
    ∃ a ∈ S, ∀ ε > 0, ∃ N, ∀ n ≥ N, r (G (x n - a) (x n - a)) < ε := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : v ∈ S ⊔ T)
  refine ⟨a, ha, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hv ε hε
  refine ⟨N, fun n hn ↦ lt_of_le_of_lt ?_ (hN n hn)⟩
  -- Pythagoras: `x - (a + b) = (x - a) + (-b)`
  have hs : x n - a ∈ S := S.sub_mem (hx n) ha
  have ht : -b ∈ T := T.neg_mem hb
  have h0 := hST _ hs _ ht
  have h0' := (G.orth_symm).1 h0
  rw [show x n - (a + b) = (x n - a) + -b by abel, G.add_left, G.add_right, G.add_right, h0, h0',
    add_zero, zero_add, map_add]
  exact le_add_of_nonneg_right (hpos _)

/-- On `E₊` the new form is `G`. -/
theorem twist_plus {v : E} (hv : v ∈ plus J) : G.twist J hJ v v = G v v := by
  rw [twist_apply, show J v = v from hv]

/-- On `E₋` the new form is `-G`. -/
theorem twist_minus {v : E} (hv : v ∈ minus J) : G.twist J hJ v v = -G v v := by
  rw [twist_apply, show J v = -v from hv, ← neg_one_smul D v, G.smul_left, neg_one_mul]

end Twist

/-! ### Coordinatization by a Hilbert space with `J` -/

section Coord

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]

/-- `α` is the lattice of closed subspaces of `(E, G)`, with `x′` corresponding to `(JM)^⊥`. -/
structure JCoordinatization (α : Type w) [RelLattice α] (G : HForm D E) (J : E →ₗ[D] E) where
  /-- the map -/
  f : α → G.Closed
  /-- every closed subspace is attained -/
  surj : Function.Surjective f
  /-- `x ≼ y` iff `f x ⊆ f y` -/
  rle_iff : ∀ x y : α, x ≼ y ↔ (f x).val ≤ (f y).val
  /-- `f(x′) = (J(f x))^⊥` -/
  compl : ∀ x : α, (f (x′)).val = G.perp ((f x).val.map J)

variable {α : Type w} [RelLattice α] {B G : HForm D E} {J : E →ₗ[D] E}

/-- If `M′ = (JM)^⊥` and `M′′ = M^⊥⊥` for all `M`, a coordinatization by `B` is one by
`(G, J)`. -/
def Coordinatization.toJ (c : Coordinatization α B)
    (h1 : ∀ M, B.perp M = G.perp (M.map J)) (h2 : ∀ M, B.perp (B.perp M) = G.perp (G.perp M)) :
    JCoordinatization α G J where
  f x := ⟨(c.f x).val, (h2 _).symm.trans (c.f x).property⟩
  surj M := by
    obtain ⟨x, hx⟩ := c.surj ⟨M.val, (h2 _).trans M.property⟩
    have h := congrArg Subtype.val hx
    exact ⟨x, Subtype.ext h⟩
  rle_iff x y := c.rle_iff x y
  compl x := (c.compl x).trans (h1 _)

/-- The other way round: a coordinatization by `(G, J)` is one by `B`. -/
def JCoordinatization.toB (c : JCoordinatization α G J)
    (h1 : ∀ M, B.perp M = G.perp (M.map J)) (h2 : ∀ M, B.perp (B.perp M) = G.perp (G.perp M)) :
    Coordinatization α B where
  f x := ⟨(c.f x).val, (h2 _).trans (c.f x).property⟩
  surj M := by
    obtain ⟨x, hx⟩ := c.surj ⟨M.val, (h2 _).symm.trans M.property⟩
    have h := congrArg Subtype.val hx
    exact ⟨x, Subtype.ext h⟩
  rle_iff x y := c.rle_iff x y
  compl x := (c.compl x).trans (h1 _).symm

end Coord

end HForm

/-! ### The models -/

/-- `α` is the lattice of closed subspaces of an infinite-dimensional Hilbert space `(E, G)` over
`𝕜 = ℝ` or `ℂ` (`G` positive definite and complete), with `M′ = (JM)^⊥` for a linear `J` with
`J = J*` and `J² = 1`. Closed means `M^⊥⊥ = M`, which in a Hilbert space is the same as
topologically closed. -/
def HilbertModelRC (𝕜 : Type) [RCLike 𝕜] (α : Type w) [RelLattice α] : Prop :=
  ∃ (E : Type w) (_ : AddCommGroup E) (_ : Module 𝕜 E) (G : HForm 𝕜 E) (J : E →ₗ[𝕜] E),
    Form.DefiniteWith (HForm.toLin G) ⊤ 1 ∧ Form.Complete (HForm.toLin G) ⊤ 1 ∧
      (∀ x y, G (J x) y = G x (J y)) ∧ (∀ x, J (J x) = x) ∧
      ¬ FiniteDimensional 𝕜 E ∧ Nonempty (HForm.JCoordinatization α G J)

/-- The same over the quaternions. -/
def HilbertModelℍ (α : Type w) [RelLattice α] : Prop :=
  ∃ (E : Type w) (_ : AddCommGroup E) (_ : Module ℍ E) (G : HForm ℍ E) (J : E →ₗ[ℍ] E),
    G.DefiniteWith ⊤ 1 ∧ G.Complete ⊤ 1 ∧
      (∀ x y, G (J x) y = G x (J y)) ∧ (∀ x, J (J x) = x) ∧
      ¬ FiniteDimensional ℍ E ∧ Nonempty (HForm.JCoordinatization α G J)

open HForm

/-- Over ℝ and ℂ the Krein model and the Hilbert model with `J` are the same. -/
theorem kreinModelRC_iff {𝕜 : Type} [RCLike 𝕜] {α : Type w} [RelLattice α] :
    KreinModelRC 𝕜 α ↔ HilbertModelRC 𝕜 α := by
  constructor
  · -- Krein to Hilbert: `G(x, y) = H(Jx, y)`
    rintro ⟨E, _, _, H, hN, ⟨hH, -, P, hC, hdP, hvP, hdQ, hvQ⟩, hinf, ⟨c⟩⟩
    have hs : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
    have ht : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
    let J := Form.jOp hC 1 (-1)
    have hJJ : ∀ x, J (J x) = x := Form.jOp_jOp hC hs ht
    have hJ : ∀ x y, H (J x) y = H x (J y) := fun x y ↦
      (Form.jOp_selfAdjoint hC 1 (-1) hH.isRefl y x).symm
    have hG : toLin (H.twist J hJ) = Form.formJ hC 1 (-1) := by
      ext x y
      exact (Form.jOp_selfAdjoint hC 1 (-1) hH.isRefl x y).symm
    obtain ⟨hd, hv⟩ := Form.formJ_hilbert hH hC hs hdP hvP hdQ hvQ
    refine ⟨E, _, _, H.twist J hJ, J, by rw [hG]; exact hd, by rw [hG]; exact hv,
      twist_selfAdjoint hJ, hJJ, hinf, ⟨c.toJ (fun M ↦ ?_) (fun M ↦ ?_)⟩⟩
    · exact (perp_twist_map hJ hJJ M).symm
    · exact (closed_twist hJ hJJ M).symm
  · -- Hilbert to Krein: `H(x, y) = G(Jx, y)`, with the eigenspaces of `J`
    rintro ⟨E, _, _, G, J, hd, hv, hJ, hJJ, hinf, ⟨c⟩⟩
    have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
    have hpos : ∀ v, v ≠ 0 → 0 < RCLike.re (G v v) := fun v h0 ↦ by
      have h := hd v trivial h0
      rwa [one_mul] at h
    have hnn : ∀ v, 0 ≤ RCLike.re (G v v) := fun v ↦ by
      rcases eq_or_ne v 0 with rfl | h0
      · rw [G.zero_left, map_zero]
      · exact (hpos v h0).le
    have han : ∀ v, G v v = 0 → v = 0 := fun v h ↦ by
      by_contra h0
      have h1 := hpos v h0
      rw [h, map_zero] at h1
      exact lt_irrefl _ h1
    have hN : G.NonDegenerate := fun x hx ↦ han x (hx x)
    have hNB := twist_nonDegenerate hJ hJJ hN
    have hperp : Form.perp (toLin (G.twist J hJ)) (plus J) = minus J := by
      rw [perp_toLin, perp_plus hJ hJJ h2 han]
    have hC := isCompl_plus_minus hJJ h2
    refine ⟨E, _, _, G.twist J hJ, hNB, ⟨toLin_symm _, toLin_ker _ hNB, plus J, ?_⟩, hinf,
      ⟨c.toB (perp_twist hJ) (closed_twist hJ hJJ)⟩⟩
    rw [hperp]
    refine ⟨hC, ?_, ?_, ?_, ?_⟩
    · intro v hvP h0
      rw [toLin_apply, twist_plus hJ hvP, one_mul]
      exact hpos v h0
    · -- `E₊` is complete
      intro x hx hc
      have hsq : ∀ v ∈ plus J, 1 * RCLike.re (toLin (G.twist J hJ) v v) = RCLike.re (G v v) :=
        fun v hvP ↦ by rw [toLin_apply, twist_plus hJ hvP, one_mul]
      obtain ⟨v, -, hlim⟩ := hv x (fun _ ↦ trivial) (fun ε hε ↦ by
        obtain ⟨N, hN⟩ := hc ε hε
        exact ⟨N, fun m hm n hn ↦ by
          rw [toLin_apply, one_mul, ← hsq _ (Submodule.sub_mem _ (hx m) (hx n))]
          exact hN m hm n hn⟩)
      simp only [toLin_apply, one_mul] at hlim
      obtain ⟨a, ha, hla⟩ := complete_part RCLike.re hnn
        (fun a ha b hb ↦ plus_minus hJ h2 ha hb) hC.sup_eq_top hx hlim
      refine ⟨a, ha, fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := hla ε hε
      exact ⟨N, fun n hn ↦ by
        rw [hsq _ (Submodule.sub_mem _ (hx n) ha)]; exact hN n hn⟩
    · intro v hvQ h0
      rw [toLin_apply, twist_minus hJ hvQ, map_neg, neg_one_mul, neg_neg]
      exact hpos v h0
    · -- `E₋` is complete
      intro x hx hc
      have hsq : ∀ v ∈ minus J, -1 * RCLike.re (toLin (G.twist J hJ) v v) = RCLike.re (G v v) :=
        fun v hvQ ↦ by rw [toLin_apply, twist_minus hJ hvQ, map_neg, neg_one_mul, neg_neg]
      obtain ⟨v, -, hlim⟩ := hv x (fun _ ↦ trivial) (fun ε hε ↦ by
        obtain ⟨N, hN⟩ := hc ε hε
        exact ⟨N, fun m hm n hn ↦ by
          rw [toLin_apply, one_mul, ← hsq _ (Submodule.sub_mem _ (hx m) (hx n))]
          exact hN m hm n hn⟩)
      simp only [toLin_apply, one_mul] at hlim
      obtain ⟨a, ha, hla⟩ := complete_part RCLike.re hnn
        (fun a ha b hb ↦ (G.orth_symm).1 (plus_minus hJ h2 hb ha)) hC.symm.sup_eq_top hx hlim
      refine ⟨a, ha, fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := hla ε hε
      exact ⟨N, fun n hn ↦ by
        rw [hsq _ (Submodule.sub_mem _ (hx n) ha)]; exact hN n hn⟩

/-- The real part of a quaternion as an additive map. -/
def reHom : ℍ →+ ℝ where
  toFun x := x.re
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Over ℍ the Krein model and the Hilbert model with `J` are the same. -/
theorem kreinModelℍ_iff {α : Type w} [RelLattice α] : KreinModelℍ α ↔ HilbertModelℍ α := by
  constructor
  · -- Krein to Hilbert: everything is contained in `KreinWithJ`
    rintro ⟨E, _, _, H, hN, ⟨P, hC, σ, τ, hσ, hτ, -, -, -, -, hd, hv, h1, h2⟩, hinf, ⟨c⟩⟩
    refine ⟨E, _, _, H.formJ hC σ τ, H.jOp hC σ τ, hd, hv, fun x y ↦ ?_, H.jOp_jOp hC hσ hτ,
      hinf, ⟨c.toJ h1 h2⟩⟩
    rw [formJ_apply, formJ_apply, H.jOp_selfAdjoint hC σ τ (H.jOp hC σ τ x) y]
  · -- Hilbert to Krein, as over ℝ and ℂ
    rintro ⟨E, _, _, G, J, hd, hv, hJ, hJJ, hinf, ⟨c⟩⟩
    have h2 : (2 : ℍ) ≠ 0 := fun h ↦ by
      have h' : ((2 : ℝ) : ℍ) = ((0 : ℝ) : ℍ) := by exact_mod_cast h
      exact two_ne_zero (Quaternion.coe_injective h')
    have hpos : ∀ v, v ≠ 0 → 0 < reHom (G v v) := fun v h0 ↦ by
      have h := hd v trivial h0
      rwa [one_mul] at h
    have hnn : ∀ v, 0 ≤ reHom (G v v) := fun v ↦ by
      rcases eq_or_ne v 0 with rfl | h0
      · rw [G.zero_left, map_zero]
      · exact (hpos v h0).le
    have han : ∀ v, G v v = 0 → v = 0 := fun v h ↦ by
      by_contra h0
      have h1 := hpos v h0
      rw [h, map_zero] at h1
      exact lt_irrefl _ h1
    have hN : G.NonDegenerate := fun x hx ↦ han x (hx x)
    have hNB := twist_nonDegenerate hJ hJJ hN
    have hperp : (G.twist J hJ).perp (plus J) = minus J := perp_plus hJ hJJ h2 han
    have hC := isCompl_plus_minus hJJ h2
    have hC' : IsCompl (plus J) ((G.twist J hJ).perp (plus J)) := by rw [hperp]; exact hC
    -- the four statements on the two parts
    have hsP : ∀ v ∈ plus J, 1 * (G.twist J hJ v v).re = reHom (G v v) :=
      fun v hvP ↦ by rw [twist_plus hJ hvP, one_mul]; rfl
    have hsQ : ∀ v ∈ minus J, -1 * (G.twist J hJ v v).re = reHom (G v v) :=
      fun v hvQ ↦ by
        rw [twist_minus hJ hvQ, neg_one_mul]
        exact neg_neg (reHom (G v v))
    have hdP : (G.twist J hJ).DefiniteWith (plus J) 1 := fun v hvP h0 ↦ by
      rw [hsP v hvP]; exact hpos v h0
    have hdQ : (G.twist J hJ).DefiniteWith (minus J) (-1) := fun v hvQ h0 ↦ by
      rw [hsQ v hvQ]; exact hpos v h0
    have hvR : ∀ x : ℕ → E,
        (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, reHom (G (x m - x n) (x m - x n)) < ε) →
        ∃ v, ∀ ε > 0, ∃ N, ∀ n ≥ N, reHom (G (x n - v) (x n - v)) < ε := fun x hc ↦ by
      obtain ⟨v, -, hlim⟩ := hv x (fun _ ↦ trivial) (by simp only [one_mul]; exact hc)
      simp only [one_mul] at hlim
      exact ⟨v, hlim⟩
    have hcP : (G.twist J hJ).Complete (plus J) 1 := fun x hx hc ↦ by
      obtain ⟨v, hlim⟩ := hvR x (fun ε hε ↦ by
        obtain ⟨N, hN⟩ := hc ε hε
        exact ⟨N, fun m hm n hn ↦ by
          rw [← hsP _ (Submodule.sub_mem _ (hx m) (hx n))]; exact hN m hm n hn⟩)
      obtain ⟨a, ha, hla⟩ := complete_part reHom hnn
        (fun a ha b hb ↦ plus_minus hJ h2 ha hb) hC.sup_eq_top hx hlim
      refine ⟨a, ha, fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := hla ε hε
      exact ⟨N, fun n hn ↦ by
        rw [hsP _ (Submodule.sub_mem _ (hx n) ha)]; exact hN n hn⟩
    have hcQ : (G.twist J hJ).Complete (minus J) (-1) := fun x hx hc ↦ by
      obtain ⟨v, hlim⟩ := hvR x (fun ε hε ↦ by
        obtain ⟨N, hN⟩ := hc ε hε
        exact ⟨N, fun m hm n hn ↦ by
          rw [← hsQ _ (Submodule.sub_mem _ (hx m) (hx n))]; exact hN m hm n hn⟩)
      obtain ⟨a, ha, hla⟩ := complete_part reHom hnn
        (fun a ha b hb ↦ (G.orth_symm).1 (plus_minus hJ h2 hb ha)) hC.symm.sup_eq_top hx hlim
      refine ⟨a, ha, fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := hla ε hε
      exact ⟨N, fun n hn ↦ by
        rw [hsQ _ (Submodule.sub_mem _ (hx n) ha)]; exact hN n hn⟩
    rw [← hperp] at hdQ hcQ
    have hs : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
    have ht : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
    obtain ⟨hdJ, hvJ⟩ := (G.twist J hJ).formJ_hilbert hC' hs hdP hcP hdQ hcQ
    exact ⟨E, _, _, G.twist J hJ, hNB,
      ⟨plus J, hC', 1, -1, hs, ht, hdP, hcP, hdQ, hcQ, hdJ, hvJ,
        (G.twist J hJ).perp_eq_map hC' hs ht, (G.twist J hJ).closed_eq hC' hs ht⟩, hinf,
      ⟨c.toB (perp_twist hJ) (closed_twist hJ hJJ)⟩⟩

/-- **Corollary 5.8 of the paper.** A relative lattice satisfies (A), (I) and K1–K3 if and only if
it is the lattice of closed subspaces of an infinite-dimensional Hilbert space over ℝ, ℂ or ℍ, in
such a way that `x′` corresponds to `(JM)^⊥` for a linear `J` with `J = J*` and `J² = 1`. -/
theorem krein_iff_hilbert (α : Type w) [RelLattice α] :
    (AC α ∧ ThirdAtom α ∧ Nonempty (KreinLatticeK3 α)) ↔
      (HilbertModelRC ℝ α ∨ HilbertModelRC ℂ α ∨ HilbertModelℍ α) := by
  rw [krein_theorem, kreinModelRC_iff, kreinModelRC_iff, kreinModelℍ_iff]

end KreinLattice
