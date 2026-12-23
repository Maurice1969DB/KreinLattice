import KreinLattice.Converse.K1K3
import KreinLattice.Form.HBridge

/-!
# The converse, part 3: K2, and the Krein lattice `L(E)`

K2 is the orthomodular law below `P` and below `P′`. In a Krein space `P` is a Hilbert space,
where the **projection theorem** holds: for a closed subspace `X ≤ P`, every `z ∈ P` is `a + b`
with `a ∈ X` and `b ⊥ X`. The orthomodular law follows directly.

* `oml_of_projection` (any division ring): projection ⇒ `OMLin`.
* `omlBelow` (any division ring): `OMLin` ⇒ `OMLbelow` in the lattice `L(E)`.
* `krein_lattice_alg_p` (any division ring): K1, K2 and K3 from anisotropy, the projection
  property and a Solèr sequence of vectors, with `p = P`.
* `projection_ℍ`: if `E = P ⊕ P′` and `P` is definite and complete, `P` has the projection
  property; the proof views `P` as a real Hilbert space (`HPart`) and uses Mathlib's projection
  theorem.
* `krein_lattice_part`: if `E = P ⊕ P′` with both parts definite and complete and `P`
  infinite-dimensional, then `L(E)` is a Krein lattice with `p = P`.
* `krein_lattice_ℍ`: an infinite-dimensional Krein space over `ℍ` (`KreinWithJ`) gives a Krein
  lattice `L(E)` (K1, K2, K3); if `P` is finite-dimensional, `P` and `P′` swap roles.
-/

namespace KreinLattice.HForm

open RelLattice

section General

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]

omit [StarRing D] in
/-- If `E = P ⊕ Q` with `P` and `Q` finite-dimensional, then `E` is finite-dimensional. -/
theorem finite_sum_alg {P Q : Submodule D E} (hC : IsCompl P Q)
    (hP : FiniteDimensional D P) (hQ : FiniteDimensional D Q) : FiniteDimensional D E := by
  have : FiniteDimensional D (P ⊔ Q : Submodule D E) := Submodule.finiteDimensional_sup P Q
  rw [hC.sup_eq_top] at this
  exact Module.Finite.equiv (LinearEquiv.ofTop (⊤ : Submodule D E) rfl)

variable (B : HForm D E)

/-- `P` has the projection property: for every closed `X ≤ P`, every `z ∈ P` is a sum `a + b`
with `a ∈ X` and `b ⊥ X`. -/
def Projection (P : Submodule D E) : Prop :=
  ∀ X : Submodule D E, B.perp (B.perp X) = X → X ≤ P →
    ∀ z ∈ P, ∃ a ∈ X, z - a ∈ B.perp X

/-- The projection property gives the orthomodular law. For closed `X ≤ Y ≤ P` and `z ∈ Y`,
write `z = a + b` with `a ∈ X`, `b ⊥ X`; then `b = z − a ∈ Y ∩ X′`, so
`z ∈ X + (Y ∩ X′)`. Conversely that sum lies in the closed subspace `Y`. -/
theorem oml_of_projection {P : Submodule D E} (h : B.Projection P) : B.OMLin P := by
  intro X Y hX hY hXY hYP
  apply le_antisymm
  · -- `X + (Y ∩ X′) ≤ Y`, hence also its closure
    have hle : X ⊔ (Y ⊓ B.perp X) ≤ Y := sup_le hXY inf_le_left
    calc B.perp (B.perp (X ⊔ (Y ⊓ B.perp X))) ≤ B.perp (B.perp Y) :=
          B.perp_anti (B.perp_anti hle)
      _ = Y := hY
  · -- `Y ≤ X + (Y ∩ X′)`
    intro z hz
    obtain ⟨a, ha, hb⟩ := h X hX (hXY.trans hYP) z (hYP hz)
    apply B.le_perp_perp
    rw [show z = a + (z - a) by abel]
    exact Submodule.add_mem_sup ha ⟨Y.sub_mem hz (hXY ha), hb⟩

/-- `OMLin` is the orthomodular law in the lattice `L(E)`: there `x ⋎ (y ⋏ x′)` is the closure
of `x + (y ∩ xᗮ)`, which `OMLin` says is `y`. -/
theorem omlBelow (hN : B.NonDegenerate) {P : B.Closed} (h : B.OMLin P.val) :
    @OMLbelow _ (B.relLattice hN) P := by
  let _ := B.relLattice hN
  intro x y hxy hyP
  apply Subtype.ext
  change B.perp (B.perp x.val ⊓ B.perp (y.val ⊓ B.perp x.val)) = y.val
  rw [← B.perp_sup]
  exact h x.val y.val x.property y.property hxy hyP

/-- `P` is closed if `E = P ⊕ P′` and the form is anisotropic on `P′`: for `x = p + q ∈ P′′`
with `p ∈ P`, `q ∈ P′`, the vector `q = x − p` lies in `P′′` and in `P′`, so `B(q, q) = 0` and
`q = 0`. -/
theorem closed_of_aniso {P : Submodule D E} (hC : IsCompl P (B.perp P))
    (ha : ∀ x ∈ B.perp P, B x x = 0 → x = 0) : B.perp (B.perp P) = P := by
  refine le_antisymm (fun x hx ↦ ?_) (B.le_perp_perp P)
  have hxtop : x ∈ P ⊔ B.perp P := hC.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hxtop
  have hq' : q ∈ B.perp (B.perp P) := by
    rw [show q = (p + q) - p by abel]
    exact Submodule.sub_mem _ hx (B.le_perp_perp P hp)
  rw [ha q hq ((B.mem_perp).1 hq' q hq), add_zero]
  exact hp

/-- **The Krein lattice from its ingredients.** If `E = P ⊕ P′`, the form is anisotropic on
`P` and on `P′`, both have the projection property, and there is a Solèr sequence of vectors
in `P`, then `L(E)` is a Krein lattice with `p = P`. -/
theorem krein_lattice_alg_p (hN : B.NonDegenerate) {P : Submodule D E}
    (hC : IsCompl P (B.perp P))
    (haP : ∀ x ∈ P, B x x = 0 → x = 0) (haQ : ∀ x ∈ B.perp P, B x x = 0 → x = 0)
    (hpP : B.Projection P) (hpQ : B.Projection (B.perp P))
    {e : ℕ → E} (he : B.SolerSeqVec P e) :
    letI := B.relLattice hN; ∃ K : KreinLatticeK3 B.Closed, K.p.val = P := by
  let _ := B.relLattice hN
  have hPg : B.perp (B.perp P) = P := B.closed_of_aniso hC haQ
  let p : B.Closed := ⟨P, hPg⟩
  have hl0 : B (e 0) (e 0) ≠ 0 := fun h ↦ (he.1 0).2 (haP (e 0) (he.1 0).1 h)
  obtain ⟨R⟩ := B.k3 hN p he hl0
  exact ⟨{ p := p
           K1 := B.k1 hN p haP
           K2 := B.omlBelow hN (B.oml_of_projection hpP)
           K2' := B.omlBelow hN (P := B.asClosed P) (B.oml_of_projection hpQ)
           soler := R }, rfl⟩

end General

/-! ### Over `ℍ`: the projection theorem -/

section Quaternions

open Quaternion

variable {E : Type*} [AddCommGroup E] [Module ℍ E] (B : HForm ℍ E)

open HPart

/-- **Projection theorem in `P`, over `ℍ`.** If `E = P ⊕ P′` and `P` is definite (sign
`σ ≠ 0`) and complete, then `P` has the projection property.

`P` is a real Hilbert space `H` (`HPart`). Let `X ≤ P` be closed in `E`.
1. `X` is closed in `H`: `x ∈ X` iff `x ⊥ T = P ∩ Xᗮ`. (A `v ⊥ X` splits as `v₁ + v₂` with
   `v₁ ∈ P`, `v₂ ∈ P′`; then `v₁ ∈ T` and `B(v, x) = B(v₁, x)` for `x ∈ P`.) So `X = Tᗮ` in `H`.
2. Mathlib gives `z = a + b` with `a ∈ X` and `b` really orthogonal to `X`.
3. Real orthogonality to an `ℍ`-subspace is quaternionic orthogonality (`orth_of_real`). -/
theorem projection_ℍ {P : Submodule ℍ E} (hC : IsCompl P (B.perp P)) {σ : ℝ} (hσ : σ ≠ 0)
    (hd : B.DefiniteWith P σ) (hv : B.Complete P σ) : B.Projection P := by
  intro X hX hXP z hz
  let H := HPart B P σ hd
  have : CompleteSpace H := B.complete_of_complete hd hv
  -- `X` and `T = P ∩ Xᗮ` as `ℍ`-subspaces of `H`
  let Xh : Submodule ℍ H :=
    { carrier := {h | h.vec ∈ X}
      add_mem' := fun ha hb ↦ X.add_mem ha hb
      zero_mem' := X.zero_mem
      smul_mem' := fun c _ ha ↦ X.smul_mem c ha }
  let Th : Submodule ℍ H :=
    { carrier := {h | h.vec ∈ B.perp X}
      add_mem' := fun ha hb ↦ (B.perp X).add_mem ha hb
      zero_mem' := (B.perp X).zero_mem
      smul_mem' := fun c _ ha ↦ (B.perp X).smul_mem c ha }
  -- step 1: `X = Tᗮ` (real)
  have hXT : Xh.restrictScalars ℝ = (Th.restrictScalars ℝ)ᗮ := by
    ext h
    rw [Submodule.mem_orthogonal]
    constructor
    · -- `x ∈ X` is orthogonal to `T ⊆ Xᗮ`
      intro hx t ht
      change σ * (B t.vec h.vec).re = 0
      rw [(B.orth_symm).1 ((B.mem_perp).1 ht h.vec hx), Quaternion.re_zero, mul_zero]
    · intro hx
      change h.vec ∈ X
      rw [← hX]
      refine (B.mem_perp).2 fun v hvX ↦ ?_
      -- `v = v₁ + v₂` with `v₁ ∈ P`, `v₂ ∈ P′`
      have hvtop : v ∈ P ⊔ B.perp P := hC.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hvtop
      have hv₂X : v₂ ∈ B.perp X := B.perp_anti hXP hv₂
      have hv₁X : v₁ ∈ B.perp X := by
        rw [show v₁ = (v₁ + v₂) - v₂ by abel]
        exact (B.perp X).sub_mem hvX hv₂X
      -- `B(v₂, h) = 0`, since `h ∈ P` and `v₂ ∈ P′`
      have h2 : B v₂ h.vec = 0 := (B.orth_symm).1 ((B.mem_perp).1 hv₂ h.vec h.vec_mem)
      -- `B(v₁, h) = 0`: real orthogonality to all of `T` gives quaternionic orthogonality
      let t : H := ofV ⟨v₁, hv₁⟩
      have ht : t ∈ Th := hv₁X
      have h1 : B h.vec t.vec = 0 :=
        orth_of_real hσ (S := Th) (fun x hx' ↦ by
          rw [real_inner_comm]; exact hx x hx') ht
      rw [B.add_left, h2, add_zero]
      exact (B.orth_symm).1 h1
  -- `X` is closed in `H`, so there is a projection
  have hcl : IsClosed ((Xh.restrictScalars ℝ : Set H)) := by
    rw [hXT]; exact Submodule.isClosed_orthogonal _
  have : CompleteSpace (Xh.restrictScalars ℝ) := hcl.completeSpace_coe
  -- step 2: `z = a + b`
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := Xh.restrictScalars ℝ) (ofV ⟨z, hz⟩ : H)
  refine ⟨a.vec, ha, ?_⟩
  have hz' : z - a.vec = b.vec := by
    have := congrArg HPart.vec hab
    rw [vec_add, vec_of] at this
    change z = a.vec + b.vec at this
    rw [this]; abel
  rw [hz']
  -- step 3: `b` is quaternionically orthogonal to `X`
  refine (B.mem_perp).2 fun x hx ↦ ?_
  let xh : H := ofV ⟨x, hXP hx⟩
  have hxh : xh ∈ Xh := hx
  have := orth_of_real hσ (S := Xh) (w := b)
    (fun y hy ↦ by rw [real_inner_comm]; exact hb y hy) hxh
  exact (B.orth_symm).1 this

/-- A definite subspace is anisotropic: `B(x, x) = 0` only for `x = 0`. -/
theorem aniso_of_definite {P : Submodule ℍ E} {σ : ℝ} (hd : B.DefiniteWith P σ) :
    ∀ x ∈ P, B x x = 0 → x = 0 := fun x hx h0 ↦ by
  by_contra hx0
  have := hd x hx hx0
  rw [h0, Quaternion.re_zero, mul_zero] at this
  exact lt_irrefl 0 this

/-- `P` is closed if `E = P ⊕ P′` and `P′` is definite (`closed_of_aniso`). -/
theorem closed_of_compl {P : Submodule ℍ E} (hC : IsCompl P (B.perp P)) {τ : ℝ}
    (hd : B.DefiniteWith (B.perp P) τ) : B.perp (B.perp P) = P :=
  B.closed_of_aniso hC (B.aniso_of_definite hd)

/-- If `E = P ⊕ P′` with `P` and `P′` definite and complete and `P` infinite-dimensional,
then `L(E)` is a Krein lattice with `p = P`.
* K1: `P` is definite, so `P ∩ P′ = 0` (`k1`).
* K2: `P` and `P′` are Hilbert spaces with the projection theorem (`projection_ℍ`), hence the
  orthomodular law (`oml_of_projection`).
* K3: Gram–Schmidt gives a Solèr sequence of vectors (`soler_seq_infinite`), which becomes a
  Solèr sequence in `L(E)` (`k3`). -/
theorem krein_lattice_part (hN : B.NonDegenerate) {P : Submodule ℍ E}
    (hC : IsCompl P (B.perp P)) {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hdP : B.DefiniteWith P σ) (hvP : B.Complete P σ)
    (hdQ : B.DefiniteWith (B.perp P) τ) (hvQ : B.Complete (B.perp P) τ)
    (hinf : ¬ FiniteDimensional ℍ P) : Nonempty (@KreinLatticeK3 _ (B.relLattice hN)) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
  -- `E = P′ ⊕ P′′`
  have hC' : IsCompl (B.perp P) (B.perp (B.perp P)) := by
    rw [B.closed_of_compl hC hdQ]; exact hC.symm
  obtain ⟨e, he⟩ := B.soler_seq_infinite hσ hdP hinf
  obtain ⟨K, -⟩ := B.krein_lattice_alg_p hN hC (B.aniso_of_definite hdP)
    (B.aniso_of_definite hdQ) (B.projection_ℍ hC hσ0 hdP hvP) (B.projection_ℍ hC' hτ0 hdQ hvQ) he
  exact ⟨K⟩

/-- **Converse over `ℍ`.** If `E` is an infinite-dimensional Krein space over `ℍ`
(`KreinWithJ`: `E = P ⊕ P′` with `P` and `P′` definite and complete), the lattice `L(E)` of
closed subspaces is a Krein lattice (K1, K2, K3).

One of `P`, `P′` is infinite-dimensional (`finite_sum_alg`); take it as `p`. The roles are
symmetric since `P′′ = P` (`closed_of_compl`). -/
theorem krein_lattice_ℍ (hN : B.NonDegenerate) (hK : B.KreinWithJ)
    (hinf : ¬ FiniteDimensional ℍ E) : Nonempty (@KreinLatticeK3 _ (B.relLattice hN)) := by
  obtain ⟨P, hC, σ, τ, hσ, hτ, hdP, hvP, hdQ, hvQ, -⟩ := hK
  by_cases hP : FiniteDimensional ℍ P
  · -- `P` is finite-dimensional, so `P′` is not: swap the roles
    have hQ : ¬ FiniteDimensional ℍ (B.perp P) := fun hQ ↦ hinf (finite_sum_alg hC hP hQ)
    have hPg : B.perp (B.perp P) = P := B.closed_of_compl hC hdQ
    have hC' : IsCompl (B.perp P) (B.perp (B.perp P)) := by rw [hPg]; exact hC.symm
    have hdP' : B.DefiniteWith (B.perp (B.perp P)) σ := by rw [hPg]; exact hdP
    have hvP' : B.Complete (B.perp (B.perp P)) σ := by rw [hPg]; exact hvP
    exact B.krein_lattice_part hN hC' hτ hσ hdQ hvQ hdP' hvP' hQ
  · exact B.krein_lattice_part hN hC hσ hτ hdP hvP hdQ hvQ hP

end Quaternions

end KreinLattice.HForm
