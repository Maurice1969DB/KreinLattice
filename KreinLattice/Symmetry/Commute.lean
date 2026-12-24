import KreinLattice.Symmetry.Split

/-!
# Commuting rotations of one line make the scalars commutative

Let `e, f` be orthogonal vectors of length `1` spanning the plane `L`, and let `R` be a set of
pairwise commuting isometries of `L` that moves `D·e` to every point of `L`. Then `D` is
commutative and its involution is the identity (`comm_of_rotations`).

Proof. Some `W ∈ R` maps `D·e` to `D·f`: `W e = γ f`, and then `W f = δ e`. For `x ∈ D` some
`U ∈ R` maps `D·e` to `D·(e + x f)`: `U e = α (e + x f)`, and then `U f = β (−x* e + f)`.
Comparing `W (U e)` with `U (W e)` gives `αγ = γβ` and `αxδ = −γβx*`, so `xδ = −γx*`. For
`x = 1` this is `δ = −γ`, hence `xγ = γx*` for every `x`. So `x* = γ⁻¹xγ`, which preserves
products, while `*` reverses them.
-/

namespace KreinLattice.HForm

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable {B : HForm D E} {L : Submodule D E}

/-- An isometry maps `D·e ⊥ D·f` to orthogonal lines. If `U e = α (e + x f)` with `α ≠ 0`, then
`U f = β (−x* e + f)` for some `β`. -/
theorem image_of_orth {e f : L} (hee : B e e = 1) (hff : B f f = 1) (hef : B e f = 0)
    (hspan : ∀ v : L, ∃ a b : D, v = a • e + b • f) {U : L →ₗ[D] L}
    (hU : ∀ u v : L, B (U u) (U v) = B u v) {α x : D} (hα : α ≠ 0)
    (he : U e = α • (e + x • f)) : ∃ β : D, U f = β • (-star x • e + f) := by
  obtain ⟨a, b, hab⟩ := hspan (U f)
  have hfe : B f e = 0 := B.orth_symm.1 hef
  have h := hU f e
  rw [hfe, he, hab] at h
  simp only [Submodule.coe_add, Submodule.coe_smul, B.add_left, B.add_right, B.smul_left,
    B.smul_right, hee, hff, hef, hfe] at h
  -- `h : a α* + b x* α* = 0`
  have h2 : (a + b * star x) * star α = 0 := by
    rw [add_mul, ← h]; simp [mul_assoc]
  have h3 := (mul_eq_zero.1 h2).resolve_right (star_ne_zero.2 hα)
  refine ⟨b, ?_⟩
  rw [hab, eq_neg_of_add_eq_zero_left h3, smul_add, smul_smul, mul_neg]

/-- **Commuting rotations.** A set of pairwise commuting isometries of the plane `L = De + Df`,
moving `D·e` to every point of `L`, forces `D` to be commutative with trivial involution. -/
theorem comm_of_rotations {e f : L} (hee : B e e = 1) (hff : B f f = 1) (hef : B e f = 0)
    (hspan : ∀ v : L, ∃ a b : D, v = a • e + b • f) (R : Set (L →ₗ[D] L))
    (hiso : ∀ U ∈ R, ∀ u v : L, B (U u) (U v) = B u v)
    (hcomm : ∀ U ∈ R, ∀ V ∈ R, ∀ v, U (V v) = V (U v))
    (htrans : ∀ v : L, v ≠ 0 → ∃ U ∈ R, ∃ α : D, U e = α • v) :
    (∀ x y : D, x * y = y * x) ∧ ∀ x : D, star x = x := by
  have hfe : B f e = 0 := B.orth_symm.1 hef
  -- coordinates with respect to `e, f` are unique
  have hcoord : ∀ {a b a' b' : D}, a • e + b • f = a' • e + b' • f → a = a' ∧ b = b' := by
    intro a b a' b' h
    have h1 := congrArg (fun v : L ↦ B v e) h
    have h2 := congrArg (fun v : L ↦ B v f) h
    simp only [Submodule.coe_add, Submodule.coe_smul, B.add_left, B.smul_left, hee, hff, hef,
      hfe, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact ⟨h1, h2⟩
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [Submodule.coe_zero, B.zero_left] at hff
    exact zero_ne_one hff
  -- the scalar in `U e = α • v` is not zero
  have hne : ∀ U ∈ R, ∀ {α : D} {v : L}, U e = α • v → α ≠ 0 := by
    rintro U hU α v h rfl
    have h1 := hiso U hU e e
    rw [h, zero_smul, Submodule.coe_zero, B.zero_left, hee] at h1
    exact zero_ne_one h1
  -- `W` maps `D·e` to `D·f` and back
  obtain ⟨W, hW, γ, hWe⟩ := htrans f hf0
  have hγ := hne W hW hWe
  obtain ⟨δ, hWf⟩ : ∃ δ : D, W f = δ • e := by
    obtain ⟨a, b, hab⟩ := hspan (W f)
    have h := hiso W hW f e
    rw [hWe, hab, hfe] at h
    simp only [Submodule.coe_add, Submodule.coe_smul, B.add_left, B.smul_left, B.smul_right,
      hff, hef, zero_mul, mul_zero, zero_add, one_mul] at h
    have hb := (mul_eq_zero.1 h).resolve_right (star_ne_zero.2 hγ)
    exact ⟨a, by rw [hab, hb, zero_smul, add_zero]⟩
  -- the relation `x δ = −γ x*`
  have key : ∀ x : D, x * δ = -(γ * star x) := by
    intro x
    have hv : e + x • f ≠ 0 := by
      intro h
      have := (hcoord (a := 1) (b := x) (a' := 0) (b' := 0) (by simpa using h)).1
      exact one_ne_zero this
    obtain ⟨U, hU, α, hUe⟩ := htrans _ hv
    have hα := hne U hU hUe
    obtain ⟨β, hUf⟩ := image_of_orth hee hff hef hspan (hiso U hU) hα hUe
    have h := hcomm W hW U hU e
    rw [hUe, hWe, map_smul, map_add, map_smul, hWe, hWf, map_smul, hUf] at h
    have h' : (α * (x * δ)) • e + (α * γ) • f = (-(γ * (β * star x))) • e + (γ * β) • f := by
      calc (α * (x * δ)) • e + (α * γ) • f = α • (γ • f + x • δ • e) := by
            rw [smul_add, smul_smul, smul_smul, smul_smul, add_comm, mul_assoc]
        _ = γ • β • (-star x • e + f) := h
        _ = _ := by
            rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, neg_eq_neg_one_mul]
            congr 2
            simp [mul_assoc]
    obtain ⟨h1, h2⟩ := hcoord h'
    -- `α x δ = −γ β x* = −α γ x*`; cancel `α`
    apply mul_left_cancel₀ hα
    rw [h1, ← mul_assoc γ, ← h2, mul_neg, mul_assoc]
  have hδ : δ = -γ := by simpa using key 1
  have hconj : ∀ x : D, x * γ = γ * star x := by
    intro x
    have h := key x
    rwa [hδ, mul_neg, neg_inj] at h
  have hcommD : ∀ x y : D, x * y = y * x := by
    intro x y
    apply mul_right_cancel₀ hγ
    calc x * y * γ = γ * (star x * star y) := by
          rw [mul_assoc, hconj y, ← mul_assoc, hconj x, mul_assoc]
      _ = γ * star (y * x) := by rw [star_mul]
      _ = y * x * γ := (hconj _).symm
  exact ⟨hcommD, fun x ↦ mul_left_cancel₀ hγ (by rw [← hconj, hcommD])⟩

/-- In a commutative Pythagorean ring with trivial involution, `−1` is not a sum of squares. -/
theorem not_isSumSq (hD : Pyt D) (hcomm : ∀ x y : D, x * y = y * x)
    (hstar : ∀ x : D, star x = x) : ¬ IsSumSq (-1 : D) := by
  -- every sum of squares is a square
  have hsq : ∀ s : D, IsSumSq s → ∃ z : D, s = z * z := by
    intro s hs
    induction hs with
    | zero => exact ⟨0, by simp⟩
    | sq_add a _ ih =>
      obtain ⟨z, rfl⟩ := ih
      by_cases ha : a = 0
      · exact ⟨z, by rw [ha, zero_mul, zero_add]⟩
      · -- `a² + z² = a² (1 + (a⁻¹z)²)`
        obtain ⟨y, -, e⟩ := hD (a⁻¹ * z)
        rw [hstar, hstar] at e
        refine ⟨a * y, ?_⟩
        -- `a a (u u) = (a u) (a u)`, since `a` and `u` commute
        have sq : ∀ u : D, a * a * (u * u) = a * u * (a * u) := fun u ↦
          Commute.mul_mul_mul_comm (hcomm a u) a u
        have h1 := sq (a⁻¹ * z)
        rw [mul_inv_cancel_left₀ ha] at h1
        rw [← sq y, ← e, mul_add, mul_one, h1]
  intro h
  obtain ⟨z, hz⟩ := hsq _ h
  obtain ⟨y, hy, e⟩ := hD z
  rw [hstar, hstar, ← hz, add_neg_cancel] at e
  exact mul_ne_zero hy hy e.symm

end KreinLattice.HForm
