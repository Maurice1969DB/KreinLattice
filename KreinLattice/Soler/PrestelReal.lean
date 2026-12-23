import KreinLattice.Soler.PrestelArchimedes

/-!
# Prestel: the symmetric central scalars embed in ℝ

Let F be the field of symmetric central scalars (`symPart`, a subfield of
`Subring.center D`), ordered by x ≤ y ⇔ y − x ∈ P. We construct an injective ring
homomorphism F → ℝ (Prestel §4).

1. `pos_below`: every positive y lies above some 1/m (no infinitesimals), using
   v + 1/v − 2 = (v − 1)²/v ∈ P.
2. `Fsym A`: F with this ordering; it is linear (`linear`) and archimedean (Lemma 4.1
   and step 1).
3. `toR`: Hölder's theorem (`Archimedean.embedReal`) gives an additive order embedding
   φ : F → ℝ with φ(1) = 1.
4. `toR_mul`: φ(xy) = φ(x)φ(y). For fixed f, y ↦ φ(f²y) is monotone and additive, hence a
   multiple of φ (`linear_toR`); and 4xy = (x + 1)²y − (x − 1)²y.

Prestel uses Theorem 1.20 of his Lecture Notes (an archimedean semi-ordering is an
ordering); this is not needed here, since step 4 shows directly that φ is multiplicative.

If all symmetric scalars are central (`SymCentral D`), F consists of all symmetric scalars.
-/

namespace KreinLattice

namespace HForm

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable {B : HForm D E}

variable (D) in
/-- **The symmetric central scalars**, as a subfield of the field `Subring.center D`.
Closed under products: (ab)* = b*a* = ba = ab, since a is central. -/
def symPart : Subfield (Subring.center D) where
  carrier := {c | star (c : D) = c}
  mul_mem' {a b} ha hb := by
    change star ((a : D) * b) = a * b
    rw [star_mul, ha, hb]
    exact Subring.mem_center_iff.1 a.property b
  one_mem' := star_one D
  add_mem' {a b} ha hb := by
    change star ((a : D) + b) = a + b
    rw [star_add, ha, hb]
  zero_mem' := star_zero D
  neg_mem' {a} ha := by
    change star (-(a : D)) = -a
    rw [star_neg, ha]
  inv_mem' a ha := by
    change star (a : D)⁻¹ = (a : D)⁻¹
    rw [star_inv₀, ha]

namespace Prestel33

variable (A : Prestel33 B)

/-! ### No infinitesimals -/

include A in
/-- **Inverting a bound.** If 0 < u ≤ m (m natural), then 1/m ≤ 1/u. With v = u/m:
v + 1/v − 2 = (v − 1)²/v ≥ 0 and 1 − v ≥ 0, so 1/v ≥ 1. -/
theorem inv_below {u : D} (hu : u ∈ B.Lengths) (hu0 : u ≠ 0) {m : ℕ} (hm : m ≠ 0)
    (hmu : (m : D) - u ∈ B.Lengths) : u⁻¹ - (m : D)⁻¹ ∈ B.Lengths := by
  have hm0 := A.nat_ne_zero (D := D) hm
  have hvP : u * (m : D)⁻¹ ∈ B.Lengths := A.part_nat hu m
  have hv0 : u * (m : D)⁻¹ ≠ 0 := mul_ne_zero hu0 (inv_ne_zero hm0)
  have h1v : 1 - u * (m : D)⁻¹ ∈ B.Lengths := by
    have := A.part_nat hmu m
    rwa [sub_mul, mul_inv_cancel₀ hm0] at this
  have hvs : star (u * (m : D)⁻¹) = u * (m : D)⁻¹ := length_symm hvP
  -- v + v⁻¹ − 2 = (v − 1) v⁻¹ (v − 1) ∈ P
  have hag : u * (m : D)⁻¹ + (u * (m : D)⁻¹)⁻¹ - 2 ∈ B.Lengths := by
    have := length_smul (inv_length hvP) (u * (m : D)⁻¹ - 1)
    rw [star_sub, star_one, hvs] at this
    convert this using 1
    -- (v − 1)v⁻¹(v − 1) = (1 − v⁻¹)(v − 1) = v + v⁻¹ − 2
    rw [sub_mul (u * (m : D)⁻¹) 1, mul_inv_cancel₀ hv0, one_mul, sub_mul, one_mul, mul_sub,
      inv_mul_cancel₀ hv0, mul_one, ← one_add_one_eq_two]
    abel
  have h2 : (u * (m : D)⁻¹)⁻¹ - 1 ∈ B.Lengths := by
    have := A.length_add hag h1v
    convert this using 1
    rw [← one_add_one_eq_two]
    abel
  have := A.part_nat h2 m
  convert this using 1
  -- (m·u⁻¹ − 1)·m⁻¹ = u⁻¹ − m⁻¹, since m is central
  rw [mul_inv_rev, inv_inv, sub_mul, (Nat.cast_commute m u⁻¹).eq, mul_assoc,
    mul_inv_cancel₀ hm0, mul_one, one_mul]

include A in
/-- **No infinitesimals**: if y ∈ P is central and y ≠ 0, then y ≥ 1/m for some natural
m ≥ 1. Apply Lemma 4.1 to 1/y and invert (`inv_below`). -/
theorem pos_below {y : D} (hyc : ∀ x : D, Commute x y) (hy : y ∈ B.Lengths) (hy0 : y ≠ 0) :
    ∃ m : ℕ, m ≠ 0 ∧ y - (m : D)⁻¹ ∈ B.Lengths := by
  obtain ⟨n, hn⟩ := A.archimedean (γ := y⁻¹) (fun x ↦ (hyc x).inv_right₀)
    (by rw [star_inv₀, length_symm hy])
  refine ⟨n + 1, Nat.succ_ne_zero n, ?_⟩
  have h1 : ((n + 1 : ℕ) : D) - y⁻¹ ∈ B.Lengths := by
    have := A.length_add hn A.one_length
    convert this using 1
    push_cast
    abel
  have := A.inv_below (inv_length hy) (inv_ne_zero hy0) (Nat.succ_ne_zero n) h1
  rwa [inv_inv] at this

/-! ### The ordered field F -/

/-- **The field F** of symmetric central scalars, as a type. Its ordering depends on the
form (through P), hence a type synonym indexed by `A`. -/
def Fsym (_A : Prestel33 B) : Type _ := symPart D

/-- F is a field: a subfield of the field `Subring.center D`. -/
noncomputable instance : Field (Fsym A) := inferInstanceAs (Field (symPart D))

variable {A}

/-- The scalar in D underlying an element of F. -/
def value (x : Fsym A) : D := ((show symPart D from x) : Subring.center D)

/-- Elements of F are symmetric. -/
theorem value_star (x : Fsym A) : star (value x) = value x :=
  (show symPart D from x).property

/-- An element of F is determined by its value. -/
theorem value_inj {x y : Fsym A} (h : value x = value y) : x = y :=
  Subtype.ext (Subtype.ext h)

/-- Elements of F are central. -/
theorem value_central (x : Fsym A) (z : D) : Commute z (value x) :=
  Subring.mem_center_iff.1 (show symPart D from x).val.property z

/-- `value` is additive. -/
theorem value_add (x y : Fsym A) : value (x + y) = value x + value y := rfl
/-- `value` is multiplicative. -/
theorem value_mul (x y : Fsym A) : value (x * y) = value x * value y := rfl
/-- `value 0 = 0`. -/
theorem value_zero : value (0 : Fsym A) = 0 := rfl
/-- `value 1 = 1`. -/
theorem value_one : value (1 : Fsym A) = 1 := rfl
/-- `value (n • x) = n * value x`. -/
theorem value_nsmul (n : ℕ) (x : Fsym A) : value (n • x) = (n : D) * value x := by
  rw [← nsmul_eq_mul]; rfl

variable (A)

/-- **The ordering of F**: x ≤ y ⇔ y − x ∈ P; it is linear by `linear`. -/
noncomputable instance : LinearOrder (Fsym A) where
  le x y := value y - value x ∈ B.Lengths
  le_refl x := by
    rw [sub_self]; exact zero_length
  le_trans x y z hxy hyz := by
    have := A.length_add hyz hxy
    rwa [sub_add_sub_cancel] at this
  le_antisymm x y hxy hyx := value_inj ((sub_eq_zero.1
    (A.length_neg (p := value y - value x) hxy (by rw [neg_sub]; exact hyx))).symm)
  le_total x y := by
    rcases A.linear (β := value y - value x) (by rw [star_sub, value_star, value_star])
      (fun z ↦ (value_central y z).sub_right (value_central x z)) with h | h
    · exact Or.inl h
    · exact Or.inr (by rwa [neg_sub] at h)
  toDecidableLE := Classical.decRel _

variable {A} in
/-- x ≤ y in F means y − x ∈ P. -/
theorem le_iff {x y : Fsym A} : x ≤ y ↔ value y - value x ∈ B.Lengths := Iff.rfl

instance : IsOrderedAddMonoid (Fsym A) where
  add_le_add_left a b h c := by
    rw [le_iff, value_add, value_add, add_sub_add_right_eq_sub]
    exact h

instance : ZeroLEOneClass (Fsym A) where
  zero_le_one := by
    rw [le_iff, value_one, value_zero, sub_zero]
    exact A.one_length

/-- **F is archimedean**: for x and y > 0 there is n with x ≤ n·y. Lemma 4.1 gives
x ≤ k and `pos_below` gives y ≥ 1/m, so x ≤ k ≤ km·y. -/
instance : Archimedean (Fsym A) where
  arch x y hy := by
    have hP : value y ∈ B.Lengths := by
      have := (le_iff).1 hy.le
      rwa [value_zero, sub_zero] at this
    have hne : value y ≠ 0 := fun h ↦ hy.ne' (value_inj (by rw [h, value_zero]))
    obtain ⟨m, hm, hym⟩ := A.pos_below (value_central y) hP hne
    obtain ⟨k, hk⟩ := A.archimedean (value_central x) (value_star x)
    refine ⟨k * m, ?_⟩
    rw [le_iff, value_nsmul]
    have := A.length_add (A.nat_mul_length hym (k * m)) hk
    convert this using 1
    push_cast
    rw [mul_sub, mul_assoc (k : D) (m : D) (m : D)⁻¹,
      mul_inv_cancel₀ (A.nat_ne_zero (D := D) hm), mul_one]
    abel

/-! ### The embedding into ℝ -/

/-- **The embedding φ : F → ℝ** (Hölder's theorem, `Archimedean.embedReal`): additive,
monotone, with φ(1) = 1. -/
noncomputable def toR : Fsym A →+o ℝ := Archimedean.embedReal (Fsym A)

/-- φ is injective. -/
theorem toR_inj : Function.Injective (toR A) := Archimedean.embedReal_injective _

/-- φ(1) = 1. -/
theorem toR_one : toR A 1 = 1 := Archimedean.embedReal_one

/-- φ reflects the order: φ(x) ≤ φ(y) ⇔ x ≤ y. -/
theorem toR_le_iff {x y : Fsym A} : toR A x ≤ toR A y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ (toR A).monotone' h⟩
  by_contra h'
  rw [not_le] at h'
  exact h'.ne (toR_inj A (le_antisymm ((toR A).monotone' h'.le) h))

/-- **Monotone and additive implies linear.** If g : F → ℝ is additive and monotone, then
g(y) = g(1)·φ(y). With k = ⌊N·φ(y)⌋ we have k ≤ N·y ≤ k + 1 in F, so
k·g(1) ≤ N·g(y) ≤ (k + 1)·g(1), and |g(y) − g(1)φ(y)| ≤ g(1)/N for every N. -/
theorem linear_toR (g : Fsym A →+ ℝ) (hg : Monotone g) (y : Fsym A) :
    g y = g 1 * toR A y := by
  have hc : 0 ≤ g 1 := by rw [← map_zero g]; exact hg zero_le_one
  by_contra hne
  have hd : 0 < |g y - g 1 * toR A y| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨N, hN⟩ := exists_nat_gt (g 1 / |g y - g 1 * toR A y|)
  have h1 : ((⌊(N : ℝ) * toR A y⌋ : ℤ) : ℝ) ≤ N * toR A y := Int.floor_le _
  have h2 : (N : ℝ) * toR A y < ⌊(N : ℝ) * toR A y⌋ + 1 := Int.lt_floor_add_one _
  have r1 : ⌊(N : ℝ) * toR A y⌋ • (1 : Fsym A) ≤ N • y := by
    rw [← toR_le_iff, map_zsmul, map_nsmul, toR_one]
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    exact h1
  have r2 : N • y ≤ (⌊(N : ℝ) * toR A y⌋ + 1) • (1 : Fsym A) := by
    rw [← toR_le_iff, map_zsmul, map_nsmul, toR_one]
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one, Int.cast_add, Int.cast_one]
    exact h2.le
  have g1 := hg r1
  have g2 := hg r2
  rw [map_zsmul, map_nsmul] at g1 g2
  simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_add, Int.cast_one] at g1 g2
  have k1 := mul_le_mul_of_nonneg_left h1 hc
  have k2 := mul_le_mul_of_nonneg_left h2.le hc
  have u : |(N : ℝ) * (g y - g 1 * toR A y)| ≤ g 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [abs_mul, Nat.abs_cast] at u
  rw [div_lt_iff₀ hd] at hN
  linarith

/-- φ(f²y) = φ(f²)·φ(y), since y ↦ φ(f²y) is additive and monotone:
f²·(y′ − y) = f(y′ − y)f* ∈ P ((3.7)(ii)). -/
theorem toR_sq_mul (f y : Fsym A) : toR A (f * f * y) = toR A (f * f) * toR A y := by
  let g : Fsym A →+ ℝ :=
    AddMonoidHom.mk' (fun x ↦ toR A (f * f * x)) (fun a b ↦ by rw [mul_add, map_add])
  have hg : Monotone g := fun a b hab ↦ (toR A).monotone' (by
    rw [le_iff] at hab ⊢
    have := length_smul hab (value f)
    rw [value_star] at this
    convert this using 1
    change value (f * f * b - f * f * a) = value (f * (b - a) * f)
    congr 1
    ring)
  simpa [g] using linear_toR A g hg y

/-- **φ is multiplicative**, since 4xy = (x + 1)²y − (x − 1)²y and
4x = (x + 1)² − (x − 1)². -/
theorem toR_mul (x y : Fsym A) : toR A (x * y) = toR A x * toR A y := by
  have e1 : x * y + x * y + x * y + x * y =
      (x + 1) * (x + 1) * y - (x - 1) * (x - 1) * y := by ring
  have e2 : x + x + x + x = (x + 1) * (x + 1) - (x - 1) * (x - 1) := by ring
  have h1 := congrArg (toR A) e1
  have h2 := congrArg (toR A) e2
  simp only [map_add, map_sub, toR_sq_mul] at h1 h2
  have : 4 * toR A (x * y) = 4 * (toR A x * toR A y) := by
    linear_combination h1 - toR A y * h2
  linarith

/-- φ as a ring homomorphism F →+* ℝ. -/
noncomputable def toRHom : Fsym A →+* ℝ where
  toFun := toR A
  map_one' := toR_one A
  map_mul' := toR_mul A
  map_zero' := map_zero _
  map_add' := map_add _

/-- `toRHom` is injective. -/
theorem toRHom_inj : Function.Injective (toRHom A) := toR_inj A

end Prestel33

end HForm

end KreinLattice
