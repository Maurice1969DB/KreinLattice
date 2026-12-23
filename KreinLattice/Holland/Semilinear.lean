import KreinLattice.Holland.Addition

/-!
# Holland 3.6: the functional `Ft` on all of `E`, and the anti-automorphism `θ`

`Holland/Addition` chooses `F x` for `x ∉ D·e`, with `F (x + y) = F x + F y`. Here:

* On the line `D·e`, fix `y₀ ∉ D·e` and set `Ft x := F (x + y₀) − F y₀` (and `Ft x := F x`
  off the line). The choice of `y₀` is irrelevant: `F (x + w) = Ft x + F w` for every
  `w ∉ D·e` (`Ft_on_sum`).
* `Ft` is additive (`Ft_add`), `Ft x` belongs to `x` (`Ft_belongs`), and `Ft x ≠ 0` for
  `x ≠ 0` (`Ft_ne`), so `ker (Ft x) = pol (D·x)` (`Ft_ker`).
* `Ft (a • x)` belongs to the same point as `x`, so `Ft (a • x) = Ft x · c`; the factor does
  not depend on `x` (`coef_θ`) and is `θ a`. Hence `Ft (a • x) = Ft x · θ a` (`Ft_smul`).
* `θ (a + b) = θ a + θ b`, `θ (a * b) = θ b * θ a`, `θ 1 = 1`, and `θ a = 0` only for `a = 0`.

Together this is the dual form of the fundamental theorem of projective geometry for the
polarity, as in the proof of Holland's Theorem 3.6 (Bull. AMS 32 (1995)).
-/

namespace KreinLattice

open RelLattice

universe w

namespace HForm

variable {D E : Type*} [DivisionRing D] [AddCommGroup E] [Module D E]

/-! ### Rules for `g·c` -/

/-- `(g·c)·d = g·(c * d)`. -/
theorem rmul_rmul (g : E →ₗ[D] D) (c d : D) : rmul (rmul g c) d = rmul g (c * d) := by
  ext u; simp [mul_assoc]

/-- `g·c + g·d = g·(c + d)`. -/
theorem rmul_add_rmul (g : E →ₗ[D] D) (c d : D) : rmul g c + rmul g d = rmul g (c + d) := by
  ext u; simp [mul_add]

/-- `g·1 = g`. -/
theorem rmul_one (g : E →ₗ[D] D) : rmul g 1 = g := by ext u; simp

/-- `g·0 = 0`. -/
theorem rmul_zero_right (g : E →ₗ[D] D) : rmul g 0 = 0 := by ext u; simp

/-- `0·c = 0`. -/
theorem rmul_zero_left (c : D) : rmul (0 : E →ₗ[D] D) c = 0 := by ext u; simp

/-- The factor is unique: `g·c = g·d` with `g ≠ 0` gives `c = d`. -/
theorem rmul_inj {g : E →ₗ[D] D} (hg : g ≠ 0) {c d : D} (h : rmul g c = rmul g d) :
    c = d := by
  have h0 : rmul g (c - d) = 0 := by
    ext u
    have := LinearMap.congr_fun h u
    simp only [rmul_apply, LinearMap.zero_apply] at this ⊢
    rw [mul_sub, this, sub_self]
  exact sub_eq_zero.1 (rmul_zero hg h0)

namespace PointSystem

variable {α : Type w} [RelLattice α] [AC α] {G : PointSystem α D E}

omit [AC α] in
/-- The functional `0` belongs to every vector. -/
theorem belongs_zero (x : E) : G.BelongsTo x 0 := fun u _ ↦ by simp

omit [AC α] in
/-- For `a ≠ 0`, `a • x` and `x` have the same functionals: they span the same point. -/
theorem belongs_smul {a : D} (ha : a ≠ 0) (x : E) (g : E →ₗ[D] D) :
    G.BelongsTo (a • x) g ↔ G.BelongsTo x g := by
  unfold BelongsTo
  rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 a ha)]

/-- Three independent points: if `g₁ + g₂ + g₃ = 0` with `gᵢ` belonging to `u`, `v`, `t`
(`D·u ≠ D·v`, `t ∉ D·u ⊔ D·v`), then `g₁ = g₂ = g₃ = 0`. -/
theorem belongs_three_zero (hjoin : ∀ x d : α, IsLatAtom d → G.g (x ⋎ d) = G.g x ⊔ G.g d)
    {u v t : E} (hu : u ≠ 0) (hv : v ≠ 0) (ht : t ≠ 0) (huv : D ∙ u ≠ D ∙ v)
    (htuv : t ∉ D ∙ u ⊔ D ∙ v) {g₁ g₂ g₃ : E →ₗ[D] D}
    (h1 : G.BelongsTo u g₁) (h2 : G.BelongsTo v g₂) (h3 : G.BelongsTo t g₃)
    (h : g₁ + g₂ + g₃ = 0) : g₁ = 0 ∧ g₂ = 0 ∧ g₃ = 0 := by
  have h12 : g₁ + g₂ = 0 := G.belongs_three hjoin ht htuv h1 h2
    (by rw [eq_neg_of_add_eq_zero_left h]; exact belongs_neg h3)
  have h3' : g₃ = 0 := by rw [h12, zero_add] at h; exact h
  have h1' : g₁ = 0 := G.belongs_two hjoin hu hv huv h1
    (by rw [eq_neg_of_add_eq_zero_left h12]; exact belongs_neg h2)
  rw [h1', zero_add] at h12
  exact ⟨h1', h12, h3'⟩

namespace Gauge

variable (I : G.Gauge)

include I in
omit [AC α] in
/-- Some vector lies outside every plane `D·u ⊔ D·v` (dimension ≥ 3). -/
theorem outside_two (u v : E) : ∃ z, z ∉ D ∙ u ⊔ D ∙ v := by
  obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.2 (I.dim u v))
  exact ⟨z, hz⟩

omit [AC α] in
/-- Some vector lies outside `D·e`. -/
theorem y0_exists : ∃ y, y ∉ D ∙ I.e := by
  obtain ⟨z, hz⟩ := I.outside_two I.e I.e
  exact ⟨z, by rwa [sup_idem] at hz⟩

/-- An auxiliary vector `y₀ ∉ D·e`. -/
noncomputable def y₀ : E := Classical.choose I.y0_exists

omit [AC α] in
/-- `y₀ ∉ D·e`. -/
theorem y₀_outside : I.y₀ ∉ D ∙ I.e := Classical.choose_spec I.y0_exists

omit [AC α] in
/-- `x ∈ D·e` and `w ∉ D·e` give `x + w ∉ D·e`. -/
theorem add_outside {x w : E} (hx : x ∈ D ∙ I.e) (hw : w ∉ D ∙ I.e) : x + w ∉ D ∙ I.e := by
  intro h
  apply hw
  have := Submodule.sub_mem _ h hx
  rwa [add_sub_cancel_left] at this

open Classical in
/-- `F` on all of `E`: `Ft x = F (x + y₀) − F y₀` on `D·e`, and `Ft x = F x` elsewhere. -/
noncomputable def Ft (x : E) : E →ₗ[D] D :=
  if x ∈ D ∙ I.e then I.F (x + I.y₀) - I.F I.y₀ else I.F x

/-- Off the line `D·e`, `Ft = F`. -/
theorem Ft_outside {x : E} (hx : x ∉ D ∙ I.e) : I.Ft x = I.F x := by
  simp only [Ft, hx, ↓reduceIte]

/-- On the line `D·e`, `Ft x = F (x + y₀) − F y₀`. -/
theorem Ft_on {x : E} (hx : x ∈ D ∙ I.e) : I.Ft x = I.F (x + I.y₀) - I.F I.y₀ := by
  simp only [Ft, hx, ↓reduceIte]

/-- Shifting: for `x ∈ D·e` and `t`, `w`, `w − t ∉ D·e`,
`F (x + w) − F w = F (x + t) − F t` (`F_add` twice, with `w − t`). -/
theorem shiftT {x t w : E} (hx : x ∈ D ∙ I.e) (ht : t ∉ D ∙ I.e) (hw : w ∉ D ∙ I.e)
    (hwt : w - t ∉ D ∙ I.e) : I.F (x + w) - I.F w = I.F (x + t) - I.F t := by
  have e1 : x + t + (w - t) = x + w := by abel
  have e2 : t + (w - t) = w := by abel
  have h1 := I.F_add (I.add_outside hx ht) hwt (by rw [e1]; exact I.add_outside hx hw)
  have h2 := I.F_add ht hwt (by rw [e2]; exact hw)
  rw [e1] at h1
  rw [e2] at h2
  rw [h1, h2]
  abel

/-- The choice of `y₀` is irrelevant: `F (x + w) = Ft x + F w` for `x ∈ D·e`, `w ∉ D·e`. If
`w − y₀ ∉ D·e` this is `shiftT`; otherwise pass through a `z` outside the plane of `y₀`, `e`. -/
theorem Ft_on_sum {x w : E} (hx : x ∈ D ∙ I.e) (hw : w ∉ D ∙ I.e) :
    I.F (x + w) = I.Ft x + I.F w := by
  rw [I.Ft_on hx]
  suffices h : I.F (x + w) - I.F w = I.F (x + I.y₀) - I.F I.y₀ by rw [← h]; abel
  by_cases hwy : w - I.y₀ ∈ D ∙ I.e
  · obtain ⟨z, hz⟩ := I.outside_two I.y₀ I.e
    have hze : z ∉ D ∙ I.e := fun h ↦ hz (Submodule.mem_sup_right h)
    have hzy : z - I.y₀ ∉ D ∙ I.e := fun h ↦ hz (by
      have := Submodule.add_mem_sup (Submodule.mem_span_singleton_self (R := D) I.y₀) h
      rwa [add_sub_cancel] at this)
    have hwz : w - z ∉ D ∙ I.e := fun h ↦ hz (by
      have := Submodule.add_mem_sup (Submodule.mem_span_singleton_self (R := D) I.y₀)
        (Submodule.sub_mem _ hwy h)
      rwa [show I.y₀ + (w - I.y₀ - (w - z)) = z by abel] at this)
    rw [I.shiftT hx hze hw hwz, I.shiftT hx I.y₀_outside hze hzy]
  · exact I.shiftT hx I.y₀_outside hw hwy

/-- `F (-y) = -F y` for `y ∉ D·e`: for `t` outside the plane of `y` and `e`,
`F (y + t) = F y + F t` and `F t = F (-y) + F (y + t)`. -/
theorem F_neg {y : E} (hy : y ∉ D ∙ I.e) : I.F (-y) = -I.F y := by
  obtain ⟨t, ht⟩ := I.outside_two y I.e
  have hte : t ∉ D ∙ I.e := fun h ↦ ht (Submodule.mem_sup_right h)
  have hyt : y + t ∉ D ∙ I.e := fun h ↦ ht (by
    have := Submodule.sub_mem _ (Submodule.mem_sup_right h : y + t ∈ D ∙ y ⊔ D ∙ I.e)
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self y))
    rwa [add_sub_cancel_left] at this)
  have hny : -y ∉ D ∙ I.e := fun h ↦ hy (by
    have := Submodule.neg_mem _ h; rwa [neg_neg] at this)
  have e : -y + (y + t) = t := by abel
  have h1 := I.F_add hy hte hyt
  have h2 := I.F_add hny hyt (by rw [e]; exact hte)
  rw [e, h1] at h2
  calc I.F (-y) = I.F (-y) + (I.F y + I.F t) - I.F t - I.F y := by abel
    _ = I.F t - I.F t - I.F y := by rw [← h2]
    _ = -I.F y := by abel

/-- `Ft` is additive. -/
theorem Ft_add (x y : E) : I.Ft (x + y) = I.Ft x + I.Ft y := by
  by_cases hx : x ∈ D ∙ I.e <;> by_cases hy : y ∈ D ∙ I.e
  · -- both on the line
    have hs : x + y ∈ D ∙ I.e := Submodule.add_mem _ hx hy
    rw [I.Ft_on hs, I.Ft_on hy, show x + y + I.y₀ = x + (y + I.y₀) by abel,
      I.Ft_on_sum hx (I.add_outside hy I.y₀_outside)]
    abel
  · rw [I.Ft_outside (I.add_outside hx hy), I.Ft_outside hy, I.Ft_on_sum hx hy]
  · rw [add_comm x y, I.Ft_outside (I.add_outside hy hx), I.Ft_outside hx, I.Ft_on_sum hy hx,
      add_comm]
  · by_cases hs : x + y ∈ D ∙ I.e
    · -- `x + y` on the line: `Ft (x + y) = F x − F (-y)`
      have hny : -y ∉ D ∙ I.e := fun h ↦ hy (by
        have := Submodule.neg_mem _ h; rwa [neg_neg] at this)
      have h := I.Ft_on_sum hs hny
      rw [show x + y + -y = x by abel, I.F_neg hy] at h
      rw [I.Ft_outside hx, I.Ft_outside hy, h]
      abel
    · rw [I.Ft_outside hs, I.Ft_outside hx, I.Ft_outside hy]
      exact I.F_add hx hy hs

/-- `Ft 0 = 0`. -/
theorem Ft_zero : I.Ft 0 = 0 := by
  simpa using I.Ft_add 0 0

/-- `Ft x` belongs to `x`, also on the line `D·e`. For `x ≠ 0` on the line, split `F (x + w)`
along `x` and `w`, for `w = y₀` and for `w′` outside the plane of `x` and `y₀`. Both give
`Ft x = F (x + w) − F w`; comparing (`belongs_three_zero`) shows that the `w`-part is `F w`,
so `Ft x` is the `x`-part. -/
theorem Ft_belongs (x : E) : G.BelongsTo x (I.Ft x) := by
  have hj := I.hjoin
  by_cases hx : x ∈ D ∙ I.e
  swap
  · rw [I.Ft_outside hx]; exact I.F_belongs hx
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [I.Ft_zero]; exact belongs_zero 0
  have hxe := line_eq hx0 hx
  -- the two auxiliary vectors
  have hw := I.y₀_outside
  obtain ⟨w', hw'⟩ := I.outside_two x I.y₀
  have hw'e : w' ∉ D ∙ I.e := fun h ↦ hw' (Submodule.mem_sup_left (by rw [hxe]; exact h))
  have hw0 : I.y₀ ≠ 0 := I.ne_zero hw
  have hw'0 : w' ≠ 0 := I.ne_zero hw'e
  have hxw : D ∙ x ≠ D ∙ I.y₀ := fun h ↦ hw (by
    rw [← hxe, h]; exact Submodule.mem_span_singleton_self _)
  -- split
  have m1 : x + I.y₀ ∈ D ∙ x ⊔ D ∙ I.y₀ :=
    Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
      (Submodule.mem_span_singleton_self _)
  have m2 : x + w' ∈ D ∙ x ⊔ D ∙ w' :=
    Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
      (Submodule.mem_span_singleton_self _)
  obtain ⟨g₁, g₂, hg₁, hg₂, e1⟩ := G.belongs_split hj m1 (I.F_belongs (I.add_outside hx hw))
  obtain ⟨g₃, g₄, hg₃, hg₄, e2⟩ := G.belongs_split hj m2 (I.F_belongs (I.add_outside hx hw'e))
  obtain ⟨be, rfl⟩ := G.belongs_multiple hj hw0 (I.F_belongs hw) (I.F_ne hw) hg₂
  obtain ⟨be', rfl⟩ := G.belongs_multiple hj hw'0 (I.F_belongs hw'e) (I.F_ne hw'e) hg₄
  have s1 := I.Ft_on_sum hx hw
  have s2 := I.Ft_on_sum hx hw'e
  -- compare
  have k : (g₁ - g₃) + rmul (I.F I.y₀) (be - 1) + rmul (I.F w') (1 - be') = 0 := by
    have k0 : g₁ + rmul (I.F I.y₀) be - I.F I.y₀ = g₃ + rmul (I.F w') be' - I.F w' := by
      rw [← e1, ← e2, s1, s2]; abel
    ext u
    have := LinearMap.congr_fun k0 u
    simp only [LinearMap.add_apply, LinearMap.sub_apply, rmul_apply,
      LinearMap.zero_apply] at this ⊢
    rw [← sub_eq_zero] at this
    rw [← this]
    noncomm_ring
  obtain ⟨_, k2, _⟩ := belongs_three_zero hj hx0 hw0 hw'0 hxw hw' (belongs_sub hg₁ hg₃)
    (belongs_rmul (I.F_belongs hw) _) (belongs_rmul (I.F_belongs hw'e) _) k
  have hbe : be = 1 := sub_eq_zero.1 (rmul_zero (I.F_ne hw) k2)
  have hFt : I.Ft x = g₁ := by
    have := s1
    rw [e1, hbe, rmul_one] at this
    exact (add_right_cancel this).symm
  rw [hFt]
  exact hg₁

/-- `Ft x ≠ 0` for `x ≠ 0`. On the line, otherwise `F (x + y₀) = F y₀` would belong to two
distinct points. -/
theorem Ft_ne {x : E} (hx0 : x ≠ 0) : I.Ft x ≠ 0 := by
  by_cases hx : x ∈ D ∙ I.e
  swap
  · rw [I.Ft_outside hx]; exact I.F_ne hx
  intro h
  have hw := I.y₀_outside
  have s := I.Ft_on_sum hx hw
  rw [h, zero_add] at s
  have hxw : D ∙ (x + I.y₀) ≠ D ∙ I.y₀ := by
    intro e
    apply hw
    have h1 : x + I.y₀ ∈ D ∙ I.y₀ := by rw [← e]; exact Submodule.mem_span_singleton_self _
    have h2 : x ∈ D ∙ I.y₀ := by
      have := Submodule.sub_mem _ h1 (Submodule.mem_span_singleton_self I.y₀)
      rwa [add_sub_cancel_right] at this
    rw [← line_eq hx0 hx, line_eq hx0 h2]
    exact Submodule.mem_span_singleton_self _
  have h0 := G.belongs_two I.hjoin (I.ne_zero (I.add_outside hx hw)) (I.ne_zero hw) hxw
    (by rw [← s]; exact I.F_belongs (I.add_outside hx hw)) (I.F_belongs hw)
  exact I.F_ne hw h0

/-- `ker (Ft x) = pol (D·x)` for `x ≠ 0`. -/
theorem Ft_ker {x : E} (hx0 : x ≠ 0) : LinearMap.ker (I.Ft x) = G.pol (D ∙ x) :=
  G.belongs_ker I.hjoin hx0 (I.Ft_belongs x) (I.Ft_ne hx0)

/-! ### θ -/

/-- `Ft (a • x)` belongs to `x`. -/
theorem Ft_smul_belongs (a : D) (x : E) : G.BelongsTo x (I.Ft (a • x)) := by
  by_cases ha : a = 0
  · rw [ha, zero_smul, I.Ft_zero]; exact belongs_zero x
  · exact (belongs_smul ha x _).1 (I.Ft_belongs (a • x))

/-- `Ft (a • x) = Ft x · c` for some `c`. -/
theorem coef_exists {x : E} (hx : x ≠ 0) (a : D) : ∃ c, I.Ft (a • x) = rmul (I.Ft x) c :=
  G.belongs_multiple I.hjoin hx (I.Ft_belongs x) (I.Ft_ne hx) (I.Ft_smul_belongs a x)

/-- `θ a`: the factor `c` with `Ft (a • e) = Ft e · c`. -/
noncomputable def θ (a : D) : D := Classical.choose (I.coef_exists I.he a)

/-- `Ft (a • e) = Ft e · θ a`. -/
theorem θ_spec (a : D) : I.Ft (a • I.e) = rmul (I.Ft I.e) (I.θ a) :=
  Classical.choose_spec (I.coef_exists I.he a)

/-- For `x`, `y` on distinct lines the factor of `a` at `x` equals that at `y`:
`Ft (a • (x + y))` is both `Ft x · c + Ft y · d` and `(Ft x + Ft y) · m`, and `Ft x`, `Ft y` are
independent, so `c = m = d`. -/
theorem coef_eq {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : D ∙ x ≠ D ∙ y) {a c d : D}
    (hc : I.Ft (a • x) = rmul (I.Ft x) c) (hd : I.Ft (a • y) = rmul (I.Ft y) d) : c = d := by
  have hs0 : x + y ≠ 0 := by
    intro h
    apply hxy
    rw [eq_neg_of_add_eq_zero_right h, line_neg]
  obtain ⟨m, hm⟩ := I.coef_exists hs0 a
  rw [smul_add, I.Ft_add, I.Ft_add, hc, hd] at hm
  have k : rmul (I.Ft x) (c - m) + rmul (I.Ft y) (d - m) = 0 := by
    ext u
    have := LinearMap.congr_fun hm u
    simp only [LinearMap.add_apply, rmul_apply, LinearMap.zero_apply] at this ⊢
    rw [← sub_eq_zero] at this
    rw [← this]
    noncomm_ring
  have k1 : rmul (I.Ft x) (c - m) = 0 :=
    G.belongs_two I.hjoin hx hy hxy (belongs_rmul (I.Ft_belongs x) _)
      (by rw [eq_neg_of_add_eq_zero_left k]
          exact belongs_neg (belongs_rmul (I.Ft_belongs y) _))
  rw [k1, zero_add] at k
  have h1 := sub_eq_zero.1 (rmul_zero (I.Ft_ne hx) k1)
  have h2 := sub_eq_zero.1 (rmul_zero (I.Ft_ne hy) k)
  rw [h1, h2]

/-- The factor is `θ a` at every `x ≠ 0`: `coef_eq` with `e`, or, for `x ∈ D·e`, via a `z`
outside that line. -/
theorem coef_θ {x : E} (hx : x ≠ 0) {a c : D} (hc : I.Ft (a • x) = rmul (I.Ft x) c) :
    c = I.θ a := by
  by_cases hxe : D ∙ x = D ∙ I.e
  · obtain ⟨z, hz⟩ := I.y0_exists
    have hz0 : z ≠ 0 := I.ne_zero hz
    have hze : D ∙ z ≠ D ∙ I.e := fun h ↦ hz (by
      rw [← h]; exact Submodule.mem_span_singleton_self _)
    obtain ⟨cz, hcz⟩ := I.coef_exists hz0 a
    rw [I.coef_eq hx hz0 (by rw [hxe]; exact fun h ↦ hze h.symm) hc hcz]
    exact I.coef_eq hz0 I.he hze hcz (I.θ_spec a)
  · exact I.coef_eq hx I.he hxe hc (I.θ_spec a)

/-- `Ft` is semilinear: `Ft (a • x) = Ft x · θ a`. -/
theorem Ft_smul (a : D) (x : E) : I.Ft (a • x) = rmul (I.Ft x) (I.θ a) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [smul_zero, I.Ft_zero, rmul_zero_left]
  obtain ⟨c, hc⟩ := I.coef_exists hx a
  rw [hc, I.coef_θ hx hc]

/-- `θ (a + b) = θ a + θ b`. -/
theorem θ_add (a b : D) : I.θ (a + b) = I.θ a + I.θ b := by
  apply rmul_inj (I.Ft_ne I.he)
  rw [← I.Ft_smul, add_smul, I.Ft_add, I.Ft_smul, I.Ft_smul, rmul_add_rmul]

/-- `θ` reverses products: `θ (a * b) = θ b * θ a`, since
`Ft ((a * b) • e) = Ft (a • b • e) = (Ft e · θ b) · θ a`. -/
theorem θ_mul (a b : D) : I.θ (a * b) = I.θ b * I.θ a := by
  apply rmul_inj (I.Ft_ne I.he)
  rw [← I.Ft_smul, mul_smul, I.Ft_smul, I.Ft_smul, rmul_rmul]

/-- `θ 1 = 1`. -/
theorem θ_one : I.θ 1 = 1 := by
  apply rmul_inj (I.Ft_ne I.he)
  rw [← I.Ft_smul, one_smul, rmul_one]

/-- `θ a = 0` only for `a = 0`. -/
theorem θ_zero' {a : D} (h : I.θ a = 0) : a = 0 := by
  by_contra ha
  apply I.Ft_ne (smul_ne_zero ha I.he)
  rw [I.Ft_smul, h, rmul_zero_right]

end Gauge

/-- A gauge exists as soon as joins with atoms are sums, the dimension is ≥ 3 and `E ≠ 0`. -/
theorem gauge_exists (hjoin : ∀ x d : α, IsLatAtom d → G.g (x ⋎ d) = G.g x ⊔ G.g d)
    (hdim : ∀ u v : E, D ∙ u ⊔ D ∙ v ≠ ⊤) {e : E} (he : e ≠ 0) : Nonempty G.Gauge := by
  obtain ⟨fe, hfe, hfe0⟩ := G.belongs_exists hjoin he
  exact ⟨⟨hjoin, hdim, e, fe, he, hfe0, hfe⟩⟩

end PointSystem

end HForm

end KreinLattice
