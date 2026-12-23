import KreinLattice.Holland.Dual

/-!
# Holland 3.6: an additive choice of functionals

Each point `D·x` has a functional with kernel `pol (D·x)`, but only up to a scalar factor.
Here these factors are chosen coherently so that addition is preserved: the dual form of the
fundamental theorem of projective geometry, as in the proof of Holland's Theorem 3.6
(Bull. AMS 32 (1995)).

A functional `g` *belongs to* `x` (`BelongsTo x g`) if `pol (D·x) ⊆ ker g`; for `x ≠ 0` these
are the multiples `f·c` of one functional `f` (`belongs_multiple`).

**Gauge.** Fix `e ≠ 0` and a nonzero functional `f_e` belonging to `e`. For `x ∉ D·e`, `F x`
is the unique `g` belonging to `x` such that `g + f_e` belongs to `x + e` (`F_belongs`,
`F_unique`): the point `x + e` on the line through `x` and `e` fixes the factor of `x`.

**Addition.** For `x`, `y`, `x + y ∉ D·e`, `F (x + y) = F x + F y` (`F_add`). First for
independent `x, y, e` (`F_add_indep`), by comparing two decompositions of the functional at
`x + y + e`; then the dependent case, using a vector `z` outside the plane (dimension ≥ 3) and
`x + (y + z) = (x + y) + z`. Functionals belonging to independent vectors are independent
(`belongs_two`, `belongs_three`).
-/

namespace KreinLattice

open RelLattice

universe w

namespace HForm

variable {D E : Type*} [DivisionRing D] [AddCommGroup E] [Module D E]

/-- Right multiplication `(g·c) u = g u * c`; linear because scalars act on `E` from the
left. -/
def rmul (g : E →ₗ[D] D) (c : D) : E →ₗ[D] D := (LinearMap.toSpanSingleton D D c) ∘ₗ g

/-- `(g·c) u = g u * c`. -/
@[simp] theorem rmul_apply (g : E →ₗ[D] D) (c : D) (u : E) : rmul g c u = g u * c := by
  simp [rmul, smul_eq_mul]

/-- If `g ≠ 0` and `g·c = 0`, then `c = 0`. -/
theorem rmul_zero {g : E →ₗ[D] D} (hg : g ≠ 0) {c : D} (h : rmul g c = 0) : c = 0 := by
  by_contra hc
  apply hg
  ext u
  have := LinearMap.congr_fun h u
  rw [rmul_apply, LinearMap.zero_apply, mul_eq_zero] at this
  rw [LinearMap.zero_apply]
  exact this.resolve_right hc

/-- A nonzero multiple `u` of `v` spans the same line as `v`. -/
theorem line_eq {u v : E} (hu : u ≠ 0) (h : u ∈ D ∙ v) : D ∙ u = D ∙ v := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
  have ha : a ≠ 0 := by rintro rfl; exact hu (zero_smul _ _)
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 a ha) v

/-- `-x` spans the same line as `x`. -/
theorem line_neg (x : E) : D ∙ (-x) = D ∙ x := by
  rw [← neg_one_smul D x]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (neg_ne_zero.2 one_ne_zero)) x

/-- If `w ∈ S` and `z ∉ S`, then every `t ∈ S` in `D·w ⊔ D·z` already lies in `D·w`: its
`z`-component must vanish. -/
theorem outside {S : Submodule D E} {w z t : E} (hw : w ∈ S) (hz : z ∉ S) (ht : t ∈ S)
    (h : t ∈ D ∙ w ⊔ D ∙ z) : t ∈ D ∙ w := by
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hp
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hq
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
  · exfalso
    apply hz
    -- `z = b⁻¹ • (t − a • w) ∈ S`
    have h1 : b • z ∈ S := by
      have := S.sub_mem ht (S.smul_mem a hw)
      rwa [add_sub_cancel_left] at this
    have := S.smul_mem b⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hb, one_smul] at this

namespace PointSystem

variable {α : Type w} [RelLattice α] [AC α] (G : PointSystem α D E)

/-! ### Functionals belonging to a vector -/

/-- `g` belongs to `x`: `g` vanishes on the hyperplane `pol (D·x)`. -/
def BelongsTo (x : E) (g : E →ₗ[D] D) : Prop := G.pol (D ∙ x) ≤ LinearMap.ker g

variable {G}

omit [AC α] in
/-- If `g` belongs to `x`, so does `g·c`. -/
theorem belongs_rmul {x : E} {g : E →ₗ[D] D} (h : G.BelongsTo x g) (c : D) :
    G.BelongsTo x (rmul g c) :=
  fun u hu ↦ by
    rw [LinearMap.mem_ker, rmul_apply, LinearMap.mem_ker.1 (h hu), zero_mul]

omit [AC α] in
/-- If `g` and `h` belong to `x`, so does `g + h`. -/
theorem belongs_add {x : E} {g h : E →ₗ[D] D} (hg : G.BelongsTo x g) (hh : G.BelongsTo x h) :
    G.BelongsTo x (g + h) := fun u hu ↦ by
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mem_ker.1 (hg hu),
    LinearMap.mem_ker.1 (hh hu), add_zero]

omit [AC α] in
/-- If `g` belongs to `x`, so does `-g`. -/
theorem belongs_neg {x : E} {g : E →ₗ[D] D} (hg : G.BelongsTo x g) :
    G.BelongsTo x (-g) := fun u hu ↦ by
  rw [LinearMap.mem_ker, LinearMap.neg_apply, LinearMap.mem_ker.1 (hg hu), neg_zero]

omit [AC α] in
/-- If `g` and `h` belong to `x`, so does `g - h`. -/
theorem belongs_sub {x : E} {g h : E →ₗ[D] D} (hg : G.BelongsTo x g) (hh : G.BelongsTo x h) :
    G.BelongsTo x (g - h) := by
  rw [sub_eq_add_neg]; exact belongs_add hg (belongs_neg hh)

variable (G)

/-- `pol ⊥ = ⊤`. -/
theorem pol_bot : G.pol ⊥ = ⊤ := by
  rw [← G.g_zero, G.pol_g, G.g_one]

omit [AC α] in
/-- `D·x ⊔ D·y` is closed: it equals `g u` for some lattice element `u`. -/
theorem two_g (hjoin : ∀ x d : α, IsLatAtom d → G.g (x ⋎ d) = G.g x ⊔ G.g d) (x y : E) :
    ∃ u : α, D ∙ x ⊔ D ∙ y = G.g u := by
  rcases eq_or_ne y 0 with rfl | hy
  · rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨𝟎, by rw [Submodule.span_zero_singleton, sup_bot_eq, G.g_zero]⟩
    · obtain ⟨c, _, ec⟩ := G.all x hx
      exact ⟨c, by rw [Submodule.span_zero_singleton, sup_bot_eq, ec]⟩
  · obtain ⟨d, hd, ed⟩ := G.all y hy
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨d, by rw [Submodule.span_zero_singleton, bot_sup_eq, ed]⟩
    · obtain ⟨c, _, ec⟩ := G.all x hx
      exact ⟨c ⋎ d, by rw [hjoin c d hd, ec, ed]⟩

/-- `pol (pol (D·x ⊔ D·y)) = D·x ⊔ D·y`. -/
theorem pol_pol_two (hjoin : ∀ x d : α, IsLatAtom d → G.g (x ⋎ d) = G.g x ⊔ G.g d) (x y : E) :
    G.pol (G.pol (D ∙ x ⊔ D ∙ y)) = D ∙ x ⊔ D ∙ y := by
  obtain ⟨u, hu⟩ := G.two_g hjoin x y
  rw [hu, G.pol_g, G.pol_g, R1]

/-- For every `x` (including `x = 0`) there is a functional with kernel `pol (D·x)`. -/
theorem functional_all (hjoin : ∀ x d : α, IsLatAtom d → G.g (x ⋎ d) = G.g x ⊔ G.g d) (x : E) :
    ∃ f : E →ₗ[D] D, LinearMap.ker f = G.pol (D ∙ x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by rw [LinearMap.ker_zero, Submodule.span_zero_singleton, G.pol_bot]⟩
  · obtain ⟨f, hf, _⟩ := G.functional hjoin hx
    exact ⟨f, hf⟩

/-- For `x ≠ 0` some nonzero functional belongs to `x`. -/
theorem belongs_exists (hjoin : ∀ x d : α, IsLatAtom d → G.g (x ⋎ d) = G.g x ⊔ G.g d) {x : E}
    (hx : x ≠ 0) : ∃ g, G.BelongsTo x g ∧ g ≠ 0 := by
  obtain ⟨f, hf, v, hv⟩ := G.functional hjoin hx
  refine ⟨f, hf.ge, fun h ↦ ?_⟩
  rw [h, LinearMap.zero_apply] at hv
  exact zero_ne_one hv

/-- If `g ≠ 0` belongs to `x ≠ 0`, then `ker g = pol (D·x)`: a hyperplane is maximal, so a
`v ∈ ker g` outside `pol (D·x)` would give `ker g = ⊤`. -/
theorem belongs_ker (hjoin : ∀ x d : α, IsLatAtom d → G.g (x ⋎ d) = G.g x ⊔ G.g d) {x : E}
    (hx : x ≠ 0) {g : E →ₗ[D] D} (hg : G.BelongsTo x g) (hg0 : g ≠ 0) :
    LinearMap.ker g = G.pol (D ∙ x) := by
  have hM := G.pol_span_isHyperplane hjoin hx
  refine le_antisymm (fun v hv ↦ ?_) hg
  by_contra hvM
  apply hg0
  ext u
  have hu : u ∈ G.pol (D ∙ x) ⊔ D ∙ v := by rw [hM.2 v hvM]; trivial
  have hle : G.pol (D ∙ x) ⊔ D ∙ v ≤ LinearMap.ker g :=
    sup_le hg ((Submodule.span_singleton_le_iff_mem _ _).2 hv)
  rw [LinearMap.zero_apply]
  exact LinearMap.mem_ker.1 (hle hu)

/-- If `g ≠ 0` belongs to `x ≠ 0`, every `h` belonging to `x` is a multiple `g·c`. -/
theorem belongs_multiple (hjoin : ∀ x d : α, IsLatAtom d → G.g (x ⋎ d) = G.g x ⊔ G.g d) {x : E}
    (hx : x ≠ 0) {g h : E →ₗ[D] D} (hg : G.BelongsTo x g) (hg0 : g ≠ 0) (hh : G.BelongsTo x h) :
    ∃ c, h = rmul g c := by
  obtain ⟨c, hc⟩ := ker_le g h (by rw [G.belongs_ker hjoin hx hg hg0]; exact hh)
  exact ⟨c, LinearMap.ext fun u ↦ by rw [hc, rmul_apply]⟩

/-- Two distinct points have only the functional `0` in common: otherwise
`pol (D·x) = pol (D·y)`, hence `D·x = D·y`. -/
theorem belongs_two (hjoin : ∀ x d : α, IsLatAtom d → G.g (x ⋎ d) = G.g x ⊔ G.g d) {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : D ∙ x ≠ D ∙ y) {g : E →ₗ[D] D}
    (h1 : G.BelongsTo x g) (h2 : G.BelongsTo y g) : g = 0 := by
  by_contra hg
  have e := (G.belongs_ker hjoin hx h1 hg).symm.trans (G.belongs_ker hjoin hy h2 hg)
  have e2 := congrArg G.pol e
  rw [G.pol_pol_span hx, G.pol_pol_span hy] at e2
  exact hxy e2

/-- If `z ≠ 0` is not on the line `D·x ⊔ D·y`, `g₁` belongs to `x`, `g₂` to `y` and
`g₁ + g₂` to `z`, then `g₁ + g₂ = 0`. Otherwise `pol (D·x ⊔ D·y) ≤ pol (D·z)`, and applying
`pol` once more puts `z` on the line. -/
theorem belongs_three (hjoin : ∀ x d : α, IsLatAtom d → G.g (x ⋎ d) = G.g x ⊔ G.g d) {x y z : E}
    (hz : z ≠ 0) (hzxy : z ∉ D ∙ x ⊔ D ∙ y) {g₁ g₂ : E →ₗ[D] D}
    (h1 : G.BelongsTo x g₁) (h2 : G.BelongsTo y g₂) (h : G.BelongsTo z (g₁ + g₂)) :
    g₁ + g₂ = 0 := by
  by_contra hg
  have hk := G.belongs_ker hjoin hz h hg
  have hle : G.pol (D ∙ x ⊔ D ∙ y) ≤ G.pol (D ∙ z) := by
    rw [G.pol_sup, ← hk]
    intro u ⟨hux, huy⟩
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mem_ker.1 (h1 hux),
      LinearMap.mem_ker.1 (h2 huy), add_zero]
  have h3 := G.pol_anti hle
  rw [G.pol_pol_span hz, G.pol_pol_two hjoin] at h3
  exact hzxy (h3 (Submodule.mem_span_singleton_self z))

/-- If `z ∈ D·x ⊔ D·y` and `h` belongs to `z`, then `h = g₁ + g₂` with `g₁` belonging to `x`
and `g₂` to `y` (`ker_two`). -/
theorem belongs_split (hjoin : ∀ x d : α, IsLatAtom d → G.g (x ⋎ d) = G.g x ⊔ G.g d) {x y z : E}
    (hz : z ∈ D ∙ x ⊔ D ∙ y) {h : E →ₗ[D] D} (hh : G.BelongsTo z h) :
    ∃ g₁ g₂, G.BelongsTo x g₁ ∧ G.BelongsTo y g₂ ∧ h = g₁ + g₂ := by
  obtain ⟨fx, hfx⟩ := G.functional_all hjoin x
  obtain ⟨fy, hfy⟩ := G.functional_all hjoin y
  obtain ⟨a, b, hab⟩ := ker_two fx fy h (by
    rw [hfx, hfy, ← G.pol_sup]
    exact le_trans (G.pol_anti ((Submodule.span_singleton_le_iff_mem _ _).2 hz)) hh)
  refine ⟨rmul fx a, rmul fy b, belongs_rmul (by rw [BelongsTo, ← hfx]) a,
    belongs_rmul (by rw [BelongsTo, ← hfy]) b, LinearMap.ext fun u ↦ ?_⟩
  rw [hab, LinearMap.add_apply, rmul_apply, rmul_apply]

/-! ### The gauge -/

/-- A gauge: the data for the choice of `F`. Besides `hjoin` (a join with an atom is a sum)
and dimension ≥ 3, a fixed vector `e ≠ 0` with a nonzero functional `f_e` belonging to it. -/
structure Gauge where
  /-- A join with an atom is a sum. -/
  hjoin : ∀ x d : α, IsLatAtom d → G.g (x ⋎ d) = G.g x ⊔ G.g d
  /-- Dimension ≥ 3: two vectors never span the whole space. -/
  dim : ∀ u v : E, D ∙ u ⊔ D ∙ v ≠ ⊤
  /-- The gauge vector. -/
  e : E
  /-- The functional at `e`. -/
  fe : E →ₗ[D] D
  /-- `e ≠ 0`. -/
  he : e ≠ 0
  /-- `f_e ≠ 0`. -/
  hfe : fe ≠ 0
  /-- `f_e` belongs to `e`. -/
  belongs : G.BelongsTo e fe

namespace Gauge

variable {G} (I : G.Gauge)

/-! #### Vectors outside `D·e` -/

omit [AC α] in
/-- A vector outside `D·e` is nonzero. -/
theorem ne_zero {x : E} (hx : x ∉ D ∙ I.e) : x ≠ 0 := by
  rintro rfl; exact hx (Submodule.zero_mem _)

omit [AC α] in
/-- `x + e ≠ 0` for `x ∉ D·e`. -/
theorem sum_ne_zero {x : E} (hx : x ∉ D ∙ I.e) : x + I.e ≠ 0 := by
  intro h
  apply hx
  rw [add_eq_zero_iff_eq_neg.1 h]
  exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)

omit [AC α] in
/-- `x + e ∉ D·e` for `x ∉ D·e`. -/
theorem sum_outside {x : E} (hx : x ∉ D ∙ I.e) : x + I.e ∉ D ∙ I.e := by
  intro h
  apply hx
  have := Submodule.sub_mem _ h (Submodule.mem_span_singleton_self I.e)
  rwa [add_sub_cancel_right] at this

omit [AC α] in
/-- `D·x ≠ D·(x + e)`: otherwise `e = (x + e) − x ∈ D·x`, so `x ∈ D·e`. -/
theorem line_x_sum {x : E} (hx : x ∉ D ∙ I.e) : D ∙ x ≠ D ∙ (x + I.e) := by
  intro h
  apply hx
  have h1 : x + I.e ∈ D ∙ x := by rw [h]; exact Submodule.mem_span_singleton_self _
  have h2 : I.e ∈ D ∙ x := by
    have := Submodule.sub_mem _ h1 (Submodule.mem_span_singleton_self x)
    rwa [add_sub_cancel_left] at this
  rw [line_eq I.he h2]
  exact Submodule.mem_span_singleton_self _

omit [AC α] in
/-- `D·e ≠ D·(x + e)`: otherwise `x + e`, hence `x`, lies in `D·e`. -/
theorem line_e_sum {x : E} (hx : x ∉ D ∙ I.e) : D ∙ I.e ≠ D ∙ (x + I.e) := by
  intro h
  apply I.sum_outside hx
  rw [h]
  exact Submodule.mem_span_singleton_self _

/-! #### The choice of `F x` -/

/-- Existence: for `x ∉ D·e` some `g` belongs to `x` with `g + f_e` belonging to `x + e`.
Split a nonzero `h` at `x + e` as `g₁ + f_e·c` along the line through `x` and `e`; then
`c ≠ 0`, and `g = g₁·c⁻¹` works. -/
theorem ex {x : E} (hx : x ∉ D ∙ I.e) :
    ∃ g, G.BelongsTo x g ∧ G.BelongsTo (x + I.e) (g + I.fe) := by
  obtain ⟨h, hh, hh0⟩ := G.belongs_exists I.hjoin (I.sum_ne_zero hx)
  have hm : x + I.e ∈ D ∙ x ⊔ D ∙ I.e :=
    Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
      (Submodule.mem_span_singleton_self _)
  obtain ⟨g₁, g₂, hg₁, hg₂, e⟩ := G.belongs_split I.hjoin hm hh
  obtain ⟨c, rfl⟩ := G.belongs_multiple I.hjoin I.he I.belongs I.hfe hg₂
  have hc : c ≠ 0 := by
    rintro rfl
    apply hh0
    have e' : h = g₁ := by
      rw [e]; ext u; rw [LinearMap.add_apply, rmul_apply, mul_zero, add_zero]
    rw [e'] at hh ⊢
    exact G.belongs_two I.hjoin (I.ne_zero hx) (I.sum_ne_zero hx) (I.line_x_sum hx) hg₁ hh
  refine ⟨rmul g₁ c⁻¹, belongs_rmul hg₁ _, ?_⟩
  have e2 : rmul g₁ c⁻¹ + I.fe = rmul h c⁻¹ := by
    rw [e]; ext u
    simp only [LinearMap.add_apply, rmul_apply, add_mul, mul_assoc, mul_inv_cancel₀ hc, mul_one]
  rw [e2]
  exact belongs_rmul hh _

open Classical in
/-- The choice `F x`: for `x ∉ D·e` the functional from `ex`, and `0` on `D·e` (extended to
all of `E` by `Ft` in `Holland/Semilinear`). -/
noncomputable def F (x : E) : E →ₗ[D] D :=
  if h : x ∈ D ∙ I.e then 0 else Classical.choose (I.ex h)

/-- `F x` belongs to `x` and `F x + f_e` to `x + e`. -/
theorem F_spec {x : E} (hx : x ∉ D ∙ I.e) :
    G.BelongsTo x (I.F x) ∧ G.BelongsTo (x + I.e) (I.F x + I.fe) := by
  simp only [F, hx, ↓reduceDIte]
  exact Classical.choose_spec (I.ex hx)

/-- `F x` belongs to `x`. -/
theorem F_belongs {x : E} (hx : x ∉ D ∙ I.e) : G.BelongsTo x (I.F x) := (I.F_spec hx).1

/-- `F x + f_e` belongs to `x + e`. -/
theorem F_belongs_sum {x : E} (hx : x ∉ D ∙ I.e) : G.BelongsTo (x + I.e) (I.F x + I.fe) :=
  (I.F_spec hx).2

/-- `F x` is unique: two choices differ by a functional belonging to both `x` and `x + e`,
hence by `0`. -/
theorem F_unique {x : E} (hx : x ∉ D ∙ I.e) {g : E →ₗ[D] D} (h1 : G.BelongsTo x g)
    (h2 : G.BelongsTo (x + I.e) (g + I.fe)) : I.F x = g := by
  have hd : g - I.F x = 0 := by
    apply G.belongs_two I.hjoin (I.ne_zero hx) (I.sum_ne_zero hx) (I.line_x_sum hx)
      (belongs_sub h1 (I.F_belongs hx))
    have := belongs_sub h2 (I.F_belongs_sum hx)
    rwa [add_sub_add_right_eq_sub] at this
  exact (sub_eq_zero.1 hd).symm

/-- `F x ≠ 0`: otherwise `f_e` belongs to both `e` and `x + e`. -/
theorem F_ne {x : E} (hx : x ∉ D ∙ I.e) : I.F x ≠ 0 := by
  intro h
  have h2 := I.F_belongs_sum hx
  rw [h, zero_add] at h2
  exact I.hfe (G.belongs_two I.hjoin I.he (I.sum_ne_zero hx) (I.line_e_sum hx) I.belongs h2)

/-- `F x + f_e ≠ 0`: otherwise `f_e = −F x` belongs to both `x` and `e`. -/
theorem F_sum_ne {x : E} (hx : x ∉ D ∙ I.e) : I.F x + I.fe ≠ 0 := by
  intro h
  have h1 : I.fe = -I.F x := eq_neg_of_add_eq_zero_right h
  have hxe : D ∙ x ≠ D ∙ I.e := fun h' ↦
    hx (by rw [← h']; exact Submodule.mem_span_singleton_self _)
  apply I.hfe
  apply G.belongs_two I.hjoin (I.ne_zero hx) I.he hxe _ I.belongs
  rw [h1]
  exact belongs_neg (I.F_belongs hx)

/-! #### Addition: the independent case -/

/-- Addition for independent `x`, `y`, `e`, in two rounds.
1. A nonzero `φ` at `x + y + e` splits along the line through `x + e` and `y`, and along the
   line through `y + e` and `x`; comparing coefficients shows that `F x + F y + f_e` belongs
   to `x + y + e`.
2. A nonzero `ψ` at `x + y` splits along `x, y` and along `x + y + e, e`; comparing shows
   that `F x + F y` belongs to `x + y`.
Then `F (x + y) = F x + F y` by `F_unique`. -/
theorem F_add_indep {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : D ∙ x ≠ D ∙ y)
    (hexy : I.e ∉ D ∙ x ⊔ D ∙ y) : I.F (x + y) = I.F x + I.F y := by
  have hj := I.hjoin
  have hxe : x ∉ D ∙ I.e := fun h ↦ hexy (Submodule.mem_sup_left (by
    rw [line_eq hx h]; exact Submodule.mem_span_singleton_self _))
  have hye : y ∉ D ∙ I.e := fun h ↦ hexy (Submodule.mem_sup_right (by
    rw [line_eq hy h]; exact Submodule.mem_span_singleton_self _))
  have hsxy : x + y ∈ D ∙ x ⊔ D ∙ y :=
    Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
      (Submodule.mem_span_singleton_self _)
  have hs0 : x + y ≠ 0 := by
    intro h
    apply hxy
    rw [eq_neg_of_add_eq_zero_right h, line_neg]
  have hse : x + y ∉ D ∙ I.e := fun h ↦ hexy
    ((Submodule.span_singleton_le_iff_mem _ _).2 hsxy (by
      rw [line_eq hs0 h]; exact Submodule.mem_span_singleton_self _))
  have hsum0 : x + y + I.e ≠ 0 := by
    intro h
    apply hexy
    rw [eq_neg_of_add_eq_zero_right h]
    exact Submodule.neg_mem _ hsxy
  -- functionals at `x`, `y`, `e` are independent
  have indep3 : ∀ a b c : D, rmul (I.F x) a + rmul (I.F y) b + rmul I.fe c = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c h
    have h1 : rmul (I.F x) a + rmul (I.F y) b = 0 := by
      apply G.belongs_three hj I.he hexy (belongs_rmul (I.F_belongs hxe) a)
        (belongs_rmul (I.F_belongs hye) b)
      have e : rmul (I.F x) a + rmul (I.F y) b = rmul I.fe (-c) := by
        ext u
        have := LinearMap.congr_fun h u
        simp only [LinearMap.add_apply, rmul_apply, LinearMap.zero_apply] at this ⊢
        rw [mul_neg, eq_neg_iff_add_eq_zero]
        exact this
      rw [e]
      exact belongs_rmul I.belongs _
    rw [h1, zero_add] at h
    have hc := rmul_zero I.hfe h
    have h2 : rmul (I.F x) a = 0 := by
      apply G.belongs_two hj hx hy hxy (belongs_rmul (I.F_belongs hxe) a)
      have e : rmul (I.F x) a = rmul (I.F y) (-b) := by
        ext u
        have := LinearMap.congr_fun h1 u
        simp only [LinearMap.add_apply, rmul_apply, LinearMap.zero_apply] at this ⊢
        rw [mul_neg, eq_neg_iff_add_eq_zero]
        exact this
      rw [e]
      exact belongs_rmul (I.F_belongs hye) _
    have ha := rmul_zero (I.F_ne hxe) h2
    rw [h2, zero_add] at h1
    exact ⟨ha, rmul_zero (I.F_ne hye) h1, hc⟩
  -- round 1: `F x + F y + f_e` belongs to `x + y + e`
  obtain ⟨φ, hφ, hφ0⟩ := G.belongs_exists hj hsum0
  have m1 : x + y + I.e ∈ D ∙ (x + I.e) ⊔ D ∙ y := by
    rw [show x + y + I.e = (x + I.e) + y by abel]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
      (Submodule.mem_span_singleton_self _)
  have m2 : x + y + I.e ∈ D ∙ (y + I.e) ⊔ D ∙ x := by
    rw [show x + y + I.e = (y + I.e) + x by abel]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
      (Submodule.mem_span_singleton_self _)
  obtain ⟨g₁, g₂, hg₁, hg₂, e1⟩ := G.belongs_split hj m1 hφ
  obtain ⟨g₃, g₄, hg₃, hg₄, e2⟩ := G.belongs_split hj m2 hφ
  obtain ⟨al, rfl⟩ :=
    G.belongs_multiple hj (I.sum_ne_zero hxe) (I.F_belongs_sum hxe) (I.F_sum_ne hxe) hg₁
  obtain ⟨be, rfl⟩ := G.belongs_multiple hj hy (I.F_belongs hye) (I.F_ne hye) hg₂
  obtain ⟨ga, rfl⟩ :=
    G.belongs_multiple hj (I.sum_ne_zero hye) (I.F_belongs_sum hye) (I.F_sum_ne hye) hg₃
  obtain ⟨de, rfl⟩ := G.belongs_multiple hj hx (I.F_belongs hxe) (I.F_ne hxe) hg₄
  obtain ⟨h1, h2, h3⟩ := indep3 (al - de) (be - ga) (al - ga) (by
    have h12 := e1.symm.trans e2
    ext u
    have := LinearMap.congr_fun h12 u
    simp only [LinearMap.add_apply, rmul_apply, LinearMap.zero_apply] at this ⊢
    rw [← sub_eq_zero] at this
    rw [← this]
    noncomm_ring)
  rw [sub_eq_zero] at h1 h2 h3
  -- so `φ = (F x + F y + f_e)·al` with `al ≠ 0`
  have eφ : φ = rmul (I.F x + I.F y + I.fe) al := by
    rw [e1, h2, ← h3]
    ext u
    simp only [LinearMap.add_apply, rmul_apply]
    noncomm_ring
  have hal : al ≠ 0 := by
    rintro rfl
    apply hφ0
    rw [eφ]; ext u; rw [rmul_apply, mul_zero, LinearMap.zero_apply]
  have hr1 : G.BelongsTo (x + y + I.e) (I.F x + I.F y + I.fe) := by
    have e : I.F x + I.F y + I.fe = rmul φ al⁻¹ := by
      rw [eφ]; ext u; rw [rmul_apply, rmul_apply, mul_inv_cancel_right₀ hal]
    rw [e]
    exact belongs_rmul hφ _
  have hr1ne : I.F x + I.F y + I.fe ≠ 0 := by
    intro h
    have := indep3 1 1 1 (by rw [← h]; ext u; simp)
    exact one_ne_zero this.1
  -- round 2: `F x + F y` belongs to `x + y`
  obtain ⟨ψ, hψ, hψ0⟩ := G.belongs_exists hj hs0
  have m3 : x + y ∈ D ∙ (x + y + I.e) ⊔ D ∙ I.e := by
    have e : (x + y + I.e) + -I.e = x + y := by abel
    have h := Submodule.add_mem_sup (Submodule.mem_span_singleton_self (R := D) (x + y + I.e))
      (Submodule.neg_mem _ (Submodule.mem_span_singleton_self (R := D) I.e))
    rwa [e] at h
  obtain ⟨k₁, k₂, hk₁, hk₂, e3⟩ := G.belongs_split hj hsxy hψ
  obtain ⟨k₃, k₄, hk₃, hk₄, e4⟩ := G.belongs_split hj m3 hψ
  obtain ⟨a, rfl⟩ := G.belongs_multiple hj hx (I.F_belongs hxe) (I.F_ne hxe) hk₁
  obtain ⟨b, rfl⟩ := G.belongs_multiple hj hy (I.F_belongs hye) (I.F_ne hye) hk₂
  obtain ⟨mu, rfl⟩ := G.belongs_multiple hj hsum0 hr1 hr1ne hk₃
  obtain ⟨nu, rfl⟩ := G.belongs_multiple hj I.he I.belongs I.hfe hk₄
  obtain ⟨h4, h5, _⟩ := indep3 (a - mu) (b - mu) (-(mu + nu)) (by
    have h34 := e3.symm.trans e4
    ext u
    have := LinearMap.congr_fun h34 u
    simp only [LinearMap.add_apply, rmul_apply, LinearMap.zero_apply] at this ⊢
    rw [← sub_eq_zero] at this
    rw [← this]
    noncomm_ring)
  rw [sub_eq_zero] at h4 h5
  have eψ : ψ = rmul (I.F x + I.F y) mu := by
    rw [e3, h4, h5]
    ext u
    simp only [LinearMap.add_apply, rmul_apply, add_mul]
  have hmu : mu ≠ 0 := by
    rintro rfl
    apply hψ0
    rw [eψ]; ext u; rw [rmul_apply, mul_zero, LinearMap.zero_apply]
  have hr2 : G.BelongsTo (x + y) (I.F x + I.F y) := by
    have e : I.F x + I.F y = rmul ψ mu⁻¹ := by
      rw [eψ]; ext u; rw [rmul_apply, rmul_apply, mul_inv_cancel_right₀ hmu]
    rw [e]
    exact belongs_rmul hψ _
  exact I.F_unique hse hr2 hr1

/-! #### Addition: the general case -/

omit [AC α] in
/-- If `x`, `y`, `e` are dependent, some `z` lies outside `D·x ⊔ D·y ⊔ D·e`: they lie in a
plane `D·u ⊔ D·v`, which is not everything (dimension ≥ 3). -/
theorem outside_exists {x y : E} (h : ¬ (D ∙ x ≠ D ∙ y ∧ I.e ∉ D ∙ x ⊔ D ∙ y)) :
    ∃ z, z ∉ D ∙ x ⊔ D ∙ y ⊔ D ∙ I.e := by
  obtain ⟨u, v, huv⟩ : ∃ u v : E, D ∙ x ⊔ D ∙ y ⊔ D ∙ I.e ≤ D ∙ u ⊔ D ∙ v := by
    by_cases hxy : D ∙ x = D ∙ y
    · exact ⟨y, I.e, by rw [hxy, sup_idem]⟩
    · have he : I.e ∈ D ∙ x ⊔ D ∙ y := by tauto
      exact ⟨x, y, sup_le le_rfl ((Submodule.span_singleton_le_iff_mem _ _).2 he)⟩
  by_contra hz
  push Not at hz
  exact I.dim u v (eq_top_iff.2 fun w _ ↦ huv (hz w))

omit [AC α] in
/-- If `y, e ∈ S`, `y ∉ D·e` and `z ∉ S`, then `y`, `z`, `e` are independent. -/
theorem indep_outside {S : Submodule D E} {y z : E} (hyS : y ∈ S) (heS : I.e ∈ S)
    (hye : y ∉ D ∙ I.e) (hzS : z ∉ S) :
    y ≠ 0 ∧ z ≠ 0 ∧ D ∙ y ≠ D ∙ z ∧ I.e ∉ D ∙ y ⊔ D ∙ z := by
  refine ⟨I.ne_zero hye, fun h ↦ hzS (h ▸ S.zero_mem), fun h ↦ hzS ?_, fun h ↦ hye ?_⟩
  · have : z ∈ D ∙ y := by rw [h]; exact Submodule.mem_span_singleton_self _
    exact (Submodule.span_singleton_le_iff_mem _ _).2 hyS this
  · have := outside hyS hzS heS h
    rw [line_eq I.he this]
    exact Submodule.mem_span_singleton_self _

/-- Additivity: for `x`, `y`, `x + y ∉ D·e`, `F (x + y) = F x + F y`. For independent
`x, y, e` this is `F_add_indep`. Otherwise choose `z` outside the span `S` of `x, y, e`; the
pairs `(y, z)`, `(x + y, z)`, `(x, y + z)` are independent together with `e`, and
`F (x + y) + F z = F (x + y + z) = F x + F (y + z) = F x + F y + F z`. -/
theorem F_add {x y : E} (hx : x ∉ D ∙ I.e) (hy : y ∉ D ∙ I.e) (hs : x + y ∉ D ∙ I.e) :
    I.F (x + y) = I.F x + I.F y := by
  by_cases hon : D ∙ x ≠ D ∙ y ∧ I.e ∉ D ∙ x ⊔ D ∙ y
  · exact I.F_add_indep (I.ne_zero hx) (I.ne_zero hy) hon.1 hon.2
  obtain ⟨z, hz⟩ := I.outside_exists hon
  set S := D ∙ x ⊔ D ∙ y ⊔ D ∙ I.e
  have hxS : x ∈ S := Submodule.mem_sup_left (Submodule.mem_sup_left
    (Submodule.mem_span_singleton_self _))
  have hyS : y ∈ S := Submodule.mem_sup_left (Submodule.mem_sup_right
    (Submodule.mem_span_singleton_self _))
  have heS : I.e ∈ S := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hsS : x + y ∈ S := S.add_mem hxS hyS
  -- `y + z ∉ S`
  have hyzS : y + z ∉ S := fun h ↦ hz (by
    have := S.sub_mem h hyS; rwa [add_sub_cancel_left] at this)
  -- the independent case, three times
  obtain ⟨a1, a2, a3, a4⟩ := I.indep_outside hyS heS hy hz
  have e1 : I.F (y + z) = I.F y + I.F z := I.F_add_indep a1 a2 a3 a4
  obtain ⟨b1, b2, b3, b4⟩ := I.indep_outside hsS heS hs hz
  have e2 : I.F (x + y + z) = I.F (x + y) + I.F z := I.F_add_indep b1 b2 b3 b4
  obtain ⟨c1, c2, c3, c4⟩ := I.indep_outside hxS heS hx hyzS
  have e3 : I.F (x + (y + z)) = I.F x + I.F (y + z) := I.F_add_indep c1 c2 c3 c4
  rw [← add_assoc, e2, e1, ← add_assoc] at e3
  exact add_right_cancel e3

end Gauge

end PointSystem

end HForm

end KreinLattice
