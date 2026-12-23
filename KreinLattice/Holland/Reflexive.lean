import KreinLattice.Holland.Semilinear

/-!
# Holland 3.6: `θ` is an anti-automorphism, and the reflexive form `B₀`

**`θ` is surjective** (`θ_surj`), hence an anti-automorphism of `D`. For `c : D` consider
`h = Ft e · c − Ft y₀`.
1. `ker h = C ⊔ D·v` with `C = pol (D·e ⊔ D·y₀)` and a suitable `v`; so `ker h = g k` for a
   lattice element `k`: the kernel is closed.
2. Some atom `a` lies below `k′`, so `ker h ⊆ pol (D·w)` with `D·w = g a`, and `Ft w = h·μ`.
3. `w = a₁ • e + b₁ • y₀` lies in the plane of `e` and `y₀`, so
   `Ft w = Ft e · θ a₁ + Ft y₀ · θ b₁`; comparing with `h·μ` gives `θ a₁ = c μ` and
   `θ b₁ = −μ`, hence `c = θ (b₁⁻¹ * −a₁)`.

**The form `B₀ z x := Ft x z`** is linear in `z`, additive in `x`, and
`B₀ z (a • x) = B₀ z x · θ a`. Moreover `B₀ z x = 0` iff `z ∈ pol (D·x)` (`B₀_eq_zero_iff`),
and this orthogonality is symmetric (`B₀_symm_zero`): `B₀` is a *reflexive* form. A point not
contained in its polar gives `B₀ w w ≠ 0` (`B₀_anisotropic`).
-/

namespace KreinLattice

open RelLattice

universe w

namespace HForm

variable {D E : Type*} [DivisionRing D] [AddCommGroup E] [Module D E]

namespace PointSystem

variable {α : Type w} [RelLattice α] [AC α] {G : PointSystem α D E}

omit [AC α] in
variable (G) in
/-- Every atom is a point: `D·y = g a` for some `y ≠ 0`. -/
theorem atom_vector {a : α} (ha : IsLatAtom a) : ∃ y : E, y ≠ 0 ∧ D ∙ y = G.g a := by
  have hne : G.g a ≠ ⊥ := by
    intro h0
    rw [← G.g_zero] at h0
    exact ha.1 (rle_antisymm _ _ ((G.rle_iff _ _).2 h0.le) (zero_rle a))
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨c, hc, e⟩ := G.all y hy0
  have hca : c = a := atom_le_atom ha hc ((G.rle_iff c a).2 (by
    rw [e, Submodule.span_singleton_le_iff_mem]; exact hy))
  exact ⟨y, hy0, by rw [← e, hca]⟩

namespace Gauge

variable (I : G.Gauge)

/-! ### `θ` is an anti-automorphism -/

/-- `θ 0 = 0`. -/
theorem θ_zero : I.θ 0 = 0 := by
  simpa using I.θ_add 0 0

/-- `θ (-a) = -θ a`. -/
theorem θ_neg (a : D) : I.θ (-a) = -I.θ a := by
  have h := I.θ_add a (-a)
  rw [add_neg_cancel, I.θ_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- `θ b⁻¹ = (θ b)⁻¹`, since `θ b⁻¹ * θ b = θ (b * b⁻¹) = 1`. -/
theorem θ_inv {b : D} (hb : b ≠ 0) : I.θ b⁻¹ = (I.θ b)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← I.θ_mul, mul_inv_cancel₀ hb, I.θ_one]

/-- `θ` is surjective; see the module docstring for the three steps of the proof. -/
theorem θ_surj (c : D) : ∃ a, I.θ a = c := by
  have hj := I.hjoin
  have he0 := I.he
  have hy := I.y₀_outside
  have hy0 : I.y₀ ≠ 0 := I.ne_zero hy
  have hey : D ∙ I.e ≠ D ∙ I.y₀ := fun h ↦ hy (by
    rw [h]; exact Submodule.mem_span_singleton_self _)
  -- `p` with `Ft y₀ p = 0`, `Ft e p = 1`, and `q` the other way round
  have hp : ∃ p, I.Ft I.y₀ p = 0 ∧ I.Ft I.e p = 1 := by
    have hnle : ¬ G.pol (D ∙ I.y₀) ≤ G.pol (D ∙ I.e) := by
      intro h
      have h2 := G.pol_anti h
      rw [G.pol_pol_span he0, G.pol_pol_span hy0] at h2
      exact hey (line_eq he0 (h2 (Submodule.mem_span_singleton_self _)))
    obtain ⟨p, hp1, hp2⟩ := not_le_iff_exists_mem_notMem.1 hnle
    rw [← I.Ft_ker hy0] at hp1
    rw [← I.Ft_ker he0, LinearMap.mem_ker] at hp2
    refine ⟨(I.Ft I.e p)⁻¹ • p, ?_, ?_⟩
    · rw [map_smul, LinearMap.mem_ker.1 hp1, smul_zero]
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hp2]
  have hq : ∃ q, I.Ft I.e q = 0 ∧ I.Ft I.y₀ q = 1 := by
    have hnle : ¬ G.pol (D ∙ I.e) ≤ G.pol (D ∙ I.y₀) := by
      intro h
      have h2 := G.pol_anti h
      rw [G.pol_pol_span he0, G.pol_pol_span hy0] at h2
      exact hey (line_eq hy0 (h2 (Submodule.mem_span_singleton_self _))).symm
    obtain ⟨q, hq1, hq2⟩ := not_le_iff_exists_mem_notMem.1 hnle
    rw [← I.Ft_ker he0] at hq1
    rw [← I.Ft_ker hy0, LinearMap.mem_ker] at hq2
    refine ⟨(I.Ft I.y₀ q)⁻¹ • q, ?_, ?_⟩
    · rw [map_smul, LinearMap.mem_ker.1 hq1, smul_zero]
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hq2]
  obtain ⟨p, hp1, hp2⟩ := hp
  obtain ⟨q, hq1, hq2⟩ := hq
  -- the functional `h = Ft e · c − Ft y₀`
  let h : E →ₗ[D] D := rmul (I.Ft I.e) c - I.Ft I.y₀
  have hh : ∀ u, h u = I.Ft I.e u * c - I.Ft I.y₀ u := fun u ↦ by simp [h]
  -- `v = p + c • q ∈ ker h`, with `Ft e v = 1`
  let v := p + c • q
  have hv1 : I.Ft I.e v = 1 := by simp [v, hp2, hq1]
  have hvy : I.Ft I.y₀ v = c := by simp [v, hp1, hq2]
  have hv : h v = 0 := by rw [hh, hv1, hvy, one_mul, sub_self]
  have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  -- step 1: `ker h = C ⊔ D·v` with `C = pol (D·e ⊔ D·y₀)`
  have hC : G.pol (D ∙ I.e ⊔ D ∙ I.y₀) =
      LinearMap.ker (I.Ft I.e) ⊓ LinearMap.ker (I.Ft I.y₀) := by
    rw [G.pol_sup, I.Ft_ker he0, I.Ft_ker hy0]
  have hK : LinearMap.ker h = G.pol (D ∙ I.e ⊔ D ∙ I.y₀) ⊔ D ∙ v := by
    apply le_antisymm
    · intro u hu
      rw [LinearMap.mem_ker, hh] at hu
      have hu' : u - I.Ft I.e u • v ∈ G.pol (D ∙ I.e ⊔ D ∙ I.y₀) := by
        rw [hC]
        refine Submodule.mem_inf.2 ⟨?_, ?_⟩
        · rw [LinearMap.mem_ker, map_sub, map_smul, hv1, smul_eq_mul, mul_one, sub_self]
        · rw [LinearMap.mem_ker, map_sub, map_smul, hvy, smul_eq_mul,
            ← sub_eq_zero.1 hu, sub_self]
      have := Submodule.add_mem_sup hu'
        (Submodule.smul_mem _ (I.Ft I.e u) (Submodule.mem_span_singleton_self v))
      rwa [sub_add_cancel] at this
    · apply sup_le
      · rw [hC]
        rintro u ⟨h1, h2⟩
        rw [LinearMap.mem_ker, hh, LinearMap.mem_ker.1 h1, LinearMap.mem_ker.1 h2, zero_mul,
          sub_zero]
      · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        exact hv
  -- `ker h` is closed: `ker h = g k`
  obtain ⟨u₀, hu₀⟩ := G.two_g hj I.e I.y₀
  obtain ⟨d, hd, ed⟩ := G.all v hv0
  have hKg : LinearMap.ker h = G.g (u₀′ ⋎ d) := by
    rw [hK, hu₀, G.pol_g, hj _ _ hd, ed]
  -- `k ≠ 𝟎′`, since `q ∉ ker h`
  have hk : u₀′ ⋎ d ≠ 𝟎′ := by
    intro hk1
    have hqK : q ∈ LinearMap.ker h := by rw [hKg, hk1, G.g_one]; trivial
    rw [LinearMap.mem_ker, hh, hq1, hq2] at hqK
    simp at hqK
  have hk' : (u₀′ ⋎ d)′ ≠ 𝟎 := fun h0 ↦ hk (by rw [← R1 (u₀′ ⋎ d), h0])
  -- step 2: an atom `a ≼ k′`; `ker h ≤ pol (D·w) = ker (Ft w)`
  obtain ⟨a, ha, hak⟩ := atom_le hk'
  have hka : u₀′ ⋎ d ≼ a′ := by
    have := R2 _ _ hak
    rwa [R1] at this
  obtain ⟨w, hw0, ew⟩ := G.atom_vector ha
  have hKw : LinearMap.ker h ≤ LinearMap.ker (I.Ft w) := by
    rw [I.Ft_ker hw0, ew, G.pol_g, hKg]
    exact G.g_mono hka
  obtain ⟨μ, hμ⟩ := ker_le h (I.Ft w) hKw
  -- step 3: `w` lies in the plane of `e` and `y₀`
  have hwey : w ∈ D ∙ I.e ⊔ D ∙ I.y₀ := by
    have h1 : G.pol (D ∙ I.e ⊔ D ∙ I.y₀) ≤ G.pol (D ∙ w) := by
      rw [← I.Ft_ker hw0]
      exact le_trans (le_trans le_sup_left hK.ge) hKw
    have h2 := G.pol_anti h1
    rw [G.pol_pol_span hw0, G.pol_pol_two hj] at h2
    exact h2 (Submodule.mem_span_singleton_self w)
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.1 hwey
  obtain ⟨a₁, rfl⟩ := Submodule.mem_span_singleton.1 hs
  obtain ⟨b₁, rfl⟩ := Submodule.mem_span_singleton.1 ht
  have hFw : I.Ft w = rmul (I.Ft I.e) (I.θ a₁) + rmul (I.Ft I.y₀) (I.θ b₁) := by
    rw [← hst, I.Ft_add, I.Ft_smul, I.Ft_smul]
  -- compare with `h·μ`
  have k0 : rmul (I.Ft I.e) (I.θ a₁ - c * μ) + rmul (I.Ft I.y₀) (I.θ b₁ + μ) = 0 := by
    ext u
    have := hμ u
    rw [hFw, hh] at this
    simp only [LinearMap.add_apply, rmul_apply, LinearMap.zero_apply] at this ⊢
    rw [← sub_eq_zero] at this
    rw [← this]
    noncomm_ring
  have k1 := G.belongs_two hj he0 hy0 hey (belongs_rmul (I.Ft_belongs I.e) _)
    (by rw [eq_neg_of_add_eq_zero_left k0]
        exact belongs_neg (belongs_rmul (I.Ft_belongs I.y₀) _))
  rw [k1, zero_add] at k0
  have ha₁ : I.θ a₁ = c * μ := sub_eq_zero.1 (rmul_zero (I.Ft_ne he0) k1)
  have hb₁ : I.θ b₁ = -μ := eq_neg_of_add_eq_zero_left (rmul_zero (I.Ft_ne hy0) k0)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    apply I.Ft_ne hw0
    ext u
    rw [hμ u, mul_zero, LinearMap.zero_apply]
  have hb0 : b₁ ≠ 0 := by
    rintro rfl
    rw [I.θ_zero] at hb₁
    exact hμ0 (neg_eq_zero.1 hb₁.symm)
  refine ⟨b₁⁻¹ * -a₁, ?_⟩
  rw [I.θ_mul, I.θ_neg, I.θ_inv hb0, ha₁, hb₁, inv_neg, neg_mul_neg, mul_assoc,
    mul_inv_cancel₀ hμ0, mul_one]

/-- `θ` is injective. -/
theorem θ_inj : Function.Injective I.θ := by
  intro a b h
  have : I.θ (a - b) = 0 := by rw [sub_eq_add_neg, I.θ_add, I.θ_neg, h, add_neg_cancel]
  exact sub_eq_zero.1 (I.θ_zero' this)

/-! ### The form `B₀` -/

/-- The form `B₀ z x := Ft x z`. -/
noncomputable def B₀ (z x : E) : D := I.Ft x z

/-- `B₀` is additive on the left. -/
theorem B₀_add_left (z z' x : E) : I.B₀ (z + z') x = I.B₀ z x + I.B₀ z' x :=
  map_add _ _ _

/-- `B₀` is linear on the left: `B₀ (a • z) x = a * B₀ z x`. -/
theorem B₀_smul_left (a : D) (z x : E) : I.B₀ (a • z) x = a * I.B₀ z x :=
  map_smul _ _ _

/-- `B₀` is additive on the right. -/
theorem B₀_add_right (z x x' : E) : I.B₀ z (x + x') = I.B₀ z x + I.B₀ z x' := by
  simp only [B₀, I.Ft_add, LinearMap.add_apply]

/-- `B₀` is `θ`-semilinear on the right: `B₀ z (a • x) = B₀ z x * θ a`. -/
theorem B₀_smul_right (a : D) (z x : E) : I.B₀ z (a • x) = I.B₀ z x * I.θ a := by
  simp only [B₀, I.Ft_smul, rmul_apply]

/-- `B₀ z 0 = 0`. -/
theorem B₀_zero_right (z : E) : I.B₀ z 0 = 0 := by
  simp only [B₀, I.Ft_zero, LinearMap.zero_apply]

/-- `B₀ 0 x = 0`. -/
theorem B₀_zero_left (x : E) : I.B₀ 0 x = 0 := map_zero _

/-- Orthogonality is the polarity: for `x ≠ 0`, `B₀ z x = 0` iff `z ∈ pol (D·x)`. -/
theorem B₀_eq_zero_iff {x : E} (hx : x ≠ 0) (z : E) : I.B₀ z x = 0 ↔ z ∈ G.pol (D ∙ x) := by
  rw [← I.Ft_ker hx, LinearMap.mem_ker]
  rfl

/-- The polarity is symmetric on points: `z ∈ pol (D·x)` implies `x ∈ pol (D·z)`, since
`D·z ≤ pol (D·x)` gives `D·x = pol (pol (D·x)) ≤ pol (D·z)`. -/
theorem pol_symm {x z : E} (hx : x ≠ 0) (h : z ∈ G.pol (D ∙ x)) :
    x ∈ G.pol (D ∙ z) := by
  have h1 := G.pol_anti ((Submodule.span_singleton_le_iff_mem _ _).2 h)
  rw [G.pol_pol_span hx] at h1
  exact h1 (Submodule.mem_span_singleton_self x)

/-- `B₀` is reflexive: `B₀ z x = 0 ↔ B₀ x z = 0`. -/
theorem B₀_symm_zero (z x : E) : I.B₀ z x = 0 ↔ I.B₀ x z = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [I.B₀_zero_right, I.B₀_zero_left]
  rcases eq_or_ne z 0 with rfl | hz
  · rw [I.B₀_zero_right, I.B₀_zero_left]
  rw [I.B₀_eq_zero_iff hx, I.B₀_eq_zero_iff hz]
  exact ⟨pol_symm hx, pol_symm hz⟩

/-- If `D·w` is not contained in its own polar, then `B₀ w w ≠ 0`. -/
theorem B₀_anisotropic {w : E} (hw : ¬ D ∙ w ≤ G.pol (D ∙ w)) : I.B₀ w w ≠ 0 := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hw (by simp)
  intro h
  apply hw
  rw [Submodule.span_singleton_le_iff_mem]
  exact (I.B₀_eq_zero_iff hw0 w).1 h

end Gauge

end PointSystem

end HForm

end KreinLattice
