import KreinLattice.Soler.PrestelBasic

/-!
# Prestel, Proposition 3.2 and Lemma 3.4

Lemma 3.4 of Prestel (1995): if E = (eₙ)^⊥⊥ for an orthonormal sequence e (hypothesis 3.3),
the closures of any two orthonormal sequences f and g are isometric via Σ αₙfₙ ↦ Σ αₙgₙ.
Here: for every x ∈ closure f there is y ∈ closure g with the same Fourier coefficients
(⟨y, gₙ⟩ = ⟨x, fₙ⟩), and this assignment preserves the form.

1. `reflect` (Prop. 3.2, by a different route). If f ⊥ g, there is a reflection σ of E
   with σ(fₙ) = gₙ. Instead of Prestel's computation with coefficients we reflect in the
   closure of uₙ = fₙ + gₙ: σ(a + b) = a − b for a ∈ closure u and b ⊥ u. Since
   fₙ = ½uₙ + ½(fₙ − gₙ) with fₙ − gₙ ⊥ u, σ(fₙ) = ½uₙ − ½(fₙ − gₙ) = gₙ.
2. `iso_sharpClosure`, `image_sharpClosure`, `back_sharpClosure`: isometries and closures.
3. `embedding` (Prestel (3.5)): isometries T and U of E onto closed subspaces W₁ ⊥ W₂.
   Prestel splits the eₙ into four parts; we use W₁ = closure(e₂ₙ), W₂ = closure(e₂ₙ₊₁)
   and three reflections.
4. `lemma34`: move f into W₁ and g into W₂, and reflect.
-/

namespace KreinLattice

namespace HForm

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable {B : HForm D E}

variable (B) in
/-- An isometry: a linear map T with ⟨Tz, Tw⟩ = ⟨z, w⟩. -/
def PrestelIsometry (T : E →ₗ[D] E) : Prop := ∀ z w, B (T z) (T w) = B z w

/-- The composition of two isometries is an isometry. -/
theorem PrestelIsometry.comp {T S : E →ₗ[D] E} (hT : B.PrestelIsometry T)
    (hS : B.PrestelIsometry S) :
    B.PrestelIsometry (T ∘ₗ S) := fun z w ↦ by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hT, hS]

/-- An isometry maps orthonormal sequences to orthonormal sequences. -/
theorem OrthonormalSeq.iso {T : E →ₗ[D] E} (hT : B.PrestelIsometry T) {f : ℕ → E}
    (hf : B.OrthonormalSeq f) : B.OrthonormalSeq (T ∘ f) :=
  ⟨fun n ↦ (hT _ _).trans (hf.1 n), fun i j h ↦ (hT _ _).trans (hf.2 i j h)⟩

/-- Gluing along E = W₁ ⊕ W₂: a + b ↦ ρ₁(a) + ρ₂(b). -/
noncomputable def together {W₁ W₂ : Submodule D E} (h : IsCompl W₁ W₂) (ρ₁ ρ₂ : E →ₗ[D] E) :
    E →ₗ[D] E :=
  ρ₁ ∘ₗ W₁.projection W₂ h + ρ₂ ∘ₗ W₂.projection W₁ h.symm

omit [StarRing D] in
/-- `together h ρ₁ ρ₂ (a + b) = ρ₁ a + ρ₂ b` for a ∈ W₁, b ∈ W₂. -/
theorem together_apply {W₁ W₂ : Submodule D E} (h : IsCompl W₁ W₂) (ρ₁ ρ₂ : E →ₗ[D] E)
    {a b : E} (ha : a ∈ W₁) (hb : b ∈ W₂) : together h ρ₁ ρ₂ (a + b) = ρ₁ a + ρ₂ b := by
  simp only [together, LinearMap.add_apply, LinearMap.comp_apply, map_add,
    Submodule.projection_apply_of_mem_left h ha,
    Submodule.projection_apply_of_mem_left h.symm hb,
    (Submodule.projection_apply_eq_zero_iff h).2 hb,
    (Submodule.projection_apply_eq_zero_iff h.symm).2 ha, map_zero, add_zero, zero_add]

omit [StarRing D] in
/-- Every z is a + b with a ∈ W₁, b ∈ W₂. -/
theorem split_compl {W₁ W₂ : Submodule D E} (h : IsCompl W₁ W₂) (z : E) :
    ∃ a ∈ W₁, ∃ b ∈ W₂, a + b = z :=
  Submodule.mem_sup.1 (by rw [h.sup_eq_top]; trivial)

/-! ### Proposition 3.2: the reflection -/

/-- **Prestel, Proposition 3.2** (as a reflection). If f and g are orthonormal and every
fₙ is orthogonal to every gₘ, there is an isometry σ of E with σσ = 1 and σ(fₙ) = gₙ. -/
theorem reflect (hO : B.Orthomodular) {f g : ℕ → E} (hf : B.OrthonormalSeq f)
    (hg : B.OrthonormalSeq g) (hfg : ∀ n m, B (f n) (g m) = 0) :
    ∃ σ : E →ₗ[D] E, B.PrestelIsometry σ ∧ (∀ z, σ (σ z) = z) ∧ ∀ n, σ (f n) = g n := by
  -- reflect in the closure of uₙ = fₙ + gₙ
  have h : IsCompl (B.sharpClosure fun n ↦ f n + g n)
      (B.perp (Submodule.span D (Set.range fun n ↦ f n + g n))) := (hO _).symm
  have sa : ∀ {a b}, a ∈ B.sharpClosure (fun n ↦ f n + g n) →
      b ∈ B.perp (Submodule.span D (Set.range fun n ↦ f n + g n)) →
      together h LinearMap.id (-LinearMap.id) (a + b) = a - b := fun ha hb ↦ by
    rw [together_apply h _ _ ha hb, LinearMap.id_apply, LinearMap.neg_apply, LinearMap.id_apply,
      sub_eq_add_neg]
  refine ⟨together h LinearMap.id (-LinearMap.id), ?_, ?_, ?_⟩
  · -- isometry: the cross terms ⟨a, b′⟩ and ⟨b, a′⟩ vanish
    intro z w
    obtain ⟨a, ha, b, hb, rfl⟩ := split_compl h z
    obtain ⟨a', ha', b', hb', rfl⟩ := split_compl h w
    have o1 : B a b' = 0 := (B.orth_symm).1 ((B.mem_perp).1 ha b' hb')
    have o2 : B b a' = 0 := (B.mem_perp).1 ha' b hb
    rw [sa ha hb, sa ha' hb', B.sub_left, B.sub_right', B.sub_right', B.add_left,
      B.add_right, B.add_right, o1, o2]
    abel
  · -- σσ = 1
    intro z
    obtain ⟨a, ha, b, hb, rfl⟩ := split_compl h z
    rw [sa ha hb, sub_eq_add_neg, sa ha (neg_mem hb), sub_neg_eq_add]
  · -- σ(fₙ) = gₙ
    intro n
    have h2 := two_ne hO hf
    -- fₙ − gₙ is orthogonal to every uₘ
    have hv : f n - g n ∈ B.perp (Submodule.span D (Set.range fun n ↦ f n + g n)) :=
      (mem_perp_seq).2 fun m ↦ by
        rw [B.add_left, B.sub_right', B.sub_right', hfg m n,
          (B.orth_symm).1 (hfg n m)]
        rcases eq_or_ne m n with rfl | hmn
        · rw [hf.1, hg.1]; simp
        · rw [hf.2 m n hmn, hg.2 m n hmn]; simp
    have hu : (2 : D)⁻¹ • (f n + g n) ∈ B.sharpClosure (fun n ↦ f n + g n) :=
      Submodule.smul_mem _ _ (mem_sharpClosure (fun n ↦ f n + g n) n)
    have e1 : f n + g n + (f n - g n) = (2 : D) • f n := by rw [two_smul]; abel
    have e2 : f n + g n - (f n - g n) = (2 : D) • g n := by rw [two_smul]; abel
    have e : f n = (2 : D)⁻¹ • (f n + g n) + (2 : D)⁻¹ • (f n - g n) := by
      rw [← smul_add, e1, smul_smul, inv_mul_cancel₀ h2, one_smul]
    rw [e, sa hu (Submodule.smul_mem _ _ hv), ← smul_sub, e2, smul_smul, inv_mul_cancel₀ h2,
      one_smul]

/-! ### Isometries and closures -/

/-- An isometry T with right inverse S that maps f to g maps closure f into closure g. -/
theorem iso_sharpClosure {T S : E →ₗ[D] E} (hT : B.PrestelIsometry T)
    (hTS : ∀ z, T (S z) = z)
    {f g : ℕ → E} (hfg : ∀ n, T (f n) = g n) {x : E} (hx : x ∈ B.sharpClosure f) :
    T x ∈ B.sharpClosure g := by
  refine (B.mem_perp).2 fun m hm ↦ ?_
  have hS : S m ∈ B.perp (Submodule.span D (Set.range f)) := (mem_perp_seq).2 fun n ↦ by
    rw [← hT (f n) (S m), hfg, hTS]
    exact (mem_perp_seq).1 hm n
  rw [← hTS m, hT]
  exact (B.mem_perp).1 hx _ hS

/-- **Image of a closure.** If T is an isometry whose range is a closed W, then
T(closure f) ≤ closure(T ∘ f). Split m ⊥ T ∘ f as w + w′ with w = Tu ∈ W and w′ ⊥ W;
then u ⊥ f, so ⟨m, Tx⟩ = ⟨u, x⟩ = 0. -/
theorem image_sharpClosure (hO : B.Orthomodular) {T : E →ₗ[D] E} (hT : B.PrestelIsometry T)
    {W : Submodule D E} (hW : B.perp (B.perp W) = W) (hR : LinearMap.range T = W)
    {f : ℕ → E} {x : E} (hx : x ∈ B.sharpClosure f) : T x ∈ B.sharpClosure (T ∘ f) := by
  refine (B.mem_perp).2 fun m hm ↦ ?_
  have hTW : ∀ z, T z ∈ W := fun z ↦ by rw [← hR]; exact LinearMap.mem_range_self T z
  obtain ⟨w, hw, w', hw', rfl⟩ := split hO W m
  rw [hW] at hw
  obtain ⟨u, rfl⟩ := LinearMap.mem_range.1 (by rw [hR]; exact hw : w ∈ LinearMap.range T)
  have e1 : B w' (T x) = 0 := (B.orth_symm).1 ((B.mem_perp).1 hw' _ (hTW x))
  have hu : u ∈ B.perp (Submodule.span D (Set.range f)) := (mem_perp_seq).2 fun n ↦ by
    have h1 := (mem_perp_seq).1 hm n
    rwa [Function.comp_apply, B.add_right, (B.mem_perp).1 hw' _ (hTW _), add_zero, hT] at h1
  rw [B.add_left, e1, add_zero, hT]
  exact (B.mem_perp).1 hx u hu

/-- **Pulling back along an isometry**: if Ty ∈ closure(T ∘ g), then y ∈ closure g. -/
theorem back_sharpClosure {T : E →ₗ[D] E} (hT : B.PrestelIsometry T) {g : ℕ → E} {y : E}
    (hy : T y ∈ B.sharpClosure (T ∘ g)) : y ∈ B.sharpClosure g := by
  refine (B.mem_perp).2 fun m hm ↦ ?_
  have hTm : T m ∈ B.perp (Submodule.span D (Set.range (T ∘ g))) :=
    (mem_perp_seq).2 fun n ↦ by
      rw [Function.comp_apply, hT]
      exact (mem_perp_seq).1 hm n
  rw [← hT]
  exact (B.mem_perp).1 hy _ hTm

/-! ### E ≅ E′ -/

/-- **Even and odd terms** (first step of Prestel (3.5)). If E = closure e, then
closure(e₂ₙ) and closure(e₂ₙ₊₁) are orthogonal and E is their direct sum. -/
theorem even_odd (hO : B.Orthomodular) {e : ℕ → E} (he : B.OrthonormalSeq e)
    (hE : B.sharpClosure e = ⊤) :
    B.sharpClosure (fun n ↦ e (2 * n + 1)) ≤ B.perp (B.sharpClosure fun n ↦ e (2 * n)) ∧
      IsCompl (B.sharpClosure fun n ↦ e (2 * n)) (B.sharpClosure fun n ↦ e (2 * n + 1)) := by
  have l12 := sharpClosure_orth (B := B) fun n m ↦ he.2 (2 * n) (2 * m + 1) (by omega)
  refine ⟨l12, isCompl_of hO l12 ?_⟩
  rw [← sharpClosure_sum hO (fun n m ↦ he.2 (2 * n) (2 * m + 1) (by omega)) ?_
    (fun k ↦ ⟨2 * k, rfl⟩) (fun k ↦ ⟨2 * k + 1, rfl⟩), hE]
  intro n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact Or.inl ⟨k, rfl⟩
  · exact Or.inr ⟨k, rfl⟩

/-- **The embedding** (Prestel (3.5)). If E = closure e, there are isometries T and U of
E whose ranges are closed subspaces W₁ ⊥ W₂, namely W₁ = closure(e₂ₙ) and
W₂ = closure(e₂ₙ₊₁). T maps the even part of x by two reflections into closure(e₄ₙ) and
the odd part by one reflection into closure(e₄ₙ₊₂); together these span W₁. U is T
followed by the reflection e₂ₙ ↔ e₂ₙ₊₁. -/
theorem embedding (hO : B.Orthomodular) {e : ℕ → E} (he : B.OrthonormalSeq e)
    (hE : B.sharpClosure e = ⊤) :
    ∃ T U : E →ₗ[D] E, B.PrestelIsometry T ∧ B.PrestelIsometry U ∧ ∃ W₁ W₂ : Submodule D E,
      B.perp (B.perp W₁) = W₁ ∧ B.perp (B.perp W₂) = W₂ ∧ W₂ ≤ B.perp W₁ ∧
      LinearMap.range T = W₁ ∧ LinearMap.range U = W₂ := by
  -- the four subsequences
  have hev : B.OrthonormalSeq (fun n ↦ e (2 * n)) :=
    he.comp (φ := fun n ↦ 2 * n) (fun a b h ↦ by simp only at h; omega)
  have hod : B.OrthonormalSeq (fun n ↦ e (2 * n + 1)) :=
    he.comp (φ := fun n ↦ 2 * n + 1) (fun a b h ↦ by simp only at h; omega)
  have h4 : B.OrthonormalSeq (fun n ↦ e (4 * n)) :=
    he.comp (φ := fun n ↦ 4 * n) (fun a b h ↦ by simp only at h; omega)
  have h6 : B.OrthonormalSeq (fun n ↦ e (4 * n + 2)) :=
    he.comp (φ := fun n ↦ 4 * n + 2) (fun a b h ↦ by simp only at h; omega)
  -- the three reflections
  obtain ⟨σa, ia, ga, fa⟩ := reflect hO hev hod fun n m ↦ he.2 (2 * n) (2 * m + 1) (by omega)
  obtain ⟨σb, ib, gb, fb⟩ := reflect hO hod h4 fun n m ↦ he.2 (2 * n + 1) (4 * m) (by omega)
  obtain ⟨σc, ic, gc, fc⟩ :=
    reflect hO hod h6 fun n m ↦ he.2 (2 * n + 1) (4 * m + 2) (by omega)
  have fa : ∀ n, σa (e (2 * n)) = e (2 * n + 1) := fa
  have fb : ∀ n, σb (e (2 * n + 1)) = e (4 * n) := fb
  have fc : ∀ n, σc (e (2 * n + 1)) = e (4 * n + 2) := fc
  have fa' : ∀ n, σa (e (2 * n + 1)) = e (2 * n) := fun n ↦ by rw [← fa n, ga]
  have fb' : ∀ n, σb (e (4 * n)) = e (2 * n + 1) := fun n ↦ by rw [← fb n, gb]
  have fc' : ∀ n, σc (e (4 * n + 2)) = e (2 * n + 1) := fun n ↦ by rw [← fc n, gc]
  -- σb ∘ σa: e₂ₙ ↦ e₄ₙ, with inverse σa ∘ σb
  have iρ : B.PrestelIsometry (σb ∘ₗ σa) := ib.comp ia
  have iS : B.PrestelIsometry (σa ∘ₗ σb) := ia.comp ib
  have ρS : ∀ z, (σb ∘ₗ σa) ((σa ∘ₗ σb) z) = z := fun z ↦ by
    simp only [LinearMap.comp_apply, ga, gb]
  have Sρ : ∀ z, (σa ∘ₗ σb) ((σb ∘ₗ σa) z) = z := fun z ↦ by
    simp only [LinearMap.comp_apply, ga, gb]
  -- E = closure(e₂ₙ) ⊕ closure(e₂ₙ₊₁)
  obtain ⟨l12, hc⟩ := even_odd hO he hE
  -- closure(e₂ₙ) = closure(e₄ₙ) + closure(e₄ₙ₊₂)
  have hW₁ : (B.sharpClosure fun n ↦ e (2 * n)) =
      (B.sharpClosure fun n ↦ e (4 * n)) ⊔ B.sharpClosure fun n ↦ e (4 * n + 2) := by
    refine sharpClosure_sum hO (fun n m ↦ he.2 (4 * n) (4 * m + 2) (by omega)) ?_
      (fun k ↦ ⟨2 * k, congrArg e (by omega)⟩) (fun k ↦ ⟨2 * k + 1, congrArg e (by omega)⟩)
    intro n
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact Or.inl ⟨k, congrArg e (by omega)⟩
    · exact Or.inr ⟨k, congrArg e (by omega)⟩
  have l46 := sharpClosure_orth (B := B) fun n m ↦ he.2 (4 * n) (4 * m + 2) (by omega)
  -- the two pieces of T land in closure(e₄ₙ) and closure(e₄ₙ₊₂)
  have m1 : ∀ {a}, a ∈ (B.sharpClosure fun n ↦ e (2 * n)) →
      (σb ∘ₗ σa) a ∈ B.sharpClosure fun n ↦ e (4 * n) := fun ha ↦
    iso_sharpClosure iρ ρS (fun n ↦ by rw [LinearMap.comp_apply, fa, fb]) ha
  have m2 : ∀ {b}, b ∈ (B.sharpClosure fun n ↦ e (2 * n + 1)) →
      σc b ∈ B.sharpClosure fun n ↦ e (4 * n + 2) := fun hb ↦ iso_sharpClosure ic gc fc hb
  set T := together hc (σb ∘ₗ σa) σc with hT_def
  -- T is an isometry
  have iT : B.PrestelIsometry T := by
    intro z w
    obtain ⟨a, ha, b, hb, rfl⟩ := split_compl hc z
    obtain ⟨a', ha', b', hb', rfl⟩ := split_compl hc w
    rw [together_apply hc _ _ ha hb, together_apply hc _ _ ha' hb']
    have o1 : B ((σb ∘ₗ σa) a) (σc b') = 0 := (B.mem_perp).1 (l46 (m2 hb')) _ (m1 ha)
    have o2 : B (σc b) ((σb ∘ₗ σa) a') = 0 :=
      (B.orth_symm).1 ((B.mem_perp).1 (l46 (m2 hb)) _ (m1 ha'))
    have o3 : B a b' = 0 := (B.mem_perp).1 (l12 hb') _ ha
    have o4 : B b a' = 0 := (B.orth_symm).1 ((B.mem_perp).1 (l12 hb) _ ha')
    rw [B.add_left, B.add_right, B.add_right, B.add_left, B.add_right, B.add_right,
      o1, o2, o3, o4, iρ, ic]
  -- the range of T is W₁ = closure(e₂ₙ)
  have rT : LinearMap.range T = B.sharpClosure fun n ↦ e (2 * n) := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := split_compl hc z
      rw [together_apply hc _ _ ha hb, hW₁]
      exact Submodule.add_mem_sup (m1 ha) (m2 hb)
    · intro w hw
      rw [hW₁] at hw
      obtain ⟨w1, h1, w2, h2, rfl⟩ := Submodule.mem_sup.1 hw
      have k1 : (σa ∘ₗ σb) w1 ∈ B.sharpClosure fun n ↦ e (2 * n) :=
        iso_sharpClosure iS Sρ (fun n ↦ by
          rw [LinearMap.comp_apply, fb', fa']) h1
      have k2 : σc w2 ∈ B.sharpClosure fun n ↦ e (2 * n + 1) :=
        iso_sharpClosure ic gc (fun n ↦ fc' n) h2
      exact ⟨_, by rw [together_apply hc _ _ k1 k2, ρS, gc]⟩
  refine ⟨T, σa ∘ₗ T, iT, ia.comp iT, _, _, sharpClosure_closed _, sharpClosure_closed _,
    l12, rT, ?_⟩
  -- the range of U = σa ∘ T is W₂ = closure(e₂ₙ₊₁)
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact iso_sharpClosure ia ga fa (rT ▸ LinearMap.mem_range_self T z)
  · intro w hw
    have : σa w ∈ LinearMap.range T := by
      rw [rT]; exact iso_sharpClosure ia ga (fun n ↦ fa' n) hw
    obtain ⟨z, hz⟩ := LinearMap.mem_range.1 this
    exact ⟨z, by rw [LinearMap.comp_apply, hz, ga]⟩

/-! ### Lemma 3.4 -/

/-- **Prestel, Lemma 3.4.** Let E = closure e for an orthonormal sequence e
(hypothesis 3.3) and let f, g be orthonormal sequences. To every x = Σ αₙfₙ in closure f
corresponds y = Σ αₙgₙ in closure g, with the same Fourier coefficients
⟨y, gₙ⟩ = ⟨x, fₙ⟩, and ⟨y, y′⟩ = ⟨x, x′⟩.

Proof: by the embedding, T ∘ f lies in W₁ and U ∘ g in W₂ ⊥ W₁. The reflection σ of
Prop. 3.2 maps T(fₙ) to U(gₙ), and Tx to some Uy; this y is the image. -/
theorem lemma34 (hO : B.Orthomodular) {e : ℕ → E} (he : B.OrthonormalSeq e)
    (hE : B.sharpClosure e = ⊤) {f g : ℕ → E} (hf : B.OrthonormalSeq f)
    (hg : B.OrthonormalSeq g) :
    ∀ x ∈ B.sharpClosure f, ∃ y ∈ B.sharpClosure g, (∀ n, B y (g n) = B x (f n)) ∧
      ∀ x' ∈ B.sharpClosure f, ∀ y' ∈ B.sharpClosure g, (∀ n, B y' (g n) = B x' (f n)) →
        B y y' = B x x' := by
  obtain ⟨T, U, hT, hU, W₁, W₂, h1, h2, h12, hRT, hRU⟩ := embedding hO he hE
  have hTW : ∀ z, T z ∈ W₁ := fun z ↦ by rw [← hRT]; exact LinearMap.mem_range_self T z
  have hUW : ∀ z, U z ∈ W₂ := fun z ↦ by rw [← hRU]; exact LinearMap.mem_range_self U z
  -- T ∘ f ⊥ U ∘ g: reflect one onto the other
  obtain ⟨σ, hσ, hσσ, hσf⟩ := reflect hO (hf.iso hT) (hg.iso hU)
    fun n m ↦ (B.mem_perp).1 (h12 (hUW (g m))) _ (hTW (f n))
  have hσf' : ∀ n, σ (T (f n)) = U (g n) := hσf
  -- for every x ∈ closure f some y ∈ closure g with Uy = σ(Tx)
  have key : ∀ x ∈ B.sharpClosure f, ∃ y ∈ B.sharpClosure g, U y = σ (T x) := by
    intro x hx
    have k1 : σ (T x) ∈ B.sharpClosure (U ∘ g) :=
      iso_sharpClosure hσ hσσ hσf (image_sharpClosure hO hT h1 hRT hx)
    have k2 : σ (T x) ∈ LinearMap.range U := by
      rw [hRU]; exact sharpClosure_le h2 (fun n ↦ hUW (g n)) k1
    obtain ⟨y, hy⟩ := LinearMap.mem_range.1 k2
    exact ⟨y, back_sharpClosure hU (by rw [hy]; exact k1), hy⟩
  -- the coefficients agree
  have coef : ∀ x y, U y = σ (T x) → ∀ n, B y (g n) = B x (f n) := by
    intro x y hxy n
    rw [← hU y (g n), hxy, ← hσf' n, hσ, hT]
  intro x hx
  obtain ⟨y, hy, hUy⟩ := key x hx
  refine ⟨y, hy, coef x y hUy, ?_⟩
  intro x' hx' y' hy' hc'
  obtain ⟨y'', hy'', hUy''⟩ := key x' hx'
  have : y' = y'' := fourier_unique hO hy' hy'' fun n ↦ by rw [hc', coef x' y'' hUy'' n]
  rw [this, ← hU, hUy, hUy'', hσ, hT]

end HForm

end KreinLattice
