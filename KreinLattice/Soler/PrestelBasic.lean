import KreinLattice.Form.HForm

/-!
# Prestel's proof of Solèr's theorem: basic facts

A. Prestel, *On Solèr's characterization of Hilbert spaces*, Manuscripta Math. 86 (1995)
225–238, §2 and the start of §3. We work over a division ring D with involution (so ℍ is
included) and a hermitian form B on E; Prestel's ⟨x, y⟩ is `B x y`, linear in x.

* `Orthomodular` (Prestel (2.1)): E = U′ ⊕ U′′ for every subspace U.
* `aniso`: an orthomodular space is anisotropic.
* `sharpClosure f`: the closure (span f)′′ of a sequence f, Prestel's (fₙ)^⊥⊥.
* `OrthonormalSeq f`: ⟨fₙ, fₙ⟩ = 1 and fₙ ⊥ fₘ for n ≠ m.
* `fourier_unique` (Prestel (3.1)): a vector in `sharpClosure f` is determined by its
  Fourier coefficients ⟨x, fₙ⟩. This gives meaning to an infinite sum Σ αₙfₙ: the unique
  vector with these coefficients.
* `pp_sup` (Prestel (2.2)): for U ⊥ V, (U + V)′′ = U′′ + V′′.
-/

namespace KreinLattice

namespace HForm

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable (B : HForm D E)

/-! ### Basic identities -/

/-- B(−x, y) = −B(x, y). -/
theorem neg_left (x y : E) : B (-x) y = -B x y := by
  rw [← neg_one_smul D x, B.smul_left, neg_one_mul]

/-- B(x, −y) = −B(x, y). -/
theorem neg_right (x y : E) : B x (-y) = -B x y := by
  rw [← neg_one_smul D y, B.smul_right, star_neg, star_one, mul_neg_one]

/-- B(x − x′, y) = B(x, y) − B(x′, y). -/
theorem sub_left (x x' y : E) : B (x - x') y = B x y - B x' y := by
  rw [sub_eq_add_neg, B.add_left, B.neg_left, ← sub_eq_add_neg]

/-- B(x, y − y′) = B(x, y) − B(x, y′). -/
theorem sub_right' (x y y' : E) : B x (y - y') = B x y - B x y' := by
  rw [sub_eq_add_neg, B.add_right, B.neg_right, ← sub_eq_add_neg]

/-! ### Orthomodular and anisotropic -/

/-- **Orthomodular** (Prestel (2.1)): E = U′ ⊕ U′′ for every subspace U. For closed U
(U′′ = U) this is the usual condition E = U ⊕ U′. -/
def Orthomodular : Prop := ∀ U : Submodule D E, IsCompl (B.perp U) (B.perp (B.perp U))

variable {B}

/-- **Orthomodular implies anisotropic** (Prestel, after (2.3)). Take U = D·x: if
⟨x, x⟩ = 0, then x lies in U′ and in U′′, so x = 0. -/
theorem aniso (hO : B.Orthomodular) {x : E} (hx : B x x = 0) : x = 0 := by
  have h1 : x ∈ B.perp (D ∙ x) := (B.mem_perp).2 fun m hm ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hm
    rw [B.smul_left, hx, mul_zero]
  have h3 : x ∈ B.perp (D ∙ x) ⊓ B.perp (B.perp (D ∙ x)) :=
    ⟨h1, B.le_perp_perp _ (Submodule.mem_span_singleton_self x)⟩
  rw [(hO _).inf_eq_bot] at h3
  exact (Submodule.mem_bot D).1 h3

/-- Every z is a + b with a ∈ U′′ and b ∈ U′. -/
theorem split (hO : B.Orthomodular) (U : Submodule D E) (z : E) :
    ∃ a ∈ B.perp (B.perp U), ∃ b ∈ B.perp U, z = a + b := by
  have hz : z ∈ B.perp U ⊔ B.perp (B.perp U) := by rw [(hO U).sup_eq_top]; trivial
  obtain ⟨b, hb, a, ha, rfl⟩ := Submodule.mem_sup.1 hz
  exact ⟨a, ha, b, hb, add_comm b a⟩

/-- If W₁ ⊥ W₂ and W₁ + W₂ = E, then E = W₁ ⊕ W₂ (anisotropy gives W₁ ∩ W₂ = 0). -/
theorem isCompl_of (hO : B.Orthomodular) {W₁ W₂ : Submodule D E} (h : W₂ ≤ B.perp W₁)
    (hs : W₁ ⊔ W₂ = ⊤) : IsCompl W₁ W₂ := by
  refine ⟨?_, codisjoint_iff.2 hs⟩
  rw [disjoint_iff, eq_bot_iff]
  rintro z ⟨h1, h2⟩
  exact (Submodule.mem_bot D).2 (aniso hO ((B.mem_perp).1 (h h2) z h1))

/-! ### The closure of a sequence -/

variable (B) in
/-- The closure (span f)′′ of a sequence f; Prestel writes (fₙ)^⊥⊥. -/
def sharpClosure (f : ℕ → E) : Submodule D E :=
  B.perp (B.perp (Submodule.span D (Set.range f)))

/-- A vector is orthogonal to the span of a sequence iff it is orthogonal to each term. -/
theorem mem_perp_seq {f : ℕ → E} {y : E} :
    y ∈ B.perp (Submodule.span D (Set.range f)) ↔ ∀ n, B (f n) y = 0 := by
  refine ⟨fun h n ↦ (B.mem_perp).1 h _ (Submodule.subset_span ⟨n, rfl⟩), fun h ↦ ?_⟩
  refine (B.mem_perp).2 fun m hm ↦ ?_
  induction hm using Submodule.span_induction with
  | mem x hx => obtain ⟨n, rfl⟩ := hx; exact h n
  | zero => exact B.zero_left y
  | add x x' _ _ hx hx' => rw [B.add_left, hx, hx', add_zero]
  | smul a x _ hx => rw [B.smul_left, hx, mul_zero]

/-- Each term of a sequence lies in its closure. -/
theorem mem_sharpClosure (f : ℕ → E) (n : ℕ) : f n ∈ B.sharpClosure f :=
  B.le_perp_perp _ (Submodule.subset_span ⟨n, rfl⟩)

/-- The closure is closed. -/
theorem sharpClosure_closed (f : ℕ → E) :
    B.perp (B.perp (B.sharpClosure f)) = B.sharpClosure f := by
  rw [sharpClosure, B.perp_perp_perp]

/-- (closure f)′ = (span f)′. -/
theorem perp_sharpClosure (f : ℕ → E) :
    B.perp (B.sharpClosure f) = B.perp (Submodule.span D (Set.range f)) := B.perp_perp_perp _

/-- If all terms of g lie in a closed W, so does the closure of g. -/
theorem sharpClosure_le {g : ℕ → E} {W : Submodule D E} (hW : B.perp (B.perp W) = W)
    (h : ∀ n, g n ∈ W) : B.sharpClosure g ≤ W := by
  rw [← hW]
  exact B.perp_anti (B.perp_anti (Submodule.span_le.2 (by rintro _ ⟨n, rfl⟩; exact h n)))

/-- Orthogonal sequences have orthogonal closures: if aₙ ⊥ bₘ for all n, m, then
closure b ≤ (closure a)′. -/
theorem sharpClosure_orth {a b : ℕ → E} (h : ∀ n m, B (a n) (b m) = 0) :
    B.sharpClosure b ≤ B.perp (B.sharpClosure a) := by
  rw [perp_sharpClosure]
  apply sharpClosure_le (B.perp_perp_perp _)
  exact fun m ↦ (mem_perp_seq).2 fun n ↦ h n m

/-- **Fourier uniqueness** (Prestel (3.1)). If x lies in the closure of f and
⟨x, fₙ⟩ = 0 for all n, then x = 0: x lies in (span f)′ and in (span f)′′. -/
theorem fourier_eq_zero (hO : B.Orthomodular) {f : ℕ → E} {x : E} (hx : x ∈ B.sharpClosure f)
    (h : ∀ n, B x (f n) = 0) : x = 0 := by
  exact aniso hO ((B.mem_perp).1 hx x ((mem_perp_seq).2 fun n ↦ (B.orth_symm).1 (h n)))

/-- **Fourier uniqueness** (Prestel (3.1)): two vectors in the closure of f with the same
coefficients are equal. -/
theorem fourier_unique (hO : B.Orthomodular) {f : ℕ → E} {x y : E} (hx : x ∈ B.sharpClosure f)
    (hy : y ∈ B.sharpClosure f) (h : ∀ n, B x (f n) = B y (f n)) : x = y := by
  rw [← sub_eq_zero]
  exact fourier_eq_zero hO (Submodule.sub_mem _ hx hy) fun n ↦ by rw [B.sub_left, h n, sub_self]

/-! ### Orthonormal sequences -/

variable (B) in
/-- **Orthonormal sequence**: ⟨fₙ, fₙ⟩ = 1 and fₙ ⊥ fₘ for n ≠ m. -/
def OrthonormalSeq (f : ℕ → E) : Prop :=
  (∀ n, B (f n) (f n) = 1) ∧ ∀ i j, i ≠ j → B (f i) (f j) = 0

/-- A subsequence along an injective φ is again orthonormal. -/
theorem OrthonormalSeq.comp {f : ℕ → E} (hf : B.OrthonormalSeq f) {φ : ℕ → ℕ}
    (hφ : Function.Injective φ) : B.OrthonormalSeq (f ∘ φ) :=
  ⟨fun _ ↦ hf.1 _, fun _ _ hij ↦ hf.2 _ _ (hφ.ne hij)⟩

/-- **Characteristic not 2** (Prestel, proof of Prop. 3.2). With an orthonormal sequence,
2 ≠ 0: otherwise ⟨f₀ + f₁, f₀ + f₁⟩ = 2 = 0, so f₀ + f₁ = 0, and ⟨f₀, f₀ + f₁⟩ is both 1
and 0. -/
theorem two_ne (hO : B.Orthomodular) {f : ℕ → E} (hf : B.OrthonormalSeq f) : (2 : D) ≠ 0 := by
  intro h2
  have h01 := hf.2 0 1 (by decide)
  have h10 := hf.2 1 0 (by decide)
  have hs : B (f 0 + f 1) (f 0 + f 1) = 0 := by
    rw [B.add_left, B.add_right, B.add_right, hf.1, hf.1, h01, h10, add_zero, zero_add,
      one_add_one_eq_two, h2]
  have h0 := aniso hO hs
  have := B.add_right (f 0) (f 0) (f 1)
  rw [h0, B.zero_right, hf.1, h01, add_zero] at this
  exact zero_ne_one this

/-! ### Prestel (2.2) -/

/-- **Prestel (2.2)**: if V ≤ U′, then (U + V)′′ = U′′ + V′′. Split z ∈ (U + V)′′ as
a + a′ with a ∈ U′′, a′ ∈ U′. Then a′ ∈ V′′: split m ∈ V′ as b + b′ (b ∈ U′′, b′ ∈ U′);
then b′ ∈ U′ ∩ V′ = (U + V)′, and both pieces are orthogonal to a′. -/
theorem pp_sup (hO : B.Orthomodular) {U V : Submodule D E} (hUV : V ≤ B.perp U) :
    B.perp (B.perp (U ⊔ V)) = B.perp (B.perp U) ⊔ B.perp (B.perp V) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨a, ha, a', ha', rfl⟩ := split hO U z
    refine Submodule.add_mem_sup ha ((B.mem_perp).2 fun m hm ↦ ?_)
    obtain ⟨b, hb, b', hb', rfl⟩ := split hO U m
    -- b ∈ U′′ ≤ V′, so b′ = m − b ∈ V′
    have hbV : b ∈ B.perp V := B.perp_anti hUV hb
    have hb'V : b' ∈ B.perp V := by simpa using Submodule.sub_mem _ hm hbV
    have hb'UV : b' ∈ B.perp (U ⊔ V) := by rw [B.perp_sup]; exact ⟨hb', hb'V⟩
    have e1 : B b a' = 0 := (B.orth_symm).1 ((B.mem_perp).1 hb a' ha')
    have e2 : B b' (a + a') = 0 := (B.mem_perp).1 hz b' hb'UV
    have e3 : B b' a = 0 := (B.mem_perp).1 ha b' hb'
    rw [B.add_right, e3, zero_add] at e2
    rw [B.add_left, e1, e2, add_zero]
  · exact sup_le (B.perp_anti (B.perp_anti le_sup_left))
      (B.perp_anti (B.perp_anti le_sup_right))

/-- **(2.2) for sequences.** If c interleaves a and b (every cₙ is some aₖ or bₖ, and
conversely) and a ⊥ b, then closure c = closure a + closure b. -/
theorem sharpClosure_sum (hO : B.Orthomodular) {a b c : ℕ → E} (hab : ∀ n m, B (a n) (b m) = 0)
    (hc : ∀ n, (∃ k, a k = c n) ∨ ∃ k, b k = c n) (ha : ∀ k, ∃ n, c n = a k)
    (hb : ∀ k, ∃ n, c n = b k) : B.sharpClosure c = B.sharpClosure a ⊔ B.sharpClosure b := by
  have hspan : Submodule.span D (Set.range c) =
      Submodule.span D (Set.range a) ⊔ Submodule.span D (Set.range b) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨n, rfl⟩
      rcases hc n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨k, hk⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨k, hk⟩)
    · refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨k, rfl⟩
        obtain ⟨n, hn⟩ := ha k
        exact Submodule.subset_span ⟨n, hn⟩
      · rintro _ ⟨k, rfl⟩
        obtain ⟨n, hn⟩ := hb k
        exact Submodule.subset_span ⟨n, hn⟩
  rw [sharpClosure, hspan, pp_sup hO]
  · rfl
  · exact Submodule.span_le.2 (by rintro _ ⟨m, rfl⟩; exact (mem_perp_seq).2 fun n ↦ hab n m)

end HForm

end KreinLattice
