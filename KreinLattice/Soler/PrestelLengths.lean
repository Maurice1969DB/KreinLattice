import KreinLattice.Soler.PrestelLemma34

/-!
# Prestel, Corollary 3.6 and the lengths (3.7)

* `Prestel33`: Prestel's hypothesis 3.3: E is orthomodular and is the closure of one
  orthonormal sequence e.
* `iso_lin`: Lemma 3.4 as a linear map: for every orthonormal sequence g there is an
  isometry Φ of E with Φ(eₙ) = gₙ.
* `cor36a` (Prestel 3.6(a)): E contains infinitely many mutually orthogonal copies of
  itself, E ⊕ E ⊕ ⋯ ≤ E.
* `cor36b` (Prestel 3.6(b)): no vector has all Fourier coefficients ⟨x, eₙ⟩ = 1.
* `Lengths`: P = {⟨x, x⟩}, with the properties (3.7):
  (i) P + P ⊆ P, (ii) γPγ* ⊆ P, (iii) P ∩ −P = {0}, (iv) 1 ∈ P.
-/

namespace KreinLattice

namespace HForm

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable {B : HForm D E}

variable (B) in
/-- **Prestel's hypothesis 3.3**: E is orthomodular and is the closure of one orthonormal
sequence e. This is no restriction, since closed subspaces of orthomodular spaces are
orthomodular (Prestel (2.3)). -/
structure Prestel33 where
  /-- E is orthomodular (Prestel (2.1)). -/
  om : B.Orthomodular
  /-- The orthonormal sequence. -/
  e : ℕ → E
  /-- e is orthonormal. -/
  on : B.OrthonormalSeq e
  /-- E is the closure of e. -/
  full : B.sharpClosure e = ⊤

variable (B) in
/-- **The lengths** P = {⟨x, x⟩ : x ∈ E} (Prestel, after Cor. 3.6). -/
def Lengths : Set D := {p | ∃ x : E, B x x = p}

/-- Lengths are symmetric: p* = p. -/
theorem length_symm {p : D} (hp : p ∈ B.Lengths) : star p = p := by
  obtain ⟨x, rfl⟩ := hp
  exact (B.herm' x x).symm

/-- **(3.7)(ii) γPγ* ⊆ P** (Prestel (5.1); PF² ⊆ P in the commutative case), since
⟨γx, γx⟩ = γ⟨x, x⟩γ*. -/
theorem length_smul {p : D} (hp : p ∈ B.Lengths) (γ : D) :
    γ * p * star γ ∈ B.Lengths := by
  obtain ⟨x, rfl⟩ := hp
  exact ⟨γ • x, by rw [B.smul_left, B.smul_right, mul_assoc]⟩

namespace Prestel33

variable (A : Prestel33 B)

/-- Every vector lies in closure e. -/
theorem mem (x : E) : x ∈ B.sharpClosure A.e := by rw [A.full]; trivial

/-- Two orthonormal sequences have the same Gram matrix: ⟨fₙ, fₖ⟩ = ⟨gₙ, gₖ⟩. -/
theorem delta {f g : ℕ → E} (hf : B.OrthonormalSeq f) (hg : B.OrthonormalSeq g) (n k : ℕ) :
    B (f n) (f k) = B (g n) (g k) := by
  rcases eq_or_ne n k with rfl | h
  · rw [hf.1, hg.1]
  · rw [hf.2 n k h, hg.2 n k h]

/-- **Lemma 3.4 as a linear map.** For every orthonormal sequence g there is an isometry Φ
of E with Φ(eₙ) = gₙ and Φ(x) ∈ closure g. Take for Φ(x) the y of Lemma 3.4; Φ is linear
because Fourier coefficients determine the vector (`fourier_unique`). -/
theorem iso_lin {g : ℕ → E} (hg : B.OrthonormalSeq g) :
    ∃ Φ : E →ₗ[D] E, B.PrestelIsometry Φ ∧ (∀ n, Φ (A.e n) = g n) ∧
      ∀ x, Φ x ∈ B.sharpClosure g := by
  choose φ hφg hφc hφi using fun x ↦ lemma34 A.om A.on A.full A.on hg x (A.mem x)
  let Φ : E →ₗ[D] E :=
    { toFun := φ
      map_add' := fun x x' ↦
        fourier_unique A.om (hφg _) (Submodule.add_mem _ (hφg x) (hφg x')) fun n ↦ by
          rw [hφc, B.add_left, B.add_left, hφc, hφc]
      map_smul' := fun a x ↦
        fourier_unique A.om (hφg _) (Submodule.smul_mem _ _ (hφg x)) fun n ↦ by
          rw [hφc, RingHom.id_apply, B.smul_left, B.smul_left, hφc] }
  refine ⟨Φ, fun x x' ↦ hφi x x' (A.mem x') (φ x') (hφg x') (hφc x'), fun n ↦ ?_, hφg⟩
  exact fourier_unique A.om (hφg _) (mem_sharpClosure g n) fun k ↦ by
    change B (φ (A.e n)) (g k) = _
    rw [hφc, delta A.on hg]

include A in
/-- **Prestel, Corollary 3.6(a).** E contains an infinite orthogonal sum E ⊕ E ⊕ ⋯:
there are isometries Tₘ of E (m ∈ ℕ) with pairwise orthogonal ranges. Split ℕ into the
infinite pieces Iₘ = {⟨m, k⟩ : k ∈ ℕ} (`Nat.pair`) and map e by `iso_lin` to the
subsequence along Iₘ. -/
theorem cor36a :
    ∃ T : ℕ → E →ₗ[D] E, (∀ m, B.PrestelIsometry (T m)) ∧
      ∀ m m', m ≠ m' → ∀ z w, B (T m z) (T m' w) = 0 := by
  have hon : ∀ m, B.OrthonormalSeq (fun k ↦ A.e (Nat.pair m k)) := fun m ↦
    A.on.comp (φ := Nat.pair m) fun a b h ↦ (Nat.pair_eq_pair.1 h).2
  choose T hT _ hTs using fun m ↦ A.iso_lin (hon m)
  refine ⟨T, hT, fun m m' hmm' z w ↦ ?_⟩
  have hl := sharpClosure_orth (B := B) (a := fun k ↦ A.e (Nat.pair m k))
    (b := fun k ↦ A.e (Nat.pair m' k)) fun k k' ↦ A.on.2 _ _ fun h ↦ hmm' (Nat.pair_eq_pair.1 h).1
  exact (B.mem_perp).1 (hl (hTs m' w)) _ (hTs m z)

/-- **Prestel, Corollary 3.6(b).** No vector x has ⟨x, eₙ⟩ = 1 for all n. Split
x = x₁ + x₂ with x₁ ∈ closure(e₂ₙ), x₂ ∈ closure(e₂ₙ₊₁). Then x₁ has all coefficients 1
with respect to (e₂ₙ), so Lemma 3.4 with f = e, g = (e₂ₙ) gives ⟨x₁, x₁⟩ = ⟨x, x⟩;
likewise ⟨x₂, x₂⟩ = ⟨x, x⟩. Hence ⟨x, x⟩ = 2⟨x, x⟩, so x = 0, contradicting
⟨x, e₀⟩ = 1. -/
theorem cor36b : ¬ ∃ x : E, ∀ n, B x (A.e n) = 1 := by
  rintro ⟨x, hx⟩
  obtain ⟨l12, hc⟩ := even_odd A.om A.on A.full
  obtain ⟨x₁, h₁, x₂, h₂, rfl⟩ := split_compl hc x
  -- x₁ ⊥ x₂
  have o12 : B x₁ x₂ = 0 := (B.mem_perp).1 (l12 h₂) _ h₁
  have o21 : B x₂ x₁ = 0 := (B.orth_symm).1 o12
  -- the coefficients of x₁ and x₂ are also 1
  have c₁ : ∀ n, B x₁ (A.e (2 * n)) = 1 := fun n ↦ by
    have h0 : B x₂ (A.e (2 * n)) = 0 :=
      (B.orth_symm).1 ((B.mem_perp).1 (l12 h₂) _ (mem_sharpClosure (fun n ↦ A.e (2 * n)) n))
    have := hx (2 * n)
    rwa [B.add_left, h0, add_zero] at this
  have c₂ : ∀ n, B x₂ (A.e (2 * n + 1)) = 1 := fun n ↦ by
    have h0 : B x₁ (A.e (2 * n + 1)) = 0 :=
      (B.mem_perp).1 (l12 (mem_sharpClosure (fun n ↦ A.e (2 * n + 1)) n)) _ h₁
    have := hx (2 * n + 1)
    rwa [B.add_left, h0, zero_add] at this
  -- Lemma 3.4: ⟨x₁, x₁⟩ = ⟨x, x⟩ and ⟨x₂, x₂⟩ = ⟨x, x⟩
  have hlen : ∀ (φ : ℕ → ℕ), Function.Injective φ →
      ∀ y ∈ B.sharpClosure (fun n ↦ A.e (φ n)),
      (∀ n, B y (A.e (φ n)) = 1) → B y y = B (x₁ + x₂) (x₁ + x₂) := by
    intro φ hφ y hy hcy
    obtain ⟨y', hy', hc', hi⟩ :=
      lemma34 A.om A.on A.full A.on (A.on.comp hφ) (x₁ + x₂) (A.mem _)
    have : y = y' := fourier_unique A.om hy hy' fun n ↦ by
      rw [hcy]; exact ((hc' n).trans (hx n)).symm
    rw [this]
    exact hi _ (A.mem _) y' hy' hc'
  have l₁ := hlen (fun n ↦ 2 * n) (fun a b h ↦ by simp only at h; omega) x₁ h₁ c₁
  have l₂ := hlen (fun n ↦ 2 * n + 1) (fun a b h ↦ by simp only at h; omega) x₂ h₂ c₂
  -- ⟨x, x⟩ = 2⟨x, x⟩
  have h2 : B (x₁ + x₂) (x₁ + x₂) = B (x₁ + x₂) (x₁ + x₂) + B (x₁ + x₂) (x₁ + x₂) := by
    conv_lhs => rw [B.add_left, B.add_right, B.add_right, o12, o21, add_zero, zero_add]
    rw [l₁, l₂]
  have h0 : x₁ + x₂ = 0 := aniso A.om (by simpa using h2)
  have := hx 0
  rw [h0, B.zero_left] at this
  exact zero_ne_one this

/-! ### The lengths (3.7) -/

include A in
/-- **(3.7)(i) P + P ⊆ P.** Move x by T into W₁ and y by U into W₂ (the embedding);
there they are orthogonal, so ⟨Tx + Uy, Tx + Uy⟩ = ⟨x, x⟩ + ⟨y, y⟩. -/
theorem length_add {p q : D} (hp : p ∈ B.Lengths) (hq : q ∈ B.Lengths) :
    p + q ∈ B.Lengths := by
  obtain ⟨x, rfl⟩ := hp
  obtain ⟨y, rfl⟩ := hq
  obtain ⟨T, U, hT, hU, W₁, W₂, -, -, h12, hRT, hRU⟩ := embedding A.om A.on A.full
  have hx : T x ∈ W₁ := by rw [← hRT]; exact LinearMap.mem_range_self T x
  have hy : U y ∈ W₂ := by rw [← hRU]; exact LinearMap.mem_range_self U y
  have o1 : B (T x) (U y) = 0 := (B.mem_perp).1 (h12 hy) _ hx
  have o2 : B (U y) (T x) = 0 := (B.orth_symm).1 o1
  refine ⟨T x + U y, ?_⟩
  rw [B.add_left, B.add_right, B.add_right, o1, o2, hT, hU, add_zero, zero_add]

include A in
/-- **(3.7)(iii) P ∩ −P = {0}.** If ⟨x, x⟩ = p and ⟨y, y⟩ = −p, then Tx + Uy has
length p − p = 0, so Tx + Uy = 0 by anisotropy. Then Tx ∈ W₁ ∩ W₂, so
p = ⟨Tx, Tx⟩ = 0. -/
theorem length_neg {p : D} (hp : p ∈ B.Lengths) (hq : -p ∈ B.Lengths) : p = 0 := by
  obtain ⟨x, rfl⟩ := hp
  obtain ⟨y, hy⟩ := hq
  obtain ⟨T, U, hT, hU, W₁, W₂, -, -, h12, hRT, hRU⟩ := embedding A.om A.on A.full
  have hx : T x ∈ W₁ := by rw [← hRT]; exact LinearMap.mem_range_self T x
  have hUy : U y ∈ W₂ := by rw [← hRU]; exact LinearMap.mem_range_self U y
  have o1 : B (T x) (U y) = 0 := (B.mem_perp).1 (h12 hUy) _ hx
  have o2 : B (U y) (T x) = 0 := (B.orth_symm).1 o1
  have h0 : T x + U y = 0 := aniso A.om (by
    rw [B.add_left, B.add_right, B.add_right, o1, o2, hT, hU, hy, add_zero, zero_add,
      add_neg_cancel])
  -- Tx = −Uy also lies in W₂
  have hx2 : T x ∈ W₂ := by
    rw [eq_neg_of_add_eq_zero_left h0]; exact neg_mem hUy
  rw [← hT]
  exact (B.mem_perp).1 (h12 hx2) _ hx

include A in
/-- **(3.7)(iv) 1 ∈ P**: ⟨e₀, e₀⟩ = 1. -/
theorem one_length : (1 : D) ∈ B.Lengths := ⟨A.e 0, A.on.1 0⟩

end Prestel33

end HForm

end KreinLattice
