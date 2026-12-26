import KreinLattice.Converse.RC
import KreinLattice.Converse.Atoms
import KreinLattice.Lattice.Reduction
import KreinLattice.Form.Step6
import KreinLattice.Form.Standard

/-!
# Reduction in a Krein space over `ℝ` or `ℂ`

Let `E` be a Krein space and `N` a closed subspace with `N ≤ N′` (the form vanishes on `N`).
The closed subspaces `X` with `N ≤ X ≤ N′` form the interval `[N, N′]` of the lattice `L(E)`
(`KreinLattice.Lattice.Reduction`). This is the lattice picture of Gupta–Bleuler: `N′` is the
physical subspace and `N` its part of length zero.

## Main results

* `Form.reduction_projection`: if every isotropic vector of `N′` lies in `N`, then for a closed
  `X` in the interval every `z ∈ N′` is `a + b` with `a ∈ X` and `b ⊥ X`.
* `HForm.reduction_oml_rc`: hence the orthomodular law holds in the interval.
* `HForm.reduction_rc`: **the reduction theorem.** The interval `[n, n′]` is ordinary (no
  overlap, orthomodular law) iff every isotropic atom below `n′` lies below `n`, iff `n` is a
  maximal isotropic element.

## Proof of the projection property

With `J = ±1` on `E₊`, `E₋` the form `⟪x, y⟫_J = B(Jx, y)` makes `E` a Hilbert space
(`formJ_hilbert`). Let `M = N′ ∩ N^⊥` (`^⊥` for `⟪·,·⟫_J`). Then

1. `J` maps `M` to itself (`jOp_mem_redM`), and `N′ = N + M` (`perp_le_sup_redM`);
2. `M` has no isotropic vectors, so `B` is positive or negative definite on `M`;
3. hence `M ≤ E₊` or `M ≤ E₋`, and `J = s` on `M` with `s = ±1`: on `M`, orthogonality for
   `B` is orthogonality in the Hilbert space;
4. `X = N + (X ∩ M)`, and projecting `z` on the closed subspace `X ∩ M` of the Hilbert space
   gives `a` (`projection_core`).

Without the hypothesis on isotropic vectors, `M` still splits as `(M ∩ E₊) + (M ∩ E₋)`, and
step 4 works below `A = N + (M ∩ E₊)` and below `C = N + (M ∩ E₋)` (`reduction_parts`). This
is used in `KreinLattice.Converse.ReductionKrein` to show that `N′ / N` is a Krein space.
-/

namespace KreinLattice.Form

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable {B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜}

open RCLike Submodule

/-! ### The Hilbert space of `J` and the subspace `M = N′ ∩ N^⊥` -/

section Core

variable (hH : B.IsSymm) {P : Submodule 𝕜 E} (hC : IsCompl P (perp B P))
  (hdP : DefiniteWith B P 1) (hvP : Complete B P 1)
  (hdQ : DefiniteWith B (perp B P) (-1)) (hvQ : Complete B (perp B P) (-1))

include hH hdP hvP hdQ hvQ in
/-- In the Hilbert space of `J`, only `0` has length zero. -/
theorem formJ_self_eq_zero {v : E} (h0 : formJ hC 1 (-1) v v = 0) : v = 0 := by
  obtain ⟨hFd, -⟩ := formJ_hilbert hH hC (Or.inl rfl) hdP hvP hdQ hvQ
  by_contra hv0
  have := hFd v mem_top hv0
  rw [h0, map_zero, mul_zero] at this
  exact lt_irrefl 0 this

include hH hdP hvP hdQ hvQ in
/-- **Projection theorem in the Hilbert space of `J`**: for a closed `Y`, every `w` is `a + b`
with `a ∈ Y` and `b ⊥ Y`. -/
theorem hilbert_projection {Y : Submodule 𝕜 E}
    (hY : perp (formJ hC 1 (-1)) (perp (formJ hC 1 (-1)) Y) = Y) (w : E) :
    ∃ a ∈ Y, w - a ∈ perp (formJ hC 1 (-1)) Y := by
  obtain ⟨hFd, hFv⟩ := formJ_hilbert hH hC (Or.inl rfl) hdP hvP hdQ hvQ
  have hFH : (formJ hC 1 (-1)).IsSymm := formJ_hermitian hC hH
  have hCtop : IsCompl (⊤ : Submodule 𝕜 E) (perp (formJ hC 1 (-1)) ⊤) := by
    have : perp (formJ hC 1 (-1)) (⊤ : Submodule 𝕜 E) = ⊥ := by
      refine le_antisymm (fun y hy ↦ ?_) bot_le
      exact (mem_bot 𝕜).2 (formJ_self_eq_zero hH hC hdP hvP hdQ hvQ
        ((mem_orthogonalBilin.mp hy) y mem_top))
    rw [this]; exact isCompl_top_bot
  exact HForm.projection_rc hFH hCtop one_ne_zero hFd hFv Y hY le_top w mem_top

/-- `M = N′ ∩ N^⊥`: the vectors of `N′` that are orthogonal to `N` in the Hilbert space of
`J`. It represents the quotient `N′ / N`. -/
noncomputable def redM (N : Submodule 𝕜 E) : Submodule 𝕜 E := perp B N ⊓ perp (formJ hC 1 (-1)) N

include hH in
/-- `J` maps `M` to itself. -/
theorem jOp_mem_redM {N : Submodule 𝕜 E} {m : E} (hm : m ∈ redM hC N) :
    jOp hC 1 (-1) m ∈ redM hC N := by
  have hJJ : ∀ x, jOp hC 1 (-1) (jOp hC 1 (-1) x) = x :=
    jOp_jOp hC (Or.inl rfl) (Or.inr rfl)
  have hJs : ∀ x y, B (jOp hC 1 (-1) x) y = B x (jOp hC 1 (-1) y) :=
    jOp_selfAdjoint hC 1 (-1) hH.isRefl
  obtain ⟨hm1, hm2⟩ := hm
  refine ⟨mem_orthogonalBilin.mpr fun n hn ↦ ?_, mem_orthogonalBilin.mpr fun n hn ↦ ?_⟩
  · -- `B(n, Jm) = B(Jn, m) = ⟪n, m⟫_J = 0`
    change B n (jOp hC 1 (-1) m) = 0
    rw [← hJs]
    exact (mem_orthogonalBilin.mp hm2) n hn
  · -- `⟪n, Jm⟫_J = B(Jn, Jm) = B(JJn, m) = B(n, m) = 0`
    change B (jOp hC 1 (-1) n) (jOp hC 1 (-1) m) = 0
    rw [← hJs, hJJ]
    exact (mem_orthogonalBilin.mp hm1) n hn

include hH hdP hvP hdQ hvQ in
/-- `M ∩ N = 0`. -/
theorem redM_disjoint {N : Submodule 𝕜 E} {v : E} (hv : v ∈ redM hC N) (hvN : v ∈ N) :
    v = 0 :=
  formJ_self_eq_zero hH hC hdP hvP hdQ hvQ ((mem_orthogonalBilin.mp hv.2) v hvN)

include hH hdP hvP hdQ hvQ in
/-- `N′ = N + M` for a closed `N ≤ N′` (project on `N` in the Hilbert space). -/
theorem perp_le_sup_redM {N : Submodule 𝕜 E} (hNc : perp B (perp B N) = N)
    (hNn : N ≤ perp B N) : perp B N ≤ N ⊔ redM hC N := by
  intro g hg
  have hNF : perp (formJ hC 1 (-1)) (perp (formJ hC 1 (-1)) N) = N := by
    rw [← closed_eq hH.isRefl hC (Or.inl rfl) (Or.inr rfl), hNc]
  obtain ⟨n, hn, hgn⟩ := hilbert_projection hH hC hdP hvP hdQ hvQ hNF g
  have : g = n + (g - n) := by abel
  rw [this]
  exact add_mem_sup hn ⟨(perp B N).sub_mem hg (hNn hn), hgn⟩

include hH in
/-- `M` is closed in the Hilbert space: `M = (JN + N)^⊥`. -/
theorem redM_closed (N : Submodule 𝕜 E) :
    perp (formJ hC 1 (-1)) (perp (formJ hC 1 (-1)) (redM hC N)) = redM hC N := by
  have hRF := (formJ_hermitian (σ := 1) (τ := -1) hC hH).isRefl
  have : redM hC N = perp (formJ hC 1 (-1)) (N.map (jOp hC 1 (-1)) ⊔ N) := by
    unfold redM
    rw [perp_sup, ← perp_eq_map hC (Or.inl rfl) (Or.inr rfl)]
  rw [this, perp_perp_perp hRF]

include hH in
/-- `M ∩ W` is closed in the Hilbert space, for a closed `W`. -/
theorem redM_inf_closed (N : Submodule 𝕜 E) {W : Submodule 𝕜 E}
    (hW : perp B (perp B W) = W) :
    perp (formJ hC 1 (-1)) (perp (formJ hC 1 (-1)) (redM hC N ⊓ W)) = redM hC N ⊓ W := by
  have hRF := (formJ_hermitian (σ := 1) (τ := -1) hC hH).isRefl
  have hWF : perp (formJ hC 1 (-1)) (perp (formJ hC 1 (-1)) W) = W := by
    rw [← closed_eq hH.isRefl hC (Or.inl rfl) (Or.inr rfl), hW]
  exact inf_closed hRF ⟨redM hC N, redM_closed hH hC N⟩ ⟨W, hWF⟩

include hH hdP hvP hdQ hvQ in
/-- **Projection, core step.** Let `M₀ ≤ M` be closed in the Hilbert space with `J = s` on
`M₀` (`s ≠ 0`). Then for a closed `X` with `N ≤ X ≤ N + M₀` and `z ∈ N′` there is `a ∈ X`
with `z − a ⊥ X`.

Project `z` on `X ∩ M₀` in the Hilbert space. On `M₀` orthogonality for `B` is orthogonality
in the Hilbert space, and every `x ∈ X` is `n + m` with `n ∈ N` and `m ∈ X ∩ M₀`. -/
theorem projection_core {N M₀ : Submodule 𝕜 E} (hNn : N ≤ perp B N)
    (hM₀ : M₀ ≤ redM hC N)
    (hM₀c : perp (formJ hC 1 (-1)) (perp (formJ hC 1 (-1)) M₀) = M₀)
    {s : ℝ} (hs : s ≠ 0) (hJ : ∀ m ∈ M₀, jOp hC 1 (-1) m = (s : 𝕜) • m)
    {X : Submodule 𝕜 E} (hX : perp B (perp B X) = X) (hNX : N ≤ X) (hXA : X ≤ N ⊔ M₀)
    {z : E} (hz : z ∈ perp B N) : ∃ a ∈ X, z - a ∈ perp B X := by
  have hR := hH.isRefl
  have hRF := (formJ_hermitian (σ := 1) (τ := -1) hC hH).isRefl
  have hXF : perp (formJ hC 1 (-1)) (perp (formJ hC 1 (-1)) X) = X := by
    rw [← closed_eq hR hC (Or.inl rfl) (Or.inr rfl), hX]
  have hXM : perp (formJ hC 1 (-1)) (perp (formJ hC 1 (-1)) (X ⊓ M₀)) = X ⊓ M₀ :=
    inf_closed hRF ⟨X, hXF⟩ ⟨M₀, hM₀c⟩
  have hXG : X ≤ perp B N := hXA.trans (sup_le hNn (hM₀.trans inf_le_left))
  -- project `z` on `X ∩ M₀`
  obtain ⟨a, ha, hza⟩ := hilbert_projection hH hC hdP hvP hdQ hvQ hXM z
  refine ⟨a, ha.1, mem_orthogonalBilin.mpr fun x hx ↦ ?_⟩
  change B x (z - a) = 0
  -- write `x = n + m` with `n ∈ N` and `m ∈ X ∩ M₀`
  obtain ⟨n, hn, m, hm, rfl⟩ := mem_sup.mp (hXA hx)
  have hmX : m ∈ X := by simpa using X.sub_mem hx (hNX hn)
  have hzaG : z - a ∈ perp B N := (perp B N).sub_mem hz (hXG ha.1)
  have e1 : B n (z - a) = 0 := (mem_orthogonalBilin.mp hzaG) n hn
  have e0 : B (jOp hC 1 (-1) m) (z - a) = 0 := (mem_orthogonalBilin.mp hza) m ⟨hmX, hm⟩
  have e2 : B m (z - a) = 0 := by
    rw [hJ m hm, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] at e0
    exact (mul_eq_zero.1 e0).resolve_left (by simpa using hs)
  rw [map_add, LinearMap.add_apply, e1, e2, add_zero]

include hH hdQ in
/-- `m + Jm ∈ E₊` and `m − Jm ∈ E₋`. -/
theorem add_jOp_mem (m : E) :
    m + jOp hC 1 (-1) m ∈ P ∧ m - jOp hC 1 (-1) m ∈ perp B P := by
  have hR := hH.isRefl
  have hJs : ∀ x y, B (jOp hC 1 (-1) x) y = B x (jOp hC 1 (-1) y) :=
    jOp_selfAdjoint hC 1 (-1) hR
  have hPg : perp B (perp B P) = P := closed_of_compl hR hC hdQ
  constructor
  · refine hPg.le (mem_orthogonalBilin.mpr fun q hq ↦ ?_)
    change B q (m + jOp hC 1 (-1) m) = 0
    have hJq : jOp hC 1 (-1) q = -q := by
      have := jOp_P' hC 1 (-1) hq
      simpa using this
    rw [map_add, ← hJs, hJq, map_neg, LinearMap.neg_apply, add_neg_cancel]
  · refine mem_orthogonalBilin.mpr fun p hp ↦ ?_
    change B p (m - jOp hC 1 (-1) m) = 0
    have hJp : jOp hC 1 (-1) p = p := by
      have := jOp_P hC 1 (-1) hp
      simpa using this
    rw [map_sub, ← hJs, hJp, sub_self]

include hH hdQ in
/-- `M = (M ∩ E₊) + (M ∩ E₋)`: the two parts of `m` are `(m ± Jm)/2`. -/
theorem redM_split {N : Submodule 𝕜 E} {m : E} (hm : m ∈ redM hC N) :
    ∃ a ∈ redM hC N ⊓ P, ∃ c ∈ redM hC N ⊓ perp B P, a + c = m := by
  have hJm := jOp_mem_redM hH hC hm
  obtain ⟨h1, h2⟩ := add_jOp_mem hH hC hdQ m
  refine ⟨(2⁻¹ : 𝕜) • (m + jOp hC 1 (-1) m),
    ⟨smul_mem _ _ (add_mem hm hJm), smul_mem _ _ h1⟩,
    (2⁻¹ : 𝕜) • (m - jOp hC 1 (-1) m),
    ⟨smul_mem _ _ (sub_mem hm hJm), smul_mem _ _ h2⟩, ?_⟩
  have : m + jOp hC 1 (-1) m + (m - jOp hC 1 (-1) m) = (2 : 𝕜) • m := by
    rw [two_smul]; abel
  rw [← smul_add, this, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

end Core

/-! ### Orthogonal complements inside `N′` -/

/-- Let `U, V ≤ N′` be orthogonal with `N′ = N + U + V`, and `U` without isotropic vectors.
Then `(N + U)′ = N + V`. -/
theorem perp_sup_part (hR : B.IsRefl) {N U V : Submodule 𝕜 E} (hNn : N ≤ perp B N)
    (hU : U ≤ perp B N) (hV : V ≤ perp B N) (hUV : ∀ u ∈ U, ∀ v ∈ V, B u v = 0)
    (hsplit : ∀ g ∈ perp B N, ∃ n ∈ N, ∃ u ∈ U, ∃ v ∈ V, n + u + v = g)
    (hUa : ∀ u ∈ U, B u u = 0 → u = 0) : perp B (N ⊔ U) = N ⊔ V := by
  -- `U ⊥ N`, in both orders
  have hUN : ∀ u ∈ U, ∀ n ∈ N, B u n = 0 := fun u hu n hn ↦
    hR _ _ ((mem_orthogonalBilin.mp (hU hu)) n hn)
  apply le_antisymm
  · intro g hg
    obtain ⟨n, hn, u, hu, v, hv, rfl⟩ := hsplit g (perp_anti B le_sup_left hg)
    -- `0 = B(u, n + u + v) = B(u, u)`, so `u = 0`
    have h0 : B u (n + u + v) = 0 := (mem_orthogonalBilin.mp hg) u (Submodule.mem_sup_right hu)
    rw [map_add, map_add, hUN u hu n hn, hUV u hu v hv, zero_add, add_zero] at h0
    rw [hUa u hu h0, add_zero]
    exact add_mem_sup hn hv
  · refine sup_le (fun n hn ↦ ?_) (fun v hv ↦ ?_)
    · refine mem_orthogonalBilin.mpr fun x hx ↦ ?_
      obtain ⟨n', hn', u, hu, rfl⟩ := mem_sup.mp hx
      change B (n' + u) n = 0
      rw [map_add, LinearMap.add_apply, (mem_orthogonalBilin.mp (hNn hn)) n' hn',
        hUN u hu n hn, add_zero]
    · refine mem_orthogonalBilin.mpr fun x hx ↦ ?_
      obtain ⟨n', hn', u, hu, rfl⟩ := mem_sup.mp hx
      change B (n' + u) v = 0
      rw [map_add, LinearMap.add_apply, (mem_orthogonalBilin.mp (hV hv)) n' hn',
        hUV u hu v hv, add_zero]

/-! ### The projection property -/

/-- **Projection property in `N′` modulo `N`.** Let `E` be a Krein space, `N` closed with
`N ≤ N′`, and suppose every isotropic vector of `N′` lies in `N`. Then for every closed `X`
with `N ≤ X ≤ N′` and every `z ∈ N′` there is `a ∈ X` with `z − a ⊥ X`. -/
theorem reduction_projection (k : KreinSpaceStd B) {N : Submodule 𝕜 E}
    (hNc : perp B (perp B N) = N) (hNn : N ≤ perp B N)
    (hiso : ∀ v ∈ perp B N, B v v = 0 → v ∈ N)
    {X : Submodule 𝕜 E} (hX : perp B (perp B X) = X) (hNX : N ≤ X) (hXG : X ≤ perp B N)
    {z : E} (hz : z ∈ perp B N) : ∃ a ∈ X, z - a ∈ perp B X := by
  obtain ⟨hH, -, P, hC, hdP, hvP, hdQ, hvQ⟩ := k
  -- `M` has no isotropic vectors, so `B` is positive or negative definite on `M`
  have hMa : ∀ v ∈ redM hC N, B v v = 0 → v = 0 := fun v hv h0 ↦
    redM_disjoint hH hC hdP hvP hdQ hvQ hv (hiso v hv.1 h0)
  -- hence `J = s` on `M`, with `s = ±1`
  have hs : ∃ s : ℝ, s ≠ 0 ∧ ∀ m ∈ redM hC N, jOp hC 1 (-1) m = (s : 𝕜) • m := by
    rcases definite_of_anisotropic_rc hH hMa with hpos | hneg
    · -- positive on `M`: `q = m − Jm` lies in `M ∩ E₋`, so `q = 0`
      refine ⟨1, one_ne_zero, fun m hm ↦ ?_⟩
      have hq : m - jOp hC 1 (-1) m ∈ redM hC N :=
        sub_mem hm (jOp_mem_redM hH hC hm)
      have hqQ := (add_jOp_mem hH hC hdQ m).2
      have hq0 : m - jOp hC 1 (-1) m = 0 := by
        by_contra hne
        have ha := hpos _ hq hne
        have hb := hdQ _ hqQ hne
        linarith
      rw [ofReal_one, one_smul]
      exact (sub_eq_zero.mp hq0).symm
    · -- negative on `M`: `c = m + Jm` lies in `M ∩ E₊`, so `c = 0`
      refine ⟨-1, by norm_num, fun m hm ↦ ?_⟩
      have hc : m + jOp hC 1 (-1) m ∈ redM hC N :=
        add_mem hm (jOp_mem_redM hH hC hm)
      have hcP := (add_jOp_mem hH hC hdQ m).1
      have hc0 : m + jOp hC 1 (-1) m = 0 := by
        by_contra hne
        have ha := hneg _ hc hne
        have hb := hdP _ hcP hne
        linarith
      rw [ofReal_neg, ofReal_one, neg_one_smul]
      exact (eq_neg_of_add_eq_zero_right hc0)
  obtain ⟨s, hs0, hsM⟩ := hs
  exact projection_core hH hC hdP hvP hdQ hvQ hNn le_rfl (redM_closed hH hC N) hs0 hsM hX hNX
    (hXG.trans (perp_le_sup_redM hH hC hdP hvP hdQ hvQ hNc hNn)) hz

/-- **The two halves of `N′ / N`, as subspaces of `E`.** For a closed `N ≤ N′` in a Krein
space there are subspaces `A = N + (M ∩ E₊)` and `C = N + (M ∩ E₋)` between `N` and `N′` with
`A′ = C`, `C′ = A`, `A ∩ C = N`, and the projection property below `A` and below `C`. -/
theorem reduction_parts (k : KreinSpaceStd B) {N : Submodule 𝕜 E}
    (hNc : perp B (perp B N) = N) (hNn : N ≤ perp B N) :
    ∃ A C : Submodule 𝕜 E, N ≤ A ∧ A ≤ perp B N ∧ N ≤ C ∧ C ≤ perp B N ∧
      perp B A = C ∧ perp B C = A ∧ A ⊓ C ≤ N ∧
      (∀ X : Submodule 𝕜 E, perp B (perp B X) = X → N ≤ X → X ≤ A →
        ∀ z ∈ perp B N, ∃ a ∈ X, z - a ∈ perp B X) ∧
      (∀ X : Submodule 𝕜 E, perp B (perp B X) = X → N ≤ X → X ≤ C →
        ∀ z ∈ perp B N, ∃ a ∈ X, z - a ∈ perp B X) := by
  obtain ⟨hH, -, P, hC, hdP, hvP, hdQ, hvQ⟩ := k
  have hR := hH.isRefl
  have hPg : perp B (perp B P) = P := closed_of_compl hR hC hdQ
  -- the two parts of `M`
  have hU : redM hC N ⊓ P ≤ perp B N := inf_le_left.trans inf_le_left
  have hV : redM hC N ⊓ perp B P ≤ perp B N := inf_le_left.trans inf_le_left
  have hUV : ∀ u ∈ redM hC N ⊓ P, ∀ v ∈ redM hC N ⊓ perp B P, B u v = 0 :=
    fun u hu v hv ↦ (mem_orthogonalBilin.mp hv.2) u hu.2
  have hVU : ∀ v ∈ redM hC N ⊓ perp B P, ∀ u ∈ redM hC N ⊓ P, B v u = 0 :=
    fun v hv u hu ↦ hR _ _ (hUV u hu v hv)
  have hsplit : ∀ g ∈ perp B N, ∃ n ∈ N, ∃ u ∈ redM hC N ⊓ P,
      ∃ v ∈ redM hC N ⊓ perp B P, n + u + v = g := by
    intro g hg
    obtain ⟨n, hn, m, hm, rfl⟩ :=
      mem_sup.mp (perp_le_sup_redM hH hC hdP hvP hdQ hvQ hNc hNn hg)
    obtain ⟨u, hu, v, hv, rfl⟩ := redM_split hH hC hdQ hm
    exact ⟨n, hn, u, hu, v, hv, by abel⟩
  have hsplit' : ∀ g ∈ perp B N, ∃ n ∈ N, ∃ v ∈ redM hC N ⊓ perp B P,
      ∃ u ∈ redM hC N ⊓ P, n + v + u = g := by
    intro g hg
    obtain ⟨n, hn, u, hu, v, hv, rfl⟩ := hsplit g hg
    exact ⟨n, hn, v, hv, u, hu, by abel⟩
  have hUa : ∀ u ∈ redM hC N ⊓ P, B u u = 0 → u = 0 :=
    fun u hu h ↦ HForm.aniso_rc hdP u hu.2 h
  have hVa : ∀ v ∈ redM hC N ⊓ perp B P, B v v = 0 → v = 0 :=
    fun v hv h ↦ HForm.aniso_rc hdQ v hv.2 h
  have hAC := perp_sup_part hR hNn hU hV hUV hsplit hUa
  have hCA := perp_sup_part hR hNn hV hU hVU hsplit' hVa
  refine ⟨N ⊔ redM hC N ⊓ P, N ⊔ redM hC N ⊓ perp B P, le_sup_left, sup_le hNn hU,
    le_sup_left, sup_le hNn hV, hAC, hCA, ?_, ?_, ?_⟩
  · -- `A ∩ C = A ∩ A′ ≤ N`: for `g = n + u` orthogonal to `u`, `B(u, u) = 0`
    rintro g ⟨hgA, hgC⟩
    rw [← hAC] at hgC
    obtain ⟨n, hn, u, hu, rfl⟩ := mem_sup.mp hgA
    have h0 : B u (n + u) = 0 := (mem_orthogonalBilin.mp hgC) u (Submodule.mem_sup_right hu)
    have hun : B u n = 0 := hR _ _ ((mem_orthogonalBilin.mp (hU hu)) n hn)
    rw [map_add, hun, zero_add] at h0
    rw [hUa u hu h0, add_zero]
    exact hn
  · -- below `A`: `J = 1` on `M ∩ E₊`
    intro X hX hNX hXA z hz
    refine projection_core hH hC hdP hvP hdQ hvQ hNn inf_le_left
      (redM_inf_closed hH hC N hPg) one_ne_zero (fun m hm ↦ ?_) hX hNX hXA hz
    have := jOp_P hC 1 (-1) hm.2
    simpa using this
  · -- below `C`: `J = −1` on `M ∩ E₋`
    intro X hX hNX hXC z hz
    refine projection_core hH hC hdP hvP hdQ hvQ hNn inf_le_left
      (redM_inf_closed hH hC N (perp_perp_perp hR P)) (s := -1) (by norm_num)
      (fun m hm ↦ ?_) hX hNX hXC hz
    have := jOp_P' hC 1 (-1) hm.2
    simpa using this

end KreinLattice.Form

namespace KreinLattice.HForm

open RelLattice

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable {B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜}

/-- **The orthomodular law in the interval `[n, n′]`** of the lattice of a Krein space over
`ℝ` or `ℂ`, if every isotropic atom below `n′` lies below `n`. -/
theorem reduction_oml_rc (k : Form.KreinSpaceStd B)
    (hN : (ofLin B k.hermitian).NonDegenerate) :
    letI := (ofLin B k.hermitian).relLattice hN
    ∀ n : (ofLin B k.hermitian).Closed, n ≼ n′ → NoIsotropicBetween n → OMLbetween n := by
  let _ := (ofLin B k.hermitian).relLattice hN
  have hH := k.hermitian
  have hp : ∀ M, (ofLin B k.hermitian).perp M = Form.perp B M := perp_ofLin hH
  intro n hn hiso x y hnx hxy hyn
  -- the condition on atoms, in vectors
  have hiso' : ∀ v ∈ Form.perp B n.val, B v v = 0 → v ∈ n.val := by
    intro v hv h0
    by_cases hv0 : v = 0
    · rw [hv0]; exact n.val.zero_mem
    have hle : (ofLin B k.hermitian).point hN v ≼ n′ := by
      change (𝕜 ∙ v) ≤ (ofLin B k.hermitian).perp n.val
      rw [hp]
      exact (Submodule.span_singleton_le_iff_mem _ _).2 hv
    have hself : (ofLin B k.hermitian).point hN v ≼ ((ofLin B k.hermitian).point hN v)′ := by
      change (𝕜 ∙ v) ≤ (ofLin B k.hermitian).perp (𝕜 ∙ v)
      exact (Submodule.span_singleton_le_iff_mem _ _).2 ((ofLin B k.hermitian).mem_perp_span.2 h0)
    have := hiso _ ((ofLin B k.hermitian).point_atom hN hv0) hle hself
    exact (Submodule.span_singleton_le_iff_mem _ _).1 this
  have hNc : Form.perp B (Form.perp B n.val) = n.val := by rw [← hp, ← hp]; exact n.property
  have hNn : n.val ≤ Form.perp B n.val := by rw [← hp]; exact hn
  have hXc : Form.perp B (Form.perp B x.val) = x.val := by rw [← hp, ← hp]; exact x.property
  have hyG : y.val ≤ Form.perp B n.val := by rw [← hp]; exact hyn
  -- the join is the closure of the sum
  apply Subtype.ext
  change (ofLin B k.hermitian).perp ((ofLin B k.hermitian).perp x.val ⊓
    (ofLin B k.hermitian).perp (y.val ⊓ (ofLin B k.hermitian).perp x.val)) = y.val
  rw [← (ofLin B k.hermitian).perp_sup]
  apply le_antisymm
  · -- `X + (Y ∩ X′) ≤ Y`, hence also its closure
    have hle : x.val ⊔ (y.val ⊓ (ofLin B k.hermitian).perp x.val) ≤ y.val := sup_le hxy inf_le_left
    calc (ofLin B k.hermitian).perp ((ofLin B k.hermitian).perp
          (x.val ⊔ (y.val ⊓ (ofLin B k.hermitian).perp x.val)))
        ≤ (ofLin B k.hermitian).perp ((ofLin B k.hermitian).perp y.val) :=
          (ofLin B k.hermitian).perp_anti ((ofLin B k.hermitian).perp_anti hle)
      _ = y.val := y.property
  · -- `Y ≤ X + (Y ∩ X′)`, by the projection property
    intro z hz
    obtain ⟨a, ha, hb⟩ := Form.reduction_projection k hNc hNn hiso' hXc hnx
      (le_trans hxy hyG) (hyG hz)
    apply (ofLin B k.hermitian).le_perp_perp
    rw [show z = a + (z - a) by abel]
    refine Submodule.add_mem_sup ha ⟨y.val.sub_mem hz (hxy ha), ?_⟩
    rw [hp]; exact hb

/-- **Reduction theorem** (Krein space over `ℝ` or `ℂ`). Let `n ≤ n′` in the lattice `L(E)`.
Then the following are equivalent:

* the interval `[n, n′]` is ordinary: `x ⋏ x′ = n` for all its elements, and the orthomodular
  law holds in it;
* every isotropic atom below `n′` lies below `n`;
* `n` is a maximal isotropic element.

In the Gupta–Bleuler picture: the physical propositions `[n, n′]` form an ordinary quantum
logic exactly when all vectors of length zero in the physical subspace are gauge. -/
theorem reduction_rc (k : Form.KreinSpaceStd B)
    (hN : (ofLin B k.hermitian).NonDegenerate) :
    letI := (ofLin B k.hermitian).relLattice hN
    ∀ n : (ofLin B k.hermitian).Closed, n ≼ n′ →
      (OrdinaryBetween n ↔ NoIsotropicBetween n) ∧
      (NoIsotropicBetween n ↔ MaximalIsotropic n) := by
  let _ := (ofLin B k.hermitian).relLattice hN
  have := (ofLin B k.hermitian).ac hN
  intro n hn
  refine ⟨⟨fun h ↦ (meet_compl_iff_noIsotropic hn).1 h.1, fun h ↦ ?_⟩,
    noIsotropic_iff_maximal hn⟩
  exact ⟨(meet_compl_iff_noIsotropic hn).2 h, reduction_oml_rc k hN n hn h⟩

end KreinLattice.HForm
