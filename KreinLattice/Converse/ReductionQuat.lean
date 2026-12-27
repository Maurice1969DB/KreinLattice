import KreinLattice.Converse.K2
import KreinLattice.Converse.Atoms
import KreinLattice.Converse.ReductionQuotient
import KreinLattice.Lattice.Reduction
import KreinLattice.Form.HStep6
import KreinLattice.Form.HSolerSeq
import KreinLattice.Amemiya.QuatBridge

/-!
# Reduction in a Krein space over the quaternions

The results of `KreinLattice.Converse.Reduction` and `KreinLattice.Converse.ReductionKrein`,
now for a hermitian form over `ℍ` with the Krein structure `KreinWithJ`. Let `N` be closed
with `N ≤ N′`.

## Main results

* `krein_std_ℍ`: a Krein space over `ℍ` is `E₊ ⊕ E₋` with `E₊` positive and `E₋` negative,
  both complete (the signs of `KreinWithJ` are free);
* `reduction_ℍ`: the interval `[n, n′]` is ordinary iff every isotropic atom below `n′` lies
  below `n`, iff `n` is a maximal isotropic element;
* `reduction_krein_ℍ`: the quotient `N′ / N` is again a Krein space.

The proofs follow the ones over `ℝ` and `ℂ` step by step: `M = N′ ∩ N^⊥` in the quaternionic
Hilbert space of `J`, the split `M = (M ∩ E₊) + (M ∩ E₋)`, the projection property below
`N + (M ∩ E₊)` and `N + (M ∩ E₋)`, and finally (K1), (K2) in the quotient with
Amemiya–Araki over `ℍ`.
-/

namespace KreinLattice.HForm

open Quaternion RelLattice

/-! ### Orthogonal complements inside `N′` (any division ring) -/

section General

variable {D E : Type*} [DivisionRing D] [StarRing D] [AddCommGroup E] [Module D E]
variable (B : HForm D E)

/-- Let `U, V ≤ N′` be orthogonal with `N′ = N + U + V`, and `U` without isotropic vectors.
Then `(N + U)′ = N + V`. -/
theorem perp_sup_part {N U V : Submodule D E} (hNn : N ≤ B.perp N)
    (hU : U ≤ B.perp N) (hV : V ≤ B.perp N) (hUV : ∀ u ∈ U, ∀ v ∈ V, B u v = 0)
    (hsplit : ∀ g ∈ B.perp N, ∃ n ∈ N, ∃ u ∈ U, ∃ v ∈ V, n + u + v = g)
    (hUa : ∀ u ∈ U, B u u = 0 → u = 0) : B.perp (N ⊔ U) = N ⊔ V := by
  have hUN : ∀ u ∈ U, ∀ n ∈ N, B u n = 0 := fun u hu n hn ↦ B.orth_symm.mp (hU hu n hn)
  apply le_antisymm
  · intro g hg
    obtain ⟨n, hn, u, hu, v, hv, rfl⟩ := hsplit g (B.perp_anti le_sup_left hg)
    -- `0 = B(u, n + u + v) = B(u, u)`, so `u = 0`
    have h0 : B u (n + u + v) = 0 := hg u (Submodule.mem_sup_right hu)
    rw [B.add_right, B.add_right, hUN u hu n hn, hUV u hu v hv, zero_add, add_zero] at h0
    rw [hUa u hu h0, add_zero]
    exact Submodule.add_mem_sup hn hv
  · refine sup_le (fun n hn ↦ ?_) (fun v hv ↦ ?_)
    · intro x hx
      obtain ⟨n', hn', u, hu, rfl⟩ := Submodule.mem_sup.mp hx
      rw [B.add_left, hNn hn n' hn', hUN u hu n hn, add_zero]
    · intro x hx
      obtain ⟨n', hn', u, hu, rfl⟩ := Submodule.mem_sup.mp hx
      rw [B.add_left, hV hv n' hn', hUV u hu v hv, add_zero]

end General

variable {E : Type*} [AddCommGroup E] [Module ℍ E] (B : HForm ℍ E)

/-! ### Standard signs -/

/-- **A Krein space over `ℍ` in standard form**: `E = E₊ ⊕ E₊′` with `E₊` positive definite
and complete, `E₊′` negative definite and complete. (In `KreinWithJ` the two signs are free;
with equal signs one of the parts is taken to be `0`.) -/
theorem krein_std_ℍ (hN : B.NonDegenerate) (hK : B.KreinWithJ) :
    ∃ (P : Submodule ℍ E) (_ : IsCompl P (B.perp P)),
      B.DefiniteWith P 1 ∧ B.Complete P 1 ∧
      B.DefiniteWith (B.perp P) (-1) ∧ B.Complete (B.perp P) (-1) := by
  obtain ⟨P, hC, σ, τ, hσ, hτ, hdP, hvP, hdQ, hvQ, -⟩ := hK
  have hTop : B.perp (⊤ : Submodule ℍ E) = ⊥ := by
    refine le_antisymm (fun y hy ↦ ?_) bot_le
    exact (Submodule.mem_bot ℍ).2 (hN y fun z ↦ B.orth_symm.mp (hy z Submodule.mem_top))
  have hBot : B.perp (⊥ : Submodule ℍ E) = ⊤ := by
    refine le_antisymm le_top (fun y _ m hm ↦ ?_)
    rw [(Submodule.mem_bot ℍ).mp hm, B.zero_left]
  have hbd : ∀ s : ℝ, B.DefiniteWith ⊥ s := fun s v hv hv0 ↦
    absurd ((Submodule.mem_bot ℍ).mp hv) hv0
  have hbc : ∀ s : ℝ, B.Complete ⊥ s := by
    intro s x hx _
    refine ⟨0, Submodule.zero_mem _, fun ε hε ↦ ⟨0, fun n _ ↦ ?_⟩⟩
    rw [(Submodule.mem_bot ℍ).mp (hx n), sub_zero, B.zero_left]
    simpa using hε
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
  · -- `(+, +)`: `E₊ = E`
    obtain ⟨hdT, hvT⟩ := B.whole_definite_complete hC hdP hdQ hvP hvQ
    exact ⟨⊤, by rw [hTop]; exact isCompl_top_bot, hdT, hvT,
      by rw [hTop]; exact hbd _, by rw [hTop]; exact hbc _⟩
  · exact ⟨P, hC, hdP, hvP, hdQ, hvQ⟩
  · -- `(-, +)`: `E₊ = P′`, using `P′′ = P`
    have hPg := B.closed_of_compl hC hdQ
    exact ⟨B.perp P, by rw [hPg]; exact hC.symm, hdQ, hvQ,
      by rw [hPg]; exact hdP, by rw [hPg]; exact hvP⟩
  · -- `(-, -)`: `E₊ = 0`
    obtain ⟨hdT, hvT⟩ := B.whole_definite_complete hC hdP hdQ hvP hvQ
    exact ⟨⊥, by rw [hBot]; exact isCompl_bot_top, hbd _, hbc _,
      by rw [hBot]; exact hdT, by rw [hBot]; exact hvT⟩

/-- **Definition 4.2 of the paper gives the formulation with `J`, over `ℍ`.** If `E = P ⊕ P′`
with `P` positive definite and complete and `P′` negative definite and complete, then `E` has
the Krein structure `KreinWithJ`: the associated Hilbert space of Section 4 of the paper. This
is the converse of `krein_std_ℍ`. -/
theorem kreinWithJ_of_std_ℍ {P : Submodule ℍ E} (hC : IsCompl P (B.perp P))
    (hdP : B.DefiniteWith P 1) (hvP : B.Complete P 1)
    (hdQ : B.DefiniteWith (B.perp P) (-1)) (hvQ : B.Complete (B.perp P) (-1)) :
    B.KreinWithJ := by
  -- The two signs are `+1` on `P` and `-1` on `P′`.
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have h2 : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  -- The `J`-inner product is positive definite and complete.
  obtain ⟨hd, hv⟩ := B.formJ_hilbert hC h1 hdP hvP hdQ hvQ
  -- `M′ = (JM)^⊥` and `M′′ = M^⊥⊥` hold for any choice of signs.
  exact ⟨P, hC, 1, -1, h1, h2, hdP, hvP, hdQ, hvQ, hd, hv,
    B.perp_eq_map hC h1 h2, B.closed_eq hC h1 h2⟩

/-- **Over `ℍ` the formulation with `J` is equivalent to Definition 4.2 of the paper.** For a
non-degenerate form, `KreinWithJ` holds exactly when `E = P ⊕ P′` with `P` positive definite
and complete and `P′` negative definite and complete. -/
theorem kreinWithJ_iff_std_ℍ (hN : B.NonDegenerate) :
    B.KreinWithJ ↔ ∃ (P : Submodule ℍ E) (_ : IsCompl P (B.perp P)),
      B.DefiniteWith P 1 ∧ B.Complete P 1 ∧
      B.DefiniteWith (B.perp P) (-1) ∧ B.Complete (B.perp P) (-1) :=
  ⟨B.krein_std_ℍ hN, fun ⟨_, hC, hdP, hvP, hdQ, hvQ⟩ ↦ B.kreinWithJ_of_std_ℍ hC hdP hvP hdQ hvQ⟩

/-! ### The Hilbert space of `J` and the subspace `M = N′ ∩ N^⊥` -/

section Core

variable {P : Submodule ℍ E} (hC : IsCompl P (B.perp P))
  (hdP : B.DefiniteWith P 1) (hvP : B.Complete P 1)
  (hdQ : B.DefiniteWith (B.perp P) (-1)) (hvQ : B.Complete (B.perp P) (-1))

include hdP hvP hdQ hvQ in
/-- In the Hilbert space of `J`, only `0` has length zero. -/
theorem formJ_self_eq_zero {v : E} (h0 : B.formJ hC 1 (-1) v v = 0) : v = 0 := by
  obtain ⟨hFd, -⟩ := B.formJ_hilbert hC (Or.inl rfl) hdP hvP hdQ hvQ
  by_contra hv0
  have := hFd v Submodule.mem_top hv0
  rw [h0] at this
  simp at this

include hdP hvP hdQ hvQ in
/-- **Projection theorem in the Hilbert space of `J`**: for a closed `Y`, every `w` is `a + b`
with `a ∈ Y` and `b ⊥ Y`. -/
theorem hilbert_projection {Y : Submodule ℍ E}
    (hY : (B.formJ hC 1 (-1)).perp ((B.formJ hC 1 (-1)).perp Y) = Y) (w : E) :
    ∃ a ∈ Y, w - a ∈ (B.formJ hC 1 (-1)).perp Y := by
  obtain ⟨hFd, hFv⟩ := B.formJ_hilbert hC (Or.inl rfl) hdP hvP hdQ hvQ
  have hCtop : IsCompl (⊤ : Submodule ℍ E) ((B.formJ hC 1 (-1)).perp ⊤) := by
    have : (B.formJ hC 1 (-1)).perp (⊤ : Submodule ℍ E) = ⊥ := by
      refine le_antisymm (fun y hy ↦ ?_) bot_le
      exact (Submodule.mem_bot ℍ).2 (B.formJ_self_eq_zero hC hdP hvP hdQ hvQ
        (hy y Submodule.mem_top))
    rw [this]; exact isCompl_top_bot
  exact (B.formJ hC 1 (-1)).projection_ℍ hCtop one_ne_zero hFd hFv Y hY le_top w
    Submodule.mem_top

/-- `M = N′ ∩ N^⊥`: the vectors of `N′` that are orthogonal to `N` in the Hilbert space of
`J`. It represents the quotient `N′ / N`. -/
noncomputable def redM (N : Submodule ℍ E) : Submodule ℍ E :=
  B.perp N ⊓ (B.formJ hC 1 (-1)).perp N

/-- `J` maps `M` to itself. -/
theorem jOp_mem_redM {N : Submodule ℍ E} {m : E} (hm : m ∈ B.redM hC N) :
    B.jOp hC 1 (-1) m ∈ B.redM hC N := by
  obtain ⟨hm1, hm2⟩ := hm
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · -- `B(n, Jm) = B(Jn, m) = ⟨n, m⟩_J = 0`
    rw [← B.jOp_selfAdjoint]
    exact hm2 n hn
  · -- `⟨n, Jm⟩_J = B(Jn, Jm) = B(JJn, m) = B(n, m) = 0`
    change B (B.jOp hC 1 (-1) n) (B.jOp hC 1 (-1) m) = 0
    rw [← B.jOp_selfAdjoint, B.jOp_jOp hC (Or.inl rfl) (Or.inr rfl)]
    exact hm1 n hn

include hdP hvP hdQ hvQ in
/-- `M ∩ N = 0`. -/
theorem redM_disjoint {N : Submodule ℍ E} {v : E} (hv : v ∈ B.redM hC N) (hvN : v ∈ N) :
    v = 0 :=
  B.formJ_self_eq_zero hC hdP hvP hdQ hvQ (hv.2 v hvN)

include hdP hvP hdQ hvQ in
/-- `N′ = N + M` for a closed `N ≤ N′` (project on `N` in the Hilbert space). -/
theorem perp_le_sup_redM {N : Submodule ℍ E} (hNc : B.perp (B.perp N) = N)
    (hNn : N ≤ B.perp N) : B.perp N ≤ N ⊔ B.redM hC N := by
  intro g hg
  have hNF : (B.formJ hC 1 (-1)).perp ((B.formJ hC 1 (-1)).perp N) = N := by
    rw [← B.closed_eq hC (Or.inl rfl) (Or.inr rfl), hNc]
  obtain ⟨n, hn, hgn⟩ := B.hilbert_projection hC hdP hvP hdQ hvQ hNF g
  have : g = n + (g - n) := by abel
  rw [this]
  exact Submodule.add_mem_sup hn ⟨(B.perp N).sub_mem hg (hNn hn), hgn⟩

/-- `M` is closed in the Hilbert space: `M = (JN + N)^⊥`. -/
theorem redM_closed (N : Submodule ℍ E) :
    (B.formJ hC 1 (-1)).perp ((B.formJ hC 1 (-1)).perp (B.redM hC N)) = B.redM hC N := by
  have : B.redM hC N = (B.formJ hC 1 (-1)).perp (N.map (B.jOp hC 1 (-1)) ⊔ N) := by
    unfold redM
    rw [(B.formJ hC 1 (-1)).perp_sup, ← B.perp_eq_map hC (Or.inl rfl) (Or.inr rfl)]
  rw [this, perp_perp_perp]

/-- `M ∩ W` is closed in the Hilbert space, for a closed `W`. -/
theorem redM_inf_closed (N : Submodule ℍ E) {W : Submodule ℍ E}
    (hW : B.perp (B.perp W) = W) :
    (B.formJ hC 1 (-1)).perp ((B.formJ hC 1 (-1)).perp (B.redM hC N ⊓ W)) =
      B.redM hC N ⊓ W := by
  have hWF : (B.formJ hC 1 (-1)).perp ((B.formJ hC 1 (-1)).perp W) = W := by
    rw [← B.closed_eq hC (Or.inl rfl) (Or.inr rfl), hW]
  exact (B.formJ hC 1 (-1)).inf_closed ⟨B.redM hC N, B.redM_closed hC N⟩ ⟨W, hWF⟩

include hdP hvP hdQ hvQ in
/-- **Projection, core step.** Let `M₀ ≤ M` be closed in the Hilbert space with `J = s` on
`M₀` (`s ≠ 0` real). Then for a closed `X` with `N ≤ X ≤ N + M₀` and `z ∈ N′` there is
`a ∈ X` with `z − a ⊥ X`. -/
theorem projection_core {N M₀ : Submodule ℍ E} (hNn : N ≤ B.perp N)
    (hM₀ : M₀ ≤ B.redM hC N)
    (hM₀c : (B.formJ hC 1 (-1)).perp ((B.formJ hC 1 (-1)).perp M₀) = M₀)
    {s : ℝ} (hs : s ≠ 0) (hJ : ∀ m ∈ M₀, B.jOp hC 1 (-1) m = (s : ℍ) • m)
    {X : Submodule ℍ E} (hX : B.perp (B.perp X) = X) (hNX : N ≤ X) (hXA : X ≤ N ⊔ M₀)
    {z : E} (hz : z ∈ B.perp N) : ∃ a ∈ X, z - a ∈ B.perp X := by
  have hs' : (s : ℍ) ≠ 0 := fun h ↦
    hs (Quaternion.coe_injective (h.trans Quaternion.coe_zero.symm))
  have hXF : (B.formJ hC 1 (-1)).perp ((B.formJ hC 1 (-1)).perp X) = X := by
    rw [← B.closed_eq hC (Or.inl rfl) (Or.inr rfl), hX]
  have hXM : (B.formJ hC 1 (-1)).perp ((B.formJ hC 1 (-1)).perp (X ⊓ M₀)) = X ⊓ M₀ :=
    (B.formJ hC 1 (-1)).inf_closed ⟨X, hXF⟩ ⟨M₀, hM₀c⟩
  have hXG : X ≤ B.perp N := hXA.trans (sup_le hNn (hM₀.trans inf_le_left))
  -- project `z` on `X ∩ M₀`
  obtain ⟨a, ha, hza⟩ := B.hilbert_projection hC hdP hvP hdQ hvQ hXM z
  refine ⟨a, ha.1, fun x hx ↦ ?_⟩
  -- write `x = n + m` with `n ∈ N` and `m ∈ X ∩ M₀`
  obtain ⟨n, hn, m, hm, rfl⟩ := Submodule.mem_sup.mp (hXA hx)
  have hmX : m ∈ X := by simpa using X.sub_mem hx (hNX hn)
  have hzaG : z - a ∈ B.perp N := (B.perp N).sub_mem hz (hXG ha.1)
  have e1 : B n (z - a) = 0 := hzaG n hn
  have e0 : B (B.jOp hC 1 (-1) m) (z - a) = 0 := hza m ⟨hmX, hm⟩
  have e2 : B m (z - a) = 0 := by
    rw [hJ m hm, B.smul_left] at e0
    exact (mul_eq_zero.1 e0).resolve_left hs'
  rw [B.add_left, e1, e2, add_zero]

include hdQ in
/-- `m + Jm ∈ E₊` and `m − Jm ∈ E₋`. -/
theorem add_jOp_mem (m : E) :
    m + B.jOp hC 1 (-1) m ∈ P ∧ m - B.jOp hC 1 (-1) m ∈ B.perp P := by
  have hPg : B.perp (B.perp P) = P := B.closed_of_compl hC hdQ
  constructor
  · refine hPg.le (fun q hq ↦ ?_)
    have hJq := B.jOp_P' hC 1 (-1) hq
    rw [B.add_right, ← B.jOp_selfAdjoint, hJq, B.smul_left]
    simp
  · intro p hp
    have hJp := B.jOp_P hC 1 (-1) hp
    rw [B.sub_right, ← B.jOp_selfAdjoint, hJp, B.smul_left]
    simp

include hdQ in
/-- `M = (M ∩ E₊) + (M ∩ E₋)`: the two parts of `m` are `(m ± Jm)/2`. -/
theorem redM_split {N : Submodule ℍ E} {m : E} (hm : m ∈ B.redM hC N) :
    ∃ a ∈ B.redM hC N ⊓ P, ∃ c ∈ B.redM hC N ⊓ B.perp P, a + c = m := by
  have hJm := B.jOp_mem_redM hC hm
  obtain ⟨h1, h2⟩ := B.add_jOp_mem hC hdQ m
  refine ⟨(2⁻¹ : ℍ) • (m + B.jOp hC 1 (-1) m),
    ⟨Submodule.smul_mem _ _ (add_mem hm hJm), Submodule.smul_mem _ _ h1⟩,
    (2⁻¹ : ℍ) • (m - B.jOp hC 1 (-1) m),
    ⟨Submodule.smul_mem _ _ (sub_mem hm hJm), Submodule.smul_mem _ _ h2⟩, ?_⟩
  have : m + B.jOp hC 1 (-1) m + (m - B.jOp hC 1 (-1) m) = (2 : ℍ) • m := by
    rw [two_smul]; abel
  have h2 : (2 : ℍ) ≠ 0 := by
    intro h
    have h' := congrArg (fun q : ℍ ↦ q.re) h
    norm_num at h'
  rw [← smul_add, this, smul_smul, inv_mul_cancel₀ h2, one_smul]

end Core

/-! ### The projection property -/

/-- **Projection property in `N′` modulo `N`, over `ℍ`.** If every isotropic vector of `N′`
lies in `N`, then for every closed `X` with `N ≤ X ≤ N′` and every `z ∈ N′` there is `a ∈ X`
with `z − a ⊥ X`. -/
theorem reduction_projection_ℍ (hN : B.NonDegenerate) (hK : B.KreinWithJ)
    {N : Submodule ℍ E} (hNc : B.perp (B.perp N) = N) (hNn : N ≤ B.perp N)
    (hiso : ∀ v ∈ B.perp N, B v v = 0 → v ∈ N)
    {X : Submodule ℍ E} (hX : B.perp (B.perp X) = X) (hNX : N ≤ X) (hXG : X ≤ B.perp N)
    {z : E} (hz : z ∈ B.perp N) : ∃ a ∈ X, z - a ∈ B.perp X := by
  obtain ⟨P, hC, hdP, hvP, hdQ, hvQ⟩ := B.krein_std_ℍ hN hK
  -- `M` has no isotropic vectors, so `B` is positive or negative definite on `M`
  have hMa : ∀ v ∈ B.redM hC N, B v v = 0 → v = 0 := fun v hv h0 ↦
    B.redM_disjoint hC hdP hvP hdQ hvQ hv (hiso v hv.1 h0)
  -- hence `J = s` on `M`, with `s = ±1`
  have hs : ∃ s : ℝ, s ≠ 0 ∧ ∀ m ∈ B.redM hC N, B.jOp hC 1 (-1) m = (s : ℍ) • m := by
    rcases B.definite_of_anisotropic hMa with hpos | hneg
    · -- positive on `M`: `q = m − Jm` lies in `M ∩ E₋`, so `q = 0`
      refine ⟨1, one_ne_zero, fun m hm ↦ ?_⟩
      have hq : m - B.jOp hC 1 (-1) m ∈ B.redM hC N :=
        sub_mem hm (B.jOp_mem_redM hC hm)
      have hqQ := (B.add_jOp_mem hC hdQ m).2
      have hq0 : m - B.jOp hC 1 (-1) m = 0 := by
        by_contra hne
        have ha := hpos _ hq hne
        have hb := hdQ _ hqQ hne
        linarith
      rw [Quaternion.coe_one, one_smul]
      exact (sub_eq_zero.mp hq0).symm
    · -- negative on `M`: `c = m + Jm` lies in `M ∩ E₊`, so `c = 0`
      refine ⟨-1, by norm_num, fun m hm ↦ ?_⟩
      have hc : m + B.jOp hC 1 (-1) m ∈ B.redM hC N :=
        add_mem hm (B.jOp_mem_redM hC hm)
      have hcP := (B.add_jOp_mem hC hdQ m).1
      have hc0 : m + B.jOp hC 1 (-1) m = 0 := by
        by_contra hne
        have ha := hneg _ hc hne
        have hb := hdP _ hcP hne
        linarith
      rw [eq_neg_of_add_eq_zero_right hc0]
      simp
  obtain ⟨s, hs0, hsM⟩ := hs
  exact B.projection_core hC hdP hvP hdQ hvQ hNn le_rfl (B.redM_closed hC N) hs0 hsM hX hNX
    (hXG.trans (B.perp_le_sup_redM hC hdP hvP hdQ hvQ hNc hNn)) hz

/-- **The two halves of `N′ / N`, as subspaces of `E`** (over `ℍ`). There are `A` and `C`
between `N` and `N′` with `A′ = C`, `C′ = A`, `A ∩ C ≤ N`, and the projection property below
`A` and below `C`. -/
theorem reduction_parts_ℍ (hN : B.NonDegenerate) (hK : B.KreinWithJ)
    {N : Submodule ℍ E} (hNc : B.perp (B.perp N) = N) (hNn : N ≤ B.perp N) :
    ∃ A C : Submodule ℍ E, N ≤ A ∧ A ≤ B.perp N ∧ N ≤ C ∧ C ≤ B.perp N ∧
      B.perp A = C ∧ B.perp C = A ∧ A ⊓ C ≤ N ∧
      (∀ X : Submodule ℍ E, B.perp (B.perp X) = X → N ≤ X → X ≤ A →
        ∀ z ∈ B.perp N, ∃ a ∈ X, z - a ∈ B.perp X) ∧
      (∀ X : Submodule ℍ E, B.perp (B.perp X) = X → N ≤ X → X ≤ C →
        ∀ z ∈ B.perp N, ∃ a ∈ X, z - a ∈ B.perp X) := by
  obtain ⟨P, hC, hdP, hvP, hdQ, hvQ⟩ := B.krein_std_ℍ hN hK
  have hPg : B.perp (B.perp P) = P := B.closed_of_compl hC hdQ
  -- the two parts of `M`
  have hU : B.redM hC N ⊓ P ≤ B.perp N := inf_le_left.trans inf_le_left
  have hV : B.redM hC N ⊓ B.perp P ≤ B.perp N := inf_le_left.trans inf_le_left
  have hUV : ∀ u ∈ B.redM hC N ⊓ P, ∀ v ∈ B.redM hC N ⊓ B.perp P, B u v = 0 :=
    fun u hu v hv ↦ hv.2 u hu.2
  have hVU : ∀ v ∈ B.redM hC N ⊓ B.perp P, ∀ u ∈ B.redM hC N ⊓ P, B v u = 0 :=
    fun v hv u hu ↦ B.orth_symm.mp (hUV u hu v hv)
  have hsplit : ∀ g ∈ B.perp N, ∃ n ∈ N, ∃ u ∈ B.redM hC N ⊓ P,
      ∃ v ∈ B.redM hC N ⊓ B.perp P, n + u + v = g := by
    intro g hg
    obtain ⟨n, hn, m, hm, rfl⟩ :=
      Submodule.mem_sup.mp (B.perp_le_sup_redM hC hdP hvP hdQ hvQ hNc hNn hg)
    obtain ⟨u, hu, v, hv, rfl⟩ := B.redM_split hC hdQ hm
    exact ⟨n, hn, u, hu, v, hv, by abel⟩
  have hsplit' : ∀ g ∈ B.perp N, ∃ n ∈ N, ∃ v ∈ B.redM hC N ⊓ B.perp P,
      ∃ u ∈ B.redM hC N ⊓ P, n + v + u = g := by
    intro g hg
    obtain ⟨n, hn, u, hu, v, hv, rfl⟩ := hsplit g hg
    exact ⟨n, hn, v, hv, u, hu, by abel⟩
  have hUa : ∀ u ∈ B.redM hC N ⊓ P, B u u = 0 → u = 0 :=
    fun u hu h ↦ B.aniso_of_definite hdP u hu.2 h
  have hVa : ∀ v ∈ B.redM hC N ⊓ B.perp P, B v v = 0 → v = 0 :=
    fun v hv h ↦ B.aniso_of_definite hdQ v hv.2 h
  have hAC := B.perp_sup_part hNn hU hV hUV hsplit hUa
  have hCA := B.perp_sup_part hNn hV hU hVU hsplit' hVa
  refine ⟨N ⊔ B.redM hC N ⊓ P, N ⊔ B.redM hC N ⊓ B.perp P, le_sup_left, sup_le hNn hU,
    le_sup_left, sup_le hNn hV, hAC, hCA, ?_, ?_, ?_⟩
  · -- `A ∩ C = A ∩ A′ ≤ N`: for `g = n + u` orthogonal to `u`, `B(u, u) = 0`
    rintro g ⟨hgA, hgC⟩
    rw [← hAC] at hgC
    obtain ⟨n, hn, u, hu, rfl⟩ := Submodule.mem_sup.mp hgA
    have h0 : B u (n + u) = 0 := hgC u (Submodule.mem_sup_right hu)
    have hun : B u n = 0 := B.orth_symm.mp (hU hu n hn)
    rw [B.add_right, hun, zero_add] at h0
    rw [hUa u hu h0, add_zero]
    exact hn
  · -- below `A`: `J = 1` on `M ∩ E₊`
    intro X hX hNX hXA z hz
    exact B.projection_core hC hdP hvP hdQ hvQ hNn inf_le_left
      (B.redM_inf_closed hC N hPg) one_ne_zero (fun m hm ↦ B.jOp_P hC 1 (-1) hm.2)
      hX hNX hXA hz
  · -- below `C`: `J = −1` on `M ∩ E₋`
    intro X hX hNX hXC z hz
    exact B.projection_core hC hdP hvP hdQ hvQ hNn inf_le_left
      (B.redM_inf_closed hC N (B.perp_perp_perp P)) (s := -1) (by norm_num)
      (fun m hm ↦ B.jOp_P' hC 1 (-1) hm.2) hX hNX hXC hz

/-! ### The lattice statements -/

/-- **The orthomodular law in the interval `[n, n′]`** of the lattice of a Krein space over
`ℍ`, if every isotropic atom below `n′` lies below `n`. -/
theorem reduction_oml_ℍ (hN : B.NonDegenerate) (hK : B.KreinWithJ) :
    letI := B.relLattice hN
    ∀ n : B.Closed, n ≼ n′ → NoIsotropicBetween n → OMLbetween n := by
  let _ := B.relLattice hN
  intro n hn hiso x y hnx hxy hyn
  -- the condition on atoms, in vectors
  have hiso' : ∀ v ∈ B.perp n.val, B v v = 0 → v ∈ n.val := by
    intro v hv h0
    by_cases hv0 : v = 0
    · rw [hv0]; exact n.val.zero_mem
    have hle : B.point hN v ≼ n′ := by
      change (ℍ ∙ v) ≤ B.perp n.val
      exact (Submodule.span_singleton_le_iff_mem _ _).2 hv
    have hself : B.point hN v ≼ (B.point hN v)′ := by
      change (ℍ ∙ v) ≤ B.perp (ℍ ∙ v)
      exact (Submodule.span_singleton_le_iff_mem _ _).2 (B.mem_perp_span.2 h0)
    have := hiso _ (B.point_atom hN hv0) hle hself
    exact (Submodule.span_singleton_le_iff_mem _ _).1 this
  have hyG : y.val ≤ B.perp n.val := hyn
  -- the join is the closure of the sum
  apply Subtype.ext
  change B.perp (B.perp x.val ⊓ B.perp (y.val ⊓ B.perp x.val)) = y.val
  rw [← B.perp_sup]
  apply le_antisymm
  · -- `X + (Y ∩ X′) ≤ Y`, hence also its closure
    have hle : x.val ⊔ (y.val ⊓ B.perp x.val) ≤ y.val := sup_le hxy inf_le_left
    calc B.perp (B.perp (x.val ⊔ (y.val ⊓ B.perp x.val))) ≤ B.perp (B.perp y.val) :=
          B.perp_anti (B.perp_anti hle)
      _ = y.val := y.property
  · -- `Y ≤ X + (Y ∩ X′)`, by the projection property
    intro z hz
    obtain ⟨a, ha, hb⟩ := B.reduction_projection_ℍ hN hK n.property hn hiso' x.property hnx
      (le_trans hxy hyG) (hyG hz)
    apply B.le_perp_perp
    rw [show z = a + (z - a) by abel]
    exact Submodule.add_mem_sup ha ⟨y.val.sub_mem hz (hxy ha), hb⟩

/-- **Reduction theorem over `ℍ`.** Let `n ≤ n′` in the lattice `L(E)` of a Krein space over
the quaternions. Then the following are equivalent:

* the interval `[n, n′]` is ordinary: `x ⋏ x′ = n` for all its elements, and the orthomodular
  law holds in it;
* every isotropic atom below `n′` lies below `n`;
* `n` is a maximal isotropic element. -/
theorem reduction_ℍ (hN : B.NonDegenerate) (hK : B.KreinWithJ) :
    letI := B.relLattice hN
    ∀ n : B.Closed, n ≼ n′ →
      (OrdinaryBetween n ↔ NoIsotropicBetween n) ∧
      (NoIsotropicBetween n ↔ MaximalIsotropic n) := by
  let _ := B.relLattice hN
  have := B.ac hN
  intro n hn
  refine ⟨⟨fun h ↦ (meet_compl_iff_noIsotropic hn).1 h.1, fun h ↦ ?_⟩,
    noIsotropic_iff_maximal hn⟩
  exact ⟨(meet_compl_iff_noIsotropic hn).2 h, B.reduction_oml_ℍ hN hK n hn h⟩

/-! ### The quotient is a Krein space -/

/-- **The quotient of a Krein space over `ℍ` is a Krein space.** For a closed `N ≤ N′`, the
quotient `N′ / N` with the form induced by `B` has the Krein structure `KreinWithJ`: (K1) and
(K2) hold in it (`redForm_k1k2`), and Amemiya–Araki over `ℍ` gives completeness. -/
theorem reduction_krein_ℍ (hN : B.NonDegenerate) (hK : B.KreinWithJ)
    {N : Submodule ℍ E} (hNc : B.perp (B.perp N) = N) (hNn : N ≤ B.perp N) :
    (B.redForm N).KreinWithJ := by
  obtain ⟨A, C, hNA, hAG, hNC, hCG, hAC, hCA, hKK, hpA, hpC⟩ :=
    B.reduction_parts_ℍ hN hK hNc hNn
  obtain ⟨hPc, hK1, hOA, hOC⟩ := B.redForm_k1k2 N hNn hNA hAG hNC hCG hAC hCA hKK
    (fun X hX hNX hXA z hz ↦ hpA X hX hNX hXA z (hAG hz))
    (fun X hX hNX hXC z hz ↦ hpC X hX hNX hXC z (hCG hz))
  exact krein_of_soler (B.redForm_nonDegenerate N hNc) hPc hK1 hOA hOC (soler_complete_ℍ _)

end KreinLattice.HForm
