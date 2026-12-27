import KreinLattice.Points.Exchange
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Finitely many points: the exchange rule for lines is automatic

This file is not part of the paper. `Points/Counterexample.lean` gives an infinite set of points in
which points are closed and every line meets every hyperplane `p⊥`, but the exchange rule for
lines fails. Here we show that this cannot happen with finitely many points.

## Main results

* `lineExchange_of_finite`: if `X` is finite, `PointsClosed` and `MeetsHyperplanes` imply
  `LineExchange`;
* `exchange_of_finite`: hence they imply the exchange rule for all closed sets;
* `exchange_iff_of_finite`: for finite `X` with closed points, the exchange rule is equivalent to
  `MeetsHyperplanes`.

## The proof

Call the maximal sets among the `F ∩ q⊥ ≠ F` the *hyperplanes* of a closed set `F` (`Hyp`).

1. `no_chain`: a hyperplane section `Q ∩ u⊥` that is not empty is never two steps below `Q`.
2. `card_le_of_nonincident`: a counting argument in the style of de Bruijn and Erdős.
3. `ncard_le_ncard_hyp`: a closed set `F` has at least as many hyperplanes as points.
4. If `p` is not orthogonal to `c`, then `p⊥` has at most as many hyperplanes as `c⊥` has points
   (`hyp_subset_image`). With 3, used for `p` and for `c`, all these numbers are equal. This forces
   every line through `p` to be a minimal one, which is the exchange rule for lines.
-/

namespace KreinLattice

namespace Points

variable {X : Type*} {r : X → X → Prop}

/-- `x` lies in the hyperplane `u⊥` iff `u ⊥ x`. -/
theorem mem_perp_singleton {u x : X} : x ∈ perp r {u} ↔ r u x := by
  simp [perp]

/-- If points are closed, two distinct points are separated by a hyperplane: some `x` is
orthogonal to `a` but not to `b`. -/
theorem exists_sep (h0 : PointsClosed r) {a b : X} (hab : a ≠ b) : ∃ x, r a x ∧ ¬ r x b := by
  by_contra h
  push Not at h
  have hb : b ∈ cl r {a} := fun x hx => h x (mem_perp_singleton.mp hx)
  rw [h0 a] at hb
  exact hab (Set.mem_singleton_iff.mp hb).symm

/-- The intersection of two closed sets is closed. -/
theorem cl_inter (hs : Sym r) {A B : Set X} (hA : cl r A = A) (hB : cl r B = B) :
    cl r (A ∩ B) = A ∩ B := by
  apply Set.Subset.antisymm _ (subset_cl hs _)
  intro x hx
  exact ⟨hA ▸ cl_mono r Set.inter_subset_left hx, hB ▸ cl_mono r Set.inter_subset_right hx⟩

/-- The points `a` and `b` lie on the line through them. -/
theorem left_mem_line (hs : Sym r) (a b : X) : a ∈ cl r {a, b} :=
  subset_cl hs _ (Set.mem_insert _ _)

/-! ### Step 1: no long chains -/

/-- **Step 1.** Let `X` be finite. There are no closed sets `D ⊊ A ⊊ Q`, with `D` not empty, such
that `D` is the hyperplane section `Q ∩ u⊥`. The proof takes an example with `D` as small as
possible. -/
theorem no_chain [Finite X] (hs : Sym r) (h0 : PointsClosed r) (hH : MeetsHyperplanes r) (u : X)
    (D A Q : Set X) (hA : cl r A = A) (hQ : cl r Q = Q) (hDA : D ⊆ A) (hAQ : A ⊆ Q)
    (hDA' : D ≠ A) (hAQ' : A ≠ Q) (hne : D.Nonempty) (hu : Q ∩ perp r {u} = D) : False := by
  induction hn : D.ncard using Nat.strong_induction_on generalizing D A Q with
  | _ n ih =>
  obtain ⟨a, haA, haD⟩ := Set.exists_of_ssubset (hDA.ssubset_of_ne hDA')
  obtain ⟨t, htQ, htA⟩ := Set.exists_of_ssubset (hAQ.ssubset_of_ne hAQ')
  -- (1) A point orthogonal to `t` and to some `b ∈ A \ D` is orthogonal to all of `D`:
  -- otherwise cutting `D`, `A`, `Q` with `x⊥` gives an example with a smaller `D`.
  have h1 : ∀ x, r x t → ∀ b ∈ A, b ∉ D → r x b → ∀ e ∈ D, r x e := by
    intro x hxt b hbA hbD hxb e heD
    by_contra hxe
    have hc : cl r (perp r {x}) = perp r {x} := cl_perp hs _
    refine ih (D ∩ perp r {x}).ncard ?_ (D ∩ perp r {x}) (A ∩ perp r {x}) (Q ∩ perp r {x})
      (cl_inter hs hA hc) (cl_inter hs hQ hc) (Set.inter_subset_inter_left _ hDA)
      (Set.inter_subset_inter_left _ hAQ) ?_ ?_ ?_ ?_ rfl
    · rw [← hn]
      apply Set.ncard_lt_ncard _ (Set.toFinite _)
      exact ⟨Set.inter_subset_left, fun h => hxe (mem_perp_singleton.mp (h heD).2)⟩
    · intro h
      have hb : b ∈ A ∩ perp r {x} := ⟨hbA, mem_perp_singleton.mpr hxb⟩
      rw [← h] at hb
      exact hbD hb.1
    · intro h
      have ht : t ∈ Q ∩ perp r {x} := ⟨htQ, mem_perp_singleton.mpr hxt⟩
      rw [← h] at ht
      exact htA ht.1
    · -- The line through `b` and `t` meets `u⊥`.
      obtain ⟨g, hg, hgu⟩ := hH b t u (fun h => htA (h ▸ hbA))
      refine ⟨g, ?_, line_subset hc (mem_perp_singleton.mpr hxb) (mem_perp_singleton.mpr hxt) hg⟩
      rw [← hu]
      exact ⟨line_subset hQ (hAQ hbA) htQ hg, mem_perp_singleton.mpr (hs _ _ hgu)⟩
    · rw [← hu]
      exact Set.inter_right_comm _ _ _
  -- (2) Every line through `a` and a point `e` of `D` contains a second point of `D`.
  have h2 : ∀ e ∈ D, ∃ e' ∈ D, e' ≠ e ∧ e' ∈ cl r {a, e} := by
    intro e heD
    obtain ⟨x, htx, hxe⟩ := exists_sep h0 (fun h : t = e => htA (h ▸ hDA heD))
    obtain ⟨g, hg, hgx⟩ := hH a e x (fun h => haD (h ▸ heD))
    refine ⟨g, ?_, fun h => hxe (h ▸ hs _ _ hgx), hg⟩
    by_contra hgD
    exact hxe (h1 x (hs _ _ htx) g (line_subset hA haA (hDA heD) hg) hgD (hs _ _ hgx) e heD)
  -- (3) Choose `e ∈ D` such that the line through `a` and `e` has as few points as possible.
  obtain ⟨e, heD, hmin⟩ :=
    Set.exists_min_image D (fun e => (cl r {a, e}).ncard) (Set.toFinite _) hne
  obtain ⟨e', he'D, hne', he'⟩ := h2 e heD
  obtain ⟨w, haw, hwe⟩ := exists_sep h0 (fun h : a = e => haD (h ▸ heD))
  -- The line through `e` and `e'` meets `w⊥` in a point `g` of `D`.
  obtain ⟨g, hg, hgw⟩ := hH e e' w hne'.symm
  have hDc : cl r D = D := by
    rw [← hu]
    exact cl_inter hs hQ (cl_perp hs _)
  have hgD : g ∈ D := line_subset hDc heD he'D hg
  have hel : e ∈ cl r {a, e} := subset_cl hs _ (by simp)
  have hgl : g ∈ cl r {a, e} := line_subset (cl_cl hs _) hel he' hg
  -- The line through `a` and `g` is smaller: it lies in `w⊥`, so it does not contain `e`.
  have hlt : (cl r {a, g}).ncard < (cl r {a, e}).ncard := by
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    refine ⟨line_subset (cl_cl hs _) (left_mem_line hs a e) hgl, fun h => hwe ?_⟩
    exact mem_perp_singleton.mp (line_subset (cl_perp hs {w}) (mem_perp_singleton.mpr (hs _ _ haw))
      (mem_perp_singleton.mpr (hs _ _ hgw)) (h hel))
  exact absurd (hmin g hgD) (not_le.mpr hlt)

/-! ### Step 2: counting -/

open Finset in
/-- **Step 2**, the counting argument of de Bruijn and Erdős (in the form of Motzkin and Conway).
`V` is a finite set of points and `B` a finite set of blocks. Suppose that for every point `u`
outside a block `G`, there are at least as many blocks through `u` as points on `G`. Suppose
also that no block contains all points, and that some block is not empty. Then there are at least
as many blocks as points. -/
theorem card_le_of_nonincident {α β : Type*} (V : Finset α) (B : Finset β) (I : α → β → Prop)
    [∀ a b, Decidable (I a b)]
    (h : ∀ u ∈ V, ∀ G ∈ B, ¬ I u G → #{a ∈ V | I a G} ≤ #{H ∈ B | I u H})
    (hprop : ∀ G ∈ B, ∃ u ∈ V, ¬ I u G) (hex : ∃ G ∈ B, 0 < #{a ∈ V | I a G}) : #V ≤ #B := by
  by_contra hlt
  push Not at hlt
  -- `k G` is the number of points on `G`, and `d u` the number of blocks through `u`.
  set k : β → ℕ := fun G => #{a ∈ V | I a G} with hk
  set d : α → ℕ := fun u => #{H ∈ B | I u H} with hd
  have hkV : ∀ G, #{a ∈ V | ¬ I a G} + k G = #V := fun G => by
    rw [add_comm]; exact card_filter_add_card_filter_not _
  have hdB : ∀ u, #{H ∈ B | ¬ I u H} + d u = #B := fun u => by
    rw [add_comm]; exact card_filter_add_card_filter_not _
  have hVQ : (#B : ℚ) < #V := by exact_mod_cast hlt
  -- The two weights of a pair `u ∉ G`.
  let f : α → β → ℚ := fun _ G => k G / (#V - k G)
  let g : α → β → ℚ := fun u _ => d u / (#B - d u)
  have hpos : ∀ u ∈ V, ∀ G ∈ B, ¬ I u G → (0 : ℚ) < #B - d u := by
    intro u _ G hG hI
    have : 0 < #{H ∈ B | ¬ I u H} := card_pos.mpr ⟨G, mem_filter.mpr ⟨hG, hI⟩⟩
    have h' : d u < #B := by have := hdB u; omega
    have : (d u : ℚ) < #B := by exact_mod_cast h'
    linarith
  have hle : ∀ u ∈ V, ∀ G ∈ B, ¬ I u G → f u G ≤ g u G := by
    intro u hu G hG hI
    have h1 : (k G : ℚ) ≤ d u := by exact_mod_cast h u hu G hG hI
    have h2 := hpos u hu G hG hI
    exact div_le_div₀ (by positivity) h1 h2 (by linarith)
  -- Summing the first weight over all pairs gives the sum of the `k G`.
  have hf : ∑ G ∈ B, ∑ u ∈ V with ¬ I u G, f u G = ∑ G ∈ B, (k G : ℚ) := by
    refine sum_congr rfl fun G hG => ?_
    obtain ⟨u, hu, hI⟩ := hprop G hG
    have h1 : ((#{a ∈ V | ¬ I a G} : ℕ) : ℚ) = #V - k G := by
      rw [← hkV G]; push_cast; ring
    have h2 : (0 : ℚ) < #{a ∈ V | ¬ I a G} := by
      exact_mod_cast card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hI⟩⟩
    rw [sum_const, nsmul_eq_mul, h1]
    rw [h1] at h2
    exact mul_div_cancel₀ _ h2.ne'
  -- Summing the second weight gives at most the sum of the `d u`.
  have hg : ∑ u ∈ V, ∑ G ∈ B with ¬ I u G, g u G ≤ ∑ u ∈ V, (d u : ℚ) := by
    refine sum_le_sum fun u _ => ?_
    have h1 : ((#{H ∈ B | ¬ I u H} : ℕ) : ℚ) = #B - d u := by
      rw [← hdB u]; push_cast; ring
    rw [sum_const, nsmul_eq_mul, h1]
    rcases eq_or_ne ((#B : ℚ) - d u) 0 with h2 | h2
    · rw [h2, zero_mul]; positivity
    · exact (mul_div_cancel₀ _ h2).le
  -- Both sums count the incident pairs.
  have hkd : ∑ G ∈ B, (k G : ℚ) = ∑ u ∈ V, (d u : ℚ) := by
    exact_mod_cast (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow I).symm
  -- The order of summation does not matter.
  have hswap : ∑ G ∈ B, ∑ u ∈ V with ¬ I u G, f u G = ∑ u ∈ V, ∑ G ∈ B with ¬ I u G, f u G := by
    simp only [sum_filter]
    exact sum_comm
  -- At a pair with `G` not empty the inequality between the weights is strict.
  have hlt' : ∑ u ∈ V, ∑ G ∈ B with ¬ I u G, f u G < ∑ u ∈ V, ∑ G ∈ B with ¬ I u G, g u G := by
    obtain ⟨G, hG, hkG⟩ := hex
    obtain ⟨u, hu, hI⟩ := hprop G hG
    have hle' : ∀ v ∈ V, ∀ H ∈ B.filter (fun H => ¬ I v H), f v H ≤ g v H := fun v hv H hH =>
      hle v hv H (mem_filter.mp hH).1 (mem_filter.mp hH).2
    refine sum_lt_sum (fun v hv => sum_le_sum (hle' v hv)) ⟨u, hu, ?_⟩
    refine sum_lt_sum (hle' u hu) ⟨G, mem_filter.mpr ⟨hG, hI⟩, ?_⟩
    have h1 : (k G : ℚ) ≤ d u := by exact_mod_cast h u hu G hG hI
    have h2 := hpos u hu G hG hI
    have h3 : (0 : ℚ) < k G := by exact_mod_cast hkG
    exact div_lt_div₀' h1 (by linarith) (by linarith) h2
  linarith

/-! ### Step 3: a closed set has at least as many hyperplanes as points -/

/-- The *hyperplanes* of `F`: the maximal sets among the `F ∩ q⊥` that are not all of `F`. -/
def Hyp (r : X → X → Prop) (F : Set X) : Set (Set X) :=
  {G | Maximal (fun G => (∃ q, G = F ∩ perp r {q}) ∧ G ≠ F) G}

/-- Every section `F ∩ q⊥ ≠ F` lies in a hyperplane of `F`. -/
theorem exists_hyp [Finite X] {F : Set X} {q : X} (hq : F ∩ perp r {q} ≠ F) :
    ∃ H ∈ Hyp r F, F ∩ perp r {q} ⊆ H := by
  obtain ⟨H, hle, hH⟩ := (Set.toFinite {G : Set X | (∃ q, G = F ∩ perp r {q}) ∧ G ≠ F})
    |>.exists_le_maximal (a := F ∩ perp r {q}) ⟨⟨q, rfl⟩, hq⟩
  exact ⟨H, hH, hle⟩

/-- Let `G` be a hyperplane of `F`, let `u ∈ F` lie outside `G`, and let `K` be a hyperplane of
`G`. Then there is a hyperplane `H` of `F` through `u` with `H ∩ G = K`. -/
theorem exists_hyp_through [Finite X] (hs : Sym r) (h0 : PointsClosed r)
    (hH : MeetsHyperplanes r) {F G K : Set X} (hF : cl r F = F) (hG : G ∈ Hyp r F)
    {u : X} (huF : u ∈ F) (huG : u ∉ G) (hK : K ∈ Hyp r G) :
    ∃ H ∈ Hyp r F, u ∈ H ∧ H ∩ G = K := by
  obtain ⟨⟨⟨q, hGq⟩, hGF⟩, hGmax⟩ := hG
  obtain ⟨⟨⟨t, hKt⟩, hKG⟩, hKmax⟩ := hK
  have hGsub : G ⊆ F := by rw [hGq]; exact Set.inter_subset_left
  have hKsub : K ⊆ G := by rw [hKt]; exact Set.inter_subset_left
  have hGc : cl r G = G := by rw [hGq]; exact cl_inter hs hF (cl_perp hs _)
  have hKc : cl r K = K := by rw [hKt]; exact cl_inter hs hGc (cl_perp hs _)
  -- Some `s` is orthogonal to `K` and to `u`, but not to all of `F`: otherwise `F⊥`, `G⊥`, `K⊥`
  -- would be a chain as in `no_chain`.
  have hsx : ∃ s ∈ perp r K, r u s ∧ s ∉ perp r F := by
    by_contra hno
    push Not at hno
    have hinj : ∀ {A B : Set X}, cl r A = A → cl r B = B → perp r A = perp r B → A = B := by
      intro A B hA hB h
      rw [← hA, ← hB]; exact congrArg (perp r) h
    have hFG : perp r F ⊆ perp r G := perp_anti r hGsub
    have hGK : perp r G ⊆ perp r K := perp_anti r hKsub
    have hFG' : perp r F ≠ perp r G := fun h => hGF (hinj hF hGc h).symm
    have hGK' : perp r G ≠ perp r K := fun h => hKG (hinj hGc hKc h).symm
    have hD : perp r K ∩ perp r {u} = perp r F := by
      apply Set.Subset.antisymm
      · rintro x ⟨hx, hxu⟩
        exact hno x hx (mem_perp_singleton.mp hxu)
      · exact fun x hx => ⟨hGK (hFG hx), mem_perp_singleton.mpr (hx u huF)⟩
    refine no_chain hs h0 hH u _ _ _ (cl_perp hs G) (cl_perp hs K) hFG hGK hFG' hGK' ?_ hD
    -- `F⊥` is not empty: a line in `K⊥` meets `u⊥`.
    obtain ⟨a, haG, _⟩ := Set.exists_of_ssubset (hFG.ssubset_of_ne hFG')
    obtain ⟨b, hbK, hbG⟩ := Set.exists_of_ssubset (hGK.ssubset_of_ne hGK')
    obtain ⟨g, hg, hgu⟩ := hH a b u (fun h => hbG (h ▸ haG))
    exact ⟨g, hno g (line_subset (cl_perp hs K) (hGK haG) hbK hg) (hs _ _ hgu)⟩
  obtain ⟨s, hsK, hus, hsF⟩ := hsx
  have hsF' : F ∩ perp r {s} ≠ F := by
    intro h
    apply hsF
    intro x hx
    rw [← h] at hx
    exact hs _ _ (mem_perp_singleton.mp hx.2)
  obtain ⟨H, hHF, hsH⟩ := exists_hyp hsF'
  have huH : u ∈ H := hsH ⟨huF, mem_perp_singleton.mpr (hs _ _ hus)⟩
  refine ⟨H, hHF, huH, ?_⟩
  obtain ⟨⟨⟨h, hHh⟩, hHF'⟩, _⟩ := hHF
  have hKH : K ⊆ H ∩ G := fun x hx =>
    ⟨hsH ⟨hGsub (hKsub hx), mem_perp_singleton.mpr (hs _ _ (hsK x hx))⟩, hKsub hx⟩
  -- `H ∩ G` is a section of `G`; it is not `G`, because `G` is maximal and `u ∉ G`.
  have hsec : H ∩ G = G ∩ perp r {h} := by
    rw [hHh]
    ext x
    exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨hGsub hx.1, hx.2⟩, hx.1⟩⟩
  have hne : H ∩ G ≠ G := by
    intro he
    have hGH : G ⊆ H := fun x hx => (he.symm ▸ hx : x ∈ H ∩ G).1
    exact huG (hGmax ⟨⟨h, hHh⟩, hHF'⟩ hGH huH)
  exact Set.Subset.antisymm (hKmax ⟨⟨h, hsec⟩, hne⟩ hKH) hKH

/-- **Step 3.** If `X` is finite, a closed set has at least as many hyperplanes as points. -/
theorem ncard_le_ncard_hyp [Finite X] (hs : Sym r) (h0 : PointsClosed r)
    (hH : MeetsHyperplanes r) (F : Set X) (hF : cl r F = F) (h2 : ∃ a b : X, a ≠ b) :
    F.ncard ≤ (Hyp r F).ncard := by
  classical
  induction hn : F.ncard using Nat.strong_induction_on generalizing F with
  | _ n ih =>
  rw [← hn]
  -- If `F` is not empty, some section `F ∩ q⊥` is not all of `F`.
  have hout : ∀ a ∈ F, ∃ q, F ∩ perp r {q} ≠ F := by
    intro a ha
    obtain ⟨b, hb⟩ : ∃ b, b ≠ a := by
      obtain ⟨c, d, hcd⟩ := h2
      by_cases h : c = a
      · exact ⟨d, fun h' => hcd (h.trans h'.symm)⟩
      · exact ⟨c, h⟩
    obtain ⟨q, _, hq⟩ := exists_sep h0 hb
    exact ⟨q, fun h => hq (mem_perp_singleton.mp (h.symm ▸ ha : a ∈ F ∩ perp r {q}).2)⟩
  rcases Nat.lt_or_ge F.ncard 2 with hsm | hbig
  · -- At most one point.
    rcases Set.eq_empty_or_nonempty F with he | ⟨a, ha⟩
    · rw [he, Set.ncard_empty]; exact Nat.zero_le _
    · obtain ⟨q, hq⟩ := hout a ha
      obtain ⟨H, hHF, _⟩ := exists_hyp hq
      have : 0 < (Hyp r F).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨H, hHF⟩
      omega
  · -- At least two points: use the counting argument.
    have hFf := Set.toFinite F
    have hBf := Set.toFinite (Hyp r F)
    have hsub : ∀ G ∈ Hyp r F, G ⊆ F := by
      rintro G ⟨⟨⟨q, hq⟩, _⟩, _⟩
      rw [hq]; exact Set.inter_subset_left
    have hpts : ∀ G ∈ Hyp r F,
        (hFf.toFinset.filter (fun a => a ∈ G)).card = G.ncard := by
      intro G hG
      rw [Set.ncard_eq_toFinset_card G (Set.toFinite _)]
      congr 1
      ext x
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨hsub G hG h, h⟩⟩
    rw [Set.ncard_eq_toFinset_card F hFf, Set.ncard_eq_toFinset_card _ hBf]
    refine card_le_of_nonincident hFf.toFinset hBf.toFinset (fun a G => a ∈ G) ?_ ?_ ?_
    · -- Through `u ∉ G` go at least as many hyperplanes of `F` as `G` has hyperplanes.
      intro u hu G hG huG
      rw [Set.Finite.mem_toFinset] at hu hG
      rw [hpts G hG]
      have hGc : cl r G = G := by
        obtain ⟨⟨⟨q, hq⟩, _⟩, _⟩ := hG
        rw [hq]; exact cl_inter hs hF (cl_perp hs _)
      have hlt : G.ncard < n := by
        rw [← hn]
        exact Set.ncard_lt_ncard ⟨hsub G hG, fun h => huG (h hu)⟩ (Set.toFinite _)
      refine (ih _ hlt G hGc rfl).trans ?_
      have himg : Hyp r G ⊆ (fun H => H ∩ G) '' {H ∈ Hyp r F | u ∈ H} := by
        intro K hK
        obtain ⟨H, h1, h2, h3⟩ := exists_hyp_through hs h0 hH hF hG hu huG hK
        exact ⟨H, ⟨h1, h2⟩, h3⟩
      refine (Set.ncard_le_ncard himg (Set.toFinite _)).trans
        ((Set.ncard_image_le (Set.toFinite _)).trans (le_of_eq ?_))
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      congr 1
      ext H
      simp
    · -- A hyperplane is not all of `F`.
      intro G hG
      rw [Set.Finite.mem_toFinset] at hG
      obtain ⟨u, hu, huG⟩ := Set.exists_of_ssubset ((hsub G hG).ssubset_of_ne hG.1.2)
      exact ⟨u, hFf.mem_toFinset.mpr hu, huG⟩
    · -- A line in `F` meets every `q⊥`, so some hyperplane is not empty.
      obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff hFf).mp hbig
      obtain ⟨q, hq⟩ := hout a ha
      obtain ⟨H, hHF, hle⟩ := exists_hyp hq
      obtain ⟨g, hg, hgq⟩ := hH a b q hab
      refine ⟨H, hBf.mem_toFinset.mpr hHF, ?_⟩
      rw [hpts H hHF]
      exact (Set.ncard_pos (Set.toFinite _)).mpr
        ⟨g, hle ⟨line_subset hF ha hb hg, mem_perp_singleton.mpr (hs _ _ hgq)⟩⟩

/-! ### Step 4: the conclusion -/

/-- If `p` is not orthogonal to `c`, every hyperplane of `p⊥` has the form `p⊥ ∩ d⊥` with `d` in
`c⊥`: the line that belongs to the hyperplane meets `c⊥`. -/
theorem hyp_subset_image (hs : Sym r) (hH : MeetsHyperplanes r) {p c : X} (h0 : PointsClosed r)
    (hpc : ¬ r p c) :
    Hyp r (perp r {p}) ⊆ (fun d => perp r {p} ∩ perp r {d}) '' perp r {c} := by
  rintro G ⟨⟨⟨q, hq⟩, hne⟩, hmax⟩
  have hpq : p ≠ q := by
    rintro rfl
    exact hne (hq.trans (Set.inter_self _))
  obtain ⟨d, hd, hdc⟩ := hH p q c hpq
  have hdp : d ≠ p := fun h => hpc (h ▸ hdc)
  have hsub : G ⊆ perp r {p} ∩ perp r {d} := by
    rw [hq]
    rintro x ⟨hx1, hx2⟩
    refine ⟨hx1, mem_perp_singleton.mpr (hs _ _ (hd x ?_))⟩
    exact mem_perp_pair.mpr ⟨mem_perp_singleton.mp hx1, mem_perp_singleton.mp hx2⟩
  have hne' : perp r {p} ∩ perp r {d} ≠ perp r {p} := by
    intro h
    obtain ⟨x, hx, hxd⟩ := exists_sep h0 hdp.symm
    have hx' : x ∈ perp r {p} ∩ perp r {d} := h.symm ▸ mem_perp_singleton.mpr hx
    exact hxd (hs _ _ (mem_perp_singleton.mp hx'.2))
  exact ⟨d, mem_perp_singleton.mpr (hs _ _ hdc),
    Set.Subset.antisymm (hmax ⟨⟨d, rfl⟩, hne'⟩ hsub) hsub⟩

/-- **The exchange rule for lines is automatic for finitely many points.** If `X` is finite,
points are closed and every line meets every hyperplane, then the exchange rule for lines holds.
For infinite `X` this is false (`exists_not_lineExchange`). -/
theorem lineExchange_of_finite [Finite X] (hs : Sym r) (h0 : PointsClosed r)
    (hH : MeetsHyperplanes r) : LineExchange r := by
  intro w y g hg hgy
  by_cases hwy : w = y
  · -- The line through `y` and `y` is the point `y`.
    subst hwy
    rw [Set.pair_eq_singleton, h0 w] at hg
    exact absurd (Set.mem_singleton_iff.mp hg) hgy
  -- Choose `c` orthogonal to `w` but not to `y`.
  obtain ⟨c, hwc, hcy⟩ := exists_sep h0 hwy
  have hyc : ¬ r y c := fun h => hcy (hs _ _ h)
  have h2 : ∃ a b : X, a ≠ b := ⟨w, y, hwy⟩
  -- `|y⊥| ≤ |Hyp y⊥| ≤ |c⊥| ≤ |Hyp c⊥| ≤ |y⊥|`, so all are equal.
  have a1 := ncard_le_ncard_hyp hs h0 hH _ (cl_perp hs {y}) h2
  have a2 := ncard_le_ncard_hyp hs h0 hH _ (cl_perp hs {c}) h2
  have b1 := hyp_subset_image hs hH h0 hyc
  have b2 := hyp_subset_image hs hH h0 hcy
  have c1 := Set.ncard_image_le (f := fun d => perp r {y} ∩ perp r {d}) (Set.toFinite (perp r {c}))
  have c2 := (Set.ncard_le_ncard b2 (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  -- So every section `y⊥ ∩ d⊥` with `d ∈ c⊥` is a hyperplane of `y⊥`, in particular `d = w`.
  have heq := Set.eq_of_subset_of_ncard_le b1 (by omega) (Set.toFinite _)
  have hw : perp r {y} ∩ perp r {w} ∈ Hyp r (perp r {y}) := by
    rw [heq]
    exact ⟨w, mem_perp_singleton.mpr (hs _ _ hwc), rfl⟩
  -- The section `y⊥ ∩ g⊥` contains it, so by maximality they are equal.
  have hne : perp r {y} ∩ perp r {g} ≠ perp r {y} := by
    intro h
    obtain ⟨x, hx, hxg⟩ := exists_sep h0 (Ne.symm hgy)
    have hx' : x ∈ perp r {y} ∩ perp r {g} := h.symm ▸ mem_perp_singleton.mpr hx
    exact hxg (hs _ _ (mem_perp_singleton.mp hx'.2))
  have hsub : perp r {y} ∩ perp r {w} ⊆ perp r {y} ∩ perp r {g} := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨hx1, mem_perp_singleton.mpr (hs _ _ (hg x ?_))⟩
    exact mem_perp_pair.mpr ⟨mem_perp_singleton.mp hx2, mem_perp_singleton.mp hx1⟩
  have hback := hw.2 ⟨⟨g, rfl⟩, hne⟩ hsub
  -- Hence whatever is orthogonal to `g` and `y` is orthogonal to `w`.
  intro x hx
  obtain ⟨hgx, hyx⟩ := mem_perp_pair.mp hx
  exact hs _ _ (mem_perp_singleton.mp
    (hback ⟨mem_perp_singleton.mpr hyx, mem_perp_singleton.mpr hgx⟩).2)

/-- For finitely many closed points, `MeetsHyperplanes` alone gives the exchange rule for all
closed sets. -/
theorem exchange_of_finite [Finite X] (hs : Sym r) (h0 : PointsClosed r)
    (hH : MeetsHyperplanes r) : Exchange r :=
  exchange_of_line hs hH (lineExchange_of_finite hs h0 hH)

/-- **One condition is enough for finitely many points.** If `X` is finite and points are closed,
the exchange rule for closed sets holds iff every line meets every hyperplane `p⊥`. -/
theorem exchange_iff_of_finite [Finite X] (hs : Sym r) (h0 : PointsClosed r) :
    Exchange r ↔ MeetsHyperplanes r :=
  ⟨meetsHyperplanes_of_exchange hs h0, exchange_of_finite hs h0⟩

end Points

end KreinLattice
