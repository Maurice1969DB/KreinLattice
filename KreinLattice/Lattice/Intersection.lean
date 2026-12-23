import KreinLattice.Lattice.Basic

/-!
# The dual covering law and the intersection property

Following Stubbe and Van Steirteghem (2007), Lemma 2.9, we show for a relative lattice with
atomisticity and the covering law:

* `covers_compl`: `′` reverses the covering relation;
* `dual_covering`: if `a` is an atom and `x ≰ a′`, then `x` covers `x ⋏ a′`;
* `upper_semimodular` (Lemma 2.9 (ii)) and `lower_semimodular`;
* `intersection` (Lemma 2.9 (iii)): for atoms `p ≠ q` with `p ≤ q ⋎ x`, `(p ⋎ q) ⋏ x ≠ 0`;
* `exchange` (Lemma 2.9 (iv)): for atoms `a ≠ b` and `c` with `a ≤ b ⋎ c`, `c ≤ a ⋎ b`.

Neither `x ⋏ x′ = 0` nor the orthomodular law is used. The exchange property makes the atoms a
projective geometry (Lemma 5.3 of the paper).
-/

namespace KreinLattice

open RelLattice

universe v

variable {α : Type v} [RelLattice α]

/-- `y` covers `x`: `x` lies strictly below `y` and nothing lies strictly in between. -/
def Covers (x y : α) : Prop :=
  x ≼ y ∧ x ≠ y ∧ ∀ z, x ≼ z → z ≼ y → z = x ∨ z = y

/-! ### De Morgan laws -/

/-- De Morgan: `(x ⋎ y)′ = x′ ⋏ y′`. -/
theorem compl_join (x y : α) : (x ⋎ y)′ = x′ ⋏ y′ := by
  apply rle_antisymm
  · exact rle_meet _ _ _ (R2 _ _ (rle_join_left x y)) (R2 _ _ (rle_join_right x y))
  · -- `x` and `y` lie below `(x′ ⋏ y′)′`, hence so does `x ⋎ y`; then apply R2.
    have hx : x ≼ (x′ ⋏ y′)′ := by simpa only [R1] using R2 _ _ (meet_rle_left (x′) (y′))
    have hy : y ≼ (x′ ⋏ y′)′ := by simpa only [R1] using R2 _ _ (meet_rle_right (x′) (y′))
    simpa only [R1] using R2 _ _ (join_rle _ _ _ hx hy)

/-- De Morgan: `(x ⋏ y)′ = x′ ⋎ y′`. -/
theorem compl_meet (x y : α) : (x ⋏ y)′ = x′ ⋎ y′ := by
  have h := compl_join (x′) (y′)
  rw [R1, R1] at h
  rw [← h, R1]

/-- `′` is injective. -/
theorem compl_inj {x y : α} (h : x′ = y′) : x = y := by
  simpa only [R1] using congrArg compl h

/-! ### Covering -/

/-- **`′` reverses covering:** if `y` covers `x`, then `x′` covers `y′`. -/
theorem covers_compl {x y : α} (h : Covers x y) : Covers (y′) (x′) := by
  obtain ⟨hxy, hne, hz⟩ := h
  refine ⟨R2 _ _ hxy, fun heq => hne (compl_inj heq).symm, fun z h1 h2 => ?_⟩
  -- If `z` lies between `y′` and `x′`, then `z′` lies between `x` and `y`.
  have k1 : x ≼ z′ := by simpa only [R1] using R2 _ _ h2
  have k2 : z′ ≼ y := by simpa only [R1] using R2 _ _ h1
  rcases hz (z′) k1 k2 with e | e
  · right; rw [← e, R1]
  · left; rw [← e, R1]

/-- The covering law in terms of `Covers`: if the atom `a` is not below `x`, then `x ⋎ a`
covers `x`. -/
theorem covers_join_atom [AC α] {a x : α} (ha : IsLatAtom a) (hax : ¬ a ≼ x) :
    Covers x (x ⋎ a) :=
  ⟨rle_join_left _ _, fun heq => hax (heq ▸ rle_join_right _ _),
    fun z h1 h2 => AC.covering a x z ha hax h1 h2⟩

/-- **Dual covering law.** If `a` is an atom and `x ≰ a′`, then `x` covers `x ⋏ a′`. This is the
covering law for `x′` and `a`, reversed by `′`. -/
theorem dual_covering [AC α] {a x : α} (ha : IsLatAtom a) (hxa : ¬ x ≼ a′) :
    Covers (x ⋏ a′) x := by
  have h := covers_compl (covers_join_atom ha (fun h => hxa (orth_symm h)))
  rwa [compl_join, R1] at h

/-! ### Semimodularity -/

/-- **Upper semimodularity** (Stubbe–Van Steirteghem, Lemma 2.9 (ii)): if `v` covers `u ⋏ v`,
then `u ⋎ v` covers `u`. -/
theorem upper_semimodular [AC α] {u v : α} (h : Covers (u ⋏ v) v) :
    Covers u (u ⋎ v) := by
  obtain ⟨_, hne, hz⟩ := h
  -- An atom `a ≤ v` with `a ≰ u ⋏ v`.
  have hnot : ¬ v ≼ u ⋏ v := fun hv => hne (rle_antisymm _ _ (meet_rle_right _ _) hv)
  obtain ⟨a, ha, hav, hauv⟩ := AC.atomistic _ _ hnot
  -- `(u ⋏ v) ⋎ a` lies between `u ⋏ v` and `v` and differs from `u ⋏ v`, so it is `v`.
  have hw : (u ⋏ v) ⋎ a = v := by
    rcases hz ((u ⋏ v) ⋎ a) (rle_join_left _ _)
        (join_rle _ _ _ (meet_rle_right _ _) hav) with e | e
    · exact absurd (e ▸ rle_join_right _ _) hauv
    · exact e
  have hau : ¬ a ≼ u := fun hu => hauv (rle_meet _ _ _ hu hav)
  -- `u ⋎ a = u ⋎ v`, and the covering law applies to `u` and `a`.
  have hjoin : u ⋎ a = u ⋎ v := by
    apply rle_antisymm
    · exact join_rle _ _ _ (rle_join_left _ _) (rle_trans _ _ _ hav (rle_join_right _ _))
    · apply join_rle _ _ _ (rle_join_left _ _)
      rw [← hw]
      exact join_rle _ _ _ (rle_trans _ _ _ (meet_rle_left _ _) (rle_join_left _ _))
        (rle_join_right _ _)
  rw [← hjoin]
  exact covers_join_atom ha hau

/-- **Lower semimodularity:** if `u ⋎ v` covers `u`, then `v` covers `u ⋏ v`. This is upper
semimodularity in the reversed lattice. -/
theorem lower_semimodular [AC α] {u v : α} (h : Covers u (u ⋎ v)) :
    Covers (u ⋏ v) v := by
  have h1 := covers_compl h
  rw [compl_join, meet_comm'] at h1
  -- `h1 : Covers (v′ ⋏ u′) u′`; reverse the conclusion of upper semimodularity.
  have h3 := covers_compl (upper_semimodular h1)
  rwa [← compl_meet, R1, R1, meet_comm'] at h3

/-! ### The intersection property -/

/-- **Intersection property** (Stubbe–Van Steirteghem, Lemma 2.9 (iii)). For atoms `p ≠ q` with
`p ≤ q ⋎ x`, the line through `p` and `q` meets `x`: `(p ⋎ q) ⋏ x ≠ 0`. -/
theorem intersection [AC α] {p q x : α} (hp : IsLatAtom p) (hq : IsLatAtom q) (hpq : p ≠ q)
    (h : p ≼ q ⋎ x) : (p ⋎ q) ⋏ x ≠ 𝟎 := by
  rcases Classical.em (q ≼ x) with hqx | hqx
  · -- If `q ≤ x`, then `q ≤ (p ⋎ q) ⋏ x`.
    intro h0
    have hq0 : q ≼ (p ⋎ q) ⋏ x := rle_meet _ _ _ (rle_join_right _ _) hqx
    rw [h0] at hq0
    exact hq.1 (is_zero hq0)
  · -- Otherwise `x ⋎ q = x ⋎ (p ⋎ q)` covers `x`.
    have hcov : Covers x (x ⋎ q) := covers_join_atom hq hqx
    have heq : x ⋎ q = x ⋎ (p ⋎ q) := by
      apply rle_antisymm
      · exact join_rle _ _ _ (rle_join_left _ _)
          (rle_trans _ _ _ (rle_join_right p q) (rle_join_right _ _))
      · apply join_rle _ _ _ (rle_join_left _ _)
        apply join_rle
        · exact rle_trans _ _ _ h
            (join_rle _ _ _ (rle_join_right _ _) (rle_join_left _ _))
        · exact rle_join_right _ _
    rw [heq] at hcov
    -- By lower semimodularity `p ⋎ q` covers `x ⋏ (p ⋎ q)`. If that were `0`, then `p ⋎ q`
    -- would be an atom, forcing `p = p ⋎ q = q`.
    have hlsm := lower_semimodular hcov
    intro h0
    rw [meet_comm'] at h0
    rw [h0] at hlsm
    obtain ⟨_, _, hz⟩ := hlsm
    have hp' : p = p ⋎ q := (hz p (zero_rle p) (rle_join_left p q)).resolve_left hp.1
    have hq' : q = p ⋎ q := (hz q (zero_rle q) (rle_join_right p q)).resolve_left hq.1
    exact hpq (hp'.trans hq'.symm)

/-- **Exchange** (Stubbe–Van Steirteghem, Lemma 2.9 (iv)). For atoms `a ≠ b` and `c` with
`a ≤ b ⋎ c`, also `c ≤ a ⋎ b`. -/
theorem exchange [AC α] {a b c : α} (ha : IsLatAtom a) (hb : IsLatAtom b) (hc : IsLatAtom c)
    (hab : a ≠ b) (h : a ≼ b ⋎ c) : c ≼ a ⋎ b := by
  -- `(a ⋎ b) ⋏ c` is nonzero and lies below the atom `c`, so it equals `c`.
  rcases hc.2 _ (meet_rle_right (a ⋎ b) c) with e | e
  · exact absurd e (intersection ha hb hab h)
  · exact e ▸ meet_rle_left _ _

end KreinLattice
