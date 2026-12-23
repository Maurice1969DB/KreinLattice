import KreinLattice.Amemiya.Complete
import KreinLattice.Form.HilbertPart

/-!
# Amemiya–Araki, part 5: the hypotheses `AmemiyaAraki` and `SolerComplete`

For a hermitian form over `ℝ` or `ℂ`: a definite subspace `Q` with sign `σ = ±1` is an inner
product space (`HilbertPart`, with `⟨x, y⟩ = σ B(x, y)`). There `Xᗮ` is the image of
`Q ∩ (image X)′` (`perp_image`), so orthomodularity within `Q` is orthomodularity in the sense
of `OMSpace` (`om_hilbertPart`). Then `complete_om` gives completeness (`amemiya_araki`), and
with it `SolerComplete` (`soler_complete`); the Solèr sequence is not needed for this.
-/

namespace KreinLattice.Form

open HilbertPart

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable {B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜} {Q : Submodule 𝕜 E} {σ : ℝ} {hH : B.IsSymm}
  {hd : DefiniteWith B Q σ}

/-- `vec` as a linear map from the Hilbert part to `E`. -/
def vecL : HilbertPart B Q σ hH hd →ₗ[𝕜] E where
  toFun := vec
  map_add' := vec_add
  map_smul' := vec_smul

/-- `vec` is injective. -/
theorem vec_inj {a b : HilbertPart B Q σ hH hd} (h : a.vec = b.vec) : a = b := by
  rw [← sub_eq_zero, ← vec_eq_zero, vec_sub, h, sub_self]

/-- Orthogonality in the Hilbert part is orthogonality for `B`: `y ∈ Yᗮ` iff `y` is
`B`-orthogonal to the image of `Y` (since `σ ≠ 0`). -/
theorem mem_perp_image (hσ : σ = 1 ∨ σ = -1) (Y : Submodule 𝕜 (HilbertPart B Q σ hH hd))
    (y : HilbertPart B Q σ hH hd) : y ∈ Yᗮ ↔ y.vec ∈ perp B (Y.map vecL) := by
  have hσ0 : (σ : 𝕜) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  rw [Submodule.mem_orthogonal, Submodule.mem_orthogonalBilin]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    have := h x hx
    rw [inner_eq, mul_eq_zero] at this
    exact this.resolve_left hσ0
  · intro h x hx
    have := h (vecL x) ⟨x, hx, rfl⟩
    rw [inner_eq]
    change σ * B (vecL x) y.vec = 0
    rw [show B (vecL x) y.vec = 0 from this, mul_zero]

/-- The image of `Yᗮ` is `Q ∩ (image Y)′`. -/
theorem perp_image (hσ : σ = 1 ∨ σ = -1) (Y : Submodule 𝕜 (HilbertPart B Q σ hH hd)) :
    Q ⊓ perp B (Y.map vecL) = (Yᗮ).map vecL := by
  ext v
  constructor
  · rintro ⟨hvQ, hvp⟩
    refine ⟨ofV ⟨v, hvQ⟩, (mem_perp_image hσ Y _).2 hvp, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨vec_mem y, (mem_perp_image hσ Y y).1 hy⟩

/-- If `Q` is orthomodular within itself, its Hilbert part is orthomodular. -/
theorem om_hilbertPart (hσ : σ = 1 ∨ σ = -1)
    (hOM : ∀ X ≤ Q, Q ⊓ perp B (Q ⊓ perp B X) = X → X ⊔ (Q ⊓ perp B X) = Q) :
    Amemiya.OMSpace 𝕜 (HilbertPart B Q σ hH hd) := by
  intro X' hX'
  have hXQ : X'.map vecL ≤ Q := by rintro _ ⟨x, -, rfl⟩; exact vec_mem x
  -- the closed `X′` gives a ♯-closed subspace `X = image X′` of `Q`
  have hclosed : Q ⊓ perp B (Q ⊓ perp B (X'.map vecL)) = X'.map vecL := by
    rw [perp_image hσ, perp_image hσ, hX']
  have hsum := hOM _ hXQ hclosed
  rw [perp_image hσ] at hsum
  -- back to the Hilbert part
  refine eq_top_iff.2 fun y _ ↦ ?_
  have hy : y.vec ∈ X'.map vecL ⊔ (X'ᗮ).map vecL := by rw [hsum]; exact vec_mem y
  obtain ⟨a, ⟨a', ha', rfl⟩, b, ⟨b', hb', rfl⟩, hab⟩ := Submodule.mem_sup.1 hy
  have hy' : y = a' + b' := vec_inj (by rw [vec_add]; exact hab.symm)
  rw [hy']
  exact Submodule.add_mem _ (Submodule.mem_sup_left ha') (Submodule.mem_sup_right hb')

/-- **Amemiya–Araki (1966).** For a hermitian form over `ℝ` or `ℂ`, a definite subspace
that is orthomodular within itself is complete. -/
theorem amemiya_araki (hH : B.IsSymm) : AmemiyaAraki B := by
  intro Q σ hσ hd hOM
  have := Amemiya.complete_om (om_hilbertPart (hH := hH) (hd := hd) hσ hOM)
  exact complete_of_completeSpace hH hd

/-- The completeness part of Solèr's theorem (`SolerComplete`) follows from Amemiya–Araki;
the Solèr sequence is not needed. -/
theorem soler_complete (hH : B.IsSymm) : SolerComplete B :=
  fun Q σ hσ hd hOM _ ↦ amemiya_araki hH Q σ hσ hd hOM

end KreinLattice.Form
