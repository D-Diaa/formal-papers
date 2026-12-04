module

public import PaperLib.Analysis.GeneralizedFrame.Defs

/-!
# Induced Vector Families of Generalized Frames

Sun's theorem bridging generalized frames (g-frames), g-Bessel families, tight and Parseval
g-frames, g-complete families, g-Riesz sequences, g-Riesz bases, g-orthonormal bases, and
g-biorthonormal pairs to classical Hilbert-space vector families via fiberwise orthonormal bases.

Given a dependent family of bounded linear operators `Λ : ∀ i : ι, H →L[𝕜] K i` between Hilbert
spaces over an `RCLike` field `𝕜` and a Hilbert basis `e i : HilbertBasis (J i) 𝕜 (K i)` of each
fiber `K i`, the induced vector family `inducedVectorFamily Λ e : (Σ i : ι, J i) → H` sends
`⟨i, j⟩` to `(Λ i).adjoint (e i j)`. Every g-frame property of `Λ` is equivalent to the
corresponding classical frame or basis property of `inducedVectorFamily Λ e` with identical bounds.
For a constant codomain `K₀` with Hilbert basis `e : HilbertBasis J₀ 𝕜 K₀`, the same equivalences
transfer via `Equiv.sigmaEquivProd` to the product-indexed family
`inducedProdFamily Λ e : ι × J₀ → H`.

## Main declarations

- Induced families (`InnerProductSpace`): `inducedVectorFamily`, `inducedVectorFamily_def`,
  `inducedVectorFamily_apply`, `inducedProdFamily`, `inducedProdFamily_def`,
  `inducedProdFamily_apply`, `inducedProdFamily_comp_sigmaEquivProd`.
- Inner-product and Parseval bridges (`InnerProductSpace`): `inner_inducedVectorFamily_left`,
  `hasSum_norm_inner_inducedVectorFamily_sq`, `tsum_norm_inner_inducedVectorFamily_sq_eq`,
  `hasSum_sigma_norm_inner_inducedVectorFamily_sq_iff`,
  `summable_norm_inner_inducedVectorFamily_sq_iff`,
  `tsum_norm_inner_inducedVectorFamily_sq_sigma_eq`.
- Sun's theorem for dependent fibers (`InnerProductSpace`):
  `isGBesselWithBound_iff_inducedVectorFamily`, `isGBessel_iff_inducedVectorFamily`,
  `isGFrameWithBounds_iff_inducedVectorFamily`, `isGFrame_iff_inducedVectorFamily`,
  `isTightGFrameWithBound_iff_inducedVectorFamily`, `isTightGFrame_iff_inducedVectorFamily`,
  `isParsevalGFrame_iff_inducedVectorFamily`, `isGComplete_iff_dense_span_inducedVectorFamily`,
  `isGRieszSequenceWithBounds_iff_inducedVectorFamily`, `isGRieszSequence_iff_inducedVectorFamily`,
  `isGRieszBasisWithBounds_iff_inducedVectorFamily`, `isGRieszBasis_iff_inducedVectorFamily`,
  `isGBiorthonormal_iff_inducedVectorFamily`, `isGOrthonormalBasis_iff_inducedVectorFamily`,
  `isGOrthonormalBasis_iff_exists_hilbertBasis_inducedVectorFamily`.
- Sun's theorem for constant codomain (`InnerProductSpace`):
  `isGBesselWithBound_iff_inducedProdFamily`, `isGBessel_iff_inducedProdFamily`,
  `isGFrameWithBounds_iff_inducedProdFamily`, `isGFrame_iff_inducedProdFamily`,
  `isTightGFrameWithBound_iff_inducedProdFamily`, `isTightGFrame_iff_inducedProdFamily`,
  `isParsevalGFrame_iff_inducedProdFamily`, `isGComplete_iff_dense_span_inducedProdFamily`,
  `isGRieszSequenceWithBounds_iff_inducedProdFamily`, `isGRieszSequence_iff_inducedProdFamily`,
  `isGRieszBasisWithBounds_iff_inducedProdFamily`, `isGRieszBasis_iff_inducedProdFamily`,
  `isGBiorthonormal_iff_inducedProdFamily`, `isGOrthonormalBasis_iff_inducedProdFamily`,
  `isGOrthonormalBasis_iff_exists_hilbertBasis_inducedProdFamily`.
- Nontrivial witnesses (`InnerProductSpace`): `exists_inducedFamily_witnesses_euclideanFinTwo`.
-/

public section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace InnerProductSpace

/-! ### Definitions of induced vector families -/

section Defs

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [CompleteSpace H]

section Dependent

variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [∀ i, CompleteSpace (K i)] {J : ι → Type*}

/-- Vector family `(Σ i : ι, J i) → H` induced by a fiberwise operator family
`Λ : ∀ i : ι, H →L[𝕜] K i` and fiberwise Hilbert bases `e i : HilbertBasis (J i) 𝕜 (K i)`,
sending `⟨i, j⟩` to `(Λ i).adjoint (e i j)`. -/
noncomputable def inducedVectorFamily (Λ : ∀ i : ι, H →L[𝕜] K i)
    (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) (p : Σ i : ι, J i) : H :=
  (Λ p.1).adjoint (e p.1 p.2)

/-- Definitional equation for `InnerProductSpace.inducedVectorFamily`. -/
theorem inducedVectorFamily_def (Λ : ∀ i : ι, H →L[𝕜] K i)
    (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) :
    inducedVectorFamily Λ e = fun p ↦ (Λ p.1).adjoint (e p.1 p.2) := by rfl

/-- Evaluation of `InnerProductSpace.inducedVectorFamily` at a sigma index `p : Σ i : ι, J i`. -/
@[simp, grind =] theorem inducedVectorFamily_apply (Λ : ∀ i : ι, H →L[𝕜] K i)
    (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) (p : Σ i : ι, J i) :
    inducedVectorFamily Λ e p = (Λ p.1).adjoint (e p.1 p.2) := by rfl

end Dependent

section Prod

variable {K₀ J₀ : Type*} [NormedAddCommGroup K₀] [InnerProductSpace 𝕜 K₀] [CompleteSpace K₀]

/-- Product-indexed vector family `ι × J₀ → H` induced by a constant-codomain operator family
`Λ : ι → (H →L[𝕜] K₀)` and a Hilbert basis `e : HilbertBasis J₀ 𝕜 K₀`, sending `(i, j)` to
`(Λ i).adjoint (e j)`. -/
noncomputable def inducedProdFamily (Λ : ι → (H →L[𝕜] K₀)) (e : HilbertBasis J₀ 𝕜 K₀)
    (p : ι × J₀) : H :=
  (Λ p.1).adjoint (e p.2)

/-- Definitional equation for `InnerProductSpace.inducedProdFamily`. -/
theorem inducedProdFamily_def (Λ : ι → (H →L[𝕜] K₀)) (e : HilbertBasis J₀ 𝕜 K₀) :
    inducedProdFamily Λ e = fun p ↦ (Λ p.1).adjoint (e p.2) := by rfl

/-- Evaluation of `InnerProductSpace.inducedProdFamily` at a product index `p : ι × J₀`. -/
@[simp, grind =] theorem inducedProdFamily_apply (Λ : ι → (H →L[𝕜] K₀)) (e : HilbertBasis J₀ 𝕜 K₀)
    (p : ι × J₀) : inducedProdFamily Λ e p = (Λ p.1).adjoint (e p.2) := by rfl

/-- Reparametrizing `inducedProdFamily Λ e` along `Equiv.sigmaEquivProd ι J₀` recovers
`inducedVectorFamily Λ (fun _ ↦ e)`. -/
theorem inducedProdFamily_comp_sigmaEquivProd (Λ : ι → (H →L[𝕜] K₀)) (e : HilbertBasis J₀ 𝕜 K₀) :
    inducedProdFamily Λ e ∘ Equiv.sigmaEquivProd ι J₀ = inducedVectorFamily Λ (fun _ ↦ e) := by
  rfl

end Prod

end Defs

/-! ### Inner-product and Parseval sum bridges -/

section Helpers

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma hilbertBasis_hasSum_norm_inner_sq {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (b : HilbertBasis I 𝕜 E) (y : E) :
    HasSum (fun j : I ↦ ‖⟪b j, y⟫_𝕜‖ ^ 2) (‖y‖ ^ 2) := by
  have hp := b.isParsevalFrame
  rw [isParsevalFrame_iff, isHilbertFrame_iff] at hp
  obtain ⟨hsum, hlow, hupp⟩ := hp.2.2 y
  have htsum : (∑' j : I, ‖⟪b j, y⟫_𝕜‖ ^ 2) = ‖y‖ ^ 2 := by
    simpa only [one_mul] using le_antisymm hupp hlow
  simpa only [htsum] using hsum.hasSum

private lemma hilbertBasis_eq_zero_of_forall_inner_eq_zero {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (b : HilbertBasis I 𝕜 E) {y : E} (hy : ∀ j : I, ⟪b j, y⟫_𝕜 = 0) :
    y = 0 :=
  (isParsevalFrame_iff.mp b.isParsevalFrame).eq_zero_of_forall_inner_eq_zero hy

private lemma orthonormal_comp_equiv_iff {E α β : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {v : β → E} (σ : α ≃ β) :
    Orthonormal 𝕜 (v ∘ σ) ↔ Orthonormal 𝕜 v :=
  ⟨fun h ↦ ⟨fun b ↦ by obtain ⟨a, rfl⟩ := σ.surjective b; exact h.1 a,
      fun {b₁ b₂} hb ↦ by
        obtain ⟨a₁, rfl⟩ := σ.surjective b₁
        obtain ⟨a₂, rfl⟩ := σ.surjective b₂
        exact h.2 fun ha ↦ hb (congr_arg σ ha)⟩,
    fun h ↦ h.comp σ σ.injective⟩

private lemma orthonormal_iff_inner_self_one {E α : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (v : α → E) :
    Orthonormal 𝕜 v ↔ (∀ a, ⟪v a, v a⟫_𝕜 = 1) ∧ ∀ a b, a ≠ b → ⟪v a, v b⟫_𝕜 = 0 := by
  refine ⟨fun hv ↦ ⟨fun a ↦ ?_, fun a b hab ↦ hv.2 hab⟩,
    fun ⟨h1, h0⟩ ↦ ⟨fun a ↦ ?_, fun {a b} hab ↦ h0 a b hab⟩⟩
  · rw [inner_self_eq_norm_sq_to_K, hv.1 a]; simp
  · have hsq : ‖v a‖ ^ 2 = 1 := by
      simpa only [inner_self_eq_norm_sq, RCLike.one_re] using congr_arg RCLike.re (h1 a)
    nlinarith [norm_nonneg (v a)]

end Helpers

section ParsevalBridge

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [CompleteSpace H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [∀ i, CompleteSpace (K i)] {J : ι → Type*}
variable {Λ : ∀ i : ι, H →L[𝕜] K i}

/-- Adjoint inner-product identity `⟪inducedVectorFamily Λ e ⟨i, j⟩, f⟫_𝕜 = ⟪e i j, Λ i f⟫_𝕜`. -/
theorem inner_inducedVectorFamily_left (Λ : ∀ i : ι, H →L[𝕜] K i)
    (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) (i : ι) (j : J i) (f : H) :
    ⟪inducedVectorFamily Λ e ⟨i, j⟩, f⟫_𝕜 = ⟪e i j, Λ i f⟫_𝕜 := by
  rw [inducedVectorFamily_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Fiberwise Parseval identity for the induced vector family: the squared inner products with
`j ↦ (Λ i).adjoint (e i j)` sum to `‖Λ i f‖ ^ 2`. -/
theorem hasSum_norm_inner_inducedVectorFamily_sq (Λ : ∀ i : ι, H →L[𝕜] K i)
    (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) (i : ι) (f : H) :
    HasSum (fun j : J i ↦ ‖⟪(Λ i).adjoint (e i j), f⟫_𝕜‖ ^ 2) (‖Λ i f‖ ^ 2) := by
  simpa only [ContinuousLinearMap.adjoint_inner_left] using
    hilbertBasis_hasSum_norm_inner_sq (e i) (Λ i f)

/-- Fiberwise `tsum` Parseval identity for the induced vector family. -/
theorem tsum_norm_inner_inducedVectorFamily_sq_eq (Λ : ∀ i : ι, H →L[𝕜] K i)
    (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) (i : ι) (f : H) :
    (∑' j : J i, ‖⟪(Λ i).adjoint (e i j), f⟫_𝕜‖ ^ 2) = ‖Λ i f‖ ^ 2 :=
  (hasSum_norm_inner_inducedVectorFamily_sq Λ e i f).tsum_eq

/-- Double-sum Parseval equivalence: the sigma-indexed series of squared inner products with
`inducedVectorFamily Λ e` has sum `s` if and only if `i ↦ ‖Λ i f‖ ^ 2` has sum `s`. -/
theorem hasSum_sigma_norm_inner_inducedVectorFamily_sq_iff
    (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) (f : H) {s : ℝ} :
    HasSum (fun p : Σ i, J i ↦ ‖⟪inducedVectorFamily Λ e p, f⟫_𝕜‖ ^ 2) s ↔
      HasSum (fun i ↦ ‖Λ i f‖ ^ 2) s := by
  have hfib : ∀ i : ι,
      HasSum (fun j : J i ↦ ‖⟪inducedVectorFamily Λ e ⟨i, j⟩, f⟫_𝕜‖ ^ 2) (‖Λ i f‖ ^ 2) :=
    fun i ↦ by simpa only [inducedVectorFamily_apply] using
      hasSum_norm_inner_inducedVectorFamily_sq Λ e i f
  refine ⟨fun h ↦ h.sigma hfib, fun h ↦ ?_⟩
  have hsum : Summable (fun p : Σ i, J i ↦ ‖⟪inducedVectorFamily Λ e p, f⟫_𝕜‖ ^ 2) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ sq_nonneg _)]
    refine ⟨fun i ↦ (hfib i).summable, ?_⟩
    simpa only [fun i ↦ (hfib i).tsum_eq] using h.summable
  exact HasSum.sigma_of_hasSum h hfib hsum

/-- Summability of the sigma-indexed squared inner products with `inducedVectorFamily Λ e` is
equivalent to summability of `i ↦ ‖Λ i f‖ ^ 2`. -/
theorem summable_norm_inner_inducedVectorFamily_sq_iff
    (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) (f : H) :
    Summable (fun p : Σ i, J i ↦ ‖⟪inducedVectorFamily Λ e p, f⟫_𝕜‖ ^ 2) ↔
      Summable (fun i ↦ ‖Λ i f‖ ^ 2) :=
  exists_congr fun _ ↦ hasSum_sigma_norm_inner_inducedVectorFamily_sq_iff e f

/-- Unconditional `tsum` equality between the sigma-indexed squared inner products with
`inducedVectorFamily Λ e` and `∑' i, ‖Λ i f‖ ^ 2`. -/
theorem tsum_norm_inner_inducedVectorFamily_sq_sigma_eq (Λ : ∀ i : ι, H →L[𝕜] K i)
    (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) (f : H) :
    (∑' p : Σ i, J i, ‖⟪inducedVectorFamily Λ e p, f⟫_𝕜‖ ^ 2) = ∑' i, ‖Λ i f‖ ^ 2 := by
  by_cases h : Summable (fun i ↦ ‖Λ i f‖ ^ 2)
  · exact ((hasSum_sigma_norm_inner_inducedVectorFamily_sq_iff e f).mpr h.hasSum).tsum_eq
  · have h' : ¬ Summable (fun p : Σ i, J i ↦ ‖⟪inducedVectorFamily Λ e p, f⟫_𝕜‖ ^ 2) := by
      rwa [summable_norm_inner_inducedVectorFamily_sq_iff e f]
    rw [tsum_eq_zero_of_not_summable h, tsum_eq_zero_of_not_summable h']

end ParsevalBridge

/-! ### Sun's theorem for dependent Hilbert fibers -/

section SunDependent

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [CompleteSpace H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [∀ i, CompleteSpace (K i)] {J : ι → Type*}
variable {Λ Θ : ∀ i : ι, H →L[𝕜] K i} {A B : ℝ}

/-- Sun's theorem for g-Bessel families with explicit bound: `Λ` is a `B`-g-Bessel family if and
only if `inducedVectorFamily Λ e` is a `B`-Bessel family. -/
theorem isGBesselWithBound_iff_inducedVectorFamily (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) :
    IsGBesselWithBound Λ B ↔ IsBesselFamily 𝕜 (inducedVectorFamily Λ e) B := by
  rw [isGBesselWithBound_iff, isBesselFamily_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun f ↦ ?_
  rw [summable_norm_inner_inducedVectorFamily_sq_iff e f,
    tsum_norm_inner_inducedVectorFamily_sq_sigma_eq Λ e f]

/-- Sun's theorem for g-Bessel families: `Λ` is a g-Bessel family if and only if
`inducedVectorFamily Λ e` is a Bessel family. -/
theorem isGBessel_iff_inducedVectorFamily (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) :
    IsGBessel Λ ↔ ∃ B, IsBesselFamily 𝕜 (inducedVectorFamily Λ e) B := by
  rw [isGBessel_iff]
  exact exists_congr fun _ ↦ isGBesselWithBound_iff_inducedVectorFamily e

/-- Sun's theorem for g-frames with explicit bounds: `Λ` is an `(A, B)`-g-frame if and only if
`inducedVectorFamily Λ e` is an `(A, B)`-Hilbert frame. -/
theorem isGFrameWithBounds_iff_inducedVectorFamily (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) :
    IsGFrameWithBounds Λ A B ↔ IsHilbertFrame 𝕜 (inducedVectorFamily Λ e) A B := by
  rw [isGFrameWithBounds_iff, isHilbertFrame_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun f ↦ ?_
  rw [summable_norm_inner_inducedVectorFamily_sq_iff e f,
    tsum_norm_inner_inducedVectorFamily_sq_sigma_eq Λ e f]

/-- Sun's theorem for g-frames: `Λ` is a g-frame if and only if `inducedVectorFamily Λ e` is a
Hilbert frame. -/
theorem isGFrame_iff_inducedVectorFamily (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) :
    IsGFrame Λ ↔ ∃ A B, IsHilbertFrame 𝕜 (inducedVectorFamily Λ e) A B := by
  rw [isGFrame_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ isGFrameWithBounds_iff_inducedVectorFamily e

/-- Sun's theorem for `A`-tight g-frames: `Λ` is an `A`-tight g-frame if and only if
`inducedVectorFamily Λ e` is an `A`-tight frame. -/
theorem isTightGFrameWithBound_iff_inducedVectorFamily (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) :
    IsTightGFrameWithBound Λ A ↔ IsTightFrame 𝕜 (inducedVectorFamily Λ e) A := by
  rw [isTightGFrameWithBound_iff, isTightFrame_iff, isGFrameWithBounds_iff_inducedVectorFamily e]

/-- Sun's theorem for tight g-frames: `Λ` is a tight g-frame if and only if
`inducedVectorFamily Λ e` is a tight frame. -/
theorem isTightGFrame_iff_inducedVectorFamily (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) :
    IsTightGFrame Λ ↔ ∃ A, IsTightFrame 𝕜 (inducedVectorFamily Λ e) A := by
  rw [isTightGFrame_iff]
  exact exists_congr fun _ ↦ isTightGFrameWithBound_iff_inducedVectorFamily e

/-- Sun's theorem for Parseval g-frames: `Λ` is a Parseval g-frame if and only if
`inducedVectorFamily Λ e` is a Parseval frame. -/
theorem isParsevalGFrame_iff_inducedVectorFamily (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) :
    IsParsevalGFrame Λ ↔ IsParsevalFrame 𝕜 (inducedVectorFamily Λ e) := by
  rw [isParsevalGFrame_iff, isParsevalFrame_iff, isGFrameWithBounds_iff_inducedVectorFamily e]

private lemma dense_span_range_iff_forall_inner_eq_zero {α : Type*} (v : α → H) :
    Dense (Submodule.span 𝕜 (Set.range v) : Set H) ↔ ∀ f : H, (∀ a, ⟪v a, f⟫_𝕜 = 0) → f = 0 := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure,
    Submodule.orthogonal_eq_top_iff, Submodule.eq_bot_iff]
  refine ⟨fun h f hf ↦ h f fun y hy ↦ ?_, fun h f hf ↦ h f fun a ↦ hf (v a)
    (Submodule.subset_span ⟨a, rfl⟩)⟩
  refine Submodule.span_induction (fun z ⟨a, ha⟩ ↦ ha ▸ hf a) (by simp)
    (fun u w _ _ hu hw ↦ by rw [inner_add_left, hu, hw, add_zero])
    (fun c u _ hu ↦ by rw [inner_smul_left, hu, mul_zero]) hy

/-- Sun's theorem for g-completeness: `Λ` is g-complete if and only if the `𝕜`-linear span of
`Set.range (inducedVectorFamily Λ e)` is dense in `H`. -/
theorem isGComplete_iff_dense_span_inducedVectorFamily (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) :
    IsGComplete Λ ↔ Dense (Submodule.span 𝕜 (Set.range (inducedVectorFamily Λ e)) : Set H) := by
  rw [isGComplete_iff, dense_span_range_iff_forall_inner_eq_zero]
  refine forall_congr' fun f ↦ imp_congr_left ?_
  refine ⟨fun h p ↦ by rw [inducedVectorFamily_apply, ContinuousLinearMap.adjoint_inner_left,
      h p.1, inner_zero_right],
    fun h i ↦ hilbertBasis_eq_zero_of_forall_inner_eq_zero (e i) fun j ↦ ?_⟩
  simpa only [inner_inducedVectorFamily_left] using h ⟨i, j⟩

/-- Sun's theorem for g-Riesz sequences with explicit bounds: `Λ` is an `(A, B)`-g-Riesz sequence if
and only if `inducedVectorFamily Λ e` is an `(A, B)`-Riesz sequence. -/
theorem isGRieszSequenceWithBounds_iff_inducedVectorFamily
    (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) :
    IsGRieszSequenceWithBounds Λ A B ↔ IsRieszSequence 𝕜 (inducedVectorFamily Λ e) A B := by
  classical
  rw [isGRieszSequenceWithBounds_iff, isRieszSequence_iff_finset]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h t c ↦ ?_, fun h s g ↦ ?_⟩
  · let s : Finset ι := t.image Sigma.fst
    let fib : ∀ i : ι, Finset (J i) :=
      fun i ↦ t.preimage (Sigma.mk i) sigma_mk_injective.injOn
    have htsig : s.sigma fib = t := Finset.sigma_image_fst_preimage_mk t
    let g : ∀ i, K i := fun i ↦ ∑ j ∈ fib i, c ⟨i, j⟩ • e i j
    have hvec : ∑ i ∈ s, (Λ i).adjoint (g i) = ∑ p ∈ t, c p • inducedVectorFamily Λ e p := by
      rw [← htsig, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [g, map_sum, map_smul, inducedVectorFamily_apply]
    have hnorm : ∑ i ∈ s, ‖g i‖ ^ 2 = ∑ p ∈ t, ‖c p‖ ^ 2 := by
      rw [← htsig, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have horth := (e i).orthonormal.isRieszSequence
      have hlow := horth.le_norm_sum_sq (fib i) (fun j ↦ c ⟨i, j⟩)
      have hupp := horth.norm_sum_sq_le (fib i) (fun j ↦ c ⟨i, j⟩)
      simpa only [one_mul] using le_antisymm hupp hlow
    simpa only [hvec, hnorm] using h s g
  · let L : Filter (∀ i : ι, Finset (J i)) := Filter.pi (fun _ : ι ↦ atTop)
    let c : (Σ i, J i) → 𝕜 := fun p ↦ (e p.1).repr (g p.1) p.2
    have hvec_tendsto :
        Tendsto (fun U : ∀ i : ι, Finset (J i) ↦
          ‖∑ p ∈ s.sigma U, c p • inducedVectorFamily Λ e p‖ ^ 2)
          L (𝓝 (‖∑ i ∈ s, (Λ i).adjoint (g i)‖ ^ 2)) := by
      have hsum_eq : ∀ U : ∀ i : ι, Finset (J i),
          ∑ p ∈ s.sigma U, c p • inducedVectorFamily Λ e p =
          ∑ i ∈ s, (Λ i).adjoint (∑ j ∈ U i, c ⟨i, j⟩ • e i j) := fun U ↦ by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [map_sum, map_smul, inducedVectorFamily_apply]
      simp_rw [hsum_eq]
      have hsum_tendsto :
          Tendsto (fun U : ∀ i : ι, Finset (J i) ↦
            ∑ i ∈ s, (Λ i).adjoint (∑ j ∈ U i, c ⟨i, j⟩ • e i j))
            L (𝓝 (∑ i ∈ s, (Λ i).adjoint (g i))) := by
        refine tendsto_finsetSum s fun i _ ↦ ?_
        have hrepr : HasSum (fun j : J i ↦ c ⟨i, j⟩ • e i j) (g i) := (e i).hasSum_repr (g i)
        exact ((Λ i).adjoint.continuous.tendsto (g i)).comp
          (hrepr.comp (Filter.tendsto_eval_pi (fun _ : ι ↦ (atTop : Filter (Finset (J _)))) i))
      exact (continuous_norm.pow 2).continuousAt.tendsto.comp hsum_tendsto
    have hnorm_tendsto :
        Tendsto (fun U : ∀ i : ι, Finset (J i) ↦ ∑ p ∈ s.sigma U, ‖c p‖ ^ 2)
          L (𝓝 (∑ i ∈ s, ‖g i‖ ^ 2)) := by
      have hsum_eq : ∀ U : ∀ i : ι, Finset (J i),
          ∑ p ∈ s.sigma U, ‖c p‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ U i, ‖c ⟨i, j⟩‖ ^ 2 :=
        fun U ↦ Finset.sum_sigma s U (fun p ↦ ‖c p‖ ^ 2)
      simp_rw [hsum_eq]
      refine tendsto_finsetSum s fun i _ ↦ ?_
      have hsq : HasSum (fun j : J i ↦ ‖c ⟨i, j⟩‖ ^ 2) (‖g i‖ ^ 2) := by
        simpa only [c, HilbertBasis.repr_apply_apply] using
          hilbertBasis_hasSum_norm_inner_sq (e i) (g i)
      exact hsq.comp (Filter.tendsto_eval_pi (fun _ : ι ↦ (atTop : Filter (Finset (J _)))) i)
    exact ⟨le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hnorm_tendsto) hvec_tendsto
        (Eventually.of_forall fun U ↦ (h (s.sigma U) c).1),
      le_of_tendsto_of_tendsto hvec_tendsto (tendsto_const_nhds.mul hnorm_tendsto)
        (Eventually.of_forall fun U ↦ (h (s.sigma U) c).2)⟩

/-- Sun's theorem for g-Riesz sequences: `Λ` is a g-Riesz sequence if and only if
`inducedVectorFamily Λ e` is a Riesz sequence. -/
theorem isGRieszSequence_iff_inducedVectorFamily (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) :
    IsGRieszSequence Λ ↔ ∃ A B, IsRieszSequence 𝕜 (inducedVectorFamily Λ e) A B := by
  rw [isGRieszSequence_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦
    isGRieszSequenceWithBounds_iff_inducedVectorFamily e

/-- Sun's theorem for g-Riesz bases with explicit bounds: `Λ` is an `(A, B)`-g-Riesz basis if and
only if `inducedVectorFamily Λ e` is an `(A, B)`-Riesz basis. -/
theorem isGRieszBasisWithBounds_iff_inducedVectorFamily
    (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) :
    IsGRieszBasisWithBounds Λ A B ↔ IsRieszBasis 𝕜 (inducedVectorFamily Λ e) A B := by
  rw [isGRieszBasisWithBounds_iff, isRieszBasis_iff,
    isGComplete_iff_dense_span_inducedVectorFamily e,
    isGRieszSequenceWithBounds_iff_inducedVectorFamily e, and_comm]

/-- Sun's theorem for g-Riesz bases: `Λ` is a g-Riesz basis if and only if
`inducedVectorFamily Λ e` is a Riesz basis. -/
theorem isGRieszBasis_iff_inducedVectorFamily (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) :
    IsGRieszBasis Λ ↔ ∃ A B, IsRieszBasis 𝕜 (inducedVectorFamily Λ e) A B := by
  rw [isGRieszBasis_iff_exists_bounds]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦
    isGRieszBasisWithBounds_iff_inducedVectorFamily e

/-- Sun's theorem for g-biorthonormal pairs: `Λ` and `Θ` are g-biorthonormal if and only if their
induced vector families are biorthonormal on `Σ i, J i`. -/
theorem isGBiorthonormal_iff_inducedVectorFamily (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) :
    IsGBiorthonormal Λ Θ ↔
      (∀ p : Σ i, J i, ⟪inducedVectorFamily Λ e p, inducedVectorFamily Θ e p⟫_𝕜 = 1) ∧
      ∀ p q : Σ i, J i, p ≠ q → ⟪inducedVectorFamily Λ e p, inducedVectorFamily Θ e q⟫_𝕜 = 0 := by
  classical
  rw [isGBiorthonormal_iff]
  refine ⟨fun ⟨hsame, hne⟩ ↦ ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩, fun ⟨hdiag, hoff⟩ ↦ ?_⟩
  · rw [inducedVectorFamily_apply, inducedVectorFamily_apply, hsame p.1]
    have h1 := orthonormal_iff_ite.mp (e p.1).orthonormal p.2 p.2
    simpa only [↓reduceIte] using h1
  · rcases p with ⟨i₁, j₁⟩
    rcases q with ⟨i₂, j₂⟩
    by_cases hi : i₁ = i₂
    · subst hi
      have hj : j₁ ≠ j₂ := fun h ↦ hpq (h ▸ rfl)
      rw [inducedVectorFamily_apply, inducedVectorFamily_apply, hsame i₁]
      exact (e i₁).orthonormal.2 hj
    · rw [inducedVectorFamily_apply, inducedVectorFamily_apply]
      exact hne i₁ i₂ hi (e i₁ j₁) (e i₂ j₂)
  · refine ⟨fun i x y ↦ ?_, fun i₁ i₂ hi x y ↦ ?_⟩
    · have hleft : ∀ j : J i, Θ i ((Λ i).adjoint (e i j)) = e i j := by
        intro j
        refine sub_eq_zero.mp
          (hilbertBasis_eq_zero_of_forall_inner_eq_zero (e i) fun j' ↦ ?_)
        rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm]
        by_cases hjj : j = j'
        · subst hjj
          have h1 := hdiag ⟨i, j⟩
          have h2 := orthonormal_iff_ite.mp (e i).orthonormal j j
          simp only [inducedVectorFamily_apply] at h1
          simp only [↓reduceIte] at h2
          rw [h1, map_one, h2, sub_self]
        · have hne : (⟨i, j⟩ : Σ k, J k) ≠ ⟨i, j'⟩ := fun h ↦ hjj (eq_of_heq (Sigma.mk.inj h).2)
          have h0 := hoff ⟨i, j⟩ ⟨i, j'⟩ hne
          simp only [inducedVectorFamily_apply] at h0
          rw [h0, map_zero, (e i).orthonormal.2 (Ne.symm hjj), sub_self]
      have hright : Λ i ((Θ i).adjoint y) = y := by
        refine sub_eq_zero.mp
          (hilbertBasis_eq_zero_of_forall_inner_eq_zero (e i) fun j ↦ ?_)
        rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left,
          ContinuousLinearMap.adjoint_inner_right, hleft j, sub_self]
      rw [ContinuousLinearMap.adjoint_inner_left, hright]
    · have hleft : ∀ j : J i₁, Θ i₂ ((Λ i₁).adjoint (e i₁ j)) = 0 := by
        intro j
        refine hilbertBasis_eq_zero_of_forall_inner_eq_zero (e i₂) fun j' ↦ ?_
        rw [← ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm]
        have hne : (⟨i₁, j⟩ : Σ k, J k) ≠ ⟨i₂, j'⟩ := fun h ↦ hi (Sigma.mk.inj h).1
        have h0 := hoff ⟨i₁, j⟩ ⟨i₂, j'⟩ hne
        simp only [inducedVectorFamily_apply] at h0
        rw [h0, map_zero]
      have hright : Λ i₁ ((Θ i₂).adjoint y) = 0 := by
        refine hilbertBasis_eq_zero_of_forall_inner_eq_zero (e i₁) fun j ↦ ?_
        rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
          hleft j, inner_zero_left]
      rw [ContinuousLinearMap.adjoint_inner_left, hright, inner_zero_right]

/-- Sun's theorem for g-orthonormal bases: `Λ` is a g-orthonormal basis if and only if
`inducedVectorFamily Λ e` is orthonormal with dense `𝕜`-linear span in `H`. -/
theorem isGOrthonormalBasis_iff_inducedVectorFamily (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) :
    IsGOrthonormalBasis Λ ↔
      Orthonormal 𝕜 (inducedVectorFamily Λ e) ∧
        Dense (Submodule.span 𝕜 (Set.range (inducedVectorFamily Λ e)) : Set H) := by
  refine ⟨fun h ↦ ⟨?_, (isGComplete_iff_dense_span_inducedVectorFamily e).mp h.isGComplete⟩,
    fun ⟨horth, hdense⟩ ↦ ?_⟩
  · rw [orthonormal_iff_inner_self_one]
    have hbio : IsGBiorthonormal Λ Λ := isGBiorthonormal_iff.mpr
      ⟨(isGOrthonormalBasis_iff.mp h).1, (isGOrthonormalBasis_iff.mp h).2.1⟩
    exact (isGBiorthonormal_iff_inducedVectorFamily e).mp hbio
  · have hbio : IsGBiorthonormal Λ Λ :=
      (isGBiorthonormal_iff_inducedVectorFamily e).mpr
        ((orthonormal_iff_inner_self_one _).mp horth)
    rw [isGBiorthonormal_iff] at hbio
    let b : HilbertBasis (Σ i, J i) 𝕜 H :=
      HilbertBasis.mk horth (Submodule.dense_iff_topologicalClosure_eq_top.mp hdense).ge
    have hcoe : ⇑b = inducedVectorFamily Λ e := HilbertBasis.coe_mk horth _
    rw [isGOrthonormalBasis_iff]
    refine ⟨hbio.1, hbio.2, fun f ↦ ?_⟩
    exact (hasSum_sigma_norm_inner_inducedVectorFamily_sq_iff e f).mp
      (by simpa only [hcoe] using hilbertBasis_hasSum_norm_inner_sq b f)

/-- Sun's theorem for g-orthonormal bases in bundled `HilbertBasis` form: `Λ` is a g-orthonormal
basis if and only if `inducedVectorFamily Λ e` is the underlying vector family of some
`HilbertBasis (Σ i, J i) 𝕜 H`. -/
theorem isGOrthonormalBasis_iff_exists_hilbertBasis_inducedVectorFamily
    (e : ∀ i : ι, HilbertBasis (J i) 𝕜 (K i)) :
    IsGOrthonormalBasis Λ ↔
      ∃ b : HilbertBasis (Σ i, J i) 𝕜 H, ∀ p, b p = inducedVectorFamily Λ e p := by
  rw [isGOrthonormalBasis_iff_inducedVectorFamily e]
  refine ⟨fun ⟨horth, hdense⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · refine ⟨HilbertBasis.mk horth (Submodule.dense_iff_topologicalClosure_eq_top.mp hdense).ge,
      fun p ↦ ?_⟩
    exact congr_fun (HilbertBasis.coe_mk horth _) p
  · have hfun : ⇑b = inducedVectorFamily Λ e := funext hb
    exact ⟨hfun ▸ b.orthonormal, hfun ▸ Submodule.dense_iff_topologicalClosure_eq_top.mpr
      b.dense_span⟩

end SunDependent

/-! ### Constant-codomain specializations via `Equiv.sigmaEquivProd` -/

section SunProd

variable {𝕜 H ι K₀ J₀ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [CompleteSpace H] [NormedAddCommGroup K₀] [InnerProductSpace 𝕜 K₀] [CompleteSpace K₀]
variable {Λ Θ : ι → (H →L[𝕜] K₀)} {A B : ℝ}

/-- Constant-codomain Sun's theorem for `B`-g-Bessel families indexed on `ι × J₀`. -/
theorem isGBesselWithBound_iff_inducedProdFamily (e : HilbertBasis J₀ 𝕜 K₀) :
    IsGBesselWithBound Λ B ↔ IsBesselFamily 𝕜 (inducedProdFamily Λ e) B := by
  rw [isGBesselWithBound_iff_inducedVectorFamily (fun _ : ι ↦ e),
    ← inducedProdFamily_comp_sigmaEquivProd Λ e,
    isBesselFamily_comp_equiv_iff (Equiv.sigmaEquivProd ι J₀)]

/-- Constant-codomain Sun's theorem for g-Bessel families indexed on `ι × J₀`. -/
theorem isGBessel_iff_inducedProdFamily (e : HilbertBasis J₀ 𝕜 K₀) :
    IsGBessel Λ ↔ ∃ B, IsBesselFamily 𝕜 (inducedProdFamily Λ e) B := by
  rw [isGBessel_iff]
  exact exists_congr fun _ ↦ isGBesselWithBound_iff_inducedProdFamily e

/-- Constant-codomain Sun's theorem for `(A, B)`-g-frames indexed on `ι × J₀`. -/
theorem isGFrameWithBounds_iff_inducedProdFamily (e : HilbertBasis J₀ 𝕜 K₀) :
    IsGFrameWithBounds Λ A B ↔ IsHilbertFrame 𝕜 (inducedProdFamily Λ e) A B := by
  rw [isGFrameWithBounds_iff_inducedVectorFamily (fun _ : ι ↦ e),
    ← inducedProdFamily_comp_sigmaEquivProd Λ e,
    isHilbertFrame_comp_equiv_iff (Equiv.sigmaEquivProd ι J₀)]

/-- Constant-codomain Sun's theorem for g-frames indexed on `ι × J₀`. -/
theorem isGFrame_iff_inducedProdFamily (e : HilbertBasis J₀ 𝕜 K₀) :
    IsGFrame Λ ↔ ∃ A B, IsHilbertFrame 𝕜 (inducedProdFamily Λ e) A B := by
  rw [isGFrame_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ isGFrameWithBounds_iff_inducedProdFamily e

/-- Constant-codomain Sun's theorem for `A`-tight g-frames indexed on `ι × J₀`. -/
theorem isTightGFrameWithBound_iff_inducedProdFamily (e : HilbertBasis J₀ 𝕜 K₀) :
    IsTightGFrameWithBound Λ A ↔ IsTightFrame 𝕜 (inducedProdFamily Λ e) A := by
  rw [isTightGFrameWithBound_iff, isTightFrame_iff, isGFrameWithBounds_iff_inducedProdFamily e]

/-- Constant-codomain Sun's theorem for tight g-frames indexed on `ι × J₀`. -/
theorem isTightGFrame_iff_inducedProdFamily (e : HilbertBasis J₀ 𝕜 K₀) :
    IsTightGFrame Λ ↔ ∃ A, IsTightFrame 𝕜 (inducedProdFamily Λ e) A := by
  rw [isTightGFrame_iff]
  exact exists_congr fun _ ↦ isTightGFrameWithBound_iff_inducedProdFamily e

/-- Constant-codomain Sun's theorem for Parseval g-frames indexed on `ι × J₀`. -/
theorem isParsevalGFrame_iff_inducedProdFamily (e : HilbertBasis J₀ 𝕜 K₀) :
    IsParsevalGFrame Λ ↔ IsParsevalFrame 𝕜 (inducedProdFamily Λ e) := by
  rw [isParsevalGFrame_iff, isParsevalFrame_iff, isGFrameWithBounds_iff_inducedProdFamily e]

/-- Constant-codomain Sun's theorem for g-completeness indexed on `ι × J₀`. -/
theorem isGComplete_iff_dense_span_inducedProdFamily (e : HilbertBasis J₀ 𝕜 K₀) :
    IsGComplete Λ ↔ Dense (Submodule.span 𝕜 (Set.range (inducedProdFamily Λ e)) : Set H) := by
  rw [isGComplete_iff_dense_span_inducedVectorFamily (fun _ : ι ↦ e),
    ← inducedProdFamily_comp_sigmaEquivProd Λ e,
    (Equiv.sigmaEquivProd ι J₀).surjective.range_comp]

/-- Constant-codomain Sun's theorem for `(A, B)`-g-Riesz sequences indexed on `ι × J₀`. -/
theorem isGRieszSequenceWithBounds_iff_inducedProdFamily (e : HilbertBasis J₀ 𝕜 K₀) :
    IsGRieszSequenceWithBounds Λ A B ↔ IsRieszSequence 𝕜 (inducedProdFamily Λ e) A B := by
  rw [isGRieszSequenceWithBounds_iff_inducedVectorFamily (fun _ : ι ↦ e),
    ← inducedProdFamily_comp_sigmaEquivProd Λ e,
    isRieszSequence_comp_equiv_iff (Equiv.sigmaEquivProd ι J₀)]

/-- Constant-codomain Sun's theorem for g-Riesz sequences indexed on `ι × J₀`. -/
theorem isGRieszSequence_iff_inducedProdFamily (e : HilbertBasis J₀ 𝕜 K₀) :
    IsGRieszSequence Λ ↔ ∃ A B, IsRieszSequence 𝕜 (inducedProdFamily Λ e) A B := by
  rw [isGRieszSequence_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦
    isGRieszSequenceWithBounds_iff_inducedProdFamily e

/-- Constant-codomain Sun's theorem for `(A, B)`-g-Riesz bases indexed on `ι × J₀`. -/
theorem isGRieszBasisWithBounds_iff_inducedProdFamily (e : HilbertBasis J₀ 𝕜 K₀) :
    IsGRieszBasisWithBounds Λ A B ↔ IsRieszBasis 𝕜 (inducedProdFamily Λ e) A B := by
  rw [isGRieszBasisWithBounds_iff_inducedVectorFamily (fun _ : ι ↦ e),
    ← inducedProdFamily_comp_sigmaEquivProd Λ e,
    isRieszBasis_comp_equiv_iff (Equiv.sigmaEquivProd ι J₀)]

/-- Constant-codomain Sun's theorem for g-Riesz bases indexed on `ι × J₀`. -/
theorem isGRieszBasis_iff_inducedProdFamily (e : HilbertBasis J₀ 𝕜 K₀) :
    IsGRieszBasis Λ ↔ ∃ A B, IsRieszBasis 𝕜 (inducedProdFamily Λ e) A B := by
  rw [isGRieszBasis_iff_exists_bounds]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦
    isGRieszBasisWithBounds_iff_inducedProdFamily e

/-- Constant-codomain Sun's theorem for g-biorthonormal pairs indexed on `ι × J₀`. -/
theorem isGBiorthonormal_iff_inducedProdFamily (e : HilbertBasis J₀ 𝕜 K₀) :
    IsGBiorthonormal Λ Θ ↔
      (∀ p : ι × J₀, ⟪inducedProdFamily Λ e p, inducedProdFamily Θ e p⟫_𝕜 = 1) ∧
      ∀ p q : ι × J₀, p ≠ q → ⟪inducedProdFamily Λ e p, inducedProdFamily Θ e q⟫_𝕜 = 0 := by
  rw [isGBiorthonormal_iff_inducedVectorFamily (fun _ : ι ↦ e),
    ← inducedProdFamily_comp_sigmaEquivProd Λ e, ← inducedProdFamily_comp_sigmaEquivProd Θ e]
  set σ := Equiv.sigmaEquivProd ι J₀
  refine and_congr
    ⟨fun h p ↦ by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm p),
      fun h p ↦ h (σ p)⟩
    ⟨fun h p q hpq ↦ by
      have hne : σ.symm p ≠ σ.symm q := fun heq ↦ hpq (σ.symm.injective heq)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm p) (σ.symm q) hne,
      fun h p q hpq ↦ h (σ p) (σ q) fun heq ↦ hpq (σ.injective heq)⟩

/-- Constant-codomain Sun's theorem for g-orthonormal bases indexed on `ι × J₀`. -/
theorem isGOrthonormalBasis_iff_inducedProdFamily (e : HilbertBasis J₀ 𝕜 K₀) :
    IsGOrthonormalBasis Λ ↔
      Orthonormal 𝕜 (inducedProdFamily Λ e) ∧
        Dense (Submodule.span 𝕜 (Set.range (inducedProdFamily Λ e)) : Set H) := by
  rw [isGOrthonormalBasis_iff_inducedVectorFamily (fun _ : ι ↦ e),
    ← inducedProdFamily_comp_sigmaEquivProd Λ e,
    orthonormal_comp_equiv_iff (Equiv.sigmaEquivProd ι J₀),
    (Equiv.sigmaEquivProd ι J₀).surjective.range_comp]

/-- Constant-codomain Sun's theorem for g-orthonormal bases in bundled `HilbertBasis` form
indexed on `ι × J₀`. -/
theorem isGOrthonormalBasis_iff_exists_hilbertBasis_inducedProdFamily (e : HilbertBasis J₀ 𝕜 K₀) :
    IsGOrthonormalBasis Λ ↔
      ∃ b : HilbertBasis (ι × J₀) 𝕜 H, ∀ p, b p = inducedProdFamily Λ e p := by
  rw [isGOrthonormalBasis_iff_inducedProdFamily e]
  refine ⟨fun ⟨horth, hdense⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · refine ⟨HilbertBasis.mk horth (Submodule.dense_iff_topologicalClosure_eq_top.mp hdense).ge,
      fun p ↦ ?_⟩
    exact congr_fun (HilbertBasis.coe_mk horth _) p
  · have hfun : ⇑b = inducedProdFamily Λ e := funext hb
    exact ⟨hfun ▸ b.orthonormal, hfun ▸ Submodule.dense_iff_topologicalClosure_eq_top.mpr
      b.dense_span⟩

end SunProd

/-! ### Domain-authentic nontrivial witnesses -/

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Non-vacuity and separation witnesses for `inducedVectorFamily` and `inducedProdFamily` on the
nontrivial Hilbert space `EuclideanSpace 𝕜 (Fin 2)`: a tight frame induced by two copies of the
identity operator that fails to be a Riesz sequence, and an orthonormal Hilbert basis induced by
the standard scalar g-orthonormal basis. -/
theorem exists_inducedFamily_witnesses_euclideanFinTwo :
    let e := (EuclideanSpace.basisFun (Fin 2) 𝕜).toHilbertBasis
    let e₁ := (OrthonormalBasis.singleton (Fin 1) 𝕜).toHilbertBasis
    (IsTightFrame 𝕜
        (inducedProdFamily (fun _ : Fin 2 ↦ ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2))) e)
        2 ∧
      ¬ ∃ A B, IsRieszSequence 𝕜
        (inducedProdFamily (fun _ : Fin 2 ↦ ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2))) e)
        A B) ∧
    (∃ b : HilbertBasis (Σ _ : Fin 2, Fin 1) 𝕜 (EuclideanSpace 𝕜 (Fin 2)),
      ∀ p, b p = inducedVectorFamily
        (scalarGFamily 𝕜 (EuclideanSpace.basisFun (Fin 2) 𝕜 : Fin 2 → EuclideanSpace 𝕜 (Fin 2)))
        (fun _ ↦ e₁) p) := by
  dsimp only
  set e := (EuclideanSpace.basisFun (Fin 2) 𝕜).toHilbertBasis
  set e₁ := (OrthonormalBasis.singleton (Fin 1) 𝕜).toHilbertBasis
  refine ⟨⟨(isTightGFrameWithBound_iff_inducedProdFamily e).mp
      isTightGFrameWithBound_const_id_finTwo, ?_⟩, ?_⟩
  · rw [← isGRieszSequence_iff_inducedProdFamily e]
    exact not_isGRieszSequence_const_id_finTwo
  · rw [← isGOrthonormalBasis_iff_exists_hilbertBasis_inducedVectorFamily (fun _ : Fin 2 ↦ e₁)]
    exact isGOrthonormalBasis_scalarGFamily_basisFun_finTwo

end Witnesses

end InnerProductSpace
