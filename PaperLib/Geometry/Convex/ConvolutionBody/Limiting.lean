module

public import PaperLib.Geometry.Convex.ProjectionBody
public import PaperLib.Geometry.Convex.ConvolutionBody.Basic

import PaperLib.Analysis.Convex.DirectionalDerivative
import TauCeti.Analysis.Convex.Measure

/-!
# Tsolomitis's Limiting Convolution Body and Polar Projection Bodies

Theory of Tsolomitis's limiting convolution body
$C_1(K, L) = \frac{1}{\dim E}\,\overline{\bigcup_{\theta \in [0, 1)}
  (1 - \theta^{1/\dim E})^{-1} (K +_\theta L)}$
for subsets and full-dimensional convex bodies in finite-dimensional real inner product spaces:
closedness, containment, symmetries, centered convexity, monotone volume convergence and Hausdorff
convergence of $(1 - \theta)^{-1}(K +_\theta L)$ to $C_1(K, L)$ as $\theta \to 1^-$, Cauchy's
directional overlap derivative, the polar projection body identity $C_1(K, -K) = \mathrm{vol}(K)
\Pi^* K$, the simplex specialization $C_1(K, -K) = \frac{1}{\dim E}(K - K)$, and explicit 1D
interval formulas and unbounded $n$-dimensional Euclidean ball witnesses.

## Main declarations

- **Limiting convolution body (`PaperLib.Convex.limitingConvolutionBody`)**:
  `PaperLib.Convex.limitingConvolutionBody_def`, `PaperLib.Convex.isClosed_limitingConvolutionBody`,
  `PaperLib.Convex.inv_one_sub_rpow_smul_thetaConvolutionBody_subset_smul_limitingConvolutionBody`,
  `PaperLib.Convex.div_finrank_inv_one_sub_rpow_smul_thetaConvolutionBody_subset`,
  `PaperLib.Convex.limitingConvolutionBody_comm`, `PaperLib.Convex.limitingConvolutionBody_neg_neg`,
  `PaperLib.Convex.limitingConvolutionBody_smul_pos`.
- **Centered convexity and monotone volume convergence**:
  `PaperLib.Convex.convex_limitingConvolutionBody`,
  `PaperLib.Convex.zero_mem_interior_limitingConvolutionBody`,
  `PaperLib.Convex.iSup_volume_thetaConvolutionBody_eq_volume_limitingConvolutionBody`,
  `PaperLib.Convex.tendsto_volume_div_finrank_thetaConvolutionBody`,
  `PaperLib.Convex.tendsto_volume_inv_one_sub_thetaConvolutionBody`.
- **Boundedness, finite-volume equivalence, and Hausdorff convergence**:
  `PaperLib.Convex.maxOverlap_eq_crossCovariogram_zero_of_isBounded_limitingConvolutionBody`,
  `PaperLib.Convex.isConvexBody_limitingConvolutionBody_of_isBounded`,
  `PaperLib.Convex.isBounded_limitingConvolutionBody_iff_volume_ne_top`,
  `PaperLib.Convex.tendsto_volumeReal_inv_one_sub_thetaConvolutionBody`,
  `PaperLib.Convex.tendsto_hausdorffDist_inv_one_sub_thetaConvolutionBody`.
- **Cauchy's covariogram derivative and polar projection body identity**:
  `PaperLib.Convex.hasDerivWithinAt_covariogram_zero`,
  `PaperLib.Convex.isBounded_limitingConvolutionBody_neg_right`,
  `PaperLib.Convex.limitingConvolutionBody_neg_right_eq_volumeReal_smul_polarProjectionBody`,
  `PaperLib.Convex.isConvexBody_limitingConvolutionBody_neg_right`,
  `PaperLib.Convex.limitingConvolutionBody_neg_right_of_isSimplex`.
- **Explicit 1D interval formulas and unbounded Euclidean ball witnesses**:
  `PaperLib.Convex.crossCovariogram_Icc`, `PaperLib.Convex.maxOverlap_Icc`,
  `PaperLib.Convex.thetaConvolutionBody_Icc`, `PaperLib.Convex.crossCovariogram_Icc_zero_one_neg`,
  `PaperLib.Convex.thetaConvolutionBody_Icc_zero_one_neg`,
  `PaperLib.Convex.limitingConvolutionBody_Icc_zero_one_neg`,
  `PaperLib.Convex.maxOverlap_closedBall_one_two`,
  `PaperLib.Convex.closedBall_subset_thetaConvolutionBody_closedBall_one_two`,
  `PaperLib.Convex.limitingConvolutionBody_closedBall_one_two`,
  `PaperLib.Convex.not_isBounded_limitingConvolutionBody_closedBall_one_two`,
  `PaperLib.Convex.volume_limitingConvolutionBody_closedBall_one_two`.

## References

- M. Schmuckenschläger, *The distribution function of the convolution square of a convex symmetric
  body in $\mathbb{R}^n$*, Israel J. Math. (1992). DOI: `10.1007/bf02808061`.
- R. J. Gardner, *Geometric Tomography*, 2nd ed., Cambridge University Press, 2006.
  DOI: `10.1017/cbo9781107341029`.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge University Press,
  2013. DOI: `10.1017/cbo9781139003858`.
-/

public section

open Convex Filter MeasureTheory Metric Module Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace PaperLib.Convex

/-! ### 1. Definition and basic API of Tsolomitis's limiting convolution body -/

section DefAndContainment

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [MeasureSpace E]

/-- **Tsolomitis's limiting convolution body** $C_1(K, L)$ of two sets `K, L ⊆ E`, defined as
$\frac{1}{\dim E}\,\overline{\bigcup_{\theta \in [0, 1)}
  (1 - \theta^{1/\dim E})^{-1} (K +_\theta L)}$. -/
noncomputable def limitingConvolutionBody (K L : Set E) : Set E :=
  (1 / (Module.finrank ℝ E : ℝ)) •
    closure (⋃ θ ∈ Set.Ico (0 : ℝ) 1,
      (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ)))⁻¹ • thetaConvolutionBody θ K L)

/-- Definitional unfolding of `PaperLib.Convex.limitingConvolutionBody`. -/
theorem limitingConvolutionBody_def (K L : Set E) :
    limitingConvolutionBody K L =
      (1 / (Module.finrank ℝ E : ℝ)) •
        closure (⋃ θ ∈ Set.Ico (0 : ℝ) 1,
          (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ)))⁻¹ • thetaConvolutionBody θ K L) := by rfl

/-- In positive finite dimension, every normalized $\theta$-convolution body
$(1 - \theta^{1/\dim E})^{-1} (K +_\theta L)$ ($\theta \in [0, 1)$) is contained in
$(\dim E) \cdot C_1(K, L)$. -/
theorem inv_one_sub_rpow_smul_thetaConvolutionBody_subset_smul_limitingConvolutionBody
    (hn : 0 < Module.finrank ℝ E) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (K L : Set E) :
    (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ)))⁻¹ • thetaConvolutionBody θ K L ⊆
      (Module.finrank ℝ E : ℝ) • limitingConvolutionBody K L := by
  have hn_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [limitingConvolutionBody_def, smul_smul, mul_one_div_cancel hn_ne, one_smul]
  exact fun x hx ↦ subset_closure (mem_iUnion₂.mpr ⟨θ, hθ, hx⟩)

/-- In positive finite dimension, every dimension-rescaled $\theta$-convolution body
$\frac{1}{\dim E}(1 - \theta^{1/\dim E})^{-1}(K +_\theta L)$ ($\theta \in [0, 1)$) is contained in
`limitingConvolutionBody K L`. -/
theorem div_finrank_inv_one_sub_rpow_smul_thetaConvolutionBody_subset
    (hn : 0 < Module.finrank ℝ E) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (K L : Set E) :
    (1 / (Module.finrank ℝ E : ℝ)) •
        ((1 - θ ^ (1 / (Module.finrank ℝ E : ℝ)))⁻¹ • thetaConvolutionBody θ K L) ⊆
      limitingConvolutionBody K L := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hxy⟩ :=
    inv_one_sub_rpow_smul_thetaConvolutionBody_subset_smul_limitingConvolutionBody hn hθ K L hy
  dsimp only
  rwa [← hxy, smul_smul, one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'), one_smul]

end DefAndContainment

section ClosedAndSymmetries

private lemma image_smulOfNeZero_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] {c : ℝ} (hc : c ≠ 0) (S : Set E) :
    (Homeomorph.smulOfNeZero c hc) '' S = c • S := by
  ext x; simp only [mem_image, Homeomorph.smulOfNeZero_apply, mem_smul_set]

private lemma closure_smul_of_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] {c : ℝ} (hc : c ≠ 0) (S : Set E) :
    closure (c • S) = c • closure S := by
  rw [← image_smulOfNeZero_eq hc S, ← image_smulOfNeZero_eq hc (closure S),
    (Homeomorph.smulOfNeZero c hc).image_closure]

/-- In positive finite dimension, `limitingConvolutionBody K L` is closed whenever scalar
multiplication is continuous. -/
theorem isClosed_limitingConvolutionBody {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] [MeasureSpace E]
    (hn : 0 < Module.finrank ℝ E) (K L : Set E) :
    IsClosed (limitingConvolutionBody K L) := by
  rw [limitingConvolutionBody_def,
    ← closure_smul_of_ne_zero (one_div_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))]
  exact isClosed_closure

/-- Commutativity of `limitingConvolutionBody` under an additive left- and negation-invariant
measure: $C_1(K, L) = C_1(L, K)$. -/
theorem limitingConvolutionBody_comm {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [MeasureSpace E] [MeasurableAdd E] [MeasurableNeg E]
    [(volume : Measure E).IsAddLeftInvariant] [(volume : Measure E).IsNegInvariant]
    (K L : Set E) : limitingConvolutionBody K L = limitingConvolutionBody L K := by
  simp_rw [limitingConvolutionBody_def, thetaConvolutionBody_comm _ K L]

/-- Simultaneous negation equivariance of `limitingConvolutionBody`:
$C_1(-K, -L) = -C_1(K, L)$. -/
theorem limitingConvolutionBody_neg_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousNeg E] [MeasureSpace E] [MeasurableNeg E]
    [(volume : Measure E).IsNegInvariant] (K L : Set E) :
    limitingConvolutionBody (-K) (-L) = -limitingConvolutionBody K L := by
  have hsmul_neg (c : ℝ) (S : Set E) : c • (-S) = -(c • S) := by
    ext x; simp only [Set.mem_neg, mem_smul_set]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨-y, hy, by rw [smul_neg, hxy]⟩,
      fun ⟨y, hy, hxy⟩ ↦ ⟨-y, by rwa [neg_neg], by rw [smul_neg, hxy, neg_neg]⟩⟩
  have hbiUnion_neg (F : ℝ → Set E) :
      (⋃ θ ∈ Set.Ico (0 : ℝ) 1, -F θ) = -(⋃ θ ∈ Set.Ico (0 : ℝ) 1, F θ) := by
    ext x; simp only [mem_iUnion, exists_prop, Set.mem_neg]
  have hcl_neg (S : Set E) : closure (-S) = -closure S := by
    have himg (T : Set E) : (Homeomorph.neg E) '' T = -T := image_neg_eq_neg
    rw [← himg S, ← himg (closure S), (Homeomorph.neg E).image_closure]
  rw [limitingConvolutionBody_def, limitingConvolutionBody_def]
  simp_rw [thetaConvolutionBody_neg_neg, hsmul_neg]
  rw [hbiUnion_neg, hcl_neg, hsmul_neg]

/-- Positive homogeneity of `limitingConvolutionBody`: for $c > 0$,
$C_1(cK, cL) = c\,C_1(K, L)$. -/
theorem limitingConvolutionBody_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {c : ℝ} (hc : 0 < c) (K L : Set E) :
    limitingConvolutionBody (c • K) (c • L) = c • limitingConvolutionBody K L := by
  have hbiUnion_smul (F : ℝ → Set E) :
      (⋃ θ ∈ Set.Ico (0 : ℝ) 1, c • F θ) = c • (⋃ θ ∈ Set.Ico (0 : ℝ) 1, F θ) := by
    ext x; simp only [mem_iUnion, exists_prop, mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  rw [limitingConvolutionBody_def, limitingConvolutionBody_def]
  simp_rw [thetaConvolutionBody_smul_pos hc, smul_comm _ c]
  rw [hbiUnion_smul, closure_smul_of_ne_zero hc.ne', smul_comm _ c]

end ClosedAndSymmetries

/-! ### 2. Centered convexity and monotone volume convergence -/

section RealRatioHelpers

private lemma one_sub_rpow_pos {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    0 < 1 - θ ^ (1 / (n : ℝ)) :=
  sub_pos.mpr (Real.rpow_lt_one hθ.1 hθ.2 (by positivity))

private lemma tendsto_nat_mul_one_sub_rpow_div_one_sub {n : ℕ} (hn : 0 < n) :
    Tendsto (fun θ : ℝ ↦ (n : ℝ) * (1 - θ ^ (1 / (n : ℝ))) / (1 - θ)) (𝓝[<] 1) (𝓝 1) := by
  set α : ℝ := 1 / (n : ℝ)
  have hd : HasDerivAt (fun θ : ℝ ↦ θ ^ α) α 1 := by
    simpa [Real.one_rpow] using Real.hasDerivAt_rpow_const (p := α) (Or.inl one_ne_zero)
  have hsl : Tendsto (fun θ : ℝ ↦ (1 - θ ^ α) / (1 - θ)) (𝓝[<] 1) (𝓝 α) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE 1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ _
    rw [slope_def_field, Real.one_rpow]
    calc (θ ^ α - 1) / (θ - 1) = -(1 - θ ^ α) / -(1 - θ) := by ring_nf
      _ = (1 - θ ^ α) / (1 - θ) := neg_div_neg_eq _ _
  have hmul := hsl.const_mul (n : ℝ)
  rw [show (n : ℝ) * α = 1 from mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne')] at hmul
  exact hmul.congr fun _ ↦ (mul_div_assoc _ _ _).symm

end RealRatioHelpers

section CenteredAndVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def rescaledThetaBody (θ : ℝ) (K L : Set E) : Set E :=
  (1 / (Module.finrank ℝ E : ℝ)) •
    ((1 - θ ^ (1 / (Module.finrank ℝ E : ℝ)))⁻¹ • thetaConvolutionBody θ K L)

private lemma rescaledThetaBody_mono (hn : 0 < Module.finrank ℝ E) {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hmax : maxOverlap K L = crossCovariogram K L 0) {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 ≤ θ₁) (hθ₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ < 1) :
    rescaledThetaBody θ₁ K L ⊆ rescaledThetaBody θ₂ K L :=
  smul_set_mono (inv_one_sub_rpow_smul_thetaConvolutionBody_mono hn hK hL hmax hθ₁ hθ₁₂ hθ₂)

private lemma isConvexBody_rescaledThetaBody (hn : 0 < Module.finrank ℝ E) {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    IsConvexBody (rescaledThetaBody θ K L) :=
  ((isConvexBody_thetaConvolutionBody hK hL hθ.1 hθ.2).smul
    (inv_ne_zero (one_sub_rpow_pos hn hθ).ne')).smul (one_div_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))

private lemma zero_mem_interior_rescaledThetaBody (hn : 0 < Module.finrank ℝ E) {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hmax : maxOverlap K L = crossCovariogram K L 0) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    (0 : E) ∈ interior (rescaledThetaBody θ K L) := by
  have hc : (1 / (Module.finrank ℝ E : ℝ)) * (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ)))⁻¹ ≠ 0 :=
    mul_ne_zero (one_div_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
      (inv_ne_zero (one_sub_rpow_pos hn hθ).ne')
  rw [rescaledThetaBody, smul_smul, ← image_smulOfNeZero_eq hc, ← Homeomorph.image_interior]
  exact ⟨0, zero_mem_interior_thetaConvolutionBody_of_maxOverlap_eq_zero hK hL hθ.2 hmax, by simp⟩

private lemma limitingConvolutionBody_eq_closure_biUnion_rescaled
    (hn : 0 < Module.finrank ℝ E) (K L : Set E) :
    limitingConvolutionBody K L =
      closure (⋃ θ ∈ Set.Ico (0 : ℝ) 1, rescaledThetaBody θ K L) := by
  have hc : (1 / (Module.finrank ℝ E : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have hbi : (⋃ θ ∈ Set.Ico (0 : ℝ) 1, rescaledThetaBody θ K L) =
      (1 / (Module.finrank ℝ E : ℝ)) • (⋃ θ ∈ Set.Ico (0 : ℝ) 1,
        (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ)))⁻¹ • thetaConvolutionBody θ K L) := by
    ext x; simp only [rescaledThetaBody, mem_iUnion, exists_prop,
      mem_smul_set_iff_inv_smul_mem₀ hc]
  rw [hbi, closure_smul_of_ne_zero hc, limitingConvolutionBody_def]

private lemma convex_biUnion_rescaledThetaBody (hn : 0 < Module.finrank ℝ E) {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hmax : maxOverlap K L = crossCovariogram K L 0) :
    Convex ℝ (⋃ θ ∈ Set.Ico (0 : ℝ) 1, rescaledThetaBody θ K L) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨θ₁, hθ₁, hx₁⟩ := mem_iUnion₂.mp hx; obtain ⟨θ₂, hθ₂, hy₂⟩ := mem_iUnion₂.mp hy
  refine mem_iUnion₂.mpr ⟨max θ₁ θ₂, ⟨le_max_of_le_left hθ₁.1, max_lt hθ₁.2 hθ₂.2⟩, ?_⟩
  exact (isConvexBody_rescaledThetaBody hn hK hL
      ⟨le_max_of_le_left hθ₁.1, max_lt hθ₁.2 hθ₂.2⟩).convex
    (rescaledThetaBody_mono hn hK hL hmax hθ₁.1 (le_max_left _ _) (max_lt hθ₁.2 hθ₂.2) hx₁)
    (rescaledThetaBody_mono hn hK hL hmax hθ₂.1 (le_max_right _ _) (max_lt hθ₁.2 hθ₂.2) hy₂)
    ha hb hab

/-- If full-dimensional convex bodies `K` and `L` in positive dimension attain `maxOverlap K L` at
the origin, then `limitingConvolutionBody K L` is convex. -/
theorem convex_limitingConvolutionBody (hn : 0 < Module.finrank ℝ E) {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hmax : maxOverlap K L = crossCovariogram K L 0) :
    Convex ℝ (limitingConvolutionBody K L) := by
  rw [limitingConvolutionBody_eq_closure_biUnion_rescaled hn K L]
  exact (convex_biUnion_rescaledThetaBody hn hK hL hmax).closure

/-- If full-dimensional convex bodies `K` and `L` in positive dimension attain `maxOverlap K L` at
the origin, then `0 ∈ interior (limitingConvolutionBody K L)`. -/
theorem zero_mem_interior_limitingConvolutionBody (hn : 0 < Module.finrank ℝ E) {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hmax : maxOverlap K L = crossCovariogram K L 0) :
    (0 : E) ∈ interior (limitingConvolutionBody K L) :=
  interior_mono
    (div_finrank_inv_one_sub_rpow_smul_thetaConvolutionBody_subset hn ⟨le_rfl, zero_lt_one⟩ K L)
    (zero_mem_interior_rescaledThetaBody hn hK hL hmax ⟨le_rfl, zero_lt_one⟩)

/-- **Supremum volume identity**: if full-dimensional convex bodies `K` and `L` in positive
dimension attain `maxOverlap K L` at the origin, the supremum of the volumes of
$\frac{1}{\dim E}(1 - \theta^{1/\dim E})^{-1}(K +_\theta L)$ over $\theta \in [0, 1)$ equals
`volume (limitingConvolutionBody K L)`. -/
theorem iSup_volume_thetaConvolutionBody_eq_volume_limitingConvolutionBody
    (hn : 0 < Module.finrank ℝ E) {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hmax : maxOverlap K L = crossCovariogram K L 0) :
    (⨆ θ : Set.Ico (0 : ℝ) 1,
        volume ((1 / (Module.finrank ℝ E : ℝ)) •
          ((1 - (θ : ℝ) ^ (1 / (Module.finrank ℝ E : ℝ)))⁻¹ •
            thetaConvolutionBody (θ : ℝ) K L))) =
      volume (limitingConvolutionBody K L) := by
  set W : Set E := ⋃ θ ∈ Set.Ico (0 : ℝ) 1, rescaledThetaBody θ K L
  have hvol_cl : volume (limitingConvolutionBody K L) = volume W := by
    rw [limitingConvolutionBody_eq_closure_biUnion_rescaled hn K L]
    exact measure_congr (closure_ae_eq_of_null_frontier
      ((convex_biUnion_rescaledThetaBody hn hK hL hmax).addHaar_frontier volume))
  let seq : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 1)⁻¹
  have hseq_mem (k : ℕ) : seq k ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith)),
      sub_lt_self 1 (inv_pos.mpr (by positivity))⟩
  have hseq_mono : Monotone fun k : ℕ ↦ rescaledThetaBody (seq k) K L := fun i j hij ↦
    rescaledThetaBody_mono hn hK hL hmax (hseq_mem i).1
      (sub_le_sub_left (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)) 1)
      (hseq_mem j).2
  have hW_eq : W = ⋃ k : ℕ, rescaledThetaBody (seq k) K L := by
    refine Subset.antisymm (fun x hx ↦ ?_)
      (iUnion_subset fun k _ hx ↦ mem_iUnion₂.mpr ⟨seq k, hseq_mem k, hx⟩)
    obtain ⟨θ, hθ, hxθ⟩ := mem_iUnion₂.mp hx
    obtain ⟨k, hk⟩ := exists_nat_gt (1 - θ)⁻¹
    have hθ_lt : θ < seq k := by
      linarith [(inv_lt_comm₀ (by positivity) (sub_pos.mpr hθ.2)).mpr
        (by linarith : (1 - θ)⁻¹ < (k : ℝ) + 1)]
    exact mem_iUnion.mpr
      ⟨k, rescaledThetaBody_mono hn hK hL hmax hθ.1 hθ_lt.le (hseq_mem k).2 hxθ⟩
  refine le_antisymm (iSup_le fun θ ↦ measure_mono
      (div_finrank_inv_one_sub_rpow_smul_thetaConvolutionBody_subset hn θ.2 K L)) ?_
  rw [hvol_cl, hW_eq, hseq_mono.measure_iUnion]
  exact iSup_le fun k ↦ le_iSup
    (fun θ : Set.Ico (0 : ℝ) 1 ↦ volume (rescaledThetaBody (θ : ℝ) K L)) ⟨seq k, hseq_mem k⟩

/-- **Monotone volume convergence**: if full-dimensional convex bodies `K` and `L` in positive
dimension attain `maxOverlap K L` at the origin, the volumes of
$\frac{1}{\dim E}(1 - \theta^{1/\dim E})^{-1}(K +_\theta L)$ converge to
`volume (limitingConvolutionBody K L)` as $\theta \to 1^-$. -/
theorem tendsto_volume_div_finrank_thetaConvolutionBody
    (hn : 0 < Module.finrank ℝ E) {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hmax : maxOverlap K L = crossCovariogram K L 0) :
    Tendsto
      (fun θ : ℝ ↦ volume ((1 / (Module.finrank ℝ E : ℝ)) •
        ((1 - θ ^ (1 / (Module.finrank ℝ E : ℝ)))⁻¹ • thetaConvolutionBody θ K L)))
      (𝓝[<] 1) (𝓝 (volume (limitingConvolutionBody K L))) := by
  rw [← iSup_volume_thetaConvolutionBody_eq_volume_limitingConvolutionBody hn hK hL hmax]
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨θ₀, hθ₀⟩ := lt_iSup_iff.mp ha
    filter_upwards [Ico_mem_nhdsLT θ₀.2.2] with θ hθ
    exact hθ₀.trans_le (measure_mono (rescaledThetaBody_mono hn hK hL hmax θ₀.2.1 hθ.1 hθ.2))
  · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with θ hθ
    exact (le_iSup (fun t : Set.Ico (0 : ℝ) 1 ↦ volume (rescaledThetaBody (t : ℝ) K L))
      ⟨θ, hθ⟩).trans_lt hb

private lemma inv_one_sub_smul_eq_ratio_smul_rescaledThetaBody (hn : 0 < Module.finrank ℝ E)
    {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (K L : Set E) :
    (1 - θ)⁻¹ • thetaConvolutionBody θ K L =
      ((Module.finrank ℝ E : ℝ) * (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ))) / (1 - θ)) •
        rescaledThetaBody θ K L := by
  have hn_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1t_ne : 1 - θ ^ (1 / (Module.finrank ℝ E : ℝ)) ≠ 0 := (one_sub_rpow_pos hn hθ).ne'
  have h1θ_ne : 1 - θ ≠ 0 := (sub_pos.mpr hθ.2).ne'
  rw [rescaledThetaBody, smul_smul, smul_smul]; congr 1; field_simp [hn_ne, h1t_ne, h1θ_ne]

/-- If full-dimensional convex bodies `K` and `L` in positive dimension attain `maxOverlap K L` at
the origin, the volumes of $(1 - \theta)^{-1}(K +_\theta L)$ converge to
`volume (limitingConvolutionBody K L)` in `ℝ≥0∞` as $\theta \to 1^-$. -/
theorem tendsto_volume_inv_one_sub_thetaConvolutionBody
    (hn : 0 < Module.finrank ℝ E) {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hmax : maxOverlap K L = crossCovariogram K L 0) :
    Tendsto (fun θ : ℝ ↦ volume ((1 - θ)⁻¹ • thetaConvolutionBody θ K L))
      (𝓝[<] 1) (𝓝 (volume (limitingConvolutionBody K L))) := by
  let μ : ℝ → ℝ := fun θ ↦
    (Module.finrank ℝ E : ℝ) * (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ))) / (1 - θ)
  have hμ_lim : Tendsto (fun θ ↦ ENNReal.ofReal (μ θ ^ Module.finrank ℝ E)) (𝓝[<] 1) (𝓝 1) := by
    have hpow := (tendsto_nat_mul_one_sub_rpow_div_one_sub hn).pow (Module.finrank ℝ E)
    rw [← show ENNReal.ofReal (1 ^ Module.finrank ℝ E) = 1 by simp]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpow
  have hprod := ENNReal.Tendsto.mul hμ_lim (Or.inl one_ne_zero)
    (tendsto_volume_div_finrank_thetaConvolutionBody hn hK hL hmax) (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with θ hθ
  have hμ_pos : 0 < μ θ := div_pos
    (mul_pos (Nat.cast_pos.mpr hn) (one_sub_rpow_pos hn hθ)) (sub_pos.mpr hθ.2)
  rw [inv_one_sub_smul_eq_ratio_smul_rescaledThetaBody hn hθ K L,
    Measure.addHaar_smul_of_nonneg volume hμ_pos.le]; rfl

end CenteredAndVolume

/-! ### 3. Boundedness, finite-volume equivalence, and Hausdorff convergence -/

section BoundedAndHausdorff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If `limitingConvolutionBody K L` is bounded for full-dimensional convex bodies `K` and `L` in
positive dimension, then `maxOverlap K L = crossCovariogram K L 0` automatically holds. -/
theorem maxOverlap_eq_crossCovariogram_zero_of_isBounded_limitingConvolutionBody
    (hn : 0 < Module.finrank ℝ E) {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hbdd : Bornology.IsBounded (limitingConvolutionBody K L)) :
    maxOverlap K L = crossCovariogram K L 0 := by
  obtain ⟨R, _, hR⟩ := hbdd.exists_pos_norm_le
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hn
  obtain ⟨z₀, hz₀_add, hz₀_max⟩ := exists_mem_add_crossCovariogram_eq_maxOverlap hK hL
  suffices hz₀ : z₀ = 0 by rw [← hz₀_max, hz₀]
  by_contra hz₀_ne
  have hnorm_le : ∀ᶠ θ in 𝓝[<] (1 : ℝ),
      ‖z₀‖ ≤ ((Module.finrank ℝ E : ℝ) * R) * (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ))) := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with θ hθ
    have hz₀_mem : z₀ ∈ thetaConvolutionBody θ K L := mem_thetaConvolutionBody_iff.mpr ⟨hz₀_add,
      (mul_le_mul_of_nonneg_right hθ.2.le (maxOverlap_nonneg K L)).trans_eq
        (by rw [one_mul, hz₀_max])⟩
    have hle := hR _ (div_finrank_inv_one_sub_rpow_smul_thetaConvolutionBody_subset hn hθ K L
      (smul_mem_smul_set (smul_mem_smul_set hz₀_mem)))
    have h1t_pos := one_sub_rpow_pos hn hθ
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hn_pos).le,
      Real.norm_of_nonneg (inv_nonneg.mpr h1t_pos.le)] at hle
    have hm := mul_le_mul_of_nonneg_left hle (mul_pos hn_pos h1t_pos).le
    have hcan : ((Module.finrank ℝ E : ℝ) * (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ)))) *
        (1 / (Module.finrank ℝ E : ℝ) *
          ((1 - θ ^ (1 / (Module.finrank ℝ E : ℝ)))⁻¹ * ‖z₀‖)) = ‖z₀‖ := by
      field_simp [hn_pos.ne', h1t_pos.ne']
    linarith
  have htend : Tendsto
      (fun θ : ℝ ↦ ((Module.finrank ℝ E : ℝ) * R) *
        (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ)))) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt
        (fun θ : ℝ ↦ ((Module.finrank ℝ E : ℝ) * R) *
          (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ)))) 1 :=
      continuousAt_const.mul (continuousAt_const.sub
        (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)))
    simpa [Real.one_rpow] using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact (norm_pos_iff.mpr hz₀_ne).not_ge
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend hnorm_le)

/-- Whenever `limitingConvolutionBody K L` is bounded for full-dimensional convex bodies `K` and
`L` in positive dimension, it is itself a full-dimensional convex body. -/
theorem isConvexBody_limitingConvolutionBody_of_isBounded
    (hn : 0 < Module.finrank ℝ E) {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hbdd : Bornology.IsBounded (limitingConvolutionBody K L)) :
    IsConvexBody (limitingConvolutionBody K L) := by
  have hmax := maxOverlap_eq_crossCovariogram_zero_of_isBounded_limitingConvolutionBody hn hK hL
    hbdd
  exact ⟨convex_limitingConvolutionBody hn hK hL hmax,
    Metric.isCompact_of_isClosed_isBounded (isClosed_limitingConvolutionBody hn K L) hbdd,
    ⟨0, zero_mem_interior_limitingConvolutionBody hn hK hL hmax⟩⟩

/-- Under `maxOverlap K L = crossCovariogram K L 0`, `limitingConvolutionBody K L` is bounded if
and only if its Lebesgue measure is finite (`≠ ⊤`). -/
theorem isBounded_limitingConvolutionBody_iff_volume_ne_top
    (hn : 0 < Module.finrank ℝ E) {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hmax : maxOverlap K L = crossCovariogram K L 0) :
    Bornology.IsBounded (limitingConvolutionBody K L) ↔
      volume (limitingConvolutionBody K L) ≠ ⊤ :=
  MeasureTheory.Measure.isBounded_iff_measure_ne_top_of_convex volume
    (convex_limitingConvolutionBody hn hK hL hmax)
    ⟨0, zero_mem_interior_limitingConvolutionBody hn hK hL hmax⟩

/-- Whenever `limitingConvolutionBody K L` is bounded for full-dimensional convex bodies `K` and
`L` in positive dimension, the real volumes `volume.real ((1 - θ)⁻¹ • thetaConvolutionBody θ K L)`
converge to `volume.real (limitingConvolutionBody K L)` as $\theta \to 1^-$. -/
theorem tendsto_volumeReal_inv_one_sub_thetaConvolutionBody
    (hn : 0 < Module.finrank ℝ E) {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hbdd : Bornology.IsBounded (limitingConvolutionBody K L)) :
    Tendsto (fun θ : ℝ ↦ volume.real ((1 - θ)⁻¹ • thetaConvolutionBody θ K L))
      (𝓝[<] 1) (𝓝 (volume.real (limitingConvolutionBody K L))) := by
  have hmax := maxOverlap_eq_crossCovariogram_zero_of_isBounded_limitingConvolutionBody hn hK hL
    hbdd
  exact (ENNReal.tendsto_toReal
    ((isBounded_limitingConvolutionBody_iff_volume_ne_top hn hK hL hmax).mp hbdd)).comp
    (tendsto_volume_inv_one_sub_thetaConvolutionBody hn hK hL hmax)

private lemma exists_theta_smul_subset_rescaledThetaBody
    (hn : 0 < Module.finrank ℝ E) {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hbdd : Bornology.IsBounded (limitingConvolutionBody K L)) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ θ₀ ∈ Set.Ico (0 : ℝ) 1, ∀ θ ∈ Set.Ico θ₀ 1,
      t • limitingConvolutionBody K L ⊆ rescaledThetaBody θ K L := by
  have hmax := maxOverlap_eq_crossCovariogram_zero_of_isBounded_limitingConvolutionBody hn hK hL
    hbdd
  have hC := isConvexBody_limitingConvolutionBody_of_isBounded hn hK hL hbdd
  set W : Set E := ⋃ θ ∈ Set.Ico (0 : ℝ) 1, rescaledThetaBody θ K L
  have hW_conv : Convex ℝ W := convex_biUnion_rescaledThetaBody hn hK hL hmax
  have h0_W : (0 : E) ∈ interior W := interior_mono
    (fun x hx ↦ mem_iUnion₂.mpr ⟨0, ⟨le_rfl, zero_lt_one⟩, hx⟩)
    (zero_mem_interior_rescaledThetaBody hn hK hL hmax ⟨le_rfl, zero_lt_one⟩)
  set t' : ℝ := (t + 1) / 2
  have ht'_gt : t < t' := by dsimp [t']; linarith [ht.2]
  have ht'_lt : t' < 1 := by dsimp [t']; linarith [ht.2]
  have ht'_pos : 0 < t' := ht.1.trans ht'_gt
  have hcover : t • limitingConvolutionBody K L ⊆
      ⋃ i : Set.Ico (0 : ℝ) 1, interior (rescaledThetaBody (i : ℝ) K L) := by
    rintro _ ⟨z, hzC, rfl⟩
    have hz_cl : z ∈ closure W := by
      rwa [← limitingConvolutionBody_eq_closure_biUnion_rescaled hn K L]
    have ht'z_W : t' • z ∈ W := interior_subset <| by
      simpa using hW_conv.combo_interior_closure_mem_interior h0_W hz_cl
        (sub_pos.mpr ht'_lt) ht'_pos.le (sub_add_cancel 1 t')
    obtain ⟨θ, hθ, hzθ⟩ := mem_iUnion₂.mp ht'z_W
    refine mem_iUnion.mpr ⟨⟨θ, hθ⟩, ?_⟩
    have hcomb : (1 - t / t') • (0 : E) + (t / t') • (t' • z) = t • z := by
      rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ t ht'_pos.ne']
    dsimp only; rw [← hcomb]
    exact (isConvexBody_rescaledThetaBody hn hK hL hθ).convex.combo_interior_closure_mem_interior
      (zero_mem_interior_rescaledThetaBody hn hK hL hmax hθ) (subset_closure hzθ)
      (sub_pos.mpr ((div_lt_one ht'_pos).mpr ht'_gt)) (div_nonneg ht.1.le ht'_pos.le)
      (sub_add_cancel 1 (t / t'))
  obtain ⟨s, hs⟩ := (hC.isCompact.smul t).elim_finite_subcover
    (fun i : Set.Ico (0 : ℝ) 1 ↦ interior (rescaledThetaBody (i : ℝ) K L))
    (fun _ ↦ isOpen_interior) hcover
  let i₀ : Set.Ico (0 : ℝ) 1 := ⟨0, le_rfl, zero_lt_one⟩
  let s' : Finset (Set.Ico (0 : ℝ) 1) := insert i₀ s
  have hs'_ne : s'.Nonempty := Finset.insert_nonempty i₀ s
  refine ⟨Finset.sup' s' hs'_ne Subtype.val,
    ⟨Finset.le_sup' (s := s') Subtype.val (Finset.mem_insert_self i₀ s),
      (Finset.sup'_lt_iff hs'_ne).mpr fun i _ ↦ i.2.2⟩,
    fun θ hθ x hx ↦ ?_⟩
  obtain ⟨i, hi_mem, hxi⟩ := mem_iUnion₂.mp (hs hx)
  exact rescaledThetaBody_mono hn hK hL hmax i.2.1
    ((Finset.le_sup' (s := s') Subtype.val (Finset.mem_insert_of_mem hi_mem)).trans hθ.1)
    hθ.2 (interior_subset hxi)

/-- **Hausdorff convergence to the limiting convolution body**: whenever
`limitingConvolutionBody K L` is bounded for full-dimensional convex bodies `K` and `L` in positive
dimension, $(1 - \theta)^{-1}(K +_\theta L)$ converges to `limitingConvolutionBody K L` in
Hausdorff distance as $\theta \to 1^-$. -/
theorem tendsto_hausdorffDist_inv_one_sub_thetaConvolutionBody
    (hn : 0 < Module.finrank ℝ E) {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hbdd : Bornology.IsBounded (limitingConvolutionBody K L)) :
    Tendsto
      (fun θ : ℝ ↦ Metric.hausdorffDist ((1 - θ)⁻¹ • thetaConvolutionBody θ K L)
        (limitingConvolutionBody K L))
      (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨R, hR_pos, hR⟩ := hbdd.exists_pos_norm_le
  let μ : ℝ → ℝ := fun θ ↦
    (Module.finrank ℝ E : ℝ) * (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ))) / (1 - θ)
  have hμ_tend : Tendsto μ (𝓝[<] 1) (𝓝 1) := tendsto_nat_mul_one_sub_rpow_div_one_sub hn
  rw [Metric.tendsto_nhds]; intro ε hε
  set t : ℝ := max (1 / 2) (1 - ε / (3 * R))
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (sub_lt_self 1 (div_pos hε (by positivity)))⟩
  have h1t_le : (1 - t) * R ≤ ε / 3 := by
    have hle : 1 - t ≤ ε / (3 * R) := by linarith [le_max_right (1 / 2 : ℝ) (1 - ε / (3 * R))]
    exact (mul_le_mul_of_nonneg_right hle hR_pos.le).trans_eq (by field_simp [hR_pos.ne'])
  obtain ⟨θ₀, hθ₀, hsub⟩ := exists_theta_smul_subset_rescaledThetaBody hn hK hL hbdd ht_mem
  have hμ_ev : ∀ᶠ θ in 𝓝[<] (1 : ℝ), |μ θ - 1| < ε / (3 * R) := by
    simpa only [Real.dist_eq] using
      Metric.tendsto_nhds.mp hμ_tend (ε / (3 * R)) (div_pos hε (by positivity))
  filter_upwards [Ico_mem_nhdsLT hθ₀.2, hμ_ev] with θ hθ hμ_lt
  have hθ01 : θ ∈ Set.Ico (0 : ℝ) 1 := ⟨hθ₀.1.trans hθ.1, hθ.2⟩
  set r : ℝ := ((1 - t) + |μ θ - 1|) * R
  have hr_nonneg : 0 ≤ r :=
    mul_nonneg (add_nonneg (sub_nonneg.mpr ht_mem.2.le) (abs_nonneg _)) hR_pos.le
  have hhd_le : Metric.hausdorffDist ((1 - θ)⁻¹ • thetaConvolutionBody θ K L)
      (limitingConvolutionBody K L) ≤ r := by
    rw [inv_one_sub_smul_eq_ratio_smul_rescaledThetaBody hn hθ01 K L]
    refine Metric.hausdorffDist_le_of_mem_dist hr_nonneg ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      have hwC := div_finrank_inv_one_sub_rpow_smul_thetaConvolutionBody_subset hn hθ01 K L hw
      refine ⟨w, hwC, ?_⟩
      rw [dist_eq_norm, show μ θ • w - w = (μ θ - 1) • w by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs]
      calc |μ θ - 1| * ‖w‖ ≤ |μ θ - 1| * R := mul_le_mul_of_nonneg_left (hR w hwC) (abs_nonneg _)
        _ ≤ r := by dsimp [r]; nlinarith [ht_mem.2]
    · intro y hyC
      refine ⟨μ θ • (t • y), smul_mem_smul_set (hsub θ hθ (smul_mem_smul_set hyC)), ?_⟩
      rw [dist_eq_norm, smul_smul,
        show y - (μ θ * t) • y = ((1 - t) - t * (μ θ - 1)) • y by module,
        norm_smul, Real.norm_eq_abs]
      have habs : |(1 - t) - t * (μ θ - 1)| ≤ (1 - t) + |μ θ - 1| :=
        calc |(1 - t) - t * (μ θ - 1)| ≤ |1 - t| + |t * (μ θ - 1)| := abs_sub _ _
          _ = (1 - t) + t * |μ θ - 1| := by
              rw [abs_of_pos (sub_pos.mpr ht_mem.2), abs_mul, abs_of_pos ht_mem.1]
          _ ≤ (1 - t) + 1 * |μ θ - 1| :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right ht_mem.2.le (abs_nonneg _))
          _ = (1 - t) + |μ θ - 1| := by ring
      exact mul_le_mul habs (hR y hyC) (norm_nonneg y)
        (add_nonneg (sub_nonneg.mpr ht_mem.2.le) (abs_nonneg _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  have hμR : |μ θ - 1| * R < ε / 3 :=
    (mul_lt_mul_of_pos_right hμ_lt hR_pos).trans_eq (by field_simp [hR_pos.ne'])
  exact hhd_le.trans_lt (by dsimp [r]; linarith)

end BoundedAndHausdorff

/-! ### 4. Cauchy's directional overlap derivative and polar projection body identity -/

section PolarProjectionIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Cauchy's directional overlap derivative** for `Convex.covariogram`: for any convex body
`K : ConvexBody E` with nonempty interior and any vector `u : E`,
`fun r ↦ covariogram (K : Set E) (r • u)` has right derivative `-K.projArea u` at `0`. -/
theorem hasDerivWithinAt_covariogram_zero (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) (u : E) :
    HasDerivWithinAt (fun r : ℝ ↦ covariogram (K : Set E) (r • u))
      (-K.projArea u) (Set.Ici 0) 0 := by
  simpa only [← covariogram_def] using K.hasDerivWithinAt_volume_real_inter_vadd hK u

private lemma tendsto_rpow_covariogram_deficit_slope
    (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) (w : E) :
    let α : ℝ := 1 / (Module.finrank ℝ E : ℝ)
    let V : ℝ := volume.real (K : Set E)
    Tendsto (fun r : ℝ ↦ (V ^ α - covariogram (K : Set E) (r • w) ^ α) / r) (𝓝[>] 0)
      (𝓝 (α * V ^ (α - 1) * K.projArea w)) := by
  intro α V
  have hK_body : IsConvexBody (K : Set E) := ⟨K.convex, K.isCompact, hK⟩
  have hV_pos : 0 < V := hK_body.volumeReal_pos
  have hcov0 : covariogram (K : Set E) ((0 : ℝ) • w) = V := by simp [V]
  have hd_rpow : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * V ^ (α - 1))
      (covariogram (K : Set E) ((0 : ℝ) • w)) := by
    rw [hcov0]; exact Real.hasDerivAt_rpow_const (Or.inl hV_pos.ne')
  have h1 := (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (V ^ α)).sub
    (hd_rpow.comp_hasDerivWithinAt 0 (hasDerivWithinAt_covariogram_zero K hK w))
  have hd_comp : HasDerivWithinAt (fun r : ℝ ↦ V ^ α - covariogram (K : Set E) (r • w) ^ α)
      (α * V ^ (α - 1) * K.projArea w) (Set.Ici 0) 0 := by
    convert h1 using 1
    · rfl
    · ring
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) by ext r; simp] at hd_comp
  exact hd_comp.congr' (Eventually.of_forall fun r ↦ by simp [slope_def_field, V])

private lemma limitingConvolutionBody_neg_right_subset_smul_polarProjectionBody
    (hn : 0 < Module.finrank ℝ E) (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    limitingConvolutionBody (K : Set E) (-(K : Set E)) ⊆
      volume.real (K : Set E) • (K.polarProjectionBody hK : Set E) := by
  have hK_body : IsConvexBody (K : Set E) := ⟨K.convex, K.isCompact, hK⟩
  set α : ℝ := 1 / (Module.finrank ℝ E : ℝ)
  have hα_pos : 0 < α := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  set V : ℝ := volume.real (K : Set E)
  have hV_pos : 0 < V := hK_body.volumeReal_pos
  have hΩ := isCenteredSymmetricConvexBody_sub_self K.isCompact K.convex hK
  let Φ : E → ℝ := fun z ↦ V ^ α - covariogram (K : Set E) z ^ α
  have hΦ_conv : ConvexOn ℝ ((K : Set E) - (K : Set E)) Φ :=
    ((convexOn_const (V ^ α) (K.convex.sub K.convex)).add
      (concaveOn_covariogram_rpow K.convex hK_body.volume_ne_top).neg).congr fun z _ ↦ by
      simp [Φ, α, one_div, sub_eq_add_neg]
  have hΦ0 : Φ 0 = 0 := by simp [Φ, V]
  rw [limitingConvolutionBody_eq_closure_biUnion_rescaled hn]
  refine closure_minimal (iUnion₂_subset fun θ hθ ↦ ?_)
    (((K.polarProjectionBody hK).isCompact.smul V).isClosed)
  rintro _ ⟨_, ⟨z, hz_mem, rfl⟩, rfl⟩
  rw [mem_thetaConvolutionBody_iff, ← sub_eq_add_neg,
    maxOverlap_neg_right hK_body.volume_ne_top, crossCovariogram_neg_right] at hz_mem
  set r : ℝ := 1 - θ ^ α
  have hr_pos : 0 < r := one_sub_rpow_pos hn hθ
  set w : E := r⁻¹ • z
  have hrw_eq : r • w = z := smul_inv_smul₀ hr_pos.ne' z
  have hsec_bound : ∀ᶠ s in 𝓝[>] (0 : ℝ), (Φ (s • w) - Φ 0) / s ≤ (Φ (r • w) - Φ 0) / r := by
    filter_upwards [Ioo_mem_nhdsGT hr_pos] with s hs
    have hmem_S : (0 : E) + r • w ∈ (K : Set E) - (K : Set E) := by
      rw [zero_add, hrw_eq]; exact hz_mem.1
    simpa using TauCeti.secant_mono_forward hΦ_conv (interior_subset hΩ.zero_mem_interior) hs.1
      hs.2.le hmem_S
  have hdir_le : α * V ^ (α - 1) * K.projArea w ≤ Φ z / r := by
    have h1 := le_of_tendsto
      ((tendsto_rpow_covariogram_deficit_slope K hK w).congr fun s ↦ by rw [hΦ0, sub_zero])
      hsec_bound
    rwa [hrw_eq, hΦ0, sub_zero] at h1
  have hcov_rpow : θ ^ α * V ^ α ≤ covariogram (K : Set E) z ^ α :=
    (Real.mul_rpow hθ.1 hV_pos.le).symm.trans_le
      (Real.rpow_le_rpow (mul_nonneg hθ.1 hV_pos.le) hz_mem.2 hα_pos.le)
  have hΦ_le : Φ z / r ≤ V ^ α := by rw [div_le_iff₀ hr_pos]; dsimp [Φ, r]; linarith
  have hproj_le : K.projArea (α • w) ≤ V := by
    have h1 : V ^ (α - 1) * K.projArea (α • w) ≤ V ^ (α - 1) * V := by
      rw [K.projArea_smul, abs_of_pos hα_pos, ← Real.rpow_add_one hV_pos.ne' (α - 1),
        sub_add_cancel]
      calc V ^ (α - 1) * (α * K.projArea w) = α * V ^ (α - 1) * K.projArea w := by ring
        _ ≤ Φ z / r := hdir_le
        _ ≤ V ^ α := hΦ_le
    exact le_of_mul_le_mul_left h1 (Real.rpow_pos_of_pos hV_pos _)
  rw [mem_smul_set_iff_inv_smul_mem₀ hV_pos.ne', ConvexBody.coe_polarProjectionBody,
    mem_ofPred_eq, K.projArea_smul, abs_of_pos (inv_pos.mpr hV_pos)]
  exact (inv_mul_le_one₀ hV_pos).mpr hproj_le

private lemma smul_polarProjectionBody_subset_limitingConvolutionBody_neg_right
    (hn : 0 < Module.finrank ℝ E) (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    volume.real (K : Set E) • (K.polarProjectionBody hK : Set E) ⊆
      limitingConvolutionBody (K : Set E) (-(K : Set E)) := by
  have hK_body : IsConvexBody (K : Set E) := ⟨K.convex, K.isCompact, hK⟩
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set α : ℝ := 1 / (n : ℝ)
  have hα_pos : 0 < α := one_div_pos.mpr hn_pos
  set V : ℝ := volume.real (K : Set E)
  have hV_pos : 0 < V := hK_body.volumeReal_pos
  have hΩ := isCenteredSymmetricConvexBody_sub_self K.isCompact K.convex hK
  let Φ : E → ℝ := fun z ↦ V ^ α - covariogram (K : Set E) z ^ α
  have hmax : maxOverlap (K : Set E) (-(K : Set E)) =
      crossCovariogram (K : Set E) (-(K : Set E)) 0 := by
    rw [maxOverlap_neg_right hK_body.volume_ne_top, crossCovariogram_neg_right, covariogram_zero]
  rintro _ ⟨p, hp, rfl⟩; dsimp only
  rw [SetLike.mem_coe, ConvexBody.mem_polarProjectionBody] at hp
  set y : E := V • p
  have hproj_y : K.projArea y ≤ V := by
    dsimp [y]; rw [K.projArea_smul, abs_of_pos hV_pos]
    exact (mul_le_mul_of_nonneg_left hp hV_pos.le).trans_eq (mul_one V)
  by_cases hy0 : y = 0
  · rw [hy0]
    exact interior_subset (zero_mem_interior_limitingConvolutionBody hn hK_body hK_body.neg hmax)
  have hty_mem : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      t • y ∈ limitingConvolutionBody (K : Set E) (-(K : Set E)) := fun t ht ↦ by
    set w : E := (n : ℝ) • (t • y)
    have hw_ne : w ≠ 0 := smul_ne_zero hn_pos.ne' (smul_ne_zero ht.1.ne' hy0)
    set L : ℝ := α * V ^ (α - 1) * K.projArea w
    have hL_pos : 0 < L := mul_pos (mul_pos hα_pos (Real.rpow_pos_of_pos hV_pos _))
      (ConvexBody.projArea_pos_of_nonempty_interior hK hw_ne)
    have hL_lt : L < V ^ α := by
      have hLy : L = t * (V ^ (α - 1) * K.projArea y) := by
        dsimp [L, w]; rw [K.projArea_smul, K.projArea_smul, abs_of_pos hn_pos, abs_of_pos ht.1]
        dsimp [α]; field_simp [hn_pos.ne']
      calc L ≤ t * (V ^ (α - 1) * V) := by
            rw [hLy]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hproj_y (Real.rpow_pos_of_pos hV_pos _).le) ht.1.le
        _ = t * V ^ α := by rw [← Real.rpow_add_one hV_pos.ne' (α - 1), sub_add_cancel]
        _ < 1 * V ^ α := mul_lt_mul_of_pos_right ht.2 (Real.rpow_pos_of_pos hV_pos _)
        _ = V ^ α := one_mul _
    have hpos_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    have hint_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r • w ∈ interior ((K : Set E) - (K : Set E)) := by
      have hc : Continuous (fun r : ℝ ↦ r • w) := continuous_id.smul continuous_const
      have h0 : (0 : ℝ) • w ∈ interior ((K : Set E) - (K : Set E)) := by
        simpa using hΩ.zero_mem_interior
      exact nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds h0))
    have hslope_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), Φ (r • w) / r ∈ Set.Ioo 0 (V ^ α) :=
      (tendsto_rpow_covariogram_deficit_slope K hK w).eventually (Ioo_mem_nhds hL_pos hL_lt)
    obtain ⟨r, hr_pos, hr_int, hr_Ioo⟩ := (hpos_ev.and (hint_ev.and hslope_ev)).exists
    have hcov_pos : 0 < covariogram (K : Set E) (r • w) :=
      lt_of_le_of_ne (covariogram_nonneg _ _) (Ne.symm (by
        rwa [← Function.mem_support, support_covariogram_eq_interior_sub K.isCompact K.convex hK]))
    have hΦ_pos : 0 < Φ (r • w) := (div_pos_iff_of_pos_right hr_pos).mp hr_Ioo.1
    have hcov_lt : covariogram (K : Set E) (r • w) < V := by
      by_contra hge
      linarith [Real.rpow_le_rpow hV_pos.le (not_lt.mp hge) hα_pos.le, show Φ (r • w) =
        V ^ α - covariogram (K : Set E) (r • w) ^ α from rfl]
    set θ : ℝ := covariogram (K : Set E) (r • w) / V
    have hθ_mem : θ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨(div_pos hcov_pos hV_pos).le, (div_lt_one hV_pos).mpr hcov_lt⟩
    have hrw_theta : r • w ∈ thetaConvolutionBody θ (K : Set E) (-(K : Set E)) := by
      rw [mem_thetaConvolutionBody_iff, ← sub_eq_add_neg,
        maxOverlap_neg_right hK_body.volume_ne_top, crossCovariogram_neg_right]
      exact ⟨interior_subset hr_int, by dsimp [θ]; rw [div_mul_cancel₀ _ hV_pos.ne']⟩
    have hs_lt_r : 1 - θ ^ α < r := by
      have hs_eq : 1 - θ ^ α = Φ (r • w) / V ^ α := by
        dsimp [θ, Φ]
        rw [Real.div_rpow hcov_pos.le hV_pos.le, sub_div,
          div_self (Real.rpow_pos_of_pos hV_pos _).ne']
      rw [hs_eq, div_lt_iff₀ (Real.rpow_pos_of_pos hV_pos _)]
      linarith [(div_lt_iff₀ hr_pos).mp hr_Ioo.2]
    have hsw_theta : (1 - θ ^ α) • w ∈ thetaConvolutionBody θ (K : Set E) (-(K : Set E)) := by
      have h1 := TauCeti.add_smul_mem_of_le (convex_thetaConvolutionBody hK_body hK_body.neg θ)
        (zero_mem_thetaConvolutionBody_of_maxOverlap_eq_zero hK_body hK_body.neg hθ_mem.2.le hmax)
        (one_sub_rpow_pos hn hθ_mem).le hs_lt_r.le hr_pos (by rwa [zero_add])
      rwa [zero_add] at h1
    have hw_inv : w ∈ (1 - θ ^ α)⁻¹ • thetaConvolutionBody θ (K : Set E) (-(K : Set E)) :=
      ⟨(1 - θ ^ α) • w, hsw_theta, inv_smul_smul₀ (one_sub_rpow_pos hn hθ_mem).ne' w⟩
    rw [← show α • w = t • y by
      dsimp [α, w]; rw [smul_smul, one_div_mul_cancel hn_pos.ne', one_smul]]
    exact div_finrank_inv_one_sub_rpow_smul_thetaConvolutionBody_subset hn hθ_mem
      (K : Set E) (-(K : Set E)) (smul_mem_smul_set hw_inv)
  have htend_y : Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) • y) atTop (𝓝 y) := by
    have ht1 : Tendsto (fun k : ℕ ↦ 1 - ((k : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa using ht1.smul (tendsto_const_nhds (x := y))
  exact (isClosed_limitingConvolutionBody hn (K : Set E) (-(K : Set E))).mem_of_tendsto htend_y
    (Eventually.of_forall fun k ↦ hty_mem _
      ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)),
        sub_lt_self 1 (inv_pos.mpr (by positivity))⟩)

/-- **Tsolomitis–Alonso-Gutiérrez–Jiménez–Villa polar projection body identity**: in positive
dimension, for any convex body `K : ConvexBody E` with nonempty interior,
$C_1(K, -K) = \mathrm{vol}(K)\,\Pi^* K$. -/
theorem limitingConvolutionBody_neg_right_eq_volumeReal_smul_polarProjectionBody
    (hn : 0 < Module.finrank ℝ E) (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    limitingConvolutionBody (K : Set E) (-(K : Set E)) =
      volume.real (K : Set E) • (K.polarProjectionBody hK : Set E) :=
  Subset.antisymm (limitingConvolutionBody_neg_right_subset_smul_polarProjectionBody hn K hK)
    (smul_polarProjectionBody_subset_limitingConvolutionBody_neg_right hn K hK)

/-- For any full-dimensional convex body `K` in positive dimension,
`limitingConvolutionBody K (-K)` is bounded. -/
theorem isBounded_limitingConvolutionBody_neg_right
    (hn : 0 < Module.finrank ℝ E) {K : Set E} (hK : IsConvexBody K) :
    Bornology.IsBounded (limitingConvolutionBody K (-K)) := by
  let KB : ConvexBody E := hK.toConvexBody
  have hKB : (interior (KB : Set E)).Nonempty := hK.nonempty_interior
  have heq := limitingConvolutionBody_neg_right_eq_volumeReal_smul_polarProjectionBody hn KB hKB
  change Bornology.IsBounded (limitingConvolutionBody (KB : Set E) (-(KB : Set E)))
  rw [heq]; exact ((KB.polarProjectionBody hKB).isCompact.smul (volume.real (KB : Set E))).isBounded

/-- For any full-dimensional convex body `K` in positive dimension,
`limitingConvolutionBody K (-K)` is a full-dimensional convex body. -/
theorem isConvexBody_limitingConvolutionBody_neg_right
    (hn : 0 < Module.finrank ℝ E) {K : Set E} (hK : IsConvexBody K) :
    IsConvexBody (limitingConvolutionBody K (-K)) :=
  isConvexBody_limitingConvolutionBody_of_isBounded hn hK hK.neg
    (isBounded_limitingConvolutionBody_neg_right hn hK)

/-- **Simplex specialization of the limiting convolution body**: for any full-dimensional simplex
`K` in positive dimension, $C_1(K, -K) = \frac{1}{\dim E}(K - K)$. -/
theorem limitingConvolutionBody_neg_right_of_isSimplex
    (hn : 0 < Module.finrank ℝ E) {K : Set E} (hK : IsSimplex K) :
    limitingConvolutionBody K (-K) = (1 / (Module.finrank ℝ E : ℝ)) • (K - K) := by
  have hsup := (isSimplex_iff_superlevel_covariogram hn hK.isCompact hK.convex
    hK.nonempty_interior).mp hK
  have hconst : ∀ θ ∈ Set.Ico (0 : ℝ) 1,
      (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ)))⁻¹ • thetaConvolutionBody θ K (-K) = K - K := by
    intro θ hθ
    have hθ_eq : thetaConvolutionBody θ K (-K) =
        (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ))) • (K - K) := by
      rw [thetaConvolutionBody_def, ← sub_eq_add_neg,
        maxOverlap_neg_right hK.isCompact.measure_lt_top.ne]
      simp_rw [crossCovariogram_neg_right]; exact (hsup θ ⟨hθ.1, hθ.2.le⟩).symm
    rw [hθ_eq, inv_smul_smul₀ (one_sub_rpow_pos hn hθ).ne']
  have hbi : (⋃ θ ∈ Set.Ico (0 : ℝ) 1,
      (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ)))⁻¹ • thetaConvolutionBody θ K (-K)) = K - K := by
    refine Subset.antisymm (iUnion₂_subset fun θ hθ ↦ (hconst θ hθ).le) fun x hx ↦ ?_
    refine mem_iUnion₂.mpr ⟨0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
    rwa [hconst 0 ⟨le_rfl, zero_lt_one⟩]
  have hsub_closed : IsClosed (K - K) := by
    rw [sub_eq_add_neg]; exact (hK.isCompact.add hK.isCompact.neg).isClosed
  rw [limitingConvolutionBody_def, hbi, hsub_closed.closure_eq]

end PolarProjectionIdentity

/-! ### 5. Explicit 1D interval formulas and unbounded Euclidean ball witnesses -/

section RealIntervalWitnesses

private lemma vadd_neg_Icc (z a b : ℝ) : z +ᵥ (-Set.Icc a b) = Set.Icc (z - b) (z - a) := by
  ext y; simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg, Set.mem_Icc]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma Icc_neg_one_zero_eq_neg : Set.Icc (-1 : ℝ) 0 = -Set.Icc (0 : ℝ) 1 := by
  ext x; simp only [Set.mem_Icc, Set.mem_neg]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- **Explicit one-dimensional interval cross covariogram**: for closed intervals `[a₁, b₁]` and
`[a₂, b₂]` in `ℝ` and any `z : ℝ`,
$$g_{[a_1, b_1], [a_2, b_2]}(z)
  = \max\bigl(0,\, \min\bigl(\min(b_1 + b_2 - z,\, z - (a_1 + a_2)),\,
    \min(b_1 - a_1,\, b_2 - a_2)\bigr)\bigr).$$ -/
theorem crossCovariogram_Icc (a₁ b₁ a₂ b₂ z : ℝ) :
    crossCovariogram (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) z =
      max 0 (min (min (b₁ + b₂ - z) (z - (a₁ + a₂))) (min (b₁ - a₁) (b₂ - a₂))) := by
  rw [crossCovariogram_def, vadd_neg_Icc, Set.Icc_inter_Icc, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal', max_comm]; congr 1
  rcases le_total b₁ (z - a₂) with h1 | h1 <;> rcases le_total a₁ (z - b₂) with h2 | h2
  · rw [min_eq_left h1, max_eq_right h2]
    have hm1 : min (b₁ + b₂ - z) (z - (a₁ + a₂)) = b₁ + b₂ - z := min_eq_left (by linarith)
    rw [hm1, min_eq_left (le_min (by linarith) (by linarith))]; ring
  · rw [min_eq_left h1, max_eq_left h2, min_eq_left (by linarith : b₁ - a₁ ≤ b₂ - a₂),
      min_eq_right (le_min (by linarith) (by linarith))]
  · rw [min_eq_right h1, max_eq_right h2, min_eq_right (by linarith : b₂ - a₂ ≤ b₁ - a₁),
      min_eq_right (le_min (by linarith) (by linarith))]; ring
  · rw [min_eq_right h1, max_eq_left h2]
    have hm1 : min (b₁ + b₂ - z) (z - (a₁ + a₂)) = z - (a₁ + a₂) := min_eq_right (by linarith)
    rw [hm1, min_eq_left (le_min (by linarith) (by linarith))]; ring

/-- **Explicit one-dimensional interval maximum overlap**: for nontrivial closed intervals
`[a₁, b₁]` and `[a₂, b₂]` (`a₁ < b₁`, `a₂ < b₂`),
$M([a_1, b_1], [a_2, b_2]) = \min(b_1 - a_1, b_2 - a_2)$. -/
theorem maxOverlap_Icc {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂) :
    maxOverlap (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) = min (b₁ - a₁) (b₂ - a₂) := by
  rw [maxOverlap_def]
  refine IsGreatest.csSup_eq ⟨⟨(a₁ + a₂ + b₁ + b₂) / 2, ?_⟩, ?_⟩
  · rw [crossCovariogram_Icc,
      show b₁ + b₂ - (a₁ + a₂ + b₁ + b₂) / 2 = ((b₁ - a₁) + (b₂ - a₂)) / 2 by ring,
      show (a₁ + a₂ + b₁ + b₂) / 2 - (a₁ + a₂) = ((b₁ - a₁) + (b₂ - a₂)) / 2 by ring, min_self,
      min_eq_right (by
        linarith [min_le_left (b₁ - a₁) (b₂ - a₂), min_le_right (b₁ - a₁) (b₂ - a₂)]),
      max_eq_right (le_min (sub_pos.mpr ha₁).le (sub_pos.mpr ha₂).le)]
  · rintro _ ⟨z, rfl⟩; rw [crossCovariogram_Icc]
    exact max_le (le_min (sub_pos.mpr ha₁).le (sub_pos.mpr ha₂).le) (min_le_right _ _)

/-- **Explicit one-dimensional interval $\theta$-convolution body**: for nontrivial closed
intervals `[a₁, b₁]` and `[a₂, b₂]` (`a₁ < b₁`, `a₂ < b₂`) and any `θ ∈ [0, 1]`,
$[a_1, b_1] +_\theta [a_2, b_2]
  = [a_1 + a_2 + \theta \min(b_1 - a_1, b_2 - a_2),\,
    b_1 + b_2 - \theta \min(b_1 - a_1, b_2 - a_2)]$. -/
theorem thetaConvolutionBody_Icc {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    thetaConvolutionBody θ (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) =
      Set.Icc (a₁ + a₂ + θ * min (b₁ - a₁) (b₂ - a₂))
        (b₁ + b₂ - θ * min (b₁ - a₁) (b₂ - a₂)) := by
  set m : ℝ := min (b₁ - a₁) (b₂ - a₂)
  have hm_pos : 0 < m := lt_min (sub_pos.mpr ha₁) (sub_pos.mpr ha₂)
  ext z
  rw [mem_thetaConvolutionBody_iff, Icc_add_Icc ha₁.le ha₂.le, maxOverlap_Icc ha₁ ha₂,
    crossCovariogram_Icc]
  rcases hθ.1.eq_or_lt with rfl | hθ_pos
  · simp
  · refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun ⟨hz1, hz2⟩ ↦ ?_⟩
    · have hmin : θ * m ≤ min (min (b₁ + b₂ - z) (z - (a₁ + a₂))) m :=
        (le_max_iff.mp hle).elim (fun h0 ↦ absurd h0 (not_le_of_gt (mul_pos hθ_pos hm_pos))) id
      exact ⟨by linarith [(le_min_iff.mp (le_min_iff.mp hmin).1).2],
        by linarith [(le_min_iff.mp (le_min_iff.mp hmin).1).1]⟩
    · refine ⟨⟨by linarith [mul_pos hθ_pos hm_pos], by linarith [mul_pos hθ_pos hm_pos]⟩,
        le_max_of_le_right (le_min (le_min (by linarith) (by linarith)) ?_)⟩
      exact (mul_le_mul_of_nonneg_right hθ.2 hm_pos.le).trans_eq (one_mul m)

/-- Specialization to `K = [0, 1]` and `L = [-1, 0]` in `ℝ`:
$g_{[0, 1], [-1, 0]}(z) = \max(0, 1 - |z|)$. -/
theorem crossCovariogram_Icc_zero_one_neg (z : ℝ) :
    crossCovariogram (Set.Icc (0 : ℝ) 1) (Set.Icc (-1 : ℝ) 0) z = max 0 (1 - |z|) := by
  rw [Icc_neg_one_zero_eq_neg, crossCovariogram_neg_right, covariogram_Icc_zero_one]

/-- Specialization to `K = [0, 1]` and `L = [-1, 0]` in `ℝ`: for `θ ∈ [0, 1]`,
$[0, 1] +_\theta [-1, 0] = [-(1 - \theta), 1 - \theta]$. -/
theorem thetaConvolutionBody_Icc_zero_one_neg {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    thetaConvolutionBody θ (Set.Icc (0 : ℝ) 1) (Set.Icc (-1 : ℝ) 0) =
      Set.Icc (-(1 - θ)) (1 - θ) := by
  have hmin : min ((1 : ℝ) - 0) (0 - (-1)) = 1 := by norm_num
  rw [thetaConvolutionBody_Icc zero_lt_one neg_one_lt_zero hθ, hmin]; congr 1 <;> ring

/-- **Explicit 1D limiting convolution body**: $C_1([0, 1], [-1, 0]) = [-1, 1]$. -/
theorem limitingConvolutionBody_Icc_zero_one_neg :
    limitingConvolutionBody (Set.Icc (0 : ℝ) 1) (Set.Icc (-1 : ℝ) 0) = Set.Icc (-1 : ℝ) 1 := by
  have hdiff : Set.Icc (0 : ℝ) 1 - Set.Icc (0 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
    rw [sub_eq_add_neg, ← Icc_neg_one_zero_eq_neg,
      Icc_add_Icc zero_le_one (by norm_num : (-1 : ℝ) ≤ 0)]; norm_num
  rw [Icc_neg_one_zero_eq_neg,
    limitingConvolutionBody_neg_right_of_isSimplex (by simp) (isSimplex_Icc zero_lt_one),
    Module.finrank_self, Nat.cast_one, div_one, one_smul, hdiff]

end RealIntervalWitnesses

section UnboundedBallWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma crossCovariogram_closedBall_one_two_of_mem {z : E}
    (hz : z ∈ Metric.closedBall (0 : E) 1) :
    crossCovariogram (Metric.closedBall (0 : E) 1) (Metric.closedBall (0 : E) 2) z =
      volume.real (Metric.closedBall (0 : E) 1) := by
  have hinter : Metric.closedBall (0 : E) 1 ∩ (z +ᵥ (-Metric.closedBall (0 : E) 2)) =
      Metric.closedBall (0 : E) 1 := by
    refine inter_eq_left.mpr fun y hy ↦ ?_
    rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg, mem_closedBall_zero_iff]
    rw [mem_closedBall_zero_iff] at hz hy
    calc ‖-(-z + y)‖ = ‖z - y‖ := by rw [neg_add, neg_neg, ← sub_eq_add_neg]
      _ ≤ ‖z‖ + ‖y‖ := norm_sub_le z y
      _ ≤ 1 + 1 := add_le_add hz hy
      _ = 2 := one_add_one_eq_two
  rw [crossCovariogram_def, hinter]

/-- For the concentric Euclidean balls `K = closedBall 0 1` and `L = closedBall 0 2`, maximum
overlap equals `crossCovariogram K L 0 = volume.real (closedBall 0 1)`. -/
theorem maxOverlap_closedBall_one_two :
    maxOverlap (Metric.closedBall (0 : E) 1) (Metric.closedBall (0 : E) 2) =
      crossCovariogram (Metric.closedBall (0 : E) 1) (Metric.closedBall (0 : E) 2) 0 := by
  have hfin : volume (Metric.closedBall (0 : E) 1) ≠ ⊤ :=
    (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  have h0 := crossCovariogram_closedBall_one_two_of_mem (mem_closedBall_self (x := (0 : E))
    zero_le_one)
  exact le_antisymm ((maxOverlap_le_left hfin _).trans_eq h0.symm)
    (crossCovariogram_le_maxOverlap hfin _ 0)

/-- For every `θ ∈ [0, 1]`, the unit ball `closedBall 0 1` is contained in
`thetaConvolutionBody θ (closedBall 0 1) (closedBall 0 2)`. -/
theorem closedBall_subset_thetaConvolutionBody_closedBall_one_two {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Metric.closedBall (0 : E) 1 ⊆
      thetaConvolutionBody θ (Metric.closedBall (0 : E) 1) (Metric.closedBall (0 : E) 2) := by
  intro z hz
  rw [mem_thetaConvolutionBody_iff, maxOverlap_closedBall_one_two,
    crossCovariogram_closedBall_one_two_of_mem (mem_closedBall_self zero_le_one),
    crossCovariogram_closedBall_one_two_of_mem hz]
  exact ⟨⟨z, hz, 0, mem_closedBall_self zero_le_two, add_zero z⟩,
    (mul_le_mul_of_nonneg_right hθ.2 measureReal_nonneg).trans_eq (one_mul _)⟩

/-- **Unbounded limiting convolution body witness**: in any positive-dimensional real inner product
space `E`, the full-dimensional convex bodies `K = closedBall 0 1` and `L = closedBall 0 2` satisfy
`limitingConvolutionBody K L = Set.univ` despite attaining `maxOverlap K L` at the origin. -/
theorem limitingConvolutionBody_closedBall_one_two (hn : 0 < Module.finrank ℝ E) :
    limitingConvolutionBody (Metric.closedBall (0 : E) 1) (Metric.closedBall (0 : E) 2) =
      Set.univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set r : ℝ := (n : ℝ) * ‖x‖ + 2
  have hr_ge : 2 ≤ r := le_add_of_nonneg_left (by positivity)
  have hr_pos : 0 < r := by linarith
  have h1r_nonneg : 0 ≤ 1 - r⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  have h1r_lt : 1 - r⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr hr_pos)
  set θ : ℝ := (1 - r⁻¹) ^ n
  have hθ_mem : θ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨pow_nonneg h1r_nonneg n, pow_lt_one₀ h1r_nonneg h1r_lt hn.ne'⟩
  have hinv_eq : (1 - θ ^ (1 / (n : ℝ)))⁻¹ = r := by
    dsimp [θ]; rw [one_div, Real.pow_rpow_inv_natCast h1r_nonneg hn.ne', sub_sub_cancel, inv_inv]
  have hmem_ball : r⁻¹ • ((n : ℝ) • x) ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
      Real.norm_of_nonneg hn_pos.le, inv_mul_le_one₀ hr_pos]
    dsimp [r]; linarith
  have hnx_mem : (n : ℝ) • x ∈
      (1 - θ ^ (1 / (n : ℝ)))⁻¹ •
        thetaConvolutionBody θ (Metric.closedBall (0 : E) 1) (Metric.closedBall (0 : E) 2) := by
    rw [hinv_eq]
    exact ⟨r⁻¹ • ((n : ℝ) • x),
      closedBall_subset_thetaConvolutionBody_closedBall_one_two ⟨hθ_mem.1, hθ_mem.2.le⟩ hmem_ball,
      smul_inv_smul₀ hr_pos.ne' _⟩
  rw [← show (1 / (n : ℝ)) • ((n : ℝ) • x) = x by
    rw [smul_smul, one_div_mul_cancel hn_pos.ne', one_smul]]
  exact div_finrank_inv_one_sub_rpow_smul_thetaConvolutionBody_subset hn hθ_mem _ _
    (smul_mem_smul_set hnx_mem)

/-- In positive finite dimension, `limitingConvolutionBody (closedBall 0 1) (closedBall 0 2)` is
unbounded, showing that `maxOverlap K L = crossCovariogram K L 0` alone does not imply boundedness
of `limitingConvolutionBody K L`. -/
theorem not_isBounded_limitingConvolutionBody_closedBall_one_two (hn : 0 < Module.finrank ℝ E) :
    ¬ Bornology.IsBounded
        (limitingConvolutionBody (Metric.closedBall (0 : E) 1) (Metric.closedBall (0 : E) 2)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  rw [limitingConvolutionBody_closedBall_one_two hn]
  intro hbdd
  obtain ⟨R, hR_pos, hR⟩ := hbdd.exists_pos_norm_le
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hle := hR (((R + 1) / ‖v‖) • v) (mem_univ _)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv_pos.ne'] at hle
  linarith

/-- In positive finite dimension, `limitingConvolutionBody (closedBall 0 1) (closedBall 0 2)` has
infinite Lebesgue measure (`volume = ⊤`). -/
theorem volume_limitingConvolutionBody_closedBall_one_two (hn : 0 < Module.finrank ℝ E) :
    volume (limitingConvolutionBody (Metric.closedBall (0 : E) 1) (Metric.closedBall (0 : E) 2)) =
      ⊤ := by
  by_contra hne
  exact not_isBounded_limitingConvolutionBody_closedBall_one_two hn
    ((isBounded_limitingConvolutionBody_iff_volume_ne_top hn
      (isConvexBody_closedBall (0 : E) zero_lt_one)
      (isConvexBody_closedBall (0 : E) zero_lt_two)
      maxOverlap_closedBall_one_two).mpr hne)

end UnboundedBallWitness

end PaperLib.Convex
