module

public import PaperLib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Function.AreaFormula.Curve
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
import TauCeti.MeasureTheory.VectorMeasure.Variation.Basic
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Divergence-Measure Vector Fields, Line-Integral Measures, and Branched Transport

This module develops under standard Lean axioms the measure-theoretic foundations of
divergence-measure vector fields $\mathcal{DM}^n(\mathbb{R}^n)$, line-integral vector measures
induced by rectifiable curves, and the relaxed branched transport functional
$\mathcal{J}^{\tau, \mu_+, \mu_-}$ on Euclidean spaces $\mathbb{R}^n$:

1. **Vector Radon--Nikodym and polar decomposition (`MeasureTheory.vectorRNDeriv`)**:
   for any vector measure $F$ into $\mathbb{R}^n$ and $\sigma$-finite reference measure $\nu$,
   assembles the coordinatewise Radon--Nikodym density $dF/d\nu : X \to \mathbb{R}^n$, proves
   measurability, $\nu$-integrability, reconstruction $\nu.\mathrm{withDensity}_v\,(dF/d\nu) = F$
   when $|F| \ll \nu$, total-variation density $|F| = \lVert dF/d\nu \rVert_e \cdot \nu$, unit-norm
   polar decomposition $\lVert dF/d|F| \rVert = 1$ $|F|$-almost everywhere, and the pairing identity
   $\int^v \varphi \cdot dF = \int \langle \varphi, dF/d|F| \rangle \, d|F|$.
   Note that restriction of variation `(F.restrict A).variation = F.variation.restrict A` for
   measurable $A$ is already provided by Mathlib's `MeasureTheory.VectorMeasure.variation_restrict`.
2. **Distributional divergence, $\mathcal{DM}^n$, and $\mathcal{H}^1$-diffuseness
   (`MeasureTheory.HasDistDiv`, `MeasureTheory.IsDivMeasureField`, `MeasureTheory.IsH1Diffuse`)**:
   formalizes $\mathrm{div}(F) = \mu_+ - \mu_-$ in duality with $C^1_c(\mathbb{R}^n)$, establishes
   linearity, addition of divergence-free fields, extension of the divergence identity to all
   $C^1(\mathbb{R}^n)$ test functions for compactly supported data via smooth cutoffs, the
   equivalence between `IsDivMeasureField` and existence of a finite-measure divergence split, and
   $\mathcal{H}^1$-diffuseness (`IsH1Diffuse`).
3. **Line-integral vector measures (`MeasureTheory.curveVectorMeasure`,
   `MeasureTheory.segmentVectorMeasure`)**:
   for a Lipschitz curve $\gamma : [0, 1] \to \mathbb{R}^n$, defines the pushforward velocity
   vector measure $F_\gamma$, establishes bounded variation with $|F_\gamma|(\mathbb{R}^n) \le
   \mathrm{len}(\gamma)$, computes vector integrals along $\gamma$, proves $\mathrm{div}(F_\gamma)
   = \delta_{\gamma(0)} - \delta_{\gamma(1)}$ via the fundamental theorem of calculus for
   absolutely continuous curves, and proves the exact variation identity $|F_\gamma| =
   \mathcal{H}^1 \llcorner \gamma([0, 1])$ for injective Lipschitz curves via the curve area
   formula, specializing to affine segments $F_{[x, y]}$.
4. **Polyhedral mass fluxes and relaxed branched transport (`MeasureTheory.polyhedralFlux`,
   `MeasureTheory.branchedTransportCost`)**:
   defines weighted edge-list polyhedral fluxes, weak-$*$ convergence for vector measures and
   probability measures, approximating graph sequences (`IsApproxGraphSeq`), and the lower
   semicontinuous relaxation $\mathcal{J}^{\tau, \mu_+, \mu_-}[F]$, proving the upper bound on
   polyhedral fluxes and closedness of the distributional divergence constraint under finite cost.
5. **Nontrivial witnesses on $\mathbb{R}^2$**:
   verifies the unit-segment flux, a nonzero divergence-free triangular circulation loop, and
   separating $\mathcal{H}^1$-diffuse versus concentrated vector measures.

## Main declarations

- `MeasureTheory.vectorRNDeriv`, `MeasureTheory.withDensityᵥ_vectorRNDeriv`,
  `MeasureTheory.variation_eq_withDensity_enorm_vectorRNDeriv`,
  `MeasureTheory.ae_norm_vectorRNDeriv_variation_eq_one`,
  `MeasureTheory.integral_inner_eq_integral_variation`
- `MeasureTheory.HasDistDiv`, `MeasureTheory.HasDistDiv.integral_gradient_eq_of_isCompact`,
  `MeasureTheory.IsH1Diffuse`, `MeasureTheory.IsDivMeasureField`,
  `MeasureTheory.HasDistDiv.isDivMeasureField`
- `MeasureTheory.curveVectorMeasure`, `MeasureTheory.hasDistDiv_curveVectorMeasure`,
  `MeasureTheory.variation_curveVectorMeasure_of_injOn`,
  `MeasureTheory.lintegral_variation_curveVectorMeasure_of_injOn`,
  `MeasureTheory.segmentVectorMeasure`, `MeasureTheory.variation_segmentVectorMeasure`
- `MeasureTheory.polyhedralFlux`, `MeasureTheory.polyhedralBranchedCost`,
  `MeasureTheory.VectorMeasureWeakStarTendsto`, `MeasureTheory.MeasureWeakStarTendsto`,
  `MeasureTheory.IsApproxGraphSeq`, `MeasureTheory.branchedTransportCost`,
  `MeasureTheory.branchedTransportCost_polyhedral_le`,
  `MeasureTheory.hasDistDiv_of_branchedTransportCost_lt_top`
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Vector Radon–Nikodym and Polar Decomposition -/

section VectorRadonNikodym

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- Coordinatewise Radon–Nikodym derivative of a vector measure
$F : \Sigma \to \mathbb{R}^n$ with respect to a positive measure $\nu$, constructed from the
signed Radon–Nikodym derivatives of the coordinate projections `EuclideanSpace.proj i`. -/
noncomputable def vectorRNDeriv (F : VectorMeasure X (EuclideanSpace ℝ (Fin n)))
    (ν : Measure X) : X → EuclideanSpace ℝ (Fin n) :=
  fun x ↦ WithLp.toLp 2 fun i : Fin n ↦
    SignedMeasure.rnDeriv (VectorMeasure.mapRangeL (EuclideanSpace.proj i) F) ν x

/-- Evaluation of `vectorRNDeriv F ν` in the $i$-th Euclidean coordinate. -/
@[simp]
theorem vectorRNDeriv_apply (F : VectorMeasure X (EuclideanSpace ℝ (Fin n)))
    (ν : Measure X) (x : X) (i : Fin n) :
    vectorRNDeriv F ν x i =
      SignedMeasure.rnDeriv (VectorMeasure.mapRangeL (EuclideanSpace.proj i) F) ν x := by
  rfl

/-- The coordinatewise vector Radon–Nikodym derivative is measurable. -/
@[fun_prop]
theorem measurable_vectorRNDeriv (F : VectorMeasure X (EuclideanSpace ℝ (Fin n)))
    (ν : Measure X) : Measurable (vectorRNDeriv F ν) :=
  (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun _ ↦ SignedMeasure.measurable_rnDeriv _ _)

/-- The coordinatewise vector Radon–Nikodym derivative is Bochner integrable with respect to $\nu$
(without requiring absolute continuity). -/
theorem integrable_vectorRNDeriv (F : VectorMeasure X (EuclideanSpace ℝ (Fin n)))
    (ν : Measure X) : Integrable (vectorRNDeriv F ν) ν :=
  integrable_piLp_iff.mpr fun _ ↦ SignedMeasure.integrable_rnDeriv _ _

/-- **Vector Radon–Nikodym theorem.** If the total variation of $F : \Sigma \to \mathbb{R}^n$ is
absolutely continuous with respect to a $\sigma$-finite measure $\nu$, then integrating
`vectorRNDeriv F ν` against $\nu$ reconstructs $F$. -/
theorem withDensityᵥ_vectorRNDeriv (F : VectorMeasure X (EuclideanSpace ℝ (Fin n)))
    (ν : Measure X) [SigmaFinite ν] (hFν : F.variation ≪ ν) :
    ν.withDensityᵥ (vectorRNDeriv F ν) = F := by
  ext s hs i
  have hint := integrable_vectorRNDeriv F ν
  let pᵢ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hproj_ac : (VectorMeasure.mapRangeL pᵢ F).variation ≪ ν := by
    have hle := VectorMeasure.variation_mapRangeL_le pᵢ F
    refine (Measure.absolutelyContinuous_of_le hle).trans ?_
    exact Measure.AbsolutelyContinuous.smul_left hFν _
  have hcomp :
      ν.withDensityᵥ (SignedMeasure.rnDeriv (VectorMeasure.mapRangeL pᵢ F) ν) =
      VectorMeasure.mapRangeL pᵢ F :=
    SignedMeasure.withDensityᵥ_rnDeriv_eq_of_variation _ ν hproj_ac
  change (ν.withDensityᵥ (vectorRNDeriv F ν) s) i = F s i
  rw [withDensityᵥ_apply hint hs,
    eval_integral_piLp (f := vectorRNDeriv F ν) (fun j ↦ (hint.eval_piLp j).integrableOn) i]
  change ∫ x in s, SignedMeasure.rnDeriv (VectorMeasure.mapRangeL pᵢ F) ν x ∂ν = F s i
  rw [← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hs, hcomp,
    VectorMeasure.mapRangeL_apply]
  rfl

/-- If $|F| \ll \nu$ for a $\sigma$-finite measure $\nu$, then the total variation measure $|F|$
equals $\nu$ weighted by the extended norm of `vectorRNDeriv F ν`. -/
theorem variation_eq_withDensity_enorm_vectorRNDeriv
    (F : VectorMeasure X (EuclideanSpace ℝ (Fin n))) (ν : Measure X) [SigmaFinite ν]
    (hFν : F.variation ≪ ν) :
    F.variation = ν.withDensity (fun x ↦ ‖vectorRNDeriv F ν x‖ₑ) := by
  rw [← Measure.variation_withDensityᵥ (integrable_vectorRNDeriv F ν),
    withDensityᵥ_vectorRNDeriv F ν hFν]

/-- **Polar decomposition.** For any bounded-variation vector measure $F : \Sigma \to \mathbb{R}^n$,
its Radon–Nikodym derivative with respect to its total variation $|F|$ has Euclidean norm $1$
$|F|$-almost everywhere. -/
theorem ae_norm_vectorRNDeriv_variation_eq_one
    (F : VectorMeasure X (EuclideanSpace ℝ (Fin n))) [VectorMeasure.HasBoundedVariation F] :
    ∀ᵐ x ∂F.variation, ‖vectorRNDeriv F F.variation x‖ = 1 := by
  have h := variation_eq_withDensity_enorm_vectorRNDeriv F F.variation
    Measure.AbsolutelyContinuous.rfl
  have hd : F.variation.withDensity (fun x ↦ ‖vectorRNDeriv F F.variation x‖ₑ) =
      F.variation.withDensity (fun _ ↦ 1) := by
    simpa using h.symm
  have hae := (withDensity_eq_iff_of_sigmaFinite
    (integrable_vectorRNDeriv F F.variation).aestronglyMeasurable.eNorm
    measurable_const.aemeasurable).1 hd
  filter_upwards [hae] with x hx
  simpa using congrArg ENNReal.toReal hx

/-- For any bounded-variation vector measure $F : \Sigma \to \mathbb{R}^n$ and any
$|F|$-integrable test vector field $\varphi : X \to \mathbb{R}^n$, integrating $\varphi$ against
$F$ via the Euclidean inner product equals the Bochner integral of
$\langle \varphi, dF/d|F| \rangle$ against $|F|$. -/
theorem integral_inner_eq_integral_variation
    (F : VectorMeasure X (EuclideanSpace ℝ (Fin n))) [VectorMeasure.HasBoundedVariation F]
    {φ : X → EuclideanSpace ℝ (Fin n)} (hφ : Integrable φ F.variation) :
    ∫ᵛ x, φ x ∂[innerSL ℝ; F] = ∫ x, ⟪φ x, vectorRNDeriv F F.variation x⟫_ℝ ∂F.variation := by
  have hF : F.variation.withDensityᵥ (vectorRNDeriv F F.variation) = F :=
    withDensityᵥ_vectorRNDeriv F F.variation Measure.AbsolutelyContinuous.rfl
  conv_lhs => rw [← hF]
  rw [VectorMeasure.integral_withDensityᵥ (innerSL ℝ) (integrable_vectorRNDeriv F F.variation)
    (by simpa [VectorMeasure.Integrable, hF] using hφ)]
  rfl

end VectorRadonNikodym

/-! ### Section 2: Distributional Divergence, $\mathcal{DM}^n$, and $\mathcal{H}^1$-Diffuseness -/

section DistributionalDivergence

variable {n : ℕ}

private lemma continuous_gradient_of_contDiff_one {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) : Continuous (gradient φ) := by
  have hf : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hcomp : gradient φ = fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ φ x) := by
    ext x
    rfl
  rw [hcomp]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp hf

private lemma hasCompactSupport_gradient_of_hasCompactSupport {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : HasCompactSupport φ) : HasCompactSupport (gradient φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_
  by_contra hnot
  have hzero : φ =ᶠ[𝓝 x] (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
    Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot)
      fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hgx : gradient φ x = 0 := by
    rw [hzero.gradient_eq]
    exact (hasGradientAt_const (𝕜 := ℝ) (c := (0 : ℝ)) (x := x)).gradient
  exact hx hgx

/-- Predicate asserting that a bounded-variation vector measure $F$ on $\mathbb{R}^n$ has
distributional divergence $\mathrm{div}(F) = \mu_+ - \mu_-$ for finite Borel measures
$\mu_+, \mu_-$, in the sense that $-\int \nabla \varphi \cdot dF = \int \varphi\,d\mu_+ -
\int \varphi\,d\mu_-$ for every $\varphi \in C^1_c(\mathbb{R}^n)$. -/
def HasDistDiv (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (μp μm : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  VectorMeasure.HasBoundedVariation F ∧ IsFiniteMeasure μp ∧ IsFiniteMeasure μm ∧
    ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      -(∫ᵛ x, gradient φ x ∂[innerSL ℝ; F]) = ∫ x, φ x ∂μp - ∫ x, φ x ∂μm

/-- Definitional expansion of `HasDistDiv`. -/
theorem hasDistDiv_def
    (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (μp μm : Measure (EuclideanSpace ℝ (Fin n))) :
    HasDistDiv F μp μm ↔
      VectorMeasure.HasBoundedVariation F ∧ IsFiniteMeasure μp ∧ IsFiniteMeasure μm ∧
        ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          -(∫ᵛ x, gradient φ x ∂[innerSL ℝ; F]) = ∫ x, φ x ∂μp - ∫ x, φ x ∂μm :=
  Iff.rfl

/-- A vector measure satisfying `HasDistDiv` has bounded variation. -/
theorem HasDistDiv.hasBoundedVariation
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))} (h : HasDistDiv F μp μm) :
    VectorMeasure.HasBoundedVariation F :=
  h.1

/-- The positive divergence part in `HasDistDiv` is a finite measure. -/
theorem HasDistDiv.isFiniteMeasure_pos
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))} (h : HasDistDiv F μp μm) :
    IsFiniteMeasure μp :=
  h.2.1

/-- The negative divergence part in `HasDistDiv` is a finite measure. -/
theorem HasDistDiv.isFiniteMeasure_neg
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))} (h : HasDistDiv F μp μm) :
    IsFiniteMeasure μm :=
  h.2.2.1

/-- Evaluation of `HasDistDiv` on a compactly supported $C^1$ test function. -/
theorem HasDistDiv.integral_gradient_eq
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))} (h : HasDistDiv F μp μm)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (hK : HasCompactSupport φ) :
    -(∫ᵛ x, gradient φ x ∂[innerSL ℝ; F]) = ∫ x, φ x ∂μp - ∫ x, φ x ∂μm :=
  h.2.2.2 φ hφ hK

/-- The zero vector measure has zero distributional divergence. -/
theorem HasDistDiv.zero :
    HasDistDiv (0 : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) 0 0 :=
  ⟨inferInstance, inferInstance, inferInstance, fun _ _ _ ↦ by simp⟩

/-- Distributional divergence is additive in the vector measure and source/sink measures. -/
theorem HasDistDiv.add
    {F₁ F₂ : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {μp₁ μm₁ μp₂ μm₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₁ : HasDistDiv F₁ μp₁ μm₁) (h₂ : HasDistDiv F₂ μp₂ μm₂) :
    HasDistDiv (F₁ + F₂) (μp₁ + μp₂) (μm₁ + μm₂) := by
  have := h₁.hasBoundedVariation
  have := h₂.hasBoundedVariation
  have := h₁.isFiniteMeasure_pos
  have := h₁.isFiniteMeasure_neg
  have := h₂.isFiniteMeasure_pos
  have := h₂.isFiniteMeasure_neg
  refine ⟨inferInstance, inferInstance, inferInstance, fun φ hφ hK ↦ ?_⟩
  have hgc : Continuous (gradient φ) := continuous_gradient_of_contDiff_one hφ
  have hgk : HasCompactSupport (gradient φ) := hasCompactSupport_gradient_of_hasCompactSupport hK
  have hiF₁ : F₁.Integrable (gradient φ) := hgc.integrable_of_hasCompactSupport hgk
  have hiF₂ : F₂.Integrable (gradient φ) := hgc.integrable_of_hasCompactSupport hgk
  have hip₁ : Integrable φ μp₁ := hφ.continuous.integrable_of_hasCompactSupport hK
  have hip₂ : Integrable φ μp₂ := hφ.continuous.integrable_of_hasCompactSupport hK
  have him₁ : Integrable φ μm₁ := hφ.continuous.integrable_of_hasCompactSupport hK
  have him₂ : Integrable φ μm₂ := hφ.continuous.integrable_of_hasCompactSupport hK
  rw [VectorMeasure.integral_add_vectorMeasure hiF₁ hiF₂,
    integral_add_measure hip₁ hip₂, integral_add_measure him₁ him₂]
  have e₁ := h₁.integral_gradient_eq hφ hK
  have e₂ := h₂.integral_gradient_eq hφ hK
  linarith

/-- Negating a vector measure swaps the source and sink measures in `HasDistDiv`. -/
theorem HasDistDiv.neg
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))} (h : HasDistDiv F μp μm) :
    HasDistDiv (-F) μm μp := by
  have := h.hasBoundedVariation
  have := h.isFiniteMeasure_pos
  have := h.isFiniteMeasure_neg
  refine ⟨inferInstance, inferInstance, inferInstance, fun φ hφ hK ↦ ?_⟩
  rw [VectorMeasure.integral_neg_vectorMeasure]
  have e := h.integral_gradient_eq hφ hK
  linarith

/-- Scaling a vector measure and its source/sink measures by a nonnegative real scalar preserves
`HasDistDiv`. -/
theorem HasDistDiv.smul
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))} (h : HasDistDiv F μp μm) (c : ℝ≥0) :
    HasDistDiv (c • F) (c • μp) (c • μm) := by
  have := h.hasBoundedVariation
  have := h.isFiniteMeasure_pos
  have := h.isFiniteMeasure_neg
  refine ⟨inferInstance, inferInstance, inferInstance, fun φ hφ hK ↦ ?_⟩
  rw [VectorMeasure.integral_smul_nnreal_vectorMeasure, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def, NNReal.smul_def,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have e := h.integral_gradient_eq hφ hK
  linear_combination (c : ℝ) * e

/-- Scaling by a nonnegative real number $c \ge 0$ preserves `HasDistDiv`. -/
theorem HasDistDiv.smul_of_nonneg
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))} (h : HasDistDiv F μp μm)
    {c : ℝ} (hc : 0 ≤ c) :
    HasDistDiv (c • F) (ENNReal.ofReal c • μp) (ENNReal.ofReal c • μm) := by
  let c' : ℝ≥0 := ⟨c, hc⟩
  have hc_eq : c' • F = c • F := rfl
  have hμp : c' • μp = ENNReal.ofReal c • μp := by
    rw [ENNReal.ofReal_eq_coe_nnreal hc]
    rfl
  have hμm : c' • μm = ENNReal.ofReal c • μm := by
    rw [ENNReal.ofReal_eq_coe_nnreal hc]
    rfl
  simpa only [hc_eq, hμp, hμm] using h.smul c'

/-- Adding a divergence-free vector measure preserves the distributional divergence of $F$. -/
theorem HasDistDiv.eq_of_zero_div_add
    {F₀ F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))}
    (h₀ : HasDistDiv F₀ 0 0) (h : HasDistDiv F μp μm) :
    HasDistDiv (F₀ + F) μp μm := by
  simpa using h₀.add h

/-- If the positive and negative divergence parts coincide, then the field is divergence-free. -/
theorem HasDistDiv.zero_of_eq
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : HasDistDiv F μ μ) :
    HasDistDiv F 0 0 := by
  refine ⟨h.hasBoundedVariation, inferInstance, inferInstance, fun φ hφ hK ↦ ?_⟩
  rw [h.integral_gradient_eq hφ hK, sub_self]
  simp

/-- **Compact-support drop for distributional divergence.** If $F$, $\mu_+$, and $\mu_-$ all
vanish outside a compact set $K \subseteq \mathbb{R}^n$, then `HasDistDiv F μp μm` extends from
$C^1_c(\mathbb{R}^n)$ to all $C^1(\mathbb{R}^n)$ test functions without assuming compact support. -/
theorem HasDistDiv.integral_gradient_eq_of_isCompact
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))} (h : HasDistDiv F μp μm)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hF : F.variation Kᶜ = 0) (hp : μp Kᶜ = 0) (hm : μm Kᶜ = 0)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    -(∫ᵛ x, gradient φ x ∂[innerSL ℝ; F]) = ∫ x, φ x ∂μp - ∫ x, φ x ∂μm := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R₀ 0
  have hKR : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    { rIn := R + 1
      rOut := R + 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ χ x * φ x
  have hψ_cd : ContDiff ℝ 1 ψ := χ.contDiff.mul hφ
  have hψ_cs : HasCompactSupport ψ := χ.hasCompactSupport.mul_right
  have hψ_eq_ball : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R + 1), ψ y = φ y := by
    intro y hy
    have hχy : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp [ψ, hχy]
  have hK_ball : K ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R + 1) :=
    hKR.trans (Metric.closedBall_subset_ball (by linarith))
  have hψ_eq_K : ∀ x ∈ K, ψ x = φ x := fun x hx ↦ hψ_eq_ball x (hK_ball hx)
  have hgrad_eq_K : ∀ x ∈ K, gradient ψ x = gradient φ x := fun x hx ↦ by
    have hev : ψ =ᶠ[𝓝 x] φ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hK_ball hx)) hψ_eq_ball
    exact hev.gradient_eq
  have haeF : gradient ψ =ᵐ[F.variation] gradient φ := by
    filter_upwards [mem_ae_iff.mpr hF] with x hx
    exact hgrad_eq_K x hx
  have haep : ψ =ᵐ[μp] φ := by
    filter_upwards [mem_ae_iff.mpr hp] with x hx
    exact hψ_eq_K x hx
  have haem : ψ =ᵐ[μm] φ := by
    filter_upwards [mem_ae_iff.mpr hm] with x hx
    exact hψ_eq_K x hx
  rw [← VectorMeasure.integral_congr_ae haeF, ← integral_congr_ae haep, ← integral_congr_ae haem]
  exact h.integral_gradient_eq hψ_cd hψ_cs

/-- A vector measure $F$ on $\mathbb{R}^n$ is $\mathcal{H}^1$-diffuse if its total variation
vanishes on every Borel set of finite $1$-dimensional Euclidean Hausdorff measure. -/
def IsH1Diffuse (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B → μHE[1] B < ⊤ → F.variation B = 0

/-- Definitional expansion of `IsH1Diffuse`. -/
theorem isH1Diffuse_def
    (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    IsH1Diffuse F ↔
      ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B → μHE[1] B < ⊤ → F.variation B = 0 :=
  Iff.rfl

/-- $\mathcal{H}^1$-diffuseness of $|F|$ is equivalent to $F(B) = 0$ for every Borel set $B$ with
$\mathcal{H}^1(B) < \infty$. -/
theorem isH1Diffuse_iff_apply_eq_zero
    (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    IsH1Diffuse F ↔
      ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B → μHE[1] B < ⊤ → F B = 0 := by
  constructor
  · intro h B hB hH1
    exact (VectorMeasure.variation_apply_eq_zero hB).1 (h B hB hH1) B subset_rfl hB
  · intro h B hB hH1
    refine (VectorMeasure.variation_apply_eq_zero hB).2 fun A hAB hA ↦ ?_
    exact h A hA ((measure_mono hAB).trans_lt hH1)

/-- The zero vector measure is $\mathcal{H}^1$-diffuse. -/
theorem isH1Diffuse_zero :
    IsH1Diffuse (0 : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :=
  fun _ _ _ ↦ by simp

/-- The sum of two $\mathcal{H}^1$-diffuse vector measures is $\mathcal{H}^1$-diffuse. -/
theorem IsH1Diffuse.add
    {F₁ F₂ : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsH1Diffuse F₁) (h₂ : IsH1Diffuse F₂) : IsH1Diffuse (F₁ + F₂) := by
  intro B hB hH1
  have hle := VectorMeasure.variation_add_le (μ := F₁) (ν := F₂) B
  rw [add_apply, h₁ B hB hH1, h₂ B hB hH1, add_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- Scaling an $\mathcal{H}^1$-diffuse vector measure by any real scalar preserves
$\mathcal{H}^1$-diffuseness. -/
theorem IsH1Diffuse.smul
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (h : IsH1Diffuse F) (c : ℝ) : IsH1Diffuse (c • F) := by
  intro B hB hH1
  rw [VectorMeasure.variation_smul, smul_apply, h B hB hH1, smul_zero]

/-- Restricting an $\mathcal{H}^1$-diffuse vector measure to any subset preserves
$\mathcal{H}^1$-diffuseness. -/
theorem IsH1Diffuse.restrict
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (h : IsH1Diffuse F) (A : Set (EuclideanSpace ℝ (Fin n))) : IsH1Diffuse (F.restrict A) := by
  intro B hB hH1
  have hle : (F.restrict A).variation B ≤ F.variation B :=
    (VectorMeasure.variation_restrict_le B).trans (Measure.restrict_le_self B)
  rw [h B hB hH1] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- Predicate asserting that $F \in \mathcal{DM}^n(\mathbb{R}^n)$ is a divergence-measure vector
field: $F$ has bounded total variation and admits a finite signed Borel measure $\sigma$
representing its distributional divergence. -/
def IsDivMeasureField
    (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) : Prop :=
  VectorMeasure.HasBoundedVariation F ∧
    ∃ σ : SignedMeasure (EuclideanSpace ℝ (Fin n)),
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        -(∫ᵛ x, gradient φ x ∂[innerSL ℝ; F]) = ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; σ]

/-- Definitional expansion of `IsDivMeasureField`. -/
theorem isDivMeasureField_def
    (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    IsDivMeasureField F ↔
      VectorMeasure.HasBoundedVariation F ∧
        ∃ σ : SignedMeasure (EuclideanSpace ℝ (Fin n)),
          ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
            -(∫ᵛ x, gradient φ x ∂[innerSL ℝ; F]) = ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; σ] :=
  Iff.rfl

/-- Every divergence-measure vector field has bounded variation. -/
theorem IsDivMeasureField.hasBoundedVariation
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (h : IsDivMeasureField F) : VectorMeasure.HasBoundedVariation F :=
  h.1

/-- Every vector measure satisfying `HasDistDiv F μp μm` is a divergence-measure vector field,
with distributional divergence signed measure $\mu_+.\mathrm{toSignedMeasure} -
\mu_-.\mathrm{toSignedMeasure}$. -/
theorem HasDistDiv.isDivMeasureField
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))} (h : HasDistDiv F μp μm) :
    IsDivMeasureField F := by
  have := h.isFiniteMeasure_pos
  have := h.isFiniteMeasure_neg
  refine ⟨h.hasBoundedVariation, μp.toSignedMeasure - μm.toSignedMeasure, fun φ hφ hK ↦ ?_⟩
  rw [h.integral_gradient_eq hφ hK,
    VectorMeasure.integral_mul_toSignedMeasure_sub
      (hφ.continuous.integrable_of_hasCompactSupport hK)
      (hφ.continuous.integrable_of_hasCompactSupport hK)]

/-- A vector measure belongs to $\mathcal{DM}^n(\mathbb{R}^n)$ if and only if it satisfies
`HasDistDiv F μp μm` for some pair of finite Borel measures $\mu_+, \mu_-$. -/
theorem isDivMeasureField_iff_exists_hasDistDiv
    (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    IsDivMeasureField F ↔
      ∃ μp μm : Measure (EuclideanSpace ℝ (Fin n)), HasDistDiv F μp μm := by
  constructor
  · rintro ⟨hF, σ, hσ⟩
    refine ⟨σ.toJordanDecomposition.posPart, σ.toJordanDecomposition.negPart,
      hF, inferInstance, inferInstance, fun φ hφ hK ↦ ?_⟩
    rw [hσ φ hφ hK]
    have hint : σ.Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hK
    exact VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ hint
  · rintro ⟨_, _, h⟩
    exact h.isDivMeasureField

end DistributionalDivergence

/-! ### Section 3: Line-Integral Vector Measures of Lipschitz Curves -/

section CurveVectorMeasure

variable {n : ℕ}

private def clampUnit (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma clampUnit_mem_Icc (t : ℝ) : clampUnit t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clampUnit_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clampUnit t = t := by
  simp [clampUnit, min_eq_right ht.2, max_eq_right ht.1]

private lemma continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma continuous_comp_clampUnit {γ : ℝ → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hγ : LipschitzOnWith K γ (Icc (0 : ℝ) 1)) : Continuous (fun t ↦ γ (clampUnit t)) :=
  hγ.continuousOn.comp_continuous continuous_clampUnit clampUnit_mem_Icc

private lemma absolutelyContinuousOnInterval_of_lipschitzOnWith_Icc
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hγ : LipschitzOnWith K γ (Icc (0 : ℝ) 1)) :
    AbsolutelyContinuousOnInterval γ 0 1 := by
  have hγ' : LipschitzOnWith K γ (uIcc (0 : ℝ) 1) := by rwa [uIcc_of_le zero_le_one]
  exact hγ'.absolutelyContinuousOnInterval

private lemma integrable_deriv_Icc_of_lipschitzOnWith {γ : ℝ → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hγ : LipschitzOnWith K γ (Icc (0 : ℝ) 1)) :
    Integrable (deriv γ) (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hAC := absolutelyContinuousOnInterval_of_lipschitzOnWith_Icc hγ
  rw [← restrict_Ioc_eq_restrict_Icc]
  exact hAC.integrableOn_deriv_Ioc

/-- The line-integral vector measure $F_\gamma$ induced by a curve
$\gamma : \mathbb{R} \to \mathbb{R}^n$ over $[0, 1]$, defined as the pushforward of the velocity
density measure $(\mathcal{L}^1 \llcorner [0, 1]).\mathrm{withDensity}_v\,(\dot{\gamma})$ along
the clamped parameterization $t \mapsto \gamma(\max(0, \min(1, t)))$. Clamping ensures global
continuity and measurability whenever $\gamma$ is Lipschitz on $[0, 1]$, independent of its values
outside $[0, 1]$. -/
noncomputable def curveVectorMeasure (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  ((volume.restrict (Icc (0 : ℝ) 1)).withDensityᵥ (deriv γ)).map (fun t ↦ γ (max 0 (min 1 t)))

/-- Definitional formula for `curveVectorMeasure`. -/
theorem curveVectorMeasure_def (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    curveVectorMeasure γ =
      ((volume.restrict (Icc (0 : ℝ) 1)).withDensityᵥ (deriv γ)).map
        (fun t ↦ γ (max 0 (min 1 t))) := by
  rfl

/-- Two curves that agree on $[0, 1]$ induce the same line-integral vector measure. -/
theorem curveVectorMeasure_congr {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : EqOn γ₁ γ₂ (Icc (0 : ℝ) 1)) :
    curveVectorMeasure γ₁ = curveVectorMeasure γ₂ := by
  have hclamp : (fun t ↦ γ₁ (max 0 (min 1 t))) = fun t ↦ γ₂ (max 0 (min 1 t)) := by
    funext t
    exact h (clampUnit_mem_Icc t)
  have hderiv : deriv γ₁ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] deriv γ₂ := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne (1 : ℝ)] with t ht0 ht1 ht
    have hmem : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
    have hev : γ₁ =ᶠ[𝓝 t] γ₂ :=
      Filter.eventually_of_mem (Icc_mem_nhds hmem.1 hmem.2) h
    exact hev.deriv_eq
  rw [curveVectorMeasure_def, curveVectorMeasure_def, hclamp, WithDensityᵥEq.congr_ae hderiv]

/-- Every line-integral vector measure has bounded total variation. -/
instance hasBoundedVariation_curveVectorMeasure (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    VectorMeasure.HasBoundedVariation (curveVectorMeasure γ) := by
  rw [curveVectorMeasure_def]
  infer_instance

/-- The total variation of $F_\gamma$ is bounded above by the arc length
`eVariationOn γ (Icc 0 1)` of $\gamma$ on $[0, 1]$. -/
theorem variation_curveVectorMeasure_univ_le {γ : ℝ → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hγ : LipschitzOnWith K γ (Icc (0 : ℝ) 1)) :
    (curveVectorMeasure γ).variation univ ≤ eVariationOn γ (Icc (0 : ℝ) 1) := by
  let γc : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ γ (clampUnit t)
  have hγc : Measurable γc := (continuous_comp_clampUnit hγ).measurable
  have hderiv := integrable_deriv_Icc_of_lipschitzOnWith hγ
  have hAC := absolutelyContinuousOnInterval_of_lipschitzOnWith_Icc hγ
  calc
    (curveVectorMeasure γ).variation univ
        ≤ (((volume.restrict (Icc (0 : ℝ) 1)).withDensityᵥ (deriv γ)).variation.map γc) univ :=
          VectorMeasure.variation_map_le univ
    _ = ((volume.restrict (Icc (0 : ℝ) 1)).withDensityᵥ (deriv γ)).variation univ := by
          rw [Measure.map_apply hγc MeasurableSet.univ, preimage_univ]
    _ = ∫⁻ t in Icc (0 : ℝ) 1, ‖deriv γ t‖ₑ :=
          VectorMeasure.variation_withDensityᵥ_univ hderiv
    _ = ∫⁻ t in uIoc (0 : ℝ) 1, ‖deriv γ t‖ₑ := by
          rw [uIoc_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
    _ = eVariationOn γ (uIcc (0 : ℝ) 1) :=
          hAC.eVariationOn_eq_lintegral_enorm_deriv.symm
    _ = eVariationOn γ (Icc (0 : ℝ) 1) := by
          rw [uIcc_of_le zero_le_one]

/-- Integration of a measurable test vector field bounded on $\gamma([0, 1])$ against
`curveVectorMeasure γ` computes the line integral $\int_0^1 \langle \varphi(\gamma(t)),
\dot{\gamma}(t) \rangle \, dt$. -/
theorem integral_curveVectorMeasure_of_measurable {γ : ℝ → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hγ : LipschitzOnWith K γ (Icc (0 : ℝ) 1))
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφm : Measurable φ) (hφb : ∃ C : ℝ, ∀ x ∈ γ '' Icc (0 : ℝ) 1, ‖φ x‖ ≤ C) :
    ∫ᵛ x, φ x ∂[innerSL ℝ; curveVectorMeasure γ] =
      ∫ t in Icc (0 : ℝ) 1, ⟪φ (γ t), deriv γ t⟫_ℝ := by
  obtain ⟨C, hC⟩ := hφb
  let γc : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ γ (clampUnit t)
  have hγc : Measurable γc := (continuous_comp_clampUnit hγ).measurable
  have hderiv := integrable_deriv_Icc_of_lipschitzOnWith hγ
  set μ₀ := (volume.restrict (Icc (0 : ℝ) 1)).withDensityᵥ (deriv γ)
  have hφ_int : μ₀.Integrable (φ ∘ γc) := by
    refine VectorMeasure.integrable_withDensityᵥ_of_bound
      (hφm.comp hγc).aestronglyMeasurable C ?_
    exact ae_of_all _ fun t ↦ hC (γ (clampUnit t)) (mem_image_of_mem γ (clampUnit_mem_Icc t))
  rw [curveVectorMeasure_def]
  change ∫ᵛ x, φ x ∂[innerSL ℝ; μ₀.map γc] = _
  rw [VectorMeasure.integral_map hγc hφm.aestronglyMeasurable hφ_int]
  change ∫ᵛ t, (φ ∘ γc) t ∂[innerSL ℝ; (volume.restrict (Icc (0 : ℝ) 1)).withDensityᵥ (deriv γ)] = _
  rw [VectorMeasure.integral_withDensityᵥ (innerSL ℝ) hderiv hφ_int]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  simp only [Function.comp_apply, γc, clampUnit_of_mem_Icc ht]
  rfl

/-- Integration of any continuous vector field $\varphi : \mathbb{R}^n \to \mathbb{R}^n$ against
`curveVectorMeasure γ` equals the line integral
$\int_{[0, 1]} \langle \varphi(\gamma(t)), \dot{\gamma}(t) \rangle \, dt$. -/
theorem integral_curveVectorMeasure {γ : ℝ → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hγ : LipschitzOnWith K γ (Icc (0 : ℝ) 1))
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hφ : Continuous φ) :
    ∫ᵛ x, φ x ∂[innerSL ℝ; curveVectorMeasure γ] =
      ∫ t in Icc (0 : ℝ) 1, ⟪φ (γ t), deriv γ t⟫_ℝ := by
  have hcomp : IsCompact (γ '' Icc (0 : ℝ) 1) := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hφ.continuousOn
  exact integral_curveVectorMeasure_of_measurable hγ hφ.measurable ⟨C, hC⟩

/-- Every Lipschitz curve $\gamma$ on $[0, 1]$ defines a line-integral vector measure with
distributional divergence $\delta_{\gamma(0)} - \delta_{\gamma(1)}$. -/
theorem hasDistDiv_curveVectorMeasure {γ : ℝ → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hγ : LipschitzOnWith K γ (Icc (0 : ℝ) 1)) :
    HasDistDiv (curveVectorMeasure γ) (Measure.dirac (γ 0)) (Measure.dirac (γ 1)) := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun φ hφ _ ↦ ?_⟩
  have hgc : Continuous (gradient φ) := continuous_gradient_of_contDiff_one hφ
  have hAC := absolutelyContinuousOnInterval_of_lipschitzOnWith_Icc hγ
  have hV : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt γ (deriv γ t) t := by
    filter_upwards [hAC.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hmem
    exact (ht (uIoc_subset_uIcc hmem)).hasDerivAt
  have hftc : ∫ t in (0 : ℝ)..1, fderiv ℝ φ (γ t) (deriv γ t) = φ (γ 1) - φ (γ 0) :=
    hAC.integral_fderiv_apply_eq_sub hV hφ
  rw [integral_curveVectorMeasure hγ hgc]
  simp_rw [inner_gradient_left]
  rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le zero_le_one,
    hftc, integral_dirac, integral_dirac]
  ring

private lemma vectorMeasure_map_map {α β γ M : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [AddCommMonoid M] [TopologicalSpace M]
    (v : VectorMeasure α M) {f : α → β} {g : β → γ} (hf : Measurable f) (hg : Measurable g) :
    (v.map f).map g = v.map (g ∘ f) := by
  ext s hs
  rw [VectorMeasure.map_apply _ hg hs, VectorMeasure.map_apply _ hf (hg hs),
    VectorMeasure.map_apply _ (hg.comp hf) hs, preimage_comp]

private lemma tsum_fiber_of_injOn {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hinj : InjOn γ (Icc (0 : ℝ) 1)) (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (y : EuclideanSpace ℝ (Fin n)) :
    (∑' t : ↥(Icc (0 : ℝ) 1 ∩ γ ⁻¹' {y}), f (γ (clampUnit t.1))) =
      (γ '' Icc (0 : ℝ) 1).indicator f y := by
  by_cases hy : y ∈ γ '' Icc (0 : ℝ) 1
  · obtain ⟨t₀, ht₀, rfl⟩ := hy
    rw [tsum_eq_single (⟨t₀, ht₀, rfl⟩ : ↥(Icc (0 : ℝ) 1 ∩ γ ⁻¹' {γ t₀}))
      fun ⟨t, ht, hgt⟩ hne ↦ absurd (Subtype.ext (hinj ht ht₀ hgt)) hne]
    simp [clampUnit_of_mem_Icc ht₀, mem_image_of_mem γ ht₀]
  · have : IsEmpty ↥(Icc (0 : ℝ) 1 ∩ γ ⁻¹' {y}) := ⟨fun ⟨t, ht, hgt⟩ ↦ hy ⟨t, ht, hgt⟩⟩
    rw [tsum_empty]
    simp [hy]

/-- **Line-integral total variation identity.** For a curve
$\gamma : \mathbb{R} \to \mathbb{R}^n$ that is Lipschitz and injective on $[0, 1]$, the total
variation measure of `curveVectorMeasure γ` equals the $1$-dimensional Euclidean Hausdorff measure
restricted to the trace $\gamma([0, 1])$. -/
theorem variation_curveVectorMeasure_of_injOn {γ : ℝ → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hγ : LipschitzOnWith K γ (Icc (0 : ℝ) 1)) (hinj : InjOn γ (Icc (0 : ℝ) 1)) :
    (curveVectorMeasure γ).variation = μHE[1].restrict (γ '' Icc (0 : ℝ) 1) := by
  let ι : Icc (0 : ℝ) 1 → ℝ := Subtype.val
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe measurableSet_Icc
  let νI : Measure (Icc (0 : ℝ) 1) := volume.comap ι
  have hνI_map : νI.map ι = volume.restrict (Icc (0 : ℝ) 1) :=
    map_comap_subtype_coe measurableSet_Icc volume
  have hderiv : Integrable (deriv γ) (volume.restrict (Icc (0 : ℝ) 1)) :=
    integrable_deriv_Icc_of_lipschitzOnWith hγ
  have hderivI : Integrable (deriv γ ∘ ι) νI := by
    rw [← hι.integrable_map_iff, hνI_map]
    exact hderiv
  let μI := νI.withDensityᵥ (deriv γ ∘ ι)
  have hμI_map : μI.map ι = (volume.restrict (Icc (0 : ℝ) 1)).withDensityᵥ (deriv γ) := by
    ext s hs
    rw [VectorMeasure.map_apply _ hι.measurable hs,
      withDensityᵥ_apply hderivI (hι.measurable hs), withDensityᵥ_apply hderiv hs,
      ← hνI_map, hι.setIntegral_map]
    rfl
  let γc : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ γ (clampUnit t)
  have hγc : Measurable γc := (continuous_comp_clampUnit hγ).measurable
  let γI : Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin n) := fun x ↦ γ x.1
  have hcomp : γc ∘ ι = γI := by
    funext x
    simp [γc, γI, ι, clampUnit_of_mem_Icc x.2]
  have hcurve_eq : curveVectorMeasure γ = μI.map γI := by
    rw [curveVectorMeasure_def]
    change ((volume.restrict (Icc (0 : ℝ) 1)).withDensityᵥ (deriv γ)).map γc = μI.map γI
    rw [← hμI_map, vectorMeasure_map_map μI hι.measurable hγc, hcomp]
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hγI_cont : Continuous γI := hγ.continuousOn.domRestrict
  have hγI_inj : Function.Injective γI := fun a b hab ↦ Subtype.ext (hinj a.2 b.2 hab)
  have hγI_emb : MeasurableEmbedding γI :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      hγI_cont hγI_inj hγI_cont.isClosedMap).measurableEmbedding
  have hvar : (curveVectorMeasure γ).variation =
      (νI.withDensity fun x ↦ ‖deriv γ (ι x)‖ₑ).map γI := by
    rw [hcurve_eq, hγI_emb.variation_map, Measure.variation_withDensityᵥ hderivI]
    rfl
  ext B hB
  rw [hvar, Measure.map_apply hγI_emb.measurable hB,
    withDensity_apply _ (hγI_emb.measurable hB),
    ← lintegral_indicator (hγI_emb.measurable hB)]
  have hind : (fun x : Icc (0 : ℝ) 1 ↦
      (γI ⁻¹' B).indicator (fun x ↦ ‖deriv γ (ι x)‖ₑ) x) =
      fun x : Icc (0 : ℝ) 1 ↦ ‖deriv γ (ι x)‖ₑ * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γc (ι x)) := by
    funext x
    by_cases hx : γ x.1 ∈ B
    · simp [γI, γc, ι, clampUnit_of_mem_Icc x.2, hx]
    · simp [γI, γc, ι, clampUnit_of_mem_Icc x.2, hx]
  have hmeas_g : Measurable (fun t : ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γc t)) :=
    (measurable_const.indicator hB).comp hγc
  have hmeas_prod : Measurable (fun t : ℝ ↦
      ‖deriv γ t‖ₑ * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γc t)) :=
    (measurable_deriv γ).eNorm.mul hmeas_g
  rw [hind, ← lintegral_map hmeas_prod hι.measurable, hνI_map,
    hγ.lintegral_enorm_deriv_mul_eq_lintegral_tsum hmeas_g, Measure.restrict_apply hB]
  have hfiber : ∀ y : EuclideanSpace ℝ (Fin n),
      (∑' t : ↥(Icc (0 : ℝ) 1 ∩ γ ⁻¹' {y}), B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γc t.1)) =
      (B ∩ γ '' Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := fun y ↦ by
    rw [tsum_fiber_of_injOn hinj (B.indicator (fun _ ↦ (1 : ℝ≥0∞))) y, indicator_indicator,
      inter_comm]
  simp_rw [hfiber]
  rw [lintegral_indicator (hB.inter
    (isCompact_Icc.image_of_continuousOn hγ.continuousOn).isClosed.measurableSet),
    setLIntegral_one]

/-- Weighted Lebesgue integral against the variation of `curveVectorMeasure γ` for an injective
Lipschitz curve $\gamma$ on $[0, 1]$. -/
theorem lintegral_variation_curveVectorMeasure_of_injOn {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {K : ℝ≥0} (hγ : LipschitzOnWith K γ (Icc (0 : ℝ) 1)) (hinj : InjOn γ (Icc (0 : ℝ) 1))
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(curveVectorMeasure γ).variation =
      ∫⁻ t in Icc (0 : ℝ) 1, f (γ t) * ‖deriv γ t‖ₑ := by
  let γc : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ γ (clampUnit t)
  have hγc : Measurable γc := (continuous_comp_clampUnit hγ).measurable
  have hg : Measurable (fun t ↦ f (γc t)) := hf.comp hγc
  have himg_meas : MeasurableSet (γ '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hγ.continuousOn).isClosed.measurableSet
  rw [variation_curveVectorMeasure_of_injOn hγ hinj, ← lintegral_indicator himg_meas]
  have harea := hγ.lintegral_enorm_deriv_mul_eq_lintegral_tsum hg
  dsimp only [γc] at harea
  simp_rw [← tsum_fiber_of_injOn hinj f, ← harea]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  rw [mul_comm, clampUnit_of_mem_Icc ht]

/-- The line-integral vector measure associated with the directed affine segment from $x$ to $y$
in $\mathbb{R}^n$. -/
noncomputable def segmentVectorMeasure (x y : EuclideanSpace ℝ (Fin n)) :
    VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  curveVectorMeasure (AffineMap.lineMap x y)

/-- Definitional formula for `segmentVectorMeasure`. -/
theorem segmentVectorMeasure_def (x y : EuclideanSpace ℝ (Fin n)) :
    segmentVectorMeasure x y = curveVectorMeasure (AffineMap.lineMap x y) := by
  rfl

/-- A degenerate segment from $x$ to $x$ induces the zero vector measure. -/
@[simp]
theorem segmentVectorMeasure_self (x : EuclideanSpace ℝ (Fin n)) :
    segmentVectorMeasure x x = 0 := by
  have hderiv : deriv (AffineMap.lineMap x x : ℝ → EuclideanSpace ℝ (Fin n)) = 0 := by
    funext t
    simpa using (AffineMap.hasDerivAt_lineMap (a := x) (b := x) (x := t)).deriv
  rw [segmentVectorMeasure_def, curveVectorMeasure_def, hderiv, withDensityᵥ_zero,
    VectorMeasure.map_zero]

/-- The directed segment vector measure from $x$ to $y$ has distributional divergence
$\delta_x - \delta_y$. -/
theorem hasDistDiv_segmentVectorMeasure (x y : EuclideanSpace ℝ (Fin n)) :
    HasDistDiv (segmentVectorMeasure x y) (Measure.dirac x) (Measure.dirac y) := by
  have hlip : LipschitzOnWith (nndist x y) (AffineMap.lineMap x y : ℝ → EuclideanSpace ℝ (Fin n))
      (Icc (0 : ℝ) 1) :=
    (lipschitzWith_lineMap x y).lipschitzOnWith
  simpa [segmentVectorMeasure_def] using hasDistDiv_curveVectorMeasure hlip

/-- The total variation measure of `segmentVectorMeasure x y` equals $\mathcal{H}^1$ restricted to
the closed line segment $[x, y]$ (including the degenerate case $x = y$). -/
theorem variation_segmentVectorMeasure (x y : EuclideanSpace ℝ (Fin n)) :
    (segmentVectorMeasure x y).variation = μHE[1].restrict (segment ℝ x y) := by
  by_cases hxy : x = y
  · subst hxy
    rw [segmentVectorMeasure_self, VectorMeasure.variation_zero, segment_same]
    have h0 : μHE[1] ({x} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
      rcases Measure.euclideanHausdorffMeasure_zero_or_top
        (X := EuclideanSpace ℝ (Fin n)) (d₁ := 0) (d₂ := 1) Nat.zero_lt_one {x} with h | h
      · exact h
      · exfalso
        simp at h
    exact (Measure.restrict_eq_zero.mpr h0).symm
  · have hlip : LipschitzOnWith (nndist x y) (AffineMap.lineMap x y : ℝ → EuclideanSpace ℝ (Fin n))
        (Icc (0 : ℝ) 1) :=
      (lipschitzWith_lineMap x y).lipschitzOnWith
    have hinj : InjOn (AffineMap.lineMap x y : ℝ → EuclideanSpace ℝ (Fin n)) (Icc (0 : ℝ) 1) :=
      (AffineMap.lineMap_injective ℝ hxy).injOn
    rw [segmentVectorMeasure_def, variation_curveVectorMeasure_of_injOn hlip hinj,
      segment_eq_image_lineMap]

/-- The total variation mass of `segmentVectorMeasure x y` equals `edist x y`. -/
@[simp]
theorem variation_segmentVectorMeasure_univ (x y : EuclideanSpace ℝ (Fin n)) :
    (segmentVectorMeasure x y).variation univ = edist x y := by
  by_cases hxy : x = y
  · subst hxy
    simp [segmentVectorMeasure_self]
  · have hlip : LipschitzOnWith (nndist x y) (AffineMap.lineMap x y : ℝ → EuclideanSpace ℝ (Fin n))
        (Icc (0 : ℝ) 1) :=
      (lipschitzWith_lineMap x y).lipschitzOnWith
    have hinj : InjOn (AffineMap.lineMap x y : ℝ → EuclideanSpace ℝ (Fin n)) (Icc (0 : ℝ) 1) :=
      (AffineMap.lineMap_injective ℝ hxy).injOn
    have h1 := lintegral_variation_curveVectorMeasure_of_injOn hlip hinj
      (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
    simp only [lintegral_one, one_mul] at h1
    rw [segmentVectorMeasure_def, h1]
    have hderiv : ∀ t : ℝ,
        deriv (AffineMap.lineMap x y : ℝ → EuclideanSpace ℝ (Fin n)) t = y - x :=
      fun t ↦ (AffineMap.hasDerivAt_lineMap (a := x) (b := y) (x := t)).deriv
    simp_rw [hderiv]
    rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
      edist_comm, eDist_eq_eNorm_sub]

end CurveVectorMeasure

/-! ### Section 4: Polyhedral Mass Fluxes and Branched Transport Cost -/

section BranchedTransport

variable {n : ℕ}

/-- The polyhedral mass flux induced by a finite list of weighted directed edges $(m, x, y)$. -/
noncomputable def polyhedralFlux
    (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  (edges.map fun e ↦ e.1 • segmentVectorMeasure e.2.1 e.2.2).sum

/-- The empty edge list induces the zero polyhedral mass flux. -/
@[simp]
theorem polyhedralFlux_nil :
    polyhedralFlux ([] : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) = 0 := by
  rfl

/-- Prepending a weighted edge adds its weighted segment vector measure to the polyhedral flux. -/
@[simp]
theorem polyhedralFlux_cons
    (e : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    polyhedralFlux (e :: edges) =
      e.1 • segmentVectorMeasure e.2.1 e.2.2 + polyhedralFlux edges := by
  rfl

/-- Every polyhedral mass flux has bounded total variation. -/
instance hasBoundedVariation_polyhedralFlux
    (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    VectorMeasure.HasBoundedVariation (polyhedralFlux edges) := by
  induction edges with
  | nil => rw [polyhedralFlux_nil]; infer_instance
  | cons e es ih =>
    rw [polyhedralFlux_cons]
    have : VectorMeasure.HasBoundedVariation (segmentVectorMeasure e.2.1 e.2.2) := by
      rw [segmentVectorMeasure_def]; infer_instance
    infer_instance

/-- The discrete branched transport cost $\sum_e \tau(m_e)\,|y_e - x_e|$ of a weighted directed
edge list with respect to a cost function $\tau : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def polyhedralBranchedCost (τ : ℝ → ℝ)
    (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  (edges.map fun e ↦ ENNReal.ofReal (τ e.1) * edist e.2.1 e.2.2).sum

/-- The empty edge list has zero polyhedral branched transport cost. -/
@[simp]
theorem polyhedralBranchedCost_nil (τ : ℝ → ℝ) :
    polyhedralBranchedCost τ
      ([] : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) = 0 := by
  rfl

/-- Prepending a weighted edge adds $\tau(m_e)\,|y_e - x_e|$ to the polyhedral branched cost. -/
@[simp]
theorem polyhedralBranchedCost_cons (τ : ℝ → ℝ)
    (e : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    polyhedralBranchedCost τ (e :: edges) =
      ENNReal.ofReal (τ e.1) * edist e.2.1 e.2.2 + polyhedralBranchedCost τ edges := by
  rfl

/-- Weak-$*$ convergence of bounded-variation vector measures in duality with compactly supported
continuous vector fields $C_c(\mathbb{R}^n; \mathbb{R}^n)$. -/
def VectorMeasureWeakStarTendsto
    (Fk : ℕ → VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ k, VectorMeasure.HasBoundedVariation (Fk k)) ∧ VectorMeasure.HasBoundedVariation F ∧
    ∀ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Continuous φ → HasCompactSupport φ →
      Tendsto (fun k ↦ ∫ᵛ x, φ x ∂[innerSL ℝ; Fk k]) atTop (𝓝 (∫ᵛ x, φ x ∂[innerSL ℝ; F]))

/-- Definitional expansion of `VectorMeasureWeakStarTendsto`. -/
theorem vectorMeasureWeakStarTendsto_def
    (Fk : ℕ → VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    VectorMeasureWeakStarTendsto Fk F ↔
      (∀ k, VectorMeasure.HasBoundedVariation (Fk k)) ∧ VectorMeasure.HasBoundedVariation F ∧
        ∀ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          Continuous φ → HasCompactSupport φ →
          Tendsto (fun k ↦ ∫ᵛ x, φ x ∂[innerSL ℝ; Fk k]) atTop
            (𝓝 (∫ᵛ x, φ x ∂[innerSL ℝ; F])) :=
  Iff.rfl

/-- Every constant sequence of a bounded-variation vector measure converges weak-$*$ to itself. -/
theorem vectorMeasureWeakStarTendsto_const
    (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    [VectorMeasure.HasBoundedVariation F] :
    VectorMeasureWeakStarTendsto (fun _ ↦ F) F :=
  ⟨fun _ ↦ inferInstance, inferInstance, fun _ _ _ ↦ tendsto_const_nhds⟩

/-- Weak-$*$ convergence of probability measures on $\mathbb{R}^n$ in duality with compactly
supported continuous scalar functions $C_c(\mathbb{R}^n)$. -/
def MeasureWeakStarTendsto (μk : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ k, IsProbabilityMeasure (μk k)) ∧ IsProbabilityMeasure μ ∧
    ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun k ↦ ∫ x, φ x ∂μk k) atTop (𝓝 (∫ x, φ x ∂μ))

/-- Definitional expansion of `MeasureWeakStarTendsto`. -/
theorem measureWeakStarTendsto_def (μk : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    MeasureWeakStarTendsto μk μ ↔
      (∀ k, IsProbabilityMeasure (μk k)) ∧ IsProbabilityMeasure μ ∧
        ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, Continuous φ → HasCompactSupport φ →
          Tendsto (fun k ↦ ∫ x, φ x ∂μk k) atTop (𝓝 (∫ x, φ x ∂μ)) :=
  Iff.rfl

/-- Every constant sequence of a probability measure converges weak-$*$ to itself. -/
theorem measureWeakStarTendsto_const (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] : MeasureWeakStarTendsto (fun _ ↦ μ) μ :=
  ⟨fun _ ↦ inferInstance, inferInstance, fun _ _ _ ↦ tendsto_const_nhds⟩

/-- Predicate asserting that $(F_k, \mu_+^k, \mu_-^k)$ with edge lists `edges_k` is an
approximating graph sequence converging weak-$*$ to $(F, \mu_+, \mu_-)$. -/
def IsApproxGraphSeq
    (Fk : ℕ → VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (μpk μmk : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (edgesk : ℕ → List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (μp μm : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ k, (∀ e ∈ edgesk k, 0 ≤ e.1) ∧ Fk k = polyhedralFlux (edgesk k) ∧
      HasDistDiv (Fk k) (μpk k) (μmk k)) ∧
    VectorMeasureWeakStarTendsto Fk F ∧
    MeasureWeakStarTendsto μpk μp ∧
    MeasureWeakStarTendsto μmk μm

/-- Definitional expansion of `IsApproxGraphSeq`. -/
theorem isApproxGraphSeq_def
    (Fk : ℕ → VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (μpk μmk : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (edgesk : ℕ → List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (μp μm : Measure (EuclideanSpace ℝ (Fin n))) :
    IsApproxGraphSeq Fk μpk μmk edgesk F μp μm ↔
      (∀ k, (∀ e ∈ edgesk k, 0 ≤ e.1) ∧ Fk k = polyhedralFlux (edgesk k) ∧
          HasDistDiv (Fk k) (μpk k) (μmk k)) ∧
        VectorMeasureWeakStarTendsto Fk F ∧
        MeasureWeakStarTendsto μpk μp ∧
        MeasureWeakStarTendsto μmk μm :=
  Iff.rfl

/-- The relaxed branched transport cost $\mathcal{J}^{\tau, \mu_+, \mu_-}[F]$ defined as the
infimum of $\liminf_{k \to \infty} \mathcal{J}^\tau(\mathrm{edges}_k)$ over all approximating
graph sequences $(F_k, \mu_+^k, \mu_-^k) \rightharpoonup^* (F, \mu_+, \mu_-)$. -/
noncomputable def branchedTransportCost (τ : ℝ → ℝ)
    (μp μm : Measure (EuclideanSpace ℝ (Fin n)))
    (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨅ (Fk : ℕ → VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (μpk : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (μmk : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (edgesk : ℕ → List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (_ : IsApproxGraphSeq Fk μpk μmk edgesk F μp μm),
    liminf (fun k ↦ polyhedralBranchedCost τ (edgesk k)) atTop

/-- Definitional expansion of `branchedTransportCost`. -/
theorem branchedTransportCost_def (τ : ℝ → ℝ)
    (μp μm : Measure (EuclideanSpace ℝ (Fin n)))
    (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    branchedTransportCost τ μp μm F =
      ⨅ (Fk : ℕ → VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
        (μpk : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
        (μmk : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
        (edgesk : ℕ → List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
        (_ : IsApproxGraphSeq Fk μpk μmk edgesk F μp μm),
        liminf (fun k ↦ polyhedralBranchedCost τ (edgesk k)) atTop := by
  rfl

/-- The relaxed branched transport cost of a nonnegative-weight polyhedral mass flux between
probability measures $\mu_+$ and $\mu_-$ is bounded above by its discrete polyhedral cost. -/
theorem branchedTransportCost_polyhedral_le (τ : ℝ → ℝ)
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μp] [IsProbabilityMeasure μm]
    {edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hedges : ∀ e ∈ edges, 0 ≤ e.1)
    (hdiv : HasDistDiv (polyhedralFlux edges) μp μm) :
    branchedTransportCost τ μp μm (polyhedralFlux edges) ≤ polyhedralBranchedCost τ edges := by
  have hseq : IsApproxGraphSeq (fun _ ↦ polyhedralFlux edges) (fun _ ↦ μp) (fun _ ↦ μm)
      (fun _ ↦ edges) (polyhedralFlux edges) μp μm :=
    ⟨fun _ ↦ ⟨hedges, rfl, hdiv⟩,
      vectorMeasureWeakStarTendsto_const (polyhedralFlux edges),
      measureWeakStarTendsto_const μp,
      measureWeakStarTendsto_const μm⟩
  rw [branchedTransportCost_def]
  refine (iInf_le _ (fun _ ↦ polyhedralFlux edges)).trans ?_
  refine (iInf_le _ (fun _ ↦ μp)).trans ?_
  refine (iInf_le _ (fun _ ↦ μm)).trans ?_
  refine (iInf_le _ (fun _ ↦ edges)).trans ?_
  refine (iInf_le _ hseq).trans ?_
  rw [liminf_const]

/-- Any vector measure $F$ with finite relaxed branched transport cost
$\mathcal{J}^{\tau, \mu_+, \mu_-}[F] < \infty$ satisfies the distributional divergence constraint
$\mathrm{div}(F) = \mu_+ - \mu_-$. -/
theorem hasDistDiv_of_branchedTransportCost_lt_top {τ : ℝ → ℝ}
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))}
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (h : branchedTransportCost τ μp μm F < ⊤) :
    HasDistDiv F μp μm := by
  rw [branchedTransportCost_def] at h
  obtain ⟨Fk, h⟩ := iInf_lt_top.mp h
  obtain ⟨μpk, h⟩ := iInf_lt_top.mp h
  obtain ⟨μmk, h⟩ := iInf_lt_top.mp h
  obtain ⟨edgesk, h⟩ := iInf_lt_top.mp h
  obtain ⟨hseq, _⟩ := iInf_lt_top.mp h
  rcases hseq with ⟨hstep, hF, hμp, hμm⟩
  have : IsProbabilityMeasure μp := hμp.2.1
  have : IsProbabilityMeasure μm := hμm.2.1
  refine ⟨hF.2.1, inferInstance, inferInstance, fun φ hφ hK ↦ ?_⟩
  have hgc : Continuous (gradient φ) := continuous_gradient_of_contDiff_one hφ
  have hgk : HasCompactSupport (gradient φ) := hasCompactSupport_gradient_of_hasCompactSupport hK
  have hlimL : Tendsto (fun k ↦ -(∫ᵛ x, gradient φ x ∂[innerSL ℝ; Fk k])) atTop
      (𝓝 (-(∫ᵛ x, gradient φ x ∂[innerSL ℝ; F]))) :=
    (hF.2.2 (gradient φ) hgc hgk).neg
  have hlimR : Tendsto (fun k ↦ ∫ x, φ x ∂μpk k - ∫ x, φ x ∂μmk k) atTop
      (𝓝 (∫ x, φ x ∂μp - ∫ x, φ x ∂μm)) :=
    (hμp.2.2 φ hφ.continuous hK).sub (hμm.2.2 φ hφ.continuous hK)
  have heq : (fun k ↦ -(∫ᵛ x, gradient φ x ∂[innerSL ℝ; Fk k])) =
      fun k ↦ ∫ x, φ x ∂μpk k - ∫ x, φ x ∂μmk k := by
    funext k
    exact (hstep k).2.2.integral_gradient_eq hφ hK
  rw [heq] at hlimL
  exact tendsto_nhds_unique hlimL hlimR

end BranchedTransport

/-! ### Section 5: Nontrivial Witnesses on $\mathbb{R}^2$ -/

section Witnesses

private lemma isCompact_segment_fin2 (a b : EuclideanSpace ℝ (Fin 2)) :
    IsCompact (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image (lipschitzWith_lineMap a b).continuous

/-- Nontrivial witness on $\mathbb{R}^2$: the directed unit segment from $(0, 0)$ to $(1, 0)$
is a nonzero mass flux between $\delta_{(0, 0)}$ and $\delta_{(1, 0)}$ with variation
$\mathcal{H}^1 \llcorner [(0, 0), (1, 0)]$, total variation $1$, and relaxed branched transport
cost at most $\mathrm{ENNReal.ofReal}(\tau(1))$. -/
theorem unitSegment_hasDistDiv_and_cost_le (τ : ℝ → ℝ) :
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let F := segmentVectorMeasure x y
    F ≠ 0 ∧
      HasDistDiv F (Measure.dirac x) (Measure.dirac y) ∧
      F.variation = μHE[1].restrict (segment ℝ x y) ∧
      F.variation univ = 1 ∧
      branchedTransportCost τ (Measure.dirac x) (Measure.dirac y) F ≤ ENNReal.ofReal (τ 1) := by
  intro x y F
  have hed : edist x y = 1 := by
    simp [x, y, eDist_eq_eNorm_sub, eNorm_eq_nnNorm, PiLp.nnNorm_single]
  have hvar_univ : F.variation univ = 1 := by
    rw [variation_segmentVectorMeasure_univ, hed]
  have hne : F ≠ 0 := by
    intro h0
    rw [h0, VectorMeasure.variation_zero] at hvar_univ
    simp at hvar_univ
  have hdiv : HasDistDiv F (Measure.dirac x) (Measure.dirac y) :=
    hasDistDiv_segmentVectorMeasure x y
  have hflux : polyhedralFlux [(1, x, y)] = F := by
    simp [polyhedralFlux_cons, polyhedralFlux_nil, F]
  have hcost : polyhedralBranchedCost τ [(1, x, y)] = ENNReal.ofReal (τ 1) := by
    simp [polyhedralBranchedCost_cons, polyhedralBranchedCost_nil, hed]
  have hle : branchedTransportCost τ (Measure.dirac x) (Measure.dirac y) F ≤
      ENNReal.ofReal (τ 1) := by
    rw [← hflux, ← hcost]
    refine branchedTransportCost_polyhedral_le τ ?_ (by simpa [hflux] using hdiv)
    intro e he
    simp only [List.mem_singleton] at he
    rw [he]
    exact zero_le_one
  exact ⟨hne, hdiv, variation_segmentVectorMeasure x y, hvar_univ, hle⟩

/-- Nontrivial zero-divergence witness on $\mathbb{R}^2$: the counterclockwise triangular loop
$(0, 0) \to (1, 0) \to (0, 1) \to (0, 0)$ defines a nonzero bounded-variation vector measure with
zero distributional divergence. -/
theorem exists_nonzero_zero_div_triangle_loop :
    ∃ F : VectorMeasure (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      F ≠ 0 ∧ HasDistDiv F 0 0 := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := 0
  let p₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let p₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let F₁ := segmentVectorMeasure p₀ p₁
  let F₂ := segmentVectorMeasure p₁ p₂
  let F₃ := segmentVectorMeasure p₂ p₀
  let F := F₁ + F₂ + F₃
  have hdiv12 : HasDistDiv (F₁ + F₂) (Measure.dirac p₀ + Measure.dirac p₁)
      (Measure.dirac p₁ + Measure.dirac p₂) :=
    (hasDistDiv_segmentVectorMeasure p₀ p₁).add (hasDistDiv_segmentVectorMeasure p₁ p₂)
  have hdiv123 : HasDistDiv F
      (Measure.dirac p₀ + Measure.dirac p₁ + Measure.dirac p₂)
      (Measure.dirac p₁ + Measure.dirac p₂ + Measure.dirac p₀) :=
    hdiv12.add (hasDistDiv_segmentVectorMeasure p₂ p₀)
  have hμeq : Measure.dirac p₀ + Measure.dirac p₁ + Measure.dirac p₂ =
      Measure.dirac p₁ + Measure.dirac p₂ + Measure.dirac p₀ := by
    rw [add_assoc, add_comm (Measure.dirac p₀)]
  have hdiv0 : HasDistDiv F 0 0 := (hμeq ▸ hdiv123).zero_of_eq
  -- Pair against the rotational vector field `φ (u, v) = (-v, u)`, whose circulation is `1`.
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ (-u 1) • p₁ + (u 0) • p₂
  have hφ_cont : Continuous φ :=
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.neg.smul continuous_const).add
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.smul continuous_const)
  have hlip₁ : LipschitzOnWith (nndist p₀ p₁)
      (AffineMap.lineMap p₀ p₁ : ℝ → EuclideanSpace ℝ (Fin 2)) (Icc (0 : ℝ) 1) :=
    (lipschitzWith_lineMap p₀ p₁).lipschitzOnWith
  have hlip₂ : LipschitzOnWith (nndist p₁ p₂)
      (AffineMap.lineMap p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin 2)) (Icc (0 : ℝ) 1) :=
    (lipschitzWith_lineMap p₁ p₂).lipschitzOnWith
  have hlip₃ : LipschitzOnWith (nndist p₂ p₀)
      (AffineMap.lineMap p₂ p₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (Icc (0 : ℝ) 1) :=
    (lipschitzWith_lineMap p₂ p₀).lipschitzOnWith
  have hi_seg (a b : EuclideanSpace ℝ (Fin 2)) :
      (segmentVectorMeasure a b).Integrable φ := by
    have hcomp : IsCompact (segment ℝ a b) := isCompact_segment_fin2 a b
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hφ_cont.continuousOn
    have hfin : IsFiniteMeasure (segmentVectorMeasure a b).variation := by
      have : VectorMeasure.HasBoundedVariation (segmentVectorMeasure a b) := by
        rw [segmentVectorMeasure_def]; infer_instance
      infer_instance
    refine Integrable.of_bound hφ_cont.aestronglyMeasurable C ?_
    rw [variation_segmentVectorMeasure, ae_restrict_iff' hcomp.isClosed.measurableSet]
    exact ae_of_all _ fun u hu ↦ hC u hu
  have hI₁ : ∫ᵛ u, φ u ∂[innerSL ℝ; F₁] = 0 := by
    rw [show F₁ = curveVectorMeasure (AffineMap.lineMap p₀ p₁) from rfl,
      integral_curveVectorMeasure hlip₁ hφ_cont]
    have h0 : ∀ t : ℝ, ⟪φ (AffineMap.lineMap p₀ p₁ t),
        deriv (AffineMap.lineMap p₀ p₁ : ℝ → EuclideanSpace ℝ (Fin 2)) t⟫_ℝ = 0 := by
      intro t
      rw [(AffineMap.hasDerivAt_lineMap (a := p₀) (b := p₁) (x := t)).deriv]
      simp [φ, p₀, p₁, p₂, AffineMap.lineMap_apply, EuclideanSpace.inner_single_right]
    simp_rw [h0, integral_zero]
  have hI₂ : ∫ᵛ u, φ u ∂[innerSL ℝ; F₂] = 1 := by
    rw [show F₂ = curveVectorMeasure (AffineMap.lineMap p₁ p₂) from rfl,
      integral_curveVectorMeasure hlip₂ hφ_cont]
    have h1 : ∀ t : ℝ, ⟪φ (AffineMap.lineMap p₁ p₂ t),
        deriv (AffineMap.lineMap p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin 2)) t⟫_ℝ = 1 := by
      intro t
      rw [(AffineMap.hasDerivAt_lineMap (a := p₁) (b := p₂) (x := t)).deriv]
      simp [φ, p₁, p₂, AffineMap.lineMap_apply, inner_sub_right, inner_add_left,
        inner_smul_left, EuclideanSpace.inner_single_right]
    simp_rw [h1, setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, smul_eq_mul,
      mul_one]
  have hI₃ : ∫ᵛ u, φ u ∂[innerSL ℝ; F₃] = 0 := by
    rw [show F₃ = curveVectorMeasure (AffineMap.lineMap p₂ p₀) from rfl,
      integral_curveVectorMeasure hlip₃ hφ_cont]
    have h0 : ∀ t : ℝ, ⟪φ (AffineMap.lineMap p₂ p₀ t),
        deriv (AffineMap.lineMap p₂ p₀ : ℝ → EuclideanSpace ℝ (Fin 2)) t⟫_ℝ = 0 := by
      intro t
      rw [(AffineMap.hasDerivAt_lineMap (a := p₂) (b := p₀) (x := t)).deriv]
      simp [φ, p₀, p₁, p₂, AffineMap.lineMap_apply, inner_neg_right,
        inner_smul_left, EuclideanSpace.inner_single_right]
    simp_rw [h0, integral_zero]
  have hI : ∫ᵛ u, φ u ∂[innerSL ℝ; F] = 1 := by
    have h12 : (F₁ + F₂).Integrable φ := (hi_seg p₀ p₁).add_vectorMeasure (hi_seg p₁ p₂)
    rw [show F = (F₁ + F₂) + F₃ from rfl,
      VectorMeasure.integral_add_vectorMeasure h12 (hi_seg p₂ p₀),
      VectorMeasure.integral_add_vectorMeasure (hi_seg p₀ p₁) (hi_seg p₁ p₂), hI₁, hI₂, hI₃]
    ring
  have hne : F ≠ 0 := by
    intro h0
    rw [h0, VectorMeasure.integral_zero_vectorMeasure] at hI
    exact zero_ne_one hI
  exact ⟨F, hne, hdiv0⟩

/-- Separating witness on $\mathbb{R}^2$: the unit segment vector measure is not
$\mathcal{H}^1$-diffuse. -/
theorem not_isH1Diffuse_unitSegment :
    ¬ IsH1Diffuse (segmentVectorMeasure (0 : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
  intro hdiff
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let S : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ x y
  have hSm : MeasurableSet S := (isCompact_segment_fin2 x y).isClosed.measurableSet
  have hS1 : μHE[1] S = 1 := by
    have htot := variation_segmentVectorMeasure_univ x y
    rw [variation_segmentVectorMeasure, Measure.restrict_apply MeasurableSet.univ,
      univ_inter] at htot
    rw [htot]
    simp [x, y, eDist_eq_eNorm_sub, eNorm_eq_nnNorm, PiLp.nnNorm_single]
  have hvarS : (segmentVectorMeasure x y).variation S = 1 := by
    rw [variation_segmentVectorMeasure, Measure.restrict_apply hSm, inter_self, hS1]
  have h0 := hdiff S hSm (hS1.symm ▸ ENNReal.one_lt_top)
  rw [hvarS] at h0
  exact one_ne_zero h0

/-- Nontrivial $\mathcal{H}^1$-diffuse witness on $\mathbb{R}^2$: the constant unit vector field
integrated against $2$-dimensional Lebesgue measure on the closed unit ball is nonzero, has bounded
variation, and is $\mathcal{H}^1$-diffuse. -/
theorem exists_nonzero_isH1Diffuse_fin2 :
    ∃ F : VectorMeasure (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      F ≠ 0 ∧ VectorMeasure.HasBoundedVariation F ∧ IsH1Diffuse F := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let μB : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict B
  have hfin : IsFiniteMeasure μB :=
    ⟨by simp [μB, B, measure_closedBall_lt_top]⟩
  let F := μB.withDensityᵥ (fun _ ↦ e₀)
  have hint : Integrable (fun _ ↦ e₀) μB := integrable_const e₀
  have hvar : F.variation = μB := by
    rw [Measure.variation_withDensityᵥ hint]
    have he₀ : ‖e₀‖ₑ = 1 := by simp [e₀, eNorm_eq_nnNorm, PiLp.nnNorm_single]
    simp [he₀]
  have hne : F ≠ 0 := by
    intro h0
    have hpos : 0 < μB univ := by
      simp only [μB, B, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact (Metric.isOpen_ball.measure_pos volume
        (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
        (measure_mono Metric.ball_subset_closedBall)
    rw [← hvar, h0, VectorMeasure.variation_zero] at hpos
    simp at hpos
  have hdiff : IsH1Diffuse F := by
    intro A hA hH1
    rw [hvar, Measure.restrict_apply hA]
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))) A = 0 := by
      rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
      rcases Measure.euclideanHausdorffMeasure_zero_or_top
        (X := EuclideanSpace ℝ (Fin 2)) (d₁ := 1) (d₂ := 2) (by norm_num) A with h0 | htop
      · exact h0
      · exact absurd htop hH1.ne
    exact measure_mono_null inter_subset_left hvol
  exact ⟨F, hne, inferInstance, hdiff⟩

end Witnesses

end MeasureTheory
