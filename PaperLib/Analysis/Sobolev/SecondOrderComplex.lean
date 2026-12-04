module

public import PaperLib.Analysis.PDE.SchrodingerSobolev.Algebra
public import PaperLib.Analysis.PDE.SchrodingerSobolev.Propagator
public import PaperLib.Analysis.Sobolev.Rellich
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.WholeSpaceSchrodinger.H2Graph
import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complex Second-Order Whole-Space Sobolev Spaces on `H²(E, ℂ)`

This module develops second-order whole-space `H²` calculus on Mathlib's complex
Bessel-potential space `H^{2}(E, ℂ) = BesselPotentialSpace E ℂ 2 2` over any finite-dimensional
real inner product space `E` equipped with Lebesgue measure `volume`:

1. **Differential operators and Fourier-Plancherel identities on `H^{2}(E, ℂ)`**:
   the `L²` value map `sobolevH2Value`, directional first and second derivatives
   `sobolevH2Partial` and `sobolevH2SecondPartial`, and weak Laplacian `sobolevH2Laplacian`;
   their exact `L²` Fourier multipliers (`2π i ⟪ξ, v⟫`, `-4π² ‖ξ‖²`); the Frobenius-Hessian
   Plancherel identity `‖Δ u‖_{L²}² = ∑_{i,j} ‖∂_{b_i} ∂_{b_j} u‖_{L²}²`; the Gagliardo-type
   gradient interpolation `∑_i ‖∂_{b_i} u‖_{L²}² ≤ ‖Δ u‖_{L²} ‖u‖_{L²}`; positivity for nonzero
   `u` when `0 < dim E`; and amplitude-scaling counterexamples showing that homogeneity-deficient
   powers of `‖Δ u‖_{L²} ‖u‖_{L²}` cannot control `‖∇ u‖_{L²}²`.
2. **Real/imaginary `W^{2,2}` decomposition, complex Rellich inequality, and critical embedding**:
   splitting `u = reH2 u + i • imH2 u` into real and imaginary `TauCeti.Wkp volume ⊤ 2 2`
   components and lifting the Davies-Hinz multidimensional second-order Rellich inequality
   `∫ ‖u‖² / ‖x‖⁴ ≤ (16 / (n² (n - 4)²)) ‖Δ u‖_{L²}²` and the critical second-order Sobolev
   embedding `H^{2}(E, ℂ) ↪ L^{2n/(n-4)}(E, ℂ)` for `5 ≤ dim E`.
3. **Smooth constructor, radial subspace, and Gaussian non-vacuity**:
   constructing `H^{2}(E, ℂ)` elements from `C²` functions with `f, Δf ∈ L²(E, ℂ)`, defining
   the closed radial subspace `IsRadialH2`, and establishing non-vacuity via `gaussianH2ℂ`.

## Main declarations

* `PaperLib.Analysis.Sobolev.sobolevH2Value`, `PaperLib.Analysis.Sobolev.sobolevH2Partial`,
  `PaperLib.Analysis.Sobolev.sobolevH2SecondPartial`,
  `PaperLib.Analysis.Sobolev.sobolevH2Laplacian`
* `PaperLib.Analysis.Sobolev.fourier_sobolevH2Laplacian_ae_eq`,
  `PaperLib.Analysis.Sobolev.fourier_sobolevH2Partial_ae_eq`,
  `PaperLib.Analysis.Sobolev.fourier_sobolevH2SecondPartial_ae_eq`
* `PaperLib.Analysis.Sobolev.norm_sobolevH2Laplacian_sq_eq`,
  `PaperLib.Analysis.Sobolev.integral_hessian_sq_eq_laplacian_sq`,
  `PaperLib.Analysis.Sobolev.sum_norm_sobolevH2Partial_sq_le_laplacian_mul_value`,
  `PaperLib.Analysis.Sobolev.norm_sobolevH2Laplacian_pos_of_ne_zero`,
  `PaperLib.Analysis.Sobolev.sum_norm_sobolevH2Partial_sq_pos_of_ne_zero`,
  `PaperLib.Analysis.Sobolev.exists_pos_smul_lt_sum_norm_sobolevH2Partial_sq`
* `PaperLib.Analysis.Sobolev.reH2`, `PaperLib.Analysis.Sobolev.imH2`,
  `PaperLib.Analysis.Sobolev.reH2_add_I_smul_imH2`,
  `PaperLib.Analysis.Sobolev.exists_re_im_wkp_of_besselH2`
* `PaperLib.Analysis.Sobolev.integrable_norm_sq_div_norm_pow_four_of_h2`,
  `PaperLib.Analysis.Sobolev.integral_norm_sq_div_norm_pow_four_le_of_h2`,
  `PaperLib.Analysis.Sobolev.memLp_sobolevCritical_of_h2`,
  `PaperLib.Analysis.Sobolev.exists_const_eLpNorm_sobolevCritical_le_laplacian_of_h2`
* `PaperLib.Analysis.Sobolev.ofContDiffMemLpH2`, `PaperLib.Analysis.Sobolev.IsRadialH2`,
  `PaperLib.Analysis.Sobolev.isClosed_isRadialH2`, `PaperLib.Analysis.Sobolev.gaussianH2ℂ`,
  `PaperLib.Analysis.Sobolev.gaussianH2ℂ_ne_zero`,
  `PaperLib.Analysis.Sobolev.isRadialH2_gaussianH2ℂ`
-/

public section

noncomputable section

namespace PaperLib.Analysis.Sobolev

open Filter MeasureTheory Metric Module Set TopologicalSpace
open PaperLib.Analysis.PDE.SchrodingerSobolev
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform
  InnerProductSpace Laplacian LineDeriv NNReal Real RealInnerProductSpace SchwartzMap Topology

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The canonical continuous `ℂ`-linear embedding `H^{2}(E, ℂ) →L[ℂ] L²(E, ℂ)`. -/
def sobolevH2Value : H^{2}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2)

/-- Definitional formula for `sobolevH2Value`. -/
theorem sobolevH2Value_def :
    sobolevH2Value (E := E) = sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) := by
  rw [sobolevH2Value]

/-- Evaluation formula for `sobolevH2Value`. -/
theorem sobolevH2Value_apply (u : H^{2}(E, ℂ)) :
    sobolevH2Value u = sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u := by
  rw [sobolevH2Value_def]

/-- The tempered distribution represented by `sobolevH2Value u` is `u.toDistr`. -/
@[simp]
theorem toDistr_sobolevH2Value (u : H^{2}(E, ℂ)) :
    ((sobolevH2Value u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) = u.toDistr := by
  rw [sobolevH2Value_apply, toDistr_sobolevToLp2]

/-- The `L²` norm of `sobolevH2Value u` is bounded by `‖u‖`. -/
theorem norm_sobolevH2Value_le (u : H^{2}(E, ℂ)) : ‖sobolevH2Value u‖ ≤ ‖u‖ :=
  norm_sobolevToLp2_le _ u

/-- Injectivity of `sobolevH2Value`. -/
theorem sobolevH2Value_injective : Function.Injective (sobolevH2Value (E := E)) := by
  intro u v huv
  apply BesselPotentialSpace.ext
  rw [← toDistr_sobolevH2Value u, ← toDistr_sobolevH2Value v, huv]

/-- Equality in `H^{2}(E, ℂ)` from almost-everywhere equality of `sobolevH2Value`. -/
theorem eq_of_sobolevH2Value_ae_eq {u v : H^{2}(E, ℂ)}
    (h : (sobolevH2Value u : E → ℂ) =ᵐ[volume] sobolevH2Value v) : u = v :=
  sobolevH2Value_injective (Lp.ext h)

/-- First-order directional derivative `∂_v : H^{2}(E, ℂ) →L[ℂ] L²(E, ℂ)`. -/
def sobolevH2Partial (v : E) : H^{2}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) ∘L lineDerivH ℂ 2 v

/-- Definitional formula for `sobolevH2Partial`. -/
theorem sobolevH2Partial_def (v : E) :
    sobolevH2Partial (E := E) v =
      sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) ∘L lineDerivH ℂ 2 v := by
  rw [sobolevH2Partial]

/-- Evaluation formula for `sobolevH2Partial`. -/
theorem sobolevH2Partial_apply (v : E) (u : H^{2}(E, ℂ)) :
    sobolevH2Partial v u =
      sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 v u) := by
  rw [sobolevH2Partial_def, ContinuousLinearMap.comp_apply]

/-- The tempered distribution represented by `sobolevH2Partial v u` is `∂_{v} u.toDistr`. -/
@[simp]
theorem toDistr_sobolevH2Partial (v : E) (u : H^{2}(E, ℂ)) :
    ((sobolevH2Partial v u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) = ∂_{v} u.toDistr := by
  rw [sobolevH2Partial_apply, toDistr_sobolevToLp2, toDistr_lineDerivH]

/-- Second-order directional derivative `∂_v ∂_w : H^{2}(E, ℂ) →L[ℂ] L²(E, ℂ)`. -/
def sobolevH2SecondPartial (v w : E) : H^{2}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  ((BesselPotentialSpace.toLpₗᵢ E ℂ ((2 - 1) - 1) 2).toContinuousLinearEquiv :
      H^{(2 - 1) - 1}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E)) ∘L
    lineDerivH ℂ (2 - 1) v ∘L lineDerivH ℂ 2 w

/-- Definitional formula for `sobolevH2SecondPartial`. -/
theorem sobolevH2SecondPartial_def (v w : E) :
    sobolevH2SecondPartial (E := E) v w =
      ((BesselPotentialSpace.toLpₗᵢ E ℂ ((2 - 1) - 1) 2).toContinuousLinearEquiv :
          H^{(2 - 1) - 1}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E)) ∘L
        lineDerivH ℂ (2 - 1) v ∘L lineDerivH ℂ 2 w := by
  rw [sobolevH2SecondPartial]

/-- Evaluation formula for `sobolevH2SecondPartial`. -/
theorem sobolevH2SecondPartial_apply (v w : E) (u : H^{2}(E, ℂ)) :
    sobolevH2SecondPartial v w u =
      (lineDerivH ℂ (2 - 1) v (lineDerivH ℂ 2 w u)).toLp := by
  simp only [sobolevH2SecondPartial_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    BesselPotentialSpace.toLpₗᵢ_apply]

/-- The tempered distribution represented by `sobolevH2SecondPartial v w u` is
`∂_{v} (∂_{w} u.toDistr)`. -/
@[simp]
theorem toDistr_sobolevH2SecondPartial (v w : E) (u : H^{2}(E, ℂ)) :
    ((sobolevH2SecondPartial v w u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      ∂_{v} (∂_{w} u.toDistr) := by
  have hb0 :
      TemperedDistribution.besselPotential E ℂ ((2 : ℝ) - 1 - 1) =
        ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) := by
    rw [show ((2 : ℝ) - 1) - 1 = 0 by norm_num, TemperedDistribution.besselPotential_zero]
  rw [sobolevH2SecondPartial_apply,
    ← (lineDerivH ℂ (2 - 1) v (lineDerivH ℂ 2 w u)).bessel_toDistr_eq_toLp,
    hb0, ContinuousLinearMap.id_apply, toDistr_lineDerivH, toDistr_lineDerivH]

/-- The weak Laplacian `Δ : H^{2}(E, ℂ) →L[ℂ] L²(E, ℂ)`. -/
def sobolevH2Laplacian : H^{2}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  ((BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).toContinuousLinearEquiv :
      H^{0}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E)) ∘L
    laplacianH ℂ 0 ∘L BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) + 2 ≤ 2)

/-- Definitional formula for `sobolevH2Laplacian`. -/
theorem sobolevH2Laplacian_def :
    sobolevH2Laplacian (E := E) =
      ((BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).toContinuousLinearEquiv :
          H^{0}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E)) ∘L
        laplacianH ℂ 0 ∘L
          BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) := by
  rw [sobolevH2Laplacian]

/-- Evaluation formula for `sobolevH2Laplacian`. -/
theorem sobolevH2Laplacian_apply (u : H^{2}(E, ℂ)) :
    sobolevH2Laplacian u =
      (laplacianH ℂ 0
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) u)).toLp := by
  simp only [sobolevH2Laplacian_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    BesselPotentialSpace.toLpₗᵢ_apply]

/-- The tempered distribution represented by `sobolevH2Laplacian u` is `Δ u.toDistr`. -/
@[simp]
theorem toDistr_sobolevH2Laplacian (u : H^{2}(E, ℂ)) :
    ((sobolevH2Laplacian u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) = Δ u.toDistr := by
  rw [sobolevH2Laplacian_apply,
    ← (laplacianH ℂ 0
      (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) u)).bessel_toDistr_eq_toLp,
    TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply,
    toDistr_laplacianH, BesselPotentialSpace.toDistr_inclusion]

/-- Operator bound `‖sobolevH2Laplacian u‖ ≤ 4π² ‖u‖`. -/
theorem norm_sobolevH2Laplacian_le (u : H^{2}(E, ℂ)) :
    ‖sobolevH2Laplacian u‖ ≤ 4 * Real.pi ^ 2 * ‖u‖ := by
  rw [sobolevH2Laplacian_apply, BesselPotentialSpace.norm_toLp_eq]
  exact (norm_laplacianH_apply_le 0 _).trans
    (mul_le_mul_of_nonneg_left (BesselPotentialSpace.norm_inclusion_apply_le _ u)
      (by positivity))

end Operators

section FourierIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma locallyIntegrable_continuous_smul_lp {m : E → ℂ} (hm : Continuous m)
    (v : Lp ℂ 2 (volume : Measure E)) :
    LocallyIntegrable (fun ξ ↦ m ξ • (v : E → ℂ) ξ) volume := by
  intro x
  refine ⟨closedBall x 1, closedBall_mem_nhds x one_pos, ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hm.continuousOn
  have hsub : IntegrableOn (v : E → ℂ) (closedBall x 1) volume :=
    ((Lp.memLp v).locallyIntegrable one_le_two).integrableOn_isCompact (isCompact_closedBall x 1)
  refine (hsub.norm.const_mul C).mono'
    (hm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v)).restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC ξ hξ) (norm_nonneg _)

private lemma ae_eq_smul_of_toTemperedDistribution_eq {m : E → ℂ}
    (hm : m.HasTemperateGrowth) (w v : Lp ℂ 2 (volume : Measure E))
    (h : (w : 𝓢'(E, ℂ)) = TemperedDistribution.smulLeftCLM ℂ m (v : 𝓢'(E, ℂ))) :
    (w : E → ℂ) =ᵐ[volume] fun ξ ↦ m ξ • (v : E → ℂ) ξ := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq w
    (locallyIntegrable_continuous_smul_lp hm.1.continuous v) fun φ ↦ ?_
  rw [h, Lp.smulLeftCLM_toTemperedDistribution_apply hm v φ]

/-- Exact `L²` Fourier multiplier formula for `sobolevH2Laplacian u`:
`𝓕 (sobolevH2Laplacian u)(ξ) = -4π² ‖ξ‖² 𝓕 (sobolevH2Value u)(ξ)` almost everywhere. -/
theorem fourier_sobolevH2Laplacian_ae_eq (u : H^{2}(E, ℂ)) :
    (𝓕 (sobolevH2Laplacian u) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ (-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℂ) •
        (𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ := by
  have hdist : ((𝓕 (sobolevH2Laplacian u) : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ (fun ξ : E ↦ (-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℂ))
        ((𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq, toDistr_sobolevH2Laplacian,
      ← toDistr_sobolevH2Value u, TemperedDistribution.laplacian_eq_fourierMultiplierCLM]
    have hreal_smul (c : ℝ) (T : 𝓢'(E, ℂ)) : c • T = Complex.ofReal c • T := by
      ext φ; simp [Complex.real_smul]
    rw [hreal_smul, FourierTransform.fourier_smul,
      TemperedDistribution.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      Lp.fourier_toTemperedDistribution_eq]
    ext ψ
    have hg1 : (fun x : E ↦ Complex.ofReal (‖x‖ ^ 2)).HasTemperateGrowth := by fun_prop
    have hg2 : (fun x : E ↦ (-(4 * π ^ 2 * ‖x‖ ^ 2) : ℂ)).HasTemperateGrowth := by
      have : (fun x : E ↦ (-(4 * π ^ 2 * ‖x‖ ^ 2) : ℂ)) =
          fun x ↦ Complex.ofReal (-(4 * π ^ 2 * ‖x‖ ^ 2)) := by
        ext x; push_cast; ring
      rw [this]; fun_prop
    simp only [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply]
    rw [← map_smul]
    congr 1; ext ξ
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg1,
      SchwartzMap.smulLeftCLM_apply_apply hg2, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    congr 1; push_cast; ring
  have htg : (fun ξ : E ↦ (-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℂ)).HasTemperateGrowth := by
    have : (fun ξ : E ↦ (-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℂ)) =
        fun ξ ↦ Complex.ofReal (-(4 * π ^ 2 * ‖ξ‖ ^ 2)) := by
      ext ξ; push_cast; ring
    rw [this]; fun_prop
  exact ae_eq_smul_of_toTemperedDistribution_eq htg _ _ hdist

/-- Exact `L²` Fourier multiplier formula for `sobolevH2Partial v u`:
`𝓕 (sobolevH2Partial v u)(ξ) = 2π i ⟪ξ, v⟫ 𝓕 (sobolevH2Value u)(ξ)` almost everywhere. -/
theorem fourier_sobolevH2Partial_ae_eq (v : E) (u : H^{2}(E, ℂ)) :
    (𝓕 (sobolevH2Partial v u) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ ((2 * π * Complex.I) * (⟪ξ, v⟫_ℝ : ℂ)) •
        (𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ := by
  have htg_c : (fun x : E ↦ (⟪x, v⟫_ℝ : ℂ)).HasTemperateGrowth := by fun_prop
  have htg : (fun ξ : E ↦ (2 * π * Complex.I) * (⟪ξ, v⟫_ℝ : ℂ)).HasTemperateGrowth := by
    have heq : (fun ξ : E ↦ (2 * π * Complex.I) * (⟪ξ, v⟫_ℝ : ℂ)) =
        (2 * π * Complex.I) • fun ξ : E ↦ Complex.ofReal ⟪ξ, v⟫_ℝ := by
      ext ξ; rfl
    rw [heq]; fun_prop
  have hdist : ((𝓕 (sobolevH2Partial v u) : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ (fun ξ : E ↦ (2 * π * Complex.I) * (⟪ξ, v⟫_ℝ : ℂ))
        ((𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq, toDistr_sobolevH2Partial,
      ← toDistr_sobolevH2Value u, TemperedDistribution.fourier_lineDerivOp_eq,
      Lp.fourier_toTemperedDistribution_eq]
    ext ψ
    simp only [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply]
    rw [← map_smul]
    congr 1; ext ξ
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg_c,
      SchwartzMap.smulLeftCLM_apply_apply htg, smul_smul]
  exact ae_eq_smul_of_toTemperedDistribution_eq htg _ _ hdist

/-- Exact `L²` Fourier multiplier formula for `sobolevH2SecondPartial v w u`:
`𝓕 (sobolevH2SecondPartial v w u)(ξ) = (2π i)² ⟪ξ, v⟫ ⟪ξ, w⟫ 𝓕 (sobolevH2Value u)(ξ)`
almost everywhere. -/
theorem fourier_sobolevH2SecondPartial_ae_eq (v w : E) (u : H^{2}(E, ℂ)) :
    (𝓕 (sobolevH2SecondPartial v w u) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ ((2 * π * Complex.I) ^ 2 * ((⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ : ℝ) : ℂ)) •
        (𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ := by
  have htg_c : (fun x : E ↦ (⟪x, v⟫_ℝ : ℂ)).HasTemperateGrowth := by fun_prop
  have htg : (fun ξ : E ↦ (2 * π * Complex.I) * (⟪ξ, v⟫_ℝ : ℂ)).HasTemperateGrowth := by
    have heq : (fun ξ : E ↦ (2 * π * Complex.I) * (⟪ξ, v⟫_ℝ : ℂ)) =
        (2 * π * Complex.I) • fun ξ : E ↦ Complex.ofReal ⟪ξ, v⟫_ℝ := by
      ext ξ; rfl
    rw [heq]; fun_prop
  have hdist : ((𝓕 (sobolevH2SecondPartial v w u) : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ (fun ξ : E ↦ (2 * π * Complex.I) * (⟪ξ, v⟫_ℝ : ℂ))
        ((𝓕 (sobolevH2Partial w u) : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq, toDistr_sobolevH2SecondPartial,
      ← toDistr_sobolevH2Partial w u, TemperedDistribution.fourier_lineDerivOp_eq,
      Lp.fourier_toTemperedDistribution_eq]
    ext ψ
    simp only [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply]
    rw [← map_smul]
    congr 1; ext ξ
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg_c,
      SchwartzMap.smulLeftCLM_apply_apply htg, smul_smul]
  have hstep := ae_eq_smul_of_toTemperedDistribution_eq htg _ _ hdist
  filter_upwards [hstep, fourier_sobolevH2Partial_ae_eq w u] with ξ h1 h2
  rw [h1, h2, smul_smul]
  congr 1; push_cast; ring

/-- Symmetry of mixed second-order directional derivatives on `H^{2}(E, ℂ)`. -/
theorem sobolevH2SecondPartial_comm (v w : E) (u : H^{2}(E, ℂ)) :
    sobolevH2SecondPartial v w u = sobolevH2SecondPartial w v u := by
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  refine Lp.ext ?_
  filter_upwards [fourier_sobolevH2SecondPartial_ae_eq v w u,
    fourier_sobolevH2SecondPartial_ae_eq w v u] with ξ h1 h2
  change (𝓕 (sobolevH2SecondPartial v w u) : Lp ℂ 2 (volume : Measure E)) ξ =
    (𝓕 (sobolevH2SecondPartial w v u) : Lp ℂ 2 (volume : Measure E)) ξ
  rw [h1, h2, mul_comm ⟪ξ, v⟫_ℝ ⟪ξ, w⟫_ℝ]

end FourierIdentities

section PlancherelAndScaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma norm_sq_lp_eq_integral_fourier (f : Lp ℂ 2 (volume : Measure E)) :
    ‖f‖ ^ 2 = ∫ ξ : E, ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
  rw [← Lp.norm_fourier_eq f, ← Lp.integral_norm_sq_eq_norm_sq]

private lemma integrable_norm_sq_lp (f : Lp ℂ 2 (volume : Measure E)) :
    Integrable (fun x : E ↦ ‖(f : E → ℂ) x‖ ^ 2) volume :=
  (Lp.memLp f).integrable_norm_pow two_ne_zero

/-- **Plancherel Hessian-Laplacian identity on `H^{2}(E, ℂ)`**: for any orthonormal basis `b`
of `E`, `‖Δ u‖_{L²}² = ∑ i, ∑ j, ‖∂_{b_i} ∂_{b_j} u‖_{L²}²`. -/
theorem norm_sobolevH2Laplacian_sq_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (u : H^{2}(E, ℂ)) :
    ‖sobolevH2Laplacian u‖ ^ 2 =
      ∑ i : ι, ∑ j : ι, ‖sobolevH2SecondPartial (b i) (b j) u‖ ^ 2 := by
  rw [norm_sq_lp_eq_integral_fourier]
  simp_rw [norm_sq_lp_eq_integral_fourier (sobolevH2SecondPartial (b _) (b _) u)]
  have hint (i j : ι) :
      Integrable (fun ξ : E ↦ ‖(𝓕 (sobolevH2SecondPartial (b i) (b j) u) :
        Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) volume :=
    integrable_norm_sq_lp _
  have hsum_int :
      ∑ i : ι, ∑ j : ι,
        ∫ ξ : E, ‖(𝓕 (sobolevH2SecondPartial (b i) (b j) u) :
          Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 =
        ∫ ξ : E, ∑ i : ι, ∑ j : ι,
          ‖(𝓕 (sobolevH2SecondPartial (b i) (b j) u) :
            Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    simp_rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint _ j)]
    rw [← integral_finsetSum Finset.univ
      (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j)]
  rw [hsum_int]
  refine integral_congr_ae ?_
  filter_upwards [fourier_sobolevH2Laplacian_ae_eq u,
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      fourier_sobolevH2SecondPartial_ae_eq (b i) (b j) u] with ξ hΔ h2
  rw [hΔ]
  simp_rw [h2]
  have hsum_sq : ∑ i : ι, ⟪ξ, b i⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
    simpa only [real_inner_comm ξ] using b.sum_sq_inner_right ξ
  have hL :
      ‖(-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℂ) •
          (𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 =
        16 * π ^ 4 * ‖ξ‖ ^ 4 *
          ‖(𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    rw [norm_smul, mul_pow, norm_neg]
    have h4 : ‖(4 * π ^ 2 * ‖ξ‖ ^ 2 : ℂ)‖ = 4 * π ^ 2 * ‖ξ‖ ^ 2 := by
      norm_cast; exact abs_of_nonneg (by positivity)
    rw [h4]; ring
  have hR (i j : ι) :
      ‖((2 * π * Complex.I) ^ 2 * ((⟪ξ, b i⟫_ℝ * ⟪ξ, b j⟫_ℝ : ℝ) : ℂ)) •
          (𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 =
        16 * π ^ 4 * (⟪ξ, b i⟫_ℝ ^ 2 * ⟪ξ, b j⟫_ℝ ^ 2) *
          ‖(𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    simp only [norm_smul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp_rw [hR, ← Finset.sum_mul, ← Finset.mul_sum, hsum_sq]
  rw [← Finset.sum_mul, hsum_sq, hL]
  ring

/-- Integral form of the Plancherel Hessian-Laplacian identity:
`∫ x, ∑ i, ∑ j, ‖sobolevH2SecondPartial (b i) (b j) u x‖ ^ 2 = ∫ x, ‖sobolevH2Laplacian u x‖ ^ 2`.
-/
theorem integral_hessian_sq_eq_laplacian_sq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (u : H^{2}(E, ℂ)) :
    (∫ x : E, ∑ i : ι, ∑ j : ι, ‖sobolevH2SecondPartial (b i) (b j) u x‖ ^ 2) =
      ∫ x : E, ‖sobolevH2Laplacian u x‖ ^ 2 := by
  have hint (i j : ι) :
      Integrable (fun x : E ↦ ‖sobolevH2SecondPartial (b i) (b j) u x‖ ^ 2) volume :=
    integrable_norm_sq_lp _
  rw [integral_finsetSum Finset.univ
    (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j)]
  simp_rw [integral_finsetSum Finset.univ (fun j _ ↦ hint _ j),
    Lp.integral_norm_sq_eq_norm_sq]
  exact (norm_sobolevH2Laplacian_sq_eq b u).symm

/-- Exact Plancherel identity relating the `L²` gradient energy to `-Re ⟪Δu, u⟫_{L²}`. -/
theorem sum_norm_sobolevH2Partial_sq_eq_neg_re_inner {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (u : H^{2}(E, ℂ)) :
    ∑ i : ι, ‖sobolevH2Partial (b i) u‖ ^ 2 =
      -(⟪sobolevH2Laplacian u, sobolevH2Value u⟫_ℂ).re := by
  simp_rw [norm_sq_lp_eq_integral_fourier (sobolevH2Partial (b _) u)]
  have hint (i : ι) :
      Integrable (fun ξ : E ↦ ‖(𝓕 (sobolevH2Partial (b i) u) :
        Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) volume :=
    integrable_norm_sq_lp _
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint i,
    ← Lp.inner_fourier_eq (sobolevH2Laplacian u) (sobolevH2Value u),
    L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _), ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [fourier_sobolevH2Laplacian_ae_eq u,
    ae_all_iff.2 fun i ↦ fourier_sobolevH2Partial_ae_eq (b i) u] with ξ hΔ h1
  rw [hΔ]
  simp_rw [h1]
  have hsum_sq : ∑ i : ι, ⟪ξ, b i⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
    simpa only [real_inner_comm ξ] using b.sum_sq_inner_right ξ
  have ht1 (i : ι) :
      ‖((2 * π * Complex.I) * (⟪ξ, b i⟫_ℝ : ℂ)) •
          (𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 =
        4 * π ^ 2 * ⟪ξ, b i⟫_ℝ ^ 2 *
          ‖(𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    simp only [norm_smul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp_rw [ht1]
  have hL : ∑ x : ι, 4 * π ^ 2 * ⟪ξ, b x⟫_ℝ ^ 2 *
      ‖(𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 =
      4 * π ^ 2 * ‖ξ‖ ^ 2 * ‖(𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_sq]
  rw [hL]
  have hre :
      (Complex.reCLM
        (⟪(-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℂ) •
            (𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ,
          (𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ⟫_ℂ)) =
        -(4 * π ^ 2 * ‖ξ‖ ^ 2) *
          ‖(𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    rw [Complex.reCLM_apply, inner_smul_left, starRingEnd_apply,
      show star (-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℂ) = ((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) by
        push_cast; simp,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]; ring

/-- **Gagliardo-type `H²` gradient interpolation**: for any orthonormal basis `b` of `E` and any
`u : H^{2}(E, ℂ)`, `∑ i, ‖sobolevH2Partial (b i) u‖ ^ 2 ≤ ‖sobolevH2Laplacian u‖ *
‖sobolevH2Value u‖`. -/
theorem sum_norm_sobolevH2Partial_sq_le_laplacian_mul_value {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (u : H^{2}(E, ℂ)) :
    ∑ i : ι, ‖sobolevH2Partial (b i) u‖ ^ 2 ≤ ‖sobolevH2Laplacian u‖ * ‖sobolevH2Value u‖ := by
  rw [sum_norm_sobolevH2Partial_sq_eq_neg_re_inner b u]
  exact (neg_le_abs _).trans
    ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))

/-- If `0 < finrank ℝ E` and `u ≠ 0` in `H^{2}(E, ℂ)`, then `0 < ‖sobolevH2Laplacian u‖`. -/
theorem norm_sobolevH2Laplacian_pos_of_ne_zero (hdim : 0 < Module.finrank ℝ E)
    {u : H^{2}(E, ℂ)} (hu : u ≠ 0) :
    0 < ‖sobolevH2Laplacian u‖ := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  refine norm_pos_iff.mpr fun hzero ↦ hu ?_
  have hF0 : (𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) = 0 := by
    refine Lp.ext ?_
    have hnull : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 := by
      rw [ae_iff]; simp [measure_singleton]
    have hΔ0 : (𝓕 (sobolevH2Laplacian u) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] 0 := by
      have hF : (𝓕 (sobolevH2Laplacian u) : Lp ℂ 2 (volume : Measure E)) = 0 := by
        change (Lp.fourierTransformₗᵢ E ℂ) (sobolevH2Laplacian u) = 0
        rw [hzero, map_zero]
      rw [hF]
      exact Lp.coeFn_zero ℂ 2 volume
    filter_upwards [fourier_sobolevH2Laplacian_ae_eq u, hΔ0, hnull,
      Lp.coeFn_zero ℂ 2 volume] with ξ h1 h2 hξ h0
    rw [h1] at h2
    have hne : (-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℂ) ≠ 0 := by
      have hpos : 0 < 4 * π ^ 2 * ‖ξ‖ ^ 2 := by
        have := norm_pos_iff.mpr hξ; positivity
      exact_mod_cast (neg_lt_zero.mpr hpos).ne
    rw [h0, Pi.zero_apply]
    exact (smul_eq_zero.mp h2).resolve_left hne
  refine sobolevH2Value_injective ((Lp.fourierTransformₗᵢ E ℂ).injective ?_)
  rw [map_zero]
  exact hF0.trans (map_zero (Lp.fourierTransformₗᵢ E ℂ)).symm

/-- If `0 < finrank ℝ E` and `u ≠ 0` in `H^{2}(E, ℂ)`, then the `L²` gradient energy
`∑ i, ‖sobolevH2Partial (b i) u‖ ^ 2` is strictly positive. -/
theorem sum_norm_sobolevH2Partial_sq_pos_of_ne_zero (hdim : 0 < Module.finrank ℝ E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {u : H^{2}(E, ℂ)} (hu : u ≠ 0) :
    0 < ∑ i : ι, ‖sobolevH2Partial (b i) u‖ ^ 2 := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
  intro hzero
  have hint :
      Integrable (fun ξ : E ↦
        4 * π ^ 2 * ‖ξ‖ ^ 2 *
          ‖(𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) volume := by
    have hsum_int :
        Integrable (fun ξ : E ↦ ∑ i : ι, ‖(𝓕 (sobolevH2Partial (b i) u) :
          Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) volume :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_norm_sq_lp _
    refine hsum_int.congr ?_
    filter_upwards [ae_all_iff.2 fun i ↦ fourier_sobolevH2Partial_ae_eq (b i) u] with ξ hi
    have hsum_sq : ∑ i : ι, ⟪ξ, b i⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
      simpa only [real_inner_comm ξ] using b.sum_sq_inner_right ξ
    have ht1 (i : ι) :
        ‖((2 * π * Complex.I) * (⟪ξ, b i⟫_ℝ : ℂ)) •
            (𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 =
          4 * π ^ 2 * ⟪ξ, b i⟫_ℝ ^ 2 *
            ‖(𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
      simp only [norm_smul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_I, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    simp_rw [hi, ht1, ← Finset.sum_mul, ← Finset.mul_sum, hsum_sq]
  have hint_zero :
      ∫ ξ : E, 4 * π ^ 2 * ‖ξ‖ ^ 2 *
        ‖(𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 = 0 := by
    have hpart := hzero.symm
    simp_rw [norm_sq_lp_eq_integral_fourier (sobolevH2Partial (b _) u)] at hpart
    rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_norm_sq_lp _] at hpart
    refine Eq.trans ?_ hpart
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun i ↦ fourier_sobolevH2Partial_ae_eq (b i) u] with ξ hi
    have hsum_sq : ∑ i : ι, ⟪ξ, b i⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
      simpa only [real_inner_comm ξ] using b.sum_sq_inner_right ξ
    have ht1 (i : ι) :
        ‖((2 * π * Complex.I) * (⟪ξ, b i⟫_ℝ : ℂ)) •
            (𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 =
          4 * π ^ 2 * ⟪ξ, b i⟫_ℝ ^ 2 *
            ‖(𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
      simp only [norm_smul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_I, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    simp_rw [hi, ht1, ← Finset.sum_mul, ← Finset.mul_sum, hsum_sq]
  have hae_zero :
      (fun ξ : E ↦ 4 * π ^ 2 * ‖ξ‖ ^ 2 *
        ‖(𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ by positivity) hint).mp hint_zero
  have hnull : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton]
  have hF0 : (𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) = 0 := by
    refine Lp.ext ?_
    filter_upwards [hae_zero, hnull, Lp.coeFn_zero ℂ 2 volume] with ξ h1 hξ h0
    have hpos : 0 < 4 * π ^ 2 * ‖ξ‖ ^ 2 := by
      have := norm_pos_iff.mpr hξ; positivity
    have hsq0 : ‖(𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 = 0 := by
      have h1' : 4 * π ^ 2 * ‖ξ‖ ^ 2 *
          ‖(𝓕 (sobolevH2Value u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 = 0 := h1
      exact (mul_eq_zero.mp h1').resolve_left hpos.ne'
    rw [h0, Pi.zero_apply, norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)]
  refine hu (sobolevH2Value_injective ((Lp.fourierTransformₗᵢ E ℂ).injective ?_))
  rw [map_zero]
  exact hF0.trans (map_zero (Lp.fourierTransformₗᵢ E ℂ)).symm

/-- **Amplitude-scaling obstruction for homogeneity-deficient gradient bounds**: for any
`0 < finrank ℝ E`, any orthonormal basis `b`, any nonzero `u : H^{2}(E, ℂ)`, and any constant `C`,
positive rescaling `c • u` violates
`∑ i, ‖∂_{b_i} v‖_{L²}² ≤ C ‖Δ v‖_{L²}^{1/2} ‖v‖_{L²}^{1/2}`. -/
theorem exists_pos_smul_lt_sum_norm_sobolevH2Partial_sq (hdim : 0 < Module.finrank ℝ E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {u : H^{2}(E, ℂ)} (hu : u ≠ 0)
    (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      C * (‖sobolevH2Laplacian ((c : ℂ) • u)‖ ^ (1 / 2 : ℝ) *
          ‖sobolevH2Value ((c : ℂ) • u)‖ ^ (1 / 2 : ℝ)) <
        ∑ i : ι, ‖sobolevH2Partial (b i) ((c : ℂ) • u)‖ ^ 2 := by
  set G : ℝ := ∑ i : ι, ‖sobolevH2Partial (b i) u‖ ^ 2
  set R : ℝ := ‖sobolevH2Laplacian u‖ ^ (1 / 2 : ℝ) * ‖sobolevH2Value u‖ ^ (1 / 2 : ℝ)
  have hG : 0 < G := sum_norm_sobolevH2Partial_sq_pos_of_ne_zero hdim b hu
  have hR : 0 ≤ R := by positivity
  refine ⟨(|C| * R + 1) / G + 1, by positivity, ?_⟩
  set c : ℝ := (|C| * R + 1) / G + 1
  have hc : 0 < c := by positivity
  have hLHS :
      ∑ i : ι, ‖sobolevH2Partial (b i) ((c : ℂ) • u)‖ ^ 2 = c ^ 2 * G := by
    have ht (i : ι) : ‖sobolevH2Partial (b i) ((c : ℂ) • u)‖ ^ 2 =
        c ^ 2 * ‖sobolevH2Partial (b i) u‖ ^ 2 := by
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_pow]
    simp_rw [ht, ← Finset.mul_sum]
    rfl
  have hRHS :
      ‖sobolevH2Laplacian ((c : ℂ) • u)‖ ^ (1 / 2 : ℝ) *
          ‖sobolevH2Value ((c : ℂ) • u)‖ ^ (1 / 2 : ℝ) =
        c * R := by
    rw [map_smul, map_smul, norm_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hc.le, Real.mul_rpow hc.le (norm_nonneg _),
      Real.mul_rpow hc.le (norm_nonneg _)]
    have hhalf : c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) = c := by
      rw [← Real.rpow_add hc]; norm_num
    calc (c ^ (1 / 2 : ℝ) * ‖sobolevH2Laplacian u‖ ^ (1 / 2 : ℝ)) *
          (c ^ (1 / 2 : ℝ) * ‖sobolevH2Value u‖ ^ (1 / 2 : ℝ))
        = (c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ)) * R := by dsimp [R]; ring
      _ = c * R := by rw [hhalf]
  rw [hLHS, hRHS]
  have hcG : |C| * R < c * G := by
    have h1 : |C| * R + 1 ≤ c * G := by
      calc |C| * R + 1 = ((|C| * R + 1) / G) * G := by field_simp [hG.ne']
        _ ≤ (((|C| * R + 1) / G) + 1) * G := by gcongr; linarith
        _ = c * G := rfl
    linarith
  have hCR : C * (c * R) ≤ c * (|C| * R) := by
    calc C * (c * R) = c * (C * R) := by ring
      _ ≤ c * (|C| * R) := by gcongr; exact le_abs_self C
  nlinarith

end PlancherelAndScaling

section RealImaginaryWkp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Real part projection on `H^{2}(E, ℂ)`, defined by `(1/2)(u + conj u)`. -/
def reH2 (u : H^{2}(E, ℂ)) : H^{2}(E, ℂ) :=
  (2⁻¹ : ℂ) • (u + sobolevConj 2 u)

/-- Definitional formula for `reH2`. -/
theorem reH2_def (u : H^{2}(E, ℂ)) :
    reH2 u = (2⁻¹ : ℂ) • (u + sobolevConj 2 u) := by
  rw [reH2]

/-- Imaginary part projection on `H^{2}(E, ℂ)`, defined by `(-i/2)(u - conj u)`. -/
def imH2 (u : H^{2}(E, ℂ)) : H^{2}(E, ℂ) :=
  (-Complex.I / 2) • (u - sobolevConj 2 u)

/-- Definitional formula for `imH2`. -/
theorem imH2_def (u : H^{2}(E, ℂ)) :
    imH2 u = (-Complex.I / 2) • (u - sobolevConj 2 u) := by
  rw [imH2]

/-- Decomposition `reH2 u + i • imH2 u = u`. -/
@[simp]
theorem reH2_add_I_smul_imH2 (u : H^{2}(E, ℂ)) :
    reH2 u + Complex.I • imH2 u = u := by
  rw [reH2_def, imH2_def, smul_smul,
    show Complex.I * (-Complex.I / 2) = (2⁻¹ : ℂ) by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg, one_div],
    ← smul_add, add_add_sub_cancel, ← two_smul ℂ u, smul_smul, inv_mul_cancel₀ two_ne_zero,
    one_smul]

/-- Pointwise a.e. formula for `sobolevH2Value (reH2 u)`. -/
theorem sobolevH2Value_reH2_ae (u : H^{2}(E, ℂ)) :
    (sobolevH2Value (reH2 u) : E → ℂ) =ᵐ[volume] fun x ↦ ((sobolevH2Value u x).re : ℂ) := by
  rw [reH2_def, map_smul, map_add]
  filter_upwards [Lp.coeFn_smul (2⁻¹ : ℂ)
      (sobolevH2Value u + sobolevH2Value (sobolevConj 2 u)),
    Lp.coeFn_add (sobolevH2Value u) (sobolevH2Value (sobolevConj 2 u)),
    sobolevToLp2_sobolevConj (E := E) (by norm_num : (0 : ℝ) ≤ 2) u] with x hsm hadd hconj
  rw [← sobolevH2Value_apply, ← sobolevH2Value_apply] at hconj
  rw [hsm, Pi.smul_apply, hadd, Pi.add_apply, hconj, smul_eq_mul]
  change 2⁻¹ * (sobolevH2Value u x + starRingEnd ℂ (sobolevH2Value u x)) =
    ((sobolevH2Value u x).re : ℂ)
  rw [Complex.add_conj]
  push_cast; ring

/-- Pointwise a.e. formula for `sobolevH2Value (imH2 u)`. -/
theorem sobolevH2Value_imH2_ae (u : H^{2}(E, ℂ)) :
    (sobolevH2Value (imH2 u) : E → ℂ) =ᵐ[volume] fun x ↦ ((sobolevH2Value u x).im : ℂ) := by
  rw [imH2_def, map_smul, map_sub]
  filter_upwards [Lp.coeFn_smul (-Complex.I / 2)
      (sobolevH2Value u - sobolevH2Value (sobolevConj 2 u)),
    Lp.coeFn_sub (sobolevH2Value u) (sobolevH2Value (sobolevConj 2 u)),
    sobolevToLp2_sobolevConj (E := E) (by norm_num : (0 : ℝ) ≤ 2) u] with x hsm hsub hconj
  rw [← sobolevH2Value_apply, ← sobolevH2Value_apply] at hconj
  rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply, hconj, smul_eq_mul]
  change (-Complex.I / 2) * (sobolevH2Value u x - starRingEnd ℂ (sobolevH2Value u x)) =
    ((sobolevH2Value u x).im : ℂ)
  rw [Complex.sub_conj]
  push_cast
  calc (-Complex.I / 2) * (2 * ↑(sobolevH2Value u x).im * Complex.I)
      = -(Complex.I * Complex.I) * ↑(sobolevH2Value u x).im := by ring
    _ = ((sobolevH2Value u x).im : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul]

private lemma toComplexLp_value_eq_sobolevH2Value_of_ae {u : H^{2}(E, ℂ)}
    {f : Lp ℝ 2 (volume : Measure E)}
    (hf : (sobolevH2Value u : E → ℂ) =ᵐ[volume] fun x ↦ (f x : ℂ)) :
    ∃ w : TauCeti.Wkp (volume : Measure E) ⊤ 2 2,
      (TauCeti.Wkp.value 2 w : E → ℝ) =ᵐ[volume] f ∧
      (∀ᵐ x, (sobolevH2Value u x : ℂ) = (TauCeti.Wkp.value 2 w x : ℂ)) ∧
      (∀ᵐ x, (sobolevH2Laplacian u x : ℂ) = (TauCeti.Wkp.weakLaplacianCLM w x : ℂ)) := by
  have hLp : Complex.ofRealCLM.compLp f = sobolevH2Value u := by
    refine Lp.ext ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp f, hf] with x hx1 hx2
    rw [hx1, Complex.ofRealCLM_apply, hx2]
  have hmem : TemperedDistribution.MemSobolev ((2 : ℕ) : ℝ) 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f)) := by
    rw [hLp, ← Lp.toTemperedDistributionCLM_apply]
    change TemperedDistribution.MemSobolev (2 : ℝ) 2
      ((sobolevH2Value u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ))
    rw [toDistr_sobolevH2Value u]
    exact u.memSobolev_toDistr
  obtain ⟨w, hw⟩ := (Lp.memSobolev_natCast_iff_exists_wkp_value_eq
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top 2 f).mp hmem
  have hval_lp : TauCeti.toComplexLp (TauCeti.Wkp.value 2 w) = sobolevH2Value u := by
    refine Lp.ext ?_
    filter_upwards [TauCeti.coeFn_toComplexLp (TauCeti.Wkp.value 2 w), hw, hf] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  have hlap_lp : TauCeti.toComplexLp (TauCeti.Wkp.weakLaplacianCLM w) = sobolevH2Laplacian u := by
    apply (Lp.fourierTransformₗᵢ E ℂ).injective
    refine Lp.ext ?_
    have hF_val : 𝓕 (TauCeti.toComplexLp (TauCeti.Wkp.value 2 w)) = 𝓕 (sobolevH2Value u) :=
      congrArg 𝓕 hval_lp
    filter_upwards [TauCeti.Wkp.fourier_toComplexLp_weakLaplacianCLM_ae_eq w,
      fourier_sobolevH2Laplacian_ae_eq u] with ξ h1 h2
    change (𝓕 (TauCeti.toComplexLp (TauCeti.Wkp.weakLaplacianCLM w)) :
        Lp ℂ 2 (volume : Measure E)) ξ =
      (𝓕 (sobolevH2Laplacian u) : Lp ℂ 2 (volume : Measure E)) ξ
    rw [h1, h2, hF_val]
  refine ⟨w, hw, ?_, ?_⟩
  · filter_upwards [TauCeti.coeFn_toComplexLp (TauCeti.Wkp.value 2 w)] with x hx
    rw [← hval_lp, hx]
  · filter_upwards [TauCeti.coeFn_toComplexLp (TauCeti.Wkp.weakLaplacianCLM w)] with x hx
    rw [← hlap_lp, hx]

private lemma complex_sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- **Real/imaginary `W^{2,2}` decomposition of `H^{2}(E, ℂ)`**: every `u : H^{2}(E, ℂ)` splits
into real and imaginary weak-Sobolev elements `w_re, w_im : TauCeti.Wkp volume ⊤ 2 2` matching
`sobolevH2Value u` and `sobolevH2Laplacian u` almost everywhere, with
`‖Wkp.weakLaplacianCLM w_re‖² + ‖Wkp.weakLaplacianCLM w_im‖² = ‖sobolevH2Laplacian u‖²`. -/
theorem exists_re_im_wkp_of_besselH2 (u : H^{2}(E, ℂ)) :
    ∃ w_re w_im : TauCeti.Wkp (volume : Measure E) ⊤ 2 2,
      (∀ᵐ x, (sobolevH2Value u x).re = TauCeti.Wkp.value 2 w_re x) ∧
      (∀ᵐ x, (sobolevH2Value u x).im = TauCeti.Wkp.value 2 w_im x) ∧
      (∀ᵐ x, (sobolevH2Laplacian u x).re = TauCeti.Wkp.weakLaplacianCLM w_re x) ∧
      (∀ᵐ x, (sobolevH2Laplacian u x).im = TauCeti.Wkp.weakLaplacianCLM w_im x) ∧
      ‖TauCeti.Wkp.weakLaplacianCLM w_re‖ ^ 2 + ‖TauCeti.Wkp.weakLaplacianCLM w_im‖ ^ 2 =
        ‖sobolevH2Laplacian u‖ ^ 2 := by
  let f_re : Lp ℝ 2 (volume : Measure E) := Complex.reCLM.compLp (sobolevH2Value u)
  let f_im : Lp ℝ 2 (volume : Measure E) := Complex.imCLM.compLp (sobolevH2Value u)
  have hre_ae : (sobolevH2Value (reH2 u) : E → ℂ) =ᵐ[volume] fun x ↦ (f_re x : ℂ) := by
    filter_upwards [sobolevH2Value_reH2_ae u,
      Complex.reCLM.coeFn_compLp (sobolevH2Value u)] with x h1 h2
    rw [h1, h2, Complex.reCLM_apply]
  have him_ae : (sobolevH2Value (imH2 u) : E → ℂ) =ᵐ[volume] fun x ↦ (f_im x : ℂ) := by
    filter_upwards [sobolevH2Value_imH2_ae u,
      Complex.imCLM.coeFn_compLp (sobolevH2Value u)] with x h1 h2
    rw [h1, h2, Complex.imCLM_apply]
  obtain ⟨w_re, hvre, hre_val, hre_lap⟩ := toComplexLp_value_eq_sobolevH2Value_of_ae hre_ae
  obtain ⟨w_im, hvim, him_val, him_lap⟩ := toComplexLp_value_eq_sobolevH2Value_of_ae him_ae
  have hu_lap : sobolevH2Laplacian u =
      sobolevH2Laplacian (reH2 u) + Complex.I • sobolevH2Laplacian (imH2 u) := by
    conv_lhs => rw [← reH2_add_I_smul_imH2 u]
    rw [map_add, map_smul]
  have hu_val : sobolevH2Value u =
      sobolevH2Value (reH2 u) + Complex.I • sobolevH2Value (imH2 u) := by
    conv_lhs => rw [← reH2_add_I_smul_imH2 u]
    rw [map_add, map_smul]
  have hae_val_re : ∀ᵐ x, (sobolevH2Value u x).re = TauCeti.Wkp.value 2 w_re x := by
    filter_upwards [Lp.coeFn_add (sobolevH2Value (reH2 u))
        (Complex.I • sobolevH2Value (imH2 u)),
      Lp.coeFn_smul Complex.I (sobolevH2Value (imH2 u)), hre_val, him_val] with x hadd hsm h1 h2
    rw [hu_val, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, h1, h2]
    simp
  have hae_val_im : ∀ᵐ x, (sobolevH2Value u x).im = TauCeti.Wkp.value 2 w_im x := by
    filter_upwards [Lp.coeFn_add (sobolevH2Value (reH2 u))
        (Complex.I • sobolevH2Value (imH2 u)),
      Lp.coeFn_smul Complex.I (sobolevH2Value (imH2 u)), hre_val, him_val] with x hadd hsm h1 h2
    rw [hu_val, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, h1, h2]
    simp
  have hae_lap_re : ∀ᵐ x, (sobolevH2Laplacian u x).re = TauCeti.Wkp.weakLaplacianCLM w_re x := by
    filter_upwards [Lp.coeFn_add (sobolevH2Laplacian (reH2 u))
        (Complex.I • sobolevH2Laplacian (imH2 u)),
      Lp.coeFn_smul Complex.I (sobolevH2Laplacian (imH2 u)), hre_lap, him_lap] with
        x hadd hsm h1 h2
    rw [hu_lap, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, h1, h2]
    simp
  have hae_lap_im : ∀ᵐ x, (sobolevH2Laplacian u x).im = TauCeti.Wkp.weakLaplacianCLM w_im x := by
    filter_upwards [Lp.coeFn_add (sobolevH2Laplacian (reH2 u))
        (Complex.I • sobolevH2Laplacian (imH2 u)),
      Lp.coeFn_smul Complex.I (sobolevH2Laplacian (imH2 u)), hre_lap, him_lap] with
        x hadd hsm h1 h2
    rw [hu_lap, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, h1, h2]
    simp
  have hnorm_sq : ‖TauCeti.Wkp.weakLaplacianCLM w_re‖ ^ 2 +
      ‖TauCeti.Wkp.weakLaplacianCLM w_im‖ ^ 2 = ‖sobolevH2Laplacian u‖ ^ 2 := by
    rw [← TauCeti.norm_toComplexLp (TauCeti.Wkp.weakLaplacianCLM w_re),
      ← TauCeti.norm_toComplexLp (TauCeti.Wkp.weakLaplacianCLM w_im),
      ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
      ← Lp.integral_norm_sq_eq_norm_sq (sobolevH2Laplacian u),
      ← integral_add (integrable_norm_sq_lp _) (integrable_norm_sq_lp _)]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.coeFn_toComplexLp (TauCeti.Wkp.weakLaplacianCLM w_re),
      TauCeti.coeFn_toComplexLp (TauCeti.Wkp.weakLaplacianCLM w_im),
      hae_lap_re, hae_lap_im] with x h1 h2 hr hi
    rw [h1, h2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, ← hr, ← hi, ← complex_sq_norm_eq]
  exact ⟨w_re, w_im, hae_val_re, hae_val_im, hae_lap_re, hae_lap_im, hnorm_sq⟩

private lemma memLp_of_memLp_restrict_top {F : Type*} [NormedAddCommGroup F]
    {f : E → F} {q : ℝ≥0∞}
    (hf : MemLp f q ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    MemLp f q (volume : Measure E) := by
  rwa [Opens.coe_top, Measure.restrict_univ] at hf

private lemma aestronglyMeasurable_of_restrict_top {F : Type*} [TopologicalSpace F]
    {f : E → F}
    (hf : AEStronglyMeasurable f ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    AEStronglyMeasurable f (volume : Measure E) := by
  rwa [Opens.coe_top, Measure.restrict_univ] at hf

private lemma eLpNorm_restrict_top_eq {F : Type*} [NormedAddCommGroup F]
    (f : E → F) (q : ℝ≥0∞) :
    eLpNorm f q ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) =
      eLpNorm f q (volume : Measure E) := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-- **Integrability of the Rellich weighted square on `H^{2}(E, ℂ)` (`5 ≤ finrank ℝ E`)**. -/
theorem integrable_norm_sq_div_norm_pow_four_of_h2 (hn : 5 ≤ Module.finrank ℝ E)
    (u : H^{2}(E, ℂ)) :
    Integrable (fun x : E ↦ ‖sobolevH2Value u x‖ ^ 2 / ‖x‖ ^ 4) volume := by
  obtain ⟨w_re, w_im, hre, him, _, _, _⟩ := exists_re_im_wkp_of_besselH2 u
  have hint_sum : Integrable (fun x : E ↦
      (TauCeti.Wkp.value 2 w_re x) ^ 2 / ‖x‖ ^ 4 +
        (TauCeti.Wkp.value 2 w_im x) ^ 2 / ‖x‖ ^ 4) volume :=
    (TauCeti.Wkp.integrable_value_sq_div_norm_pow_four hn w_re).add
      (TauCeti.Wkp.integrable_value_sq_div_norm_pow_four hn w_im)
  refine hint_sum.congr ?_
  filter_upwards [hre, him] with x hr hi
  rw [← hr, ← hi, ← add_div, complex_sq_norm_eq]

/-- **Complex Davies-Hinz multidimensional second-order Rellich inequality (`5 ≤ finrank ℝ E`)**:
`∫ x, ‖u x‖² / ‖x‖⁴ ≤ (16 / (n² (n - 4)²)) * ‖Δ u‖_{L²}²`. -/
theorem integral_norm_sq_div_norm_pow_four_le_of_h2 (hn : 5 ≤ Module.finrank ℝ E)
    (u : H^{2}(E, ℂ)) :
    ∫ x : E, ‖sobolevH2Value u x‖ ^ 2 / ‖x‖ ^ 4 ≤
      (16 / ((Module.finrank ℝ E : ℝ) ^ 2 * ((Module.finrank ℝ E : ℝ) - 4) ^ 2)) *
        ‖sobolevH2Laplacian u‖ ^ 2 := by
  obtain ⟨w_re, w_im, hre, him, _, _, hnorm_sq⟩ := exists_re_im_wkp_of_besselH2 u
  have h1 := TauCeti.Wkp.integral_value_sq_div_norm_pow_four_le hn w_re
  have h2 := TauCeti.Wkp.integral_value_sq_div_norm_pow_four_le hn w_im
  have heq :
      ∫ x : E, ‖sobolevH2Value u x‖ ^ 2 / ‖x‖ ^ 4 =
        (∫ x : E, (TauCeti.Wkp.value 2 w_re x) ^ 2 / ‖x‖ ^ 4) +
          (∫ x : E, (TauCeti.Wkp.value 2 w_im x) ^ 2 / ‖x‖ ^ 4) := by
    rw [← integral_add (TauCeti.Wkp.integrable_value_sq_div_norm_pow_four hn w_re)
      (TauCeti.Wkp.integrable_value_sq_div_norm_pow_four hn w_im)]
    refine integral_congr_ae ?_
    filter_upwards [hre, him] with x hr hi
    rw [← hr, ← hi, ← add_div, complex_sq_norm_eq]
  have hlap_eq (w : TauCeti.Wkp (volume : Measure E) ⊤ 2 2) :
      ∫ x : E, (TauCeti.Wkp.weakLaplacianCLM w x) ^ 2 = ‖TauCeti.Wkp.weakLaplacianCLM w‖ ^ 2 := by
    rw [← TauCeti.norm_toComplexLp (TauCeti.Wkp.weakLaplacianCLM w),
      ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.coeFn_toComplexLp (TauCeti.Wkp.weakLaplacianCLM w)] with x hx
    rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [heq, ← hnorm_sq, mul_add, ← hlap_eq w_re, ← hlap_eq w_im]
  exact add_le_add h1 h2

/-- **Second-order critical whole-space Sobolev embedding (`5 ≤ finrank ℝ E`)**:
every `u : H^{2}(E, ℂ)` belongs to `L^{2n/(n-4)}(E, ℂ)`. -/
theorem memLp_sobolevCritical_of_h2 (hn : 5 ≤ Module.finrank ℝ E) (u : H^{2}(E, ℂ)) :
    MemLp (sobolevH2Value u)
      (ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4)))
      volume := by
  obtain ⟨w_re, w_im, hre, him, _, _, _⟩ := exists_re_im_wkp_of_besselH2 u
  have hmem_re : MemLp (fun x : E ↦ (TauCeti.Wkp.value 2 w_re x : ℂ))
      (ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4)))
      volume := by
    have h0 := memLp_of_memLp_restrict_top (TauCeti.Wkp.memLp_sobolevTwo_of_five_le hn w_re)
    exact (Complex.ofRealCLM.comp_memLp' h0).ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hmem_im : MemLp (fun x : E ↦ Complex.I * (TauCeti.Wkp.value 2 w_im x : ℂ))
      (ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4)))
      volume := by
    have h0 := memLp_of_memLp_restrict_top (TauCeti.Wkp.memLp_sobolevTwo_of_five_le hn w_im)
    exact ((Complex.ofRealCLM.comp_memLp' h0).const_smul Complex.I).ae_eq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine (hmem_re.add hmem_im).ae_eq ?_
  filter_upwards [hre, him] with x hr hi
  rw [Pi.add_apply, ← hr, ← hi, mul_comm Complex.I, Complex.re_add_im]

/-- **Quantitative second-order critical Sobolev inequality on `H^{2}(E, ℂ)`**
(`5 ≤ finrank ℝ E`): there exists `C > 0` depending only on `E` such that every
`u : H^{2}(E, ℂ)` satisfies
`eLpNorm (sobolevH2Value u) (2n/(n-4)) volume ≤ ENNReal.ofReal C * ‖sobolevH2Laplacian u‖ₑ`. -/
theorem exists_const_eLpNorm_sobolevCritical_le_laplacian_of_h2
    (hn : 5 ≤ Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H^{2}(E, ℂ),
      eLpNorm (sobolevH2Value u)
          (ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4)))
          volume ≤
        ENNReal.ofReal C * ‖sobolevH2Laplacian u‖ₑ := by
  obtain ⟨C₀, hC₀, hbound⟩ :=
    TauCeti.Wkp.exists_const_eLpNorm_le_enorm_weakLaplacianCLM (E := E) hn
  refine ⟨2 * C₀, by positivity, fun u ↦ ?_⟩
  obtain ⟨w_re, w_im, hre, him, _, _, hnorm_sq⟩ := exists_re_im_wkp_of_besselH2 u
  set q : ℝ≥0∞ :=
    ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4))
  have hq1 : 1 ≤ q := by
    have hn5 : (5 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
    have h1le : (1 : ℝ) ≤ 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    simpa only [q, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h1le
  have hre_enorm : ‖TauCeti.Wkp.weakLaplacianCLM w_re‖ₑ ≤ ‖sobolevH2Laplacian u‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
    nlinarith [sq_nonneg ‖TauCeti.Wkp.weakLaplacianCLM w_im‖]
  have him_enorm : ‖TauCeti.Wkp.weakLaplacianCLM w_im‖ₑ ≤ ‖sobolevH2Laplacian u‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
    nlinarith [sq_nonneg ‖TauCeti.Wkp.weakLaplacianCLM w_re‖]
  have hae_sum : (sobolevH2Value u : E → ℂ) =ᵐ[volume] fun x ↦
      (TauCeti.Wkp.value 2 w_re x : ℂ) + Complex.I * (TauCeti.Wkp.value 2 w_im x : ℂ) := by
    filter_upwards [hre, him] with x hr hi
    rw [← hr, ← hi, mul_comm Complex.I, Complex.re_add_im]
  have hmeas_re : AEStronglyMeasurable (fun x : E ↦ (TauCeti.Wkp.value 2 w_re x : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable (TauCeti.Wkp.value 2 w_re)))
  have hmeas_im : AEStronglyMeasurable
      (fun x : E ↦ Complex.I * (TauCeti.Wkp.value 2 w_im x : ℂ)) volume :=
    (continuous_const.mul Complex.continuous_ofReal).comp_aestronglyMeasurable
      (aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable (TauCeti.Wkp.value 2 w_im)))
  have hnorm_re : eLpNorm (fun x : E ↦ (TauCeti.Wkp.value 2 w_re x : ℂ)) q volume =
      eLpNorm (TauCeti.Wkp.value 2 w_re) q
        ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
    rw [eLpNorm_restrict_top_eq]
    refine eLpNorm_congr_norm_ae hmeas_re
      (aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp
  have hnorm_im : eLpNorm (fun x : E ↦ Complex.I * (TauCeti.Wkp.value 2 w_im x : ℂ)) q volume =
      eLpNorm (TauCeti.Wkp.value 2 w_im) q
        ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
    rw [eLpNorm_restrict_top_eq]
    refine eLpNorm_congr_norm_ae hmeas_im
      (aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp
  calc eLpNorm (sobolevH2Value u) q volume
      = eLpNorm (fun x : E ↦ (TauCeti.Wkp.value 2 w_re x : ℂ) +
          Complex.I * (TauCeti.Wkp.value 2 w_im x : ℂ)) q volume :=
        eLpNorm_congr_ae hae_sum
    _ ≤ eLpNorm (fun x : E ↦ (TauCeti.Wkp.value 2 w_re x : ℂ)) q volume +
          eLpNorm (fun x : E ↦ Complex.I * (TauCeti.Wkp.value 2 w_im x : ℂ)) q volume :=
        eLpNorm_add_le hq1
    _ = eLpNorm (TauCeti.Wkp.value 2 w_re) q
            ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) +
          eLpNorm (TauCeti.Wkp.value 2 w_im) q
            ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
        rw [hnorm_re, hnorm_im]
    _ ≤ ENNReal.ofReal C₀ * ‖TauCeti.Wkp.weakLaplacianCLM w_re‖ₑ +
          ENNReal.ofReal C₀ * ‖TauCeti.Wkp.weakLaplacianCLM w_im‖ₑ :=
        add_le_add (hbound w_re) (hbound w_im)
    _ ≤ ENNReal.ofReal C₀ * ‖sobolevH2Laplacian u‖ₑ +
          ENNReal.ofReal C₀ * ‖sobolevH2Laplacian u‖ₑ :=
        add_le_add (by gcongr) (by gcongr)
    _ = (ENNReal.ofReal C₀ + ENNReal.ofReal C₀) * ‖sobolevH2Laplacian u‖ₑ := by rw [add_mul]
    _ = ENNReal.ofReal (2 * C₀) * ‖sobolevH2Laplacian u‖ₑ := by
        rw [← ENNReal.ofReal_add hC₀.le hC₀.le, two_mul]

end RealImaginaryWkp

section SmoothRadialWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma exists_of_contDiff_memLp_complex {f : E → ℂ} (hf : ContDiff ℝ 2 f)
    (hfL2 : MemLp f 2 volume) (hΔL2 : MemLp (Δ f) 2 volume) :
    ∃ u : H^{2}(E, ℂ),
      (sobolevH2Value u : E → ℂ) =ᵐ[volume] f ∧
      (sobolevH2Laplacian u : E → ℂ) =ᵐ[volume] Δ f := by
  have hΔre_mem : MemLp (Δ (fun x ↦ (f x).re)) 2 volume :=
    (Complex.reCLM.comp_memLp' hΔL2).ae_eq
      (Filter.Eventually.of_forall fun x ↦
        ((hf.contDiffAt (x := x)).laplacian_CLM_comp_left (l := Complex.reCLM)).symm)
  have hΔim_mem : MemLp (Δ (fun x ↦ (f x).im)) 2 volume :=
    (Complex.imCLM.comp_memLp' hΔL2).ae_eq
      (Filter.Eventually.of_forall fun x ↦
        ((hf.contDiffAt (x := x)).laplacian_CLM_comp_left (l := Complex.imCLM)).symm)
  obtain ⟨g_re, hg_re_val, hg_re_lap⟩ := TauCeti.LaplacianH2Space.exists_of_contDiff_memLp
    (Complex.reCLM.contDiff.comp hf) (Complex.reCLM.comp_memLp' hfL2) hΔre_mem
  obtain ⟨g_im, hg_im_val, hg_im_lap⟩ := TauCeti.LaplacianH2Space.exists_of_contDiff_memLp
    (Complex.imCLM.contDiff.comp hf) (Complex.imCLM.comp_memLp' hfL2) hΔim_mem
  let u_re : H^{2}(E, ℂ) := TauCeti.LaplacianH2Space.toBesselH2CLM g_re
  let u_im : H^{2}(E, ℂ) := TauCeti.LaplacianH2Space.toBesselH2CLM g_im
  have hval_component (g : TauCeti.LaplacianH2Space E) :
      sobolevH2Value (TauCeti.LaplacianH2Space.toBesselH2CLM g) =
        TauCeti.toComplexLp (TauCeti.LaplacianH2Space.toL2CLM g) := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    rw [toDistr_sobolevH2Value, TauCeti.LaplacianH2Space.toDistr_toBesselH2CLM]
    rfl
  have hlap_component (g : TauCeti.LaplacianH2Space E) :
      sobolevH2Laplacian (TauCeti.LaplacianH2Space.toBesselH2CLM g) =
        TauCeti.toComplexLp (TauCeti.LaplacianH2Space.laplacianCLM g) := by
    apply (Lp.fourierTransformₗᵢ E ℂ).injective
    refine Lp.ext ?_
    have hval := hval_component g
    rw [TauCeti.LaplacianH2Space.toL2CLM_apply] at hval
    have hF : 𝓕 (TauCeti.toComplexLp (TauCeti.Wkp.value 2 g.toWkp)) =
        𝓕 (sobolevH2Value (TauCeti.LaplacianH2Space.toBesselH2CLM g)) :=
      congrArg 𝓕 hval.symm
    have hlap_eq :
        TauCeti.Wkp.laplacianL2 g.toWkp = TauCeti.Wkp.weakLaplacianCLM g.toWkp := by
      refine Lp.ext ?_
      have hae_eq : ae ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) =
          ae (volume : Measure E) := by
        rw [Opens.coe_top, Measure.restrict_univ]
      have h1 : (TauCeti.Wkp.laplacianL2 g.toWkp : E → ℝ) =ᵐ[(volume : Measure E).restrict
            ((⊤ : Opens E) : Set E)]
          fun x ↦ LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 g.toWkp x) := by
        rw [Filter.EventuallyEq, hae_eq]
        exact TauCeti.Wkp.laplacianL2_ae g.toWkp
      exact h1.trans (TauCeti.Wkp.weakLaplacianCLM_ae_eq_trace_iteratedGradient g.toWkp).symm
    filter_upwards [fourier_sobolevH2Laplacian_ae_eq (TauCeti.LaplacianH2Space.toBesselH2CLM g),
      TauCeti.Wkp.fourier_toComplexLp_weakLaplacianCLM_ae_eq g.toWkp] with ξ h1 h2
    rw [TauCeti.LaplacianH2Space.laplacianCLM_apply, hlap_eq]
    change (𝓕 (sobolevH2Laplacian (TauCeti.LaplacianH2Space.toBesselH2CLM g)) :
        Lp ℂ 2 (volume : Measure E)) ξ =
      (𝓕 (TauCeti.toComplexLp (TauCeti.Wkp.weakLaplacianCLM g.toWkp)) :
        Lp ℂ 2 (volume : Measure E)) ξ
    rw [h1, h2, hF]
  refine ⟨u_re + Complex.I • u_im, ?_, ?_⟩
  · rw [map_add, map_smul, hval_component g_re, hval_component g_im]
    filter_upwards [Lp.coeFn_add (TauCeti.toComplexLp (TauCeti.LaplacianH2Space.toL2CLM g_re))
        (Complex.I • TauCeti.toComplexLp (TauCeti.LaplacianH2Space.toL2CLM g_im)),
      Lp.coeFn_smul Complex.I (TauCeti.toComplexLp (TauCeti.LaplacianH2Space.toL2CLM g_im)),
      TauCeti.coeFn_toComplexLp (TauCeti.LaplacianH2Space.toL2CLM g_re),
      TauCeti.coeFn_toComplexLp (TauCeti.LaplacianH2Space.toL2CLM g_im),
      hg_re_val, hg_im_val] with x hadd hsm h1 h2 hr hi
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, h1, h2, hr, hi,
      Function.comp_apply, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      mul_comm Complex.I]
    exact Complex.re_add_im (f x)
  · rw [map_add, map_smul, hlap_component g_re, hlap_component g_im]
    filter_upwards
      [Lp.coeFn_add (TauCeti.toComplexLp (TauCeti.LaplacianH2Space.laplacianCLM g_re))
        (Complex.I • TauCeti.toComplexLp (TauCeti.LaplacianH2Space.laplacianCLM g_im)),
      Lp.coeFn_smul Complex.I (TauCeti.toComplexLp (TauCeti.LaplacianH2Space.laplacianCLM g_im)),
      TauCeti.coeFn_toComplexLp (TauCeti.LaplacianH2Space.laplacianCLM g_re),
      TauCeti.coeFn_toComplexLp (TauCeti.LaplacianH2Space.laplacianCLM g_im),
      hg_re_lap, hg_im_lap] with x hadd hsm h1 h2 hr hi
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, h1, h2, hr, hi,
      (hf.contDiffAt (x := x)).laplacian_CLM_comp_left (l := Complex.reCLM),
      (hf.contDiffAt (x := x)).laplacian_CLM_comp_left (l := Complex.imCLM),
      Function.comp_apply, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      mul_comm Complex.I]
    exact Complex.re_add_im (Δ f x)

/-- Smooth-function constructor into `H^{2}(E, ℂ)`: given `f : E → ℂ` with `ContDiff ℝ 2 f`,
`MemLp f 2 volume`, and `MemLp (Δ f) 2 volume`, produces the corresponding element of
`H^{2}(E, ℂ)`. -/
def ofContDiffMemLpH2 {f : E → ℂ} (hf : ContDiff ℝ 2 f) (hfL2 : MemLp f 2 volume)
    (hΔL2 : MemLp (Δ f) 2 volume) : H^{2}(E, ℂ) :=
  Classical.choose (exists_of_contDiff_memLp_complex hf hfL2 hΔL2)

/-- Almost everywhere, `sobolevH2Value (ofContDiffMemLpH2 hf hfL2 hΔL2)` agrees with `f`. -/
theorem sobolevH2Value_ofContDiffMemLpH2_ae {f : E → ℂ} (hf : ContDiff ℝ 2 f)
    (hfL2 : MemLp f 2 volume) (hΔL2 : MemLp (Δ f) 2 volume) :
    (sobolevH2Value (ofContDiffMemLpH2 hf hfL2 hΔL2) : E → ℂ) =ᵐ[volume] f :=
  (Classical.choose_spec (exists_of_contDiff_memLp_complex hf hfL2 hΔL2)).1

/-- Almost everywhere, `sobolevH2Laplacian (ofContDiffMemLpH2 hf hfL2 hΔL2)` agrees with `Δ f`. -/
theorem sobolevH2Laplacian_ofContDiffMemLpH2_ae {f : E → ℂ} (hf : ContDiff ℝ 2 f)
    (hfL2 : MemLp f 2 volume) (hΔL2 : MemLp (Δ f) 2 volume) :
    (sobolevH2Laplacian (ofContDiffMemLpH2 hf hfL2 hΔL2) : E → ℂ) =ᵐ[volume] Δ f :=
  (Classical.choose_spec (exists_of_contDiff_memLp_complex hf hfL2 hΔL2)).2

/-- Almost everywhere, `sobolevH2Partial v (ofContDiffMemLpH2 hf hfL2 hΔL2)` agrees with the
classical directional derivative `x ↦ fderiv ℝ f x v`. -/
theorem sobolevH2Partial_ofContDiffMemLpH2_ae (v : E) {f : E → ℂ} (hf : ContDiff ℝ 2 f)
    (hfL2 : MemLp f 2 volume) (hΔL2 : MemLp (Δ f) 2 volume) :
    (sobolevH2Partial v (ofContDiffMemLpH2 hf hfL2 hΔL2) : E → ℂ) =ᵐ[volume]
      fun x ↦ fderiv ℝ f x v := by
  let u := ofContDiffMemLpH2 hf hfL2 hΔL2
  have hweak_lp : TauCeti.HasWeakLineDerivOn volume ⊤ (sobolevH2Value u)
      (sobolevH2Partial v u) v :=
    TauCeti.hasWeakLineDerivOn_of_lineDerivOp_toTemperedDistribution_eq (by
      rw [toDistr_sobolevH2Value u, toDistr_sobolevH2Partial v u])
  have hweak_f : TauCeti.HasWeakLineDerivOn volume ⊤ f (sobolevH2Partial v u) v :=
    hweak_lp.congr_ae (by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        sobolevH2Value_ofContDiffMemLpH2_ae hf hfL2 hΔL2)
  have hdiff : ∀ x, DifferentiableAt ℝ f x :=
    fun x ↦ hf.differentiable (by norm_num) x
  have hcont : Continuous fun x ↦ fderiv ℝ f x v :=
    ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hint : LocallyIntegrableOn (fun x ↦ lineDeriv ℝ f x v) (⊤ : Opens E) volume := by
    simpa only [(hdiff _).lineDeriv_eq_fderiv] using
      hcont.locallyIntegrable.locallyIntegrableOn _
  have hae := hweak_f.ae_eq_lineDeriv hint fun x _ ↦ (hdiff x).lineDifferentiableAt
  simpa only [Opens.coe_top, Measure.restrict_univ, (hdiff _).lineDeriv_eq_fderiv] using hae

/-- Almost everywhere, `sobolevH2SecondPartial v w (ofContDiffMemLpH2 hf hfL2 hΔL2)` agrees
with the classical second directional derivative `x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v`. -/
theorem sobolevH2SecondPartial_ofContDiffMemLpH2_ae (v w : E) {f : E → ℂ} (hf : ContDiff ℝ 2 f)
    (hfL2 : MemLp f 2 volume) (hΔL2 : MemLp (Δ f) 2 volume) :
    (sobolevH2SecondPartial v w (ofContDiffMemLpH2 hf hfL2 hΔL2) : E → ℂ) =ᵐ[volume]
      fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v := by
  let u := ofContDiffMemLpH2 hf hfL2 hΔL2
  let g : E → ℂ := fun y ↦ fderiv ℝ f y w
  have hweak_lp : TauCeti.HasWeakLineDerivOn volume ⊤ (sobolevH2Partial w u)
      (sobolevH2SecondPartial v w u) v :=
    TauCeti.hasWeakLineDerivOn_of_lineDerivOp_toTemperedDistribution_eq (by
      rw [toDistr_sobolevH2Partial w u, toDistr_sobolevH2SecondPartial v w u])
  have hweak_g : TauCeti.HasWeakLineDerivOn volume ⊤ g (sobolevH2SecondPartial v w u) v :=
    hweak_lp.congr_ae (by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        sobolevH2Partial_ofContDiffMemLpH2_ae w hf hfL2 hΔL2)
  have hg_c1 : ContDiff ℝ 1 g := (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hdiff : ∀ x, DifferentiableAt ℝ g x := fun x ↦ hg_c1.differentiable one_ne_zero x
  have hcont : Continuous fun x ↦ fderiv ℝ g x v :=
    (hg_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint : LocallyIntegrableOn (fun x ↦ lineDeriv ℝ g x v) (⊤ : Opens E) volume := by
    simpa only [(hdiff _).lineDeriv_eq_fderiv] using
      hcont.locallyIntegrable.locallyIntegrableOn _
  have hae := hweak_g.ae_eq_lineDeriv hint fun x _ ↦ (hdiff x).lineDifferentiableAt
  simpa only [Opens.coe_top, Measure.restrict_univ, (hdiff _).lineDeriv_eq_fderiv] using hae

/-- Radiality predicate on `H^{2}(E, ℂ)`: invariance under all linear isometries
`Q : E ≃ₗᵢ[ℝ] E`. -/
def IsRadialH2 (u : H^{2}(E, ℂ)) : Prop :=
  ∀ Q : E ≃ₗᵢ[ℝ] E, (fun x ↦ sobolevH2Value u (Q x)) =ᵐ[volume] sobolevH2Value u

/-- Definitional unfolding of `IsRadialH2`. -/
theorem isRadialH2_def (u : H^{2}(E, ℂ)) :
    IsRadialH2 u ↔
      ∀ Q : E ≃ₗᵢ[ℝ] E, (fun x ↦ sobolevH2Value u (Q x)) =ᵐ[volume] sobolevH2Value u := by
  rw [IsRadialH2]

private lemma isRadialH2_iff_compMeasurePreserving (u : H^{2}(E, ℂ)) :
    IsRadialH2 u ↔
      ∀ Q : E ≃ₗᵢ[ℝ] E,
        Lp.compMeasurePreserving Q Q.measurePreserving (sobolevH2Value u) = sobolevH2Value u := by
  refine forall_congr' fun Q ↦ ⟨fun h ↦ Lp.ext ?_, fun h ↦ ?_⟩
  · exact (Lp.coeFn_compMeasurePreserving (sobolevH2Value u) Q.measurePreserving).trans h
  · exact (Lp.coeFn_compMeasurePreserving (sobolevH2Value u) Q.measurePreserving).symm.trans
      (by rw [h])

/-- `0 : H^{2}(E, ℂ)` is radial. -/
theorem isRadialH2_zero : IsRadialH2 (0 : H^{2}(E, ℂ)) := by
  rw [isRadialH2_iff_compMeasurePreserving]
  intro Q; simp

/-- Radiality is closed under addition. -/
theorem IsRadialH2.add {u v : H^{2}(E, ℂ)} (hu : IsRadialH2 u) (hv : IsRadialH2 v) :
    IsRadialH2 (u + v) := by
  rw [isRadialH2_iff_compMeasurePreserving] at hu hv ⊢
  intro Q; simp [hu Q, hv Q]

/-- Radiality is closed under negation. -/
theorem IsRadialH2.neg {u : H^{2}(E, ℂ)} (hu : IsRadialH2 u) : IsRadialH2 (-u) := by
  rw [isRadialH2_iff_compMeasurePreserving] at hu ⊢
  intro Q; simp [hu Q]

/-- Radiality is closed under subtraction. -/
theorem IsRadialH2.sub {u v : H^{2}(E, ℂ)} (hu : IsRadialH2 u) (hv : IsRadialH2 v) :
    IsRadialH2 (u - v) := by
  rw [isRadialH2_iff_compMeasurePreserving] at hu hv ⊢
  intro Q; simp [hu Q, hv Q]

/-- Radiality is closed under complex scalar multiplication. -/
theorem IsRadialH2.smul (c : ℂ) {u : H^{2}(E, ℂ)} (hu : IsRadialH2 u) : IsRadialH2 (c • u) := by
  rw [isRadialH2_iff_compMeasurePreserving] at hu ⊢
  intro Q
  rw [map_smul, show Lp.compMeasurePreserving Q Q.measurePreserving (c • sobolevH2Value u) =
      c • Lp.compMeasurePreserving Q Q.measurePreserving (sobolevH2Value u) from
    (Lp.compMeasurePreservingₗ ℂ Q Q.measurePreserving).map_smul c (sobolevH2Value u), hu Q]

/-- The radial subspace `{u : H^{2}(E, ℂ) | IsRadialH2 u}` is closed in `H^{2}(E, ℂ)`. -/
theorem isClosed_isRadialH2 : IsClosed {u : H^{2}(E, ℂ) | IsRadialH2 u} := by
  have heq : {u : H^{2}(E, ℂ) | IsRadialH2 u} =
      ⋂ Q : E ≃ₗᵢ[ℝ] E,
        {u : H^{2}(E, ℂ) |
          Lp.compMeasurePreserving Q Q.measurePreserving (sobolevH2Value u) =
            sobolevH2Value u} := by
    ext u; simp [isRadialH2_iff_compMeasurePreserving]
  rw [heq]
  refine isClosed_iInter fun Q ↦ isClosed_eq ?_ sobolevH2Value.continuous
  exact (Lp.isometry_compMeasurePreserving Q.measurePreserving).continuous.comp
    sobolevH2Value.continuous

/-- Any `H^{2}(E, ℂ)` element agreeing almost everywhere with a radial function is radial. -/
theorem isRadialH2_of_ae_radial {u : H^{2}(E, ℂ)} {f : E → ℂ}
    (hu : (sobolevH2Value u : E → ℂ) =ᵐ[volume] f) (hf : f.IsRadial) : IsRadialH2 u := by
  intro Q
  have hcomp : (fun x ↦ sobolevH2Value u (Q x)) =ᵐ[volume] fun x ↦ f (Q x) :=
    Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp hu
  have hrad : (fun x ↦ f (Q x)) =ᵐ[volume] f :=
    Filter.Eventually.of_forall fun x ↦
      congrFun ((Function.isRadial_iff_comp_linearIsometryEquiv f).mp hf Q) x
  exact hcomp.trans (hrad.trans hu.symm)

/-- Smooth radial `C²` functions with `f, Δf ∈ L²` produce radial elements of `H^{2}(E, ℂ)`. -/
theorem isRadialH2_ofContDiffMemLpH2 {f : E → ℂ} (hf : ContDiff ℝ 2 f) (hfL2 : MemLp f 2 volume)
    (hΔL2 : MemLp (Δ f) 2 volume) (hrad : f.IsRadial) :
    IsRadialH2 (ofContDiffMemLpH2 hf hfL2 hΔL2) :=
  isRadialH2_of_ae_radial (sobolevH2Value_ofContDiffMemLpH2_ae hf hfL2 hΔL2) hrad

/-- The complex Gaussian `x ↦ exp (-‖x‖²)` in `H^{2}(E, ℂ)`. -/
def gaussianH2ℂ : H^{2}(E, ℂ) :=
  SchwartzMap.toBesselPotentialSpaceCLM 2 2 (SchwartzMap.gaussian (V := E) (b := 1) (by simp))

/-- Almost everywhere, `sobolevH2Value gaussianH2ℂ` equals `x ↦ Complex.exp (-(‖x‖ : ℂ) ^ 2)`. -/
theorem sobolevH2Value_gaussianH2ℂ_ae :
    (sobolevH2Value (gaussianH2ℂ (E := E)) : E → ℂ) =ᵐ[volume]
      fun x ↦ Complex.exp (-(‖x‖ : ℂ) ^ 2) := by
  let g : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (b := 1) (by simp)
  have hLp : sobolevH2Value (gaussianH2ℂ (E := E)) = g.toLp 2 volume := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    rw [toDistr_sobolevH2Value, gaussianH2ℂ, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      Lp.toTemperedDistribution_toLp_eq]
  rw [hLp]
  filter_upwards [g.coeFn_toLp 2 volume] with x hx
  rw [hx]; dsimp [g]; simp [SchwartzMap.gaussian_apply]

/-- `gaussianH2ℂ` is radial. -/
theorem isRadialH2_gaussianH2ℂ : IsRadialH2 (gaussianH2ℂ (E := E)) :=
  isRadialH2_of_ae_radial sobolevH2Value_gaussianH2ℂ_ae
    (fun _ _ hxy ↦ by dsimp only at hxy; rw [hxy])

/-- `gaussianH2ℂ` is nonzero in `H^{2}(E, ℂ)`. -/
theorem gaussianH2ℂ_ne_zero : (gaussianH2ℂ (E := E)) ≠ 0 := by
  intro hzero
  have hval0 : (sobolevH2Value (gaussianH2ℂ (E := E)) : E → ℂ) =ᵐ[volume] 0 := by
    rw [hzero, map_zero]
    exact Lp.coeFn_zero ℂ 2 volume
  have hae : ∀ᵐ x ∂(volume : Measure E), Complex.exp (-(‖x‖ : ℂ) ^ 2) = 0 := by
    filter_upwards [sobolevH2Value_gaussianH2ℂ_ae, hval0] with x h1 h2
    exact h1.symm.trans h2
  have huniv : volume (Set.univ : Set E) = 0 := by
    rw [ae_iff] at hae
    have hset : {x : E | ¬Complex.exp (-(‖x‖ : ℂ) ^ 2) = 0} = Set.univ := by
      ext x; simp [Complex.exp_ne_zero]
    rwa [hset] at hae
  exact (isOpen_univ.measure_pos (volume : Measure E) Set.univ_nonempty).ne' huniv

/-- For `0 < finrank ℝ E`, `gaussianH2ℂ` has strictly positive Laplacian `L²` norm. -/
theorem norm_sobolevH2Laplacian_gaussianH2ℂ_pos (hdim : 0 < Module.finrank ℝ E) :
    0 < ‖sobolevH2Laplacian (gaussianH2ℂ (E := E))‖ :=
  norm_sobolevH2Laplacian_pos_of_ne_zero hdim gaussianH2ℂ_ne_zero

end SmoothRadialWitness

end PaperLib.Analysis.Sobolev
