module

public import PaperLib.Analysis.PDE.SchrodingerSobolev.Propagator
public import PaperLib.Analysis.PDE.SchrodingerSobolev.WeightedL2
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.PhaseGroup
import TauCeti.Analysis.Sobolev.BesselPotential.Algebra
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Fourier Multipliers, One-Dimensional `H^s` Derivatives, and Weighted `H²` Schwartz Density

This module develops Fourier multiplier formulas for Bessel-potential embeddings and directional
derivatives on finite-dimensional real inner product spaces, the one-dimensional `H^s` spatial
derivative `WeightedSobolev.derivH` with its Leibniz rules and `H¹` integration by parts, and
simultaneous Schwartz density in `H²(ℝ, ℂ) ∩ L²(|x|^{2r} dx)` (`r ≥ 0`):

1. **Fourier multiplier representations and order-`1` homogeneous Sobolev norms**:
   almost-everywhere Fourier formulas `fourier_sobolevToLp2_ae` and `fourier_toLp_lineDerivH_ae`
   on general finite-dimensional real inner product spaces `E`, together with the one-dimensional
   identifications `homSobolevNorm_one_schwartz_real` and `homSobolevNorm_one_eq_norm_lineDerivH`.
2. **One-dimensional spatial derivative `derivH`, Leibniz rules, and `H¹` integration by parts**:
   `WeightedSobolev.derivH` (`lineDerivH ℂ s (1 : ℝ)`), commutation with Sobolev
   inclusions, the free Schrödinger group `schrodingerPropagatorH`, and complex
   conjugation `sobolevConj`, compatibility of `sobolevToLp2` and `sobolevMul` with
   `SchwartzMap.toBesselPotentialSpaceCLM` on general `E`, the `L²` and `H^{s - 1}` Leibniz rules
   for `derivH` on `ℝ`, and skew-adjointness / integration by parts in `H¹(ℝ, ℂ)`.
3. **Simultaneous Schwartz density in `H²(ℝ, ℂ) ∩ L²(|x|^{2r} dx)` (`r ≥ 0`)**:
   `exists_schwartz_tendsto_h2_weighted` via smooth spatial cutoff and compactly supported
   approximate-identity convolution, together with the Gaussian non-vacuity witness
   `exists_nonvanishing_h2_weighted`.

## Main declarations

* `WeightedSobolev.fourier_sobolevToLp2_ae`, `WeightedSobolev.fourier_toLp_lineDerivH_ae`,
  `WeightedSobolev.fourier_lineDerivOp_one`,
  `WeightedSobolev.homSobolevNorm_one_schwartz_real`,
  `WeightedSobolev.homSobolevNorm_one_eq_norm_lineDerivH`.
* `WeightedSobolev.derivH`, `WeightedSobolev.derivH_def`, `WeightedSobolev.derivH_toDistr`,
  `WeightedSobolev.derivH_inclusion`, `WeightedSobolev.derivH_schrodingerPropagatorH`,
  `WeightedSobolev.derivH_sobolevConj`.
* `WeightedSobolev.sobolevToLp2_toBesselPotentialSpaceCLM`,
  `WeightedSobolev.derivH_toBesselPotentialSpaceCLM`,
  `WeightedSobolev.sobolevMul_toBesselPotentialSpaceCLM`,
  `WeightedSobolev.sobolevToLp2_derivH_sobolevMul`, `WeightedSobolev.derivH_sobolevMul`,
  `WeightedSobolev.inner_derivH_sobolevToLp2_eq_neg`,
  `WeightedSobolev.re_inner_derivH_self_eq_zero`.
* `WeightedSobolev.exists_schwartz_tendsto_h2_weighted`,
  `WeightedSobolev.exists_nonvanishing_h2_weighted`.
-/

public section

noncomputable section

namespace WeightedSobolev

open Filter MeasureTheory Metric Set TemperedDistribution TopologicalSpace
open PaperLib.Analysis.PDE.SchrodingerSobolev
open scoped BesselPotentialSpace Convolution ENNReal FourierTransform InnerProductSpace
  Laplacian LineDeriv NNReal Real SchwartzMap Topology

/-! ### Part 1: Fourier multiplier formulas and order-`1` homogeneous Sobolev norms -/

section FourierAndHomSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Fourier transform of `sobolevToLp2 hs u` for `u : H^{s}(E, ℂ)` (`0 ≤ s`). -/
theorem fourier_sobolevToLp2_ae {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E, ℂ)) :
    (𝓕 (sobolevToLp2 hs u) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
        (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ := by
  let w : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  have hloc : LocallyIntegrable (fun ξ : E ↦ w ξ • (𝓕 u.toLp : Lp ℂ 2 volume) ξ) volume :=
    ((Lp.memLp (𝓕 u.toLp)).locallyIntegrable one_le_two).continuous_smul hw.1.continuous
  have hae : (𝓕 (sobolevToLp2 hs u) : Lp ℂ 2 volume) =ᵐ[volume]
      fun ξ : E ↦ w ξ • (𝓕 u.toLp : Lp ℂ 2 volume) ξ := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 (sobolevToLp2 hs u)) hloc
      fun φ ↦ ?_
    have hdist : ((𝓕 (sobolevToLp2 hs u) : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) =
        TemperedDistribution.smulLeftCLM ℂ w ((𝓕 u.toLp : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) := by
      rw [← Lp.fourier_toTemperedDistribution_eq, toDistr_sobolevToLp2,
        ← u.besselPotential_neg_toLp_eq,
        TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
        Lp.fourier_toTemperedDistribution_eq]
    rw [hdist, Lp.smulLeftCLM_toTemperedDistribution_apply hw (𝓕 u.toLp) φ]
  filter_upwards [hae] with ξ hξ
  simpa only [w, smul_eq_mul] using hξ

/-- Fourier transform of `(lineDerivH ℂ s v u).toLp` for `u : H^{s}(E, ℂ)`. -/
theorem fourier_toLp_lineDerivH_ae (s : ℝ) (v : E) (u : H^{s}(E, ℂ)) :
    (𝓕 (lineDerivH ℂ s v u).toLp : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ ((2 * Real.pi * Complex.I) *
        (((⟪ξ, v⟫_ℝ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ)) *
        (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ := by
  let g : E → ℂ := fun ξ ↦ (2 * Real.pi * Complex.I) *
    (((⟪ξ, v⟫_ℝ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ)
  have hg : g.HasTemperateGrowth := by fun_prop
  have hloc : LocallyIntegrable (fun ξ : E ↦ g ξ • (𝓕 u.toLp : Lp ℂ 2 volume) ξ) volume :=
    ((Lp.memLp (𝓕 u.toLp)).locallyIntegrable one_le_two).continuous_smul hg.1.continuous
  have h0 : (fun x : E ↦ (((⟪x, v⟫_ℝ * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ))
      |>.HasTemperateGrowth := by fun_prop
  have hw : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hae : (𝓕 (lineDerivH ℂ s v u).toLp : Lp ℂ 2 volume) =ᵐ[volume]
      fun ξ : E ↦ g ξ • (𝓕 u.toLp : Lp ℂ 2 volume) ξ := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 (lineDerivH ℂ s v u).toLp) hloc
      fun φ ↦ ?_
    have hdist : ((𝓕 (lineDerivH ℂ s v u).toLp : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) =
        TemperedDistribution.smulLeftCLM ℂ g ((𝓕 u.toLp : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) := by
      rw [← Lp.fourier_toTemperedDistribution_eq,
        ← (lineDerivH ℂ s v u).bessel_toDistr_eq_toLp, toDistr_lineDerivH]
      have hcomp : besselPotential E ℂ (s - 1) (∂_{v} u.toDistr) =
          besselPotential E ℂ s (besselPotential E ℂ (-1) (∂_{v} u.toDistr)) := by
        rw [besselPotential_besselPotential_apply, show -1 + s = s - 1 by ring]
      have hcomm (T : 𝓢'(E, ℂ)) :
          TemperedDistribution.smulLeftCLM ℂ
              (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
              (TemperedDistribution.smulLeftCLM ℂ
                (fun x : E ↦ (((⟪x, v⟫_ℝ * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ)) T) =
            TemperedDistribution.smulLeftCLM ℂ
              (fun x : E ↦ (((⟪x, v⟫_ℝ * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ))
              (TemperedDistribution.smulLeftCLM ℂ
                (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) T) := by
        rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply h0 hw,
          TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hw h0, mul_comm]
      have hgsym : g = (2 * Real.pi * Complex.I) •
          fun x : E ↦ (((⟪x, v⟫_ℝ * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) := rfl
      rw [hcomp, besselPotential_neg_one_lineDerivOp_eq, ContinuousLinearMap.map_smul_of_tower,
        FourierTransform.fourier_smul, fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
        TemperedDistribution.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
        hcomm, ← TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
        u.bessel_toDistr_eq_toLp, Lp.fourier_toTemperedDistribution_eq, hgsym,
        TemperedDistribution.smulLeftCLM_smul h0, smul_apply]
    rw [hdist, Lp.smulLeftCLM_toTemperedDistribution_apply hg (𝓕 u.toLp) φ]
  filter_upwards [hae] with ξ hξ
  simpa only [g, smul_eq_mul] using hξ

/-- Pointwise Fourier transform of the 1D directional derivative of a Schwartz function. -/
theorem fourier_lineDerivOp_one (φ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (∂_{(1 : ℝ)} φ) ξ = (2 * Real.pi * Complex.I * ξ) * 𝓕 φ ξ := by
  rw [SchwartzMap.fourier_lineDerivOp_apply, smul_eq_mul]
  simp [RCLike.inner_apply]

/-- On 1D Schwartz functions, `MeasureTheory.Lp.homSobolevNorm 1 (φ.toLp 2) = ‖(∂_1 φ).toLp 2‖`. -/
theorem homSobolevNorm_one_schwartz_real (φ : 𝓢(ℝ, ℂ)) :
    MeasureTheory.Lp.homSobolevNorm 1 (φ.toLp 2) = ‖(∂_{(1 : ℝ)} φ).toLp 2‖ := by
  have hsq := SchwartzMap.homSobolevNorm_one_sq_eq_sum_norm_lineDerivOp_sq
    (OrthonormalBasis.singleton (Fin 1) ℝ) φ
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    OrthonormalBasis.singleton_apply] at hsq
  exact (sq_eq_sq₀ (MeasureTheory.Lp.homSobolevNorm_nonneg 1 _) (norm_nonneg _)).1 hsq

/-- Exact order-`1` homogeneous Sobolev norm via `lineDerivH` on `H^{1}(ℝ, ℂ)`. -/
theorem homSobolevNorm_one_eq_norm_lineDerivH (u : H^{1}(ℝ, ℂ)) :
    MeasureTheory.Lp.homSobolevNorm 1 (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u) =
      ‖(lineDerivH ℂ 1 (1 : ℝ) u).toLp‖ := by
  set u0 : Lp ℂ 2 (volume : Measure ℝ) := sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u
  rw [MeasureTheory.Lp.homSobolevNorm_def, ← Lp.norm_fourier_eq (lineDerivH ℂ 1 1 u).toLp,
    Lp.norm_def]
  congr 1
  have hm : AEStronglyMeasurable
      (fun ξ : ℝ ↦ (((2 * Real.pi * ‖ξ‖) ^ (1 : ℝ) : ℝ) : ℂ) •
        (𝓕 u0 : Lp ℂ 2 (volume : Measure ℝ)) ξ) volume :=
    (Complex.continuous_ofReal.measurable.comp
      ((continuous_const.mul continuous_norm).measurable.pow_const 1)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _)
  refine eLpNorm_congr_norm_ae hm (Lp.aestronglyMeasurable _) ?_
  filter_upwards [fourier_sobolevToLp2_ae (zero_le_one : (0 : ℝ) ≤ 1) u,
    fourier_toLp_lineDerivH_ae 1 (1 : ℝ) u] with ξ h0 h1
  have hwt_eq : (-(1 : ℝ)) / 2 = (-1 / 2 : ℝ) := by ring
  rw [h0, h1, smul_eq_mul, hwt_eq]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.inner_apply,
    starRingEnd_apply, star_trivial, one_mul, Real.rpow_one,
    abs_of_nonneg Real.pi_pos.le, abs_abs, Complex.norm_I,
    Complex.norm_ofNat, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  ring

end FourierAndHomSobolev

/-! ### Part 2: Schwartz compatibility, 1D derivative `derivH`, Leibniz rules, and `H¹` IBP -/

section DerivH

private lemma fourier_star_L2_real (f : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (star f) =
      star (Lp.compMeasurePreserving (fun ξ : ℝ ↦ -ξ)
        (Measure.measurePreserving_neg (volume : Measure ℝ)) (𝓕 f)) := by
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top)
    f ?_ fun φ ↦ ?_
  · exact isClosed_eq ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp continuous_star)
      (continuous_star.comp ((Lp.isometry_compMeasurePreserving hneg).continuous.comp
        (Lp.fourierTransformₗᵢ ℝ ℂ).continuous))
  · have hstar_f : star (φ.toLp 2 : Lp ℂ 2 (volume : Measure ℝ)) =
        (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)).toLp 2 := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_star (φ.toLp 2), φ.coeFn_toLp 2,
        (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)).coeFn_toLp 2] with x h1 h2 h3
      simp [h1, h2, h3, SchwartzMap.postcompCLM_apply]
    change 𝓕 (star (φ.toLp 2)) =
      star (Lp.compMeasurePreserving (fun ξ : ℝ ↦ -ξ) hneg (𝓕 (φ.toLp 2)))
    rw [hstar_f, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    filter_upwards [(𝓕 (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ))).coeFn_toLp 2,
      Lp.coeFn_star (Lp.compMeasurePreserving (fun ξ : ℝ ↦ -ξ) hneg ((𝓕 φ).toLp 2)),
      Lp.coeFn_compMeasurePreserving ((𝓕 φ).toLp 2) hneg,
      hneg.quasiMeasurePreserving.ae_eq_comp ((𝓕 φ).coeFn_toLp 2)] with ξ h1 h2 h3 h4
    have h4' : ((𝓕 φ).toLp 2 : ℝ → ℂ) (-ξ) = 𝓕 φ (-ξ) := h4
    rw [h1, h2, Pi.star_apply, h3, Function.comp_apply, h4']
    change 𝓕 (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℝ → ℂ) ξ =
      starRingEnd ℂ (𝓕 (φ : ℝ → ℂ) (-ξ))
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [SchwartzMap.postcompCLM_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, Circle.smul_def, smul_eq_mul, map_mul, ← Circle.coe_inv_eq_conj,
      ← AddChar.map_neg_eq_inv, inner_neg_right, neg_neg]

/-- The 1D distributional spatial derivative `∂_x : H^{s}(ℝ, ℂ) →L[ℂ] H^{s - 1}(ℝ, ℂ)`. -/
def derivH (s : ℝ) : H^{s}(ℝ, ℂ) →L[ℂ] H^{s - 1}(ℝ, ℂ) :=
  lineDerivH ℂ s (1 : ℝ)

/-- Definitional unfolding of `WeightedSobolev.derivH`. -/
theorem derivH_def (s : ℝ) : derivH s = lineDerivH ℂ s (1 : ℝ) := by rfl

/-- The tempered distribution underlying `derivH s u` is `∂_{(1 : ℝ)} u.toDistr`. -/
@[simp]
theorem derivH_toDistr (s : ℝ) (u : H^{s}(ℝ, ℂ)) :
    (derivH s u).toDistr = ∂_{(1 : ℝ)} u.toDistr :=
  toDistr_lineDerivH s (1 : ℝ) u

/-- `derivH` commutes with Sobolev inclusions `BesselPotentialSpace.inclusion`. -/
theorem derivH_inclusion {r s : ℝ} (h : r ≤ s) (u : H^{s}(ℝ, ℂ)) :
    derivH r (BesselPotentialSpace.inclusion h u) =
      BesselPotentialSpace.inclusion (by linarith : r - 1 ≤ s - 1) (derivH s u) := by
  apply BesselPotentialSpace.ext
  simp

/-- `derivH` commutes with the free Schrödinger group `schrodingerPropagatorH`. -/
theorem derivH_schrodingerPropagatorH (s t : ℝ) (u : H^{s}(ℝ, ℂ)) :
    derivH s (schrodingerPropagatorH ℂ s t u) =
      schrodingerPropagatorH ℂ (s - 1) t (derivH s u) := by
  apply BesselPotentialSpace.injective_toLp ℝ ℂ (s - 1) 2
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  have hF (g : Lp ℂ 2 (volume : Measure ℝ)) : (Lp.fourierTransformₗᵢ ℝ ℂ) g = 𝓕 g := rfl
  rw [hF, hF, derivH_def, toLp_schrodingerPropagatorH]
  apply Lp.ext
  filter_upwards [fourier_toLp_lineDerivH_ae s (1 : ℝ) (schrodingerPropagatorH ℂ s t u),
    TauCeti.coeFn_fourier_phasePropagator (E := ℝ) TauCeti.laplacianSymbol t u.toLp,
    TauCeti.coeFn_fourier_phasePropagator (E := ℝ) TauCeti.laplacianSymbol t
      (lineDerivH ℂ s (1 : ℝ) u).toLp,
    fourier_toLp_lineDerivH_ae s (1 : ℝ) u] with ξ h1 h2 h3 h4
  rw [toLp_schrodingerPropagatorH, TauCeti.schrodingerPropagator_def] at h1
  rw [h1, h2, TauCeti.schrodingerPropagator_def, h3, h4, smul_eq_mul, smul_eq_mul]
  ring

/-- `derivH` commutes with complex conjugation `sobolevConj`. -/
theorem derivH_sobolevConj (s : ℝ) (u : H^{s}(ℝ, ℂ)) :
    derivH s (sobolevConj s u) = sobolevConj (s - 1) (derivH s u) := by
  apply BesselPotentialSpace.injective_toLp ℝ ℂ (s - 1) 2
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  have hF (g : Lp ℂ 2 (volume : Measure ℝ)) : (Lp.fourierTransformₗᵢ ℝ ℂ) g = 𝓕 g := rfl
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  rw [hF, hF, derivH_def, toLp_sobolevConj, fourier_star_L2_real]
  apply Lp.ext
  filter_upwards [fourier_toLp_lineDerivH_ae s (1 : ℝ) (sobolevConj s u),
    Lp.coeFn_star (Lp.compMeasurePreserving (fun ξ : ℝ ↦ -ξ) hneg
      (𝓕 (lineDerivH ℂ s (1 : ℝ) u).toLp)),
    Lp.coeFn_compMeasurePreserving (𝓕 (lineDerivH ℂ s (1 : ℝ) u).toLp) hneg,
    hneg.quasiMeasurePreserving.ae_eq_comp (fourier_toLp_lineDerivH_ae s (1 : ℝ) u),
    Lp.coeFn_star (Lp.compMeasurePreserving (fun ξ : ℝ ↦ -ξ) hneg (𝓕 u.toLp)),
    Lp.coeFn_compMeasurePreserving (𝓕 u.toLp) hneg] with ξ h1 h2 h3 h4 h5 h6
  rw [toLp_sobolevConj, fourier_star_L2_real] at h1
  have h4' : (𝓕 (lineDerivH ℂ s (1 : ℝ) u).toLp : Lp ℂ 2 volume) (-ξ) =
      ((2 * Real.pi * Complex.I) * (((⟪-ξ, (1 : ℝ)⟫_ℝ * (1 + ‖-ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ)) *
        (𝓕 u.toLp : Lp ℂ 2 volume) (-ξ) := h4
  rw [h1, h2, Pi.star_apply, h3, Function.comp_apply, h4', h5, Pi.star_apply, h6,
    Function.comp_apply]
  simp only [star_mul, Complex.star_def, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    inner_neg_left, norm_neg, neg_mul]
  push_cast
  ring

/-- `sobolevToLp2` applied to a Schwartz function in `H^{s}(E, ℂ)` (`0 ≤ s`) is
`φ.toLp 2`. -/
theorem sobolevToLp2_toBesselPotentialSpaceCLM {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : 0 ≤ s) (φ : 𝓢(E, ℂ)) :
    sobolevToLp2 hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) = φ.toLp 2 := by
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure E)) (p := 2)) ?_
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
    toDistr_sobolevToLp2, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    Lp.toTemperedDistribution_toLp_eq]

/-- `derivH` applied to a Schwartz function in `H^{s}(ℝ, ℂ)` is its classical derivative. -/
@[simp]
theorem derivH_toBesselPotentialSpaceCLM (s : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    derivH s (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) =
      SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 (∂_{(1 : ℝ)} φ) := by
  apply BesselPotentialSpace.ext
  rw [derivH_toDistr, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
  ext ψ
  rw [TemperedDistribution.lineDerivOp_apply_apply, SchwartzMap.coe_apply, SchwartzMap.coe_apply]
  simp only [neg_apply, neg_smul, integral_neg,
    SchwartzMap.integral_smul_lineDerivOp_right_eq_neg_left]

/-- `sobolevMul` on Schwartz functions in `H^{s}(E, ℂ)` agrees with pointwise Schwartz
multiplication. -/
theorem sobolevMul_toBesselPotentialSpaceCLM {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (φ ψ : 𝓢(E, ℂ)) :
    sobolevMul hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (SchwartzMap.smulLeftCLM ℂ (φ : E → ℂ) ψ) := by
  have hs0 := nonneg_of_finrank_lt_two_mul hs
  apply BesselPotentialSpace.ext
  rw [← toDistr_sobolevToLp2 hs0, ← toDistr_sobolevToLp2 hs0,
    sobolevToLp2_toBesselPotentialSpaceCLM]
  congr 1; apply Lp.ext
  have hφ :
      (sobolevToLp2 hs0
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) : E → ℂ) =ᵐ[volume] (φ : E → ℂ) := by
    rw [sobolevToLp2_toBesselPotentialSpaceCLM]
    exact φ.coeFn_toLp 2
  have hψ :
      (sobolevToLp2 hs0
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ) : E → ℂ) =ᵐ[volume] (ψ : E → ℂ) := by
    rw [sobolevToLp2_toBesselPotentialSpaceCLM]
    exact ψ.coeFn_toLp 2
  filter_upwards [sobolevToLp2_sobolevMul hs
      (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)
      (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ), hφ, hψ,
    (SchwartzMap.smulLeftCLM ℂ (φ : E → ℂ) ψ).coeFn_toLp 2] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, smul_eq_mul]

private def sobolevMulRightCLM {s : ℝ} (hs : Module.finrank ℝ ℝ < 2 * s) (u : H^{s}(ℝ, ℂ)) :
    H^{s}(ℝ, ℂ) →L[ℂ] H^{s}(ℝ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ sobolevMul hs u v
      map_add' := fun v₁ v₂ ↦ sobolevMul_add_right hs u v₁ v₂
      map_smul' := fun c v ↦ by simp [sobolevMul_smul_right hs c u v] }
    ((exists_norm_sobolevMul_le (E := ℝ) hs).choose * ‖u‖) fun v ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, mul_assoc] using
        (exists_norm_sobolevMul_le (E := ℝ) hs).choose_spec.2 u v

private def mulH_Lp {s : ℝ} (hs : Module.finrank ℝ ℝ < 2 * s) (u : H^{s}(ℝ, ℂ))
    (w : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  ((memSobolev_sobolevToLp2 (nonneg_of_finrank_lt_two_mul hs) u).memLp_mul hs
    w).toLp _

private lemma mulH_Lp_ae {s : ℝ} (hs : Module.finrank ℝ ℝ < 2 * s) (u : H^{s}(ℝ, ℂ))
    (w : Lp ℂ 2 (volume : Measure ℝ)) :
    mulH_Lp hs u w =ᵐ[volume]
      fun x : ℝ ↦ sobolevToLp2 (nonneg_of_finrank_lt_two_mul hs) u x * w x :=
  ((memSobolev_sobolevToLp2 (nonneg_of_finrank_lt_two_mul hs) u).memLp_mul hs
    w).coeFn_toLp

private lemma norm_mulH_Lp_le {s : ℝ} (hs : Module.finrank ℝ ℝ < 2 * s) (u : H^{s}(ℝ, ℂ))
    (w : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖mulH_Lp hs u w‖ ≤
      (exists_eLpNorm_top_sobolevToLp2_le (E := ℝ) hs).choose * ‖u‖ * ‖w‖ := by
  have hs0 := nonneg_of_finrank_lt_two_mul hs
  set C := (exists_eLpNorm_top_sobolevToLp2_le (E := ℝ) hs).choose
  have hC0 : 0 ≤ C := (exists_eLpNorm_top_sobolevToLp2_le (E := ℝ) hs).choose_spec.1.le
  have htop := (exists_eLpNorm_top_sobolevToLp2_le (E := ℝ) hs).choose_spec.2 u
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)] at htop
  have hae : ∀ᵐ x ∂volume, ‖(sobolevToLp2 hs0 u : ℝ → ℂ) x‖ ≤ C * ‖u‖ := by
    filter_upwards [ae_le_eLpNormEssSup (f := (sobolevToLp2 hs0 u : ℝ → ℂ))
      (μ := volume)] with x hx
    rw [← ofReal_norm] at hx
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 (norm_nonneg u))).1 (hx.trans htop)
  rw [mulH_Lp, Lp.norm_toLp]
  have hle : eLpNorm (fun x : ℝ ↦ sobolevToLp2 hs0 u x * w x) 2 volume ≤
      ENNReal.ofReal (C * ‖u‖) * ‖w‖ₑ := by
    calc eLpNorm (fun x : ℝ ↦ sobolevToLp2 hs0 u x * w x) 2 volume
        ≤ eLpNorm ((C * ‖u‖ : ℝ) • (w : ℝ → ℂ)) 2 volume := by
          refine eLpNorm_mono_eNorm_ae
            (((memSobolev_sobolevToLp2 hs0 u).memLp_mul hs w).aestronglyMeasurable) ?_
          filter_upwards [hae] with x hx
          rw [Pi.smul_apply, eNorm_smul, Real.eNorm_eq_ofReal (mul_nonneg hC0 (norm_nonneg u)),
            eNorm_mul, ← ofReal_norm]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hx) zero_le
      _ = ENNReal.ofReal (C * ‖u‖) * ‖w‖ₑ := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (mul_nonneg hC0 (norm_nonneg u)),
            ← Lp.eNorm_def]
  calc (eLpNorm (fun x : ℝ ↦ sobolevToLp2 hs0 u x * w x) 2 volume).toReal
      ≤ (ENNReal.ofReal (C * ‖u‖) * ‖w‖ₑ).toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eNorm_def w ▸ (Lp.memLp w).eLpNorm_ne_top))
          hle
    _ = C * ‖u‖ * ‖w‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC0 (norm_nonneg u)),
          toReal_eNorm]

private def mulToL2LeftCLM {s : ℝ} (hs : Module.finrank ℝ ℝ < 2 * s)
    (w : Lp ℂ 2 (volume : Measure ℝ)) : H^{s}(ℝ, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ mulH_Lp hs u w
      map_add' := fun u₁ u₂ ↦ Lp.ext (by
        filter_upwards [mulH_Lp_ae hs (u₁ + u₂) w,
          Lp.coeFn_add (mulH_Lp hs u₁ w) (mulH_Lp hs u₂ w),
          mulH_Lp_ae hs u₁ w, mulH_Lp_ae hs u₂ w,
          Lp.coeFn_add (sobolevToLp2 (nonneg_of_finrank_lt_two_mul hs) u₁)
            (sobolevToLp2 (nonneg_of_finrank_lt_two_mul hs) u₂)]
          with x ha hb h1 h2 hadd
        rw [ha, hb, Pi.add_apply, h1, h2, map_add, hadd, Pi.add_apply, add_mul])
      map_smul' := fun c u ↦ Lp.ext (by
        filter_upwards [mulH_Lp_ae hs (c • u) w, Lp.coeFn_smul c (mulH_Lp hs u w),
          mulH_Lp_ae hs u w,
          Lp.coeFn_smul c (sobolevToLp2 (nonneg_of_finrank_lt_two_mul hs) u)]
          with x ha hb h1 hsm
        rw [ha, RingHom.id_apply, hb, Pi.smul_apply, h1, map_smul, hsm, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, mul_assoc]) }
    ((exists_eLpNorm_top_sobolevToLp2_le (E := ℝ) hs).choose * ‖w‖) fun u ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, mul_right_comm] using norm_mulH_Lp_le hs u w

private def mulToL2RightCLM {s : ℝ} (hs : Module.finrank ℝ ℝ < 2 * s) (u : H^{s}(ℝ, ℂ)) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ mulH_Lp hs u w
      map_add' := fun w₁ w₂ ↦ Lp.ext (by
        filter_upwards [mulH_Lp_ae hs u (w₁ + w₂),
          Lp.coeFn_add (mulH_Lp hs u w₁) (mulH_Lp hs u w₂),
          mulH_Lp_ae hs u w₁, mulH_Lp_ae hs u w₂, Lp.coeFn_add w₁ w₂] with x ha hb h1 h2 hadd
        rw [ha, hb, Pi.add_apply, h1, h2, hadd, Pi.add_apply, mul_add])
      map_smul' := fun c w ↦ Lp.ext (by
        filter_upwards [mulH_Lp_ae hs u (c • w), Lp.coeFn_smul c (mulH_Lp hs u w),
          mulH_Lp_ae hs u w, Lp.coeFn_smul c w] with x ha hb h1 hsm
        rw [ha, RingHom.id_apply, hb, Pi.smul_apply, h1, hsm, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_left_comm]) }
    ((exists_eLpNorm_top_sobolevToLp2_le (E := ℝ) hs).choose * ‖u‖) (norm_mulH_Lp_le hs u)

/-- **`L²` Leibniz rule for `derivH` of a product in `H^{s}(ℝ, ℂ)`** (`1 ≤ s`). -/
theorem sobolevToLp2_derivH_sobolevMul {s : ℝ} (hs1 : 1 ≤ s)
    (hs : Module.finrank ℝ ℝ < 2 * s) (u v : H^{s}(ℝ, ℂ)) :
    (sobolevToLp2 (by linarith : 0 ≤ s - 1)
        (derivH s (sobolevMul hs u v)) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦
        sobolevToLp2 (by linarith : 0 ≤ s - 1) (derivH s u) x *
          sobolevToLp2 (by linarith : 0 ≤ s) v x +
        sobolevToLp2 (by linarith : 0 ≤ s) u x *
          sobolevToLp2 (by linarith : 0 ≤ s - 1) (derivH s v) x := by
  have hs0 : 0 ≤ s := by linarith
  have hs0' : 0 ≤ s - 1 := by linarith
  let T1 : H^{s}(ℝ, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    sobolevToLp2 hs0' ∘L derivH s ∘L sobolevMulRightCLM hs u
  let T2 : H^{s}(ℝ, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    mulToL2LeftCLM hs (sobolevToLp2 hs0' (derivH s u)) +
      (mulToL2RightCLM hs u).comp (sobolevToLp2 hs0' ∘L derivH s)
  have h12 : T1 = T2 := by
    refine BesselPotentialSpace.continuousLinearMap_ext (ENNReal.ofNat_ne_top (n := 2)) fun ψ ↦ ?_
    let S1 : H^{s}(ℝ, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
      sobolevToLp2 hs0' ∘L derivH s ∘L
        sobolevMulRightCLM hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ)
    let S2 : H^{s}(ℝ, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
      mulToL2LeftCLM hs
        (sobolevToLp2 hs0' (derivH s (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ))) +
        (mulToL2RightCLM hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ)).comp
          (sobolevToLp2 hs0' ∘L derivH s)
    have hS12 : S1 = S2 := by
      refine BesselPotentialSpace.continuousLinearMap_ext (ENNReal.ofNat_ne_top (n := 2))
        fun φ ↦ ?_
      change sobolevToLp2 hs0' (derivH s (sobolevMul hs
          (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ)
          (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ))) =
        mulH_Lp hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)
          (sobolevToLp2 hs0' (derivH s (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ))) +
        mulH_Lp hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ)
          (sobolevToLp2 hs0' (derivH s (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)))
      rw [sobolevMul_toBesselPotentialSpaceCLM, derivH_toBesselPotentialSpaceCLM,
        sobolevToLp2_toBesselPotentialSpaceCLM, derivH_toBesselPotentialSpaceCLM,
        derivH_toBesselPotentialSpaceCLM, sobolevToLp2_toBesselPotentialSpaceCLM,
        sobolevToLp2_toBesselPotentialSpaceCLM]
      apply Lp.ext
      have hderiv : ∂_{(1 : ℝ)} (SchwartzMap.smulLeftCLM ℂ (ψ : ℝ → ℂ) φ) =
          SchwartzMap.smulLeftCLM ℂ ((∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) φ +
            SchwartzMap.smulLeftCLM ℂ (ψ : ℝ → ℂ) (∂_{(1 : ℝ)} φ) := by
        ext x
        have hψd := ((ψ.smooth ⊤).differentiable (by simp) x).hasFDerivAt
        have hφd := ((φ.smooth ⊤).differentiable (by simp) x).hasFDerivAt
        have hprod := hψd.mul hφd
        have hfun : (SchwartzMap.smulLeftCLM ℂ (ψ : ℝ → ℂ) φ : ℝ → ℂ) =
            (ψ : ℝ → ℂ) * (φ : ℝ → ℂ) := by
          ext y
          simp [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth]
        simp only [SchwartzMap.lineDerivOp_apply, add_apply,
          SchwartzMap.smulLeftCLM_apply_apply (∂_{(1 : ℝ)} ψ).hasTemperateGrowth,
          SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, smul_eq_mul]
        rw [hfun, hprod.differentiableAt.lineDeriv_eq_fderiv, hprod.fderiv,
          hψd.differentiableAt.lineDeriv_eq_fderiv, hφd.differentiableAt.lineDeriv_eq_fderiv]
        simp [smul_eq_mul, add_comm, mul_comm]
      rw [hderiv]
      have hφ_lp :
          (sobolevToLp2 hs0
            (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) : ℝ → ℂ) =ᵐ[volume] (φ : ℝ → ℂ) := by
        rw [sobolevToLp2_toBesselPotentialSpaceCLM]
        exact φ.coeFn_toLp 2
      have hψ_lp :
          (sobolevToLp2 hs0
            (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ) : ℝ → ℂ) =ᵐ[volume] (ψ : ℝ → ℂ) := by
        rw [sobolevToLp2_toBesselPotentialSpaceCLM]
        exact ψ.coeFn_toLp 2
      filter_upwards [((SchwartzMap.smulLeftCLM ℂ ((∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) φ +
          SchwartzMap.smulLeftCLM ℂ (ψ : ℝ → ℂ) (∂_{(1 : ℝ)} φ) : 𝓢(ℝ, ℂ))).coeFn_toLp 2,
        Lp.coeFn_add
          (mulH_Lp hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) ((∂_{(1 : ℝ)} ψ).toLp 2))
          (mulH_Lp hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ) ((∂_{(1 : ℝ)} φ).toLp 2)),
        mulH_Lp_ae hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) ((∂_{(1 : ℝ)} ψ).toLp 2),
        mulH_Lp_ae hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ) ((∂_{(1 : ℝ)} φ).toLp 2),
        (∂_{(1 : ℝ)} ψ).coeFn_toLp 2, (∂_{(1 : ℝ)} φ).coeFn_toLp 2, hφ_lp, hψ_lp]
        with x hA hB hM1 hM2 hdp hdq hφx hψx
      rw [hA, hB, Pi.add_apply, hM1, hM2, hdp, hdq, hφx, hψx]
      simp only [add_apply,
        SchwartzMap.smulLeftCLM_apply_apply (∂_{(1 : ℝ)} ψ).hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, smul_eq_mul]
      ring
    have hval := DFunLike.congr_fun hS12 u
    change sobolevToLp2 hs0'
        (derivH s (sobolevMul hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ) u)) =
      mulH_Lp hs u
        (sobolevToLp2 hs0' (derivH s (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ))) +
        mulH_Lp hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ)
          (sobolevToLp2 hs0' (derivH s u)) at hval
    change sobolevToLp2 hs0'
        (derivH s (sobolevMul hs u (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ))) =
      mulH_Lp hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ)
        (sobolevToLp2 hs0' (derivH s u)) +
        mulH_Lp hs u
          (sobolevToLp2 hs0' (derivH s (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ)))
    rw [sobolevMul_comm, hval, add_comm]
  have hEq : sobolevToLp2 hs0' (derivH s (sobolevMul hs u v)) =
      mulH_Lp hs v (sobolevToLp2 hs0' (derivH s u)) +
        mulH_Lp hs u (sobolevToLp2 hs0' (derivH s v)) :=
    DFunLike.congr_fun h12 v
  rw [hEq]
  filter_upwards [Lp.coeFn_add (mulH_Lp hs v (sobolevToLp2 hs0' (derivH s u)))
      (mulH_Lp hs u (sobolevToLp2 hs0' (derivH s v))),
    mulH_Lp_ae hs v (sobolevToLp2 hs0' (derivH s u)),
    mulH_Lp_ae hs u (sobolevToLp2 hs0' (derivH s v))] with x hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2]
  ring

/-- **`H^{s - 1}` Leibniz rule for `derivH` of a product in `H^{s}(ℝ, ℂ)`** (`3 / 2 < s`). -/
theorem derivH_sobolevMul {s : ℝ} (hs1 : Module.finrank ℝ ℝ < 2 * (s - 1))
    (hs : Module.finrank ℝ ℝ < 2 * s) (u v : H^{s}(ℝ, ℂ)) :
    derivH s (sobolevMul hs u v) =
      sobolevMul hs1 (derivH s u)
          (BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) v) +
        sobolevMul hs1 (BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) u)
          (derivH s v) := by
  have hs_ge1 : (1 : ℝ) ≤ s := by
    have : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    linarith
  have hs0' : 0 ≤ s - 1 := by linarith
  have hs0 : 0 ≤ s := by linarith
  apply BesselPotentialSpace.ext
  rw [← toDistr_sobolevToLp2 hs0', ← toDistr_sobolevToLp2 hs0']
  congr 1; apply Lp.ext
  have hinc (w : H^{s}(ℝ, ℂ)) :
      sobolevToLp2 hs0' (BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) w) =
        sobolevToLp2 hs0 w := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure ℝ)) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      toDistr_sobolevToLp2, BesselPotentialSpace.toDistr_inclusion]
  filter_upwards [sobolevToLp2_derivH_sobolevMul hs_ge1 hs u v,
    Lp.coeFn_add
      (sobolevToLp2 hs0' (sobolevMul hs1 (derivH s u)
        (BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) v)))
      (sobolevToLp2 hs0' (sobolevMul hs1
        (BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) u) (derivH s v))),
    sobolevToLp2_sobolevMul hs1 (derivH s u)
      (BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) v),
    sobolevToLp2_sobolevMul hs1
      (BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) u) (derivH s v)]
    with x hL hA h1 h2
  rw [hL, map_add, hA, Pi.add_apply, h1, h2, hinc v, hinc u]

/-- **Integration by parts in `H^1(ℝ, ℂ)`**:
`⟪(derivH 1 u).toLp, sobolevToLp2 _ v⟫_ℂ = -⟪sobolevToLp2 _ u, (derivH 1 v).toLp⟫_ℂ`. -/
theorem inner_derivH_sobolevToLp2_eq_neg (u v : H^{1}(ℝ, ℂ)) :
    ⟪(derivH 1 u).toLp, sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) v⟫_ℂ =
      -⟪sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u, (derivH 1 v).toLp⟫_ℂ := by
  conv_lhs => rw [← Lp.inner_fourier_eq]
  conv_rhs => rw [← Lp.inner_fourier_eq]
  rw [L2.inner_def, L2.inner_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [fourier_toLp_lineDerivH_ae 1 (1 : ℝ) u,
    fourier_sobolevToLp2_ae (zero_le_one : (0 : ℝ) ≤ 1) v,
    fourier_sobolevToLp2_ae (zero_le_one : (0 : ℝ) ≤ 1) u,
    fourier_toLp_lineDerivH_ae 1 (1 : ℝ) v] with ξ hdu hv hu hdv
  rw [derivH_def, hdu, hv, hu, hdv]
  have hwt_eq : (-(1 : ℝ)) / 2 = (-1 / 2 : ℝ) := by ring
  rw [hwt_eq]
  simp only [RCLike.inner_apply, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Skew-symmetry in `H^1(ℝ, ℂ)`:
`Re ⟪(derivH 1 u).toLp, sobolevToLp2 zero_le_one u⟫_ℂ = 0`. -/
theorem re_inner_derivH_self_eq_zero (u : H^{1}(ℝ, ℂ)) :
    (⟪(derivH 1 u).toLp, sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u⟫_ℂ).re = 0 := by
  have h := inner_derivH_sobolevToLp2_eq_neg u u
  have hre : (⟪(derivH 1 u).toLp, sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u⟫_ℂ).re =
      -(⟪(derivH 1 u).toLp, sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u⟫_ℂ).re := by
    calc (⟪(derivH 1 u).toLp, sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u⟫_ℂ).re
        = (-⟪sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u, (derivH 1 u).toLp⟫_ℂ).re := by
          rw [h]
      _ = -(starRingEnd ℂ
            ⟪(derivH 1 u).toLp, sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u⟫_ℂ).re := by
          rw [inner_conj_symm, Complex.neg_re]
      _ = -(⟪(derivH 1 u).toLp, sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u⟫_ℂ).re := by
          rw [Complex.conj_re]
  linarith

end DerivH

/-! ### Part 3: Simultaneous Schwartz density in `H²(ℝ, ℂ) ∩ L²(|x|^{2r} dx)` -/

section WeightedDensity

private def derivH2To1 (u : H^{2}(ℝ, ℂ)) : H^{1}(ℝ, ℂ) :=
  (derivH 2 u).copy 1 (by norm_num : (2 : ℝ) - 1 = 1)

private lemma toDistr_derivH2To1 (u : H^{2}(ℝ, ℂ)) :
    (derivH2To1 u).toDistr = ∂_{(1 : ℝ)} u.toDistr := by
  rw [derivH2To1, BesselPotentialSpace.toDistr_copy _ (by norm_num : (2 : ℝ) - 1 = 1),
    derivH_toDistr]

private lemma toLp_derivH_one_toDistr (v : H^{1}(ℝ, ℂ)) :
    ((derivH 1 v).toLp : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} v.toDistr := by
  have hb := (derivH 1 v).bessel_toDistr_eq_toLp
  have hbp : besselPotential ℝ ℂ (1 - 1) = ContinuousLinearMap.id ℂ 𝓢'(ℝ, ℂ) := by
    rw [sub_self, besselPotential_zero]
  rw [← hb, hbp, ContinuousLinearMap.id_apply, derivH_toDistr]

private lemma sobolevTwo_toLp_eq_sub (w : H^{2}(ℝ, ℂ)) :
    w.toLp = sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) w -
      ((2 * Real.pi) ^ 2 : ℝ)⁻¹ • (derivH 1 (derivH2To1 w)).toLp := by
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure ℝ)) (p := 2)) ?_
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
    Lp.toTemperedDistribution_sub, toDistr_sobolevToLp2,
    ← w.bessel_toDistr_eq_toLp, besselPotential_two_eq_sub_laplacian]
  congr 1
  have hsmul : (((2 * Real.pi) ^ 2 : ℝ)⁻¹ • (derivH 1 (derivH2To1 w)).toLp : Lp ℂ 2 volume) =
      ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) • (derivH 1 (derivH2To1 w)).toLp) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (((2 * Real.pi) ^ 2 : ℝ)⁻¹) (derivH 1 (derivH2To1 w)).toLp,
      Lp.coeFn_smul ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ)) (derivH 1 (derivH2To1 w)).toLp] with x h1 h2
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    rfl
  rw [hsmul, Lp.toTemperedDistribution_smul]
  have hΔ : Δ w.toDistr = ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} w.toDistr) := by
    rw [TemperedDistribution.laplacian_eq_sum (OrthonormalBasis.singleton (Fin 1) ℝ)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      OrthonormalBasis.singleton_apply]
  rw [hΔ, toLp_derivH_one_toDistr, toDistr_derivH2To1]
  ext ψ
  simp only [smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  rfl

private lemma ae_eq_mul_of_toTemperedDistribution_eq_smulLeftCLM (g : 𝓢(ℝ, ℂ))
    {T f : Lp ℂ 2 (volume : Measure ℝ)}
    (h : (T : 𝓢'(ℝ, ℂ)) = TemperedDistribution.smulLeftCLM ℂ (g : ℝ → ℂ) (f : 𝓢'(ℝ, ℂ))) :
    T =ᵐ[volume] fun x : ℝ ↦ g x * f x := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq T
    (((Lp.memLp f).locallyIntegrable one_le_two).continuous_smul g.continuous) fun φ ↦ ?_
  rw [h, Lp.smulLeftCLM_toTemperedDistribution_apply g.hasTemperateGrowth f φ]
  rfl

private lemma toTemperedDistribution_lineDerivOp_smulLeftCLM_sq (g g' g'' : 𝓢(ℝ, ℂ))
    (hg' : (g' : ℝ → ℂ) = fun x ↦ fderiv ℝ (g : ℝ → ℂ) x 1)
    (hg'' : (g'' : ℝ → ℂ) = fun x ↦ fderiv ℝ (g' : ℝ → ℂ) x 1) (T : 𝓢'(ℝ, ℂ)) :
    ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (TemperedDistribution.smulLeftCLM ℂ (g : ℝ → ℂ) T)) =
      TemperedDistribution.smulLeftCLM ℂ (g'' : ℝ → ℂ) T +
        (2 : ℂ) • TemperedDistribution.smulLeftCLM ℂ (g' : ℝ → ℂ) (∂_{(1 : ℝ)} T) +
        TemperedDistribution.smulLeftCLM ℂ (g : ℝ → ℂ) (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} T)) := by
  have h1 : ∂_{(1 : ℝ)} (TemperedDistribution.smulLeftCLM ℂ (g : ℝ → ℂ) T) =
      TemperedDistribution.smulLeftCLM ℂ (g' : ℝ → ℂ) T +
        TemperedDistribution.smulLeftCLM ℂ (g : ℝ → ℂ) (∂_{(1 : ℝ)} T) := by
    rw [TemperedDistribution.lineDerivOp_smulLeftCLM g.hasTemperateGrowth, ← hg']
  rw [h1, LineDeriv.lineDerivOp_add,
    TemperedDistribution.lineDerivOp_smulLeftCLM g'.hasTemperateGrowth,
    TemperedDistribution.lineDerivOp_smulLeftCLM g.hasTemperateGrowth, ← hg'', ← hg']
  abel_nf; module

private lemma tendsto_eLpNorm_mul_of_norm_le {c : ℕ → ℝ} (hc0 : ∀ n, 0 ≤ c n)
    (hc : Tendsto c atTop (𝓝 0)) {g : ℕ → ℝ → ℂ} (hg_m : ∀ n, AEStronglyMeasurable (g n) volume)
    (hg_bd : ∀ n x, ‖g n x‖ ≤ c n) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun n ↦ eLpNorm (fun x : ℝ ↦ g n x * v x) 2 volume) atTop (𝓝 0) := by
  have hle (n : ℕ) :
      eLpNorm (fun x : ℝ ↦ g n x * v x) 2 volume ≤ ENNReal.ofReal (c n) * ‖v‖ₑ := by
    calc eLpNorm (fun x : ℝ ↦ g n x * v x) 2 volume
        ≤ eLpNorm (c n • (v : ℝ → ℂ)) 2 volume := by
          refine eLpNorm_mono_eNorm_ae ((hg_m n).mul (Lp.aestronglyMeasurable v))
            (Filter.Eventually.of_forall fun x ↦ ?_)
          rw [Pi.smul_apply, eNorm_smul, Real.eNorm_eq_ofReal (hc0 n), eNorm_mul, ← ofReal_norm]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hg_bd n x)) zero_le
      _ = ENNReal.ofReal (c n) * ‖v‖ₑ := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (hc0 n), ← Lp.eNorm_def]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hle
  have hlim := ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto 0).comp hc)
    (Or.inr (Lp.eNorm_def v ▸ (Lp.memLp v).eLpNorm_ne_top : ‖v‖ₑ ≠ ⊤))
  simpa using hlim

/-- Step 2 of Schwartz density: compactly supported `H²` approximation via mollifiers. -/
private lemma exists_mollifier_tendsto_h2_weighted {r : ℝ} (hr₀ : 0 ≤ r) (u : H^{2}(ℝ, ℂ))
    {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ᵐ x ∂volume, x ∉ closedBall (0 : ℝ) R →
      sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ ψ : 𝓢(ℝ, ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM 2 2 ψ - u‖ < ε ∧
      weightedL2Norm r (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2)
        (SchwartzMap.toBesselPotentialSpaceCLM 2 2 ψ - u)) < ENNReal.ofReal ε := by
  set w : Lp ℂ 2 (volume : Measure ℝ) := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u
  set fn : ℝ → ℂ := (closedBall (0 : ℝ) R).indicator w
  have hfn_ae : fn =ᵐ[volume] w := by
    filter_upwards [hsupp] with x hx
    by_cases hxR : x ∈ closedBall (0 : ℝ) R <;> simp [fn, hxR, hx]
  have hfn_memLp2 : MemLp fn 2 volume := (Lp.memLp w).ae_eq hfn_ae.symm
  have hfn_int : Integrable fn volume := by
    have : Fact (volume (closedBall (0 : ℝ) R) < ∞) := ⟨measure_closedBall_lt_top⟩
    exact (integrable_indicator_iff measurableSet_closedBall).2
      (((Lp.memLp w).restrict (closedBall (0 : ℝ) R)).integrable one_le_two)
  let ρ : ℕ → ContDiffBump (0 : ℝ) := fun k ↦
    ⟨((2 * ((k : ℝ) + 1))⁻¹), (((k : ℝ) + 1)⁻¹), by positivity, by
      rw [inv_lt_inv₀ (by positivity) (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  have hρ_lim : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) := by
    simpa [ρ, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
  let ρC (k : ℕ) (x : ℝ) : ℂ := ((ρ k).normed volume x : ℂ)
  have hρC_cont (k : ℕ) : Continuous (ρC k) :=
    Complex.continuous_ofReal.comp ((ρ k).contDiff_normed (n := (⊤ : ℕ∞))).continuous
  have hρC_int (k : ℕ) : Integrable (ρC k) volume :=
    Complex.ofRealCLM.integrable_comp (ρ k).integrable_normed
  let convR (k : ℕ) : ℝ → ℂ :=
    (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ), volume] fn
  have hconv_sm (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (convR k) :=
    (ρ k).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)) (ρ k).contDiff_normed hfn_int.locallyIntegrable
  have hconv_eq (k : ℕ) : convR k = ρC k ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] fn := by
    ext x
    simp only [convR, ρC, convolution_def, ContinuousLinearMap.lsmul_apply, Complex.real_smul,
      smul_eq_mul]
  have hconv_supp_sub (k : ℕ) : Function.support (convR k) ⊆ closedBall (0 : ℝ) (R + 1) := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ :=
      support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)) hx
    have hy1 : |y| ≤ 1 := by
      rw [(ρ k).support_normed_eq, mem_ball_zero_iff, Real.norm_eq_abs] at hy
      exact hy.le.trans (by simpa [ρ] using inv_le_one_of_one_le₀ (by linarith))
    have hzR : |z| ≤ R := by
      simpa [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using support_indicator_subset hz
    simpa [mem_closedBall, dist_zero_right, Real.norm_eq_abs, add_comm] using
      (abs_add_le y z).trans (add_le_add hy1 hzR)
  let Φ (k : ℕ) : 𝓢(ℝ, ℂ) :=
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 1))
      (hconv_supp_sub k)).toSchwartzMap (hconv_sm k)
  have hfour_fn : (𝓕 w : Lp ℂ 2 volume) =ᵐ[volume] 𝓕 fn := by
    have hw_eq : w = hfn_memLp2.toLp fn := Lp.ext (hfn_ae.symm.trans hfn_memLp2.coeFn_toLp.symm)
    rw [hw_eq]
    exact hfn_int.coeFn_fourier_toLp hfn_memLp2
  have hm_bd (k : ℕ) (ξ : ℝ) : ‖𝓕 (ρC k) ξ‖ ≤ 1 := by
    rw [Real.fourier_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [← (ρ k).integral_normed (μ := volume)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      dsimp only
      rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
        Real.norm_of_nonneg ((ρ k).nonneg_normed t)])
  have hm_tendsto (ξ : ℝ) : Tendsto (fun k ↦ 𝓕 (ρC k) ξ) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have hcont : ContinuousAt (fun t : ℝ ↦ (𝐞 (-⟪t, ξ⟫_ℝ) : ℂ)) 0 :=
      (by fun_prop : Continuous fun t : ℝ ↦ (𝐞 (-⟪t, ξ⟫_ℝ) : ℂ)).continuousAt
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.1 hcont (η / 2) (half_pos hη)
    obtain ⟨K, hK⟩ := (hρ_lim.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
    refine ⟨K, fun k hk ↦ ?_⟩
    have hid1 : (1 : ℂ) = ∫ t : ℝ, ρC k t := by
      have hci := Complex.ofRealCLM.integral_comp_comm ((ρ k).integrable_normed (μ := volume))
      change (1 : ℂ) = ∫ t : ℝ, Complex.ofRealCLM ((ρ k).normed volume t)
      rw [hci, (ρ k).integral_normed (μ := volume)]
      simp
    have hfour_int : Integrable (fun t : ℝ ↦ 𝐞 (-⟪t, ξ⟫_ℝ) • ρC k t) volume := by
      have hmc : Continuous fun t : ℝ ↦ (𝐞 (-⟪t, ξ⟫_ℝ) : ℂ) * ρC k t :=
        (by fun_prop : Continuous fun t : ℝ ↦ (𝐞 (-⟪t, ξ⟫_ℝ) : ℂ)).mul (hρC_cont k)
      refine (hρC_int k).norm.mono' ?_ (Filter.Eventually.of_forall fun t ↦ by
        simp [Circle.smul_def, Circle.norm_coe])
      simpa only [Circle.smul_def, smul_eq_mul] using hmc.aestronglyMeasurable
    rw [dist_eq_norm, Real.fourier_eq, hid1, ← integral_sub hfour_int (hρC_int k)]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    have hle_pt (t : ℝ) : ‖𝐞 (-⟪t, ξ⟫_ℝ) • ρC k t - ρC k t‖ ≤
        (η / 2) * (ρ k).normed volume t := by
      by_cases ht : t ∈ Function.support ((ρ k).normed volume)
      · rw [(ρ k).support_normed_eq, mem_ball_zero_iff] at ht
        have hlt : dist t 0 < δ := by simpa [dist_zero_right] using ht.trans (hK k hk)
        have hchar : ‖(𝐞 (-⟪t, ξ⟫_ℝ) : ℂ) - 1‖ < η / 2 := by
          simpa [dist_eq_norm, inner_zero_left, neg_zero] using hδ_ball hlt
        rw [Circle.smul_def, smul_eq_mul, ← sub_one_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ((ρ k).nonneg_normed t)]
        exact mul_le_mul_of_nonneg_right hchar.le ((ρ k).nonneg_normed t)
      · simp [ρC, Function.notMem_support.1 ht]
    have hpos_int : ∫ t : ℝ, ‖𝐞 (-⟪t, ξ⟫_ℝ) • ρC k t - ρC k t‖ ≤
        (η / 2) * ∫ t : ℝ, (ρ k).normed volume t := by
      rw [← integral_const_mul]
      exact integral_mono (hfour_int.sub (hρC_int k)).norm
        ((ρ k).integrable_normed.const_mul (η / 2)) hle_pt
    rw [(ρ k).integral_normed (μ := volume), mul_one] at hpos_int
    linarith
  set G : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 u.toLp
  have hfour_diff (k : ℕ) :
      (𝓕 (SchwartzMap.toBesselPotentialSpaceCLM 2 2 (Φ k) - u).toLp : Lp ℂ 2 volume) =ᵐ[volume]
        fun ξ : ℝ ↦ (𝓕 (ρC k) ξ - 1) * G ξ := by
    have hΦ_f :
        (𝓕 (SchwartzMap.toBesselPotentialSpaceCLM 2 2 (Φ k)).toLp : Lp ℂ 2 volume) =ᵐ[volume]
          fun ξ : ℝ ↦ ((1 + ξ ^ 2 : ℝ) : ℂ) * 𝓕 (Φ k) ξ := by
      have hΦ_eq : (𝓕 ((Φ k).toLp 2 volume) : Lp ℂ 2 volume) = (𝓕 (Φ k)).toLp 2 volume :=
        SchwartzMap.toLp_fourier_eq (Φ k)
      filter_upwards [fourier_sobolevToLp2_ae (by norm_num : (0 : ℝ) ≤ 2)
          (SchwartzMap.toBesselPotentialSpaceCLM 2 2 (Φ k)),
        hΦ_eq ▸ (𝓕 (Φ k)).coeFn_toLp 2 volume] with ξ h1 h2
      rw [sobolevToLp2_toBesselPotentialSpaceCLM] at h1
      have hpos : ((1 + ξ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
      rw [h1, Real.norm_eq_abs, sq_abs, show (-(2 : ℝ)) / 2 = -1 by norm_num, Real.rpow_neg_one,
        Complex.ofReal_inv] at h2
      calc (𝓕 (SchwartzMap.toBesselPotentialSpaceCLM 2 2 (Φ k)).toLp : Lp ℂ 2 volume) ξ
          = ((1 + ξ ^ 2 : ℝ) : ℂ) * (((1 + ξ ^ 2 : ℝ) : ℂ)⁻¹ *
              (𝓕 (SchwartzMap.toBesselPotentialSpaceCLM 2 2 (Φ k)).toLp : Lp ℂ 2 volume) ξ) := by
              field_simp [hpos]
        _ = ((1 + ξ ^ 2 : ℝ) : ℂ) * 𝓕 (Φ k) ξ := by rw [h2]
    have hu_f : (fun ξ : ℝ ↦ ((1 + ξ ^ 2 : ℝ) : ℂ) * 𝓕 fn ξ) =ᵐ[volume] G := by
      filter_upwards [fourier_sobolevToLp2_ae (by norm_num : (0 : ℝ) ≤ 2) u, hfour_fn]
        with ξ h1 h2
      have hpos : ((1 + ξ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
      have h2' : (𝓕 w : Lp ℂ 2 volume) ξ = 𝓕 fn ξ := h2
      dsimp only [G] at *
      rw [← h2', h1, Real.norm_eq_abs, sq_abs, show (-(2 : ℝ)) / 2 = -1 by norm_num,
        Real.rpow_neg_one, Complex.ofReal_inv]
      field_simp [hpos]
    have hmap : (𝓕 (SchwartzMap.toBesselPotentialSpaceCLM 2 2 (Φ k) - u).toLp : Lp ℂ 2 volume) =
        𝓕 (SchwartzMap.toBesselPotentialSpaceCLM 2 2 (Φ k)).toLp - G := by
      change Lp.fourierTransformₗᵢ ℝ ℂ _ = _
      rw [BesselPotentialSpace.toLp_sub, map_sub]
      rfl
    rw [hmap]
    filter_upwards [Lp.coeFn_sub (𝓕 (SchwartzMap.toBesselPotentialSpaceCLM 2 2 (Φ k)).toLp) G,
      hΦ_f, hu_f] with ξ hsub hΦξ huξ
    have hfour_conv : 𝓕 (Φ k) ξ = 𝓕 (ρC k) ξ * 𝓕 fn ξ := by
      have h1 : 𝓕 (Φ k) ξ = 𝓕 (convR k) ξ := congrFun (SchwartzMap.fourier_coe (Φ k)) ξ
      rw [h1, hconv_eq k]
      exact Real.fourier_smul_convolution_eq (hρC_int k) hfn_int ξ
    rw [hsub, Pi.sub_apply, hΦξ, hfour_conv, ← mul_assoc,
      mul_comm ((1 + ξ ^ 2 : ℝ) : ℂ) (𝓕 (ρC k) ξ), mul_assoc, huξ, sub_mul, one_mul]
  have htend_H2_e : Tendsto (fun k ↦ ‖SchwartzMap.toBesselPotentialSpaceCLM 2 2 (Φ k) - u‖ₑ)
      atTop (𝓝 0) := by
    have heq (k : ℕ) : ‖SchwartzMap.toBesselPotentialSpaceCLM 2 2 (Φ k) - u‖ₑ =
        eLpNorm ((fun ξ : ℝ ↦ (𝓕 (ρC k) ξ - 1) * G ξ) - (0 : ℝ → ℂ)) 2 volume := by
      rw [sub_zero, ← ofReal_norm, ← BesselPotentialSpace.norm_toLp_eq, ← Lp.norm_fourier_eq,
        ofReal_norm, Lp.eNorm_def]
      exact eLpNorm_congr_ae (hfour_diff k)
    simp_rw [heq]
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := (2 : ℝ≥0))
      (f := fun k ξ ↦ (𝓕 (ρC k) ξ - 1) * G ξ) (g := 0) ENNReal.ofNat_ne_top
      (Filter.Eventually.of_forall fun k ↦
        (((hρC_int k).continuous_fourier.sub continuous_const).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable G)))
      (Lp.memLp G) (Filter.Eventually.of_forall fun k ↦ Filter.Eventually.of_forall fun ξ ↦ ?_)
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    · rw [Pi.zero_apply, sub_zero, eNorm_mul, ← ofReal_norm]
      have h2 : ‖𝓕 (ρC k) ξ - 1‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [hm_bd k ξ, norm_one (α := ℂ)])
      exact mul_le_mul_of_nonneg_right
        ((ENNReal.ofReal_le_ofReal h2).trans (by norm_num)) zero_le
    · simpa using ((hm_tendsto ξ).sub_const (1 : ℂ)).mul_const (G ξ)
  have htend_H2 : Tendsto (fun k ↦ ‖SchwartzMap.toBesselPotentialSpaceCLM 2 2 (Φ k) - u‖)
      atTop (𝓝 0) := by
    have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_H2_e
    simpa only [Function.comp_def, toReal_eNorm, ENNReal.toReal_zero] using hcomp
  have htend_W : Tendsto (fun k ↦ weightedL2Norm r (sobolevToLp2
      (by norm_num : (0 : ℝ) ≤ 2) (SchwartzMap.toBesselPotentialSpaceCLM 2 2 (Φ k) - u)))
      atTop (𝓝 0) := by
    have hle (k : ℕ) : weightedL2Norm r (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2)
          (SchwartzMap.toBesselPotentialSpaceCLM 2 2 (Φ k) - u)) ≤
        ENNReal.ofReal ((R + 1) ^ r) *
          ‖SchwartzMap.toBesselPotentialSpaceCLM 2 2 (Φ k) - u‖ₑ := by
      set d_k := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2)
        (SchwartzMap.toBesselPotentialSpaceCLM 2 2 (Φ k) - u)
      have hdiff : d_k = (Φ k).toLp 2 volume - w := by
        dsimp only [d_k]
        rw [map_sub, sobolevToLp2_toBesselPotentialSpaceCLM]
      have hsub_ae : (d_k : ℝ → ℂ) =ᵐ[volume] fun x ↦ ((Φ k).toLp 2 volume : ℝ → ℂ) x - w x := by
        rw [hdiff]
        exact Lp.coeFn_sub ((Φ k).toLp 2 volume) w
      have hae : ∀ᵐ x ∂volume,
          ‖(‖x‖ ^ r : ℝ) • d_k x‖ₑ ≤ ‖((R + 1) ^ r : ℝ) • d_k x‖ₑ := by
        filter_upwards [hsub_ae, (Φ k).coeFn_toLp 2 volume, hsupp] with x hx1 hx2 hxs
        by_cases hxB : x ∈ closedBall (0 : ℝ) (R + 1)
        · have hxabs : ‖x‖ ≤ R + 1 := by
            simpa [mem_closedBall, dist_zero_right] using hxB
          rw [eNorm_smul, eNorm_smul, Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg x) r),
            Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ R + 1) r)]
          exact mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg x) hxabs hr₀)) zero_le
        · have hPhi0 : Φ k x = 0 := by
            by_contra hne
            exact hxB (hconv_supp_sub k hne)
          have hw0 : w x = 0 := hxs fun hxR ↦ hxB (closedBall_subset_closedBall (by linarith) hxR)
          have hsub0 : d_k x = 0 := by
            rw [hx1, hx2, hPhi0, hw0, sub_self]
          simp [hsub0]
      have hm_dk : AEStronglyMeasurable (fun x : ℝ ↦ (‖x‖ ^ r : ℝ) • d_k x) volume :=
        (continuous_norm.measurable.pow_const r).aestronglyMeasurable.smul
          (Lp.aestronglyMeasurable d_k)
      calc weightedL2Norm r d_k
          ≤ eLpNorm (((R + 1) ^ r : ℝ) • (d_k : ℝ → ℂ)) 2 volume := by
            rw [weightedL2Norm_def]
            exact eLpNorm_mono_eNorm_ae hm_dk hae
        _ = ENNReal.ofReal ((R + 1) ^ r) * ‖d_k‖ₑ := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) r),
              ← Lp.eNorm_def]
        _ ≤ ENNReal.ofReal ((R + 1) ^ r) *
              ‖SchwartzMap.toBesselPotentialSpaceCLM 2 2 (Φ k) - u‖ₑ := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            rw [← ofReal_norm, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal
              (norm_sobolevToLp2_le (by norm_num : (0 : ℝ) ≤ 2) _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hle
    simpa using ENNReal.Tendsto.const_mul htend_H2_e (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨k, hk1, hk2⟩ := ((htend_H2.eventually (gt_mem_nhds hε)).and
    (htend_W.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))).exists
  exact ⟨Φ k, hk1, hk2⟩

/-- **Simultaneous Schwartz density in `H²(ℝ, ℂ) ∩ L²(|x|^{2r} dx)`** (`r ≥ 0`). -/
theorem exists_schwartz_tendsto_h2_weighted {r : ℝ} (hr₀ : 0 ≤ r) (u : H^{2}(ℝ, ℂ))
    (hu : weightedL2Norm r (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u) ≠ ∞) :
    ∃ φ : ℕ → 𝓢(ℝ, ℂ),
      Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM 2 2 (φ n)) atTop (𝓝 u) ∧
      Tendsto (fun n ↦ weightedL2Norm r (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2)
        (SchwartzMap.toBesselPotentialSpaceCLM 2 2 (φ n) - u))) atTop (𝓝 0) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ0 : ContDiff ℝ (⊤ : ℕ∞) (χ : ℝ → ℝ) := χ.contDiff
  have hχ1 : ContDiff ℝ (⊤ : ℕ∞) (deriv χ) := hχ0.deriv'
  have hχ2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv χ)) := hχ1.deriv'
  let v₀ : Lp ℂ 2 (volume : Measure ℝ) := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u
  let v₁ : Lp ℂ 2 (volume : Measure ℝ) :=
    sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) (derivH2To1 u)
  let v₂ : Lp ℂ 2 (volume : Measure ℝ) := (derivH 1 (derivH2To1 u)).toLp
  have hv₀_w : MemLp (fun x : ℝ ↦ ((|x| ^ r : ℝ) : ℂ) * v₀ x) 2 volume := by
    rw [weightedL2Norm_real_apply] at hu
    exact lt_top_iff_ne_top.2 hu
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have ha_pos (n : ℕ) : 0 < a n := by positivity
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    simpa [a, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  let χFun (n : ℕ) (x : ℝ) : ℂ := ((χ (a n * x) : ℝ) : ℂ)
  let χ'Fun (n : ℕ) (x : ℝ) : ℂ := ((a n * deriv χ (a n * x) : ℝ) : ℂ)
  let χ''Fun (n : ℕ) (x : ℝ) : ℂ := ((a n ^ 2 * deriv (deriv χ) (a n * x) : ℝ) : ℂ)
  have hχ_supp (n : ℕ) : HasCompactSupport (χFun n) :=
    (χ.hasCompactSupport.comp_smul (ha_pos n).ne').comp_left Complex.ofReal_zero
  have hχ'_supp (n : ℕ) : HasCompactSupport (χ'Fun n) :=
    (((χ.hasCompactSupport.deriv).comp_smul (ha_pos n).ne').mul_left).comp_left
      Complex.ofReal_zero
  have hχ''_supp (n : ℕ) : HasCompactSupport (χ''Fun n) :=
    (((χ.hasCompactSupport.deriv.deriv).comp_smul (ha_pos n).ne').mul_left).comp_left
      Complex.ofReal_zero
  have hχ_sm (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (χFun n) :=
    Complex.ofRealCLM.contDiff.comp (hχ0.comp (contDiff_const.mul contDiff_id))
  have hχ'_sm (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (χ'Fun n) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hχ1.comp (contDiff_const.mul contDiff_id)))
  have hχ''_sm (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (χ''Fun n) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hχ2.comp (contDiff_const.mul contDiff_id)))
  let χS (n : ℕ) : 𝓢(ℝ, ℂ) := (hχ_supp n).toSchwartzMap (hχ_sm n)
  let χ'S (n : ℕ) : 𝓢(ℝ, ℂ) := (hχ'_supp n).toSchwartzMap (hχ'_sm n)
  let χ''S (n : ℕ) : 𝓢(ℝ, ℂ) := (hχ''_supp n).toSchwartzMap (hχ''_sm n)
  have hχ_der1 (n : ℕ) : (χ'S n : ℝ → ℂ) = fun x ↦ fderiv ℝ (χS n : ℝ → ℂ) x 1 := by
    ext x
    have hlin : HasDerivAt (fun y : ℝ ↦ a n * y) (a n) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (a n)
    have hd : HasDerivAt (fun y : ℝ ↦ χ (a n * y)) (deriv (χ : ℝ → ℝ) (a n * x) * a n) x :=
      ((hχ0.differentiable (by simp) (a n * x)).hasDerivAt).comp x hlin
    have hfd : HasFDerivAt (χFun n)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (Complex.ofRealCLM (deriv (χ : ℝ → ℝ) (a n * x) * a n))) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd
    change χ'Fun n x = fderiv ℝ (χFun n) x 1
    rw [hfd.fderiv]
    simp [χ'Fun, ContinuousLinearMap.smulRight_apply, mul_comm]
  have hχ_der2 (n : ℕ) : (χ''S n : ℝ → ℂ) = fun x ↦ fderiv ℝ (χ'S n : ℝ → ℂ) x 1 := by
    ext x
    have hlin : HasDerivAt (fun y : ℝ ↦ a n * y) (a n) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (a n)
    have h2 : HasDerivAt (fun y : ℝ ↦ deriv (χ : ℝ → ℝ) (a n * y))
        (deriv (deriv (χ : ℝ → ℝ)) (a n * x) * a n) x :=
      ((hχ1.differentiable (by simp) (a n * x)).hasDerivAt).comp x hlin
    have hd : HasDerivAt (fun y : ℝ ↦ a n * deriv (χ : ℝ → ℝ) (a n * y))
        (a n * (deriv (deriv (χ : ℝ → ℝ)) (a n * x) * a n)) x := h2.const_mul (a n)
    have hfd : HasFDerivAt (χ'Fun n)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (Complex.ofRealCLM (a n * (deriv (deriv (χ : ℝ → ℝ)) (a n * x) * a n)))) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd
    change χ''Fun n x = fderiv ℝ (χ'Fun n) x 1
    rw [hfd.fderiv]
    simp [χ''Fun, ContinuousLinearMap.smulRight_apply, sq, mul_assoc, mul_comm]
  obtain ⟨B₁, hB₁⟩ := hχ1.continuous.bounded_above_of_compact_support χ.hasCompactSupport.deriv
  obtain ⟨B₂, hB₂⟩ := hχ2.continuous.bounded_above_of_compact_support
    χ.hasCompactSupport.deriv.deriv
  let u_seq (n : ℕ) : H^{2}(ℝ, ℂ) := BesselPotentialSpace.smulLeftCLM 2 (χS n) u
  have hu_v0 (n : ℕ) :
      (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u_seq n) : ℝ → ℂ) =ᵐ[volume]
        fun x ↦ χFun n x * v₀ x :=
    ae_eq_mul_of_toTemperedDistribution_eq_smulLeftCLM (χS n) (by
      simp [u_seq, v₀, χS, BesselPotentialSpace.toDistr_smulLeftCLM])
  have hu_v2 (n : ℕ) : ((derivH 1 (derivH2To1 (u_seq n))).toLp : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ χ''Fun n x * v₀ x + 2 * χ'Fun n x * v₁ x + χFun n x * v₂ x := by
    have htd : ((derivH 1 (derivH2To1 (u_seq n))).toLp : 𝓢'(ℝ, ℂ)) =
        TemperedDistribution.smulLeftCLM ℂ (χ''S n : ℝ → ℂ) (v₀ : 𝓢'(ℝ, ℂ)) +
          (2 : ℂ) • TemperedDistribution.smulLeftCLM ℂ (χ'S n : ℝ → ℂ) (v₁ : 𝓢'(ℝ, ℂ)) +
          TemperedDistribution.smulLeftCLM ℂ (χS n : ℝ → ℂ) (v₂ : 𝓢'(ℝ, ℂ)) := by
      have hu_distr : (u_seq n).toDistr =
          TemperedDistribution.smulLeftCLM ℂ (χS n : ℝ → ℂ) u.toDistr :=
        BesselPotentialSpace.toDistr_smulLeftCLM (s := 2) (φ := χS n) u
      rw [toLp_derivH_one_toDistr, toDistr_derivH2To1, hu_distr,
        toTemperedDistribution_lineDerivOp_smulLeftCLM_sq (χS n) (χ'S n) (χ''S n)
          (hχ_der1 n) (hχ_der2 n)]
      have hv0 : u.toDistr = (v₀ : 𝓢'(ℝ, ℂ)) :=
        (toDistr_sobolevToLp2 (by norm_num) u).symm
      have hv1 : ∂_{(1 : ℝ)} u.toDistr = (v₁ : 𝓢'(ℝ, ℂ)) := by
        rw [← toDistr_derivH2To1 u,
          ← toDistr_sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) (derivH2To1 u)]
      have hv2 : ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} u.toDistr) = (v₂ : 𝓢'(ℝ, ℂ)) := by
        rw [← toDistr_derivH2To1 u, ← toLp_derivH_one_toDistr (derivH2To1 u)]
      rw [hv2, hv1, hv0]
    have hloc : LocallyIntegrable
        (fun x : ℝ ↦ χ''Fun n x * v₀ x + 2 * χ'Fun n x * v₁ x + χFun n x * v₂ x) volume :=
      ((((Lp.memLp v₀).locallyIntegrable one_le_two).continuous_smul
          (hχ''_sm n).continuous).add
        (((Lp.memLp v₁).locallyIntegrable one_le_two).continuous_smul
          (by fun_prop : Continuous fun x ↦ 2 * χ'Fun n x))).add
        (((Lp.memLp v₂).locallyIntegrable one_le_two).continuous_smul (hχ_sm n).continuous)
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hloc fun ψ ↦ ?_
    rw [htd, add_apply, add_apply, smul_apply,
      Lp.smulLeftCLM_toTemperedDistribution_apply (χ''S n).hasTemperateGrowth v₀ ψ,
      Lp.smulLeftCLM_toTemperedDistribution_apply (χ'S n).hasTemperateGrowth v₁ ψ,
      Lp.smulLeftCLM_toTemperedDistribution_apply (χS n).hasTemperateGrowth v₂ ψ]
    have hi1 : Integrable (fun x : ℝ ↦ ψ x * (χ''Fun n x * v₀ x)) volume := by
      have hm := ((SchwartzMap.smulLeftCLM ℂ (χ''S n : ℝ → ℂ) ψ).memLp 2 volume).integrable_mul
        (Lp.memLp v₀)
      refine hm.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.mul_apply,
        SchwartzMap.smulLeftCLM_apply_apply (χ''S n).hasTemperateGrowth, smul_eq_mul]
      change χ''Fun n x * ψ x * v₀ x = ψ x * (χ''Fun n x * v₀ x)
      ring
    have hi2 : Integrable (fun x : ℝ ↦ ψ x * (2 * χ'Fun n x * v₁ x)) volume := by
      have hm := (((2 : ℂ) • SchwartzMap.smulLeftCLM ℂ (χ'S n : ℝ → ℂ) ψ).memLp 2
        volume).integrable_mul (Lp.memLp v₁)
      refine hm.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.mul_apply, smul_apply,
        SchwartzMap.smulLeftCLM_apply_apply (χ'S n).hasTemperateGrowth, smul_eq_mul]
      change 2 * (χ'Fun n x * ψ x) * v₁ x = ψ x * (2 * χ'Fun n x * v₁ x)
      ring
    have hi3 : Integrable (fun x : ℝ ↦ ψ x * (χFun n x * v₂ x)) volume := by
      have hm := ((SchwartzMap.smulLeftCLM ℂ (χS n : ℝ → ℂ) ψ).memLp 2 volume).integrable_mul
        (Lp.memLp v₂)
      refine hm.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.mul_apply,
        SchwartzMap.smulLeftCLM_apply_apply (χS n).hasTemperateGrowth, smul_eq_mul]
      change χFun n x * ψ x * v₂ x = ψ x * (χFun n x * v₂ x)
      ring
    have hrhs : ∫ x : ℝ, ψ x • (χ''Fun n x * v₀ x + 2 * χ'Fun n x * v₁ x + χFun n x * v₂ x) =
        (∫ x : ℝ, ψ x * (χ''Fun n x * v₀ x)) +
          (∫ x : ℝ, ψ x * (2 * χ'Fun n x * v₁ x)) +
          (∫ x : ℝ, ψ x * (χFun n x * v₂ x)) := by
      have h12 : (∫ x : ℝ, ψ x * (χ''Fun n x * v₀ x) + ψ x * (2 * χ'Fun n x * v₁ x)) =
          (∫ x : ℝ, ψ x * (χ''Fun n x * v₀ x)) + (∫ x : ℝ, ψ x * (2 * χ'Fun n x * v₁ x)) :=
        integral_add hi1 hi2
      have h123 : (∫ x : ℝ, (ψ x * (χ''Fun n x * v₀ x) + ψ x * (2 * χ'Fun n x * v₁ x)) +
            ψ x * (χFun n x * v₂ x)) =
          (∫ x : ℝ, ψ x * (χ''Fun n x * v₀ x) + ψ x * (2 * χ'Fun n x * v₁ x)) +
            ∫ x : ℝ, ψ x * (χFun n x * v₂ x) :=
        integral_add (hi1.add hi2) hi3
      rw [← h12, ← h123]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [smul_eq_mul]
      ring
    rw [hrhs]
    simp only [smul_eq_mul]
    rw [← integral_const_mul]
    have heq2 : (∫ x : ℝ, 2 * (ψ x * ((χ'S n : ℝ → ℂ) x * v₁ x))) =
        ∫ x : ℝ, ψ x * (2 * χ'Fun n x * v₁ x) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        change 2 * (ψ x * (χ'Fun n x * v₁ x)) = _; ring)
    rw [heq2]
    rfl
  have hχ_one (x : ℝ) : ∀ᶠ n : ℕ in atTop, χFun n x = 1 := by
    have ht : Tendsto (fun n : ℕ ↦ a n * x) atTop (𝓝 0) := by
      simpa only [zero_mul] using ha_lim.mul_const x
    filter_upwards [ht.eventually χ.eventuallyEq_one] with n hn
    have hn' : χ (a n * x) = 1 := hn
    simp only [χFun, hn', Complex.ofReal_one]
  have hχ_bd (n : ℕ) (x : ℝ) : ‖χFun n x - 1‖ ≤ 1 := by
    have h01 : 0 ≤ χ (a n * x) ∧ χ (a n * x) ≤ 1 := ⟨χ.nonneg, χ.le_one⟩
    rw [show χFun n x - 1 = ((χ (a n * x) - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hdct (w : ℝ → ℂ) (hw : MemLp w 2 volume) :
      Tendsto (fun n ↦ eLpNorm (fun x : ℝ ↦ (χFun n x - 1) * w x) 2 volume) atTop (𝓝 0) := by
    have heq (n : ℕ) : eLpNorm (fun x : ℝ ↦ (χFun n x - 1) * w x) 2 volume =
        eLpNorm ((fun x : ℝ ↦ (χFun n x - 1) * w x) - (0 : ℝ → ℂ)) 2 volume := by
      rw [sub_zero]
    simp_rw [heq]
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := (1 : ℝ≥0))
      (f := fun n x ↦ (χFun n x - 1) * w x) (g := 0) ENNReal.ofNat_ne_top
      (Filter.Eventually.of_forall fun n ↦
        ((hχ_sm n).continuous.sub continuous_const).aestronglyMeasurable.mul
          hw.aestronglyMeasurable)
      hw (Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · rw [Pi.zero_apply, sub_zero, ENNReal.coe_one, one_mul, eNorm_mul, ← ofReal_norm]
      calc ENNReal.ofReal ‖χFun n x - 1‖ * ‖w x‖ₑ
          ≤ 1 * ‖w x‖ₑ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_one.mpr (hχ_bd n x))
            zero_le
        _ = ‖w x‖ₑ := one_mul _
    · refine tendsto_const_nhds.congr' ((hχ_one x).mono fun n hn ↦ ?_)
      simp [hn]
  have hstep1_w : Tendsto (fun n ↦ weightedL2Norm r (sobolevToLp2
      (by norm_num : (0 : ℝ) ≤ 2) (u_seq n - u))) atTop (𝓝 0) := by
    have heq (n : ℕ) :
        weightedL2Norm r (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u_seq n - u)) =
          eLpNorm (fun x : ℝ ↦ (χFun n x - 1) * (((|x| ^ r : ℝ) : ℂ) * v₀ x)) 2 volume := by
      rw [weightedL2Norm_real_apply]
      refine eLpNorm_congr_ae ?_
      filter_upwards [map_sub (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2)) (u_seq n) u ▸
        Lp.coeFn_sub (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u_seq n)) v₀,
        hu_v0 n] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
      ring
    simp_rw [heq]
    exact hdct _ hv₀_w
  have hstep1_v0 : Tendsto (fun n ↦ eLpNorm (sobolevToLp2
      (by norm_num : (0 : ℝ) ≤ 2) (u_seq n - u) : ℝ → ℂ) 2 volume) atTop (𝓝 0) := by
    have heq (n : ℕ) :
        eLpNorm (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u_seq n - u) : ℝ → ℂ)
            2 volume =
          eLpNorm (fun x : ℝ ↦ (χFun n x - 1) * v₀ x) 2 volume := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [map_sub (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2)) (u_seq n) u ▸
        Lp.coeFn_sub (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u_seq n)) v₀,
        hu_v0 n] with x h1 h2
      rw [h1, Pi.sub_apply, h2, sub_mul, one_mul]
    simp_rw [heq]
    exact hdct _ (Lp.memLp v₀)
  have hstep1_v2 : Tendsto (fun n ↦ eLpNorm ((derivH 1 (derivH2To1 (u_seq n - u))).toLp : ℝ → ℂ)
      2 volume) atTop (𝓝 0) := by
    have hB1_nn : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0)
    have hB2_nn : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 0)
    have hm_t2 := tendsto_eLpNorm_mul_of_norm_le (c := fun n ↦ a n ^ 2 * B₂)
      (fun n ↦ mul_nonneg (sq_nonneg _) hB2_nn) (by simpa using (ha_lim.pow 2).mul_const B₂)
      (fun n ↦ (hχ''_sm n).continuous.aestronglyMeasurable) (fun n x ↦ by
        simp only [χ''Fun, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (sq_nonneg (a n))]
        exact mul_le_mul_of_nonneg_left (hB₂ _) (sq_nonneg _)) v₀
    have hm_t1 := tendsto_eLpNorm_mul_of_norm_le (c := fun n ↦ 2 * (a n * B₁))
      (fun n ↦ by positivity) (by simpa using (ha_lim.mul_const B₁).const_mul 2)
      (fun n ↦ (by fun_prop : Continuous fun x ↦ 2 * χ'Fun n x).aestronglyMeasurable)
      (fun n x ↦ by
        have h1 : ‖χ'Fun n x‖ ≤ a n * B₁ := by
          simp only [χ'Fun, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (ha_pos n)]
          exact mul_le_mul_of_nonneg_left (hB₁ _) (ha_pos n).le
        rw [norm_mul, Complex.norm_ofNat]
        linarith) v₁
    have hm_t0 := hdct _ (Lp.memLp v₂)
    have hsum_le (n : ℕ) :
        eLpNorm ((derivH 1 (derivH2To1 (u_seq n - u))).toLp : ℝ → ℂ) 2 volume ≤
          eLpNorm (fun x : ℝ ↦ χ''Fun n x * v₀ x) 2 volume +
            eLpNorm (fun x : ℝ ↦ 2 * χ'Fun n x * v₁ x) 2 volume +
            eLpNorm (fun x : ℝ ↦ (χFun n x - 1) * v₂ x) 2 volume := by
      have hae : ((derivH 1 (derivH2To1 (u_seq n - u))).toLp : ℝ → ℂ) =ᵐ[volume]
          (fun x ↦ χ''Fun n x * v₀ x) + (fun x ↦ 2 * χ'Fun n x * v₁ x) +
            (fun x ↦ (χFun n x - 1) * v₂ x) := by
        have hm1 : (derivH 1 (derivH2To1 (u_seq n - u))).toLp =
            (derivH 1 (derivH2To1 (u_seq n))).toLp - v₂ := by
          have hsub : derivH 1 (derivH2To1 (u_seq n - u)) =
              derivH 1 (derivH2To1 (u_seq n)) - derivH 1 (derivH2To1 u) := by
            apply BesselPotentialSpace.ext
            simp only [derivH_toDistr, toDistr_derivH2To1, BesselPotentialSpace.toDistr_sub]
            exact map_sub ((LineDeriv.lineDerivOpCLM ℂ 𝓢'(ℝ, ℂ) (1 : ℝ)).comp
              (LineDeriv.lineDerivOpCLM ℂ 𝓢'(ℝ, ℂ) (1 : ℝ))) (u_seq n).toDistr u.toDistr
          rw [hsub, BesselPotentialSpace.toLp_sub]
        filter_upwards [hm1 ▸ Lp.coeFn_sub (derivH 1 (derivH2To1 (u_seq n))).toLp v₂,
          hu_v2 n] with x h1 h2
        rw [h1, Pi.sub_apply, h2]
        simp only [Pi.add_apply]
        ring
      rw [eLpNorm_congr_ae hae]
      have h12 :
          eLpNorm ((fun x : ℝ ↦ χ''Fun n x * v₀ x) + (fun x : ℝ ↦ 2 * χ'Fun n x * v₁ x)) 2 volume ≤
            eLpNorm (fun x : ℝ ↦ χ''Fun n x * v₀ x) 2 volume +
              eLpNorm (fun x : ℝ ↦ 2 * χ'Fun n x * v₁ x) 2 volume :=
        eLpNorm_add_le one_le_two
      exact (eLpNorm_add_le one_le_two).trans (add_le_add_left h12 _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
      hsum_le
    simpa using (hm_t2.add hm_t1).add hm_t0
  have hstep1_H2 : Tendsto u_seq atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle (n : ℕ) : ‖u_seq n - u‖ ≤
        (eLpNorm (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2)
          (u_seq n - u) : ℝ → ℂ) 2 volume).toReal +
          ((2 * Real.pi) ^ 2)⁻¹ *
            (eLpNorm ((derivH 1 (derivH2To1 (u_seq n - u))).toLp : ℝ → ℂ) 2 volume).toReal := by
      rw [← BesselPotentialSpace.norm_toLp_eq, sobolevTwo_toLp_eq_sub]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity), Lp.norm_def, Lp.norm_def]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ norm_nonneg _) hle
    have h0 := (ENNReal.tendsto_toReal (by simp)).comp hstep1_v0
    have h2 := ((ENNReal.tendsto_toReal (by simp)).comp hstep1_v2).const_mul
      (((2 * Real.pi) ^ 2)⁻¹)
    simpa using h0.add h2
  have hstep2 (n : ℕ) : ∃ ψ : 𝓢(ℝ, ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM 2 2 ψ - u_seq n‖ < a n ∧
      weightedL2Norm r (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2)
        (SchwartzMap.toBesselPotentialSpaceCLM 2 2 ψ - u_seq n)) < ENNReal.ofReal (a n) := by
    refine exists_mollifier_tendsto_h2_weighted hr₀ (u_seq n) (R := 2 * ((n : ℝ) + 1))
      (by positivity) ?_ (a n) (ha_pos n)
    filter_upwards [hu_v0 n] with x hx hxR
    rw [hx]
    have hgt : χ.rOut ≤ dist (a n * x) 0 := by
      simp only [mem_closedBall, dist_zero_right, not_le, Real.norm_eq_abs] at hxR
      rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (ha_pos n)]
      have hmul : a n * (2 * ((n : ℝ) + 1)) = 2 := by simp only [a]; field_simp
      change (2 : ℝ) ≤ a n * |x|
      linarith [mul_lt_mul_of_pos_left hxR (ha_pos n)]
    simp [χFun, χ.zero_of_le_dist hgt]
  choose φ hφ1 hφ2 using hstep2
  refine ⟨φ, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ha_lim.add (tendsto_iff_norm_sub_tendsto_zero.1 hstep1_H2))
      (fun _ ↦ norm_nonneg _) fun n ↦
      (norm_sub_le_norm_sub_add_norm_sub _ (u_seq n) _).trans (add_le_add_left (hφ1 n).le _)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Function.comp_def, ENNReal.ofReal_zero, zero_add] using
        ((ENNReal.continuous_ofReal.tendsto 0).comp ha_lim).add hstep1_w)
      (fun _ ↦ zero_le) fun n ↦ ?_
    calc weightedL2Norm r (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2)
            (SchwartzMap.toBesselPotentialSpaceCLM 2 2 (φ n) - u))
        = weightedL2Norm r (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2)
            (SchwartzMap.toBesselPotentialSpaceCLM 2 2 (φ n) - u_seq n) +
            sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u_seq n - u)) := by
            rw [← map_add, sub_add_sub_cancel]
      _ ≤ ENNReal.ofReal (a n) +
            weightedL2Norm r (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u_seq n - u)) :=
          (weightedL2Norm_add_le r _ _).trans (add_le_add_left (hφ2 n).le _)

/-- **Non-vacuity witness** for `H²(ℝ, ℂ) ∩ L²(|x|^{2r} dx)` (`r ≥ 0`). -/
theorem exists_nonvanishing_h2_weighted {r : ℝ} (hr : 0 ≤ r) :
    ∃ u : H^{2}(ℝ, ℂ), u ≠ 0 ∧
      weightedL2Norm r (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u) ≠ 0 ∧
      weightedL2Norm r (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u) < ∞ := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
  refine ⟨SchwartzMap.toBesselPotentialSpaceCLM 2 2 g, ?_, ?_, ?_⟩
  · intro h0
    have hlp : g.toLp 2 = (0 : Lp ℂ 2 volume) := by
      rw [← sobolevToLp2_toBesselPotentialSpaceCLM (by norm_num : (0 : ℝ) ≤ 2) g, h0, map_zero]
    exact weightedL2Norm_gaussian_ne_zero (E := ℝ) r (by rw [hlp, weightedL2Norm_zero])
  · rw [sobolevToLp2_toBesselPotentialSpaceCLM]
    exact weightedL2Norm_gaussian_ne_zero (E := ℝ) r
  · rw [sobolevToLp2_toBesselPotentialSpaceCLM]
    exact weightedL2Norm_gaussian_lt_top (E := ℝ) hr

end WeightedDensity

end WeightedSobolev
