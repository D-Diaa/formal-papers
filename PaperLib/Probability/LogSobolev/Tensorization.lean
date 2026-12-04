module

public import PaperLib.Probability.LogSobolev.Entropy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Probability.Concentration.Poincare.LogSobolev

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Transport, Hilbert Product Tensorization, and Optimal Constants for Log-Sobolev Inequalities

This module develops the functorial transport theory, finite Hilbert product tensorization, and
optimal constant calculus for `MeasureTheory.Measure.LogSobolevInequality` on real normed spaces,
mirroring `TauCeti.Probability.Concentration.Poincare.{Transport,Tensorization,Constant}`:

1. **Mass obstruction and degenerate carriers**: no measure with `0 < (μ univ).toReal < 1`
   satisfies `LogSobolevInequality μ C`; the zero measure and any probability measure on a
   subsingleton space satisfy `LogSobolevInequality μ C` for all `C : ℝ`; on a nontrivial Borel
   normed space, `(Measure.dirac x₀).LogSobolevInequality C ↔ 0 ≤ C`.
2. **Transport covariance**: invariance of `LogSobolevInequality μ C` under linear isometry
   equivalences (`e : E ≃ₗᵢ[ℝ] F`), translations (`· + a`), and negation (`- ·`), exact scaling
   under nonzero dilations (`a • ·`), and pushforward contraction `C ↦ L² * C` along smooth
   `L`-Lipschitz (or uniformly `‖Dφ‖ ≤ L` bounded) maps and continuous linear operators
   `T : E →L[ℝ] F`.
3. **Pythagorean gradient identity on finite `PiLp 2` products**: for every continuous linear
   functional `L : StrongDual ℝ (PiLp 2 E)` and every Fréchet-differentiable `f : PiLp 2 E → ℝ`,
   `‖fderiv ℝ f x‖ ^ 2 = ∑ i, ‖fderiv ℝ (fun y ↦ f (WithLp.toLp 2 (Function.update x.ofLp i y)))`
   `(x i)‖ ^ 2`.
4. **Finite Hilbert product tensorization and marginals**: every marginal `μ i` of a `PiLp 2`
   product inherits `LogSobolevInequality`, and conversely a finite `PiLp 2` product of probability
   measures with constants `C i ≤ C` satisfies `LogSobolevInequality` with constant `C` (and with
   `Finset.univ.sup C`), proved directly from `MeasureTheory.Measure.entropy_pi_le`.
5. **Optimal logarithmic Sobolev constant (`logSobolevConstant`)**: closed-ray equivalence
   `logSobolevConstant μ ≤ C ↔ μ.LogSobolevInequality C`, transport invariances, and exact product
   tensorization
   `logSobolevConstant ((Measure.pi μ).map (WithLp.toLp 2)) = ⨆ i, logSobolevConstant (μ i)`.
6. **Domain-authentic `[Nontrivial]` witnesses**: explicit probability measures on `ℝ` and
   `EuclideanSpace ℝ (Fin 2)` witnessing `LogSobolevInequality` and its failure.

## Main declarations

* `MeasureTheory.Measure.not_logSobolevInequality_of_toReal_measure_univ_lt_one`,
  `MeasureTheory.Measure.logSobolevInequality_zero`,
  `MeasureTheory.Measure.logSobolevInequality_of_subsingleton`,
  `MeasureTheory.Measure.logSobolevInequality_dirac_iff`: degenerate and point-mass criteria.
* `MeasureTheory.Measure.LogSobolevInequality.map_linearIsometryEquiv`,
  `MeasureTheory.Measure.logSobolevInequality_map_linearIsometryEquiv_iff`,
  `MeasureTheory.Measure.LogSobolevInequality.map_add_right`,
  `MeasureTheory.Measure.logSobolevInequality_map_add_right_iff`,
  `MeasureTheory.Measure.LogSobolevInequality.map_add_left`,
  `MeasureTheory.Measure.logSobolevInequality_map_add_left_iff`,
  `MeasureTheory.Measure.LogSobolevInequality.map_neg`,
  `MeasureTheory.Measure.logSobolevInequality_map_neg_iff`,
  `MeasureTheory.Measure.logSobolevInequality_map_smul_iff`,
  `MeasureTheory.Measure.LogSobolevInequality.map_of_contDiff_norm_fderiv_le`,
  `MeasureTheory.Measure.LogSobolevInequality.map_of_contDiff_lipschitzWith`,
  `MeasureTheory.Measure.LogSobolevInequality.map_continuousLinearMap`: pushforward covariance.
* `PiLp.norm_sq_strongDual_eq_sum`, `PiLp.norm_fderiv_sq_eq_sum_update`,
  `PiLp.norm_fderiv_sq_eq_sum_update_of_contDiff`: Pythagorean operator-norm decomposition on
  finite Hilbert products.
* `MeasureTheory.Measure.LogSobolevInequality.of_piLp`,
  `MeasureTheory.Measure.LogSobolevInequality.piLp`,
  `MeasureTheory.Measure.LogSobolevInequality.piLp_of_le`,
  `MeasureTheory.Measure.LogSobolevInequality.piLp_sup`: marginals and Hilbert tensorization.
* `MeasureTheory.Measure.logSobolevConstant`, `MeasureTheory.Measure.logSobolevConstant_def`,
  `MeasureTheory.Measure.LogSobolevInequality.logSobolevConstant_le`,
  `MeasureTheory.Measure.le_logSobolevConstant`,
  `MeasureTheory.Measure.logSobolevConstant_lt_iff`,
  `MeasureTheory.Measure.logSobolevConstant_le_iff`,
  `MeasureTheory.Measure.logSobolevConstant_eq_top_iff`,
  `MeasureTheory.Measure.logSobolevConstant_dirac`,
  `MeasureTheory.Measure.logSobolevConstant_map_linearIsometryEquiv`,
  `MeasureTheory.Measure.logSobolevConstant_map_add_right`,
  `MeasureTheory.Measure.logSobolevConstant_map_neg`,
  `MeasureTheory.Measure.logSobolevConstant_le_piLp`,
  `MeasureTheory.Measure.logSobolevConstant_piLp`,
  `MeasureTheory.Measure.logSobolevConstant_piLp_empty`: optimal logarithmic Sobolev constant.
* `MeasureTheory.Measure.exists_nontrivial_logSobolevInequality_piLp_and_not`: `[Nontrivial]`
  positive and negative witnesses.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal

namespace MeasureTheory.Measure

/-! ### Mass obstruction, degenerate spaces, and Dirac point masses -/

section DegenerateAndDirac

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- No measure with `0 < (μ univ).toReal < 1` satisfies a logarithmic Sobolev inequality for any
real constant `C`. -/
theorem not_logSobolevInequality_of_toReal_measure_univ_lt_one {μ : Measure E}
    (hpos : 0 < (μ Set.univ).toReal) (hlt : (μ Set.univ).toReal < 1) (C : ℝ) :
    ¬ LogSobolevInequality μ C := fun h ↦ by
  rcases h.toReal_measure_univ_eq_zero_or_one_le with h0 | h1
  · exact hpos.ne' h0
  · exact not_le_of_gt hlt h1

/-- The zero measure satisfies the logarithmic Sobolev inequality for every real constant `C`. -/
@[simp]
theorem logSobolevInequality_zero (C : ℝ) :
    LogSobolevInequality (0 : Measure E) C := by
  rw [LogSobolevInequality_def]
  intro _ _ _ _ _
  simp [entropy_def]

/-- Every probability measure on a subsingleton normed space satisfies the logarithmic Sobolev
inequality for every real constant `C`. -/
theorem logSobolevInequality_of_subsingleton [Subsingleton E] (μ : Measure E)
    [IsProbabilityMeasure μ] (C : ℝ) : LogSobolevInequality μ C := by
  rw [LogSobolevInequality_def]
  intro f _ _ _ _
  have hconst : (fun x : E ↦ f x ^ 2) = fun _ ↦ f 0 ^ 2 :=
    funext fun x ↦ by rw [Subsingleton.elim x 0]
  have hdf0 : ∀ x : E, fderiv ℝ f x = 0 := fun x ↦ by
    ext v
    rw [Subsingleton.elim v 0, map_zero, zero_apply]
  rw [hconst, entropy_const]
  simp [hdf0]

/-- On a nontrivial Borel normed space, the Dirac measure `Measure.dirac x₀` satisfies
`LogSobolevInequality` with constant `C` if and only if `0 ≤ C`. -/
@[simp]
theorem logSobolevInequality_dirac_iff [BorelSpace E] [Nontrivial E] (x₀ : E) {C : ℝ} :
    LogSobolevInequality (Measure.dirac x₀) C ↔ 0 ≤ C := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    obtain ⟨L, hLnorm, _⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
    have hL : ContDiff ℝ ∞ (L : E → ℝ) := L.contDiff
    have hLd (x : E) : ‖fderiv ℝ (L : E → ℝ) x‖ = 1 := by
      rw [L.fderiv, hLnorm]
    have hmem : MemLp (fun x ↦ ‖fderiv ℝ (L : E → ℝ) x‖) 2 (Measure.dirac x₀) := by
      simp_rw [hLd]
      exact memLp_const 1
    have h2 : Integrable (fun x ↦ L x ^ 2) (Measure.dirac x₀) :=
      integrable_dirac (by simp)
    have h2log : Integrable (fun x ↦ L x ^ 2 * Real.log (L x ^ 2)) (Measure.dirac x₀) :=
      integrable_dirac (eNorm_lt_top)
    have happly := h.apply L hL hmem h2 h2log
    simp only [entropy_dirac, hLd, one_pow, integral_dirac, mul_one] at happly
    linarith
  · intro hC
    rw [LogSobolevInequality_def]
    intro f _ _ _ _
    rw [entropy_dirac]
    exact mul_nonneg (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _)

end DegenerateAndDirac

/-! ### Transport covariance along isometries, affine maps, and smooth Lipschitz maps -/

section Transport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  {μ : Measure E} {C : ℝ}

/-- Push a logarithmic Sobolev inequality forward along a smooth measurable embedding that preserves
the operator norm of the derivative of every test function. -/
private theorem LogSobolevInequality.map_of_norm_fderiv_comp (h : LogSobolevInequality μ C)
    {φ : E → F} (hφ : MeasurableEmbedding φ) (hφs : ContDiff ℝ ∞ φ)
    (hφd : ∀ (f : F → ℝ) (x : E), ‖fderiv ℝ (fun y ↦ f (φ y)) x‖ = ‖fderiv ℝ f (φ x)‖) :
    LogSobolevInequality (μ.map φ) C := by
  rw [LogSobolevInequality_def]
  intro f hf hdf hf2 hf2log
  have hg : ContDiff ℝ ∞ (fun x ↦ f (φ x)) := hf.comp hφs
  have hdg : MemLp (fun x ↦ ‖fderiv ℝ (fun y ↦ f (φ y)) x‖) 2 μ := by
    simp only [hφd]
    exact hφ.memLp_map_measure_iff.1 hdf
  have hg2 : Integrable (fun x ↦ f (φ x) ^ 2) μ := hφ.integrable_map_iff.1 hf2
  have hg2log : Integrable (fun x ↦ f (φ x) ^ 2 * Real.log (f (φ x) ^ 2)) μ :=
    hφ.integrable_map_iff.1 hf2log
  rw [entropy_map hφ, hφ.integral_map]
  calc
    μ.entropy (fun x ↦ f (φ x) ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ (fun y ↦ f (φ y)) x‖ ^ 2 ∂μ :=
      h.apply _ hg hdg hg2 hg2log
    _ = 2 * C * ∫ x, ‖fderiv ℝ f (φ x)‖ ^ 2 ∂μ := by simp only [hφd]

section LinearIsometryEquiv

variable [BorelSpace E] [BorelSpace F]

/-- Pushing a measure forward along a linear isometry equivalence preserves the logarithmic Sobolev
inequality with the exact same constant `C`. -/
theorem LogSobolevInequality.map_linearIsometryEquiv (h : LogSobolevInequality μ C)
    (e : E ≃ₗᵢ[ℝ] F) : LogSobolevInequality (μ.map e) C :=
  h.map_of_norm_fderiv_comp e.toHomeomorph.measurableEmbedding e.contDiff fun f x ↦ by
    have := e.toContinuousLinearEquiv.comp_right_fderiv (𝕜 := ℝ) (f := f) (x := x)
    simp only [Function.comp_def, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at this
    rw [this]
    exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ e

/-- The logarithmic Sobolev inequality with constant `C` is invariant under pushing the measure
forward along a linear isometry equivalence. -/
@[simp]
theorem logSobolevInequality_map_linearIsometryEquiv_iff (e : E ≃ₗᵢ[ℝ] F) :
    LogSobolevInequality (μ.map e) C ↔ LogSobolevInequality μ C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_linearIsometryEquiv e⟩
  have h' := h.map_linearIsometryEquiv e.symm
  rwa [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    LinearIsometryEquiv.symm_comp_self, Measure.map_id] at h'

end LinearIsometryEquiv

section AffineSymmetries

variable [BorelSpace E]

/-- Translating a measure on the right preserves the logarithmic Sobolev inequality with the same
constant `C`. -/
theorem LogSobolevInequality.map_add_right (h : LogSobolevInequality μ C) (a : E) :
    LogSobolevInequality (μ.map (· + a)) C :=
  h.map_of_norm_fderiv_comp (Homeomorph.addRight a).measurableEmbedding
    (contDiff_id.add contDiff_const) fun f x ↦ by rw [fderiv_comp_add_right]

/-- The logarithmic Sobolev inequality with constant `C` is invariant under right translation. -/
@[simp]
theorem logSobolevInequality_map_add_right_iff (a : E) :
    LogSobolevInequality (μ.map (· + a)) C ↔ LogSobolevInequality μ C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_add_right a⟩
  have h' := h.map_add_right (-a)
  have hcancel : ((· + -a) ∘ (· + a) : E → E) = id :=
    funext fun x ↦ add_neg_cancel_right x a
  rwa [Measure.map_map (measurable_add_const _) (measurable_add_const _),
    hcancel, Measure.map_id] at h'

/-- Translating a measure on the left preserves the logarithmic Sobolev inequality with the same
constant `C`. -/
theorem LogSobolevInequality.map_add_left (h : LogSobolevInequality μ C) (a : E) :
    LogSobolevInequality (μ.map (a + ·)) C := by
  simpa only [add_comm a] using h.map_add_right a

/-- The logarithmic Sobolev inequality with constant `C` is invariant under left translation. -/
@[simp]
theorem logSobolevInequality_map_add_left_iff (a : E) :
    LogSobolevInequality (μ.map (a + ·)) C ↔ LogSobolevInequality μ C := by
  simpa only [add_comm a] using logSobolevInequality_map_add_right_iff (μ := μ) (C := C) a

/-- Negating a measure preserves the logarithmic Sobolev inequality with the same constant `C`. -/
theorem LogSobolevInequality.map_neg (h : LogSobolevInequality μ C) :
    LogSobolevInequality (μ.map fun x : E ↦ -x) C := by
  have hsmul := h.map_smul (a := (-1 : ℝ))
  simpa only [neg_one_smul, neg_sq, one_pow, one_mul] using hsmul

/-- The logarithmic Sobolev inequality with constant `C` is invariant under negation. -/
@[simp]
theorem logSobolevInequality_map_neg_iff :
    LogSobolevInequality (μ.map fun x : E ↦ -x) C ↔ LogSobolevInequality μ C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_neg⟩
  have h' := h.map_neg
  have hcancel : ((fun x : E ↦ -x) ∘ (fun x : E ↦ -x)) = id := funext neg_neg
  rwa [Measure.map_map measurable_neg measurable_neg, hcancel, Measure.map_id] at h'

/-- For a nonzero dilation factor `a ≠ 0`, `μ.map (a • ·)` satisfies `LogSobolevInequality` with
constant `a ^ 2 * C` if and only if `μ` satisfies `LogSobolevInequality` with constant `C`. -/
theorem logSobolevInequality_map_smul_iff {a : ℝ} (ha : a ≠ 0) :
    LogSobolevInequality (μ.map (fun x : E ↦ a • x)) (a ^ 2 * C) ↔ LogSobolevInequality μ C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_smul⟩
  have h' := h.map_smul (a := a⁻¹)
  have hcancel : ((fun x : E ↦ a⁻¹ • x) ∘ (fun x : E ↦ a • x)) = id :=
    funext fun x ↦ by simp [smul_smul, inv_mul_cancel₀ ha]
  have hconst : a⁻¹ ^ 2 * (a ^ 2 * C) = C := by field_simp
  rwa [Measure.map_map (measurable_const_smul _) (measurable_const_smul _),
    hcancel, Measure.map_id, hconst] at h'

end AffineSymmetries

section SmoothLipschitz

variable [BorelSpace E] [BorelSpace F]

/-- **Smooth Lipschitz pushforward covariance (derivative-bound form)**: pushing a measure
satisfying `LogSobolevInequality μ C` (`0 ≤ C`) forward along a smooth map `φ : E → F` with
`∀ x, ‖fderiv ℝ φ x‖ ≤ L` yields `LogSobolevInequality (μ.map φ) (L ^ 2 * C)`. -/
theorem LogSobolevInequality.map_of_contDiff_norm_fderiv_le (h : LogSobolevInequality μ C)
    (hC : 0 ≤ C) {φ : E → F} {L : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφd : ∀ x, ‖fderiv ℝ φ x‖ ≤ L) :
    LogSobolevInequality (μ.map φ) (L ^ 2 * C) := by
  rw [LogSobolevInequality_def]
  intro f hf hdf hf2 hf2log
  have hφm : Measurable φ := hφ.continuous.measurable
  have hg : ContDiff ℝ ∞ (f ∘ φ) := hf.comp hφ
  have hg_deriv_le (x : E) : ‖fderiv ℝ (f ∘ φ) x‖ ≤ L * ‖fderiv ℝ f (φ x)‖ := by
    rw [fderiv_comp x (hf.differentiable (by simp) _) (hφ.differentiable (by simp) _)]
    calc
      ‖(fderiv ℝ f (φ x)).comp (fderiv ℝ φ x)‖ ≤ ‖fderiv ℝ f (φ x)‖ * ‖fderiv ℝ φ x‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ f (φ x)‖ * L :=
        mul_le_mul_of_nonneg_left (hφd x) (norm_nonneg _)
      _ = L * ‖fderiv ℝ f (φ x)‖ := mul_comm _ _
  have hdf_comp : MemLp (fun x ↦ ‖fderiv ℝ f (φ x)‖) 2 μ :=
    hdf.comp_of_map hφm.aemeasurable
  have hdg : MemLp (fun x ↦ ‖fderiv ℝ (f ∘ φ) x‖) 2 μ :=
    (hdf_comp.const_mul L).mono' (hg.continuous_fderiv (by simp)).norm.aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hg_deriv_le x)
  have hg2 : Integrable (fun x ↦ (f ∘ φ) x ^ 2) μ := hf2.comp_measurable hφm
  have hg2log : Integrable (fun x ↦ (f ∘ φ) x ^ 2 * Real.log ((f ∘ φ) x ^ 2)) μ :=
    hf2log.comp_measurable hφm
  have hent_eq : (μ.map φ).entropy (fun y ↦ f y ^ 2) = μ.entropy (fun x ↦ (f ∘ φ) x ^ 2) :=
    Measure.entropy_map_of_aestronglyMeasurable hφm.aemeasurable hf2.aestronglyMeasurable
      hf2log.aestronglyMeasurable
  have henergy_le : ∫ x, ‖fderiv ℝ (f ∘ φ) x‖ ^ 2 ∂μ ≤
      L ^ 2 * ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂(μ.map φ) := by
    calc
      ∫ x, ‖fderiv ℝ (f ∘ φ) x‖ ^ 2 ∂μ
          ≤ ∫ x, L ^ 2 * ‖fderiv ℝ f (φ x)‖ ^ 2 ∂μ := by
            refine integral_mono hdg.integrable_sq (hdf_comp.integrable_sq.const_mul (L ^ 2))
              fun x ↦ ?_
            have hsq := pow_le_pow_left₀ (norm_nonneg _) (hg_deriv_le x) 2
            simpa only [mul_pow] using hsq
      _ = L ^ 2 * ∫ x, ‖fderiv ℝ f (φ x)‖ ^ 2 ∂μ := integral_const_mul _ _
      _ = L ^ 2 * ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂(μ.map φ) := by
            rw [integral_map hφm.aemeasurable hdf.integrable_sq.aestronglyMeasurable]
  calc
    (μ.map φ).entropy (fun y ↦ f y ^ 2) = μ.entropy (fun x ↦ (f ∘ φ) x ^ 2) := hent_eq
    _ ≤ 2 * C * ∫ x, ‖fderiv ℝ (f ∘ φ) x‖ ^ 2 ∂μ := h.apply (f ∘ φ) hg hdg hg2 hg2log
    _ ≤ 2 * C * (L ^ 2 * ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂(μ.map φ)) :=
      mul_le_mul_of_nonneg_left henergy_le (by linarith)
    _ = 2 * (L ^ 2 * C) * ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂(μ.map φ) := by ring

/-- **Smooth Lipschitz pushforward covariance**: pushing a measure satisfying
`LogSobolevInequality μ C` (`0 ≤ C`) forward along a smooth `L`-Lipschitz map `φ : E → F` yields
`LogSobolevInequality (μ.map φ) ((L : ℝ) ^ 2 * C)`. -/
theorem LogSobolevInequality.map_of_contDiff_lipschitzWith (h : LogSobolevInequality μ C)
    (hC : 0 ≤ C) {φ : E → F} {L : ℝ≥0} (hφ : ContDiff ℝ ∞ φ) (hφL : LipschitzWith L φ) :
    LogSobolevInequality (μ.map φ) ((L : ℝ) ^ 2 * C) :=
  h.map_of_contDiff_norm_fderiv_le hC hφ fun _ ↦ norm_fderiv_le_of_lipschitz ℝ hφL

/-- Pushing a measure satisfying `LogSobolevInequality μ C` (`0 ≤ C`) forward along a continuous
linear map `T : E →L[ℝ] F` yields `LogSobolevInequality (μ.map T) (‖T‖ ^ 2 * C)`. -/
theorem LogSobolevInequality.map_continuousLinearMap (h : LogSobolevInequality μ C)
    (hC : 0 ≤ C) (T : E →L[ℝ] F) :
    LogSobolevInequality (μ.map T) (‖T‖ ^ 2 * C) :=
  h.map_of_contDiff_norm_fderiv_le hC T.contDiff fun _ ↦ by rw [T.fderiv]

end SmoothLipschitz

end Transport

end MeasureTheory.Measure

/-! ### Pythagorean decomposition of dual operator norms on finite `PiLp 2` products -/

namespace PiLp

section Pythagoras

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)]

/-- **Pythagorean dual-norm identity on finite Hilbert products**: for every continuous linear
functional `L : StrongDual ℝ (PiLp 2 E)`, its squared operator norm decomposes as the sum of the
squared norms of its restrictions to the coordinate inclusions `PiLp.single 2 i`. -/
theorem norm_sq_strongDual_eq_sum (L : StrongDual ℝ (PiLp 2 E)) :
    ‖L‖ ^ 2 = ∑ i, ‖L.comp ((PiLp.continuousLinearEquiv 2 ℝ E).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℝ E i))‖ ^ 2 := by
  let w : PiLp 2 E := (InnerProductSpace.toDual ℝ (PiLp 2 E)).symm L
  have hLw : ‖L‖ = ‖w‖ := ((InnerProductSpace.toDual ℝ (PiLp 2 E)).symm.norm_map L).symm
  have hcoord (i : ι) :
      L.comp ((PiLp.continuousLinearEquiv 2 ℝ E).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.single ℝ E i)) =
        InnerProductSpace.toDual ℝ (E i) (w i) := by
    ext u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.coe_symm_continuousLinearEquiv, ContinuousLinearMap.single_apply, PiLp.toLp_single,
      InnerProductSpace.toDual_apply_apply]
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := PiLp 2 E) (y := L)]
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [w]
    · intro j _ hj
      rw [PiLp.single_eq_of_ne 2 hj, inner_zero_right]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hLw, PiLp.norm_sq_eq_of_L2 E w]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcoord i, LinearIsometryEquiv.norm_map]

/-- **Pythagorean gradient norm identity on finite `PiLp 2` products**: at any point `x` where
`f : PiLp 2 E → ℝ` is Fréchet differentiable, the squared operator norm `‖fderiv ℝ f x‖ ^ 2`
equals the sum over coordinates `i` of the squared slice derivative norms at `x i`. -/
theorem norm_fderiv_sq_eq_sum_update {f : PiLp 2 E → ℝ} {x : PiLp 2 E}
    (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ f x‖ ^ 2 =
      ∑ i, ‖fderiv ℝ (fun y ↦ f (WithLp.toLp 2 (Function.update x.ofLp i y))) (x i)‖ ^ 2 := by
  have hgrad : ‖fderiv ℝ f x‖ ^ 2 = ∑ i, ‖gradient f x i‖ ^ 2 := by
    rw [← TauCeti.norm_gradient_eq_norm_fderiv, PiLp.norm_sq_eq_of_L2 E]
  rw [hgrad]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hupd : WithLp.toLp 2 (Function.update x.ofLp i (x i)) = x := by
    ext j
    simp
  have hf' : DifferentiableAt ℝ f (WithLp.toLp 2 (Function.update x.ofLp i (x i))) := by
    rwa [hupd]
  have hnorm := PiLp.norm_fderiv_update f x.ofLp i (x i) hf'
  rw [hupd] at hnorm
  rw [hnorm]

/-- **Pythagorean gradient norm identity for `C¹` functions on finite `PiLp 2` products**. -/
theorem norm_fderiv_sq_eq_sum_update_of_contDiff {f : PiLp 2 E → ℝ} (hf : ContDiff ℝ 1 f)
    (x : PiLp 2 E) :
    ‖fderiv ℝ f x‖ ^ 2 =
      ∑ i, ‖fderiv ℝ (fun y ↦ f (WithLp.toLp 2 (Function.update x.ofLp i y))) (x i)‖ ^ 2 :=
  norm_fderiv_sq_eq_sum_update (hf.differentiable one_ne_zero x)

end Pythagoras

end PiLp

/-! ### Marginals, finite Hilbert product tensorization, and optimal constants -/

namespace MeasureTheory.Measure

section Marginals

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, MeasurableSpace (E i)]
  [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]

/-- Every marginal `μ i` of a finite `PiLp 2` product of probability measures inherits the
logarithmic Sobolev inequality with the exact same constant `C`. -/
theorem LogSobolevInequality.of_piLp {μ : ∀ i, Measure (E i)}
    [∀ i, IsProbabilityMeasure (μ i)] {C : ℝ}
    (h : LogSobolevInequality ((Measure.pi μ).map (WithLp.toLp 2)) C) (i : ι) :
    LogSobolevInequality (μ i) C := by
  classical
  let ρ := (Measure.pi μ).map (WithLp.toLp 2)
  let q := (PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i)
  have hm : MeasurePreserving q ρ (μ i) := by
    refine ⟨q.continuous.measurable, ?_⟩
    dsimp only [ρ]
    rw [Measure.map_map q.continuous.measurable (WithLp.measurable_toLp 2 _)]
    exact (measurePreserving_eval μ i).map_eq
  rw [LogSobolevInequality_def]
  intro f hf hdf hf2 hf2log
  have hn (x : PiLp 2 E) :
      ‖fderiv ℝ (fun y : PiLp 2 E ↦ f (q y)) x‖ = ‖fderiv ℝ f (q x)‖ := by
    have hderiv : fderiv ℝ (fun y : PiLp 2 E ↦ f (q y)) x =
        (fderiv ℝ f (q x)).comp q := by
      simpa only [Function.comp_def] using
        ((hf.differentiable (by simp) (q x)).hasFDerivAt.comp x q.hasFDerivAt).fderiv
    rw [hderiv]
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fderiv ℝ f (q x))) fun y ↦ ?_
      exact ((fderiv ℝ f (q x)).le_opNorm (q y)).trans
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y i) (norm_nonneg _))
    · refine ContinuousLinearMap.opNorm_le_bound _
        (norm_nonneg ((fderiv ℝ f (q x)).comp q)) fun y ↦ ?_
      have hle := ((fderiv ℝ f (q x)).comp q).le_opNorm (PiLp.single 2 i y)
      simpa only [ContinuousLinearMap.comp_apply, q, PiLp.proj_apply,
        PiLp.ofLp_single, Pi.single_eq_same, PiLp.norm_single] using hle
  have hd : MemLp (fun x : PiLp 2 E ↦ ‖fderiv ℝ (fun y ↦ f (q y)) x‖) 2 ρ := by
    simp only [hn]
    exact hdf.comp_measurePreserving hm
  have hcomp2 : Integrable (fun x : PiLp 2 E ↦ f (q x) ^ 2) ρ :=
    hm.integrable_comp_of_integrable hf2
  have hcomp2log : Integrable (fun x : PiLp 2 E ↦ f (q x) ^ 2 * Real.log (f (q x) ^ 2)) ρ :=
    hm.integrable_comp_of_integrable hf2log
  have hlsi := h.apply (fun x ↦ f (q x)) (hf.comp q.contDiff) hd hcomp2 hcomp2log
  have hent : ρ.entropy (fun x ↦ f (q x) ^ 2) = (μ i).entropy (fun y ↦ f y ^ 2) :=
    hm.entropy_comp hf2.aestronglyMeasurable hf2log.aestronglyMeasurable
  have henergy : (∫ x, ‖fderiv ℝ (fun y ↦ f (q y)) x‖ ^ 2 ∂ρ) =
      ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂μ i := by
    simp only [hn]
    have hint : AEStronglyMeasurable (fun y ↦ ‖fderiv ℝ f y‖ ^ 2) (ρ.map q) :=
      hm.map_eq.symm ▸ hdf.integrable_sq.aestronglyMeasurable
    rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hint]
  rwa [hent, henergy] at hlsi

end Marginals

section Tensorization

universe u

variable {ι : Type*} [Fintype ι] {E : ι → Type u}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)] [∀ i, MeasurableSpace (E i)]
  [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]

/-- **Finite Hilbert product tensorization of the logarithmic Sobolev inequality**: if each
probability measure `μ i` on the separable Hilbert space `E i` satisfies `LogSobolevInequality`
with a common nonnegative constant `C : ℝ≥0`, then the `PiLp 2` product measure
`(Measure.pi μ).map (WithLp.toLp 2)` satisfies `LogSobolevInequality` with the same constant `C`. -/
theorem LogSobolevInequality.piLp (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (C : ℝ≥0) (hμ : ∀ i, (μ i).LogSobolevInequality C) :
    ((Measure.pi μ).map (WithLp.toLp 2)).LogSobolevInequality C := by
  classical
  rw [LogSobolevInequality_def]
  intro f hf hD hf2 hf2log
  let ρ := (Measure.pi μ).map (WithLp.toLp 2)
  let F : (∀ i, E i) → ℝ := f ∘ WithLp.toLp 2
  let G : (∀ i, E i) → PiLp 2 E := gradient f ∘ WithLp.toLp 2
  have hm : MeasurePreserving (WithLp.toLp 2 : (∀ i, E i) → PiLp 2 E) (Measure.pi μ) ρ :=
    ⟨WithLp.measurable_toLp 2 _, rfl⟩
  have hF2 : Integrable (fun x ↦ F x ^ 2) (Measure.pi μ) :=
    hm.integrable_comp_of_integrable hf2
  have hF2log : Integrable (fun x ↦ F x ^ 2 * Real.log (F x ^ 2)) (Measure.pi μ) :=
    hm.integrable_comp_of_integrable hf2log
  have hGm : Measurable G := (TauCeti.measurable_gradient f).comp hm.measurable
  have hGL : MemLp (fun x ↦ ‖G x‖) 2 (Measure.pi μ) := by
    simpa only [G, Function.comp_def, TauCeti.norm_gradient_eq_norm_fderiv] using
      hD.comp_measurePreserving hm
  have hGim (i : ι) : Measurable (fun x ↦ ‖G x i‖) :=
    ((PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i).continuous.measurable.comp hGm).norm
  have hGiL (i : ι) : MemLp (fun x ↦ ‖G x i‖) 2 (Measure.pi μ) :=
    hGL.mono' (hGim i).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        simpa only [Real.norm_of_nonneg (norm_nonneg _)] using PiLp.norm_apply_le (G x) i)
  have hcoord (i : ι) :
      (∫ x, (μ i).entropy (fun y ↦ F (Function.update x i y) ^ 2) ∂Measure.pi μ) ≤
        2 * (C : ℝ) * ∫ x, ‖G x i‖ ^ 2 ∂Measure.pi μ := by
    have hmp_upd := TauCeti.measurePreserving_update_prod_pi μ i
    have hF2_slice : ∀ᵐ x ∂Measure.pi μ, Integrable (fun y ↦ F (Function.update x i y) ^ 2) (μ i) :=
      (hmp_upd.integrable_comp_of_integrable hF2).prod_right_ae
    have hF2log_slice : ∀ᵐ x ∂Measure.pi μ,
        Integrable (fun y ↦ F (Function.update x i y) ^ 2 *
          Real.log (F (Function.update x i y) ^ 2)) (μ i) :=
      (hmp_upd.integrable_comp_of_integrable hF2log).prod_right_ae
    have hsec : ∀ᵐ x ∂Measure.pi μ,
        (μ i).entropy (fun y ↦ F (Function.update x i y) ^ 2) ≤
          2 * (C : ℝ) * ∫ y, ‖G (Function.update x i y) i‖ ^ 2 ∂μ i := by
      filter_upwards [hF2_slice, hF2log_slice, TauCeti.ae_memLp_pi_update μ i (hGiL i)]
        with x hx2 hx2log hxG
      have hs : ContDiff ℝ ∞ (fun y ↦ F (Function.update x i y)) :=
        hf.comp (PiLp.contDiff_toLp.comp (contDiff_update ∞ x i))
      have hnorm (y : E i) :
          ‖fderiv ℝ (fun z ↦ F (Function.update x i z)) y‖ =
            ‖G (Function.update x i y) i‖ :=
        PiLp.norm_fderiv_update f x i y (hf.differentiable (by simp) _)
      have hsecD : MemLp (fun y ↦ ‖fderiv ℝ (fun z ↦ F (Function.update x i z)) y‖) 2 (μ i) := by
        simpa only [hnorm] using hxG
      simpa only [hnorm] using (hμ i).apply _ hs hsecD hx2 hx2log
    have hLHS_int : Integrable
        (fun x ↦ (μ i).entropy (fun y ↦ F (Function.update x i y) ^ 2)) (Measure.pi μ) :=
      Measure.integrable_entropy_update_pi μ (fun _ ↦ sq_nonneg _) hF2 hF2log i
    have hRHS_int : Integrable
        (fun x ↦ 2 * (C : ℝ) * ∫ y, ‖G (Function.update x i y) i‖ ^ 2 ∂μ i) (Measure.pi μ) :=
      ((hmp_upd.integrable_comp_of_integrable
        (hGiL i).integrable_sq).integral_prod_left).const_mul _
    calc
      ∫ x, (μ i).entropy (fun y ↦ F (Function.update x i y) ^ 2) ∂Measure.pi μ
          ≤ ∫ x, 2 * (C : ℝ) * ∫ y, ‖G (Function.update x i y) i‖ ^ 2 ∂μ i ∂Measure.pi μ :=
            integral_mono_ae hLHS_int hRHS_int hsec
      _ = 2 * (C : ℝ) * ∫ x, ∫ y, ‖G (Function.update x i y) i‖ ^ 2 ∂μ i ∂Measure.pi μ :=
            integral_const_mul _ _
      _ = 2 * (C : ℝ) * ∫ x, ‖G x i‖ ^ 2 ∂Measure.pi μ := by
            rw [TauCeti.integral_integral_update_pi μ i (hGiL i).integrable_sq]
  have hent_eq : ρ.entropy (fun z ↦ f z ^ 2) = (Measure.pi μ).entropy (fun x ↦ F x ^ 2) :=
    (hm.entropy_comp hf2.aestronglyMeasurable hf2log.aestronglyMeasurable).symm
  have henergy_eq : (∑ i, ∫ x, ‖G x i‖ ^ 2 ∂Measure.pi μ) =
      ∫ z, ‖fderiv ℝ f z‖ ^ 2 ∂ρ := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ (hGiL i).integrable_sq]
    have hpyth : (fun x ↦ ∑ i, ‖G x i‖ ^ 2) = fun x ↦ ‖fderiv ℝ f (WithLp.toLp 2 x)‖ ^ 2 := by
      ext x
      rw [← PiLp.norm_sq_eq_of_L2 E (G x)]
      simp only [G, Function.comp_apply, TauCeti.norm_gradient_eq_norm_fderiv]
    rw [hpyth, ← integral_map hm.measurable.aemeasurable hD.integrable_sq.aestronglyMeasurable]
  calc
    ρ.entropy (fun z ↦ f z ^ 2) = (Measure.pi μ).entropy (fun x ↦ F x ^ 2) := hent_eq
    _ ≤ ∑ i, ∫ x, (μ i).entropy (fun y ↦ F (Function.update x i y) ^ 2) ∂Measure.pi μ :=
      Measure.entropy_pi_le μ (fun _ ↦ sq_nonneg _) hF2 hF2log
    _ ≤ ∑ i, 2 * (C : ℝ) * ∫ x, ‖G x i‖ ^ 2 ∂Measure.pi μ :=
      Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = 2 * (C : ℝ) * ∑ i, ∫ x, ‖G x i‖ ^ 2 ∂Measure.pi μ := (Finset.mul_sum _ _ _).symm
    _ = 2 * (C : ℝ) * ∫ z, ‖fderiv ℝ f z‖ ^ 2 ∂ρ := by rw [henergy_eq]

/-- **Finite Hilbert product tensorization with per-factor constants**: if each probability
measure `μ i` satisfies `LogSobolevInequality (μ i) (C i)` with `C i ≤ C` and `0 ≤ C`, then the
`PiLp 2` product measure satisfies `LogSobolevInequality` with constant `C`. -/
theorem LogSobolevInequality.piLp_of_le (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] {C : ℝ} (hC : 0 ≤ C) {C_i : ι → ℝ}
    (hμ : ∀ i, (μ i).LogSobolevInequality (C_i i)) (hle : ∀ i, C_i i ≤ C) :
    ((Measure.pi μ).map (WithLp.toLp 2)).LogSobolevInequality C :=
  LogSobolevInequality.piLp μ ⟨C, hC⟩ fun i ↦ (hμ i).mono (hle i)

/-- A finite Hilbert product satisfies the logarithmic Sobolev inequality with the supremum of its
nonnegative factor constants. For an empty family the supremum is `0`. -/
theorem LogSobolevInequality.piLp_sup (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (C : ι → ℝ≥0)
    (hμ : ∀ i, (μ i).LogSobolevInequality (C i)) :
    ((Measure.pi μ).map (WithLp.toLp 2)).LogSobolevInequality (Finset.univ.sup C : ℝ≥0) := by
  classical
  exact LogSobolevInequality.piLp μ (Finset.univ.sup C) fun i ↦
    (hμ i).mono (by exact_mod_cast Finset.le_sup (f := C) (Finset.mem_univ i))

end Tensorization

/-! ### Optimal logarithmic Sobolev constant -/

section OptimalConstant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The optimal nonnegative logarithmic Sobolev constant `C_LS(μ) ∈ [0, ∞]`, defined as the infimum
of all `C : ℝ≥0` for which `LogSobolevInequality μ C` holds (and `⊤` when no finite constant works).
-/
def logSobolevConstant (μ : Measure E) : ℝ≥0∞ :=
  ⨅ C : {C : ℝ≥0 // LogSobolevInequality μ C}, (C.1 : ℝ≥0∞)

/-- Definitional unfolding of `MeasureTheory.Measure.logSobolevConstant`. -/
theorem logSobolevConstant_def (μ : Measure E) :
    logSobolevConstant μ = ⨅ C : {C : ℝ≥0 // LogSobolevInequality μ C}, (C.1 : ℝ≥0∞) := (rfl)

/-- Any valid nonnegative constant bounds `logSobolevConstant μ` from above. -/
theorem LogSobolevInequality.logSobolevConstant_le {μ : Measure E} {C : ℝ≥0}
    (h : LogSobolevInequality μ C) : logSobolevConstant μ ≤ (C : ℝ≥0∞) :=
  iInf_le_of_le ⟨C, h⟩ le_rfl

/-- To bound `logSobolevConstant μ` from below, bound every finite valid constant. -/
theorem le_logSobolevConstant {μ : Measure E} {r : ℝ≥0∞}
    (h : ∀ C : ℝ≥0, LogSobolevInequality μ C → r ≤ (C : ℝ≥0∞)) :
    r ≤ logSobolevConstant μ :=
  le_iInf fun C ↦ h C.1 C.2

/-- A strict upper bound on `logSobolevConstant μ` admits a finite valid constant below it. -/
theorem logSobolevConstant_lt_iff {μ : Measure E} {r : ℝ≥0∞} :
    logSobolevConstant μ < r ↔
      ∃ C : ℝ≥0, LogSobolevInequality μ C ∧ (C : ℝ≥0∞) < r := by
  rw [logSobolevConstant, iInf_lt_iff]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C.1, C.2, hC⟩, fun ⟨C, hC, hr⟩ ↦ ⟨⟨C, hC⟩, hr⟩⟩

/-- **Closed-ray characterization**: a finite upper bound on `logSobolevConstant μ` is itself a
valid logarithmic Sobolev constant for `μ`. -/
theorem logSobolevConstant_le_iff {μ : Measure E} {C : ℝ≥0} :
    logSobolevConstant μ ≤ (C : ℝ≥0∞) ↔ LogSobolevInequality μ C := by
  refine ⟨fun h ↦ ?_, LogSobolevInequality.logSobolevConstant_le⟩
  rw [LogSobolevInequality_def]
  intro f hf hdf hf2 hf2log
  have hbound : Set.Ioi (C : ℝ) ⊆
      {D : ℝ | μ.entropy (fun x ↦ f x ^ 2) ≤ 2 * D * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ} := by
    intro D hCD
    let D' : ℝ≥0 := ⟨D, C.coe_nonneg.trans hCD.le⟩
    have hCD' : (C : ℝ≥0∞) < (D' : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr hCD
    obtain ⟨B, hB, hBD⟩ := logSobolevConstant_lt_iff.mp (h.trans_lt hCD')
    have hBD' : (B : ℝ) ≤ D := (ENNReal.coe_lt_coe.mp hBD).le
    exact (hB.apply f hf hdf hf2 hf2log).trans
      (mul_le_mul_of_nonneg_right (by linarith)
        (integral_nonneg fun x ↦ sq_nonneg ‖fderiv ℝ f x‖))
  have hclosed : IsClosed
      {D : ℝ | μ.entropy (fun x ↦ f x ^ 2) ≤ 2 * D * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ} :=
    isClosed_le continuous_const ((continuous_const.mul continuous_id).mul continuous_const)
  exact closure_minimal hbound hclosed (by simp)

/-- The optimal logarithmic Sobolev constant is `⊤` if and only if no finite nonnegative constant
is valid. -/
theorem logSobolevConstant_eq_top_iff {μ : Measure E} :
    logSobolevConstant μ = ⊤ ↔ ∀ C : ℝ≥0, ¬ LogSobolevInequality μ C := by
  constructor
  · intro h C hC
    exact ENNReal.coe_ne_top (top_unique (h ▸ hC.logSobolevConstant_le))
  · intro h
    apply top_unique
    exact le_logSobolevConstant fun C hC ↦ (h C hC).elim

/-- Every Dirac measure on a measurable-singleton real normed space has optimal logarithmic
Sobolev constant `0`. -/
@[simp]
theorem logSobolevConstant_dirac [MeasurableSingletonClass E] (x₀ : E) :
    logSobolevConstant (Measure.dirac x₀) = 0 := by
  refine le_antisymm ?_ zero_le
  exact LogSobolevInequality.logSobolevConstant_le (C := 0) (by
    rw [LogSobolevInequality_def]
    intro f _ _ _ _
    simp [entropy_dirac])

section ConstantTransport

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [BorelSpace E] [BorelSpace F]

/-- Linear isometry equivalences preserve `logSobolevConstant`. -/
@[simp]
theorem logSobolevConstant_map_linearIsometryEquiv (μ : Measure E) (e : E ≃ₗᵢ[ℝ] F) :
    logSobolevConstant (μ.map e) = logSobolevConstant μ :=
  le_antisymm
    (le_logSobolevConstant fun _ h ↦ (h.map_linearIsometryEquiv e).logSobolevConstant_le)
    (le_logSobolevConstant fun _ h ↦
      ((logSobolevInequality_map_linearIsometryEquiv_iff e).mp h).logSobolevConstant_le)

/-- Right translations preserve `logSobolevConstant`. -/
@[simp]
theorem logSobolevConstant_map_add_right (μ : Measure E) (a : E) :
    logSobolevConstant (μ.map (· + a)) = logSobolevConstant μ :=
  le_antisymm
    (le_logSobolevConstant fun _ h ↦ (h.map_add_right a).logSobolevConstant_le)
    (le_logSobolevConstant fun _ h ↦
      ((logSobolevInequality_map_add_right_iff a).mp h).logSobolevConstant_le)

/-- Negation preserves `logSobolevConstant`. -/
@[simp]
theorem logSobolevConstant_map_neg (μ : Measure E) :
    logSobolevConstant (μ.map fun x : E ↦ -x) = logSobolevConstant μ :=
  le_antisymm
    (le_logSobolevConstant fun _ h ↦ h.map_neg.logSobolevConstant_le)
    (le_logSobolevConstant fun _ h ↦
      ((logSobolevInequality_map_neg_iff (μ := μ)).mp h).logSobolevConstant_le)

end ConstantTransport

end OptimalConstant

section ConstantProducts

universe u

variable {ι : Type*} [Fintype ι]

/-- Each factor's optimal logarithmic Sobolev constant is bounded by the product constant. -/
theorem logSobolevConstant_le_piLp {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    [∀ i, SecondCountableTopology (E i)]
    (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    logSobolevConstant (μ i) ≤ logSobolevConstant ((Measure.pi μ).map (WithLp.toLp 2)) :=
  le_logSobolevConstant fun _ h ↦ (h.of_piLp i).logSobolevConstant_le

/-- **Exact tensorization of the optimal logarithmic Sobolev constant**: on a finite `PiLp 2`
product of separable real Hilbert spaces, `logSobolevConstant` of the product equals the supremum
of the factor constants. -/
theorem logSobolevConstant_piLp {E : ι → Type u}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, MeasurableSpace (E i)]
    [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]
    (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)] :
    logSobolevConstant ((Measure.pi μ).map (WithLp.toLp 2)) = ⨆ i, logSobolevConstant (μ i) := by
  classical
  apply le_antisymm
  · by_contra h
    rw [not_le] at h
    have hbot : (⊥ : ℝ≥0∞) < logSobolevConstant ((Measure.pi μ).map (WithLp.toLp 2)) :=
      bot_le.trans_lt h
    have hex : ∀ i, ∃ C : ℝ≥0, LogSobolevInequality (μ i) C ∧
        (C : ℝ≥0∞) < logSobolevConstant ((Measure.pi μ).map (WithLp.toLp 2)) := fun i ↦
      logSobolevConstant_lt_iff.mp ((le_iSup (fun i ↦ logSobolevConstant (μ i)) i).trans_lt h)
    choose C hC hlt using hex
    have hle := (LogSobolevInequality.piLp_sup μ C hC).logSobolevConstant_le
    have hcoe : ((Finset.univ.sup C : ℝ≥0) : ℝ≥0∞) = Finset.univ.sup fun i ↦ (C i : ℝ≥0∞) :=
      Finset.apply_sup_eq_sup_comp ((↑) : ℝ≥0 → ℝ≥0∞)
        (fun x y ↦ ENNReal.coe_mono.map_sup x y) (by simp)
    rw [hcoe] at hle
    exact (not_lt_of_ge hle) ((Finset.sup_lt_iff hbot).mpr fun i _ ↦ hlt i)
  · exact iSup_le fun i ↦ logSobolevConstant_le_piLp μ i

/-- An empty finite Hilbert product has optimal logarithmic Sobolev constant `0`. -/
@[simp]
theorem logSobolevConstant_piLp_empty [IsEmpty ι] {E : ι → Type u}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, MeasurableSpace (E i)]
    [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]
    (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)] :
    logSobolevConstant ((Measure.pi μ).map (WithLp.toLp 2)) = 0 := by
  simp [logSobolevConstant_piLp]

end ConstantProducts

/-! ### Domain-authentic `[Nontrivial]` witnesses -/

section Witnesses

/-- Explicit `[Nontrivial]` witnesses for finite Hilbert product tensorization and mass obstruction:
on the nontrivial Hilbert product `EuclideanSpace ℝ (Fin 2)`, the product of Dirac measures
satisfies `LogSobolevInequality` with constant `0` and `logSobolevConstant = 0`, whereas on `ℝ`
the half-Dirac sub-probability measure `(2⁻¹ : ℝ≥0∞) • Measure.dirac 0` satisfies no logarithmic
Sobolev inequality for any real constant `C`. -/
theorem exists_nontrivial_logSobolevInequality_piLp_and_not :
    (∃ μ : Measure (EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ LogSobolevInequality μ (0 : ℝ≥0) ∧
        logSobolevConstant μ = 0) ∧
    (∃ ν : Measure ℝ, ν ≠ 0 ∧ ∀ C : ℝ, ¬ LogSobolevInequality ν C) := by
  refine ⟨⟨(Measure.pi fun _ : Fin 2 ↦ Measure.dirac (0 : ℝ)).map (WithLp.toLp 2),
      ⟨by rw [Measure.map_apply (WithLp.measurable_toLp 2 _) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩,
      LogSobolevInequality.piLp (fun _ : Fin 2 ↦ Measure.dirac (0 : ℝ)) 0 (fun _ ↦
        (logSobolevInequality_dirac_iff (0 : ℝ)).mpr le_rfl),
      by rw [logSobolevConstant_piLp]; simp [logSobolevConstant_dirac]⟩,
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ), ?_, fun C ↦ ?_⟩
  · intro h0
    have h1 := congrArg (fun m : Measure ℝ ↦ m Set.univ) h0
    simp at h1
  · refine not_logSobolevInequality_of_toReal_measure_univ_lt_one ?_ ?_ C
    · simp [ENNReal.toReal_inv]
    · simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
        mul_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num

end Witnesses

end MeasureTheory.Measure
