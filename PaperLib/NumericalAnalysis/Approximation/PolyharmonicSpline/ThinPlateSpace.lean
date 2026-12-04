module

public import PaperLib.Analysis.FunctionalSpaces.BeppoLeviZygmund
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.ThinPlateKernel

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Thin-Plate Spline Tempered Distributions, `BL_2` Regularity, and Biharmonic Spectrum

Constructs tempered distributions `tpsTemperedDistr` for planar thin-plate splines, proves `BL_2`
membership (`isBeppoLevi_tps`) under vanishing degree-1 polynomial moments `∑ c_k = 0` and
`∑ c_k x_k = 0`, recovers the pointwise continuous representative `beppoLeviRealRep_tps`, and
computes the weak Laplacian and its exact Fourier spectrum:

* `RadialBasis.tpsEval`, `RadialBasis.tpsEval_def`, `RadialBasis.continuous_tpsEval`.
* `RadialBasis.tpsTemperedDistr`, `RadialBasis.tpsTemperedDistr_apply`,
  `RadialBasis.isRealDistr_tpsTemperedDistr`, `RadialBasis.toDistributionLM_tpsTemperedDistr`.
* `RadialBasis.tpsSecondDerivSum`, `RadialBasis.tpsSecondDerivSum_def`,
  `RadialBasis.memLp_tpsSecondDerivSum`.
* `RadialBasis.isBeppoLevi_tps`, `RadialBasis.beppoLeviRealRep_tps`,
  `RadialBasis.beppoLeviLaplacianLp_tps_ae`, `RadialBasis.biharmonic_tpsTemperedDistr`,
  `RadialBasis.fourier_beppoLeviLaplacianLp_tps_ae`.
-/

public section

noncomputable section

namespace RadialBasis

open FourierTransform MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal InnerProductSpace Laplacian LineDeriv Real SchwartzMap

section EvalTPS

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluation of a planar thin-plate spline `s(z) = ∑ k, c k * thinPlateKernel z (x k) +
(β₀ + L z)` with nodes `x`, weights `c`, linear part `L`, and constant term `β₀`. -/
def tpsEval {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → ℝ) (L : E →L[ℝ] ℝ) (β₀ : ℝ)
    (z : E) : ℝ :=
  ∑ k, c k * thinPlateKernel z (x k) + (β₀ + L z)

/-- Definitional formula for `RadialBasis.tpsEval`. -/
theorem tpsEval_def {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → ℝ) (L : E →L[ℝ] ℝ) (β₀ : ℝ)
    (z : E) :
    tpsEval x c L β₀ z = ∑ k, c k * thinPlateKernel z (x k) + (β₀ + L z) := by rfl

/-- Continuity of `RadialBasis.tpsEval`. -/
theorem continuous_tpsEval {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → ℝ) (L : E →L[ℝ] ℝ)
    (β₀ : ℝ) : Continuous (tpsEval x c L β₀) :=
  (continuous_finsetSum _ fun k _ ↦
    continuous_const.mul (continuous_thinPlateKernel_left (x k))).add
    (continuous_const.add L.continuous)

private lemma abs_sq_mul_log_le {r : ℝ} (hr : 0 ≤ r) : |r ^ 2 * Real.log r| ≤ (1 + r) ^ 3 := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp
  rcases le_or_gt r 1 with hr1 | hr1
  · rw [abs_mul, abs_of_nonneg (sq_nonneg r), abs_of_nonpos (Real.log_nonpos hr hr1)]
    have hinv : -Real.log r ≤ r⁻¹ := by
      rw [← Real.log_inv]; exact (Real.log_le_sub_one_of_pos (inv_pos.2 hrpos)).trans (by linarith)
    have h1 : r ^ 2 * (-Real.log r) ≤ r :=
      (mul_le_mul_of_nonneg_left hinv (sq_nonneg r)).trans_eq (by field_simp [hrpos.ne'])
    linarith [one_le_pow₀ (by linarith : 1 ≤ 1 + r) (n := 3)]
  · rw [abs_mul, abs_of_nonneg (sq_nonneg r), abs_of_nonneg (Real.log_nonneg hr1.le)]
    linarith [(mul_le_mul_of_nonneg_left (Real.log_le_self hr) (sq_nonneg r)).trans_eq
      (by ring : r ^ 2 * r = r ^ 3), pow_le_pow_left₀ hr (by linarith : r ≤ 1 + r) 3]

private lemma abs_tpsEval_le {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → ℝ) (L : E →L[ℝ] ℝ)
    (β₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E, |tpsEval x c L β₀ z| ≤ C * (1 + ‖z‖) ^ 3 := by
  let C : ℝ := (∑ k, |c k| * (1 + ‖x k‖) ^ 3) + |β₀| + ‖L‖
  refine ⟨C, by positivity, fun z ↦ ?_⟩
  have hkern (k : ι) : |thinPlateKernel z (x k)| ≤ (1 + ‖x k‖) ^ 3 * (1 + ‖z‖) ^ 3 := by
    rw [thinPlateKernel_eq_norm_sq_mul_log, ← mul_pow]
    exact (abs_sq_mul_log_le (norm_nonneg _)).trans (pow_le_pow_left₀ (by positivity)
      (by nlinarith [norm_sub_le z (x k), norm_nonneg z, norm_nonneg (x k)]) 3)
  have h1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg z])
  have hz1 : ‖z‖ ≤ (1 + ‖z‖) ^ 3 := (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (by linarith [norm_nonneg z]) (by norm_num))
  have hL : |L z| ≤ ‖L‖ * ‖z‖ := by simpa [Real.norm_eq_abs] using L.le_opNorm z
  have hlin : |β₀ + L z| ≤ (|β₀| + ‖L‖) * (1 + ‖z‖) ^ 3 := by
    nlinarith [abs_add_le β₀ (L z), abs_nonneg β₀, norm_nonneg L]
  refine ((abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) hlin)).trans ?_
  calc ∑ k, |c k * thinPlateKernel z (x k)| + (|β₀| + ‖L‖) * (1 + ‖z‖) ^ 3
      ≤ ∑ k, |c k| * ((1 + ‖x k‖) ^ 3 * (1 + ‖z‖) ^ 3) + (|β₀| + ‖L‖) * (1 + ‖z‖) ^ 3 := by
        gcongr with k; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hkern k) (abs_nonneg _)
    _ = C * (1 + ‖z‖) ^ 3 := by simp only [C, ← mul_assoc, ← Finset.sum_mul]; ring

end EvalTPS

section DistrTPS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def tpsWeight (z : E) : ℝ :=
  (1 + ‖z‖ ^ 2) ^ (Module.finrank ℝ E + 2)

private lemma tpsWeight_pos (z : E) : 0 < tpsWeight z :=
  pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)) _

private lemma tpsWeight_hasTemperateGrowth : (tpsWeight (E := E)).HasTemperateGrowth :=
  ((Function.HasTemperateGrowth.const (1 : ℝ)).add (Function.hasTemperateGrowth_norm_sq E)).pow _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma memLp_tpsQuot {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → ℝ) (L : E →L[ℝ] ℝ)
    (β₀ : ℝ) :
    MemLp (fun z : E ↦ ((tpsEval x c L β₀ z / tpsWeight z : ℝ) : ℂ)) 2 (volume : Measure E) := by
  obtain ⟨C, hC0, hC⟩ := abs_tpsEval_le x c L β₀
  let N : ℕ := Module.finrank ℝ E + 2
  have hmeas : AEStronglyMeasurable
      (fun z : E ↦ ((tpsEval x c L β₀ z / tpsWeight z : ℝ) : ℂ)) volume :=
    (Complex.continuous_ofReal.comp ((continuous_tpsEval x c L β₀).div
      ((continuous_const.add (continuous_norm.pow 2)).pow _)
      fun z ↦ (tpsWeight_pos z).ne')).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ((integrable_one_add_norm (r := (Module.finrank ℝ E : ℝ) + 1) (by linarith)).const_mul
    ((C * 2 ^ N) ^ 2)).mono' (hmeas.norm.pow 2) (ae_of_all _ fun z ↦ ?_)
  have hpow : (1 + ‖z‖) ^ (2 * N) ≤ 2 ^ N * tpsWeight z := by
    dsimp only [tpsWeight, N]; rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (1 - ‖z‖)]) _
  have hq1 : |tpsEval x c L β₀ z / tpsWeight z| * (1 + ‖z‖) ^ (2 * N - 3) ≤ C * 2 ^ N := by
    rw [abs_div, abs_of_pos (tpsWeight_pos z), div_mul_eq_mul_div, div_le_iff₀ (tpsWeight_pos z)]
    calc |tpsEval x c L β₀ z| * (1 + ‖z‖) ^ (2 * N - 3)
        ≤ C * (1 + ‖z‖) ^ 3 * (1 + ‖z‖) ^ (2 * N - 3) :=
          mul_le_mul_of_nonneg_right (hC z) (by positivity)
      _ = C * (1 + ‖z‖) ^ (2 * N) := by
          rw [mul_assoc, ← pow_add, show 3 + (2 * N - 3) = 2 * N by dsimp [N]; omega]
      _ ≤ C * 2 ^ N * tpsWeight z := (mul_le_mul_of_nonneg_left hpow hC0).trans_eq (by ring)
  have hq2 : ‖((tpsEval x c L β₀ z / tpsWeight z : ℝ) : ℂ)‖ ^ 2 *
      (1 + ‖z‖) ^ (Module.finrank ℝ E + 1) ≤ (C * 2 ^ N) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hle : Module.finrank ℝ E + 1 ≤ (2 * N - 3) * 2 := by dsimp [N]; omega
    calc |tpsEval x c L β₀ z / tpsWeight z| ^ 2 * (1 + ‖z‖) ^ (Module.finrank ℝ E + 1)
        ≤ (|tpsEval x c L β₀ z / tpsWeight z| * (1 + ‖z‖) ^ (2 * N - 3)) ^ 2 := by
          rw [mul_pow, ← pow_mul]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg z)) hle) (sq_nonneg _)
      _ ≤ (C * 2 ^ N) ^ 2 := pow_le_pow_left₀ (by positivity) hq1 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine ((le_div_iff₀ (by positivity)).2 hq2).trans_eq ?_
  rw [div_eq_mul_inv, ← Real.rpow_natCast (1 + ‖z‖) _, ← Real.rpow_neg (by positivity)]
  push_cast; rfl

/-- The tempered distribution `𝓢'(E, ℂ)` induced by a thin-plate spline `tpsEval x c L β₀`. -/
def tpsTemperedDistr {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → ℝ) (L : E →L[ℝ] ℝ)
    (β₀ : ℝ) : 𝓢'(E, ℂ) :=
  TemperedDistribution.smulLeftCLM ℂ (fun z : E ↦ (tpsWeight z : ℂ))
    (((memLp_tpsQuot x c L β₀).toLp _ : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ))

/-- Evaluation of `RadialBasis.tpsTemperedDistr` on a Schwartz test function. -/
@[simp, grind =]
theorem tpsTemperedDistr_apply {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → ℝ)
    (L : E →L[ℝ] ℝ) (β₀ : ℝ) (φ : 𝓢(E, ℂ)) :
    tpsTemperedDistr x c L β₀ φ = ∫ z : E, φ z * (tpsEval x c L β₀ z : ℂ) := by
  rw [tpsTemperedDistr, TemperedDistribution.smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ((memLp_tpsQuot x c L β₀).coeFn_toLp.mono fun z hz ↦ ?_)
  have hwt : (fun z : E ↦ (tpsWeight z : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp tpsWeight_hasTemperateGrowth
  dsimp only; rw [hz, SchwartzMap.smulLeftCLM_apply_apply hwt, smul_eq_mul, smul_eq_mul]
  push_cast; field_simp [(tpsWeight_pos z).ne']

/-- `tpsTemperedDistr` is a real-valued tempered distribution (`TauCeti.IsRealDistr`). -/
theorem isRealDistr_tpsTemperedDistr {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → ℝ)
    (L : E →L[ℝ] ℝ) (β₀ : ℝ) :
    TauCeti.IsRealDistr (tpsTemperedDistr x c L β₀) := by
  refine TauCeti.IsRealDistr.smulLeftCLM_ofReal (tpsWeight_hasTemperateGrowth (E := E)) ?_
  rw [TauCeti.isRealDistr_toTemperedDistribution_iff]
  filter_upwards [(memLp_tpsQuot x c L β₀).coeFn_toLp] with z hz
  rw [hz, Complex.ofReal_im]

/-- The classical distribution induced by `tpsTemperedDistr` equals `Distribution.ofFun ⊤
(fun z ↦ (tpsEval x c L β₀ z : ℂ)) volume ⊤`. -/
theorem toDistributionLM_tpsTemperedDistr {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → ℝ)
    (L : E →L[ℝ] ℝ) (β₀ : ℝ) :
    TemperedDistribution.toDistributionLM (tpsTemperedDistr x c L β₀) =
      Distribution.ofFun (⊤ : Opens E) (fun z ↦ (tpsEval x c L β₀ z : ℂ)) volume ⊤ := by
  have hloc : LocallyIntegrableOn (fun z : E ↦ (tpsEval x c L β₀ z : ℂ)) ((⊤ : Opens E) : Set E)
      volume :=
    (Complex.continuous_ofReal.comp (continuous_tpsEval x c L β₀)).continuousOn.locallyIntegrableOn
      MeasurableSet.univ
  ext φ
  rw [TemperedDistribution.toDistributionLM_apply, tpsTemperedDistr_apply,
    Distribution.ofFun_apply hloc]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    simp [TestFunction.toSchwartzCLM_apply, Complex.real_smul])

end DistrTPS

section SecondDerivDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Classical second directional derivative sum `∑ k, c k * thinPlateSecondDeriv v w (z - x k)`
of a thin-plate spline. -/
def tpsSecondDerivSum {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → ℝ) (v w z : E) : ℝ :=
  ∑ k, c k * thinPlateSecondDeriv v w (z - x k)

/-- Definitional formula for `RadialBasis.tpsSecondDerivSum`. -/
theorem tpsSecondDerivSum_def {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → ℝ) (v w z : E) :
    tpsSecondDerivSum x c v w z = ∑ k, c k * thinPlateSecondDeriv v w (z - x k) := by rfl

end SecondDerivDef

section SecondDerivLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma cont_fderiv2_apply {f : E → ℝ} (hf : ContDiff ℝ 2 f) (v w : E) :
    Continuous (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v) :=
  (((hf.fderiv_right (by norm_num)).clm_apply contDiff_const).continuous_fderiv
    one_ne_zero).clm_apply continuous_const

private lemma integral_fderiv_fderiv_mul_eq {f g : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (hg : ContDiff ℝ 2 g) (v w : E) :
    ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v * g x =
      ∫ x, f x * fderiv ℝ (fun y ↦ fderiv ℝ g y v) x w := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
  have hfcw := hfc.fderiv_apply (𝕜 := ℝ) w
  have hp1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (((cont_fderiv2_apply hf v w).mul hg.continuous).integrable_of_hasCompactSupport
      (hfcw.fderiv_apply (𝕜 := ℝ) v).mul_right)
    (((hf1.continuous.clm_apply continuous_const).mul
      (hg1.continuous.clm_apply continuous_const)).integrable_of_hasCompactSupport hfcw.mul_right)
    (((hf1.continuous.clm_apply continuous_const).mul hg.continuous).integrable_of_hasCompactSupport
      hfcw.mul_right) (fun x _ ↦ (hf1.clm_apply contDiff_const).differentiable one_ne_zero x)
    (fun x _ ↦ hg.differentiable (by norm_num) x)
  have hp2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := f) (g := fun y ↦ fderiv ℝ g y v) (v := w)
    (((hf1.continuous.clm_apply continuous_const).mul
      (hg1.continuous.clm_apply continuous_const)).integrable_of_hasCompactSupport hfcw.mul_right)
    ((hf.continuous.mul (cont_fderiv2_apply hg w v)).integrable_of_hasCompactSupport hfc.mul_right)
    ((hf.continuous.mul (hg1.continuous.clm_apply continuous_const)).integrable_of_hasCompactSupport
      hfc.mul_right)
    (fun x _ ↦ hf.differentiable (by norm_num) x)
    (fun x _ ↦ (hg1.clm_apply contDiff_const).differentiable one_ne_zero x)
  have hp1' : ∫ x, fderiv ℝ f x w * fderiv ℝ g x v =
      -∫ x, fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v * g x := by
    simpa only [mul_comm] using hp1
  linarith [hp1', hp2]

private lemma integral_laplacian_mul_eq_integral_mul_laplacian {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (hg : ContDiff ℝ 2 g) :
    ∫ x, Δ f x * g x = ∫ x, f x * Δ g x := by
  let b := stdOrthonormalBasis ℝ E
  simp_rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hf.fderiv_right (by norm_num)).differentiable one_ne_zero _),
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hg.fderiv_right (by norm_num)).differentiable one_ne_zero _),
    Finset.sum_mul, Finset.mul_sum]
  have hi₁ : ∀ i ∈ Finset.univ, Integrable (fun x : E ↦
      fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) * g x) volume := fun i _ ↦
    ((cont_fderiv2_apply hf (b i) (b i)).mul hg.continuous).integrable_of_hasCompactSupport
      ((hfc.fderiv_apply (𝕜 := ℝ) (b i)).fderiv_apply (𝕜 := ℝ) (b i)).mul_right
  have hi₂ : ∀ i ∈ Finset.univ, Integrable (fun x : E ↦
      f x * fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i)) volume := fun i _ ↦
    (hf.continuous.mul (cont_fderiv2_apply hg (b i) (b i))).integrable_of_hasCompactSupport
      hfc.mul_right
  rw [integral_finsetSum Finset.univ hi₁, integral_finsetSum Finset.univ hi₂]
  exact Finset.sum_congr rfl fun i _ ↦ integral_fderiv_fderiv_mul_eq hf hfc hg (b i) (b i)

private lemma measurable_tpsSecondDerivSum {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → ℝ)
    (v w : E) : Measurable (tpsSecondDerivSum x c v w) := by
  rw [show tpsSecondDerivSum x c v w = fun z ↦ ∑ k, c k * thinPlateSecondDeriv v w (z - x k)
    from funext (tpsSecondDerivSum_def x c v w)]
  exact Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
    ((measurable_thinPlateSecondDeriv v w).comp (measurable_id.sub measurable_const))

private lemma integrableOn_tpsSecondDerivSum_sq_ball (hdim : Module.finrank ℝ E = 2)
    {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → ℝ) (v w : E) (R : ℝ) :
    IntegrableOn (fun z : E ↦ (tpsSecondDerivSum x c v w z) ^ 2) (closedBall 0 R) volume := by
  have hmeas_tp : Measurable (thinPlateSecondDeriv v w) := measurable_thinPlateSecondDeriv v w
  have hmeas : Measurable (tpsSecondDerivSum x c v w) := measurable_tpsSecondDerivSum x c v w
  have hterm (k : ι) : IntegrableOn (fun z : E ↦ (c k * thinPlateSecondDeriv v w (z - x k)) ^ 2)
      (closedBall (0 : E) R) volume := by
    have hlog (y : E) : (Real.log ‖y‖) ^ 2 ≤ 8 * ‖y‖ ^ (-(1 : ℝ)) + 2 * ‖y‖ ^ 2 := by
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
      have habs : |Real.log ‖y‖| ≤ 2 * ‖y‖ ^ (-(1 / 2 : ℝ)) + ‖y‖ := abs_le.2
        ⟨by linarith [Real.neg_rpow_div_le_log hpos.le (ε := 1 / 2) (by norm_num)],
          by linarith [Real.log_le_self hpos.le, Real.rpow_nonneg hpos.le (-(1 / 2 : ℝ))]⟩
      have hrp : (2 * ‖y‖ ^ (-(1 / 2 : ℝ))) ^ 2 = 4 * ‖y‖ ^ (-(1 : ℝ)) := by
        rw [mul_pow, ← Real.rpow_two (‖y‖ ^ _), ← Real.rpow_mul hpos.le]; norm_num
      nlinarith [sq_nonneg (2 * ‖y‖ ^ (-(1 / 2 : ℝ)) - ‖y‖),
        (sq_abs (Real.log ‖y‖)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) habs 2)]
    have hbd (z : E) : (c k * thinPlateSecondDeriv v w (z - x k)) ^ 2 ≤
        (c k * (‖v‖ * ‖w‖)) ^ 2 * (64 * ‖z - x k‖ ^ (-(1 : ℝ)) + 16 * ‖z - x k‖ ^ 2 + 18) := by
      have hp : (thinPlateSecondDeriv v w (z - x k)) ^ 2 ≤
          (‖v‖ * ‖w‖) ^ 2 * (2 * |Real.log ‖z - x k‖| + 3) ^ 2 := by
        rw [← mul_pow]; simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          (abs_thinPlateSecondDeriv_le v w (z - x k)) 2
      have h3 : (2 * |Real.log ‖z - x k‖| + 3) ^ 2 ≤ 8 * (Real.log ‖z - x k‖) ^ 2 + 18 := by
        nlinarith [sq_nonneg (2 * |Real.log ‖z - x k‖| - 3), sq_abs (Real.log ‖z - x k‖)]
      have hhl := hlog (z - x k); rw [mul_pow]; nlinarith [sq_nonneg (c k), sq_nonneg (‖v‖ * ‖w‖)]
    have hint_rp : IntegrableOn (fun z : E ↦ ‖z - x k‖ ^ (-(1 : ℝ)))
        (closedBall (0 : E) R) volume :=
      ((TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) (s := -(1 : ℝ))
        (by rw [hdim]; norm_num) (x k) (R := |R| + ‖x k‖ + 1)).congr_fun
        (fun z _ ↦ by simp [norm_sub_rev]) measurableSet_ball).mono_set fun z hz ↦ by
          rw [mem_closedBall, dist_zero_right] at hz; rw [mem_ball, dist_eq_norm]
          linarith [norm_sub_le z (x k), le_abs_self R]
    have hint_sq : IntegrableOn (fun z : E ↦ ‖z - x k‖ ^ 2) (closedBall (0 : E) R) volume :=
      ((continuous_id.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)
    exact ((((hint_rp.const_mul 64).add (hint_sq.const_mul 16)).add
      (integrableOn_const (C := (18 : ℝ)) (hs := measure_closedBall_lt_top.ne))).const_mul
        ((c k * (‖v‖ * ‖w‖)) ^ 2)).mono'
      (((measurable_const.mul (hmeas_tp.comp
        (measurable_id.sub measurable_const))).pow_const 2).aestronglyMeasurable.restrict)
      (ae_of_all _ fun z ↦ by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hbd z)
  exact ((integrable_finsetSum Finset.univ fun k _ ↦ hterm k).const_mul (Fintype.card ι : ℝ)).mono'
    (hmeas.pow_const 2).aestronglyMeasurable.restrict (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa [tpsSecondDerivSum_def, Finset.card_univ] using sq_sum_le_card_mul_sum_sq
        (s := Finset.univ) (f := fun k ↦ c k * thinPlateSecondDeriv v w (z - x k)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_sum_mul_le_of_bound {ι : Type*} [Fintype ι] {c f : ι → ℝ} {M : ℝ}
    (hf : ∀ k, |f k| ≤ M) : |∑ k, c k * f k| ≤ M * ∑ k, |c k| :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| ((Finset.sum_le_sum fun k _ ↦
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hf k) (abs_nonneg _))).trans_eq
      (Finset.sum_mul _ _ _).symm).trans_eq (mul_comm _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma tpsSecondDerivSum_far_bound {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → ℝ)
    (hc0 : ∑ k, c k = 0) (hc1 : ∑ k, c k • x k = 0) (v w : E) :
    let R : ℝ := 1 + ∑ k, ‖x k‖
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∉ closedBall (0 : E) (4 * R),
      |tpsSecondDerivSum x c v w z| ≤ C * ‖z‖ ^ (-(2 : ℝ)) := by
  intro R
  have hxR (k : ι) : ‖x k‖ ≤ R := (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j))
    (Finset.mem_univ k)).trans (by dsimp [R]; linarith)
  let S₀ : ℝ := ∑ k, |c k|
  refine ⟨‖v‖ * ‖w‖ * (167 * R ^ 2 * S₀), by positivity, fun z hz ↦ ?_⟩
  have hz_gt : 4 * R < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hz
  have hz_pos : 0 < ‖z‖ := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ norm_nonneg (x k)
    dsimp [R] at hz_gt; linarith
  let u : ι → ℝ := fun k ↦ (-2 * ⟪z, x k⟫_ℝ + ‖x k‖ ^ 2) / ‖z‖ ^ 2
  have hu_le (k : ι) : |u k| ≤ 3 * R / ‖z‖ := by
    have hin := (abs_real_inner_le_norm z (x k)).trans (mul_le_mul_of_nonneg_left (hxR k) hz_pos.le)
    have hnum : |-2 * ⟪z, x k⟫_ℝ + ‖x k‖ ^ 2| ≤ 3 * R * ‖z‖ := (abs_add_le _ _).trans (by
      rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_nonneg (sq_nonneg ‖x k‖)]
      nlinarith [hxR k, norm_nonneg (x k)])
    dsimp only [u]; rw [abs_div, abs_of_pos (pow_pos hz_pos 2),
      div_le_div_iff₀ (pow_pos hz_pos 2) hz_pos]
    exact (mul_le_mul_of_nonneg_right hnum hz_pos.le).trans_eq (by ring)
  have h1u (k : ι) : 1 / 4 ≤ 1 + u k := by
    have hu34 : |u k| ≤ 3 / 4 := (hu_le k).trans <|
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hz_gt.le).trans_eq
        (by field_simp [(by positivity : 0 < R).ne'])
    linarith [(abs_le.1 hu34).1]
  have hu_sq (k : ι) : ‖z - x k‖ ^ 2 = ‖z‖ ^ 2 * (1 + u k) := by
    rw [norm_sub_sq_real]; dsimp only [u]; field_simp [hz_pos.ne']; ring
  have hsum_in : ∑ k, c k * (-2 * ⟪z, x k⟫_ℝ / ‖z‖ ^ 2) = 0 := by
    rw [show ∑ k, c k * (-2 * ⟪z, x k⟫_ℝ / ‖z‖ ^ 2) = (-2 / ‖z‖ ^ 2) * ⟪z, ∑ k, c k • x k⟫_ℝ by
      rw [inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_right]; ring,
      hc1, inner_zero_right, mul_zero]
  have hpartA : |∑ k, c k * (⟪v, w⟫_ℝ * (Real.log (‖z - x k‖ ^ 2) + 1))| ≤
      ‖v‖ * ‖w‖ * (37 * R ^ 2 * S₀) * ‖z‖ ^ (-(2 : ℝ)) := by
    have hlog_err (k : ι) : |Real.log (1 + u k) - u k| ≤ 4 * (u k) ^ 2 := by
      have hp : 0 < 1 + u k := by linarith [h1u k]
      have hinv : -Real.log (1 + u k) ≤ -u k / (1 + u k) := by
        rw [← Real.log_inv]
        exact (Real.log_le_sub_one_of_pos (inv_pos.2 hp)).trans_eq (by field_simp [hp.ne']; ring)
      have hlow : (u k) ^ 2 / (1 + u k) ≤ 4 * (u k) ^ 2 := by
        rw [div_le_iff₀ hp]; nlinarith [h1u k, sq_nonneg (u k)]
      rw [abs_of_nonpos (by linarith [Real.log_le_sub_one_of_pos hp])]
      linarith [show u k + (-u k / (1 + u k)) = (u k) ^ 2 / (1 + u k) by field_simp [hp.ne']; ring]
    have hdiff : ∑ k, c k * (⟪v, w⟫_ℝ * (Real.log (‖z - x k‖ ^ 2) + 1)) =
        ⟪v, w⟫_ℝ * ∑ k, c k * (Real.log (1 + u k) - u k + ‖x k‖ ^ 2 / ‖z‖ ^ 2) := by
      have h0 : ⟪v, w⟫_ℝ * (Real.log (‖z‖ ^ 2) + 1) * ∑ k, c k = 0 := by rw [hc0, mul_zero]
      have h1 : ∑ k, c k * (Real.log (1 + u k) - u k + ‖x k‖ ^ 2 / ‖z‖ ^ 2) =
          ∑ k, c k * Real.log (1 + u k) - ∑ k, c k * (-2 * ⟪z, x k⟫_ℝ / ‖z‖ ^ 2) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp [u]; ring
      rw [h1, hsum_in, sub_zero, ← sub_zero (∑ k, _), ← h0, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [hu_sq k, Real.log_mul (pow_pos hz_pos 2).ne' (by linarith [h1u k])]; ring
    have hA_term (k : ι) :
        |Real.log (1 + u k) - u k + ‖x k‖ ^ 2 / ‖z‖ ^ 2| ≤ 37 * R ^ 2 * ‖z‖ ^ (-(2 : ℝ)) := by
      have hsq := (sq_abs (u k)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hu_le k) 2)
      have h1 : 4 * (u k) ^ 2 ≤ 36 * R ^ 2 * (‖z‖ ^ 2)⁻¹ := by
        nlinarith [show 4 * (3 * R / ‖z‖) ^ 2 = 36 * R ^ 2 * (‖z‖ ^ 2)⁻¹ by ring]
      have h2 : |‖x k‖ ^ 2 / ‖z‖ ^ 2| ≤ R ^ 2 * (‖z‖ ^ 2)⁻¹ := by
        rw [abs_of_nonneg (by positivity), div_eq_mul_inv]; gcongr; exact hxR k
      rw [Real.rpow_neg hz_pos.le, Real.rpow_two]
      exact (abs_add_le _ _).trans (by linarith [hlog_err k])
    rw [hdiff, abs_mul]
    exact (mul_le_mul (abs_real_inner_le_norm v w) (abs_sum_mul_le_of_bound hA_term)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hpartB : |∑ k, c k * (2 * ⟪z - x k, v⟫_ℝ * ⟪z - x k, w⟫_ℝ / ‖z - x k‖ ^ 2)| ≤
      ‖v‖ * ‖w‖ * (130 * R ^ 2 * S₀) * ‖z‖ ^ (-(2 : ℝ)) := by
    let N₀ := ⟪z, v⟫_ℝ * ⟪z, w⟫_ℝ
    let LN (k : ι) := -(⟪x k, v⟫_ℝ * ⟪z, w⟫_ℝ + ⟪z, v⟫_ℝ * ⟪x k, w⟫_ℝ)
    let QN (k : ι) := ⟪x k, v⟫_ℝ * ⟪x k, w⟫_ℝ
    have hLN : ∑ k, c k * LN k = 0 := by
      rw [show ∑ k, c k * LN k =
          -(⟪∑ k, c k • x k, v⟫_ℝ * ⟪z, w⟫_ℝ + ⟪z, v⟫_ℝ * ⟪∑ k, c k • x k, w⟫_ℝ) by
        simp_rw [sum_inner, real_inner_smul_left, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp [LN]; ring, hc1]; simp
    let remB (k : ι) := (N₀ * (u k) ^ 2 - LN k * u k + QN k) / (‖z‖ ^ 2 * (1 + u k)) -
      (N₀ / ‖z‖ ^ 2) * (‖x k‖ ^ 2 / ‖z‖ ^ 2)
    have hrew : ∑ k, c k * (2 * ⟪z - x k, v⟫_ℝ * ⟪z - x k, w⟫_ℝ / ‖z - x k‖ ^ 2) =
        2 * ∑ k, c k * remB k := by
      have h0 : 2 * ∑ k, c k * (N₀ / ‖z‖ ^ 2 + LN k / ‖z‖ ^ 2 -
          (N₀ / ‖z‖ ^ 2) * (-2 * ⟪z, x k⟫_ℝ / ‖z‖ ^ 2)) = 0 := by
        have hlin : ∑ k, c k * (N₀ / ‖z‖ ^ 2 + LN k / ‖z‖ ^ 2 -
            (N₀ / ‖z‖ ^ 2) * (-2 * ⟪z, x k⟫_ℝ / ‖z‖ ^ 2)) =
            (N₀ / ‖z‖ ^ 2) * ∑ k, c k + (‖z‖ ^ 2)⁻¹ * ∑ k, c k * LN k -
              (N₀ / ‖z‖ ^ 2) * ∑ k, c k * (-2 * ⟪z, x k⟫_ℝ / ‖z‖ ^ 2) := by
          simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            Finset.mul_sum]
          congr 1
          · congr 1
            · exact Finset.sum_congr rfl fun k _ ↦ by ring
            · exact Finset.sum_congr rfl fun k _ ↦ by ring
          · exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hlin, hc0, hLN, hsum_in]; ring
      rw [← sub_zero (∑ k, _), ← h0, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hN_eq : ⟪z - x k, v⟫_ℝ * ⟪z - x k, w⟫_ℝ = N₀ + LN k + QN k := by
        simp only [inner_sub_left, N₀, LN, QN]; ring
      have hid' : 2 * N₀ * ⟪z, x k⟫_ℝ = N₀ * (‖x k‖ ^ 2 - u k * ‖z‖ ^ 2) := by
        dsimp [u]; field_simp [hz_pos.ne']; ring
      rw [mul_assoc 2, hN_eq, hu_sq k]; dsimp only [remB]
      field_simp [hz_pos.ne', (by linarith [h1u k] : 1 + u k ≠ 0)]; rw [hid']; ring
    have hrem (k : ι) : |remB k| ≤ 65 * ‖v‖ * ‖w‖ * R ^ 2 * ‖z‖ ^ (-(2 : ℝ)) := by
      have hxv : |⟪x k, v⟫_ℝ| ≤ R * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hxR k) (norm_nonneg _))
      have hxw : |⟪x k, w⟫_ℝ| ≤ R * ‖w‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hxR k) (norm_nonneg _))
      have hzv := abs_real_inner_le_norm z v
      have hzw := abs_real_inner_le_norm z w
      have hN₀ : |N₀| ≤ ‖v‖ * ‖w‖ * ‖z‖ ^ 2 := (abs_mul _ _).trans_le
        ((mul_le_mul hzv hzw (abs_nonneg _) (by positivity)).trans_eq (by ring))
      have hLNk : |LN k| ≤ 2 * ‖v‖ * ‖w‖ * R * ‖z‖ := by
        dsimp [LN]; rw [abs_neg]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
        exact (add_le_add (mul_le_mul hxv hzw (abs_nonneg _) (by positivity))
          (mul_le_mul hzv hxw (abs_nonneg _) (by positivity))).trans_eq (by ring)
      have hQNk : |QN k| ≤ ‖v‖ * ‖w‖ * R ^ 2 := (abs_mul _ _).trans_le
        ((mul_le_mul hxv hxw (abs_nonneg _) (by positivity)).trans_eq (by ring))
      have hu2 : |(u k) ^ 2| ≤ 9 * R ^ 2 / ‖z‖ ^ 2 := by
        rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) (hu_le k) 2).trans_eq (by ring)
      have hnum : |N₀ * (u k) ^ 2 - LN k * u k + QN k| ≤ 16 * ‖v‖ * ‖w‖ * R ^ 2 := by
        have ht1 : |N₀| * |(u k) ^ 2| ≤ 9 * ‖v‖ * ‖w‖ * R ^ 2 :=
          (mul_le_mul hN₀ hu2 (abs_nonneg _) (by positivity)).trans_eq (by field_simp [hz_pos.ne'])
        have ht2 : |LN k| * |u k| ≤ 6 * ‖v‖ * ‖w‖ * R ^ 2 :=
          (mul_le_mul hLNk (hu_le k) (abs_nonneg _) (by positivity)).trans_eq
            (by field_simp [hz_pos.ne']; ring)
        exact ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
          (by rw [abs_mul N₀, abs_mul (LN k)]; linarith)
      have hden_pos : 0 < ‖z‖ ^ 2 * (1 + u k) := mul_pos (pow_pos hz_pos 2) (by linarith [h1u k])
      have hq1 : |(N₀ * (u k) ^ 2 - LN k * u k + QN k) / (‖z‖ ^ 2 * (1 + u k))| ≤
          64 * ‖v‖ * ‖w‖ * R ^ 2 * (‖z‖ ^ 2)⁻¹ := by
        rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
        have heq : (64 * ‖v‖ * ‖w‖ * R ^ 2 * (‖z‖ ^ 2)⁻¹) * (‖z‖ ^ 2 * (1 / 4)) =
            16 * ‖v‖ * ‖w‖ * R ^ 2 := by field_simp [hz_pos.ne']; ring
        exact hnum.trans (heq.symm.le.trans (by gcongr; exact h1u k))
      have hq2 : |(N₀ / ‖z‖ ^ 2) * (‖x k‖ ^ 2 / ‖z‖ ^ 2)| ≤ ‖v‖ * ‖w‖ * R ^ 2 * (‖z‖ ^ 2)⁻¹ := by
        rw [abs_mul, abs_div, abs_div, abs_of_nonneg (sq_nonneg ‖z‖),
          abs_of_nonneg (sq_nonneg ‖x k‖)]
        exact (mul_le_mul (div_le_div_of_nonneg_right hN₀ (sq_nonneg _))
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hxR k) 2) (sq_nonneg _))
          (by positivity) (by positivity)).trans_eq (by field_simp [hz_pos.ne'])
      dsimp only [remB]; rw [Real.rpow_neg hz_pos.le, Real.rpow_two]
      exact (abs_sub _ _).trans (by linarith)
    rw [hrew, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    exact (mul_le_mul_of_nonneg_left (abs_sum_mul_le_of_bound hrem) (by norm_num)).trans_eq
      (by ring)
  have hsplit : tpsSecondDerivSum x c v w z =
      (∑ k, c k * (⟪v, w⟫_ℝ * (Real.log (‖z - x k‖ ^ 2) + 1))) +
        (∑ k, c k * (2 * ⟪z - x k, v⟫_ℝ * ⟪z - x k, w⟫_ℝ / ‖z - x k‖ ^ 2)) := by
    rw [tpsSecondDerivSum_def]
    simp_rw [thinPlateSecondDeriv_def, mul_add, Finset.sum_add_distrib]
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add hpartA hpartB).trans_eq ?_); ring

/-- Under the vanishing moment conditions `∑ c k = 0` and `∑ c k • x k = 0`, every second
directional derivative `tpsSecondDerivSum x c v w` lies in `L²(E)`. -/
theorem memLp_tpsSecondDerivSum (hdim : Module.finrank ℝ E = 2) {ι : Type*} [Fintype ι]
    (x : ι → E) (c : ι → ℝ) (hc0 : ∑ k, c k = 0) (hc1 : ∑ k, c k • x k = 0) (v w : E) :
    MemLp (tpsSecondDerivSum x c v w) 2 (volume : Measure E) := by
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let R : ℝ := 1 + ∑ k, ‖x k‖
  have hR : 0 < R := by
    dsimp [R]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ norm_nonneg (x k)]
  obtain ⟨C, _, hC⟩ := tpsSecondDerivSum_far_bound x c hc0 hc1 v w
  have hmeas : Measurable (tpsSecondDerivSum x c v w) := measurable_tpsSecondDerivSum x c v w
  have htail : IntegrableOn (fun z : E ↦ ‖z‖ ^ (-(4 : ℝ))) (closedBall (0 : E) (4 * R))ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume)
      (by positivity : 0 < 4 * R)).2 (by rw [hdim]; norm_num)
  have hcompl : IntegrableOn (fun z : E ↦ (tpsSecondDerivSum x c v w z) ^ 2)
      (closedBall (0 : E) (4 * R))ᶜ volume := by
    refine (htail.const_mul (C ^ 2)).mono' (hmeas.pow_const 2).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with z hz
    have hz_pos : 0 < ‖z‖ := by
      have : 4 * R < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hz
      linarith
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hC z hz) 2).trans_eq (by
      rw [mul_pow, ← Real.rpow_two (‖z‖ ^ _), ← Real.rpow_mul hz_pos.le]; norm_num)
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable, ← integrableOn_univ,
    ← union_compl_self (closedBall (0 : E) (4 * R))]
  exact (integrableOn_tpsSecondDerivSum_sq_ball hdim x c v w (4 * R)).union hcompl

private lemma lineDerivOp_two_tpsTemperedDistr (hdim : Module.finrank ℝ E = 2)
    {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → ℝ) (hc0 : ∑ k, c k = 0)
    (hc1 : ∑ k, c k • x k = 0) (L : E →L[ℝ] ℝ) (β₀ : ℝ) (v w : E) :
    ∂_{v} (∂_{w} (tpsTemperedDistr x c L β₀)) =
      ((Complex.ofRealCLM.compLp
        ((memLp_tpsSecondDerivSum hdim x c hc0 hc1 v w).toLp _) :
        Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
  let hmem := memLp_tpsSecondDerivSum hdim x c hc0 hc1 v w
  refine TemperedDistribution.ext_real fun φ hφ ↦ ?_
  have h1 : (∂_{v} (∂_{w} (tpsTemperedDistr x c L β₀))) (φ.postcompCLM Complex.ofRealCLM) =
      ((∫ z : E, fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y w) z v * tpsEval x c L β₀ z : ℝ) :
        ℂ) := by
    simp only [TemperedDistribution.lineDerivOp_apply_apply, map_neg, neg_neg,
      TauCeti.lineDerivOp_postcompCLM, tpsTemperedDistr_apply]
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
    rw [SchwartzMap.lineDerivOp_comm φ w v, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
      SchwartzMap.lineDerivOp_apply_eq_fderiv,
      show ⇑(∂_{w} φ : 𝓢(E, ℝ)) = fun y ↦ fderiv ℝ (φ : E → ℝ) y w from
        funext fun y ↦ SchwartzMap.lineDerivOp_apply_eq_fderiv w φ y, Complex.ofReal_mul]
  have hφ2 : ContDiff ℝ 2 (φ : E → ℝ) := (φ.smooth 2).of_le le_rfl
  have hφ2_c : HasCompactSupport fun z : E ↦ fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y w) z v :=
    (hφ.fderiv_apply (𝕜 := ℝ) w).fderiv_apply (𝕜 := ℝ) v
  have hint_k (k : ι) : Integrable (fun z : E ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y w) z v * (c k * thinPlateKernel z (x k))) :=
    ((cont_fderiv2_apply hφ2 v w).mul (continuous_const.mul (continuous_thinPlateKernel_left
      (x k)))).integrable_of_hasCompactSupport hφ2_c.mul_right
  have hint_aff : Integrable (fun z : E ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y w) z v * (β₀ + L z)) :=
    ((cont_fderiv2_apply hφ2 v w).mul
      (continuous_const.add L.continuous)).integrable_of_hasCompactSupport hφ2_c.mul_right
  have h2 : ∫ z : E, fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y w) z v * tpsEval x c L β₀ z =
      ∫ z : E, φ z * tpsSecondDerivSum x c v w z := by
    have h_aff : ∫ z : E, fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y w) z v * (β₀ + L z) = 0 := by
      rw [integral_fderiv_fderiv_mul_eq hφ2 hφ (contDiff_const.add L.contDiff) v w]; simp
    have hloc_sum (k : ι) :
        Integrable (fun z : E ↦ φ z * (c k * thinPlateSecondDeriv v w (z - x k))) := by
      have hloc : LocallyIntegrable (fun z : E ↦ thinPlateSecondDeriv v w (z - x k)) volume := by
        simpa only [Function.comp_def, Homeomorph.coe_addRight, sub_eq_add_neg] using
          (locallyIntegrable_map_homeomorph (Homeomorph.addRight (-x k))).mp
            (by simpa [map_add_right_eq_self] using locallyIntegrable_thinPlateSecondDeriv v w)
      exact ((hloc.smul (c k)).integrable_smul_left_of_hasCompactSupport φ.continuous hφ).congr
        (.of_forall fun z ↦ by simp [smul_eq_mul, mul_comm (φ z), mul_assoc])
    have hsum (z : E) : fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y w) z v * tpsEval x c L β₀ z =
        (∑ k, fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y w) z v * (c k * thinPlateKernel z (x k))) +
          fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y w) z v * (β₀ + L z) := by
      rw [tpsEval_def, mul_add, Finset.mul_sum]
    simp_rw [hsum]
    rw [integral_add (integrable_finsetSum _ fun k _ ↦ hint_k k) hint_aff, h_aff, add_zero,
      integral_finsetSum _ fun k _ ↦ hint_k k]
    have hterm (k : ι) : ∫ z : E, fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y w) z v *
        (c k * thinPlateKernel z (x k)) =
          ∫ z : E, φ z * (c k * thinPlateSecondDeriv v w (z - x k)) := by
      simp_rw [← mul_assoc, mul_comm _ (c k), mul_assoc, integral_const_mul,
        integral_lineDerivOp_thinPlateKernel hφ2 hφ v w (x k)]
    simp_rw [hterm, ← integral_finsetSum _ fun k _ ↦ hloc_sum k]
    exact integral_congr_ae (.of_forall fun z ↦ by simp [tpsSecondDerivSum_def, Finset.mul_sum])
  rw [h1, h2, Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
  congr 1; exact integral_congr_ae (hmem.coeFn_toLp.mono fun z hz ↦ by dsimp only; rw [hz])

/-- Every thin-plate spline `s` with vanishing degree-1 polynomial moments `∑ c k = 0` and
`∑ c k • x k = 0` defines a distribution in `BL_2(E)`. -/
theorem isBeppoLevi_tps (hdim : Module.finrank ℝ E = 2) {ι : Type*} [Fintype ι] (x : ι → E)
    (c : ι → ℝ) (hc0 : ∑ k, c k = 0) (hc1 : ∑ k, c k • x k = 0) (L : E →L[ℝ] ℝ) (β₀ : ℝ) :
    MeasureTheory.IsBeppoLevi 2 (tpsTemperedDistr x c L β₀) := by
  rw [MeasureTheory.isBeppoLevi_iff]; intro m
  refine ⟨Complex.ofRealCLM.compLp
    ((memLp_tpsSecondDerivSum hdim x c hc0 hc1 (m 0) (m 1)).toLp _), ?_⟩
  rw [LineDeriv.iteratedLineDerivOp_succ_left]
  simpa [Fin.tail_def] using lineDerivOp_two_tpsTemperedDistr hdim x c hc0 hc1 L β₀ (m 0) (m 1)

/-- The canonical real Beppo–Levi representative `beppoLeviRealRep` of `tpsTemperedDistr`
equals `tpsEval` everywhere. -/
theorem beppoLeviRealRep_tps (hdim : Module.finrank ℝ E = 2) {ι : Type*} [Fintype ι] (x : ι → E)
    (c : ι → ℝ) (hc0 : ∑ k, c k = 0) (hc1 : ∑ k, c k • x k = 0) (L : E →L[ℝ] ℝ) (β₀ : ℝ)
    (z : E) :
    MeasureTheory.beppoLeviRealRep hdim (isBeppoLevi_tps hdim x c hc0 hc1 L β₀) z =
      tpsEval x c L β₀ z :=
  MeasureTheory.beppoLeviRealRep_eq_of_continuous hdim (isBeppoLevi_tps hdim x c hc0 hc1 L β₀)
    (continuous_tpsEval x c L β₀) (toDistributionLM_tpsTemperedDistr x c L β₀) z

/-- Almost-everywhere pointwise formula for the `L²` weak Laplacian `Δ u_s` of a thin-plate
spline `u_s`: `Δ u_s(z) = 4 ∑ k, c k log ‖z - x k‖`. -/
theorem beppoLeviLaplacianLp_tps_ae (hdim : Module.finrank ℝ E = 2) {ι : Type*} [Fintype ι]
    (x : ι → E) (c : ι → ℝ) (hc0 : ∑ k, c k = 0) (hc1 : ∑ k, c k • x k = 0) (L : E →L[ℝ] ℝ)
    (β₀ : ℝ) :
    (MeasureTheory.beppoLeviLaplacianLp (isBeppoLevi_tps hdim x c hc0 hc1 L β₀) : E → ℂ) =ᵐ[volume]
      fun z ↦ ((4 * ∑ k, c k * Real.log ‖z - x k‖ : ℝ) : ℂ) := by
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let hu := isBeppoLevi_tps hdim x c hc0 hc1 L β₀
  let b := stdOrthonormalBasis ℝ E
  have hdir (i : Fin (Module.finrank ℝ E)) :
      (MeasureTheory.beppoLeviDirectionalLp hu ![b i, b i] : E → ℂ) =ᵐ[volume]
        fun z ↦ (tpsSecondDerivSum x c (b i) (b i) z : ℂ) := by
    have huniq : MeasureTheory.beppoLeviDirectionalLp hu ![b i, b i] =
        Complex.ofRealCLM.compLp ((memLp_tpsSecondDerivSum hdim x c hc0 hc1 (b i) (b i)).toLp _) :=
      MeasureTheory.beppoLeviDirectionalLp_unique hu (by
        rw [LineDeriv.iteratedLineDerivOp_succ_left]
        simpa [Fin.tail_def] using
          lineDerivOp_two_tpsTemperedDistr hdim x c hc0 hc1 L β₀ (b i) (b i))
    rw [huniq]
    filter_upwards [Complex.ofRealCLM.coeFn_compLp
        ((memLp_tpsSecondDerivSum hdim x c hc0 hc1 (b i) (b i)).toLp _),
      (memLp_tpsSecondDerivSum hdim x c hc0 hc1 (b i) (b i)).coeFn_toLp] with z hz1 hz2
    rw [hz1, Complex.ofRealCLM_apply, hz2]
  have hae_sum :
      ((∑ i : Fin (Module.finrank ℝ E), MeasureTheory.beppoLeviDirectionalLp hu ![b i, b i] :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
        fun z ↦ ((∑ i : Fin (Module.finrank ℝ E), tpsSecondDerivSum x c (b i) (b i) z : ℝ) :
          ℂ) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun i ↦ MeasureTheory.beppoLeviDirectionalLp hu ![b i, b i]),
      ae_all_iff.2 hdir] with z hz1 hz2
    rw [hz1]; simp only [hz2, Complex.ofReal_sum]
  filter_upwards [hae_sum, ae_all_iff.2 fun k ↦ compl_mem_ae_iff.2 (measure_singleton (x k))]
    with z hz hzx
  change (MeasureTheory.beppoLeviLaplacianLp hu : E → ℂ) z = _
  rw [MeasureTheory.beppoLeviLaplacianLp_def, hz]; congr 1
  have htrace (k : ι) : ∑ i : Fin (Module.finrank ℝ E),
      thinPlateSecondDeriv (b i) (b i) (z - x k) = 4 * Real.log ‖z - x k‖ + 4 := by
    have h1 (i) : ⟪b i, b i⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i, one_pow]
    have h2 : ∑ i, 2 * ⟪z - x k, b i⟫_ℝ * ⟪z - x k, b i⟫_ℝ / ‖z - x k‖ ^ 2 = 2 := by
      rw [show (∑ i, 2 * ⟪z - x k, b i⟫_ℝ * ⟪z - x k, b i⟫_ℝ / ‖z - x k‖ ^ 2) =
          2 * (∑ i, ⟪z - x k, b i⟫_ℝ ^ 2) / ‖z - x k‖ ^ 2 by
        rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
        b.sum_sq_inner_left, mul_div_cancel_right₀ _
          (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (hzx k))))]
    simp only [thinPlateSecondDeriv_def, Finset.sum_add_distrib, h1, one_mul, Finset.sum_const,
      Finset.card_fin, hdim, nsmul_eq_mul, Nat.cast_ofNat, Real.log_pow, h2]; ring
  calc ∑ i, tpsSecondDerivSum x c (b i) (b i) z
      = ∑ k, c k * ∑ i, thinPlateSecondDeriv (b i) (b i) (z - x k) := by
        simp_rw [tpsSecondDerivSum_def, Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ k, c k * (4 * Real.log ‖z - x k‖ + 4) := Finset.sum_congr rfl fun k _ ↦ by rw [htrace k]
    _ = 4 * ∑ k, c k * Real.log ‖z - x k‖ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hc0, zero_mul, add_zero,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Distributional biharmonic PDE for thin-plate splines**: in `𝓢'(E, ℂ)`,
`Δ (Δ u_s) = (8 * Real.pi : ℂ) • ∑ k, (c k : ℂ) • TemperedDistribution.delta (x k)`. -/
theorem biharmonic_tpsTemperedDistr (hdim : Module.finrank ℝ E = 2) {ι : Type*} [Fintype ι]
    (x : ι → E) (c : ι → ℝ) (L : E →L[ℝ] ℝ) (β₀ : ℝ) :
    Δ (Δ (tpsTemperedDistr x c L β₀)) =
      (8 * Real.pi : ℂ) • ∑ k, (c k : ℂ) • TemperedDistribution.delta (x k) := by
  refine TemperedDistribution.ext_real fun φ hφ ↦ ?_
  have hL : (Δ (Δ (tpsTemperedDistr x c L β₀))) (φ.postcompCLM Complex.ofRealCLM) =
      ((∫ z : E, Δ (Δ (φ : E → ℝ)) z * tpsEval x c L β₀ z : ℝ) : ℂ) := by
    simp only [TemperedDistribution.laplacian_apply_apply, TauCeti.laplacian_postcompCLM,
      tpsTemperedDistr_apply]
    rw [← integral_complex_ofReal]
    have hΔ2 : ((Δ (Δ φ : 𝓢(E, ℝ)) : 𝓢(E, ℝ)) : E → ℝ) = Δ (Δ (φ : E → ℝ)) := funext fun y ↦ by
      rw [SchwartzMap.laplacian_apply, show ((Δ φ : 𝓢(E, ℝ)) : E → ℝ) = Δ (φ : E → ℝ) from
        funext (SchwartzMap.laplacian_apply φ)]
    exact integral_congr_ae (.of_forall fun z ↦ by simp [SchwartzMap.postcompCLM_apply, hΔ2])
  have hφ4 : ContDiff ℝ 4 (φ : E → ℝ) := (φ.smooth 4).of_le (by norm_num)
  have hΔφ : ContDiff ℝ 2 (Δ (φ : E → ℝ)) := hφ4.laplacian (m := 2) (by norm_num)
  have hΔ2_c : HasCompactSupport (Δ (Δ (φ : E → ℝ))) := hφ.laplacian.laplacian
  have h_aff : ∫ z : E, Δ (Δ (φ : E → ℝ)) z * (β₀ + L z) = 0 := by
    rw [integral_laplacian_mul_eq_integral_mul_laplacian hΔφ hφ.laplacian
      (contDiff_const.add L.contDiff)]
    have hΔL : Δ (fun z : E ↦ β₀ + L z) = 0 := funext fun z ↦ by
      rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ (fun y : E ↦ β₀ + L y) = fun _ ↦ L from
        funext fun y ↦ (L.hasFDerivAt.const_add β₀).fderiv]; simp
    rw [hΔL]; simp
  have hint_k (k : ι) :
      Integrable (fun z : E ↦ Δ (Δ (φ : E → ℝ)) z * (c k * thinPlateKernel z (x k))) :=
    (hΔφ.continuous_laplacian.mul (continuous_const.mul (continuous_thinPlateKernel_left
      (x k)))).integrable_of_hasCompactSupport hΔ2_c.mul_right
  have hint_aff : Integrable (fun z : E ↦ Δ (Δ (φ : E → ℝ)) z * (β₀ + L z)) :=
    (hΔφ.continuous_laplacian.mul
      (continuous_const.add L.continuous)).integrable_of_hasCompactSupport hΔ2_c.mul_right
  have hval : ∫ z : E, Δ (Δ (φ : E → ℝ)) z * tpsEval x c L β₀ z =
      8 * Real.pi * ∑ k, c k * φ (x k) := by
    have hsum (z : E) : Δ (Δ (φ : E → ℝ)) z * tpsEval x c L β₀ z =
        (∑ k, Δ (Δ (φ : E → ℝ)) z * (c k * thinPlateKernel z (x k))) +
          Δ (Δ (φ : E → ℝ)) z * (β₀ + L z) := by rw [tpsEval_def, mul_add, Finset.mul_sum]
    simp_rw [hsum]
    rw [integral_add (integrable_finsetSum _ fun k _ ↦ hint_k k) hint_aff, h_aff, add_zero,
      integral_finsetSum _ fun k _ ↦ hint_k k]
    have hterm (k : ι) : ∫ z : E, Δ (Δ (φ : E → ℝ)) z * (c k * thinPlateKernel z (x k)) =
        (8 * Real.pi) * (c k * φ (x k)) := by
      simp_rw [← mul_assoc, mul_comm _ (c k), mul_assoc, integral_const_mul,
        integral_biharmonic_mul_thinPlateKernel hdim hφ4 hφ (x k)]; ring
    simp_rw [hterm, ← Finset.mul_sum]
  rw [hL, hval]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, TemperedDistribution.delta_apply,
    SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_sum, Complex.ofReal_ofNat]

/-- Exact a.e. Fourier transform of the `L²` weak Laplacian `beppoLeviLaplacianLp` of a
thin-plate spline `u_s`: `𝓕 (Δ u_s)(ξ) = 8π (∑ k, c k e^{-2πi ⟨x k, ξ⟩}) / (-(2π ‖ξ‖)²)`. -/
theorem fourier_beppoLeviLaplacianLp_tps_ae (hdim : Module.finrank ℝ E = 2) {ι : Type*} [Fintype ι]
    (x : ι → E) (c : ι → ℝ) (hc0 : ∑ k, c k = 0) (hc1 : ∑ k, c k • x k = 0) (L : E →L[ℝ] ℝ)
    (β₀ : ℝ) :
    ((𝓕 (MeasureTheory.beppoLeviLaplacianLp (isBeppoLevi_tps hdim x c hc0 hc1 L β₀)) :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ ((8 * Real.pi : ℂ) * ∑ k, (c k : ℂ) * (𝐞 (-⟪x k, ξ⟫_ℝ) : ℂ)) /
        (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) := by
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let W := MeasureTheory.beppoLeviLaplacianLp (isBeppoLevi_tps hdim x c hc0 hc1 L β₀)
  have hΔW : Δ (W : 𝓢'(E, ℂ)) =
      (8 * Real.pi : ℂ) • ∑ k, (c k : ℂ) • TemperedDistribution.delta (x k) := by
    rw [MeasureTheory.toTemperedDistribution_beppoLeviLaplacianLp _,
      ← biharmonic_tpsTemperedDistr hdim x c L β₀]
  have hFΔ : 𝓕 (Δ (W : 𝓢'(E, ℂ))) =
      ((-(2 * Real.pi) ^ 2 : ℝ) : ℂ) • TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)) ((𝓕 W : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) := by
    rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM (W : 𝓢'(E, ℂ)),
      RCLike.real_smul_eq_coe_smul (K := ℂ), FourierTransform.fourier_smul,
      TemperedDistribution.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      Lp.fourier_toTemperedDistribution_eq]
    simp only [Complex.coe_algebraMap, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  let G : E → ℂ := fun ξ ↦ (8 * Real.pi : ℂ) * ∑ k, (c k : ℂ) * (𝐞 (-⟪x k, ξ⟫_ℝ) : ℂ)
  let H : E → ℂ := fun ξ ↦ (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) * (𝓕 W : Lp ℂ 2 volume) ξ - G ξ
  have hGc : Continuous G := continuous_const.mul (continuous_finsetSum _ fun k _ ↦
    continuous_const.mul (by simp_rw [Real.fourierChar_apply]; fun_prop))
  have hH_loc : LocallyIntegrable H volume := by
    refine LocallyIntegrable.sub ?_ hGc.locallyIntegrable
    rw [locallyIntegrable_iff]; intro K hK
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      (by fun_prop : Continuous fun ξ : E ↦ (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ)).continuousOn
    exact (((Lp.memLp (𝓕 W)).locallyIntegrable (by norm_num)).integrableOn_isCompact
      hK |>.norm.const_mul M).mono' ((by fun_prop : Measurable _).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (𝓕 W)).restrict)
      (by filter_upwards [ae_restrict_mem hK.measurableSet] with ξ hξ
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM ξ hξ) (norm_nonneg _))
  have hae_H : ∀ᵐ ξ ∂(volume : Measure E), H ξ = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hH_loc fun ψ _ hψc ↦ ?_
    have hφc : HasCompactSupport (Complex.ofRealCLM ∘ ψ) :=
      hψc.comp_left Complex.ofRealCLM.map_zero
    let φ : 𝓢(E, ℂ) := hφc.toSchwartzMap (by fun_prop)
    have hL : (𝓕 (Δ (W : 𝓢'(E, ℂ)))) φ =
        ∫ ξ : E, φ ξ * ((-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) * (𝓕 W : Lp ℂ 2 volume) ξ) := by
      rw [hFΔ, smul_apply, Lp.smulLeftCLM_toTemperedDistribution_apply (by fun_prop),
        ← integral_smul]
      exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
        simp only [smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_pow,
          Complex.ofReal_mul, Complex.ofReal_ofNat]; ring)
    have hR : ((8 * Real.pi : ℂ) • ∑ k, (c k : ℂ) • TemperedDistribution.delta (x k)) (𝓕 φ) =
        ∫ ξ : E, φ ξ * G ξ := by
      simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
        TemperedDistribution.delta_apply, SchwartzMap.fourier_coe, Real.fourier_eq, smul_eq_mul]
      have hint_k (k : ι) : Integrable (fun ξ : E ↦ (c k : ℂ) * (𝐞 (-⟪ξ, x k⟫_ℝ) • φ ξ)) :=
        ((φ.integrable (μ := volume)).norm.const_mul |c k|).mono'
          ((by simp_rw [Circle.smul_def, Real.fourierChar_apply]; fun_prop :
            Continuous _).aestronglyMeasurable)
          (ae_of_all _ fun ξ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_smul])
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun k _ ↦ hint_k k, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
        simp only [G, Finset.mul_sum, Circle.smul_def, smul_eq_mul, real_inner_comm ξ (x _)]
        exact Finset.sum_congr rfl fun k _ ↦ by ring)
    have hint1 : Integrable (fun ξ : E ↦
        φ ξ * ((-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) * (𝓕 W : Lp ℂ 2 volume) ξ)) := by
      have htg : (fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
      exact ((memLp_one_iff_integrable.1
        (((SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)) φ).memLp 2 volume).smul
          (Lp.memLp (𝓕 W)))).const_mul (-((2 * Real.pi) ^ 2 : ℂ))).congr (ae_of_all _ fun ξ ↦ by
        simp only [Pi.mul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply htg]
        push_cast; ring)
    have hint2 : Integrable (fun ξ : E ↦ φ ξ * G ξ) :=
      (hGc.locallyIntegrable.integrable_smul_left_of_hasCompactSupport φ.continuous hφc).congr
        (ae_of_all _ fun ξ ↦ by simp [smul_eq_mul, mul_comm])
    have hpair : (𝓕 (Δ (W : 𝓢'(E, ℂ)))) φ =
        ((8 * Real.pi : ℂ) • ∑ k, (c k : ℂ) • TemperedDistribution.delta (x k)) (𝓕 φ) := by
      rw [hΔW, TemperedDistribution.fourier_apply]
    rw [hL, hR] at hpair
    rw [show ∫ ξ : E, ψ ξ • H ξ =
        ∫ ξ : E, (φ ξ * ((-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) * (𝓕 W : Lp ℂ 2 volume) ξ) -
          φ ξ * G ξ) from integral_congr_ae (.of_forall fun ξ ↦ by
        simp [H, φ, Complex.real_smul, mul_sub]), integral_sub hint1 hint2, hpair, sub_self]
  filter_upwards [hae_H, compl_mem_ae_iff.2 (measure_singleton (0 : E))] with ξ hH hξ
  have hden : (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast neg_ne_zero.2 (pow_ne_zero 2
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (norm_ne_zero_iff.2 hξ)))
  exact eq_div_of_mul_eq hden (by linear_combination (mul_comm _ _).trans (sub_eq_zero.1 hH))

end SecondDerivLp

end RadialBasis

end
