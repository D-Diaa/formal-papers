module

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# $L^2$-Closure of Gaussian Processes and Sharp Hölder Regularity of Fractional Brownian Motion

This module establishes two foundational results in the theory of real-valued Gaussian stochastic
processes and fractional Brownian motion, proved under standard Lean axioms:

1. **$L^2(P)$-closure and natural-filtration independence for Gaussian processes**: limits in
   $L^2(P)$ of real Gaussian random variables and Gaussian stochastic processes remain Gaussian,
   with expectations, variances, and covariances converging to those of the limit
   (`ProbabilityTheory.hasGaussianLaw_of_tendsto_eLpNorm_two`,
   `ProbabilityTheory.IsGaussianProcess.of_tendsto_eLpNorm_two`), and vanishing pairwise
   covariances up to time $s$ imply independence from the natural filtration at time $s$
   (`ProbabilityTheory.IsGaussianProcess.indep_comap_natural_of_covariance_eq_zero`).
2. **Exact sample-path Hölder regularity and sharpness for arbitrary fractional Brownian
   motions**: every fractional Brownian motion `IsFractionalBrownianMotion H X P` with `0 < H` on
   an arbitrary probability space `(Ω, P)` automatically satisfies `H ≤ 1`, satisfies the
   Kolmogorov
   moment condition of order `(p, p * H)` for all `0 < p`, has sample paths that are almost surely
   `γ`-Hölder continuous on `[0, T]` (and hence locally `γ`-Hölder on `[0, ∞)`) for every
   `0 < γ < H`, and almost surely fails to be `γ`-Hölder continuous on `[0, T]` (`0 < T`) or
   locally on `[0, ∞)` whenever `γ > H`.

## Main declarations

* `ProbabilityTheory.hasGaussianLaw_of_tendsto_eLpNorm_two`: $L^2(P)$-closure of univariate real
  Gaussian laws together with convergence of expectations and variances.
* `ProbabilityTheory.IsGaussianProcess.of_tendsto_eLpNorm_two`: coordinatewise $L^2(P)$-closure of
  real Gaussian stochastic processes together with $L^2(P)$ membership and convergence of
  expectations and covariances.
* `ProbabilityTheory.IsGaussianProcess.indep_comap_natural_of_covariance_eq_zero`: independence of
  a coordinate of a jointly Gaussian family from the natural filtration up to time `s` whenever
  all cross-covariances up to time `s` vanish.
* `ProbabilityTheory.IsFractionalBrownianMotion.le_one`: every fractional Brownian motion with
  `0 < H` satisfies `H ≤ 1`.
* `ProbabilityTheory.IsFractionalBrownianMotion.integral_abs_sub_rpow`,
  `ProbabilityTheory.IsFractionalBrownianMotion.lintegral_edist_rpow`,
  `ProbabilityTheory.IsFractionalBrownianMotion.isKolmogorovProcess`,
  `ProbabilityTheory.IsFractionalBrownianMotion.isAEKolmogorovProcess`: exact absolute increment
  moments and Kolmogorov moment bounds for arbitrary fractional Brownian motions.
* `ProbabilityTheory.IsFractionalBrownianMotion.ae_eval_zero_and_memHolderOn_Icc`,
  `ProbabilityTheory.IsFractionalBrownianMotion.ae_memHolderLocally`: almost-sure compact-interval
  and local `γ`-Hölder continuity across all exponents `0 < γ < H` simultaneously.
* `ProbabilityTheory.IsFractionalBrownianMotion.ae_not_memHolderOn_of_gt`,
  `ProbabilityTheory.IsFractionalBrownianMotion.ae_not_memHolderLocally_of_gt`: sharpness above
  the Hurst exponent — almost-sure failure of `γ`-Hölder continuity for every `γ > H`.
-/

public section

open Filter MeasureTheory Set
open scoped Complex ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### $L^2(P)$-closure of real Gaussian laws and Gaussian stochastic processes -/

section GaussianL2Closure

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Pointwise Lipschitz bound `‖exp(a i) - exp(b i)‖ ≤ |a - b|` on the unit circle. -/
private lemma norm_cexp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hfac : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) *
        (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set u : ℝ := a - b
  rw [Complex.exp_ofReal_mul_I, Complex.norm_eq_sqrt_sq_add_sq]
  have hre : (↑(Real.cos u) + ↑(Real.sin u) * Complex.I - 1).re = Real.cos u - 1 := by
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  have him : (↑(Real.cos u) + ↑(Real.sin u) * Complex.I - 1).im = Real.sin u := by
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [hre, him, ← Real.sqrt_sq_eq_abs u]
  refine Real.sqrt_le_sqrt ?_
  have hc : Real.cos u = Real.cos (u / 2) ^ 2 - Real.sin (u / 2) ^ 2 := by
    conv_lhs => rw [show u = 2 * (u / 2) by ring, Real.cos_two_mul']
  have hsq : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
    simpa only [sq_abs] using sq_le_sq.mpr (Real.abs_sin_le_abs (x := u / 2))
  linarith [Real.cos_sq_add_sin_sq u, Real.cos_sq_add_sin_sq (u / 2)]

/-- Membership in $L^2(P)$ propagates to any a.e.-measurable limit in `eLpNorm · 2 P`. -/
private lemma memLp_two_of_tendsto_eLpNorm {l : Filter ι} [l.NeBot]
    {Y : ι → Ω → ℝ} {Z : Ω → ℝ}
    (hY : ∀ n, MemLp (Y n) 2 P)
    (hYZ : Tendsto (fun n ↦ eLpNorm (Y n - Z) 2 P) l (𝓝 0)) :
    MemLp Z 2 P := by
  have hev : ∀ᶠ n in l, eLpNorm (Y n - Z) 2 P < 1 :=
    hYZ.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨n₀, hn₀⟩ := hev.exists
  have hdiff : MemLp (Y n₀ - Z) 2 P := hn₀.trans ENNReal.one_lt_top
  have hsub : Y n₀ - (Y n₀ - Z) = Z := by
    ext ω
    simp [sub_sub_cancel]
  simpa only [hsub] using (hY n₀).sub hdiff

/-- Cauchy–Schwarz inequality `|cov[U, V; P]| ≤ √Var[U; P] * √Var[V; P]` via variance
nonnegativity of `U + t • V`. -/
private lemma abs_covariance_le_sqrt_variance_mul [IsProbabilityMeasure P]
    {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    |cov[U, V; P]| ≤ √(Var[U; P]) * √(Var[V; P]) := by
  by_cases hV0 : Var[V; P] = 0
  · rw [hV0, Real.sqrt_zero, mul_zero, abs_nonpos_iff]
    have hae := ae_eq_integral_of_variance_eq_zero hV hV0
    have hcongr : (fun ω ↦ (U ω - P[U]) * (V ω - P[V])) =ᵐ[P] 0 := by
      filter_upwards [hae] with ω hω
      simp [hω]
    simpa [covariance] using integral_congr_ae hcongr
  · have hVpos : 0 < Var[V; P] := lt_of_le_of_ne (variance_nonneg V P) (Ne.symm hV0)
    have hquad (t : ℝ) : 0 ≤ Var[U; P] + 2 * t * cov[U, V; P] + t ^ 2 * Var[V; P] := by
      have hnn := variance_nonneg (U + t • V) P
      rw [variance_add hU (hV.const_smul t), covariance_smul_right, variance_smul] at hnn
      linarith
    have hdisc := hquad (-cov[U, V; P] / Var[V; P])
    have hsq : cov[U, V; P] ^ 2 ≤ Var[U; P] * Var[V; P] := by
      have hmul := mul_nonneg hdisc hVpos.le
      have hident :
          (Var[U; P] + 2 * (-cov[U, V; P] / Var[V; P]) * cov[U, V; P] +
              (-cov[U, V; P] / Var[V; P]) ^ 2 * Var[V; P]) * Var[V; P] =
            Var[U; P] * Var[V; P] - cov[U, V; P] ^ 2 := by
        field_simp [hV0]
        ring
      linarith
    rw [← Real.sqrt_mul (variance_nonneg U P), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq

/-- Variance is bounded by `(eLpNorm U 2 P).toReal ^ 2` on a probability space. -/
private lemma variance_le_eLpNorm_two_toReal_sq [IsProbabilityMeasure P]
    {U : Ω → ℝ} (hU : MemLp U 2 P) :
    Var[U; P] ≤ (eLpNorm U 2 P).toReal ^ 2 := by
  have hle : Var[U; P] ≤ ∫ ω, U ω ^ 2 ∂P := variance_le_expectation_sq hU.aestronglyMeasurable
  have hsq : ∫ ω, U ω ^ 2 ∂P = (eLpNorm U 2 P).toReal ^ 2 := by
    have hlint : ENNReal.ofReal (∫ ω, U ω ^ 2 ∂P) = ∫⁻ ω, ‖U ω‖ₑ ^ (2 : ℝ) ∂P := by
      rw [ofReal_integral_eq_lintegral_ofReal hU.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _) 2, ← Real.eNorm_eq_ofReal_abs,
        ENNReal.rpow_ofNat]
    have heLp := eLpNorm_eq_lintegral_rpow_eNorm_toReal
      two_ne_zero ENNReal.ofNat_ne_top hU.aestronglyMeasurable
    rw [ENNReal.toReal_ofNat, ← hlint] at heLp
    have hint_nn : 0 ≤ ∫ ω, U ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    rw [heLp, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hint_nn,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hint_nn]
    norm_num
  exact hle.trans_eq hsq

/-- Coordinatewise $L^2(P)$ convergence implies convergence of covariances. -/
private lemma tendsto_covariance_of_tendsto_eLpNorm_two [IsProbabilityMeasure P]
    {l : Filter ι} {U V : ι → Ω → ℝ} {U₀ V₀ : Ω → ℝ}
    (hU : ∀ n, MemLp (U n) 2 P) (hV : ∀ n, MemLp (V n) 2 P)
    (hU₀ : MemLp U₀ 2 P) (hV₀ : MemLp V₀ 2 P)
    (hUU₀ : Tendsto (fun n ↦ eLpNorm (U n - U₀) 2 P) l (𝓝 0))
    (hVV₀ : Tendsto (fun n ↦ eLpNorm (V n - V₀) 2 P) l (𝓝 0)) :
    Tendsto (fun n ↦ cov[U n, V n; P]) l (𝓝 (cov[U₀, V₀; P])) := by
  have hU_toReal : Tendsto (fun n ↦ (eLpNorm (U n - U₀) 2 P).toReal) l (𝓝 0) :=
    ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hUU₀
  have hV_toReal : Tendsto (fun n ↦ (eLpNorm (V n - V₀) 2 P).toReal) l (𝓝 0) :=
    ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hVV₀
  have hsqrt_le {W : Ω → ℝ} (hW : MemLp W 2 P) :
      √(Var[W; P]) ≤ (eLpNorm W 2 P).toReal := by
    calc √(Var[W; P])
        ≤ √((eLpNorm W 2 P).toReal ^ 2) :=
          Real.sqrt_le_sqrt (variance_le_eLpNorm_two_toReal_sq hW)
      _ = (eLpNorm W 2 P).toReal := Real.sqrt_sq ENNReal.toReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hzero :
      Tendsto (fun n ↦
        (eLpNorm (U n - U₀) 2 P).toReal *
            ((eLpNorm (V n - V₀) 2 P).toReal + (eLpNorm V₀ 2 P).toReal) +
          (eLpNorm U₀ 2 P).toReal * (eLpNorm (V n - V₀) 2 P).toReal) l (𝓝 0) := by
    have h1 := hU_toReal.mul (hV_toReal.add (tendsto_const_nhds (x := (eLpNorm V₀ 2 P).toReal)))
    have h2 := (tendsto_const_nhds (x := (eLpNorm U₀ 2 P).toReal)).mul hV_toReal
    simpa using h1.add h2
  filter_upwards [hzero.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq]
  have hsplit : cov[U n, V n; P] - cov[U₀, V₀; P] =
      cov[U n - U₀, V n; P] + cov[U₀, V n - V₀; P] := by
    rw [covariance_sub_left (hU n) hU₀ (hV n), covariance_sub_right hU₀ (hV n) hV₀]
    ring
  have hVn_le : (eLpNorm (V n) 2 P).toReal ≤
      (eLpNorm (V n - V₀) 2 P).toReal + (eLpNorm V₀ 2 P).toReal := by
    have hadd : V n = (V n - V₀) + V₀ := by ext ω; simp
    have htri : eLpNorm (V n) 2 P ≤ eLpNorm (V n - V₀) 2 P + eLpNorm V₀ 2 P := by
      conv_lhs => rw [hadd]
      exact eLpNorm_add_le (by norm_num)
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨((hV n).sub hV₀).eLpNorm_ne_top, hV₀.eLpNorm_ne_top⟩) htri).trans_eq
      (ENNReal.toReal_add ((hV n).sub hV₀).eLpNorm_ne_top hV₀.eLpNorm_ne_top)
  have hb1 : |cov[U n - U₀, V n; P]| ≤
      (eLpNorm (U n - U₀) 2 P).toReal *
        ((eLpNorm (V n - V₀) 2 P).toReal + (eLpNorm V₀ 2 P).toReal) := by
    calc |cov[U n - U₀, V n; P]|
        ≤ √(Var[U n - U₀; P]) * √(Var[V n; P]) :=
          abs_covariance_le_sqrt_variance_mul ((hU n).sub hU₀) (hV n)
      _ ≤ (eLpNorm (U n - U₀) 2 P).toReal * (eLpNorm (V n) 2 P).toReal :=
          mul_le_mul (hsqrt_le ((hU n).sub hU₀)) (hsqrt_le (hV n))
            (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
      _ ≤ (eLpNorm (U n - U₀) 2 P).toReal *
            ((eLpNorm (V n - V₀) 2 P).toReal + (eLpNorm V₀ 2 P).toReal) :=
          mul_le_mul_of_nonneg_left hVn_le ENNReal.toReal_nonneg
  have hb2 : |cov[U₀, V n - V₀; P]| ≤
      (eLpNorm U₀ 2 P).toReal * (eLpNorm (V n - V₀) 2 P).toReal := by
    calc |cov[U₀, V n - V₀; P]|
        ≤ √(Var[U₀; P]) * √(Var[V n - V₀; P]) :=
          abs_covariance_le_sqrt_variance_mul hU₀ ((hV n).sub hV₀)
      _ ≤ (eLpNorm U₀ 2 P).toReal * (eLpNorm (V n - V₀) 2 P).toReal :=
          mul_le_mul (hsqrt_le hU₀) (hsqrt_le ((hV n).sub hV₀))
            (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  calc |cov[U n, V n; P] - cov[U₀, V₀; P]|
      = |cov[U n - U₀, V n; P] + cov[U₀, V n - V₀; P]| := by rw [hsplit]
    _ ≤ |cov[U n - U₀, V n; P]| + |cov[U₀, V n - V₀; P]| := abs_add_le _ _
    _ < ε := lt_of_le_of_lt (add_le_add hb1 hb2) hn

/-- **$L^2(P)$-closure of univariate real Gaussian laws**: if a family `Y : ι → Ω → ℝ` of real
Gaussian random variables converges in $L^2(P)$ along a nontrivial filter `l` to an
a.e.-measurable limit `Z : Ω → ℝ`, then `Z` has a Gaussian law under `P`, and the expectations and
variances of `Y n` converge along `l` to the expectation and variance of `Z`. -/
theorem hasGaussianLaw_of_tendsto_eLpNorm_two {l : Filter ι} [l.NeBot]
    {Y : ι → Ω → ℝ} {Z : Ω → ℝ}
    (hZ : AEMeasurable Z P) (hY : ∀ n, HasGaussianLaw (Y n) P)
    (hYZ : Tendsto (fun n ↦ eLpNorm (Y n - Z) 2 P) l (𝓝 0)) :
    HasGaussianLaw Z P ∧
      Tendsto (fun n ↦ ∫ ω, Y n ω ∂P) l (𝓝 (∫ ω, Z ω ∂P)) ∧
      Tendsto (fun n ↦ Var[Y n; P]) l (𝓝 (Var[Z; P])) := by
  obtain ⟨n₀⟩ : Nonempty ι := l.nonempty_of_neBot
  have : IsProbabilityMeasure P := (hY n₀).isProbabilityMeasure
  have hY_lp : ∀ n, MemLp (Y n) 2 P := fun n ↦ (hY n).memLp_two
  have hZ_lp : MemLp Z 2 P := memLp_two_of_tendsto_eLpNorm hY_lp hYZ
  have hYZ_L1 : Tendsto (fun n ↦ eLpNorm (Y n - Z) 1 P) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hYZ (fun _ ↦ zero_le)
      (fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hmean : Tendsto (fun n ↦ ∫ ω, Y n ω ∂P) l (𝓝 (∫ ω, Z ω ∂P)) :=
    tendsto_integral_of_L1' Z (.of_forall fun n ↦ (hY n).integrable) hYZ_L1
  have hvar : Tendsto (fun n ↦ Var[Y n; P]) l (𝓝 (Var[Z; P])) := by
    have hcov := tendsto_covariance_of_tendsto_eLpNorm_two hY_lp hY_lp hZ_lp hZ_lp hYZ hYZ
    simp_rw [← fun n ↦ covariance_self (hY n).aemeasurable, ← covariance_self hZ]
    exact hcov
  refine ⟨?_, hmean, hvar⟩
  have hchar (θ : ℝ) :
      charFun (P.map Z) θ =
        charFun (gaussianReal (∫ ω, Z ω ∂P) (Var[Z; P]).toNNReal) θ := by
    have hlim_gauss :
        Tendsto (fun n ↦ charFun (P.map (Y n)) θ) l
          (𝓝 (charFun (gaussianReal (∫ ω, Z ω ∂P) (Var[Z; P]).toNNReal) θ)) := by
      have hrew (n : ι) :
          charFun (P.map (Y n)) θ =
            Complex.exp ((θ : ℂ) * (∫ ω, Y n ω ∂P) * Complex.I -
              (Var[Y n; P] : ℂ) * (θ : ℂ) ^ 2 / 2) := by
        rw [(hY n).map_eq_gaussianReal, charFun_gaussianReal,
          Real.coe_toNNReal _ (variance_nonneg (Y n) P)]
      have hgoal :
          charFun (gaussianReal (∫ ω, Z ω ∂P) (Var[Z; P]).toNNReal) θ =
            Complex.exp ((θ : ℂ) * (∫ ω, Z ω ∂P) * Complex.I -
              (Var[Z; P] : ℂ) * (θ : ℂ) ^ 2 / 2) := by
        rw [charFun_gaussianReal, Real.coe_toNNReal _ (variance_nonneg Z P)]
      simp_rw [hrew, hgoal]
      have h1 : Tendsto (fun n ↦ (θ : ℂ) * (∫ ω, Y n ω ∂P) * Complex.I) l
          (𝓝 ((θ : ℂ) * (∫ ω, Z ω ∂P) * Complex.I)) :=
        (((Complex.continuous_ofReal.tendsto _).comp hmean).const_mul (θ : ℂ)).mul_const
          Complex.I
      have h2 : Tendsto (fun n ↦ (Var[Y n; P] : ℂ) * (θ : ℂ) ^ 2 / 2) l
          (𝓝 ((Var[Z; P] : ℂ) * (θ : ℂ) ^ 2 / 2)) :=
        (((Complex.continuous_ofReal.tendsto _).comp hvar).mul_const ((θ : ℂ) ^ 2)).div_const 2
      exact (Complex.continuous_exp.tendsto _).comp (h1.sub h2)
    have hlim_Z : Tendsto (fun n ↦ charFun (P.map (Y n)) θ) l (𝓝 (charFun (P.map Z) θ)) := by
      have hL1_toReal : Tendsto (fun n ↦ |θ| * (eLpNorm (Y n - Z) 1 P).toReal) l (𝓝 0) := by
        have htr : Tendsto (fun n ↦ (eLpNorm (Y n - Z) 1 P).toReal) l (𝓝 0) :=
          ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hYZ_L1
        simpa using tendsto_const_nhds.mul htr
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hL1_toReal.eventually (gt_mem_nhds hε)] with n hn
      rw [dist_eq_norm]
      have hYn_cf : charFun (P.map (Y n)) θ =
          ∫ ω, Complex.exp (((θ * Y n ω : ℝ) : ℂ) * Complex.I) ∂P := by
        rw [charFun_apply_real, integral_map (hY n).aemeasurable
          (by fun_prop : Continuous fun x : ℝ ↦
            Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable]
        simp [Complex.ofReal_mul, mul_assoc]
      have hZ_cf : charFun (P.map Z) θ =
          ∫ ω, Complex.exp (((θ * Z ω : ℝ) : ℂ) * Complex.I) ∂P := by
        rw [charFun_apply_real, integral_map hZ
          (by fun_prop : Continuous fun x : ℝ ↦
            Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable]
        simp [Complex.ofReal_mul, mul_assoc]
      have hint_exp (f : Ω → ℝ) (hf : AEMeasurable f P) :
          Integrable (fun ω ↦ Complex.exp (((θ * f ω : ℝ) : ℂ) * Complex.I)) P := by
        refine Integrable.of_bound ?_ 1 (.of_forall fun ω ↦ by
          rw [Complex.norm_exp_ofReal_mul_I])
        exact ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (((θ * x : ℝ) : ℂ) * Complex.I)).measurable.comp_aemeasurable
            hf).aestronglyMeasurable
      have hZ_int : Integrable Z P := hZ_lp.integrable one_le_two
      have hdiff_asm : AEStronglyMeasurable (Y n - Z) P :=
        ((hY n).integrable.sub hZ_int).aestronglyMeasurable
      have hdiff_int : Integrable (fun ω ↦ |θ| * ‖Y n ω - Z ω‖) P :=
        (((hY n).integrable.sub hZ_int).norm).const_mul |θ|
      have hnorm_L1 : ∫ ω, ‖Y n ω - Z ω‖ ∂P = (eLpNorm (Y n - Z) 1 P).toReal := by
        change ∫ ω, ‖(Y n - Z) ω‖ ∂P = (eLpNorm (Y n - Z) 1 P).toReal
        rw [integral_norm_eq_lintegral_eNorm hdiff_asm,
          ← eLpNorm_one_eq_lintegral_eNorm hdiff_asm]
      calc ‖charFun (P.map (Y n)) θ - charFun (P.map Z) θ‖
          = ‖∫ ω, (Complex.exp (((θ * Y n ω : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((θ * Z ω : ℝ) : ℂ) * Complex.I)) ∂P‖ := by
            rw [hYn_cf, hZ_cf,
              ← integral_sub (hint_exp (Y n) (hY n).aemeasurable) (hint_exp Z hZ)]
        _ ≤ ∫ ω, ‖Complex.exp (((θ * Y n ω : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((θ * Z ω : ℝ) : ℂ) * Complex.I)‖ ∂P :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ω, |θ| * ‖Y n ω - Z ω‖ ∂P := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hdiff_int
              (.of_forall fun ω ↦ ?_)
            calc ‖Complex.exp (((θ * Y n ω : ℝ) : ℂ) * Complex.I) -
                  Complex.exp (((θ * Z ω : ℝ) : ℂ) * Complex.I)‖
                ≤ |θ * Y n ω - θ * Z ω| := norm_cexp_ofReal_mul_I_sub_le _ _
              _ = |θ| * ‖Y n ω - Z ω‖ := by rw [← mul_sub, abs_mul, Real.norm_eq_abs]
        _ = |θ| * (eLpNorm (Y n - Z) 1 P).toReal := by rw [integral_const_mul, hnorm_L1]
        _ < ε := hn
    exact tendsto_nhds_unique hlim_Z hlim_gauss
  have : IsProbabilityMeasure (P.map Z) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZ MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hmap_eq : P.map Z = gaussianReal (∫ ω, Z ω ∂P) (Var[Z; P]).toNNReal :=
    Measure.ext_of_charFun (funext hchar)
  exact (HasLaw.mk hZ hmap_eq).hasGaussianLaw

/-- **Coordinatewise $L^2(P)$-closure of real Gaussian stochastic processes**: if
`Y : ι → T → Ω → ℝ` is a family of Gaussian processes converging coordinatewise in $L^2(P)$ along
a nontrivial filter `l` to a coordinatewise a.e.-measurable process `Z : T → Ω → ℝ`, then `Z` is a
Gaussian process under `P` with coordinates in $L^2(P)$, and the coordinate expectations and
pairwise covariances of `Y n` converge along `l` to those of `Z`. -/
theorem IsGaussianProcess.of_tendsto_eLpNorm_two {T : Type*} {l : Filter ι} [l.NeBot]
    {Y : ι → T → Ω → ℝ} {Z : T → Ω → ℝ}
    (hZ : ∀ t, AEMeasurable (Z t) P) (hY : ∀ n, IsGaussianProcess (Y n) P)
    (hYZ : ∀ t, Tendsto (fun n ↦ eLpNorm (Y n t - Z t) 2 P) l (𝓝 0)) :
    IsGaussianProcess Z P ∧
      (∀ t, MemLp (Z t) 2 P) ∧
      (∀ t, Tendsto (fun n ↦ ∫ ω, Y n t ω ∂P) l (𝓝 (∫ ω, Z t ω ∂P))) ∧
      (∀ s t, Tendsto (fun n ↦ cov[Y n s, Y n t; P]) l (𝓝 (cov[Z s, Z t; P]))) := by
  obtain ⟨n₀⟩ : Nonempty ι := l.nonempty_of_neBot
  have : IsProbabilityMeasure P := (hY n₀).isProbabilityMeasure
  have hcoord (t : T) :=
    hasGaussianLaw_of_tendsto_eLpNorm_two (hZ t) (fun n ↦ (hY n).hasGaussianLaw_eval t) (hYZ t)
  have hZ_lp : ∀ t, MemLp (Z t) 2 P := fun t ↦ (hcoord t).1.memLp_two
  have hmean : ∀ t, Tendsto (fun n ↦ ∫ ω, Y n t ω ∂P) l (𝓝 (∫ ω, Z t ω ∂P)) :=
    fun t ↦ (hcoord t).2.1
  have hcov : ∀ s t, Tendsto (fun n ↦ cov[Y n s, Y n t; P]) l (𝓝 (cov[Z s, Z t; P])) :=
    fun s t ↦ tendsto_covariance_of_tendsto_eLpNorm_two
      (fun n ↦ ((hY n).hasGaussianLaw_eval s).memLp_two)
      (fun n ↦ ((hY n).hasGaussianLaw_eval t).memLp_two)
      (hZ_lp s) (hZ_lp t) (hYZ s) (hYZ t)
  refine ⟨⟨fun I ↦ ?_⟩, hZ_lp, hmean, hcov⟩
  classical
  have hZI_meas : AEMeasurable (fun ω ↦ I.restrict (Z · ω)) P :=
    AEMeasurable.of_eval fun i ↦ hZ i.1
  have : IsGaussian (P.map (fun ω ↦ I.restrict (Z · ω))) := by
    refine isGaussian_of_isGaussian_map fun L ↦ ?_
    have hLZ_meas : AEMeasurable (fun ω ↦ L (I.restrict (Z · ω))) P :=
      L.continuous.measurable.comp_aemeasurable hZI_meas
    have hLY_gauss : ∀ n, HasGaussianLaw (fun ω ↦ L (I.restrict (Y n · ω))) P :=
      fun n ↦ ((hY n).hasGaussianLaw I).map_fun L
    have hL_decomp (v : I → ℝ) : L v = ∑ i : I, L (Pi.single i 1) * v i := by
      conv_lhs => rw [show v = ∑ i : I, v i • Pi.single i (1 : ℝ) by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [L.map_smul, smul_eq_mul, mul_comm]
    have hLYZ : Tendsto (fun n ↦
        eLpNorm ((fun ω ↦ L (I.restrict (Y n · ω))) -
          (fun ω ↦ L (I.restrict (Z · ω)))) 2 P) l (𝓝 0) := by
      have hzero : Tendsto (fun n ↦
          ∑ i : I, ‖L (Pi.single i 1)‖ₑ * eLpNorm (Y n i.1 - Z i.1) 2 P) l (𝓝 0) := by
        have hsum_zero : ∀ s : Finset I,
            Tendsto (fun n ↦
              ∑ i ∈ s, ‖L (Pi.single i 1)‖ₑ * eLpNorm (Y n i.1 - Z i.1) 2 P) l (𝓝 0) := by
          intro s
          induction s using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            have hterm : Tendsto (fun n ↦
                ‖L (Pi.single a 1)‖ₑ * eLpNorm (Y n a.1 - Z a.1) 2 P) l (𝓝 0) := by
              simpa using ENNReal.Tendsto.const_mul (hYZ a.1) (Or.inr eNorm_ne_top)
            simpa using hterm.add ih
        exact hsum_zero Finset.univ
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hzero (fun _ ↦ zero_le) (fun n ↦ ?_)
      have hsub_eq :
          ((fun ω ↦ L (I.restrict (Y n · ω))) - (fun ω ↦ L (I.restrict (Z · ω)))) =
            ∑ i : I, L (Pi.single i 1) • (Y n i.1 - Z i.1) := by
        ext ω
        rw [Pi.sub_apply, hL_decomp (I.restrict (Y n · ω)), hL_decomp (I.restrict (Z · ω)),
          ← Finset.sum_sub_distrib]
        simp [Finset.sum_apply, mul_sub]
      rw [hsub_eq]
      exact (eLpNorm_sum_le (by norm_num)).trans
        (Finset.sum_le_sum fun i _ ↦ (eLpNorm_const_smul _ _ _ _).le)
    have hLZ_gauss := (hasGaussianLaw_of_tendsto_eLpNorm_two hLZ_meas hLY_gauss hLYZ).1
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hZI_meas]
    exact hLZ_gauss.isGaussian_map
  exact IsGaussian.hasGaussianLaw hZI_meas

/-- **Natural-filtration independence from vanishing Gaussian cross-covariances**: if
`Y : S → Ω → ℝ` and `W : T → Ω → ℝ` are jointly Gaussian under `P`
(`IsGaussianProcess (Sum.elim Y W) P`), `W` has strongly measurable coordinates on a preordered
index type `T`, and `cov[Y r, W u; P] = 0` for all `u ≤ s`, then
`MeasurableSpace.comap (Y r) inferInstance` is independent of the natural filtration
`Filtration.natural W hW_sm s` under `P`. -/
theorem IsGaussianProcess.indep_comap_natural_of_covariance_eq_zero
    {S T : Type*} [Preorder T] {Y : S → Ω → ℝ} {W : T → Ω → ℝ}
    (hYW : IsGaussianProcess (Sum.elim Y W) P)
    (hW_sm : ∀ u, StronglyMeasurable (W u)) {r : S} {s : T}
    (hcov : ∀ u ≤ s, cov[Y r, W u; P] = 0) :
    Indep (MeasurableSpace.comap (Y r) inferInstance) (Filtration.natural W hW_sm s) P := by
  let X' : Unit → Ω → ℝ := fun _ ↦ Y r
  let W' : Set.Iic s → Ω → ℝ := fun u ↦ W u.1
  have hcomp : Sum.elim X' W' = Sum.elim Y W ∘ Sum.map (fun _ : Unit ↦ r) Subtype.val := by
    ext x ω
    cases x <;> rfl
  have hXW_gp : IsGaussianProcess (Sum.elim X' W') P := by
    rw [hcomp]
    exact hYW.comp_right _
  have hind_pi : IndepFun (fun ω (_ : Unit) ↦ X' () ω) (fun ω (u : Set.Iic s) ↦ W' u ω) P :=
    hXW_gp.indepFun_of_covariance_eq_zero
      (fun _ ↦ hYW.aemeasurable (.inl r))
      (fun u ↦ (hW_sm u.1).aemeasurable)
      (fun _ u ↦ hcov u.1 u.2)
  have hind : IndepFun (Y r) (fun ω (u : Set.Iic s) ↦ W u.1 ω) P :=
    hind_pi.comp (measurable_pi_apply ()) measurable_id
  rw [Filtration.natural_eq_comap]
  exact hind

end GaussianL2Closure

/-! ### Exact Hölder regularity and sharpness for arbitrary fractional Brownian motions -/

namespace IsFractionalBrownianMotion

section ArbitraryFbmHolder

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Hurst exponent upper bound**: every fractional Brownian motion
`IsFractionalBrownianMotion H X P` with `0 < H` automatically satisfies `H ≤ 1`. -/
theorem le_one (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H) : H ≤ 1 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have h2 : ∫ ω, (X 2 ω - X 0 ω) ^ 2 ∂P = (2 : ℝ) ^ (2 * H) := by
    simpa using hX.integral_sub_sq hH.ne' 0 2
  have h01 : ∫ ω, (X 1 ω - X 0 ω) ^ 2 ∂P = 1 := by
    simpa using hX.integral_sub_sq hH.ne' 0 1
  have h12 : ∫ ω, (X 2 ω - X 1 ω) ^ 2 ∂P = 1 := by
    have hsub := hX.integral_sub_sq hH.ne' 1 2
    norm_num at hsub
    exact hsub
  have hint01 : Integrable (fun ω ↦ (X 1 ω - X 0 ω) ^ 2) P :=
    (hX.isGaussianProcess.hasGaussianLaw_sub (s := 1) (t := 0)).memLp_two.integrable_sq
  have hint12 : Integrable (fun ω ↦ (X 2 ω - X 1 ω) ^ 2) P :=
    (hX.isGaussianProcess.hasGaussianLaw_sub (s := 2) (t := 1)).memLp_two.integrable_sq
  have hint02 : Integrable (fun ω ↦ (X 2 ω - X 0 ω) ^ 2) P :=
    (hX.isGaussianProcess.hasGaussianLaw_sub (s := 2) (t := 0)).memLp_two.integrable_sq
  have hle : (2 : ℝ) ^ (2 * H) ≤ (2 : ℝ) ^ (2 : ℝ) := by
    calc (2 : ℝ) ^ (2 * H)
        = ∫ ω, (X 2 ω - X 0 ω) ^ 2 ∂P := h2.symm
      _ ≤ ∫ ω, (2 * (X 2 ω - X 1 ω) ^ 2 + 2 * (X 1 ω - X 0 ω) ^ 2) ∂P := by
          refine integral_mono hint02 ((hint12.const_mul 2).add (hint01.const_mul 2)) fun ω ↦ ?_
          nlinarith [sq_nonneg ((X 2 ω - X 1 ω) - (X 1 ω - X 0 ω))]
      _ = 2 * (∫ ω, (X 2 ω - X 1 ω) ^ 2 ∂P) + 2 * (∫ ω, (X 1 ω - X 0 ω) ^ 2 ∂P) := by
          rw [integral_add (hint12.const_mul 2) (hint01.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ = (2 : ℝ) ^ (2 : ℝ) := by rw [h12, h01]; norm_num
  have h2H : 2 * H ≤ 2 := (Real.rpow_le_rpow_left_iff one_lt_two).mp hle
  linarith

/-- **Exact `p`-th absolute increment moment** of an arbitrary fractional Brownian motion: for
`0 < H` and `0 < p`,
`∫ ω, |X t ω - X s ω| ^ p ∂P = stdGaussianAbsMoment p * dist s t ^ (p * H)`. -/
theorem integral_abs_sub_rpow (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H)
    {p : ℝ} (hp : 0 < p) (s t : ℝ≥0) :
    ∫ ω, |X t ω - X s ω| ^ p ∂P = stdGaussianAbsMoment p * dist s t ^ (p * H) := by
  set v : ℝ≥0 := (|(t : ℝ) - (s : ℝ)| ^ (2 * H)).toNNReal
  have hlaw := hX.hasLaw_sub hH.ne' s t
  have hcomp : ∫ ω, |X t ω - X s ω| ^ p ∂P = ∫ z, |z| ^ p ∂gaussianReal 0 v :=
    hlaw.integral_comp (f := fun z : ℝ ↦ |z| ^ p) (by fun_prop)
  rw [hcomp]
  have hv_coe : (v : ℝ) = dist s t ^ (2 * H) := by
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _), NNReal.dist_eq, abs_sub_comm]
  by_cases hv : v = 0
  · have hd0 : dist s t = 0 := by
      have hpow0 : dist s t ^ (2 * H) = 0 := by rw [← hv_coe, hv, NNReal.coe_zero]
      exact (Real.rpow_eq_zero dist_nonneg (by positivity)).mp hpow0
    rw [hv, gaussianReal_zero_var, integral_dirac, abs_zero, Real.zero_rpow hp.ne',
      hd0, Real.zero_rpow (by positivity), mul_zero]
  · have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · ring
      · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [hmap, integral_map (by fun_prop) (by fun_prop)]
    have hpull : (fun x : ℝ ↦ |√(v : ℝ) * x| ^ p) =
        fun x : ℝ ↦ dist s t ^ (p * H) * |x| ^ p := funext fun x ↦ by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _)
        (abs_nonneg x), Real.sqrt_eq_rpow, ← Real.rpow_mul (NNReal.coe_nonneg v), hv_coe,
        ← Real.rpow_mul dist_nonneg, show 2 * H * (1 / 2 * p) = p * H by ring]
    rw [hpull, integral_const_mul, ← stdGaussianAbsMoment_def, mul_comm]

/-- **Exact `lintegral` `p`-th increment moment** of an arbitrary fractional Brownian motion. -/
theorem lintegral_edist_rpow (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H)
    {p : ℝ} (hp : 0 < p) (s t : ℝ≥0) :
    ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P =
      ((stdGaussianAbsMoment p).toNNReal : ℝ≥0∞) * edist s t ^ (p * H) := by
  have hlaw := hX.hasLaw_sub hH.ne' t s
  have hint_real := dist_comm t s ▸ hX.integral_abs_sub_rpow hH hp t s
  have hg := hlaw.map_eq ▸
    integrable_abs_rpow_gaussianReal ((|(s : ℝ) - (t : ℝ)| ^ (2 * H)).toNNReal) hp.le
  have hint_X : Integrable (fun ω ↦ |X s ω - X t ω| ^ p) P :=
    (integrable_map_measure hg.aestronglyMeasurable hlaw.aemeasurable).mp hg
  have hlint := ofReal_integral_eq_lintegral_ofReal hint_X
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
  calc ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P
      = ∫⁻ ω, ENNReal.ofReal (|X s ω - X t ω| ^ p) ∂P := lintegral_congr fun ω ↦ by
          rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    _ = ENNReal.ofReal (∫ ω, |X s ω - X t ω| ^ p ∂P) := hlint.symm
    _ = ((stdGaussianAbsMoment p).toNNReal : ℝ≥0∞) * edist s t ^ (p * H) := by
          rw [hint_real, ENNReal.ofReal_mul (stdGaussianAbsMoment_nonneg p),
            ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity), ← edist_dist]
          rfl

/-- Every coordinatewise measurable fractional Brownian motion with `0 < H` satisfies
`IsKolmogorovProcess` with parameters `(p, p * H, (stdGaussianAbsMoment p).toNNReal)` for every
`0 < p`. -/
theorem isKolmogorovProcess (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H)
    (hmeas : ∀ t, Measurable (X t)) {p : ℝ} (hp : 0 < p) :
    IsKolmogorovProcess X P p (p * H) (stdGaussianAbsMoment p).toNNReal :=
  IsKolmogorovProcess.mk_of_secondCountableTopology hmeas
    (fun s t ↦ (hX.lintegral_edist_rpow hH hp s t).le) hp (mul_pos hp hH)

/-- **Kolmogorov moment condition for arbitrary fractional Brownian motions**: every fractional
Brownian motion `IsFractionalBrownianMotion H X P` with `0 < H` satisfies `IsAEKolmogorovProcess`
with parameters `(p, p * H, (stdGaussianAbsMoment p).toNNReal)` for every `0 < p`. -/
theorem isAEKolmogorovProcess (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H)
    {p : ℝ} (hp : 0 < p) :
    IsAEKolmogorovProcess X P p (p * H) (stdGaussianAbsMoment p).toNNReal := by
  let Xm : ℝ≥0 → Ω → ℝ := fun t ↦ (hX.aemeasurable t).mk (X t)
  have hmod : ∀ t, X t =ᵐ[P] Xm t := fun t ↦ (hX.aemeasurable t).ae_eq_mk
  refine ⟨Xm, IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun t ↦ (hX.aemeasurable t).measurable_mk) (fun s t ↦ ?_) hp (mul_pos hp hH), hmod⟩
  have hcongr : (fun ω ↦ edist (Xm s ω) (Xm t ω) ^ p) =ᵐ[P]
      fun ω ↦ edist (X s ω) (X t ω) ^ p := by
    filter_upwards [hmod s, hmod t] with ω hωs hωt
    rw [hωs, hωt]
  rw [lintegral_congr_ae hcongr, hX.lintegral_edist_rpow hH hp s t]

/-- **Almost-sure compact-interval Hölder regularity of fractional Brownian motion**: for every
fractional Brownian motion `IsFractionalBrownianMotion H X P` with `0 < H`, `P`-almost every
sample path starts at `0` and is simultaneously `γ`-Hölder continuous on `[0, T]` for every
exponent `0 < γ < H` and every horizon `T : ℝ≥0`. -/
theorem ae_eval_zero_and_memHolderOn_Icc (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H) :
    ∀ᵐ ω ∂P, X 0 ω = 0 ∧
      ∀ (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < H →
        ∀ T : ℝ≥0, MemHolderOn γ (X · ω) (Set.Icc 0 T) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hseq (m : ℕ) : ∃ Xm : ℝ≥0 → Ω → ℝ,
      IsModification P X Xm ∧ (∀ ω, Continuous (Xm · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0),
        0 < (γ : ℝ) → (γ : ℝ) < H - H / ((m : ℝ) + 2) →
        ∀ T : ℝ≥0, MemHolderOn γ (Xm · ω) (Set.Icc 0 T)) := by
    have hpm : 0 < ((m : ℝ) + 2) / H := div_pos (by positivity) hH
    have hqm : 1 < ((m : ℝ) + 2) / H * H := by
      rw [div_mul_cancel₀ _ hH.ne']
      linarith
    obtain ⟨Xm, hXm_mod, hXm_cont, hXm_hold, _, _⟩ :=
      (hX.isAEKolmogorovProcess hH hpm).exists_locallyHolder_modification_nnreal hqm
    refine ⟨Xm, hXm_mod, hXm_cont, fun ω γ hγ₀ hγ T ↦ hXm_hold ω γ hγ₀ ?_ T⟩
    have hthresh : (((m : ℝ) + 2) / H * H - 1) / (((m : ℝ) + 2) / H) =
        H - H / ((m : ℝ) + 2) := by
      field_simp [hH.ne', (by positivity : (0 : ℝ) < (m : ℝ) + 2).ne']
    rwa [hthresh]
  choose Xm hXm_mod hXm_cont hXm_hold using hseq
  have hind : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ t : ℝ≥0, X t ω = Xm m t ω :=
    ae_all_iff.mpr fun m ↦ (hXm_mod m).indistinguishable_of_continuous
      hX.ae_continuous (.of_forall (hXm_cont m))
  filter_upwards [hX.eval_zero_ae_eq_zero hH, hind] with ω hω0 hωeq
  refine ⟨hω0, fun γ hγ₀ hγ T ↦ ?_⟩
  have hgap : 0 < H - (γ : ℝ) := sub_pos.mpr hγ
  obtain ⟨m, hm⟩ := exists_nat_gt (H / (H - (γ : ℝ)))
  have hdiv_lt : H / ((m : ℝ) + 2) < H - (γ : ℝ) := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
    have hm1 : H < (m : ℝ) * (H - (γ : ℝ)) := (div_lt_iff₀ hgap).mp hm
    nlinarith
  rw [show (X · ω) = (Xm m · ω) from funext (hωeq m)]
  exact hXm_hold m ω γ hγ₀ (by linarith) T

/-- **Almost-sure local Hölder regularity of fractional Brownian motion**: for every fractional
Brownian motion `IsFractionalBrownianMotion H X P` with `0 < H`, `P`-almost every sample path is
locally `γ`-Hölder continuous on `ℝ≥0` simultaneously for all exponents `0 < γ < H`. -/
theorem ae_memHolderLocally (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H) :
    ∀ᵐ ω ∂P, ∀ (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < H → MemHolderLocally γ (X · ω) := by
  filter_upwards [hX.ae_eval_zero_and_memHolderOn_Icc hH] with ω hω γ hγ₀ hγ
  exact memHolderLocally_nnreal_iff.mpr (hω.2 γ hγ₀ hγ)

/-- **Sharpness of the Hölder exponent on `[0, T]`**: for every fractional Brownian motion
`IsFractionalBrownianMotion H X P` with `0 < H`, every exponent `γ : ℝ≥0` with `H < γ`, and every
nontrivial horizon `T : ℝ≥0` with `0 < T`, `P`-almost every sample path fails to be `γ`-Hölder
continuous on `[0, T]`. -/
theorem ae_not_memHolderOn_of_gt (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H)
    {γ : ℝ≥0} (hγ : H < (γ : ℝ)) {T : ℝ≥0} (hT : 0 < T) :
    ∀ᵐ ω ∂P, ¬ MemHolderOn γ (X · ω) (Set.Icc 0 T) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [ae_iff]
  push Not
  let A : ℕ → Set Ω := fun C ↦ {ω | HolderOnWith C γ (X · ω) (Set.Icc 0 T)}
  have hsub : {ω | MemHolderOn γ (X · ω) (Set.Icc 0 T)} ⊆ ⋃ C : ℕ, A C := by
    intro ω hω
    obtain ⟨C₀, hC₀⟩ := memHolderOn_iff.mp hω
    obtain ⟨C, hC⟩ := exists_nat_ge C₀
    exact Set.mem_iUnion.mpr ⟨C, hC₀.mono_const (by exact_mod_cast hC)⟩
  refine measure_mono_null hsub (measure_iUnion_null_iff.mpr fun C ↦ ?_)
  let tk : ℕ → ℝ≥0 := fun k ↦ (2⁻¹ : ℝ≥0) ^ k
  let rk : ℕ → ℝ := fun k ↦ (C : ℝ) * (((2⁻¹ : ℝ) ^ k) ^ ((γ : ℝ) - H))
  have h2_tendsto : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have htk_coe (k : ℕ) : (tk k : ℝ) = (2⁻¹ : ℝ) ^ k := by simp [tk]
  have htk_tendsto : Tendsto (fun k ↦ (tk k : ℝ)) atTop (𝓝 0) := by
    simp_rw [htk_coe]
    exact h2_tendsto
  have htk_le : ∀ᶠ k in atTop, tk k ≤ T := by
    have hT_real : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
    filter_upwards [htk_tendsto.eventually (Iio_mem_nhds hT_real)] with k hk
    exact NNReal.coe_le_coe.mp hk.le
  have hbound : ∀ᶠ k in atTop,
      P (A C) ≤ (gaussianReal 0 1) (Set.Icc (-rk k) (rk k)) := by
    filter_upwards [htk_le] with k hk
    have htk_pos : (0 : ℝ) < (tk k : ℝ) := by
      rw [htk_coe]
      positivity
    let vk : ℝ≥0 := ((tk k : ℝ) ^ (2 * H)).toNNReal
    have hvk_coe : (vk : ℝ) = (tk k : ℝ) ^ (2 * H) :=
      Real.coe_toNNReal _ (Real.rpow_nonneg htk_pos.le _)
    have hsqrt_vk : √(vk : ℝ) = (tk k : ℝ) ^ H := by
      rw [hvk_coe, Real.sqrt_eq_rpow, ← Real.rpow_mul htk_pos.le,
        show 2 * H * (1 / 2) = H by ring]
    have hlaw : HasLaw (X (tk k) - X 0) (gaussianReal 0 vk) P := by
      simpa [vk, NNReal.coe_zero, sub_zero, abs_of_pos htk_pos] using
        hX.hasLaw_sub hH.ne' 0 (tk k)
    let Rk : ℝ := (C : ℝ) * (tk k : ℝ) ^ (γ : ℝ)
    have hAC_sub : A C ⊆ (X (tk k) - X 0) ⁻¹' Set.Icc (-Rk) Rk := by
      intro ω hω
      have hdist := hω.dist_le (x := tk k) (y := 0) ⟨zero_le, hk⟩ ⟨le_rfl, zero_le⟩
      rw [Real.dist_eq, NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_pos htk_pos] at hdist
      exact abs_le.mp hdist
    have hmap_std : gaussianReal 0 vk =
        (gaussianReal 0 1).map (fun z : ℝ ↦ (tk k : ℝ) ^ H * z) := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · ring
      · ext
        simp [← hsqrt_vk, Real.sq_sqrt (NNReal.coe_nonneg vk)]
    have hscale_pos : 0 < (tk k : ℝ) ^ H := Real.rpow_pos_of_pos htk_pos H
    have hpre : (fun z : ℝ ↦ (tk k : ℝ) ^ H * z) ⁻¹' Set.Icc (-Rk) Rk =
        Set.Icc (-rk k) (rk k) := by
      have hrk_eq : Rk / (tk k : ℝ) ^ H = rk k := by
        simp only [Rk, rk, ← htk_coe, mul_div_assoc, ← Real.rpow_sub htk_pos]
      ext z
      simp only [Set.mem_preimage, Set.mem_Icc]
      constructor <;> intro ⟨h1, h2⟩
      · rw [← hrk_eq, ← neg_div]
        exact ⟨(div_le_iff₀' hscale_pos).mpr h1, (le_div_iff₀' hscale_pos).mpr h2⟩
      · rw [← hrk_eq, ← neg_div] at h1
        rw [← hrk_eq] at h2
        exact ⟨(div_le_iff₀' hscale_pos).mp h1, (le_div_iff₀' hscale_pos).mp h2⟩
    calc P (A C)
        ≤ P ((X (tk k) - X 0) ⁻¹' Set.Icc (-Rk) Rk) := measure_mono hAC_sub
      _ = (gaussianReal 0 vk) (Set.Icc (-Rk) Rk) := by
          rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Icc,
            hlaw.map_eq]
      _ = (gaussianReal 0 1) (Set.Icc (-rk k) (rk k)) := by
          rw [hmap_std, Measure.map_apply (by fun_prop) measurableSet_Icc, hpre]
  have hrk_anti : Antitone rk := fun i j hij ↦
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (pow_le_pow_of_le_one (by positivity) (by norm_num) hij) (sub_nonneg.mpr hγ.le))
      (Nat.cast_nonneg C)
  have hIcc_anti : Antitone (fun k ↦ Set.Icc (-rk k) (rk k)) := fun i j hij x hx ↦
    ⟨(neg_le_neg (hrk_anti hij)).trans hx.1, hx.2.trans (hrk_anti hij)⟩
  have hrk_tendsto : Tendsto rk atTop (𝓝 0) := by
    have hpow : Tendsto (fun k ↦ ((2⁻¹ : ℝ) ^ k) ^ ((γ : ℝ) - H)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ x ^ ((γ : ℝ) - H)) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow (sub_pos.mpr hγ).ne'] using
          (Real.continuousAt_rpow_const 0 ((γ : ℝ) - H) (Or.inr (sub_pos.mpr hγ).le)).tendsto
      exact h0.comp h2_tendsto
    simpa [rk] using tendsto_const_nhds.mul hpow
  have hinter_sub : (⋂ k : ℕ, Set.Icc (-rk k) (rk k)) ⊆ ({0} : Set ℝ) := by
    intro x hx
    rw [Set.mem_singleton_iff]
    have habs : ∀ k, |x| ≤ rk k := fun k ↦ abs_le.mpr (Set.mem_iInter.mp hx k)
    exact abs_nonpos_iff.mp (ge_of_tendsto' hrk_tendsto habs)
  have hzero_singleton : (gaussianReal 0 1) ({0} : Set ℝ) = 0 := by
    rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
    simp
  have hmeas_inter : (gaussianReal 0 1) (⋂ k : ℕ, Set.Icc (-rk k) (rk k)) = 0 :=
    measure_mono_null hinter_sub hzero_singleton
  have hmeas_tendsto :
      Tendsto (fun k ↦ (gaussianReal 0 1) (Set.Icc (-rk k) (rk k))) atTop (𝓝 0) := by
    rw [← hmeas_inter]
    exact tendsto_measure_iInter_atTop
      (fun k ↦ measurableSet_Icc.nullMeasurableSet) hIcc_anti ⟨0, measure_ne_top _ _⟩
  exact le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds hmeas_tendsto hbound)
    zero_le

/-- **Sharpness of local Hölder regularity**: for every fractional Brownian motion
`IsFractionalBrownianMotion H X P` with `0 < H` and every exponent `γ : ℝ≥0` with `H < γ`,
`P`-almost every sample path fails to be locally `γ`-Hölder continuous on `ℝ≥0`. -/
theorem ae_not_memHolderLocally_of_gt (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H)
    {γ : ℝ≥0} (hγ : H < (γ : ℝ)) :
    ∀ᵐ ω ∂P, ¬ MemHolderLocally γ (X · ω) := by
  filter_upwards [hX.ae_not_memHolderOn_of_gt hH hγ zero_lt_one] with ω hω hloc
  exact hω (memHolderLocally_nnreal_iff.mp hloc 1)

end ArbitraryFbmHolder

end IsFractionalBrownianMotion

end ProbabilityTheory
