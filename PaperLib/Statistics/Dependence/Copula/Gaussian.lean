module

public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.Distributions.HermiteCovariance
public import PaperLib.Statistics.Dependence.Concordance.Kendall
public import PaperLib.Statistics.Dependence.Copula.Basic
public import PaperLib.Statistics.Dependence.Copula.Sklar
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import PaperLib.Probability.Distributions.GaussianSign
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bivariate Gaussian Copula, Greiner's Identity, and Conditional CDF Kernel

This module develops the bivariate Gaussian copula `ProbabilityTheory.gaussianCopula ρ` extracted
via Sklar's theorem from the standard bivariate Gaussian law `bivariateStdGaussian ρ`, together
with its extremal limits, Greiner's identity for Kendall's tau, its explicit integral
representation, and closed-form conditional cumulative distribution kernel `Copula.condCdf`.

## Main declarations

* `ProbabilityTheory.nullSingletonClass_fst_bivariateStdGaussian`,
  `ProbabilityTheory.nullSingletonClass_snd_bivariateStdGaussian`: atomless marginals of
  `bivariateStdGaussian ρ`.
* `ProbabilityTheory.gaussianCopula`, `ProbabilityTheory.gaussianCopula_def`,
  `ProbabilityTheory.gaussianCopula_eq_sklarCopula`, `ProbabilityTheory.gaussianCopula_swap`,
  `ProbabilityTheory.gaussianCopula_zero`, `ProbabilityTheory.gaussianCopula_one`,
  `ProbabilityTheory.gaussianCopula_neg_one`, `ProbabilityTheory.jointCdf_bivariateStdGaussian`:
  bivariate Gaussian copula, symmetry, extremal identifications with `Copula.indep`,
  `Copula.frechetUpper`, and `Copula.frechetLower`, and Sklar representation.
* `ProbabilityTheory.kendallTau_bivariateStdGaussian`,
  `ProbabilityTheory.eq_sin_pi_div_two_mul_kendallTau_bivariateStdGaussian`,
  `ProbabilityTheory.kendallTau_gaussianCopula_measure`,
  `ProbabilityTheory.eq_sin_pi_div_two_mul_kendallTau_gaussianCopula_measure`: Greiner's arcsine
  identity `τ = (2 / π) * arcsin ρ` and inverse sine identity `ρ = sin ((π / 2) * τ)`.
* `ProbabilityTheory.hasDerivAt_quantile_gaussianReal_zero_one_inv_pdf`,
  `ProbabilityTheory.jointCdf_bivariateStdGaussian_eq_integral`,
  `ProbabilityTheory.gaussianCopula_cdf_eq_integral`,
  `ProbabilityTheory.hasDerivAt_gaussianCopula_cdf_left`,
  `ProbabilityTheory.gaussianCopula_condCdf_eq`, `ProbabilityTheory.gaussianCopula_condCdf_zero`,
  `ProbabilityTheory.antitoneOn_gaussianCopula_condCdf`,
  `ProbabilityTheory.monotoneOn_gaussianCopula_condCdf`,
  `ProbabilityTheory.Copula.condCdf_frechetUpper`,
  `ProbabilityTheory.Copula.condCdf_frechetLower`, `ProbabilityTheory.Copula.condCdf_indep`,
  `ProbabilityTheory.gaussianCopula_one_condCdf_eq`:
  standard normal quantile derivative, integral formula, conditional CDF kernel, monotonicity, and
  degenerate comonotone/countermonotone/independence conditional CDFs.
* `ProbabilityTheory.kendallTau_gaussianCopula_measure_half`,
  `ProbabilityTheory.gaussianCopula_half_ne_indep`,
  `ProbabilityTheory.gaussianCopula_half_ne_frechetUpper`,
  `ProbabilityTheory.map_snd_bivariateStdGaussian_two_ne`: exact evaluations and separation
  witnesses.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Atomless Marginals, Gaussian Copula, and Extremal Cases -/

private lemma clamp_mem_Icc (ρ : ℝ) : max (-1 : ℝ) (min ρ 1) ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_right ρ 1)⟩

private lemma clamp_eq_self {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    max (-1 : ℝ) (min ρ 1) = ρ := by
  rw [min_eq_left hρ.2, max_eq_right hρ.1]

private lemma sq_le_one_of_mem_Icc {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) : ρ ^ 2 ≤ 1 := by
  have hpow : |ρ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg ρ) (abs_le.mpr hρ)
  rwa [sq_abs] at hpow

/-- The first marginal `(bivariateStdGaussian ρ).fst` is atomless for every `ρ : ℝ`. -/
theorem nullSingletonClass_fst_bivariateStdGaussian (ρ : ℝ) :
    NullSingletonClass (bivariateStdGaussian ρ).fst := by
  rw [Measure.fst, map_fst_bivariateStdGaussian]
  exact nullSingletonClass_gaussianReal one_ne_zero

/-- For `ρ ∈ [-1, 1]`, the second marginal `(bivariateStdGaussian ρ).snd` is atomless. -/
theorem nullSingletonClass_snd_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    NullSingletonClass (bivariateStdGaussian ρ).snd := by
  rw [Measure.snd, map_snd_bivariateStdGaussian hρ]
  exact nullSingletonClass_gaussianReal one_ne_zero

/-- The **bivariate Gaussian copula** `gaussianCopula ρ` with correlation parameter `ρ : ℝ`,
extracted via Sklar's theorem from `bivariateStdGaussian (max (-1) (min ρ 1))`. -/
def gaussianCopula (ρ : ℝ) : Copula :=
  @sklarCopula (bivariateStdGaussian (max (-1) (min ρ 1))) inferInstance
    (nullSingletonClass_fst_bivariateStdGaussian _)
    (nullSingletonClass_snd_bivariateStdGaussian
      ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_right ρ 1)⟩)

/-- Definitional unfolding of `ProbabilityTheory.gaussianCopula`. -/
theorem gaussianCopula_def (ρ : ℝ) :
    gaussianCopula ρ =
      @sklarCopula (bivariateStdGaussian (max (-1) (min ρ 1))) inferInstance
        (nullSingletonClass_fst_bivariateStdGaussian _)
        (nullSingletonClass_snd_bivariateStdGaussian
          ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_right ρ 1)⟩) := (rfl)

/-- For `ρ ∈ [-1, 1]`, `gaussianCopula ρ` agrees with `sklarCopula (bivariateStdGaussian ρ)`. -/
theorem gaussianCopula_eq_sklarCopula {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    gaussianCopula ρ =
      @sklarCopula (bivariateStdGaussian ρ) inferInstance
        (nullSingletonClass_fst_bivariateStdGaussian ρ)
        (nullSingletonClass_snd_bivariateStdGaussian hρ) := by
  let _ := nullSingletonClass_fst_bivariateStdGaussian (max (-1) (min ρ 1))
  let _ := nullSingletonClass_snd_bivariateStdGaussian (clamp_mem_Icc ρ)
  let _ := nullSingletonClass_fst_bivariateStdGaussian ρ
  let _ := nullSingletonClass_snd_bivariateStdGaussian hρ
  ext u v
  rw [gaussianCopula_def, sklarCopula_apply, sklarCopula_apply, clamp_eq_self hρ]

/-- For `ρ ∈ [-1, 1]`, `bivariateStdGaussian ρ` is invariant under coordinate swap. -/
theorem bivariateStdGaussian_swap {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (bivariateStdGaussian ρ).map Prod.swap = bivariateStdGaussian ρ := by
  apply Measure.ext_of_charFunDual
  ext L
  let L' : StrongDual ℝ (ℝ × ℝ) :=
    L.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
  have hL'0 : L' (1, 0) = L (0, 1) := rfl
  have hL'1 : L' (0, 1) = L (1, 0) := rfl
  rw [charFunDual_apply, integral_map (by fun_prop) (by fun_prop)]
  change charFunDual (bivariateStdGaussian ρ) L' = charFunDual (bivariateStdGaussian ρ) L
  rw [charFunDual_bivariateStdGaussian hρ L', charFunDual_bivariateStdGaussian hρ L, hL'0, hL'1]
  congr 2
  ring

/-- Every bivariate Gaussian copula is symmetric under coordinate transposition. -/
@[simp] theorem gaussianCopula_swap (ρ : ℝ) : (gaussianCopula ρ).swap = gaussianCopula ρ := by
  have hρ := clamp_mem_Icc ρ
  let _ := nullSingletonClass_fst_bivariateStdGaussian (max (-1) (min ρ 1))
  let _ := nullSingletonClass_snd_bivariateStdGaussian hρ
  ext u v
  rw [Copula.swap_apply, gaussianCopula_def, sklarCopula_apply, sklarCopula_apply]
  have hmeas : MeasurableSet {z : ℝ × ℝ |
      cdf (bivariateStdGaussian (max (-1) (min ρ 1))).fst z.1 ≤ (u : ℝ) ∧
        cdf (bivariateStdGaussian (max (-1) (min ρ 1))).snd z.2 ≤ (v : ℝ)} :=
    (measurableSet_le ((monotone_cdf _).measurable.comp measurable_fst) measurable_const).inter
      (measurableSet_le ((monotone_cdf _).measurable.comp measurable_snd) measurable_const)
  have hsw : ((bivariateStdGaussian (max (-1) (min ρ 1))).map Prod.swap).real
      {z : ℝ × ℝ |
        cdf (bivariateStdGaussian (max (-1) (min ρ 1))).fst z.1 ≤ (u : ℝ) ∧
          cdf (bivariateStdGaussian (max (-1) (min ρ 1))).snd z.2 ≤ (v : ℝ)} =
      (bivariateStdGaussian (max (-1) (min ρ 1))).real
        {z : ℝ × ℝ |
          cdf (bivariateStdGaussian (max (-1) (min ρ 1))).fst z.1 ≤ (u : ℝ) ∧
            cdf (bivariateStdGaussian (max (-1) (min ρ 1))).snd z.2 ≤ (v : ℝ)} := by
    rw [bivariateStdGaussian_swap hρ]
  rw [← hsw, map_measureReal_apply measurable_swap hmeas]
  congr 1
  ext ⟨x, y⟩
  simp only [mem_preimage, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap,
    Measure.fst, Measure.snd, map_fst_bivariateStdGaussian, map_snd_bivariateStdGaussian hρ]
  exact and_comm

/-- At zero correlation, the Gaussian copula equals the independence copula `Copula.indep`. -/
@[simp] theorem gaussianCopula_zero : gaussianCopula 0 = Copula.indep := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  let _ := nullSingletonClass_fst_bivariateStdGaussian 0
  let _ := nullSingletonClass_snd_bivariateStdGaussian h0
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [gaussianCopula_eq_sklarCopula h0]
  ext u v
  rw [sklarCopula_apply, bivariateStdGaussian_zero, ← sklarCopula_apply,
    sklarCopula_prod (gaussianReal 0 1) (gaussianReal 0 1)]

/-- At correlation `1`, `bivariateStdGaussian 1` is the diagonal pushforward of `N(0, 1)`. -/
theorem bivariateStdGaussian_one_eq_map :
    bivariateStdGaussian 1 = (gaussianReal 0 1).map (fun x : ℝ ↦ (x, x)) := by
  rw [bivariateStdGaussian_def]
  have hfun : (fun p : ℝ × ℝ ↦ (p.1, (1 : ℝ) * p.1 + Real.sqrt (1 - (1 : ℝ) ^ 2) * p.2)) =
      (fun x : ℝ ↦ (x, x)) ∘ Prod.fst := by
    ext p <;> simp
  rw [hfun, ← Measure.map_map (by fun_prop) measurable_fst, ← Measure.fst, Measure.fst_prod]

/-- At correlation `1`, `bivariateStdGaussian 1` equals the monotone quantile coupling of
`N(0, 1)` with itself. -/
theorem bivariateStdGaussian_one :
    bivariateStdGaussian 1 = (gaussianReal 0 1).quantileCoupling (gaussianReal 0 1) := by
  rw [bivariateStdGaussian_one_eq_map, Measure.quantileCoupling_def]
  have hfun : (fun t : ℝ ↦ ((gaussianReal 0 1).quantile t, (gaussianReal 0 1).quantile t)) =
      (fun x : ℝ ↦ (x, x)) ∘ (gaussianReal 0 1).quantile := rfl
  rw [hfun, ← Measure.map_map (by fun_prop) (Measure.measurable_quantile _),
    Measure.map_quantile_volume_Ioo]

/-- At correlation `1`, the Gaussian copula equals the Fréchet–Hoeffding upper copula
`Copula.frechetUpper`. -/
@[simp] theorem gaussianCopula_one : gaussianCopula 1 = Copula.frechetUpper := by
  have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  let _ := nullSingletonClass_fst_bivariateStdGaussian 1
  let _ := nullSingletonClass_snd_bivariateStdGaussian h1
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [gaussianCopula_eq_sklarCopula h1]
  ext u v
  rw [sklarCopula_apply, bivariateStdGaussian_one, ← sklarCopula_apply,
    sklarCopula_quantileCoupling]

/-- At correlation `-1`, `bivariateStdGaussian (-1)` is the anti-diagonal pushforward of
`N(0, 1)`. -/
theorem bivariateStdGaussian_neg_one_eq_map :
    bivariateStdGaussian (-1) = (gaussianReal 0 1).map (fun x : ℝ ↦ (x, -x)) := by
  rw [bivariateStdGaussian_def]
  have hfun :
      (fun p : ℝ × ℝ ↦ (p.1, (-1 : ℝ) * p.1 + Real.sqrt (1 - (-1 : ℝ) ^ 2) * p.2)) =
        (fun x : ℝ ↦ (x, -x)) ∘ Prod.fst := by
    ext p <;> simp
  rw [hfun, ← Measure.map_map (by fun_prop) measurable_fst, ← Measure.fst, Measure.fst_prod]

private lemma quantile_gaussianReal_zero_one_one_sub {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianReal 0 1).quantile (1 - t) = -(gaussianReal 0 1).quantile t := by
  have ht' : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one ht',
    TauCeti.Probability.quantile_gaussianReal_zero_one ht,
    show 2 * (1 - t) - 1 = -(2 * t - 1) by ring, Real.erfInv_neg, mul_neg]

/-- At correlation `-1`, `bivariateStdGaussian (-1)` equals the antithetic quantile coupling of
`N(0, 1)` with itself. -/
theorem bivariateStdGaussian_neg_one :
    bivariateStdGaussian (-1) = (gaussianReal 0 1).antitheticCoupling (gaussianReal 0 1) := by
  rw [bivariateStdGaussian_neg_one_eq_map, Measure.antitheticCoupling_def]
  have hae : (fun t : ℝ ↦ ((gaussianReal 0 1).quantile t, (gaussianReal 0 1).quantile (1 - t)))
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ ((gaussianReal 0 1).quantile t, -(gaussianReal 0 1).quantile t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [quantile_gaussianReal_zero_one_one_sub ht]
  rw [Measure.map_congr hae]
  have hfun : (fun t : ℝ ↦ ((gaussianReal 0 1).quantile t, -(gaussianReal 0 1).quantile t)) =
      (fun x : ℝ ↦ (x, -x)) ∘ (gaussianReal 0 1).quantile := rfl
  rw [hfun, ← Measure.map_map (by fun_prop) (Measure.measurable_quantile _),
    Measure.map_quantile_volume_Ioo]

/-- At correlation `-1`, the Gaussian copula equals the Fréchet–Hoeffding lower copula
`Copula.frechetLower`. -/
@[simp] theorem gaussianCopula_neg_one : gaussianCopula (-1) = Copula.frechetLower := by
  have hm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  let _ := nullSingletonClass_fst_bivariateStdGaussian (-1)
  let _ := nullSingletonClass_snd_bivariateStdGaussian hm1
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [gaussianCopula_eq_sklarCopula hm1]
  ext u v
  rw [sklarCopula_apply, bivariateStdGaussian_neg_one, ← sklarCopula_apply,
    sklarCopula_antitheticCoupling]

/-- Sklar representation for `bivariateStdGaussian ρ`: for `ρ ∈ [-1, 1]`,
`jointCdf (bivariateStdGaussian ρ) x y` equals `gaussianCopula ρ` evaluated at the standard normal
marginal CDFs. -/
theorem jointCdf_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (x y : ℝ) :
    jointCdf (bivariateStdGaussian ρ) x y =
      gaussianCopula ρ (cdfUnit (gaussianReal 0 1) x) (cdfUnit (gaussianReal 0 1) y) := by
  let _ := nullSingletonClass_fst_bivariateStdGaussian ρ
  let _ := nullSingletonClass_snd_bivariateStdGaussian hρ
  rw [gaussianCopula_eq_sklarCopula hρ]
  have hsk := jointCdf_eq_sklarCopula (bivariateStdGaussian ρ) x y
  rwa [Measure.fst, Measure.snd, map_fst_bivariateStdGaussian,
    map_snd_bivariateStdGaussian hρ] at hsk

/-- Clamped `Copula.cdf` form of Sklar's representation for `bivariateStdGaussian ρ`. -/
theorem jointCdf_bivariateStdGaussian_eq_cdf {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (x y : ℝ) :
    jointCdf (bivariateStdGaussian ρ) x y =
      (gaussianCopula ρ).cdf (cdf (gaussianReal 0 1) x) (cdf (gaussianReal 0 1) y) := by
  rw [jointCdf_bivariateStdGaussian hρ, Copula.cdf_def, projIcc_cdf, projIcc_cdf]

/-- On `(0, 1)²`, `(gaussianCopula ρ).cdf u v` equals `jointCdf (bivariateStdGaussian ρ)` at the
standard normal quantiles `Φ⁻¹(u)` and `Φ⁻¹(v)`. -/
theorem gaussianCopula_cdf_eq_jointCdf {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianCopula ρ).cdf u v =
      jointCdf (bivariateStdGaussian ρ) ((gaussianReal 0 1).quantile u)
        ((gaussianReal 0 1).quantile v) := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [jointCdf_bivariateStdGaussian_eq_cdf hρ,
    (gaussianReal 0 1).cdf_quantile_of_noAtoms hu.1 hu.2,
    (gaussianReal 0 1).cdf_quantile_of_noAtoms hv.1 hv.2]

/-! ### 2. Greiner's Identity for Bivariate Gaussians and Gaussian Copulas -/

private lemma map_sub_div_sqrt_two_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ((bivariateStdGaussian ρ).prod (bivariateStdGaussian ρ)).map
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((p.1.1 - p.2.1) / Real.sqrt 2,
        (p.1.2 - p.2.2) / Real.sqrt 2)) = bivariateStdGaussian ρ := by
  apply Measure.ext_of_charFunDual
  ext L
  let D : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ :=
    fun p ↦ ((p.1.1 - p.2.1) / Real.sqrt 2, (p.1.2 - p.2.2) / Real.sqrt 2)
  have hD_meas : Measurable D := by fun_prop
  let c : ℝ := (Real.sqrt 2)⁻¹
  let L₁ : StrongDual ℝ (ℝ × ℝ) := c • L
  let L₂ : StrongDual ℝ (ℝ × ℝ) := (-c) • L
  have hLD : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), L (D p) = L₁ p.1 + L₂ p.2 := fun ⟨x, y⟩ ↦ by
    have hvec : D (x, y) = c • x + (-c) • y := by
      ext <;> simp [D, c, sub_eq_add_neg, div_eq_inv_mul, mul_add]
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rfl
  rw [charFunDual_apply, integral_map hD_meas.aemeasurable (by fun_prop)]
  have hexp : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ Complex.exp (↑(L (D p)) * Complex.I)) =
      fun p ↦ Complex.exp (↑(L₁ p.1) * Complex.I) * Complex.exp (↑(L₂ p.2) * Complex.I) := by
    ext p
    rw [hLD p, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp, integral_prod_mul (μ := bivariateStdGaussian ρ) (ν := bivariateStdGaussian ρ)
    (fun x ↦ Complex.exp (↑(L₁ x) * Complex.I)) (fun y ↦ Complex.exp (↑(L₂ y) * Complex.I)),
    ← charFunDual_apply, ← charFunDual_apply,
    charFunDual_bivariateStdGaussian hρ L₁, charFunDual_bivariateStdGaussian hρ L₂,
    charFunDual_bivariateStdGaussian hρ L, ← Complex.exp_add]
  congr 1
  have hc2 : (c : ℂ) ^ 2 + (-c : ℂ) ^ 2 = 1 := by
    have hr : c ^ 2 + (-c) ^ 2 = 1 := by
      dsimp [c]
      rw [neg_sq, inv_pow, Real.sq_sqrt zero_le_two]
      norm_num
    exact_mod_cast hr
  have h10 : (L₁ (1, 0) : ℂ) = (c : ℂ) * (L (1, 0) : ℂ) := by
    change ((c * L (1, 0) : ℝ) : ℂ) = _
    push_cast
    rfl
  have h01 : (L₁ (0, 1) : ℂ) = (c : ℂ) * (L (0, 1) : ℂ) := by
    change ((c * L (0, 1) : ℝ) : ℂ) = _
    push_cast
    rfl
  have h20 : (L₂ (1, 0) : ℂ) = -(c : ℂ) * (L (1, 0) : ℂ) := by
    change (((-c) * L (1, 0) : ℝ) : ℂ) = _
    push_cast
    rfl
  have h21 : (L₂ (0, 1) : ℂ) = -(c : ℂ) * (L (0, 1) : ℂ) := by
    change (((-c) * L (0, 1) : ℝ) : ℂ) = _
    push_cast
    rfl
  rw [h10, h01, h20, h21]
  linear_combination
    -(((L (1, 0) : ℂ) ^ 2 + 2 * (ρ : ℂ) * (L (1, 0) : ℂ) * (L (0, 1) : ℂ) +
      (L (0, 1) : ℂ) ^ 2) / 2) * hc2

private lemma map_inner_pair_stdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ρ, Real.sqrt (1 - ρ ^ 2)]
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map (fun g ↦ (⟪u, g⟫_ℝ, ⟪v, g⟫_ℝ)) =
      bivariateStdGaussian ρ := by
  intro u v
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖ρ‖ ^ 2 + ‖Real.sqrt (1 - ρ ^ 2)‖ ^ 2 = 1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      Real.sq_sqrt (sub_nonneg.mpr (sq_le_one_of_mem_Icc hρ))]
    ring
  have hv : ‖v‖ = 1 := by nlinarith [norm_nonneg v, hv_sq]
  have huv : ⟪u, v⟫_ℝ = ρ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hu0 : u.ofLp 0 = 1 := by simp [u]
    have hu1 : u.ofLp 1 = 0 := by simp [u]
    have hv0 : v.ofLp 0 = ρ := rfl
    have hv1 : v.ofLp 1 = Real.sqrt (1 - ρ ^ 2) := rfl
    simp [hu0, hu1, hv0, hv1]
  apply Measure.ext_of_charFunDual
  ext L
  let t₁ : ℝ := L (1, 0)
  let t₂ : ℝ := L (0, 1)
  have hL_apply : ∀ a b : ℝ, L (a, b) = t₁ * a + t₂ * b := fun a b ↦ by
    have hab : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
    rw [hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp [t₁, t₂]
    ring
  have hlhs : (fun g : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (↑(L (⟪u, g⟫_ℝ, ⟪v, g⟫_ℝ)) * Complex.I)) =
      fun g ↦ Complex.exp (↑(inner ℝ g (t₁ • u + t₂ • v)) * Complex.I) := by
    ext g
    rw [hL_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm u g, real_inner_comm v g]
  rw [charFunDual_apply, integral_map (by fun_prop) (by fun_prop), hlhs, ← charFun_apply,
    charFun_stdGaussian, charFunDual_bivariateStdGaussian hρ L]
  have hnorm_sq : ‖t₁ • u + t₂ • v‖ ^ 2 = t₁ ^ 2 + 2 * ρ * t₁ * t₂ + t₂ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu, hv,
      mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, huv]
    ring
  congr 1
  have hnorm_sqC := congrArg Complex.ofReal hnorm_sq
  push_cast at hnorm_sqC ⊢
  linear_combination -hnorm_sqC / 2

private lemma sign_div_sqrt_two (r : ℝ) : Real.sign (r / Real.sqrt 2) = Real.sign r := by
  have hs : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
  rw [div_eq_inv_mul]
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hs hr), Real.sign_of_neg hr]
  · simp
  · rw [Real.sign_of_pos (mul_pos hs hr), Real.sign_of_pos hr]

/-- **Greiner's identity** for the standard bivariate Gaussian law: for every `ρ ∈ [-1, 1]`,
`kendallTau (bivariateStdGaussian ρ) = (2 / π) * arcsin ρ`. -/
theorem kendallTau_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    kendallTau (bivariateStdGaussian ρ) = (2 / Real.pi) * Real.arcsin ρ := by
  let D : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ :=
    fun p ↦ ((p.1.1 - p.2.1) / Real.sqrt 2, (p.1.2 - p.2.2) / Real.sqrt 2)
  have hD_meas : Measurable D := by fun_prop
  have hkern : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ concordanceKernel p.1 p.2) =
      fun p ↦ Real.sign (D p).1 * Real.sign (D p).2 := by
    ext p
    rw [concordanceKernel_eq_mul_sign]
    dsimp [D]
    rw [sign_div_sqrt_two, sign_div_sqrt_two]
  have hsign_meas : Measurable (fun q : ℝ × ℝ ↦ Real.sign q.1 * Real.sign q.2) := by
    have hm1 : Measurable fun x : ℝ ↦ Real.sign x :=
      (Monotone.measurable fun a b hab ↦ by
        rcases lt_trichotomy a 0 with ha | rfl | ha <;>
          rcases lt_trichotomy b 0 with hb | rfl | hb <;>
          first | linarith | simp [Real.sign_of_neg, Real.sign_of_pos, *])
    exact (hm1.comp measurable_fst).mul (hm1.comp measurable_snd)
  rw [kendallTau_eq_integral, hkern,
    ← integral_map hD_meas.aemeasurable hsign_meas.aestronglyMeasurable,
    map_sub_div_sqrt_two_bivariateStdGaussian hρ]
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ρ, Real.sqrt (1 - ρ ^ 2)]
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖ρ‖ ^ 2 + ‖Real.sqrt (1 - ρ ^ 2)‖ ^ 2 = 1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      Real.sq_sqrt (sub_nonneg.mpr (sq_le_one_of_mem_Icc hρ))]
    ring
  have hv : ‖v‖ = 1 := by nlinarith [norm_nonneg v, hv_sq]
  have huv : ⟪u, v⟫_ℝ = ρ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hu0 : u.ofLp 0 = 1 := by simp [u]
    have hu1 : u.ofLp 1 = 0 := by simp [u]
    have hv0 : v.ofLp 0 = ρ := rfl
    have hv1 : v.ofLp 1 = Real.sqrt (1 - ρ ^ 2) := rfl
    simp [hu0, hu1, hv0, hv1]
  have hmap := map_inner_pair_stdGaussian hρ
  change ∫ q : ℝ × ℝ, Real.sign q.1 * Real.sign q.2 ∂(bivariateStdGaussian ρ) = _
  rw [← hmap, integral_map (by fun_prop) hsign_meas.aestronglyMeasurable]
  simpa only [huv] using integral_sign_inner_mul_sign_inner_stdGaussian_of_norm_eq_one hu hv

/-- Inverse form of Greiner's identity for `bivariateStdGaussian ρ`:
`ρ = sin ((π / 2) * kendallTau (bivariateStdGaussian ρ))` for `ρ ∈ [-1, 1]`. -/
theorem eq_sin_pi_div_two_mul_kendallTau_bivariateStdGaussian
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ρ = Real.sin ((Real.pi / 2) * kendallTau (bivariateStdGaussian ρ)) := by
  rw [kendallTau_bivariateStdGaussian hρ]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [show (Real.pi / 2) * ((2 / Real.pi) * Real.arcsin ρ) = Real.arcsin ρ by field_simp,
    Real.sin_arcsin hρ.1 hρ.2]

/-- **Greiner's identity** for the bivariate Gaussian copula measure `(gaussianCopula ρ).measure`:
for every `ρ ∈ [-1, 1]`, `kendallTau (gaussianCopula ρ).measure = (2 / π) * arcsin ρ`. -/
theorem kendallTau_gaussianCopula_measure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    kendallTau (gaussianCopula ρ).measure = (2 / Real.pi) * Real.arcsin ρ := by
  let _ := nullSingletonClass_fst_bivariateStdGaussian ρ
  let _ := nullSingletonClass_snd_bivariateStdGaussian hρ
  have heq : kendallTau (gaussianCopula ρ).measure = kendallTau (bivariateStdGaussian ρ) :=
    eq_kendallTau_of_sklarCopula_eq
      ((gaussianCopula ρ).sklarCopula_measure.trans (gaussianCopula_eq_sklarCopula hρ))
  exact heq.trans (kendallTau_bivariateStdGaussian hρ)

/-- Inverse form of Greiner's identity for `(gaussianCopula ρ).measure`:
`ρ = sin ((π / 2) * kendallTau (gaussianCopula ρ).measure)` for `ρ ∈ [-1, 1]`. -/
theorem eq_sin_pi_div_two_mul_kendallTau_gaussianCopula_measure
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ρ = Real.sin ((Real.pi / 2) * kendallTau (gaussianCopula ρ).measure) := by
  rw [kendallTau_gaussianCopula_measure hρ]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [show (Real.pi / 2) * ((2 / Real.pi) * Real.arcsin ρ) = Real.arcsin ρ by field_simp,
    Real.sin_arcsin hρ.1 hρ.2]

/-! ### 3. Explicit Gaussian Copula CDF Integral and Conditional CDF Kernel -/

/-- For `u ∈ (0, 1)`, the standard Gaussian quantile function `Φ⁻¹` is differentiable at `u` with
derivative `(φ (Φ⁻¹ u))⁻¹`, where `φ = gaussianPDFReal 0 1`. -/
theorem hasDerivAt_quantile_gaussianReal_zero_one_inv_pdf {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (gaussianReal 0 1).quantile
      (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile u))⁻¹ u := by
  have hy : 2 * u - 1 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hinner : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul 2).sub_const 1
  have hderiv :
      HasDerivAt (fun x : ℝ ↦ Real.sqrt 2 * Real.erfInv (2 * x - 1))
        (Real.sqrt 2 * (Real.sqrt Real.pi / 2 * Real.exp (Real.erfInv (2 * u - 1) ^ 2) * 2))
        u :=
    ((Real.hasDerivAt_erfInv hy).comp u hinner).const_mul (Real.sqrt 2)
  have hcongr : (fun x : ℝ ↦ Real.sqrt 2 * Real.erfInv (2 * x - 1)) =ᶠ[𝓝 u]
      (gaussianReal 0 1).quantile :=
    Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun x hx ↦
      (TauCeti.Probability.quantile_gaussianReal_zero_one hx).symm
  refine (hderiv.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.quantile_gaussianReal_zero_one hu, mul_inv, inv_inv,
    ← Real.exp_neg, neg_neg, mul_pow, Real.sq_sqrt zero_le_two,
    show 2 * Real.erfInv (2 * u - 1) ^ 2 / 2 = Real.erfInv (2 * u - 1) ^ 2 by ring,
    Real.sqrt_mul zero_le_two, mul_comm (Real.sqrt 2) (Real.sqrt Real.pi)]
  ring

/-- Explicit integral representation of the joint CDF of `bivariateStdGaussian ρ` for
`ρ ∈ (-1, 1)` and `x, y : ℝ`. -/
theorem jointCdf_bivariateStdGaussian_eq_integral {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (x y : ℝ) :
    jointCdf (bivariateStdGaussian ρ) x y =
      ∫ z in Set.Iic x,
        cdf (gaussianReal 0 1) ((y - ρ * z) / Real.sqrt (1 - ρ ^ 2)) *
          gaussianPDFReal 0 1 z := by
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by nlinarith [hρ.1, hρ.2])
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, ρ * p.1 + σ * p.2)
  have hΦ_meas : Measurable Φ := by fun_prop
  have hrect : MeasurableSet (Set.Iic x ×ˢ Set.Iic y) := measurableSet_Iic.prod measurableSet_Iic
  rw [jointCdf_def, bivariateStdGaussian_def, map_measureReal_apply hΦ_meas hrect]
  change ((gaussianReal 0 1).prod (gaussianReal 0 1)).real (Φ ⁻¹' (Set.Iic x ×ˢ Set.Iic y)) = _
  rw [← integral_indicator_one (hrect.preimage hΦ_meas)]
  have hint_prod : Integrable
      ((Φ ⁻¹' (Set.Iic x ×ˢ Set.Iic y)).indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_const (1 : ℝ)).indicator (hrect.preimage hΦ_meas)
  change (∫ p : ℝ × ℝ,
      (Φ ⁻¹' (Set.Iic x ×ˢ Set.Iic y)).indicator (fun _ ↦ (1 : ℝ)) p
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) = _
  rw [integral_prod _ hint_prod]
  have hinner : ∀ z : ℝ,
      (∫ w : ℝ, (Φ ⁻¹' (Set.Iic x ×ˢ Set.Iic y)).indicator (fun _ ↦ (1 : ℝ)) (z, w)
        ∂(gaussianReal 0 1)) =
      (Set.Iic x).indicator
        (fun t ↦ cdf (gaussianReal 0 1) ((y - ρ * t) / σ)) z := fun z ↦ by
    by_cases hzx : z ≤ x
    · have hind :
          (fun w : ℝ ↦ (Φ ⁻¹' (Set.Iic x ×ˢ Set.Iic y)).indicator (fun _ ↦ (1 : ℝ)) (z, w)) =
            (Set.Iic ((y - ρ * z) / σ)).indicator 1 := by
        ext w
        simp only [Set.indicator, mem_preimage, mem_prod, mem_Iic, Φ, hzx, true_and]
        have hiff : ρ * z + σ * w ≤ y ↔ w ≤ (y - ρ * z) / σ := by
          rw [le_div_iff₀ hσ_pos]
          constructor <;> intro h <;> linarith
        simp [hiff]
      rw [hind, integral_indicator_one measurableSet_Iic, ← cdf_eq_real, Set.indicator_of_mem hzx]
    · have hind :
          (fun w : ℝ ↦ (Φ ⁻¹' (Set.Iic x ×ˢ Set.Iic y)).indicator (fun _ ↦ (1 : ℝ)) (z, w)) =
            fun _ ↦ 0 := by
        ext w
        simp [Set.indicator, Φ, hzx]
      rw [hind, integral_zero, Set.indicator_of_notMem hzx]
  simp_rw [hinner]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hfn :
      (fun z : ℝ ↦
        gaussianPDFReal 0 1 z •
          (Set.Iic x).indicator (fun t ↦ cdf (gaussianReal 0 1) ((y - ρ * t) / σ)) z) =
        (Set.Iic x).indicator
          (fun z ↦ cdf (gaussianReal 0 1) ((y - ρ * z) / σ) * gaussianPDFReal 0 1 z) := by
    ext z
    by_cases hz : z ∈ Set.Iic x <;> simp [hz, mul_comm]
  rw [hfn, integral_indicator measurableSet_Iic]

/-- **Explicit Gaussian copula CDF integral**: for `ρ ∈ (-1, 1)` and `u, v ∈ (0, 1)`,
`(gaussianCopula ρ).cdf u v = ∫ z in Set.Iic (Φ⁻¹ u), Φ ((Φ⁻¹ v - ρ z) / √(1 - ρ²)) * φ z`. -/
theorem gaussianCopula_cdf_eq_integral {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianCopula ρ).cdf u v =
      ∫ z in Set.Iic ((gaussianReal 0 1).quantile u),
        cdf (gaussianReal 0 1)
          (((gaussianReal 0 1).quantile v - ρ * z) / Real.sqrt (1 - ρ ^ 2)) *
          gaussianPDFReal 0 1 z := by
  rw [gaussianCopula_cdf_eq_jointCdf ⟨hρ.1.le, hρ.2.le⟩ hu hv,
    jointCdf_bivariateStdGaussian_eq_integral hρ]

private lemma continuous_cdf_gaussianReal_zero_one :
    Continuous (cdf (gaussianReal 0 1)) :=
  Differentiable.continuous fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).differentiableAt

private lemma integrable_gaussianCopula_integrand (ρ y : ℝ) :
    Integrable (fun z : ℝ ↦
      cdf (gaussianReal 0 1) ((y - ρ * z) / Real.sqrt (1 - ρ ^ 2)) *
        gaussianPDFReal 0 1 z) volume := by
  have hcont : Continuous (fun z : ℝ ↦
      cdf (gaussianReal 0 1) ((y - ρ * z) / Real.sqrt (1 - ρ ^ 2)) *
        gaussianPDFReal 0 1 z) :=
    (continuous_cdf_gaussianReal_zero_one.comp (by fun_prop)).mul
      (by rw [gaussianPDFReal_def]; fun_prop)
  refine (integrable_gaussianPDFReal 0 1).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  have hpdf := gaussianPDFReal_nonneg 0 1 z
  have hcdf0 := cdf_nonneg (gaussianReal 0 1) ((y - ρ * z) / Real.sqrt (1 - ρ ^ 2))
  have hcdf1 := cdf_le_one (gaussianReal 0 1) ((y - ρ * z) / Real.sqrt (1 - ρ ^ 2))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcdf0 hpdf)]
  exact mul_le_of_le_one_left hpdf hcdf1

private lemma hasDerivAt_integral_Iic_of_continuous_integrable {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_int : Integrable f volume) (t : ℝ) :
    HasDerivAt (fun x ↦ ∫ z in Set.Iic x, f z) (f t) t := by
  have hrew : (fun x : ℝ ↦ ∫ z in Set.Iic x, f z) =
      fun x ↦ (∫ z in Set.Iic (0 : ℝ), f z) + ∫ z in (0 : ℝ)..x, f z := by
    ext x
    linarith [intervalIntegral.integral_Iic_sub_Iic
      (hf_int.integrableOn (s := Set.Iic 0)) (hf_int.integrableOn (s := Set.Iic x))]
  rw [hrew]
  exact (intervalIntegral.integral_hasDerivAt_right hf_int.intervalIntegrable
    (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_cont.continuousAt).const_add _

/-- For `ρ ∈ (-1, 1)` and `u, v ∈ (0, 1)`, the partial derivative of `(gaussianCopula ρ).cdf · v`
at `u` equals `Φ ((Φ⁻¹ v - ρ Φ⁻¹ u) / √(1 - ρ²))`. -/
theorem hasDerivAt_gaussianCopula_cdf_left {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ (gaussianCopula ρ).cdf x v)
      (cdf (gaussianReal 0 1)
        (((gaussianReal 0 1).quantile v - ρ * (gaussianReal 0 1).quantile u) /
          Real.sqrt (1 - ρ ^ 2))) u := by
  let f : ℝ → ℝ := fun z ↦
    cdf (gaussianReal 0 1) (((gaussianReal 0 1).quantile v - ρ * z) / Real.sqrt (1 - ρ ^ 2)) *
      gaussianPDFReal 0 1 z
  have hf_cont : Continuous f :=
    (continuous_cdf_gaussianReal_zero_one.comp (by fun_prop)).mul
      (by rw [gaussianPDFReal_def]; fun_prop)
  have hf_int : Integrable f volume := integrable_gaussianCopula_integrand ρ _
  have hF := (hasDerivAt_integral_Iic_of_continuous_integrable hf_cont hf_int
    ((gaussianReal 0 1).quantile u)).comp u (hasDerivAt_quantile_gaussianReal_zero_one_inv_pdf hu)
  have hcongr : (fun x ↦ ∫ z in Set.Iic ((gaussianReal 0 1).quantile x), f z) =ᶠ[𝓝 u]
      fun x ↦ (gaussianCopula ρ).cdf x v :=
    Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun x hx ↦
      (gaussianCopula_cdf_eq_integral hρ hx hv).symm
  refine (hF.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  have hpdf_ne : gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile u) ≠ 0 :=
    (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  dsimp [f]
  rw [mul_assoc, mul_inv_cancel₀ hpdf_ne, mul_one]

private lemma deriv_gaussianCopula_cdf_one {ρ : ℝ} {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun x ↦ (gaussianCopula ρ).cdf x 1) u = 1 := by
  have hcongr : (fun x : ℝ ↦ (gaussianCopula ρ).cdf x 1) =ᶠ[𝓝 u] fun x : ℝ ↦ x :=
    Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun x hx ↦ by
      dsimp only
      rw [Copula.cdf_of_one_le_right _ _ le_rfl,
        Set.projIcc_of_mem zero_le_one ⟨hx.1.le, hx.2.le⟩]
  rw [Filter.EventuallyEq.deriv_eq hcongr, deriv_id'']

/-- **Closed-form Gaussian copula conditional CDF kernel**: for `ρ ∈ (-1, 1)` and `u, v ∈ (0, 1)`,
`(gaussianCopula ρ).condCdf u v = Φ ((Φ⁻¹ v - ρ Φ⁻¹ u) / √(1 - ρ²))`. -/
theorem gaussianCopula_condCdf_eq {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianCopula ρ).condCdf u v =
      cdf (gaussianReal 0 1)
        (((gaussianReal 0 1).quantile v - ρ * (gaussianReal 0 1).quantile u) /
          Real.sqrt (1 - ρ ^ 2)) := by
  let σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by nlinarith [hρ.1, hρ.2])
  let g : ℝ → ℝ := fun y ↦
    cdf (gaussianReal 0 1)
      (((gaussianReal 0 1).quantile y - ρ * (gaussianReal 0 1).quantile u) / σ)
  have hderiv_q : ∀ {q : ℚ}, v < (q : ℝ) → (q : ℝ) < 1 →
      max 0 (min (deriv (fun x ↦ (gaussianCopula ρ).cdf x (q : ℝ)) u) 1) = g q := by
    intro q hvq hq1
    have hq_mem : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv.1.trans hvq, hq1⟩
    rw [(hasDerivAt_gaussianCopula_cdf_left hρ hu hq_mem).deriv]
    dsimp [g, σ]
    rw [min_eq_left (cdf_le_one _ _), max_eq_right (cdf_nonneg _ _)]
  rw [Copula.condCdf_def]
  simp only [not_lt.mpr hv.1.le, not_le.mpr hv.2, ↓reduceIte]
  have hne : Nonempty {q : ℚ // v < (q : ℝ) ∧ (q : ℝ) ≤ 1} :=
    ⟨⟨1, by exact_mod_cast hv.2, by norm_num⟩⟩
  refine le_antisymm ?_ (le_ciInf fun q ↦ ?_)
  · have hcont_g : ContinuousAt g v :=
      continuous_cdf_gaussianReal_zero_one.continuousAt.comp
        ((((hasDerivAt_quantile_gaussianReal_zero_one_inv_pdf hv).continuousAt.sub
          continuousAt_const).div_const σ))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_g ε hε
    obtain ⟨q, hvq, hq_lt⟩ := exists_rat_btwn (lt_min hv.2 (lt_add_of_pos_right v hδ_pos))
    have hq1 : (q : ℝ) < 1 := hq_lt.trans_le (min_le_left _ _)
    have hdist : dist (q : ℝ) v < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hvq)]
      linarith [hq_lt.trans_le (min_le_right _ _)]
    have hbdd : BddBelow (Set.range fun r : {r : ℚ // v < (r : ℝ) ∧ (r : ℝ) ≤ 1} ↦
        max 0 (min (deriv (fun x ↦ (gaussianCopula ρ).cdf x (r : ℝ)) u) 1)) :=
      ⟨0, fun _ ⟨_, hr⟩ ↦ hr ▸ le_max_left 0 _⟩
    calc ⨅ r : {r : ℚ // v < (r : ℝ) ∧ (r : ℝ) ≤ 1},
            max 0 (min (deriv (fun x ↦ (gaussianCopula ρ).cdf x (r : ℝ)) u) 1)
        ≤ max 0 (min (deriv (fun x ↦ (gaussianCopula ρ).cdf x (q : ℝ)) u) 1) :=
          ciInf_le hbdd ⟨q, hvq, hq1.le⟩
      _ = g q := hderiv_q hvq hq1
      _ ≤ g v + ε := by
          have h := hδ hdist
          rw [Real.dist_eq] at h
          linarith [(abs_lt.mp h).2]
  · rcases eq_or_lt_of_le q.2.2 with hq1 | hq1
    · rw [hq1, deriv_gaussianCopula_cdf_one hu]
      norm_num
      exact cdf_le_one _ _
    · rw [hderiv_q q.2.1 hq1]
      have hq_mem : (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv.1.trans q.2.1, hq1⟩
      have hqle : (gaussianReal 0 1).quantile v ≤ (gaussianReal 0 1).quantile q.1 :=
        (gaussianReal 0 1).monotoneOn_quantile hv hq_mem q.2.1.le
      exact monotone_cdf (gaussianReal 0 1) (div_le_div_of_nonneg_right (sub_le_sub_right hqle _)
        hσ_pos.le)

/-- Boundary value of the Gaussian copula conditional CDF at `v = 0`:
for `ρ ∈ (-1, 1)` and `u ∈ (0, 1)`, `(gaussianCopula ρ).condCdf u 0 = 0`. -/
theorem gaussianCopula_condCdf_zero {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) : (gaussianCopula ρ).condCdf u 0 = 0 := by
  have hσ_pos : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hρ.1, hρ.2])
  have hrc : Tendsto ((gaussianCopula ρ).condCdf u) (𝓝[>] 0)
      (𝓝 ((gaussianCopula ρ).condCdf u 0)) :=
    ((gaussianCopula ρ).isUnitCdf_condCdf u).continuousWithinAt 0 |>.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hq_bot : Tendsto (gaussianReal 0 1).quantile (𝓝[>] 0) atBot :=
    EReal.tendsto_coe_nhds_bot_iff.mp <| by
      simpa using TauCeti.Probability.tendsto_quantile_gaussianReal_nhdsGT_zero 0 1
  have harg : Tendsto
      (fun v : ℝ ↦ ((gaussianReal 0 1).quantile v - ρ * (gaussianReal 0 1).quantile u) /
        Real.sqrt (1 - ρ ^ 2)) (𝓝[>] 0) atBot :=
    Tendsto.atBot_div_const hσ_pos <|
      (tendsto_atBot_add_const_right (𝓝[>] 0) (-(ρ * (gaussianReal 0 1).quantile u))
        hq_bot).congr (fun _ ↦ (sub_eq_add_neg _ _).symm)
  have hcdf_lim : Tendsto
      (fun v : ℝ ↦ cdf (gaussianReal 0 1)
        (((gaussianReal 0 1).quantile v - ρ * (gaussianReal 0 1).quantile u) /
          Real.sqrt (1 - ρ ^ 2))) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_cdf_atBot (gaussianReal 0 1)).comp harg
  have hlim_eq : Tendsto ((gaussianCopula ρ).condCdf u) (𝓝[>] 0) (𝓝 0) :=
    hcdf_lim.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun v hv ↦
      (gaussianCopula_condCdf_eq hρ hu hv).symm)
  exact tendsto_nhds_unique hrc hlim_eq

/-- For positive correlation `ρ ∈ (0, 1)` and any threshold `v : ℝ`, the Gaussian copula
conditional CDF `u ↦ (gaussianCopula ρ).condCdf u v` is antitone on `(0, 1)`. -/
theorem antitoneOn_gaussianCopula_condCdf {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (v : ℝ) :
    AntitoneOn (fun u ↦ (gaussianCopula ρ).condCdf u v) (Set.Ioo (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ h12
  have hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hρ1⟩
  rcases lt_or_ge v 0 with hv0 | hv0
  · simp [Copula.condCdf_of_neg _ _ hv0]
  · rcases eq_or_lt_of_le hv0 with rfl | hv_pos
    · simp [gaussianCopula_condCdf_zero hρ hu₁, gaussianCopula_condCdf_zero hρ hu₂]
    · rcases le_or_gt 1 v with hv1 | hv1
      · simp [Copula.condCdf_of_one_le _ _ hv1]
      · have hv : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv_pos, hv1⟩
        dsimp only
        rw [gaussianCopula_condCdf_eq hρ hu₁ hv, gaussianCopula_condCdf_eq hρ hu₂ hv]
        have hσ_pos : 0 < Real.sqrt (1 - ρ ^ 2) :=
          Real.sqrt_pos.mpr (by nlinarith [hρ.1, hρ.2])
        have hq : (gaussianReal 0 1).quantile u₁ ≤ (gaussianReal 0 1).quantile u₂ :=
          (gaussianReal 0 1).monotoneOn_quantile hu₁ hu₂ h12
        refine monotone_cdf (gaussianReal 0 1) (div_le_div_of_nonneg_right ?_ hσ_pos.le)
        nlinarith

/-- For negative correlation `ρ ∈ (-1, 0)` and any threshold `v : ℝ`, the Gaussian copula
conditional CDF `u ↦ (gaussianCopula ρ).condCdf u v` is monotone on `(0, 1)`. -/
theorem monotoneOn_gaussianCopula_condCdf {ρ : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ < 0) (v : ℝ) :
    MonotoneOn (fun u ↦ (gaussianCopula ρ).condCdf u v) (Set.Ioo (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ h12
  have hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hρ0, by linarith⟩
  rcases lt_or_ge v 0 with hv0 | hv0
  · simp [Copula.condCdf_of_neg _ _ hv0]
  · rcases eq_or_lt_of_le hv0 with rfl | hv_pos
    · simp [gaussianCopula_condCdf_zero hρ hu₁, gaussianCopula_condCdf_zero hρ hu₂]
    · rcases le_or_gt 1 v with hv1 | hv1
      · simp [Copula.condCdf_of_one_le _ _ hv1]
      · have hv : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv_pos, hv1⟩
        dsimp only
        rw [gaussianCopula_condCdf_eq hρ hu₁ hv, gaussianCopula_condCdf_eq hρ hu₂ hv]
        have hσ_pos : 0 < Real.sqrt (1 - ρ ^ 2) :=
          Real.sqrt_pos.mpr (by nlinarith [hρ.1, hρ.2])
        have hq : (gaussianReal 0 1).quantile u₁ ≤ (gaussianReal 0 1).quantile u₂ :=
          (gaussianReal 0 1).monotoneOn_quantile hu₁ hu₂ h12
        refine monotone_cdf (gaussianReal 0 1) (div_le_div_of_nonneg_right ?_ hσ_pos.le)
        nlinarith

namespace Copula

private lemma deriv_frechetUpper_cdf_of_lt {u q : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ≤ 1) (huq : u < q) :
    deriv (fun x ↦ frechetUpper.cdf x q) u = 1 := by
  have hmem : Set.Ioo (0 : ℝ) q ∈ 𝓝 u := Ioo_mem_nhds hu.1 huq
  have heq : (fun x : ℝ ↦ frechetUpper.cdf x q) =ᶠ[𝓝 u] fun x : ℝ ↦ x :=
    Filter.eventually_of_mem hmem fun x hx ↦ by
      have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le.trans hq⟩
      have hq01 : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le.trans huq.le, hq⟩
      dsimp only
      rw [cdf_of_mem_Icc _ hx01 hq01, frechetUpper_apply]
      exact min_eq_left hx.2.le
  rw [Filter.EventuallyEq.deriv_eq heq, deriv_id'']

private lemma deriv_frechetUpper_cdf_of_gt {u q : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hq0 : 0 ≤ q) (hqu : q < u) :
    deriv (fun x ↦ frechetUpper.cdf x q) u = 0 := by
  have hmem : Set.Ioo q 1 ∈ 𝓝 u := Ioo_mem_nhds hqu hu.2
  have heq : (fun x : ℝ ↦ frechetUpper.cdf x q) =ᶠ[𝓝 u] fun _ ↦ q :=
    Filter.eventually_of_mem hmem fun x hx ↦ by
      have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hq0.trans hx.1.le, hx.2.le⟩
      have hq01 : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq0, hqu.le.trans hu.2.le⟩
      dsimp only
      rw [cdf_of_mem_Icc _ hx01 hq01, frechetUpper_apply]
      exact min_eq_right hx.1.le
  rw [Filter.EventuallyEq.deriv_eq heq, deriv_const']

/-- Conditional CDF kernel of the Fréchet–Hoeffding upper-bound (comonotone) copula:
for `u ∈ (0, 1)` and `v : ℝ`, `Copula.frechetUpper.condCdf u v = if u ≤ v then 1 else 0`. -/
theorem condCdf_frechetUpper {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (v : ℝ) :
    frechetUpper.condCdf u v = if u ≤ v then 1 else 0 := by
  rcases lt_or_ge v 0 with hv0 | hv0
  · have hnot : ¬ u ≤ v := not_le.mpr (hv0.trans hu.1)
    simp only [condCdf_of_neg _ _ hv0, hnot, ↓reduceIte]
  · rcases le_or_gt 1 v with hv1 | hv1
    · have huv : u ≤ v := hu.2.le.trans hv1
      simp only [condCdf_of_one_le _ _ hv1, huv, ↓reduceIte]
    · rw [condCdf_def]
      simp only [not_lt.mpr hv0, not_le.mpr hv1, ↓reduceIte]
      have hne : Nonempty {q : ℚ // v < (q : ℝ) ∧ (q : ℝ) ≤ 1} :=
        ⟨⟨1, by exact_mod_cast hv1, by norm_num⟩⟩
      by_cases huv : u ≤ v
      · simp only [huv, ↓reduceIte]
        have hconst : (fun q : {q : ℚ // v < (q : ℝ) ∧ (q : ℝ) ≤ 1} ↦
            max 0 (min (deriv (fun x ↦ frechetUpper.cdf x (q : ℝ)) u) 1)) = fun _ ↦ (1 : ℝ) := by
          ext q
          rw [deriv_frechetUpper_cdf_of_lt hu q.2.2 (huv.trans_lt q.2.1)]
          norm_num
        rw [hconst, ciInf_const]
      · simp only [huv, ↓reduceIte]
        have hvu : v < u := lt_of_not_ge huv
        obtain ⟨q, hvq, hqu⟩ := exists_rat_btwn hvu
        have hq0 : 0 ≤ (q : ℝ) := hv0.trans hvq.le
        have hq1 : (q : ℝ) ≤ 1 := hqu.le.trans hu.2.le
        have hbdd : BddBelow (Set.range fun r : {r : ℚ // v < (r : ℝ) ∧ (r : ℝ) ≤ 1} ↦
            max 0 (min (deriv (fun x ↦ frechetUpper.cdf x (r : ℝ)) u) 1)) :=
          ⟨0, fun _ ⟨_, hr⟩ ↦ hr ▸ le_max_left 0 _⟩
        refine le_antisymm ?_ (le_ciInf fun _ ↦ le_max_left 0 _)
        calc ⨅ r : {r : ℚ // v < (r : ℝ) ∧ (r : ℝ) ≤ 1},
                max 0 (min (deriv (fun x ↦ frechetUpper.cdf x (r : ℝ)) u) 1)
            ≤ max 0 (min (deriv (fun x ↦ frechetUpper.cdf x (q : ℝ)) u) 1) :=
              ciInf_le hbdd ⟨q, hvq, hq1⟩
          _ = 0 := by rw [deriv_frechetUpper_cdf_of_gt hu hq0 hqu]; norm_num

private lemma deriv_frechetLower_cdf_of_gt {u q : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ≤ 1) (huq : 1 - u < q) :
    deriv (fun x ↦ frechetLower.cdf x q) u = 1 := by
  have hmem : Set.Ioo (1 - q) 1 ∈ 𝓝 u := Ioo_mem_nhds (by linarith) hu.2
  have heq : (fun x : ℝ ↦ frechetLower.cdf x q) =ᶠ[𝓝 u] fun x ↦ x + q - 1 :=
    Filter.eventually_of_mem hmem fun x hx ↦ by
      have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2.le⟩
      have hq01 : q ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], hq⟩
      dsimp only
      rw [cdf_of_mem_Icc _ hx01 hq01, frechetLower_apply]
      exact max_eq_left (by linarith [hx.1])
  rw [Filter.EventuallyEq.deriv_eq heq]
  have hd : HasDerivAt (fun x : ℝ ↦ x + q - 1) 1 u := by
    simpa using ((hasDerivAt_id u).add_const q).sub_const 1
  exact hd.deriv

private lemma deriv_frechetLower_cdf_of_lt {u q : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hq0 : 0 ≤ q) (hqu : q < 1 - u) :
    deriv (fun x ↦ frechetLower.cdf x q) u = 0 := by
  have hmem : Set.Ioo 0 (1 - q) ∈ 𝓝 u := Ioo_mem_nhds hu.1 (by linarith)
  have heq : (fun x : ℝ ↦ frechetLower.cdf x q) =ᶠ[𝓝 u] fun _ ↦ 0 :=
    Filter.eventually_of_mem hmem fun x hx ↦ by
      have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, by linarith [hx.2]⟩
      have hq01 : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq0, by linarith [hu.1]⟩
      dsimp only
      rw [cdf_of_mem_Icc _ hx01 hq01, frechetLower_apply]
      exact max_eq_right (by linarith [hx.2])
  rw [Filter.EventuallyEq.deriv_eq heq, deriv_const']

/-- Conditional CDF kernel of the Fréchet–Hoeffding lower-bound (countermonotone) copula:
for `u ∈ (0, 1)` and `v : ℝ`, `Copula.frechetLower.condCdf u v = if 1 - u ≤ v then 1 else 0`. -/
theorem condCdf_frechetLower {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (v : ℝ) :
    frechetLower.condCdf u v = if 1 - u ≤ v then 1 else 0 := by
  rcases lt_or_ge v 0 with hv0 | hv0
  · have hnot : ¬ 1 - u ≤ v := not_le.mpr (by linarith [hu.2])
    simp only [condCdf_of_neg _ _ hv0, hnot, ↓reduceIte]
  · rcases le_or_gt 1 v with hv1 | hv1
    · have huv : 1 - u ≤ v := by linarith [hu.1]
      simp only [condCdf_of_one_le _ _ hv1, huv, ↓reduceIte]
    · rw [condCdf_def]
      simp only [not_lt.mpr hv0, not_le.mpr hv1, ↓reduceIte]
      have hne : Nonempty {q : ℚ // v < (q : ℝ) ∧ (q : ℝ) ≤ 1} :=
        ⟨⟨1, by exact_mod_cast hv1, by norm_num⟩⟩
      by_cases huv : 1 - u ≤ v
      · simp only [huv, ↓reduceIte]
        have hconst : (fun q : {q : ℚ // v < (q : ℝ) ∧ (q : ℝ) ≤ 1} ↦
            max 0 (min (deriv (fun x ↦ frechetLower.cdf x (q : ℝ)) u) 1)) = fun _ ↦ (1 : ℝ) := by
          ext q
          rw [deriv_frechetLower_cdf_of_gt hu q.2.2 (huv.trans_lt q.2.1)]
          norm_num
        rw [hconst, ciInf_const]
      · simp only [huv, ↓reduceIte]
        have hvu : v < 1 - u := lt_of_not_ge huv
        obtain ⟨q, hvq, hqu⟩ := exists_rat_btwn hvu
        have hq0 : 0 ≤ (q : ℝ) := hv0.trans hvq.le
        have hq1 : (q : ℝ) ≤ 1 := by linarith [hu.1]
        have hbdd : BddBelow (Set.range fun r : {r : ℚ // v < (r : ℝ) ∧ (r : ℝ) ≤ 1} ↦
            max 0 (min (deriv (fun x ↦ frechetLower.cdf x (r : ℝ)) u) 1)) :=
          ⟨0, fun _ ⟨_, hr⟩ ↦ hr ▸ le_max_left 0 _⟩
        refine le_antisymm ?_ (le_ciInf fun _ ↦ le_max_left 0 _)
        calc ⨅ r : {r : ℚ // v < (r : ℝ) ∧ (r : ℝ) ≤ 1},
                max 0 (min (deriv (fun x ↦ frechetLower.cdf x (r : ℝ)) u) 1)
            ≤ max 0 (min (deriv (fun x ↦ frechetLower.cdf x (q : ℝ)) u) 1) :=
              ciInf_le hbdd ⟨q, hvq, hq1⟩
          _ = 0 := by rw [deriv_frechetLower_cdf_of_lt hu hq0 hqu]; norm_num

/-- Conditional CDF kernel of the independence copula: for `u ∈ (0, 1)` and `v : ℝ`,
`Copula.indep.condCdf u v = Set.projIcc 0 1 zero_le_one v`. -/
theorem condCdf_indep {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (v : ℝ) :
    indep.condCdf u v = (Set.projIcc 0 1 zero_le_one v : ℝ) := by
  rcases lt_or_ge v 0 with hv0 | hv0
  · rw [condCdf_of_neg _ _ hv0, Set.projIcc_of_le_left zero_le_one hv0.le]
  · rcases le_or_gt 1 v with hv1 | hv1
    · rw [condCdf_of_one_le _ _ hv1, Set.projIcc_of_right_le zero_le_one hv1]
    · rw [condCdf_def, Set.projIcc_of_mem zero_le_one ⟨hv0, hv1.le⟩]
      simp only [not_lt.mpr hv0, not_le.mpr hv1, ↓reduceIte]
      have hderiv : ∀ q : {q : ℚ // v < (q : ℝ) ∧ (q : ℝ) ≤ 1},
          max 0 (min (deriv (fun x ↦ indep.cdf x (q : ℝ)) u) 1) = (q : ℝ) := fun q ↦ by
        have hq0 : 0 ≤ (q.1 : ℝ) := hv0.trans q.2.1.le
        have heq : (fun x : ℝ ↦ indep.cdf x (q.1 : ℝ)) =ᶠ[𝓝 u] fun x ↦ x * (q.1 : ℝ) :=
          Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun x hx ↦ by
            dsimp only
            rw [cdf_of_mem_Icc _ ⟨hx.1.le, hx.2.le⟩ ⟨hq0, q.2.2⟩, indep_apply]
        have hd : HasDerivAt (fun x : ℝ ↦ x * (q.1 : ℝ)) (q.1 : ℝ) u := by
          simpa using (hasDerivAt_id u).mul_const (q.1 : ℝ)
        rw [Filter.EventuallyEq.deriv_eq heq, hd.deriv, min_eq_left q.2.2, max_eq_right hq0]
      simp_rw [hderiv]
      have hne : Nonempty {q : ℚ // v < (q : ℝ) ∧ (q : ℝ) ≤ 1} :=
        ⟨⟨1, by exact_mod_cast hv1, by norm_num⟩⟩
      have hbdd : BddBelow (Set.range fun q : {q : ℚ // v < (q : ℝ) ∧ (q : ℝ) ≤ 1} ↦ (q.1 : ℝ)) :=
        ⟨v, fun _ ⟨q, hq⟩ ↦ hq ▸ q.2.1.le⟩
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_ciInf fun q ↦ q.2.1.le)
      obtain ⟨q, hvq, hq_lt⟩ := exists_rat_btwn (lt_min hv1 (lt_add_of_pos_right v hε))
      exact (ciInf_le hbdd ⟨q, hvq, (hq_lt.trans_le (min_le_left _ _)).le⟩).trans
        (hq_lt.trans_le (min_le_right _ _)).le

end Copula

/-- Conditional CDF kernel of the comonotone Gaussian copula `gaussianCopula 1`:
for `u ∈ (0, 1)` and `v : ℝ`, `(gaussianCopula 1).condCdf u v = if u ≤ v then 1 else 0`. -/
theorem gaussianCopula_one_condCdf_eq {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (v : ℝ) :
    (gaussianCopula 1).condCdf u v = if u ≤ v then 1 else 0 := by
  rw [gaussianCopula_one, Copula.condCdf_frechetUpper hu v]

/-! ### 4. Exact Evaluations and Separation Witnesses -/

/-- Exact evaluation at `ρ = 0`: `kendallTau (gaussianCopula 0).measure = 0`. -/
theorem kendallTau_gaussianCopula_measure_zero :
    kendallTau (gaussianCopula 0).measure = 0 := by
  rw [kendallTau_gaussianCopula_measure (by norm_num), Real.arcsin_zero, mul_zero]

/-- Exact evaluation at `ρ = 1`: `kendallTau (gaussianCopula 1).measure = 1`. -/
theorem kendallTau_gaussianCopula_measure_one :
    kendallTau (gaussianCopula 1).measure = 1 := by
  rw [kendallTau_gaussianCopula_measure (by norm_num), Real.arcsin_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Exact evaluation at `ρ = -1`: `kendallTau (gaussianCopula (-1)).measure = -1`. -/
theorem kendallTau_gaussianCopula_measure_neg_one :
    kendallTau (gaussianCopula (-1)).measure = -1 := by
  rw [kendallTau_gaussianCopula_measure (by norm_num), Real.arcsin_neg_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Positive non-extremal evaluation witness at `ρ = 1 / 2`:
`kendallTau (gaussianCopula (1 / 2)).measure = 1 / 3`. -/
theorem kendallTau_gaussianCopula_measure_half :
    kendallTau (gaussianCopula (1 / 2)).measure = 1 / 3 := by
  have harc : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [kendallTau_gaussianCopula_measure (by norm_num), harc]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  norm_num

/-- Strict separation witness: `gaussianCopula (1 / 2) ≠ Copula.indep`. -/
theorem gaussianCopula_half_ne_indep : gaussianCopula (1 / 2) ≠ Copula.indep := by
  intro h
  have htau := congrArg (fun C : Copula ↦ kendallTau C.measure) h
  rw [kendallTau_gaussianCopula_measure_half, Copula.measure_indep, kendallTau_prod] at htau
  norm_num at htau

/-- Strict separation witness: `gaussianCopula (1 / 2) ≠ Copula.frechetUpper`. -/
theorem gaussianCopula_half_ne_frechetUpper : gaussianCopula (1 / 2) ≠ Copula.frechetUpper := by
  intro h
  have htau := congrArg (fun C : Copula ↦ kendallTau C.measure) h
  rw [kendallTau_gaussianCopula_measure_half, Copula.measure_frechetUpper_eq_quantileCoupling,
    kendallTau_quantileCoupling] at htau
  norm_num at htau

/-- Parameter-range sharpness witness: for `ρ = 2 ∉ [-1, 1]`, the second marginal of
`bivariateStdGaussian 2` is `gaussianReal 0 4 ≠ gaussianReal 0 1`. -/
theorem map_snd_bivariateStdGaussian_two_ne :
    (bivariateStdGaussian 2).map Prod.snd ≠ gaussianReal 0 1 := by
  rw [bivariateStdGaussian_def, Measure.map_map measurable_snd (by fun_prop)]
  have hzero : 1 - (2 : ℝ) ^ 2 ≤ 0 := by norm_num
  have hfun :
      (Prod.snd ∘ fun p : ℝ × ℝ ↦ (p.1, 2 * p.1 + Real.sqrt (1 - (2 : ℝ) ^ 2) * p.2)) =
        (fun x : ℝ ↦ 2 * x) ∘ Prod.fst := by
    ext p
    simp [Real.sqrt_eq_zero_of_nonpos hzero]
  rw [hfun, ← Measure.map_map (by fun_prop) measurable_fst, ← Measure.fst, Measure.fst_prod,
    gaussianReal_map_const_mul, ne_eq, gaussianReal_ext_iff]
  intro ⟨_, hv⟩
  have hcoe := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hv
  norm_num at hcoe

end ProbabilityTheory
