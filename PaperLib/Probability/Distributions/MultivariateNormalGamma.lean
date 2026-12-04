/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Multivariate Normal-Gamma Probability Distributions

Defines the canonical multivariate Normal-Gamma distribution $\mathcal{NG}_\iota(\mu, S, a, b)$ on
`EuclideanSpace ℝ ι × ℝ`, modeling the hierarchical family
$$\beta \mid \tau^2 \sim \mathcal{N}_\iota(\mu, \tau^{-2} S), \qquad
  \tau^2 \sim \mathcal{G}(a / 2, b / 2),$$
together with its real and extended-nonnegative-real probability density functions, measurability,
normalization, probability-measure property, gamma precision marginal, expectation of precision,
and predictive squared-error second-moment identity.

## Main declarations

- `ProbabilityTheory.normalGammaPDFReal`, `ProbabilityTheory.normalGammaPDFReal_def`,
  `ProbabilityTheory.normalGammaPDFReal_apply`, `ProbabilityTheory.normalGammaPDFReal_of_pos`,
  `ProbabilityTheory.normalGammaPDFReal_of_nonpos`, `ProbabilityTheory.normalGammaPDFReal_nonneg`,
  `ProbabilityTheory.normalGammaPDFReal_pos`, `ProbabilityTheory.measurable_normalGammaPDFReal`.
- `ProbabilityTheory.normalGammaPDF`, `ProbabilityTheory.normalGammaPDF_def`,
  `ProbabilityTheory.normalGammaPDF_apply`, `ProbabilityTheory.toReal_normalGammaPDF`,
  `ProbabilityTheory.normalGammaPDF_lt_top`, `ProbabilityTheory.normalGammaPDF_ne_top`,
  `ProbabilityTheory.measurable_normalGammaPDF`.
- `ProbabilityTheory.normalGammaMeasure`, `ProbabilityTheory.normalGammaMeasure_def`,
  `ProbabilityTheory.normalGammaMeasure_apply`.
- `ProbabilityTheory.lintegral_normalGammaPDF_eq_one`,
  `ProbabilityTheory.integral_normalGammaPDFReal_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_normalGammaMeasure`.
- `ProbabilityTheory.normalGammaMeasure_map_snd`,
  `ProbabilityTheory.integral_snd_normalGammaMeasure`,
  `ProbabilityTheory.integral_snd_mul_sq_sub_inner_normalGammaMeasure`.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

section MultivariateNormalGamma

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real-valued probability density function of the multivariate Normal-Gamma distribution
$\mathcal{NG}_\iota(\mu, S, a, b)$ on `EuclideanSpace ℝ ι × ℝ`, given on `{θ | 0 < θ.2}` by
the product of the conditional multivariate Gaussian density with covariance `θ.2⁻¹ • S` and
the Gamma$(a / 2, b / 2)$ precision density, and `0` for `θ.2 ≤ 0`. -/
noncomputable def normalGammaPDFReal (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (a b : ℝ)
    (θ : EuclideanSpace ℝ ι × ℝ) : ℝ :=
  if 0 < θ.2 then
    TauCeti.Probability.multivariateGaussianPDFReal μ (θ.2⁻¹ • S) θ.1 *
      gammaPDFReal (a / 2) (b / 2) θ.2
  else 0

/-- Definitional unfolding of `normalGammaPDFReal`. -/
theorem normalGammaPDFReal_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (a b : ℝ) :
    normalGammaPDFReal μ S a b = fun θ ↦
      if 0 < θ.2 then
        TauCeti.Probability.multivariateGaussianPDFReal μ (θ.2⁻¹ • S) θ.1 *
          gammaPDFReal (a / 2) (b / 2) θ.2
      else 0 := by rfl

/-- Pointwise evaluation of `normalGammaPDFReal`. -/
@[simp, grind =]
theorem normalGammaPDFReal_apply (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (a b : ℝ)
    (θ : EuclideanSpace ℝ ι × ℝ) :
    normalGammaPDFReal μ S a b θ =
      if 0 < θ.2 then
        TauCeti.Probability.multivariateGaussianPDFReal μ (θ.2⁻¹ • S) θ.1 *
          gammaPDFReal (a / 2) (b / 2) θ.2
      else 0 := by rfl

/-- Pointwise formula for `normalGammaPDFReal` when the precision coordinate is positive. -/
theorem normalGammaPDFReal_of_pos (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (a b : ℝ)
    {θ : EuclideanSpace ℝ ι × ℝ} (hθ : 0 < θ.2) :
    normalGammaPDFReal μ S a b θ =
      TauCeti.Probability.multivariateGaussianPDFReal μ (θ.2⁻¹ • S) θ.1 *
        gammaPDFReal (a / 2) (b / 2) θ.2 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hθ h

/-- `normalGammaPDFReal` vanishes when the precision coordinate is nonpositive. -/
theorem normalGammaPDFReal_of_nonpos (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (a b : ℝ)
    {θ : EuclideanSpace ℝ ι × ℝ} (hθ : θ.2 ≤ 0) :
    normalGammaPDFReal μ S a b θ = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hθ)

/-- Nonnegativity of `normalGammaPDFReal` for positive shape and rate parameters. -/
theorem normalGammaPDFReal_nonneg (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : EuclideanSpace ℝ ι × ℝ) :
    0 ≤ normalGammaPDFReal μ S a b θ := by
  rw [normalGammaPDFReal_apply]
  split_ifs with h
  · exact mul_nonneg
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ (θ.2⁻¹ • S) θ.1)
      (gammaPDFReal_nonneg (half_pos ha) (half_pos hb) θ.2)
  · exact le_rfl

/-- Strict positivity of `normalGammaPDFReal` for positive-definite `S`, positive shape and rate,
and positive precision coordinate. -/
theorem normalGammaPDFReal_pos (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {θ : EuclideanSpace ℝ ι × ℝ} (hθ : 0 < θ.2) :
    0 < normalGammaPDFReal μ S a b θ := by
  rw [normalGammaPDFReal_of_pos μ S a b hθ]
  have hS' : (θ.2⁻¹ • S).PosDef := hS.smul (inv_pos.mpr hθ)
  exact mul_pos
    (TauCeti.Probability.multivariateGaussianPDFReal_pos hS'.det_pos μ θ.1)
    (gammaPDFReal_pos (half_pos ha) (half_pos hb) hθ)

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec (A : Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ A.mulVec y.ofLp := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  exact Matrix.inner_toEuclideanCLM A x y

private lemma measurable_gaussianPDFReal_inv_smul (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measurable fun θ : EuclideanSpace ℝ ι × ℝ ↦
      TauCeti.Probability.multivariateGaussianPDFReal μ (θ.2⁻¹ • S) θ.1 := by
  have hdef : (fun θ : EuclideanSpace ℝ ι × ℝ ↦
        TauCeti.Probability.multivariateGaussianPDFReal μ (θ.2⁻¹ • S) θ.1) =
      fun θ ↦ (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (θ.2⁻¹ • S).det ^ (-(1 : ℝ) / 2) *
        exp (-⟪θ.1 - μ, (θ.2⁻¹ • S)⁻¹.toEuclideanLin (θ.1 - μ)⟫ / 2) := by
    ext θ
    exact congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def μ (θ.2⁻¹ • S)) θ.1
  rw [hdef]
  have hdet_eq : (fun θ : EuclideanSpace ℝ ι × ℝ ↦ (θ.2⁻¹ • S).det) =
      fun θ ↦ (θ.2⁻¹) ^ Fintype.card ι * S.det := by
    ext θ
    simp
  have hdet_meas : Measurable fun θ : EuclideanSpace ℝ ι × ℝ ↦ (θ.2⁻¹ • S).det := by
    rw [hdet_eq]
    fun_prop
  have hinv_entry : ∀ i j : ι, Measurable fun θ : EuclideanSpace ℝ ι × ℝ ↦ (θ.2⁻¹ • S)⁻¹ i j := by
    intro i j
    have hEq : (fun θ : EuclideanSpace ℝ ι × ℝ ↦ (θ.2⁻¹ • S)⁻¹ i j) =
        fun θ ↦ ((θ.2⁻¹ ^ Fintype.card ι * S.det)⁻¹ * θ.2⁻¹ ^ (Fintype.card ι - 1)) *
          S.adjugate i j := by
      ext θ
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.det_smul, Matrix.adjugate_smul]
      simp [Matrix.smul_apply, smul_eq_mul, mul_assoc]
    rw [hEq]
    fun_prop
  have hquad_eq : (fun θ : EuclideanSpace ℝ ι × ℝ ↦
        ⟪θ.1 - μ, (θ.2⁻¹ • S)⁻¹.toEuclideanLin (θ.1 - μ)⟫) =
      fun θ ↦ ∑ i : ι, ∑ j : ι, (θ.1 i - μ i) * ((θ.2⁻¹ • S)⁻¹ i j * (θ.1 j - μ j)) := by
    ext θ
    rw [inner_toEuclideanLin_eq_dotProduct_mulVec]
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hquad_meas : Measurable fun θ : EuclideanSpace ℝ ι × ℝ ↦
      ⟪θ.1 - μ, (θ.2⁻¹ • S)⁻¹.toEuclideanLin (θ.1 - μ)⟫ := by
    rw [hquad_eq]
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
    have h1 : Measurable fun θ : EuclideanSpace ℝ ι × ℝ ↦ θ.1 i - μ i := by
      have hcoord : Continuous fun x : EuclideanSpace ℝ ι ↦ x i :=
        PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i
      exact (hcoord.measurable.comp measurable_fst).sub measurable_const
    have h2 : Measurable fun θ : EuclideanSpace ℝ ι × ℝ ↦ θ.1 j - μ j := by
      have hcoord : Continuous fun x : EuclideanSpace ℝ ι ↦ x j :=
        PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j
      exact (hcoord.measurable.comp measurable_fst).sub measurable_const
    exact h1.mul ((hinv_entry i j).mul h2)
  exact (measurable_const.mul (hdet_meas.pow_const _)).mul (hquad_meas.neg.div_const 2).exp

/-- Measurability of `normalGammaPDFReal μ S a b`. -/
@[fun_prop]
theorem measurable_normalGammaPDFReal (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (a b : ℝ) :
    Measurable (normalGammaPDFReal μ S a b) := by
  rw [normalGammaPDFReal_def]
  have hset : MeasurableSet {θ : EuclideanSpace ℝ ι × ℝ | 0 < θ.2} :=
    measurableSet_lt measurable_const measurable_snd
  refine Measurable.ite hset ?_ measurable_const
  exact (measurable_gaussianPDFReal_inv_smul μ S).mul
    ((measurable_gammaPDFReal (a / 2) (b / 2)).comp measurable_snd)

/-- Extended-nonnegative-real probability density function of the multivariate Normal-Gamma
distribution $\mathcal{NG}_\iota(\mu, S, a, b)$. -/
noncomputable def normalGammaPDF (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (a b : ℝ)
    (θ : EuclideanSpace ℝ ι × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (normalGammaPDFReal μ S a b θ)

/-- Definitional unfolding of `normalGammaPDF`. -/
theorem normalGammaPDF_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (a b : ℝ) :
    normalGammaPDF μ S a b = fun θ ↦ ENNReal.ofReal (normalGammaPDFReal μ S a b θ) := by rfl

/-- Pointwise evaluation of `normalGammaPDF`. -/
@[simp, grind =]
theorem normalGammaPDF_apply (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (a b : ℝ)
    (θ : EuclideanSpace ℝ ι × ℝ) :
    normalGammaPDF μ S a b θ = ENNReal.ofReal (normalGammaPDFReal μ S a b θ) := by rfl

/-- Recovering `normalGammaPDFReal` from `normalGammaPDF` via `ENNReal.toReal`. -/
theorem toReal_normalGammaPDF (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : EuclideanSpace ℝ ι × ℝ) :
    (normalGammaPDF μ S a b θ).toReal = normalGammaPDFReal μ S a b θ :=
  ENNReal.toReal_ofReal (normalGammaPDFReal_nonneg μ S ha hb θ)

/-- `normalGammaPDF` is strictly less than `⊤` everywhere. -/
theorem normalGammaPDF_lt_top (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (a b : ℝ)
    (θ : EuclideanSpace ℝ ι × ℝ) :
    normalGammaPDF μ S a b θ < ⊤ :=
  ENNReal.ofReal_lt_top

/-- `normalGammaPDF` is never `⊤`. -/
theorem normalGammaPDF_ne_top (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (a b : ℝ)
    (θ : EuclideanSpace ℝ ι × ℝ) :
    normalGammaPDF μ S a b θ ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- Measurability of `normalGammaPDF μ S a b`. -/
@[fun_prop]
theorem measurable_normalGammaPDF (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (a b : ℝ) :
    Measurable (normalGammaPDF μ S a b) :=
  (measurable_normalGammaPDFReal μ S a b).ennreal_ofReal

/-- The multivariate Normal-Gamma measure $\mathcal{NG}_\iota(\mu, S, a, b)$ on
`EuclideanSpace ℝ ι × ℝ`, defined as Lebesgue product measure weighted by `normalGammaPDF`. -/
noncomputable def normalGammaMeasure (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (a b : ℝ) :
    Measure (EuclideanSpace ℝ ι × ℝ) :=
  (volume.prod volume).withDensity (normalGammaPDF μ S a b)

/-- Definitional unfolding of `normalGammaMeasure`. -/
theorem normalGammaMeasure_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (a b : ℝ) :
    normalGammaMeasure μ S a b =
      (volume.prod volume).withDensity (normalGammaPDF μ S a b) := by rfl

/-- Measure of a measurable set under `normalGammaMeasure`. -/
theorem normalGammaMeasure_apply (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (a b : ℝ)
    {s : Set (EuclideanSpace ℝ ι × ℝ)} (hs : MeasurableSet s) :
    normalGammaMeasure μ S a b s = ∫⁻ θ in s, normalGammaPDF μ S a b θ ∂(volume.prod volume) :=
  withDensity_apply _ hs

private lemma lintegral_multivariateGaussianPDF_eq_one (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    ∫⁻ x, TauCeti.Probability.multivariateGaussianPDF μ S x = 1 := by
  have hmeas := TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ
  have h1 : (multivariateGaussian μ S) Set.univ = 1 := measure_univ
  rw [hmeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  exact h1

private lemma normalGammaPDF_eq_mul_of_pos (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (a b : ℝ) {β : EuclideanSpace ℝ ι} {t : ℝ} (ht : 0 < t) :
    normalGammaPDF μ S a b (β, t) =
      TauCeti.Probability.multivariateGaussianPDF μ (t⁻¹ • S) β *
        gammaPDF (a / 2) (b / 2) t := by
  rw [normalGammaPDF_apply, normalGammaPDFReal_of_pos μ S a b (θ := (β, t)) ht,
    ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ (t⁻¹ • S) β),
    TauCeti.Probability.multivariateGaussianPDF_def, gammaPDF_of_nonneg ht.le]
  have hpdf : gammaPDFReal (a / 2) (b / 2) t =
      (b / 2) ^ (a / 2) / Real.Gamma (a / 2) * t ^ (a / 2 - 1) * exp (-((b / 2) * t)) :=
    TauCeti.Probability.gammaPDFReal_of_nonneg ht.le
  rw [hpdf]

private lemma gammaPDFReal_of_neg_eq_zero {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : t < 0) :
    gammaPDFReal a r t = 0 := by
  have h := gammaPDF_of_neg (a := a) (r := r) ht
  have hle := gammaPDFReal_nonneg ha hr t
  have h0 : ENNReal.ofReal (gammaPDFReal a r t) = 0 := by
    simpa [gammaPDF_eq, gammaPDFReal] using h
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp h0) hle

/-- The extended-nonnegative-real Normal-Gamma density integrates to `1` over the product space. -/
theorem lintegral_normalGammaPDF_eq_one (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ θ, normalGammaPDF μ S a b θ ∂(volume.prod volume) = 1 := by
  rw [lintegral_prod_symm _ (measurable_normalGammaPDF μ S a b).aemeasurable]
  have hinner : ∀ t : ℝ,
      ∫⁻ β, normalGammaPDF μ S a b (β, t) =
        if 0 < t then gammaPDF (a / 2) (b / 2) t else 0 := by
    intro t
    split_ifs with ht
    · calc
        ∫⁻ β, normalGammaPDF μ S a b (β, t)
            = ∫⁻ β, TauCeti.Probability.multivariateGaussianPDF μ (t⁻¹ • S) β *
                gammaPDF (a / 2) (b / 2) t :=
              lintegral_congr fun β ↦ normalGammaPDF_eq_mul_of_pos μ S a b ht
        _ = (∫⁻ β, TauCeti.Probability.multivariateGaussianPDF μ (t⁻¹ • S) β) *
              gammaPDF (a / 2) (b / 2) t := by
              rw [lintegral_mul_const _
                (TauCeti.Probability.measurable_multivariateGaussianPDF μ (t⁻¹ • S))]
        _ = 1 * gammaPDF (a / 2) (b / 2) t := by
              rw [lintegral_multivariateGaussianPDF_eq_one μ (hS.smul (inv_pos.mpr ht))]
        _ = gammaPDF (a / 2) (b / 2) t := one_mul _
    · have hzero : ∀ β : EuclideanSpace ℝ ι, normalGammaPDF μ S a b (β, t) = 0 := fun β ↦ by
        rw [normalGammaPDF_apply,
          normalGammaPDFReal_of_nonpos μ S a b (θ := (β, t)) (not_lt.mp ht), ENNReal.ofReal_zero]
      rw [lintegral_congr hzero, lintegral_zero]
  simp_rw [hinner]
  have hae : (fun t : ℝ ↦ if 0 < t then gammaPDF (a / 2) (b / 2) t else 0) =ᵐ[volume]
      gammaPDF (a / 2) (b / 2) := by
    have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) :=
      compl_mem_ae_iff.mpr Real.volume_singleton
    filter_upwards [h0] with t ht
    have hne : t ≠ 0 := by simpa using ht
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt.le), gammaPDF_of_neg hlt]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
  rw [lintegral_congr_ae hae]
  exact lintegral_gammaPDF_eq_one (half_pos ha) (half_pos hb)

/-- The real-valued Normal-Gamma density integrates to `1` over the product space. -/
theorem integral_normalGammaPDFReal_eq_one (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ θ, normalGammaPDFReal μ S a b θ ∂(volume.prod volume) = 1 := by
  have h1 := lintegral_normalGammaPDF_eq_one μ hS ha hb
  have hint := integral_eq_lintegral_of_nonneg_ae (μ := volume.prod volume)
    (Filter.Eventually.of_forall (normalGammaPDFReal_nonneg μ S ha hb))
    (measurable_normalGammaPDFReal μ S a b).aestronglyMeasurable
  rw [hint]
  change (∫⁻ θ, normalGammaPDF μ S a b θ ∂(volume.prod volume)).toReal = 1
  rw [h1, ENNReal.toReal_one]

/-- For positive-definite `S` and `a, b > 0`, `normalGammaMeasure μ S a b` is a probability
measure. -/
theorem isProbabilityMeasure_normalGammaMeasure (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (normalGammaMeasure μ S a b) where
  measure_univ := by
    rw [normalGammaMeasure_apply μ S a b MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_normalGammaPDF_eq_one μ hS ha hb

/-- The precision marginal of `normalGammaMeasure μ S a b` is `gammaMeasure (a / 2) (b / 2)`. -/
theorem normalGammaMeasure_map_snd (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (normalGammaMeasure μ S a b).map Prod.snd = gammaMeasure (a / 2) (b / 2) := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, normalGammaMeasure_apply μ S a b (measurable_snd hs),
    TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal, withDensity_apply _ hs]
  have hset : ∫⁻ θ in Prod.snd ⁻¹' s, normalGammaPDF μ S a b θ ∂(volume.prod volume) =
      ∫⁻ θ, (Prod.snd ⁻¹' s).indicator (normalGammaPDF μ S a b) θ ∂(volume.prod volume) :=
    (lintegral_indicator (measurable_snd hs) _).symm
  rw [hset, lintegral_prod_symm _
    ((measurable_normalGammaPDF μ S a b).indicator (measurable_snd hs)).aemeasurable]
  have hinner : ∀ t : ℝ,
      ∫⁻ β, (Prod.snd ⁻¹' s).indicator (normalGammaPDF μ S a b) (β, t) =
        s.indicator (fun t ↦ if 0 < t then gammaPDF (a / 2) (b / 2) t else 0) t := by
    intro t
    by_cases hts : t ∈ s
    · rw [Set.indicator_of_mem hts]
      have hind : ∀ β : EuclideanSpace ℝ ι,
          (Prod.snd ⁻¹' s).indicator (normalGammaPDF μ S a b) (β, t) =
            normalGammaPDF μ S a b (β, t) := fun β ↦
        Set.indicator_of_mem (show (β, t) ∈ Prod.snd ⁻¹' s from hts) _
      simp_rw [hind]
      split_ifs with ht
      · calc
          ∫⁻ β, normalGammaPDF μ S a b (β, t)
              = ∫⁻ β, TauCeti.Probability.multivariateGaussianPDF μ (t⁻¹ • S) β *
                  gammaPDF (a / 2) (b / 2) t :=
                lintegral_congr fun β ↦ normalGammaPDF_eq_mul_of_pos μ S a b ht
          _ = (∫⁻ β, TauCeti.Probability.multivariateGaussianPDF μ (t⁻¹ • S) β) *
                gammaPDF (a / 2) (b / 2) t := by
                rw [lintegral_mul_const _
                  (TauCeti.Probability.measurable_multivariateGaussianPDF μ (t⁻¹ • S))]
          _ = gammaPDF (a / 2) (b / 2) t := by
                rw [lintegral_multivariateGaussianPDF_eq_one μ (hS.smul (inv_pos.mpr ht)), one_mul]
      · have hzero : ∀ β : EuclideanSpace ℝ ι, normalGammaPDF μ S a b (β, t) = 0 := fun β ↦ by
          rw [normalGammaPDF_apply,
            normalGammaPDFReal_of_nonpos μ S a b (θ := (β, t)) (not_lt.mp ht), ENNReal.ofReal_zero]
        rw [lintegral_congr hzero, lintegral_zero]
    · rw [Set.indicator_of_notMem hts]
      have hzero : ∀ β : EuclideanSpace ℝ ι,
          (Prod.snd ⁻¹' s).indicator (normalGammaPDF μ S a b) (β, t) = 0 := fun β ↦
        Set.indicator_of_notMem (by simpa using hts) _
      rw [lintegral_congr hzero, lintegral_zero]
  simp_rw [hinner]
  rw [lintegral_indicator hs]
  refine setLIntegral_congr_fun_ae hs ?_
  have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) :=
    compl_mem_ae_iff.mpr Real.volume_singleton
  filter_upwards [h0] with t ht _
  have hne : t ≠ 0 := by simpa using ht
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt.le),
      gammaPDFReal_of_neg_eq_zero (half_pos ha) (half_pos hb) hlt, ENNReal.ofReal_zero]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h, gammaPDF_of_nonneg hgt.le,
      TauCeti.Probability.gammaPDFReal_of_nonneg hgt.le]

/-- Expected precision under the multivariate Normal-Gamma distribution:
`𝔼[τ²] = a / b`. -/
theorem integral_snd_normalGammaMeasure (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ θ, θ.2 ∂(normalGammaMeasure μ S a b) = a / b := by
  have hmap := normalGammaMeasure_map_snd μ hS ha hb
  have hEq : ∫ θ, θ.2 ∂(normalGammaMeasure μ S a b) =
      ∫ t, t ∂((normalGammaMeasure μ S a b).map Prod.snd) := by
    exact (integral_map measurable_snd.aemeasurable
      (aestronglyMeasurable_id (μ := (normalGammaMeasure μ S a b).map Prod.snd))).symm
  rw [hEq, hmap, TauCeti.Probability.integral_id_gammaMeasure (half_pos ha) (half_pos hb)]
  field_simp

private lemma integral_sq_sub_inner_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (x : EuclideanSpace ℝ ι) (y : ℝ) :
    ∫ β, (y - ⟪x, β⟫) ^ 2 ∂(multivariateGaussian μ S) =
      ⟪x, S.toEuclideanLin x⟫ + (y - ⟪x, μ⟫) ^ 2 := by
  let P : Measure (EuclideanSpace ℝ ι) := multivariateGaussian μ S
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ x
  have hmem : MemLp (fun β : EuclideanSpace ℝ ι ↦ ⟪x, β⟫) 2 P :=
    IsGaussian.memLp_dual P L 2 (by norm_num)
  have hint_inner : ∫ β, ⟪x, β⟫ ∂P = ⟪x, μ⟫ := by
    have h1 : ∫ β, L β ∂P = L (∫ β, β ∂P) :=
      L.integral_comp_id_comm (IsGaussian.integrable_id (μ := P))
    simpa [L, P, integral_id_multivariateGaussian] using h1
  have hvar : Var[fun β : EuclideanSpace ℝ ι ↦ ⟪x, β⟫; P] = ⟪x, S.toEuclideanLin x⟫ := by
    rw [← covariance_self hmem.aemeasurable,
      ← covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ := P)),
      covarianceBilin_multivariateGaussian hS x x, inner_toEuclideanLin_eq_dotProduct_mulVec]
  have hvar_eq : Var[fun β : EuclideanSpace ℝ ι ↦ ⟪x, β⟫; P] =
      ∫ β, (⟪x, β⟫ - ⟪x, μ⟫) ^ 2 ∂P := by
    rw [variance_eq_integral hmem.aemeasurable, hint_inner]
  have hsq : (fun β : EuclideanSpace ℝ ι ↦ (y - ⟪x, β⟫) ^ 2) =
      fun β ↦ (⟪x, β⟫ - ⟪x, μ⟫) ^ 2 - 2 * (y - ⟪x, μ⟫) * (⟪x, β⟫ - ⟪x, μ⟫) +
        (y - ⟪x, μ⟫) ^ 2 := by
    ext β; ring
  change ∫ β, (y - ⟪x, β⟫) ^ 2 ∂P = _
  rw [hsq]
  have hint1 : Integrable (fun β : EuclideanSpace ℝ ι ↦ (⟪x, β⟫ - ⟪x, μ⟫) ^ 2) P :=
    (hmem.sub (memLp_const _)).integrable_sq
  have hint2 : Integrable (fun β : EuclideanSpace ℝ ι ↦ ⟪x, β⟫ - ⟪x, μ⟫) P :=
    (hmem.integrable one_le_two).sub (integrable_const _)
  have hint3 : Integrable (fun β : EuclideanSpace ℝ ι ↦
      2 * (y - ⟪x, μ⟫) * (⟪x, β⟫ - ⟪x, μ⟫)) P := hint2.const_mul _
  have hint13 : Integrable (fun β : EuclideanSpace ℝ ι ↦
      (⟪x, β⟫ - ⟪x, μ⟫) ^ 2 - 2 * (y - ⟪x, μ⟫) * (⟪x, β⟫ - ⟪x, μ⟫)) P := hint1.sub hint3
  rw [integral_add hint13 (integrable_const _), integral_sub hint1 hint3,
    integral_const_mul, integral_sub (hmem.integrable one_le_two) (integrable_const _),
    hint_inner, integral_const, probReal_univ, one_smul, integral_const, probReal_univ, one_smul]
  rw [← hvar_eq, hvar]
  ring

private lemma integral_sq_sub_inner_gaussianPDFReal (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (x : EuclideanSpace ℝ ι) (y : ℝ) :
    ∫ β, TauCeti.Probability.multivariateGaussianPDFReal μ S β * (y - ⟪x, β⟫) ^ 2 =
      ⟪x, S.toEuclideanLin x⟫ + (y - ⟪x, μ⟫) ^ 2 := by
  have hmeas := TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ
  have h1 := integral_sq_sub_inner_multivariateGaussian μ hS.posSemidef x y
  rw [hmeas, integral_withDensity_eq_integral_toReal_smul
    (TauCeti.Probability.measurable_multivariateGaussianPDF μ S)
    (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top μ S))] at h1
  simpa [smul_eq_mul, TauCeti.Probability.toReal_multivariateGaussianPDF] using h1

private lemma integrable_sq_sub_inner_gaussianPDFReal (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (x : EuclideanSpace ℝ ι) (y : ℝ) :
    Integrable fun β ↦
      TauCeti.Probability.multivariateGaussianPDFReal μ S β * (y - ⟪x, β⟫) ^ 2 := by
  let P : Measure (EuclideanSpace ℝ ι) := multivariateGaussian μ S
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ x
  have hmem : MemLp (fun β : EuclideanSpace ℝ ι ↦ y - ⟪x, β⟫) 2 P :=
    (memLp_const y).sub (IsGaussian.memLp_dual P L 2 (by norm_num))
  have hint : Integrable (fun β : EuclideanSpace ℝ ι ↦ (y - ⟪x, β⟫) ^ 2) P := hmem.integrable_sq
  have hmeas := TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ
  rw [show P = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF μ S) from hmeas]
    at hint
  rw [integrable_withDensity_iff
    (TauCeti.Probability.measurable_multivariateGaussianPDF μ S)
    (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top μ S))] at hint
  simpa [smul_eq_mul, mul_comm, TauCeti.Probability.toReal_multivariateGaussianPDF] using hint

/-- Predictive squared-error second-moment identity for the multivariate Normal-Gamma distribution:
`𝔼[τ² (y - ⟨x, β⟩)²] = ⟨x, S x⟩ + (a / b) (y - ⟨x, μ⟩)²`. -/
theorem integral_snd_mul_sq_sub_inner_normalGammaMeasure (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : EuclideanSpace ℝ ι) (y : ℝ) :
    ∫ θ, θ.2 * (y - ⟪x, θ.1⟫) ^ 2 ∂(normalGammaMeasure μ S a b) =
      ⟪x, S.toEuclideanLin x⟫ + (a / b) * (y - ⟪x, μ⟫) ^ 2 := by
  rw [normalGammaMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_normalGammaPDF μ S a b)
    (Filter.Eventually.of_forall (normalGammaPDF_lt_top μ S a b))]
  have hsimp : (fun θ : EuclideanSpace ℝ ι × ℝ ↦
        (normalGammaPDF μ S a b θ).toReal • (θ.2 * (y - ⟪x, θ.1⟫) ^ 2)) =
      fun θ ↦ normalGammaPDFReal μ S a b θ * (θ.2 * (y - ⟪x, θ.1⟫) ^ 2) := by
    ext θ
    rw [smul_eq_mul, toReal_normalGammaPDF μ S ha hb θ]
  rw [hsimp]
  have hf_nonneg : ∀ θ : EuclideanSpace ℝ ι × ℝ,
      0 ≤ normalGammaPDFReal μ S a b θ * (θ.2 * (y - ⟪x, θ.1⟫) ^ 2) := by
    intro θ
    by_cases hθ : 0 < θ.2
    · exact mul_nonneg (normalGammaPDFReal_nonneg μ S ha hb θ)
        (mul_nonneg hθ.le (sq_nonneg _))
    · rw [normalGammaPDFReal_of_nonpos μ S a b (not_lt.mp hθ), zero_mul]
  have hf_meas : Measurable fun θ : EuclideanSpace ℝ ι × ℝ ↦
      normalGammaPDFReal μ S a b θ * (θ.2 * (y - ⟪x, θ.1⟫) ^ 2) := by
    have hinner_meas : Measurable fun θ : EuclideanSpace ℝ ι × ℝ ↦ ⟪x, θ.1⟫ :=
      ((innerSL ℝ x).continuous.measurable).comp measurable_fst
    exact (measurable_normalGammaPDFReal μ S a b).mul
      (measurable_snd.mul ((measurable_const.sub hinner_meas).pow_const 2))
  have hinner_val : ∀ t : ℝ,
      ∫ β, normalGammaPDFReal μ S a b (β, t) * (t * (y - ⟪x, β⟫) ^ 2) =
        if 0 < t then
          gammaPDFReal (a / 2) (b / 2) t *
            (⟪x, S.toEuclideanLin x⟫ + t * (y - ⟪x, μ⟫) ^ 2)
        else 0 := by
    intro t
    split_ifs with ht
    · have hS' : (t⁻¹ • S).PosDef := hS.smul (inv_pos.mpr ht)
      have hrew : (fun β : EuclideanSpace ℝ ι ↦
            normalGammaPDFReal μ S a b (β, t) * (t * (y - ⟪x, β⟫) ^ 2)) =
          fun β ↦ (gammaPDFReal (a / 2) (b / 2) t * t) *
            (TauCeti.Probability.multivariateGaussianPDFReal μ (t⁻¹ • S) β *
              (y - ⟪x, β⟫) ^ 2) := by
        ext β
        rw [normalGammaPDFReal_of_pos μ S a b (θ := (β, t)) ht]
        ring
      rw [hrew, integral_const_mul, integral_sq_sub_inner_gaussianPDFReal μ hS' x y]
      have hlin : ⟪x, (t⁻¹ • S).toEuclideanLin x⟫ = t⁻¹ * ⟪x, S.toEuclideanLin x⟫ := by
        rw [inner_toEuclideanLin_eq_dotProduct_mulVec, inner_toEuclideanLin_eq_dotProduct_mulVec,
          Matrix.smul_mulVec, dotProduct_smul (R := ℝ), smul_eq_mul]
      rw [hlin]
      have htne : t ≠ 0 := ht.ne'
      field_simp [htne]
    · have hzero : (fun β : EuclideanSpace ℝ ι ↦
          normalGammaPDFReal μ S a b (β, t) * (t * (y - ⟪x, β⟫) ^ 2)) = fun _ ↦ 0 := by
        ext β
        rw [normalGammaPDFReal_of_nonpos μ S a b (θ := (β, t)) (not_lt.mp ht), zero_mul]
      rw [hzero, integral_zero]
  have houter_eq : (fun t : ℝ ↦
        if 0 < t then
          gammaPDFReal (a / 2) (b / 2) t *
            (⟪x, S.toEuclideanLin x⟫ + t * (y - ⟪x, μ⟫) ^ 2)
        else 0) =ᵐ[volume]
      fun t : ℝ ↦
        gammaPDFReal (a / 2) (b / 2) t *
          (⟪x, S.toEuclideanLin x⟫ + t * (y - ⟪x, μ⟫) ^ 2) := by
    have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) :=
      compl_mem_ae_iff.mpr Real.volume_singleton
    filter_upwards [h0] with t ht
    have hne : t ≠ 0 := by simpa using ht
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt.le),
        gammaPDFReal_of_neg_eq_zero (half_pos ha) (half_pos hb) hlt, zero_mul]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
  have houter_int : Integrable (fun t : ℝ ↦
      gammaPDFReal (a / 2) (b / 2) t *
        (⟪x, S.toEuclideanLin x⟫ + t * (y - ⟪x, μ⟫) ^ 2)) volume := by
    have h1 : Integrable (fun t : ℝ ↦
        gammaPDFReal (a / 2) (b / 2) t •
          (⟪x, S.toEuclideanLin x⟫ + t * (y - ⟪x, μ⟫) ^ 2)) volume := by
      rw [← TauCeti.Probability.integrable_gammaMeasure_iff (half_pos ha) (half_pos hb)]
      have hpow1 : Integrable (fun t : ℝ ↦ t) (gammaMeasure (a / 2) (b / 2)) := by
        simpa using TauCeti.Probability.integrable_pow_gammaMeasure (half_pos ha) (half_pos hb) 1
      have : IsProbabilityMeasure (gammaMeasure (a / 2) (b / 2)) :=
        isProbabilityMeasure_gammaMeasure (half_pos ha) (half_pos hb)
      exact (integrable_const _).add (hpow1.mul_const _)
    simpa [smul_eq_mul] using h1
  have hf_int : Integrable (fun θ : EuclideanSpace ℝ ι × ℝ ↦
      normalGammaPDFReal μ S a b θ * (θ.2 * (y - ⟪x, θ.1⟫) ^ 2)) (volume.prod volume) := by
    rw [integrable_prod_iff' hf_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun t ↦ ?_, ?_⟩
    · by_cases ht : 0 < t
      · have hS' : (t⁻¹ • S).PosDef := hS.smul (inv_pos.mpr ht)
        have hrew : (fun β : EuclideanSpace ℝ ι ↦
              normalGammaPDFReal μ S a b (β, t) * (t * (y - ⟪x, β⟫) ^ 2)) =
            fun β ↦ (gammaPDFReal (a / 2) (b / 2) t * t) *
              (TauCeti.Probability.multivariateGaussianPDFReal μ (t⁻¹ • S) β *
                (y - ⟪x, β⟫) ^ 2) := by
          ext β
          rw [normalGammaPDFReal_of_pos μ S a b (θ := (β, t)) ht]
          ring
        rw [hrew]
        exact (integrable_sq_sub_inner_gaussianPDFReal μ hS' x y).const_mul _
      · have hrew : (fun β : EuclideanSpace ℝ ι ↦
              normalGammaPDFReal μ S a b (β, t) * (t * (y - ⟪x, β⟫) ^ 2)) = 0 := by
          ext β
          rw [Pi.zero_apply,
            normalGammaPDFReal_of_nonpos μ S a b (θ := (β, t)) (not_lt.mp ht), zero_mul]
        rw [hrew]
        exact integrable_zero _ _ _
    · have hnorm : (fun t : ℝ ↦
            ∫ β, ‖normalGammaPDFReal μ S a b (β, t) * (t * (y - ⟪x, β⟫) ^ 2)‖) =
          fun t ↦ ∫ β, normalGammaPDFReal μ S a b (β, t) * (t * (y - ⟪x, β⟫) ^ 2) := by
        ext t
        refine integral_congr_ae (Filter.Eventually.of_forall fun β ↦ ?_)
        exact Real.norm_of_nonneg (hf_nonneg (β, t))
      rw [hnorm]
      simp_rw [hinner_val]
      exact houter_int.congr houter_eq.symm
  rw [integral_prod_symm _ hf_int]
  simp_rw [hinner_val]
  rw [integral_congr_ae houter_eq]
  have hgam := TauCeti.Probability.integral_gammaMeasure_eq (half_pos ha) (half_pos hb)
    (fun t : ℝ ↦ ⟪x, S.toEuclideanLin x⟫ + t * (y - ⟪x, μ⟫) ^ 2)
  have hgam_eq : ∫ t, gammaPDFReal (a / 2) (b / 2) t *
        (⟪x, S.toEuclideanLin x⟫ + t * (y - ⟪x, μ⟫) ^ 2) =
      ∫ t, (⟪x, S.toEuclideanLin x⟫ + t * (y - ⟪x, μ⟫) ^ 2) ∂gammaMeasure (a / 2) (b / 2) := by
    simpa [smul_eq_mul] using hgam.symm
  rw [hgam_eq]
  have : IsProbabilityMeasure (gammaMeasure (a / 2) (b / 2)) :=
    isProbabilityMeasure_gammaMeasure (half_pos ha) (half_pos hb)
  have hpow1 : Integrable (fun t : ℝ ↦ t) (gammaMeasure (a / 2) (b / 2)) := by
    simpa using TauCeti.Probability.integrable_pow_gammaMeasure (half_pos ha) (half_pos hb) 1
  rw [integral_add (integrable_const _) (hpow1.mul_const _), integral_const, probReal_univ,
    one_smul, integral_mul_const,
    TauCeti.Probability.integral_id_gammaMeasure (half_pos ha) (half_pos hb)]
  have hdiv : (a / 2) / (b / 2) = a / b := by field_simp
  rw [hdiv]

end MultivariateNormalGamma

end ProbabilityTheory
