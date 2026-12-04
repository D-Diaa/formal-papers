/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.InverseGamma.Basic

import PaperLib.Statistics.Bayesian.NormalInverseGamma

/-!
# Conjugate Normal--Inverse-Gamma Bayesian Linear Regression

Joint Normal--Inverse-Gamma (NIG) density and probability measure on `EuclideanSpace ℝ κ × ℝ`,
conjugate posterior parameter updates for the Gaussian linear model
$y = X\beta + \varepsilon$ ($\varepsilon \mid \sigma^2 \sim \mathcal{N}_n(0, \sigma^2 I_n)$),
completing-the-square quadratic-form decomposition, exact pointwise likelihood--prior
factorization, marginal likelihood evaluation, and measure-level posterior conjugacy.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ProbabilityTheory.nigPDFReal`, `PaperLib.ProbabilityTheory.nigPDF`,
  `PaperLib.ProbabilityTheory.nigMeasure`: joint NIG density and measure on
  `EuclideanSpace ℝ κ × ℝ`.
* `PaperLib.ProbabilityTheory.nigPostPrecision`, `PaperLib.ProbabilityTheory.nigPostScale`,
  `PaperLib.ProbabilityTheory.nigPostMean`, `PaperLib.ProbabilityTheory.nigPostShape`,
  `PaperLib.ProbabilityTheory.nigPostScaleParam`: conjugate posterior parameter updates.
* `PaperLib.ProbabilityTheory.nigMarginalLikelihood`: closed-form marginal likelihood of the
  conjugate NIG linear regression model.

## Main results

* `PaperLib.ProbabilityTheory.lintegral_nigPDF_eq_one`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_nigMeasure`,
  `PaperLib.ProbabilityTheory.integral_nigPDFReal_eq_one`,
  `PaperLib.ProbabilityTheory.integral_integral_nigPDFReal_eq_one`.
* `PaperLib.ProbabilityTheory.nig_quadForm_eq`, `PaperLib.ProbabilityTheory.nigPostScaleParam_ge`,
  `PaperLib.ProbabilityTheory.nigPostScaleParam_pos`.
* `PaperLib.ProbabilityTheory.nigMarginalLikelihood_pos`,
  `PaperLib.ProbabilityTheory.nigMarginalLikelihood_eq_const_mul`,
  `PaperLib.ProbabilityTheory.multivariateGaussianPDFReal_mul_nigPDFReal`,
  `PaperLib.ProbabilityTheory.integral_multivariateGaussianPDFReal_mul_nigPDFReal`,
  `PaperLib.ProbabilityTheory.integral_integral_multivariateGaussianPDFReal_mul_nigPDFReal`,
  `PaperLib.ProbabilityTheory.lintegral_nigMeasure_multivariateGaussianPDF`,
  `PaperLib.ProbabilityTheory.lintegral_nigMeasure_mul_multivariateGaussianPDF`.

## References

* Andrew Gelman, John B. Carlin, Hal S. Stern, and Donald B. Rubin,
  *Bayesian Data Analysis*, Chapman & Hall/CRC, 1995, `doi:10.1201/9780429258411`.
* Christian P. Robert, *The Bayesian Choice*, Springer, 1994,
  `doi:10.1007/978-1-4757-4314-2`.
* James O. Berger, *Statistical Decision Theory and Bayesian Analysis*, Springer, 1985,
  `doi:10.1007/978-1-4757-4286-2`.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace PaperLib.ProbabilityTheory

/-! ### Matrix, inner-product, and measurability helpers -/

section Helpers

private lemma toEuclideanLin_coord {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (u : EuclideanSpace ℝ κ) (i : ι) :
    (A.toEuclideanLin u) i = ∑ j : κ, A i j * u j := by
  change (A *ᵥ u.ofLp) i = ∑ j : κ, A i j * u j; simp [Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_mul_apply {ι κ μ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ)
    (u : EuclideanSpace ℝ μ) :
    (A * B).toEuclideanLin u = A.toEuclideanLin (B.toEuclideanLin u) := by
  ext i
  simp only [toEuclideanLin_coord, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma toEuclideanLin_one_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (u : EuclideanSpace ℝ κ) :
    (1 : Matrix κ κ ℝ).toEuclideanLin u = u := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]; rfl

private lemma measurable_matrix_inv_smul {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) :
    Measurable fun σ2 : ℝ ↦ (σ2 • S)⁻¹ := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  have hdet : Measurable fun σ2 : ℝ ↦ (σ2 • S).det := by
    rw [show (fun σ2 : ℝ ↦ (σ2 • S).det) = fun σ2 ↦ σ2 ^ Fintype.card κ * S.det from
      funext fun σ2 ↦ Matrix.det_smul S σ2]
    exact (measurable_id.pow_const _).mul_const _
  have hadj : Measurable fun σ2 : ℝ ↦ (σ2 • S).adjugate i j := by
    have h2 : Continuous fun A : Matrix κ κ ℝ ↦ A.adjugate i j := by
      simp only [Matrix.adjugate_apply]
      refine Continuous.matrix_det (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
      by_cases hr : r = j
      · subst hr; simp only [Matrix.updateRow_self]; exact continuous_const
      · simp only [Matrix.updateRow_ne hr]; exact (continuous_apply c).comp (continuous_apply r)
    exact (h2.comp (continuous_id.smul continuous_const)).measurable
  rw [show (fun σ2 : ℝ ↦ (σ2 • S)⁻¹ i j) = fun σ2 ↦ (σ2 • S).det⁻¹ * (σ2 • S).adjugate i j from
    funext fun σ2 ↦ by simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact hdet.inv.mul hadj

private lemma measurable_multivariateGaussianPDFReal_comp {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℝ)
    {m x : α → EuclideanSpace ℝ κ} {s : α → ℝ}
    (hm : Measurable m) (hx : Measurable x) (hs : Measurable s) :
    Measurable fun a ↦ multivariateGaussianPDFReal (m a) (s a • S) (x a) := by
  rw [show (fun a ↦ multivariateGaussianPDFReal (m a) (s a • S) (x a)) =
      fun a ↦ (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * (s a • S).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪x a - m a, (s a • S)⁻¹.toEuclideanLin (x a - m a)⟫ / 2) from
      funext fun a ↦ congrFun (multivariateGaussianPDFReal_def (m a) (s a • S)) (x a)]
  have hdet : Measurable fun a ↦ (s a • S).det := by
    rw [show (fun a ↦ (s a • S).det) = fun a ↦ s a ^ Fintype.card κ * S.det from
      funext fun a ↦ Matrix.det_smul S (s a)]
    exact (hs.pow_const _).mul_const _
  have hinv : ∀ i j : κ, Measurable fun a ↦ (s a • S)⁻¹ i j := fun i j ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (measurable_matrix_inv_smul S))).comp hs
  have hdiff : ∀ i : κ, Measurable fun a ↦ (x a - m a) i := fun i ↦
    ((EuclideanSpace.proj i).continuous.measurable).comp (hx.sub hm)
  have hquad : Measurable fun a ↦ ⟪x a - m a, (s a • S)⁻¹.toEuclideanLin (x a - m a)⟫ := by
    rw [show (fun a ↦ ⟪x a - m a, (s a • S)⁻¹.toEuclideanLin (x a - m a)⟫) =
        fun a ↦ ∑ i : κ, (∑ j : κ, (s a • S)⁻¹ i j * (x a - m a) j) * (x a - m a) i from by
      funext a; rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial, toEuclideanLin_coord]]
    exact Finset.measurable_sum _ fun i _ ↦
      (Finset.measurable_sum _ fun j _ ↦ (hinv i j).mul (hdiff j)).mul (hdiff i)
  exact (measurable_const.mul (hdet.pow_const _)).mul ((hquad.neg.div_const 2).exp)

private lemma inner_toEuclideanLin_left {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ)
    (u : EuclideanSpace ℝ κ) (v : EuclideanSpace ℝ ι) :
    ⟪A.toEuclideanLin u, v⟫ = ⟪u, Aᵀ.toEuclideanLin v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_coord,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_toEuclideanLin_symm {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.IsHermitian) (u v : EuclideanSpace ℝ κ) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪v, A.toEuclideanLin u⟫ := by
  rw [real_inner_comm, inner_toEuclideanLin_left,
    show Aᵀ = A by rwa [← Matrix.conjTranspose_eq_transpose_of_trivial]]

private lemma inv_smul_posDef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : Matrix κ κ ℝ} (hS : S.PosDef) {σ2 : ℝ} (hσ2 : 0 < σ2) :
    (σ2 • S)⁻¹ = σ2⁻¹ • S⁻¹ := by
  simpa [Units.smul_def] using
    Matrix.inv_smul' S (Units.mk0 σ2 hσ2.ne') hS.det_pos.ne'.isUnit

private lemma multivariateGaussianPDFReal_smul_posDef {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosDef) {σ2 : ℝ} (hσ2 : 0 < σ2)
    (x : EuclideanSpace ℝ κ) :
    multivariateGaussianPDFReal m (σ2 • S) x =
      (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * σ2 ^ (-(Fintype.card κ : ℝ) / 2) *
        S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / (2 * σ2)) := by
  rw [congrFun (multivariateGaussianPDFReal_def m (σ2 • S)) x, Matrix.det_smul,
    inv_smul_posDef hS hσ2, map_smul, LinearMap.smul_apply, inner_smul_right,
    Real.mul_rpow (pow_nonneg hσ2.le _) hS.det_pos.le,
    ← Real.rpow_natCast σ2 (Fintype.card κ), ← Real.rpow_mul hσ2.le,
    show (Fintype.card κ : ℝ) * (-(1 : ℝ) / 2) = -(Fintype.card κ : ℝ) / 2 by ring,
    show -(σ2⁻¹ * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) / 2 =
      -⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / (2 * σ2) by field_simp [hσ2.ne']]
  ring

private lemma lintegral_multivariateGaussianPDF_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosDef) :
    ∫⁻ x : EuclideanSpace ℝ κ, multivariateGaussianPDF μ S x = 1 := by
  have : IsProbabilityMeasure (multivariateGaussian μ S) := inferInstance
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← multivariateGaussian_eq_withDensity hS μ, measure_univ]

private lemma lintegral_inverseGammaPDF_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫⁻ σ2 : ℝ, inverseGammaPDF α β σ2 = 1 := by
  have : IsProbabilityMeasure (inverseGammaMeasure α β) :=
    isProbabilityMeasure_inverseGammaMeasure hα hβ
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← inverseGammaMeasure_eq_withDensity α β, measure_univ]

end Helpers

/-! ### Normal--Inverse-Gamma joint density and probability measure -/

section NIGDistribution

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Real-valued joint Normal--Inverse-Gamma (NIG) density on `EuclideanSpace ℝ κ × ℝ`:
$p(\beta, \sigma^2 \mid \mu, \Sigma, \nu, \lambda) =
f_{\mathcal{N}}(\mu, \sigma^2 \Sigma; \beta)\,f_{\mathrm{IG}}(\nu/2, \lambda/2; \sigma^2)$. -/
noncomputable def nigPDFReal (μ : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) (ν lam : ℝ)
    (β : EuclideanSpace ℝ κ) (σ2 : ℝ) : ℝ :=
  multivariateGaussianPDFReal μ (σ2 • S) β * inverseGammaPDFReal (ν / 2) (lam / 2) σ2

/-- Unfolding equation for `PaperLib.ProbabilityTheory.nigPDFReal`. -/
theorem nigPDFReal_def (μ : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) (ν lam : ℝ)
    (β : EuclideanSpace ℝ κ) (σ2 : ℝ) :
    nigPDFReal μ S ν lam β σ2 =
      multivariateGaussianPDFReal μ (σ2 • S) β * inverseGammaPDFReal (ν / 2) (lam / 2) σ2 := by
  rfl

/-- Nonnegativity of `PaperLib.ProbabilityTheory.nigPDFReal`. -/
theorem nigPDFReal_nonneg (μ : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) (ν lam : ℝ)
    (β : EuclideanSpace ℝ κ) (σ2 : ℝ) :
    0 ≤ nigPDFReal μ S ν lam β σ2 :=
  mul_nonneg (multivariateGaussianPDFReal_nonneg μ (σ2 • S) β)
    (inverseGammaPDFReal_nonneg (ν / 2) (lam / 2) σ2)

/-- `PaperLib.ProbabilityTheory.nigPDFReal` vanishes whenever `σ2 ≤ 0`. -/
@[simp]
theorem nigPDFReal_of_nonpos (μ : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) (ν lam : ℝ)
    (β : EuclideanSpace ℝ κ) {σ2 : ℝ} (hσ2 : σ2 ≤ 0) :
    nigPDFReal μ S ν lam β σ2 = 0 := by
  rw [nigPDFReal_def, inverseGammaPDFReal_of_nonpos hσ2, mul_zero]

/-- Positivity of `PaperLib.ProbabilityTheory.nigPDFReal` for positive-definite `S` and
`ν, lam, σ2 > 0`. -/
theorem nigPDFReal_pos (μ : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosDef)
    {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (β : EuclideanSpace ℝ κ) {σ2 : ℝ} (hσ2 : 0 < σ2) :
    0 < nigPDFReal μ S ν lam β σ2 := by
  rw [nigPDFReal_def, inverseGammaPDFReal_of_pos (by positivity) (by positivity) hσ2]
  have h1 := multivariateGaussianPDFReal_pos (hS.smul hσ2).det_pos μ β
  positivity

/-- Joint Borel measurability of `PaperLib.ProbabilityTheory.nigPDFReal` on
`EuclideanSpace ℝ κ × ℝ`. -/
@[fun_prop]
theorem measurable_nigPDFReal (μ : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) (ν lam : ℝ) :
    Measurable fun p : EuclideanSpace ℝ κ × ℝ ↦ nigPDFReal μ S ν lam p.1 p.2 :=
  (measurable_multivariateGaussianPDFReal_comp S measurable_const measurable_fst
    measurable_snd).mul
    ((measurable_inverseGammaPDFReal (ν / 2) (lam / 2)).comp measurable_snd)

/-- `ℝ≥0∞`-valued joint Normal--Inverse-Gamma density on `EuclideanSpace ℝ κ × ℝ`. -/
noncomputable def nigPDF (μ : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) (ν lam : ℝ)
    (p : EuclideanSpace ℝ κ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (nigPDFReal μ S ν lam p.1 p.2)

/-- Unfolding equation for `PaperLib.ProbabilityTheory.nigPDF`. -/
theorem nigPDF_def (μ : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) (ν lam : ℝ)
    (p : EuclideanSpace ℝ κ × ℝ) :
    nigPDF μ S ν lam p = ENNReal.ofReal (nigPDFReal μ S ν lam p.1 p.2) := by rfl

/-- `PaperLib.ProbabilityTheory.nigPDF` vanishes whenever `σ2 ≤ 0`. -/
@[simp]
theorem nigPDF_of_nonpos (μ : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) (ν lam : ℝ)
    (β : EuclideanSpace ℝ κ) {σ2 : ℝ} (hσ2 : σ2 ≤ 0) :
    nigPDF μ S ν lam (β, σ2) = 0 := by
  rw [nigPDF_def, nigPDFReal_of_nonpos μ S ν lam β hσ2, ENNReal.ofReal_zero]

/-- Joint measurability of `PaperLib.ProbabilityTheory.nigPDF`. -/
@[fun_prop]
theorem measurable_nigPDF (μ : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) (ν lam : ℝ) :
    Measurable (nigPDF μ S ν lam) :=
  (measurable_nigPDFReal μ S ν lam).ennreal_ofReal

/-- Joint Normal--Inverse-Gamma measure on `EuclideanSpace ℝ κ × ℝ`. -/
noncomputable def nigMeasure (μ : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) (ν lam : ℝ) :
    Measure (EuclideanSpace ℝ κ × ℝ) :=
  (volume : Measure (EuclideanSpace ℝ κ × ℝ)).withDensity (nigPDF μ S ν lam)

/-- Unfolding equation for `PaperLib.ProbabilityTheory.nigMeasure`. -/
theorem nigMeasure_def (μ : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) (ν lam : ℝ) :
    nigMeasure μ S ν lam =
      (volume : Measure (EuclideanSpace ℝ κ × ℝ)).withDensity (nigPDF μ S ν lam) := by rfl

/-- The `ℝ≥0∞`-valued NIG density integrates to `1` whenever `S` is positive definite and
`ν, lam > 0`. -/
theorem lintegral_nigPDF_eq_one (μ : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosDef)
    {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) :
    ∫⁻ p : EuclideanSpace ℝ κ × ℝ, nigPDF μ S ν lam p = 1 := by
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ (measurable_nigPDF μ S ν lam).aemeasurable]
  have hinner : ∀ σ2 : ℝ,
      ∫⁻ β : EuclideanSpace ℝ κ, nigPDF μ S ν lam (β, σ2) =
        inverseGammaPDF (ν / 2) (lam / 2) σ2 := fun σ2 ↦ by
    have hsplit : ∀ β : EuclideanSpace ℝ κ, nigPDF μ S ν lam (β, σ2) =
        multivariateGaussianPDF μ (σ2 • S) β * inverseGammaPDF (ν / 2) (lam / 2) σ2 := fun β ↦ by
      rw [nigPDF_def, nigPDFReal_def,
        ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg μ (σ2 • S) β),
        inverseGammaPDF_eq_ofReal]
      exact congrArg (· * _) (congrFun (multivariateGaussianPDF_def μ (σ2 • S)) β).symm
    simp_rw [hsplit]
    rw [lintegral_mul_const _ (measurable_multivariateGaussianPDF μ (σ2 • S))]
    rcases le_or_gt σ2 0 with hσ2 | hσ2
    · simp [inverseGammaPDF_of_nonpos hσ2]
    · rw [lintegral_multivariateGaussianPDF_eq_one μ (hS.smul hσ2), one_mul]
  simp_rw [hinner]
  exact lintegral_inverseGammaPDF_eq_one (by positivity) (by positivity)

/-- `PaperLib.ProbabilityTheory.nigMeasure` is a probability measure whenever `S.PosDef` and
`ν, lam > 0`. -/
theorem isProbabilityMeasure_nigMeasure (μ : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosDef)
    {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) :
    IsProbabilityMeasure (nigMeasure μ S ν lam) :=
  ⟨by rw [nigMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_nigPDF_eq_one μ hS hν hlam]⟩

/-- The real-valued NIG density integrates to `1` over `EuclideanSpace ℝ κ × ℝ`. -/
theorem integral_nigPDFReal_eq_one (μ : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosDef)
    {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) :
    ∫ p : EuclideanSpace ℝ κ × ℝ, nigPDFReal μ S ν lam p.1 p.2 = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (μ := (volume : Measure (EuclideanSpace ℝ κ × ℝ)))
    (f := fun p ↦ nigPDFReal μ S ν lam p.1 p.2)
    (.of_forall fun p ↦ nigPDFReal_nonneg μ S ν lam p.1 p.2)
    (measurable_nigPDFReal μ S ν lam).aestronglyMeasurable]
  simpa only [nigPDF_def, ENNReal.toReal_one] using
    congrArg ENNReal.toReal (lintegral_nigPDF_eq_one μ hS hν hlam)

/-- Integrability of `PaperLib.ProbabilityTheory.nigPDFReal` on `EuclideanSpace ℝ κ × ℝ`. -/
theorem integrable_nigPDFReal (μ : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosDef)
    {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) :
    Integrable (fun p : EuclideanSpace ℝ κ × ℝ ↦ nigPDFReal μ S ν lam p.1 p.2) :=
  Integrable.of_integral_ne_zero
    (by rw [integral_nigPDFReal_eq_one μ hS hν hlam]; exact one_ne_zero)

/-- The iterated Bochner integral of `PaperLib.ProbabilityTheory.nigPDFReal` equals `1`. -/
theorem integral_integral_nigPDFReal_eq_one (μ : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ}
    (hS : S.PosDef) {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) :
    ∫ σ2 : ℝ, ∫ β : EuclideanSpace ℝ κ, nigPDFReal μ S ν lam β σ2 = 1 := by
  have hint := integrable_nigPDFReal μ hS hν hlam
  rw [Measure.volume_eq_prod] at hint
  rw [← integral_prod_symm (fun p : EuclideanSpace ℝ κ × ℝ ↦ nigPDFReal μ S ν lam p.1 p.2) hint,
    ← Measure.volume_eq_prod, integral_nigPDFReal_eq_one μ hS hν hlam]

end NIGDistribution

/-! ### Conjugate posterior parameter updates -/

section PosteriorUpdates

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Conjugate posterior precision matrix $\Sigma_*^{-1} = \Sigma^{-1} + X^\top X$. -/
noncomputable def nigPostPrecision [DecidableEq κ] (S : Matrix κ κ ℝ) (X : Matrix ι κ ℝ) :
    Matrix κ κ ℝ := S⁻¹ + Xᵀ * X

/-- Unfolding equation for `PaperLib.ProbabilityTheory.nigPostPrecision`. -/
theorem nigPostPrecision_def [DecidableEq κ] (S : Matrix κ κ ℝ) (X : Matrix ι κ ℝ) :
    nigPostPrecision S X = S⁻¹ + Xᵀ * X := by rfl

/-- Zero design matrix leaves the prior precision `S⁻¹` unchanged. -/
@[simp]
theorem nigPostPrecision_zero [DecidableEq κ] (S : Matrix κ κ ℝ) :
    nigPostPrecision S (0 : Matrix ι κ ℝ) = S⁻¹ := by
  simp [nigPostPrecision_def]

/-- The posterior precision matrix `S⁻¹ + Xᵀ * X` is positive definite whenever `S.PosDef`. -/
theorem nigPostPrecision_posDef [DecidableEq κ] {S : Matrix κ κ ℝ} (hS : S.PosDef)
    (X : Matrix ι κ ℝ) : (nigPostPrecision S X).PosDef := by
  rw [nigPostPrecision_def]
  exact hS.inv.add_posSemidef (by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X)

/-- Conjugate posterior scale matrix $\Sigma_* = (\Sigma^{-1} + X^\top X)^{-1}$. -/
noncomputable def nigPostScale [DecidableEq κ] (S : Matrix κ κ ℝ) (X : Matrix ι κ ℝ) :
    Matrix κ κ ℝ := (nigPostPrecision S X)⁻¹

/-- Unfolding equation for `PaperLib.ProbabilityTheory.nigPostScale`. -/
theorem nigPostScale_def [DecidableEq κ] (S : Matrix κ κ ℝ) (X : Matrix ι κ ℝ) :
    nigPostScale S X = (nigPostPrecision S X)⁻¹ := by rfl

/-- The posterior scale matrix `nigPostScale S X` is positive definite whenever `S.PosDef`. -/
theorem nigPostScale_posDef [DecidableEq κ] {S : Matrix κ κ ℝ} (hS : S.PosDef)
    (X : Matrix ι κ ℝ) : (nigPostScale S X).PosDef := by
  rw [nigPostScale_def]; exact (nigPostPrecision_posDef hS X).inv

/-- Inverting the posterior scale matrix recovers `nigPostPrecision S X`. -/
@[simp]
theorem nigPostScale_inv [DecidableEq κ] {S : Matrix κ κ ℝ} (hS : S.PosDef)
    (X : Matrix ι κ ℝ) : (nigPostScale S X)⁻¹ = nigPostPrecision S X := by
  rw [nigPostScale_def]
  exact Matrix.nonsing_inv_nonsing_inv _ (nigPostPrecision_posDef hS X).det_pos.ne'.isUnit

/-- Conjugate posterior regression mean $\mu_* = \Sigma_*(\Sigma^{-1}\mu + X^\top y)$. -/
noncomputable def nigPostMean [DecidableEq ι] [DecidableEq κ]
    (μ : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ)
    (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ κ :=
  (nigPostScale S X).toEuclideanLin (S⁻¹.toEuclideanLin μ + Xᵀ.toEuclideanLin y)

/-- Unfolding equation for `PaperLib.ProbabilityTheory.nigPostMean`. -/
theorem nigPostMean_def [DecidableEq ι] [DecidableEq κ]
    (μ : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ)
    (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) :
    nigPostMean μ S X y =
      (nigPostScale S X).toEuclideanLin (S⁻¹.toEuclideanLin μ + Xᵀ.toEuclideanLin y) := by rfl

/-- Normal equations: `nigPostPrecision S X` applied to `nigPostMean μ S X y` equals
`S⁻¹ μ + Xᵀ y`. -/
theorem nigPostPrecision_toEuclideanLin_nigPostMean [DecidableEq ι] [DecidableEq κ]
    (μ : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosDef)
    (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) :
    (nigPostPrecision S X).toEuclideanLin (nigPostMean μ S X y) =
      S⁻¹.toEuclideanLin μ + Xᵀ.toEuclideanLin y := by
  rw [nigPostMean_def, nigPostScale_def, ← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv _ (nigPostPrecision_posDef hS X).det_pos.ne'.isUnit,
    toEuclideanLin_one_apply]

/-- Conjugate posterior degrees-of-freedom parameter $\nu_* = \nu + n$. -/
def nigPostShape (ν : ℝ) (n : ℕ) : ℝ := ν + (n : ℝ)

/-- Unfolding equation for `PaperLib.ProbabilityTheory.nigPostShape`. -/
theorem nigPostShape_def (ν : ℝ) (n : ℕ) : nigPostShape ν n = ν + (n : ℝ) := by rfl

/-- Zero sample size leaves the degrees-of-freedom parameter unchanged. -/
@[simp]
theorem nigPostShape_zero (ν : ℝ) : nigPostShape ν 0 = ν := by simp [nigPostShape_def]

/-- Positivity of `PaperLib.ProbabilityTheory.nigPostShape` for `ν > 0`. -/
theorem nigPostShape_pos {ν : ℝ} (hν : 0 < ν) (n : ℕ) : 0 < nigPostShape ν n := by
  rw [nigPostShape_def]; positivity

/-- Conjugate posterior Inverse-Gamma scale parameter
$\lambda_* = \lambda + \|y\|_2^2 + \langle \mu, \Sigma^{-1}\mu \rangle
- \langle \mu_*, \Sigma_*^{-1}\mu_* \rangle$. -/
noncomputable def nigPostScaleParam [DecidableEq ι] [DecidableEq κ]
    (μ : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ)
    (lam : ℝ) (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  lam + ‖y‖ ^ 2 + ⟪μ, S⁻¹.toEuclideanLin μ⟫ -
    ⟪nigPostMean μ S X y, (nigPostPrecision S X).toEuclideanLin (nigPostMean μ S X y)⟫

/-- Unfolding equation for `PaperLib.ProbabilityTheory.nigPostScaleParam`. -/
theorem nigPostScaleParam_def [DecidableEq ι] [DecidableEq κ]
    (μ : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ)
    (lam : ℝ) (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) :
    nigPostScaleParam μ S lam X y =
      lam + ‖y‖ ^ 2 + ⟪μ, S⁻¹.toEuclideanLin μ⟫ -
        ⟪nigPostMean μ S X y, (nigPostPrecision S X).toEuclideanLin (nigPostMean μ S X y)⟫ := by
  rfl

end PosteriorUpdates

/-! ### Completing-the-square identity and posterior scale positivity -/

section CompletingTheSquare

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Completing-the-square quadratic-form identity**: for positive-definite `S`, the combined
data and prior quadratic forms decompose into the posterior quadratic form centered at
`nigPostMean μ S X y` plus `nigPostScaleParam μ S lam X y - lam`. -/
theorem nig_quadForm_eq (μ : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosDef)
    (lam : ℝ) (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) (β : EuclideanSpace ℝ κ) :
    ‖y - X.toEuclideanLin β‖ ^ 2 + ⟪β - μ, S⁻¹.toEuclideanLin (β - μ)⟫ =
      ⟪β - nigPostMean μ S X y,
          (nigPostPrecision S X).toEuclideanLin (β - nigPostMean μ S X y)⟫ +
        (nigPostScaleParam μ S lam X y - lam) := by
  set P := nigPostPrecision S X
  set m := nigPostMean μ S X y
  have hdata : ‖y - X.toEuclideanLin β‖ ^ 2 =
      ‖y‖ ^ 2 - 2 * ⟪β, Xᵀ.toEuclideanLin y⟫ + ⟪β, (Xᵀ * X).toEuclideanLin β⟫ := by
    rw [norm_sub_sq_real, real_inner_comm (X.toEuclideanLin β) y, inner_toEuclideanLin_left,
      ← real_inner_self_eq_norm_sq (X.toEuclideanLin β), inner_toEuclideanLin_left,
      ← toEuclideanLin_mul_apply]
  have hprior : ⟪β - μ, S⁻¹.toEuclideanLin (β - μ)⟫ =
      ⟪β, S⁻¹.toEuclideanLin β⟫ - 2 * ⟪β, S⁻¹.toEuclideanLin μ⟫ + ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_toEuclideanLin_symm hS.inv.isHermitian μ β]; ring
  have hpost : ⟪β - m, P.toEuclideanLin (β - m)⟫ =
      ⟪β, P.toEuclideanLin β⟫ - 2 * ⟪β, P.toEuclideanLin m⟫ + ⟪m, P.toEuclideanLin m⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_toEuclideanLin_symm (nigPostPrecision_posDef hS X).isHermitian m β]; ring
  have hPβ : ⟪β, P.toEuclideanLin β⟫ =
      ⟪β, S⁻¹.toEuclideanLin β⟫ + ⟪β, (Xᵀ * X).toEuclideanLin β⟫ := by
    simp only [P, nigPostPrecision_def, map_add, LinearMap.add_apply, inner_add_right]
  have hβPm : ⟪β, P.toEuclideanLin m⟫ =
      ⟪β, S⁻¹.toEuclideanLin μ⟫ + ⟪β, Xᵀ.toEuclideanLin y⟫ := by
    rw [nigPostPrecision_toEuclideanLin_nigPostMean μ hS X y, inner_add_right]
  rw [hdata, hprior, hpost, hPβ, hβPm, nigPostScaleParam_def]; ring

/-- The posterior scale parameter `nigPostScaleParam μ S lam X y` is at least `lam`. -/
theorem nigPostScaleParam_ge (μ : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosDef)
    (lam : ℝ) (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) :
    lam ≤ nigPostScaleParam μ S lam X y := by
  have hq := nig_quadForm_eq μ hS lam X y (nigPostMean μ S X y)
  simp only [sub_self, map_zero, inner_zero_left, zero_add] at hq
  have hnn1 : 0 ≤ ‖y - X.toEuclideanLin (nigPostMean μ S X y)‖ ^ 2 := sq_nonneg _
  have hnn2 : 0 ≤ ⟪nigPostMean μ S X y - μ,
      S⁻¹.toEuclideanLin (nigPostMean μ S X y - μ)⟫ :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hS.inv.posSemidef).inner_nonneg_right _
  linarith

/-- Strict positivity of `nigPostScaleParam μ S lam X y` whenever `S.PosDef` and `lam > 0`. -/
theorem nigPostScaleParam_pos (μ : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosDef)
    {lam : ℝ} (hlam : 0 < lam) (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) :
    0 < nigPostScaleParam μ S lam X y :=
  lt_of_lt_of_le hlam (nigPostScaleParam_ge μ hS lam X y)

end CompletingTheSquare

/-! ### Exact NIG likelihood--prior factorization and marginal likelihood -/

section MarginalLikelihood

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Exact marginal likelihood $p(y \mid X, \mu, \Sigma, \nu, \lambda)$ of the conjugate
Normal--Inverse-Gamma Bayesian linear regression model. -/
noncomputable def nigMarginalLikelihood (μ : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ)
    (ν lam : ℝ) (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
    (Real.Gamma (nigPostShape ν (Fintype.card ι) / 2) / Real.Gamma (ν / 2)) *
    ((lam / 2) ^ (ν / 2) /
      (nigPostScaleParam μ S lam X y / 2) ^ (nigPostShape ν (Fintype.card ι) / 2)) *
    ((nigPostScale S X).det / S.det) ^ ((1 : ℝ) / 2)

/-- Unfolding equation for `PaperLib.ProbabilityTheory.nigMarginalLikelihood`. -/
theorem nigMarginalLikelihood_def (μ : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ)
    (ν lam : ℝ) (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) :
    nigMarginalLikelihood μ S ν lam X y =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (Real.Gamma (nigPostShape ν (Fintype.card ι) / 2) / Real.Gamma (ν / 2)) *
        ((lam / 2) ^ (ν / 2) /
          (nigPostScaleParam μ S lam X y / 2) ^ (nigPostShape ν (Fintype.card ι) / 2)) *
        ((nigPostScale S X).det / S.det) ^ ((1 : ℝ) / 2) := by rfl

/-- Positivity of `PaperLib.ProbabilityTheory.nigMarginalLikelihood` for `S.PosDef` and
`ν, lam > 0`. -/
theorem nigMarginalLikelihood_pos (μ : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosDef)
    {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) :
    0 < nigMarginalLikelihood μ S ν lam X y := by
  rw [nigMarginalLikelihood_def]
  have hν' : 0 < nigPostShape ν (Fintype.card ι) := nigPostShape_pos hν _
  have hlam' : 0 < nigPostScaleParam μ S lam X y := nigPostScaleParam_pos μ hS hlam X y
  have hdet1 : 0 < S.det := hS.det_pos
  have hdet2 : 0 < (nigPostScale S X).det := (nigPostScale_posDef hS X).det_pos
  positivity

/-- **Marginal-likelihood proportionality factorization**: separates `nigMarginalLikelihood` into an
explicit `(X, y, μ)`-independent prefactor times
`(nigPostScale S X).det ^ (1/2) * (nigPostScaleParam μ S lam X y) ^ (-(nigPostShape ν n / 2))`. -/
theorem nigMarginalLikelihood_eq_const_mul (μ : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ}
    (hS : S.PosDef) (ν : ℝ) {lam : ℝ} (hlam : 0 < lam) (X : Matrix ι κ ℝ)
    (y : EuclideanSpace ℝ ι) :
    nigMarginalLikelihood μ S ν lam X y =
      (Real.pi ^ (-(Fintype.card ι : ℝ) / 2) *
        (Real.Gamma (nigPostShape ν (Fintype.card ι) / 2) / Real.Gamma (ν / 2)) *
        lam ^ (ν / 2) * S.det ^ (-(1 : ℝ) / 2)) *
      ((nigPostScale S X).det ^ ((1 : ℝ) / 2) *
        (nigPostScaleParam μ S lam X y) ^ (-(nigPostShape ν (Fintype.card ι) / 2))) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set ν' : ℝ := nigPostShape ν (Fintype.card ι)
  set lam' : ℝ := nigPostScaleParam μ S lam X y
  have hlam' : 0 < lam' := nigPostScaleParam_pos μ hS hlam X y
  have hdet' : 0 < (nigPostScale S X).det := (nigPostScale_posDef hS X).det_pos
  rw [nigMarginalLikelihood_def, Real.mul_rpow (by positivity) (by positivity),
    Real.div_rpow hlam.le (by positivity), Real.div_rpow hlam'.le (by positivity),
    Real.div_rpow hdet'.le hS.det_pos.le]
  have hdet_inv : (S.det ^ ((1 : ℝ) / 2))⁻¹ = S.det ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_neg hS.det_pos.le]; congr 1; ring
  have htwo : (2 : ℝ) ^ (-n / 2) * ((2 : ℝ) ^ (ν' / 2) / (2 : ℝ) ^ (ν / 2)) = 1 := by
    rw [← Real.rpow_sub two_pos, ← Real.rpow_add two_pos,
      show -n / 2 + (ν' / 2 - ν / 2) = 0 by simp only [ν', nigPostShape_def, n]; ring,
      Real.rpow_zero]
  have hlam'_inv : (lam' ^ (ν' / 2))⁻¹ = lam' ^ (-(ν' / 2)) := (Real.rpow_neg hlam'.le _).symm
  have hne1 : (2 : ℝ) ^ (ν / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hne2 : (2 : ℝ) ^ (ν' / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hne3 : lam' ^ (ν' / 2) ≠ 0 := (Real.rpow_pos_of_pos hlam' _).ne'
  have hne4 : S.det ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hS.det_pos _).ne'
  rw [← hdet_inv, ← hlam'_inv]
  have hgoal := congrArg (· * (Real.pi ^ (-n / 2) * (Real.Gamma (ν' / 2) / Real.Gamma (ν / 2)) *
    lam ^ (ν / 2) * (S.det ^ ((1 : ℝ) / 2))⁻¹ *
    ((nigPostScale S X).det ^ ((1 : ℝ) / 2) * (lam' ^ (ν' / 2))⁻¹))) htwo
  rw [one_mul] at hgoal; rw [← hgoal]
  dsimp only [n, ν', lam'] at hne1 hne2 hne3 ⊢
  field_simp [hne1, hne2, hne3, hne4]

/-- **Exact pointwise NIG likelihood--prior factorization**: for positive-definite `S`, `ν > 0`,
`lam > 0`, and all `(β, σ2) : EuclideanSpace ℝ κ × ℝ`, the product of the Gaussian regression
likelihood and the NIG prior density equals the marginal likelihood times the conjugate posterior
NIG density. -/
theorem multivariateGaussianPDFReal_mul_nigPDFReal
    (μ : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosDef)
    {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι)
    (β : EuclideanSpace ℝ κ) (σ2 : ℝ) :
    multivariateGaussianPDFReal (X.toEuclideanLin β) (σ2 • (1 : Matrix ι ι ℝ)) y *
        nigPDFReal μ S ν lam β σ2 =
      nigMarginalLikelihood μ S ν lam X y *
        nigPDFReal (nigPostMean μ S X y) (nigPostScale S X)
          (nigPostShape ν (Fintype.card ι)) (nigPostScaleParam μ S lam X y) β σ2 := by
  -- Step 1: When `σ2 ≤ 0`, both sides vanish via the Inverse-Gamma density.
  rcases le_or_gt σ2 0 with hσ2 | hσ2
  · simp [hσ2]
  -- Step 2: For `σ2 > 0`, match exponential quadratic forms, `σ2` powers, and determinants.
  set n : ℝ := (Fintype.card ι : ℝ)
  set m' := nigPostMean μ S X y
  set S' := nigPostScale S X
  set ν' := nigPostShape ν (Fintype.card ι)
  set lam' := nigPostScaleParam μ S lam X y
  have hS' : S'.PosDef := nigPostScale_posDef hS X
  have hν' : 0 < ν' := nigPostShape_pos hν _
  have hlam' : 0 < lam' := nigPostScaleParam_pos μ hS hlam X y
  have hexp :
      Real.exp (-‖y - X.toEuclideanLin β‖ ^ 2 / (2 * σ2)) *
        Real.exp (-⟪β - μ, S⁻¹.toEuclideanLin (β - μ)⟫ / (2 * σ2)) *
        Real.exp (-(lam / 2) / σ2) =
      Real.exp (-⟪β - m', S'⁻¹.toEuclideanLin (β - m')⟫ / (2 * σ2)) *
        Real.exp (-(lam' / 2) / σ2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, nigPostScale_inv hS X]
    congr 1
    have hq := nig_quadForm_eq μ hS lam X y β
    dsimp only [m', lam'] at hq ⊢
    field_simp [hσ2.ne']; linarith
  have hσpow : σ2 ^ (-n / 2) * σ2 ^ (-(ν / 2) - 1) = σ2 ^ (-(ν' / 2) - 1) := by
    rw [← Real.rpow_add hσ2]; congr 1; simp only [ν', nigPostShape_def, n]; ring
  have hdet_fac : (S'.det / S.det) ^ ((1 : ℝ) / 2) * S'.det ^ (-(1 : ℝ) / 2) =
      S.det ^ (-(1 : ℝ) / 2) := by
    rw [Real.div_rpow hS'.det_pos.le hS.det_pos.le, div_eq_mul_inv, mul_right_comm,
      ← Real.rpow_add hS'.det_pos, show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero,
      one_mul, ← Real.rpow_neg hS.det_pos.le]
    congr 1; ring
  have hg'ne : Real.Gamma (ν' / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hlam'ne : (lam' / 2) ^ (ν' / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [nigPDFReal_def, nigPDFReal_def, nigMarginalLikelihood_def,
    multivariateGaussianPDFReal_smul_one _ hσ2 y, Real.mul_rpow (by positivity) hσ2.le,
    multivariateGaussianPDFReal_smul_posDef μ hS hσ2 β,
    multivariateGaussianPDFReal_smul_posDef m' hS' hσ2 β,
    inverseGammaPDFReal_of_pos (by positivity) (by positivity) hσ2,
    inverseGammaPDFReal_of_pos (by positivity) (by positivity) hσ2]
  have h1 : Real.exp (-‖y - X.toEuclideanLin β‖ ^ 2 / (2 * σ2)) *
        Real.exp (-⟪β - μ, S⁻¹.toEuclideanLin (β - μ)⟫ / (2 * σ2)) *
        Real.exp (-(lam / 2) / σ2) *
        (σ2 ^ (-n / 2) * σ2 ^ (-(ν / 2) - 1)) * S.det ^ (-(1 : ℝ) / 2) =
      Real.exp (-⟪β - m', S'⁻¹.toEuclideanLin (β - m')⟫ / (2 * σ2)) *
        Real.exp (-(lam' / 2) / σ2) *
        σ2 ^ (-(ν' / 2) - 1) * ((S'.det / S.det) ^ ((1 : ℝ) / 2) * S'.det ^ (-(1 : ℝ) / 2)) := by
    rw [hexp, hσpow, hdet_fac]
  calc _ = (2 * Real.pi) ^ (-n / 2) * (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) *
        σ2 ^ (-(Fintype.card κ : ℝ) / 2) * ((lam / 2) ^ (ν / 2) / Real.Gamma (ν / 2)) *
        (Real.exp (-‖y - X.toEuclideanLin β‖ ^ 2 / (2 * σ2)) *
          Real.exp (-⟪β - μ, S⁻¹.toEuclideanLin (β - μ)⟫ / (2 * σ2)) *
          Real.exp (-(lam / 2) / σ2) * (σ2 ^ (-n / 2) * σ2 ^ (-(ν / 2) - 1)) *
          S.det ^ (-(1 : ℝ) / 2)) := by ring
    _ = _ := by
      rw [h1]
      dsimp only [n, m', S', ν', lam'] at hg'ne hlam'ne ⊢
      field_simp [hg'ne, hlam'ne]

/-- **Exact product Bochner marginalization**: integrating the Gaussian regression likelihood
against the joint NIG prior density over `EuclideanSpace ℝ κ × ℝ` equals
`nigMarginalLikelihood μ S ν lam X y`. -/
theorem integral_multivariateGaussianPDFReal_mul_nigPDFReal
    (μ : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosDef)
    {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) :
    ∫ p : EuclideanSpace ℝ κ × ℝ,
        multivariateGaussianPDFReal (X.toEuclideanLin p.1) (p.2 • (1 : Matrix ι ι ℝ)) y *
          nigPDFReal μ S ν lam p.1 p.2 =
      nigMarginalLikelihood μ S ν lam X y := by
  simp_rw [multivariateGaussianPDFReal_mul_nigPDFReal μ hS hν hlam X y]
  rw [integral_const_mul,
    integral_nigPDFReal_eq_one _ (nigPostScale_posDef hS X) (nigPostShape_pos hν _)
      (nigPostScaleParam_pos μ hS hlam X y),
    mul_one]

/-- **Exact iterated Bochner marginalization**: integrating the Gaussian regression likelihood
against the NIG prior density over `β` and then `σ²` equals
`nigMarginalLikelihood μ S ν lam X y`. -/
theorem integral_integral_multivariateGaussianPDFReal_mul_nigPDFReal
    (μ : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosDef)
    {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) :
    ∫ σ2 : ℝ, ∫ β : EuclideanSpace ℝ κ,
        multivariateGaussianPDFReal (X.toEuclideanLin β) (σ2 • (1 : Matrix ι ι ℝ)) y *
          nigPDFReal μ S ν lam β σ2 =
      nigMarginalLikelihood μ S ν lam X y := by
  simp_rw [multivariateGaussianPDFReal_mul_nigPDFReal μ hS hν hlam X y, integral_const_mul]
  rw [integral_integral_nigPDFReal_eq_one _ (nigPostScale_posDef hS X) (nigPostShape_pos hν _)
    (nigPostScaleParam_pos μ hS hlam X y), mul_one]

/-- **Measure-level conjugate NIG Bayes update**: weighting `nigMeasure μ S ν lam` by the Gaussian
regression likelihood yields `nigMarginalLikelihood μ S ν lam X y` times the conjugate posterior
`nigMeasure`. -/
theorem lintegral_nigMeasure_mul_multivariateGaussianPDF
    (μ : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosDef)
    {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι)
    {F : EuclideanSpace ℝ κ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p * multivariateGaussianPDF (X.toEuclideanLin p.1) (p.2 • (1 : Matrix ι ι ℝ)) y
        ∂nigMeasure μ S ν lam =
      ENNReal.ofReal (nigMarginalLikelihood μ S ν lam X y) *
        ∫⁻ p, F p ∂nigMeasure (nigPostMean μ S X y) (nigPostScale S X)
          (nigPostShape ν (Fintype.card ι)) (nigPostScaleParam μ S lam X y) := by
  have hlik_meas : Measurable fun p : EuclideanSpace ℝ κ × ℝ ↦
      multivariateGaussianPDF (X.toEuclideanLin p.1) (p.2 • (1 : Matrix ι ι ℝ)) y := by
    rw [show (fun p : EuclideanSpace ℝ κ × ℝ ↦
        multivariateGaussianPDF (X.toEuclideanLin p.1) (p.2 • (1 : Matrix ι ι ℝ)) y) =
        fun p ↦ ENNReal.ofReal (multivariateGaussianPDFReal (X.toEuclideanLin p.1)
          (p.2 • (1 : Matrix ι ι ℝ)) y) from
      funext fun p ↦ congrFun (multivariateGaussianPDF_def _ _) y]
    exact (measurable_multivariateGaussianPDFReal_comp (1 : Matrix ι ι ℝ)
      (X.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp measurable_fst)
      measurable_const measurable_snd).ennreal_ofReal
  rw [nigMeasure_def, nigMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ (f := nigPDF μ S ν lam)
      (measurable_nigPDF μ S ν lam).aemeasurable
      (g := fun p ↦ F p * multivariateGaussianPDF (X.toEuclideanLin p.1)
        (p.2 • (1 : Matrix ι ι ℝ)) y) (hF.mul hlik_meas).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀
      (f := nigPDF (nigPostMean μ S X y) (nigPostScale S X)
        (nigPostShape ν (Fintype.card ι)) (nigPostScaleParam μ S lam X y))
      (measurable_nigPDF _ _ _ _).aemeasurable (g := F) hF.aemeasurable,
    ← lintegral_const_mul _ ((measurable_nigPDF _ _ _ _).mul hF)]
  refine lintegral_congr fun p ↦ ?_
  simp only [Pi.mul_apply, nigPDF_def, congrFun (multivariateGaussianPDF_def _ _) y]
  rw [mul_left_comm, ← ENNReal.ofReal_mul (nigPDFReal_nonneg _ _ _ _ _ _),
    mul_comm (nigPDFReal _ _ _ _ _ _),
    multivariateGaussianPDFReal_mul_nigPDFReal μ hS hν hlam X y p.1 p.2,
    ENNReal.ofReal_mul (nigMarginalLikelihood_pos μ hS hν hlam X y).le]
  ring

/-- **Lebesgue-integral marginalization against `nigMeasure`**: integrating the Gaussian
regression likelihood against the NIG prior measure yields
`ENNReal.ofReal (nigMarginalLikelihood μ S ν lam X y)`. -/
theorem lintegral_nigMeasure_multivariateGaussianPDF
    (μ : EuclideanSpace ℝ κ) {S : Matrix κ κ ℝ} (hS : S.PosDef)
    {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) :
    ∫⁻ p : EuclideanSpace ℝ κ × ℝ,
        multivariateGaussianPDF (X.toEuclideanLin p.1) (p.2 • (1 : Matrix ι ι ℝ)) y
      ∂nigMeasure μ S ν lam =
      ENNReal.ofReal (nigMarginalLikelihood μ S ν lam X y) := by
  have h := lintegral_nigMeasure_mul_multivariateGaussianPDF μ hS hν hlam X y
    (F := fun _ ↦ 1) measurable_const
  have : IsProbabilityMeasure (nigMeasure (nigPostMean μ S X y) (nigPostScale S X)
      (nigPostShape ν (Fintype.card ι)) (nigPostScaleParam μ S lam X y)) :=
    isProbabilityMeasure_nigMeasure _ (nigPostScale_posDef hS X) (nigPostShape_pos hν _)
      (nigPostScaleParam_pos μ hS hlam X y)
  simpa using h

end MarginalLikelihood

/-! ### Concrete non-degenerate witness on `Fin 2` -/

section Witness

/-- Concrete non-degenerate witness of conjugate NIG Bayesian linear regression on `Fin 2` with
`S = 1`, `X = 1`, `μ = 0`, `ν = 2`, `lam = 2`, and `y = e₀ ≠ 0`. -/
private theorem exists_nigLinear_fin_two_witness :
    let μ : EuclideanSpace ℝ (Fin 2) := 0
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ν : ℝ := 2
    let lam : ℝ := 2
    let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    y ≠ 0 ∧ (nigPostScale S X).PosDef ∧ nigPostShape ν (Fintype.card (Fin 2)) = 4 ∧
      nigPostScaleParam μ S lam X y = 5 / 2 ∧
      nigMarginalLikelihood μ S ν lam X y = 4 / (25 * Real.pi) ∧
      0 < nigMarginalLikelihood μ S ν lam X y ∧ IsProbabilityMeasure (nigMeasure μ S ν lam) ∧
      ∫ σ2 : ℝ, ∫ β : EuclideanSpace ℝ (Fin 2),
          multivariateGaussianPDFReal (X.toEuclideanLin β)
            (σ2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) y * nigPDFReal μ S ν lam β σ2 =
        nigMarginalLikelihood μ S ν lam X y := by
  intro μ S X ν lam y
  have hS : S.PosDef := Matrix.PosDef.one
  have hν : 0 < ν := by norm_num [ν]
  have hlam : 0 < lam := by norm_num [lam]
  have hy_ne : y ≠ 0 := by
    intro h
    have h0 : y 0 = 0 := by rw [h]; rfl
    simp [y] at h0
  have h1inv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := by simp
  have hP : nigPostPrecision S X = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [nigPostPrecision_def]; simp only [S, X, h1inv, Matrix.transpose_one, mul_one, two_smul]
  have hS' : nigPostScale S X = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [nigPostScale_def, hP, inv_smul_posDef Matrix.PosDef.one two_pos, h1inv]
  have hm' : nigPostMean μ S X y = (2⁻¹ : ℝ) • y := by
    rw [nigPostMean_def, hS']
    simp only [μ, S, X, h1inv, Matrix.transpose_one, map_zero, zero_add, map_smul,
      LinearMap.smul_apply, toEuclideanLin_one_apply]
  have hnorm_y : ‖y‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [y]
  have hshape : nigPostShape ν (Fintype.card (Fin 2)) = 4 := by rw [nigPostShape_def]; norm_num [ν]
  have hscale : nigPostScaleParam μ S lam X y = 5 / 2 := by
    rw [nigPostScaleParam_def, hP, hm']
    simp only [μ, inner_zero_left, add_zero, map_smul, LinearMap.smul_apply,
      toEuclideanLin_one_apply, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, hnorm_y]
    norm_num [lam]
  have hdet' : (nigPostScale S X).det = 1 / 4 := by
    rw [hS', Matrix.det_smul, Matrix.det_one]; norm_num
  have hml : nigMarginalLikelihood μ S ν lam X y = 4 / (25 * Real.pi) := by
    rw [nigMarginalLikelihood_def, hshape, hscale, hdet', show S.det = 1 from Matrix.det_one]
    have hgam1 : Real.Gamma (2 / 2 : ℝ) = 1 := by norm_num [Real.Gamma_one]
    have hgam2 : Real.Gamma (4 / 2 : ℝ) = 1 := by
      rw [show (4 / 2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        mul_one]
    have h2pi : (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
      rw [show -(Fintype.card (Fin 2) : ℝ) / 2 = -(1 : ℝ) by norm_num, Real.rpow_neg_one]
    have hsqrt : ((1 / 4 : ℝ) / 1) ^ ((1 : ℝ) / 2) = 1 / 2 := by
      rw [div_one, ← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hpow1 : (lam / 2) ^ (ν / 2) = 1 := by norm_num [ν, lam]
    have hpow2 : ((5 / 2 : ℝ) / 2) ^ ((4 : ℝ) / 2) = 25 / 16 := by
      rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h2pi, hgam2, show ν / 2 = 2 / 2 by rfl, hgam1, hpow1, hpow2, hsqrt]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]; ring
  refine ⟨hy_ne, nigPostScale_posDef hS X, hshape, hscale, hml,
    nigMarginalLikelihood_pos μ hS hν hlam X y, isProbabilityMeasure_nigMeasure μ hS hν hlam,
    integral_integral_multivariateGaussianPDFReal_mul_nigPDFReal μ hS hν hlam X y⟩

end Witness

end PaperLib.ProbabilityTheory
