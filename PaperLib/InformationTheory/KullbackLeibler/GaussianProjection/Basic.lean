/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Directional Gaussian Relative Entropy and Fisher–Mahalanobis Optimization

One-dimensional linear projections `x ↦ ⟪v, x⟫` of multivariate Gaussian measures on
`EuclideanSpace ℝ ι`, their closed-form Kullback–Leibler divergence `gaussianProjectedKL`, and
optimal directional discrimination in the equal-covariance (Fisher/Mahalanobis) regime.

## Main definitions

* `PaperLib.InformationTheory.gaussianProjectedKL`: Kullback–Leibler divergence between
  one-dimensional projections of `multivariateGaussian μ₁ R₁` and `multivariateGaussian μ₂ R₂`
  along `v`.
* `PaperLib.InformationTheory.fisherDirectionalRatio`: directional Fisher/Mahalanobis
  signal-to-noise ratio `⟪v, Δ⟫ ^ 2 / ⟪v, R.toEuclideanLin v⟫`.

## Main results

* `PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos`,
  `PaperLib.Matrix.PosDef.toEuclideanLin_injective`,
  `PaperLib.Matrix.PosDef.toEuclideanLin_inv_cancel_left`,
  `PaperLib.Matrix.PosDef.toEuclideanLin_inv_cancel_right`: strict positivity, injectivity, and
  inverse cancellation of `R.toEuclideanLin` for positive-definite `R`.
* `PaperLib.InformationTheory.gaussianProjectedKL_def`,
  `PaperLib.InformationTheory.gaussianProjectedKL_zero`,
  `PaperLib.InformationTheory.gaussianProjectedKL_smul`,
  `PaperLib.InformationTheory.gaussianProjectedKL_le_klDiv`,
  `PaperLib.InformationTheory.gaussianProjectedKL_ne_top`,
  `PaperLib.InformationTheory.toReal_gaussianProjectedKL`,
  `PaperLib.InformationTheory.gaussianProjectedKL_eq`,
  `PaperLib.InformationTheory.toReal_gaussianProjectedKL_same_cov`: scaling invariance,
  data-processing upper bound, finiteness, closed-form formulas, and equal-covariance
  specialization.
* `PaperLib.InformationTheory.fisherDirectionalRatio_def`,
  `PaperLib.InformationTheory.fisherDirectionalRatio_zero`,
  `PaperLib.InformationTheory.fisherDirectionalRatio_smul`,
  `PaperLib.InformationTheory.fisherDirectionalRatio_le`,
  `PaperLib.InformationTheory.fisherDirectionalRatio_eq_iff`: Cauchy–Schwarz Mahalanobis upper
  bound `⟪v, Δ⟫ ^ 2 / ⟪v, R.toEuclideanLin v⟫ ≤ ⟪Δ, R⁻¹.toEuclideanLin Δ⟫` and exact
  characterization of equality.
* `PaperLib.InformationTheory.toReal_gaussianProjectedKL_same_cov_le`,
  `PaperLib.InformationTheory.toReal_gaussianProjectedKL_same_cov_eq_iff`,
  `PaperLib.InformationTheory.exists_unit_maximizer_gaussianProjectedKL_same_cov`: sharp
  Mahalanobis upper bound, characterization of maximizing directions, and unit-vector attainment
  for equal-covariance projected Gaussian KL divergence.

## References

* R. A. Fisher, "The use of multiple measurements in taxonomic problems", *Annals of Eugenics*
  7 (1936), 179–188, `doi:10.1111/j.1469-1809.1936.tb02137.x`.
* S. Kullback and R. A. Leibler, "On information and sufficiency", *The Annals of Mathematical
  Statistics* 22 (1951), 79–86, `doi:10.1214/aoms/1177729694`.
* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley (1982),
  `doi:10.1002/9780470316559`.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience
  (2006), `ISBN 978-0-471-24195-9`, `doi:10.1002/047174882x`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2012),
  `doi:10.1017/cbo9781139020411`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a positive-definite real matrix `R` and any nonzero vector `v : EuclideanSpace ℝ ι`,
the quadratic form `⟪v, R.toEuclideanLin v⟫` is strictly positive. -/
theorem PosDef.inner_toEuclideanLin_pos {R : _root_.Matrix ι ι ℝ} (hR : R.PosDef)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    0 < ⟪v, R.toEuclideanLin v⟫ := by
  have hv_ne : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective 2 h)
  simpa [EuclideanSpace.inner_eq_star_dotProduct, _root_.Matrix.ofLp_toLpLin,
    _root_.Matrix.toLin'_apply, dotProduct_comm] using hR.dotProduct_mulVec_pos hv_ne

/-- A positive-definite real matrix induces an injective map `R.toEuclideanLin`. -/
theorem PosDef.toEuclideanLin_injective {R : _root_.Matrix ι ι ℝ} (hR : R.PosDef) :
    Function.Injective R.toEuclideanLin := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  have hpos := PosDef.inner_toEuclideanLin_pos hR hv0
  rw [hv, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

/-- Left multiplication by `R.toEuclideanLin` cancels `R⁻¹.toEuclideanLin` for positive-definite
`R`. -/
theorem PosDef.toEuclideanLin_inv_cancel_left {R : _root_.Matrix ι ι ℝ} (hR : R.PosDef)
    (v : EuclideanSpace ℝ ι) :
    R.toEuclideanLin (R⁻¹.toEuclideanLin v) = v := by
  have hunit : IsUnit R.det := isUnit_iff_ne_zero.mpr hR.det_pos.ne'
  rw [← LinearMap.comp_apply, ← _root_.Matrix.toLpLin_mul_same,
    _root_.Matrix.mul_nonsing_inv R hunit]
  simp

/-- Left multiplication by `R⁻¹.toEuclideanLin` cancels `R.toEuclideanLin` for positive-definite
`R`. -/
theorem PosDef.toEuclideanLin_inv_cancel_right {R : _root_.Matrix ι ι ℝ} (hR : R.PosDef)
    (v : EuclideanSpace ℝ ι) :
    R⁻¹.toEuclideanLin (R.toEuclideanLin v) = v := by
  have hunit : IsUnit R.det := isUnit_iff_ne_zero.mpr hR.det_pos.ne'
  rw [← LinearMap.comp_apply, ← _root_.Matrix.toLpLin_mul_same,
    _root_.Matrix.nonsing_inv_mul R hunit]
  simp

end PaperLib.Matrix

namespace PaperLib.InformationTheory

section ProjectedKL

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Kullback–Leibler divergence between the one-dimensional linear projections of
`multivariateGaussian μ₁ R₁` and `multivariateGaussian μ₂ R₂` along the direction `v`. -/
noncomputable def gaussianProjectedKL (μ₁ μ₂ : EuclideanSpace ℝ ι) (R₁ R₂ : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  klDiv ((multivariateGaussian μ₁ R₁).map (fun x ↦ ⟪v, x⟫))
    ((multivariateGaussian μ₂ R₂).map (fun x ↦ ⟪v, x⟫))

/-- Definitional unfolding of `PaperLib.InformationTheory.gaussianProjectedKL`. -/
theorem gaussianProjectedKL_def (μ₁ μ₂ : EuclideanSpace ℝ ι) (R₁ R₂ : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) :
    gaussianProjectedKL μ₁ μ₂ R₁ R₂ v =
      klDiv ((multivariateGaussian μ₁ R₁).map (fun x ↦ ⟪v, x⟫))
        ((multivariateGaussian μ₂ R₂).map (fun x ↦ ⟪v, x⟫)) := by
  rfl

/-- Projecting along the zero vector yields zero projected KL divergence. -/
@[simp]
theorem gaussianProjectedKL_zero (μ₁ μ₂ : EuclideanSpace ℝ ι) (R₁ R₂ : Matrix ι ι ℝ) :
    gaussianProjectedKL μ₁ μ₂ R₁ R₂ 0 = 0 := by
  have hmap : ∀ μ R, (multivariateGaussian μ R).map (fun x ↦ ⟪(0 : EuclideanSpace ℝ ι), x⟫) =
      Measure.dirac 0 := fun μ R ↦ by
    simp_rw [inner_zero_left]
    rw [Measure.map_const, measure_univ, one_smul]
  rw [gaussianProjectedKL_def, hmap, hmap, klDiv_self]

/-- Projected KL divergence is invariant under nonzero scaling of the projection direction. -/
@[simp]
theorem gaussianProjectedKL_smul (μ₁ μ₂ : EuclideanSpace ℝ ι) (R₁ R₂ : Matrix ι ι ℝ)
    {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ ι) :
    gaussianProjectedKL μ₁ μ₂ R₁ R₂ (c • v) = gaussianProjectedKL μ₁ μ₂ R₁ R₂ v := by
  let f : ℝ → ℝ := fun y ↦ c * y
  let g : ℝ → ℝ := fun y ↦ c⁻¹ * y
  have hf_meas : Measurable f := by fun_prop
  have hg_meas : Measurable g := by fun_prop
  have hcomp : ∀ μ R, (multivariateGaussian μ R).map (fun x ↦ ⟪c • v, x⟫) =
      ((multivariateGaussian μ R).map (fun x ↦ ⟪v, x⟫)).map f := fun μ R ↦ by
    rw [Measure.map_map hf_meas (by fun_prop)]
    congr 1
    ext x
    simp [f, real_inner_smul_left]
  have hcancel : ∀ μ R,
      (((multivariateGaussian μ R).map (fun x ↦ ⟪v, x⟫)).map f).map g =
        (multivariateGaussian μ R).map (fun x ↦ ⟪v, x⟫) := fun μ R ↦ by
    rw [Measure.map_map hg_meas hf_meas]
    have hgf : g ∘ f = id := funext fun y ↦ by simp [f, g, hc]
    rw [hgf, Measure.map_id]
  rw [gaussianProjectedKL_def, gaussianProjectedKL_def, hcomp, hcomp]
  refine le_antisymm (klDiv_map_le _ _ hf_meas) ?_
  have hback := klDiv_map_le
    (((multivariateGaussian μ₁ R₁).map (fun x ↦ ⟪v, x⟫)).map f)
    (((multivariateGaussian μ₂ R₂).map (fun x ↦ ⟪v, x⟫)).map f) hg_meas
  rwa [hcancel, hcancel] at hback

/-- Data-processing upper bound: any directional projected KL divergence is bounded above by the
full multivariate KL divergence. -/
theorem gaussianProjectedKL_le_klDiv (μ₁ μ₂ : EuclideanSpace ℝ ι) (R₁ R₂ : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) :
    gaussianProjectedKL μ₁ μ₂ R₁ R₂ v ≤
      klDiv (multivariateGaussian μ₁ R₁) (multivariateGaussian μ₂ R₂) :=
  klDiv_map_le _ _ (by fun_prop)

/-- For positive-definite covariance matrices `R₁` and `R₂`, the directional projected KL
divergence is finite for every projection vector `v`. -/
theorem gaussianProjectedKL_ne_top (μ₁ μ₂ : EuclideanSpace ℝ ι) {R₁ R₂ : Matrix ι ι ℝ}
    (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) (v : EuclideanSpace ℝ ι) :
    gaussianProjectedKL μ₁ μ₂ R₁ R₂ v ≠ ∞ := by
  by_cases hv : v = 0
  · subst hv
    simp
  · rw [gaussianProjectedKL_def,
      TauCeti.Probability.map_inner_multivariateGaussian μ₁ v hR₁.posSemidef,
      TauCeti.Probability.map_inner_multivariateGaussian μ₂ v hR₂.posSemidef]
    exact klDiv_gaussianReal_ne_top
      (Real.toNNReal_pos.mpr (PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos hR₁ hv)).ne'
      (Real.toNNReal_pos.mpr (PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos hR₂ hv)).ne'

/-- Real-valued closed form for the directional projected Gaussian KL divergence along any nonzero
vector `v`. -/
theorem toReal_gaussianProjectedKL (μ₁ μ₂ : EuclideanSpace ℝ ι) {R₁ R₂ : Matrix ι ι ℝ}
    (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    (gaussianProjectedKL μ₁ μ₂ R₁ R₂ v).toReal =
      2⁻¹ * (⟪v, R₁.toEuclideanLin v⟫ / ⟪v, R₂.toEuclideanLin v⟫ +
        ⟪v, μ₁ - μ₂⟫ ^ 2 / ⟪v, R₂.toEuclideanLin v⟫ - 1 +
        Real.log (⟪v, R₂.toEuclideanLin v⟫ / ⟪v, R₁.toEuclideanLin v⟫)) := by
  have hpos₁ : 0 < ⟪v, R₁.toEuclideanLin v⟫ :=
    PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos hR₁ hv
  have hpos₂ : 0 < ⟪v, R₂.toEuclideanLin v⟫ :=
    PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos hR₂ hv
  have hv₁ : (⟪v, R₁.toEuclideanLin v⟫).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hpos₁).ne'
  have hv₂ : (⟪v, R₂.toEuclideanLin v⟫).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hpos₂).ne'
  rw [gaussianProjectedKL_def,
    TauCeti.Probability.map_inner_multivariateGaussian μ₁ v hR₁.posSemidef,
    TauCeti.Probability.map_inner_multivariateGaussian μ₂ v hR₂.posSemidef,
    toReal_klDiv_gaussianReal _ _ hv₁ hv₂,
    Real.coe_toNNReal _ hpos₁.le, Real.coe_toNNReal _ hpos₂.le,
    ← inner_sub_right]
  field_simp [hpos₁.ne', hpos₂.ne']
  ring

/-- Extended-nonnegative closed form for the directional projected Gaussian KL divergence along
any nonzero vector `v`. -/
theorem gaussianProjectedKL_eq (μ₁ μ₂ : EuclideanSpace ℝ ι) {R₁ R₂ : Matrix ι ι ℝ}
    (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    gaussianProjectedKL μ₁ μ₂ R₁ R₂ v =
      ENNReal.ofReal (2⁻¹ * (⟪v, R₁.toEuclideanLin v⟫ / ⟪v, R₂.toEuclideanLin v⟫ +
        ⟪v, μ₁ - μ₂⟫ ^ 2 / ⟪v, R₂.toEuclideanLin v⟫ - 1 +
        Real.log (⟪v, R₂.toEuclideanLin v⟫ / ⟪v, R₁.toEuclideanLin v⟫))) := by
  rw [← ENNReal.ofReal_toReal (gaussianProjectedKL_ne_top μ₁ μ₂ hR₁ hR₂ v),
    toReal_gaussianProjectedKL μ₁ μ₂ hR₁ hR₂ hv]

/-- Real-valued equal-covariance specialization of the directional projected Gaussian KL
divergence along any nonzero vector `v`. -/
theorem toReal_gaussianProjectedKL_same_cov (μ₁ μ₂ : EuclideanSpace ℝ ι) {R : Matrix ι ι ℝ}
    (hR : R.PosDef) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    (gaussianProjectedKL μ₁ μ₂ R R v).toReal =
      2⁻¹ * (⟪v, μ₁ - μ₂⟫ ^ 2 / ⟪v, R.toEuclideanLin v⟫) := by
  have hpos : 0 < ⟪v, R.toEuclideanLin v⟫ :=
    PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos hR hv
  rw [toReal_gaussianProjectedKL μ₁ μ₂ hR hR hv, div_self hpos.ne', Real.log_one]
  ring

end ProjectedKL

/-! ### Equal-covariance Fisher/Mahalanobis directional optimization -/

section FisherOptimization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The directional Fisher/Mahalanobis signal-to-noise ratio
`⟪v, Δ⟫ ^ 2 / ⟪v, R.toEuclideanLin v⟫` for a covariance matrix `R`, difference vector `Δ`, and
projection direction `v`. -/
noncomputable def fisherDirectionalRatio (R : Matrix ι ι ℝ) (Δ v : EuclideanSpace ℝ ι) : ℝ :=
  ⟪v, Δ⟫ ^ 2 / ⟪v, R.toEuclideanLin v⟫

/-- Definitional unfolding of `PaperLib.InformationTheory.fisherDirectionalRatio`. -/
theorem fisherDirectionalRatio_def (R : Matrix ι ι ℝ) (Δ v : EuclideanSpace ℝ ι) :
    fisherDirectionalRatio R Δ v = ⟪v, Δ⟫ ^ 2 / ⟪v, R.toEuclideanLin v⟫ := by
  rfl

/-- Evaluating `fisherDirectionalRatio` at the zero projection direction gives `0`. -/
@[simp]
theorem fisherDirectionalRatio_zero (R : Matrix ι ι ℝ) (Δ : EuclideanSpace ℝ ι) :
    fisherDirectionalRatio R Δ 0 = 0 := by
  simp [fisherDirectionalRatio]

/-- `fisherDirectionalRatio` is invariant under nonzero scaling of the projection vector `v`. -/
@[simp]
theorem fisherDirectionalRatio_smul (R : Matrix ι ι ℝ) (Δ : EuclideanSpace ℝ ι)
    {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ ι) :
    fisherDirectionalRatio R Δ (c • v) = fisherDirectionalRatio R Δ v := by
  simp only [fisherDirectionalRatio, real_inner_smul_left, map_smul, real_inner_smul_right]
  field_simp [hc]

private lemma inner_sub_smul_toEuclideanLin_eq {R : Matrix ι ι ℝ} (hR : R.PosDef)
    (Δ : EuclideanSpace ℝ ι) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    let w := R⁻¹.toEuclideanLin Δ
    let t := ⟪v, Δ⟫ / ⟪v, R.toEuclideanLin v⟫
    ⟪w - t • v, R.toEuclideanLin (w - t • v)⟫ =
      ⟪Δ, R⁻¹.toEuclideanLin Δ⟫ - fisherDirectionalRatio R Δ v := by
  intro w t
  have hpos : 0 < ⟪v, R.toEuclideanLin v⟫ :=
    PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos hR hv
  have hRw : R.toEuclideanLin w = Δ :=
    PaperLib.Matrix.PosDef.toEuclideanLin_inv_cancel_left hR Δ
  have hsym : R.toEuclideanLin.IsSymmetric :=
    _root_.Matrix.isSymmetric_toEuclideanLin_iff.mpr hR.isHermitian
  have hwRv : ⟪w, R.toEuclideanLin v⟫ = ⟪v, Δ⟫ := by
    rw [← hsym w v, hRw, real_inner_comm]
  have hvRw : ⟪v, R.toEuclideanLin w⟫ = ⟪v, Δ⟫ := by rw [hRw]
  have hwRw : ⟪w, R.toEuclideanLin w⟫ = ⟪Δ, R⁻¹.toEuclideanLin Δ⟫ := by
    rw [hRw, real_inner_comm]
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    hwRw, hwRv, hvRw, fisherDirectionalRatio_def]
  dsimp only [t]
  field_simp [hpos.ne']
  ring

/-- **Fisher/Mahalanobis directional inequality**: for positive-definite `R`,
`⟪v, Δ⟫ ^ 2 / ⟪v, R.toEuclideanLin v⟫ ≤ ⟪Δ, R⁻¹.toEuclideanLin Δ⟫`. -/
theorem fisherDirectionalRatio_le {R : Matrix ι ι ℝ} (hR : R.PosDef)
    (Δ v : EuclideanSpace ℝ ι) :
    fisherDirectionalRatio R Δ v ≤ ⟪Δ, R⁻¹.toEuclideanLin Δ⟫ := by
  by_cases hv : v = 0
  · subst hv
    rw [fisherDirectionalRatio_zero]
    by_cases hΔ : Δ = 0
    · subst hΔ
      simp
    · exact (PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos hR.inv hΔ).le
  · have hid := inner_sub_smul_toEuclideanLin_eq hR Δ hv
    set w := R⁻¹.toEuclideanLin Δ
    set t := ⟪v, Δ⟫ / ⟪v, R.toEuclideanLin v⟫
    have hnn : 0 ≤ ⟪w - t • v, R.toEuclideanLin (w - t • v)⟫ := by
      by_cases h0 : w - t • v = 0
      · simp [h0]
      · exact (PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos hR h0).le
    linarith [hid, hnn]

/-- **Characterization of equality in the Fisher/Mahalanobis directional bound**: for `Δ ≠ 0` and
`v ≠ 0`, `fisherDirectionalRatio R Δ v = ⟪Δ, R⁻¹.toEuclideanLin Δ⟫` if and only if `v` is a
nonzero scalar multiple of `R⁻¹.toEuclideanLin Δ`. -/
theorem fisherDirectionalRatio_eq_iff {R : Matrix ι ι ℝ} (hR : R.PosDef)
    {Δ v : EuclideanSpace ℝ ι} (hΔ : Δ ≠ 0) (hv : v ≠ 0) :
    fisherDirectionalRatio R Δ v = ⟪Δ, R⁻¹.toEuclideanLin Δ⟫ ↔
      ∃ c : ℝ, c ≠ 0 ∧ v = c • R⁻¹.toEuclideanLin Δ := by
  set w := R⁻¹.toEuclideanLin Δ
  have hw_ne : w ≠ 0 := by
    intro h0
    have h1 := PaperLib.Matrix.PosDef.toEuclideanLin_inv_cancel_left hR Δ
    change R.toEuclideanLin w = Δ at h1
    rw [h0, map_zero] at h1
    exact hΔ h1.symm
  constructor
  · intro heq
    have hid := inner_sub_smul_toEuclideanLin_eq hR Δ hv
    set t := ⟪v, Δ⟫ / ⟪v, R.toEuclideanLin v⟫
    have hz : ⟪w - t • v, R.toEuclideanLin (w - t • v)⟫ = 0 := by linarith
    have hdiff0 : w - t • v = 0 := by
      by_contra hne
      exact (PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos hR hne).ne' hz
    have hwtv : w = t • v := sub_eq_zero.mp hdiff0
    have ht : t ≠ 0 := by
      intro ht0
      rw [ht0, zero_smul] at hwtv
      exact hw_ne hwtv
    refine ⟨t⁻¹, inv_ne_zero ht, ?_⟩
    rw [hwtv, smul_smul, inv_mul_cancel₀ ht, one_smul]
  · rintro ⟨c, hc, rfl⟩
    rw [fisherDirectionalRatio_smul R Δ hc w, fisherDirectionalRatio_def,
      PaperLib.Matrix.PosDef.toEuclideanLin_inv_cancel_left hR]
    have hpos : 0 < ⟪Δ, w⟫ := PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos hR.inv hΔ
    rw [real_inner_comm w Δ]
    field_simp [hpos.ne']

/-- Upper bound on the equal-covariance directional projected Gaussian KL divergence by the
Mahalanobis quadratic form `2⁻¹ * ⟪μ₁ - μ₂, R⁻¹.toEuclideanLin (μ₁ - μ₂)⟫`. -/
theorem toReal_gaussianProjectedKL_same_cov_le (μ₁ μ₂ : EuclideanSpace ℝ ι) {R : Matrix ι ι ℝ}
    (hR : R.PosDef) (v : EuclideanSpace ℝ ι) :
    (gaussianProjectedKL μ₁ μ₂ R R v).toReal ≤
      2⁻¹ * ⟪μ₁ - μ₂, R⁻¹.toEuclideanLin (μ₁ - μ₂)⟫ := by
  by_cases hv : v = 0
  · subst hv
    rw [gaussianProjectedKL_zero, ENNReal.toReal_zero]
    by_cases hμ : μ₁ - μ₂ = 0
    · simp [hμ]
    · exact mul_nonneg (by positivity)
        (PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos hR.inv hμ).le
  · rw [toReal_gaussianProjectedKL_same_cov μ₁ μ₂ hR hv, ← fisherDirectionalRatio_def]
    exact mul_le_mul_of_nonneg_left (fisherDirectionalRatio_le hR (μ₁ - μ₂) v) (by positivity)

/-- Characterization of maximizing directions for the equal-covariance directional projected
Gaussian KL divergence when `μ₁ ≠ μ₂`. -/
theorem toReal_gaussianProjectedKL_same_cov_eq_iff {μ₁ μ₂ : EuclideanSpace ℝ ι} (hμ : μ₁ ≠ μ₂)
    {R : Matrix ι ι ℝ} (hR : R.PosDef) (v : EuclideanSpace ℝ ι) :
    (gaussianProjectedKL μ₁ μ₂ R R v).toReal =
        2⁻¹ * ⟪μ₁ - μ₂, R⁻¹.toEuclideanLin (μ₁ - μ₂)⟫ ↔
      ∃ c : ℝ, c ≠ 0 ∧ v = c • R⁻¹.toEuclideanLin (μ₁ - μ₂) := by
  have hΔ : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hμ
  have hpos_rhs : 0 < 2⁻¹ * ⟪μ₁ - μ₂, R⁻¹.toEuclideanLin (μ₁ - μ₂)⟫ :=
    mul_pos (by positivity) (PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos hR.inv hΔ)
  constructor
  · intro heq
    have hv : v ≠ 0 := by
      intro hv0
      subst hv0
      rw [gaussianProjectedKL_zero, ENNReal.toReal_zero] at heq
      linarith
    rw [toReal_gaussianProjectedKL_same_cov μ₁ μ₂ hR hv, ← fisherDirectionalRatio_def] at heq
    have hhalf : (2⁻¹ : ℝ) ≠ 0 := by positivity
    have hfr : fisherDirectionalRatio R (μ₁ - μ₂) v = ⟪μ₁ - μ₂, R⁻¹.toEuclideanLin (μ₁ - μ₂)⟫ :=
      mul_left_cancel₀ hhalf heq
    exact (fisherDirectionalRatio_eq_iff hR hΔ hv).mp hfr
  · rintro ⟨c, hc, rfl⟩
    have hw_ne : R⁻¹.toEuclideanLin (μ₁ - μ₂) ≠ 0 := by
      intro h0
      have hpos := PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos hR.inv hΔ
      rw [h0, inner_zero_right] at hpos
      exact lt_irrefl 0 hpos
    have hv : c • R⁻¹.toEuclideanLin (μ₁ - μ₂) ≠ 0 := smul_ne_zero hc hw_ne
    rw [toReal_gaussianProjectedKL_same_cov μ₁ μ₂ hR hv, ← fisherDirectionalRatio_def,
      (fisherDirectionalRatio_eq_iff hR hΔ hv).mpr ⟨c, hc, rfl⟩]

/-- Existence of a unit direction globally maximizing the equal-covariance projected Gaussian KL
divergence and saturating the full multivariate Gaussian KL divergence. -/
theorem exists_unit_maximizer_gaussianProjectedKL_same_cov [Nonempty ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    ∃ u : EuclideanSpace ℝ ι, ‖u‖ = 1 ∧
      (gaussianProjectedKL μ₁ μ₂ R R u).toReal =
        2⁻¹ * ⟪μ₁ - μ₂, R⁻¹.toEuclideanLin (μ₁ - μ₂)⟫ ∧
      (gaussianProjectedKL μ₁ μ₂ R R u).toReal =
        (klDiv (multivariateGaussian μ₁ R) (multivariateGaussian μ₂ R)).toReal ∧
      ∀ v : EuclideanSpace ℝ ι,
        (gaussianProjectedKL μ₁ μ₂ R R v).toReal ≤ (gaussianProjectedKL μ₁ μ₂ R R u).toReal := by
  have hfull : (klDiv (multivariateGaussian μ₁ R) (multivariateGaussian μ₂ R)).toReal =
      2⁻¹ * ⟪μ₁ - μ₂, R⁻¹.toEuclideanLin (μ₁ - μ₂)⟫ := by
    rw [toReal_klDiv_multivariateGaussian_same_cov μ₁ μ₂ hR]
    have hneg : μ₂ - μ₁ = -(μ₁ - μ₂) := by abel
    rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  by_cases hμ : μ₁ = μ₂
  · subst hμ
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨EuclideanSpace.single i₀ 1, by simp, ?_, ?_, fun v ↦ ?_⟩
    · simp [gaussianProjectedKL_def]
    · simp [gaussianProjectedKL_def]
    · simp [gaussianProjectedKL_def]
  · have hΔ : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hμ
    set w := R⁻¹.toEuclideanLin (μ₁ - μ₂)
    have hw_ne : w ≠ 0 := by
      intro h0
      have hpos := PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos hR.inv hΔ
      rw [show R⁻¹.toEuclideanLin (μ₁ - μ₂) = w from rfl, h0, inner_zero_right] at hpos
      exact lt_irrefl 0 hpos
    have hnorm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
    set u := ‖w‖⁻¹ • w
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ hnorm_ne]
    have heq : (gaussianProjectedKL μ₁ μ₂ R R u).toReal =
        2⁻¹ * ⟪μ₁ - μ₂, R⁻¹.toEuclideanLin (μ₁ - μ₂)⟫ :=
      (toReal_gaussianProjectedKL_same_cov_eq_iff hμ hR u).mpr ⟨‖w‖⁻¹, inv_ne_zero hnorm_ne, rfl⟩
    refine ⟨u, hu_norm, heq, heq.trans hfull.symm, fun v ↦ ?_⟩
    rw [heq]
    exact toReal_gaussianProjectedKL_same_cov_le μ₁ μ₂ hR v

end FisherOptimization

/-! ### Domain-authentic bivariate witnesses -/

section Witnesses

private noncomputable def witnessCovFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  _root_.Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1

private lemma isHermitian_witnessCovFinTwo : witnessCovFinTwo.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessCovFinTwo]

private lemma posDef_witnessCovFinTwo : witnessCovFinTwo.PosDef := by
  refine _root_.Matrix.PosDef.of_dotProduct_mulVec_pos isHermitian_witnessCovFinTwo fun x hx ↦ ?_
  have hval : star x ⬝ᵥ (witnessCovFinTwo.mulVec x) =
      x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp only [star_trivial, dotProduct, _root_.Matrix.mulVec, witnessCovFinTwo, Fin.sum_univ_two,
      _root_.Matrix.of_apply]
    norm_num
    ring
  rw [hval]
  by_contra hle
  push Not at hle
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  exact hx (funext fun i ↦ by fin_cases i <;> assumption)

private lemma inv_witnessCovFinTwo :
    witnessCovFinTwo⁻¹ =
      (3⁻¹ : ℝ) • _root_.Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else -1 := by
  refine _root_.Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessCovFinTwo, _root_.Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Concrete nontrivial positive, strict-suboptimality, and sharpness witnesses on
`EuclideanSpace ℝ (Fin 2)`. -/
private theorem exists_nontrivial_gaussianProjectedKL_witnesses :
    ∃ (R : Matrix (Fin 2) (Fin 2) ℝ) (μ₁ μ₂ : EuclideanSpace ℝ (Fin 2))
      (u : EuclideanSpace ℝ (Fin 2)),
      R.PosDef ∧ R 0 1 ≠ 0 ∧ ‖u‖ = 1 ∧
      (gaussianProjectedKL μ₁ μ₂ R R (EuclideanSpace.single 1 1)).toReal = 0 ∧
      0 < (gaussianProjectedKL μ₁ μ₂ R R (EuclideanSpace.single 0 1)).toReal ∧
      (gaussianProjectedKL μ₁ μ₂ R R (EuclideanSpace.single 0 1)).toReal <
        (gaussianProjectedKL μ₁ μ₂ R R u).toReal ∧
      (gaussianProjectedKL μ₁ μ₂ R R u).toReal =
        (klDiv (multivariateGaussian μ₁ R) (multivariateGaussian μ₂ R)).toReal ∧
      (gaussianProjectedKL 0 0 (_root_.Matrix.diagonal ![4, 1]) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (EuclideanSpace.single 0 1)).toReal = 2⁻¹ * (3 - Real.log 4) := by
  let R := witnessCovFinTwo
  have hR : R.PosDef := posDef_witnessCovFinTwo
  let μ₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 3
  let μ₂ : EuclideanSpace ℝ (Fin 2) := 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let w := R⁻¹.toEuclideanLin (μ₁ - μ₂)
  have hμ : μ₁ ≠ μ₂ := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [μ₁, μ₂] at h0
  have hΔ : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hμ
  have hw_ne : w ≠ 0 := by
    intro h0
    have hpos := PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos hR.inv hΔ
    rw [show R⁻¹.toEuclideanLin (μ₁ - μ₂) = w from rfl, h0, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  have hnorm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
  let u : EuclideanSpace ℝ (Fin 2) := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ hnorm_ne]
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [e₀] at h0
  have he₁_ne : e₁ ≠ 0 := by
    intro h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
    simp [e₁] at h1
  have he₀_val : (gaussianProjectedKL μ₁ μ₂ R R e₀).toReal = 9 / 4 := by
    rw [toReal_gaussianProjectedKL_same_cov μ₁ μ₂ hR he₀_ne]
    have hinner1 : ⟪e₀, μ₁ - μ₂⟫ = 3 := by
      simp [e₀, μ₁, μ₂, PiLp.inner_apply]
    have hinner2 : ⟪e₀, R.toEuclideanLin e₀⟫ = 2 := by
      simp [e₀, R, witnessCovFinTwo, PiLp.inner_apply, _root_.Matrix.toLpLin_apply]
    rw [hinner1, hinner2]
    norm_num
  have he₁_val : (gaussianProjectedKL μ₁ μ₂ R R e₁).toReal = 0 := by
    rw [toReal_gaussianProjectedKL_same_cov μ₁ μ₂ hR he₁_ne]
    have hinner1 : ⟪e₁, μ₁ - μ₂⟫ = 0 := by
      simp [e₁, μ₁, μ₂, PiLp.inner_apply]
    rw [hinner1]
    norm_num
  have hfull_val : (klDiv (multivariateGaussian μ₁ R) (multivariateGaussian μ₂ R)).toReal = 3 := by
    rw [toReal_klDiv_multivariateGaussian_same_cov μ₁ μ₂ hR]
    have hinner : ⟪μ₂ - μ₁, R⁻¹.toEuclideanLin (μ₂ - μ₁)⟫ = 6 := by
      have hinv : R⁻¹ =
          (3⁻¹ : ℝ) • _root_.Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else -1 :=
        inv_witnessCovFinTwo
      simp [R, hinv, μ₁, μ₂, PiLp.inner_apply, _root_.Matrix.toLpLin_apply, _root_.Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
      norm_num
    rw [hinner]
    norm_num
  have hu_eq_full : (gaussianProjectedKL μ₁ μ₂ R R u).toReal =
      (klDiv (multivariateGaussian μ₁ R) (multivariateGaussian μ₂ R)).toReal := by
    have h1 := (toReal_gaussianProjectedKL_same_cov_eq_iff hμ hR u).mpr
      ⟨‖w‖⁻¹, inv_ne_zero hnorm_ne, rfl⟩
    rw [h1, toReal_klDiv_multivariateGaussian_same_cov μ₁ μ₂ hR]
    have hneg : μ₂ - μ₁ = -(μ₁ - μ₂) := by abel
    rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hhet : (gaussianProjectedKL 0 0 (_root_.Matrix.diagonal ![4, 1])
      (1 : Matrix (Fin 2) (Fin 2) ℝ) e₀).toReal = 2⁻¹ * (3 - Real.log 4) := by
    have hpd4 : (_root_.Matrix.diagonal ![(4 : ℝ), 1]).PosDef :=
      _root_.Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    rw [toReal_gaussianProjectedKL 0 0 hpd4 _root_.Matrix.PosDef.one he₀_ne]
    have hq1 : ⟪e₀, (_root_.Matrix.diagonal ![(4 : ℝ), 1]).toEuclideanLin e₀⟫ = 4 := by
      simp [e₀, PiLp.inner_apply, _root_.Matrix.toLpLin_apply]
    have hq2 : ⟪e₀, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin e₀⟫ = 1 := by
      simp [e₀]
    rw [hq1, hq2, sub_self, inner_zero_right, zero_pow two_ne_zero, zero_div, div_one, one_div,
      add_zero, Real.log_inv]
    ring
  refine ⟨R, μ₁, μ₂, u, hR, ?_, hu_norm, he₁_val, ?_, ?_, hu_eq_full, hhet⟩
  · simp [R, witnessCovFinTwo]
  · linarith
  · rw [he₀_val, hu_eq_full, hfull_val]
    norm_num

end Witnesses

end PaperLib.InformationTheory
