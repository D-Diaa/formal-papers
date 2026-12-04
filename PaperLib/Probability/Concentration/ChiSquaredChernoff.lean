/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Scaled Chi-Squared Chernoff Concentration for Multivariate Gaussian Squared Norms

This module develops the scaled chi-squared Bregman rate function
$\psi(\zeta) = \zeta - \log \zeta - 1$ and establishes exact moment-generating and
cumulant-generating formulas, covariance-whitening pushforwards, Cramér–Chernoff upper-tail
inequalities, and asymptotic exponential decay limits along diverging dimension sequences for
squared Euclidean norms of centered isotropic and whitened multivariate Gaussian vectors, all under
standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.chiSquaredRate`: the scaled chi-squared Bregman rate function
  `ζ - Real.log ζ - 1`.

## Main results

- **Scaled chi-squared Bregman rate** (`PaperLib.ProbabilityTheory`):
  `chiSquaredRate_def`, `chiSquaredRate_one`, `chiSquaredRate_nonneg`,
  `chiSquaredRate_pos`, `chiSquaredRate_eq_zero_iff`, `continuousAt_chiSquaredRate`.
- **Isotropic Gaussian squared-norm MGF, CGF, and covariance whitening**
  (`PaperLib.Matrix`, `PaperLib.ProbabilityTheory`):
  `integrable_exp_mul_norm_sq_multivariateGaussian_smul_one`,
  `mgf_norm_sq_multivariateGaussian_smul_one`,
  `cgf_norm_sq_multivariateGaussian_smul_one`,
  `mgf_norm_sq_multivariateGaussian_smul_one_eq_exp`,
  `PaperLib.Matrix.mul_mul_transpose_eq_one`,
  `map_toEuclideanLin_multivariateGaussian_smul_one`,
  `HasLaw.toEuclideanLin_multivariateGaussian_smul_one`,
  `HasLaw.toEuclideanLin_multivariateGaussian_smul_one_of_posDef`.
- **Cramér–Chernoff upper-tail bounds and asymptotic exponential decay**
  (`PaperLib.ProbabilityTheory`):
  `measureReal_norm_sq_ge_multivariateGaussian_smul_one_le`,
  `HasLaw.measureReal_norm_sq_toEuclideanLin_ge_le_of_posSemidef`,
  `HasLaw.measureReal_norm_sq_toEuclideanLin_ge_le`,
  `tendsto_pow_mul_exp_neg_mul_atTop_nhds_zero`,
  `tendsto_pow_mul_measureReal_norm_sq_ge_multivariateGaussian_smul_one_zero`,
  `tendsto_measureReal_norm_sq_ge_multivariateGaussian_smul_one_zero`.

## References

* B. Laurent and P. Massart, *Adaptive estimation of a quadratic functional by model selection*,
  Ann. Statist. 28 (2000), no. 5, 1302–1338, `doi:10.1214/aos/1015957395`.
* S. Dasgupta and A. Gupta, *An elementary proof of a theorem of Johnson and Lindenstrauss*,
  Random Structures & Algorithms 22 (2003), no. 1, 60–65, `doi:10.1002/rsa.10073`.
* R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data Science*,
  Cambridge University Press, 2018, `doi:10.1017/9781108231596`.
* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*,
  Cambridge University Press, 2019, `doi:10.1017/9781108627771`.

## Tags

chi-squared distribution, Chernoff bound, Bregman rate, multivariate Gaussian, whitening
-/

public section

noncomputable section

namespace PaperLib

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Topology

/-! ### 1. Matrix Inverse Congruence Helper -/

namespace Matrix

/-- If `S : Matrix ι ι α` has unit determinant and `Qᵀ * Q = S⁻¹`, then `Q` whitens `S`, i.e.,
`Q * S * Qᵀ = 1`. -/
theorem mul_mul_transpose_eq_one {α ι : Type*} [CommRing α] [Fintype ι] [DecidableEq ι]
    {S Q : Matrix ι ι α} (hS : IsUnit S.det) (hQ : Qᵀ * Q = S⁻¹) :
    Q * S * Qᵀ = 1 := by
  have hleft : Qᵀ * (Q * S) = 1 := by
    rw [← Matrix.mul_assoc, hQ, Matrix.nonsing_inv_mul _ hS]
  have hinv : (Q * S)⁻¹ = Qᵀ := Matrix.inv_eq_left_inv hleft
  have hdet_mul : Qᵀ.det * (Q * S).det = 1 := by
    rw [← Matrix.det_mul, hleft, Matrix.det_one]
  have hdet_QS : IsUnit (Q * S).det :=
    ⟨⟨(Q * S).det, Qᵀ.det, (mul_comm _ _).trans hdet_mul, hdet_mul⟩, rfl⟩
  simpa only [Matrix.mul_assoc, ← hinv] using Matrix.mul_nonsing_inv (Q * S) hdet_QS

end Matrix

namespace ProbabilityTheory

/-! ### 2. Scaled Chi-Squared Bregman Rate Function -/

/-- The scaled chi-squared Bregman rate function $\psi(\zeta) = \zeta - \log \zeta - 1$ governing
Cramér–Chernoff upper-tail concentration of chi-squared and isotropic Gaussian squared-norm laws. -/
def chiSquaredRate (ζ : ℝ) : ℝ :=
  ζ - Real.log ζ - 1

/-- Explicit formula for `PaperLib.ProbabilityTheory.chiSquaredRate`. -/
theorem chiSquaredRate_def (ζ : ℝ) : chiSquaredRate ζ = ζ - Real.log ζ - 1 := by
  rfl

/-- `PaperLib.ProbabilityTheory.chiSquaredRate` vanishes at `1`. -/
@[simp, grind =]
theorem chiSquaredRate_one : chiSquaredRate 1 = 0 := by
  simp [chiSquaredRate]

/-- `PaperLib.ProbabilityTheory.chiSquaredRate` is nonnegative on `(0, ∞)`. -/
theorem chiSquaredRate_nonneg {ζ : ℝ} (hζ : 0 < ζ) : 0 ≤ chiSquaredRate ζ := by
  rw [chiSquaredRate_def]
  linarith [Real.log_le_sub_one_of_pos hζ]

/-- `PaperLib.ProbabilityTheory.chiSquaredRate` is strictly positive for every `ζ > 0` with
`ζ ≠ 1`. -/
theorem chiSquaredRate_pos {ζ : ℝ} (hζ : 0 < ζ) (hne : ζ ≠ 1) : 0 < chiSquaredRate ζ := by
  rw [chiSquaredRate_def]
  linarith [Real.log_lt_sub_one_of_pos hζ hne]

/-- On `(0, ∞)`, `PaperLib.ProbabilityTheory.chiSquaredRate` vanishes if and only if `ζ = 1`. -/
theorem chiSquaredRate_eq_zero_iff {ζ : ℝ} (hζ : 0 < ζ) :
    chiSquaredRate ζ = 0 ↔ ζ = 1 :=
  ⟨fun h ↦ by_contra fun hne ↦ (chiSquaredRate_pos hζ hne).ne' h, fun h ↦ by simp [h]⟩

/-- `PaperLib.ProbabilityTheory.chiSquaredRate` is continuous at every nonzero real argument. -/
theorem continuousAt_chiSquaredRate {ζ : ℝ} (hζ : ζ ≠ 0) :
    ContinuousAt chiSquaredRate ζ := by
  unfold chiSquaredRate
  exact (continuousAt_id.sub (Real.continuousAt_log hζ)).sub continuousAt_const

/-! ### 3. Isotropic Gaussian Squared-Norm MGF, CGF, and Covariance Whitening -/

section IsotropicMGF

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_sq_eq_inner_one_toEuclideanLin (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ⟪x, (1 : Matrix ι ι ℝ).toEuclideanLin x⟫ := by
  simp

private lemma pencil_sqrt_smul_one_eq {σSq α : ℝ} (hσ : 0 ≤ σSq) :
    (1 : Matrix ι ι ℝ) - (2 * α) •
        (CFC.sqrt (σSq • (1 : Matrix ι ι ℝ)) * (1 : Matrix ι ι ℝ) *
          CFC.sqrt (σSq • (1 : Matrix ι ι ℝ))) =
      (1 - 2 * α * σSq) • (1 : Matrix ι ι ℝ) := by
  have hS : (σSq • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hσ
  rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self _ hS.nonneg, smul_smul, sub_smul, one_smul]

private lemma posDef_pencil_sqrt_smul_one {σSq α : ℝ} (hσ : 0 ≤ σSq) (hα : 2 * α * σSq < 1) :
    ((1 : Matrix ι ι ℝ) - (2 * α) •
      (CFC.sqrt (σSq • (1 : Matrix ι ι ℝ)) * (1 : Matrix ι ι ℝ) *
        CFC.sqrt (σSq • (1 : Matrix ι ι ℝ)))).PosDef := by
  rw [pencil_sqrt_smul_one_eq hσ]
  exact Matrix.PosDef.one.smul (by linarith)

/-- For `0 ≤ σSq` and `2 * α * σSq < 1`, `x ↦ exp (α * ‖x‖ ^ 2)` is integrable under the isotropic
centered Gaussian measure `multivariateGaussian 0 (σSq • 1)` on `EuclideanSpace ℝ ι` (including the
degenerate `σSq = 0` Dirac case). -/
theorem integrable_exp_mul_norm_sq_multivariateGaussian_smul_one
    {σSq α : ℝ} (hσ : 0 ≤ σSq) (hα : 2 * α * σSq < 1) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (α * ‖x‖ ^ 2))
      (multivariateGaussian 0 (σSq • (1 : Matrix ι ι ℝ))) := by
  simp_rw [norm_sq_eq_inner_one_toEuclideanLin]
  exact (mem_integrableExpSet_inner_toEuclideanLin_multivariateGaussian_iff
    (σSq • (1 : Matrix ι ι ℝ)) Matrix.isHermitian_one α).mpr
    (posDef_pencil_sqrt_smul_one hσ hα)

/-- **Moment-generating function of the squared Euclidean norm under an isotropic Gaussian**:
for `0 ≤ σSq` and `2 * α * σSq < 1` (including `σSq = 0`),
`mgf (fun x ↦ ‖x‖ ^ 2) (multivariateGaussian 0 (σSq • 1)) α = (1 - 2 * α * σSq) ^ (-card ι / 2)`. -/
theorem mgf_norm_sq_multivariateGaussian_smul_one
    {σSq α : ℝ} (hσ : 0 ≤ σSq) (hα : 2 * α * σSq < 1) :
    mgf (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2)
        (multivariateGaussian 0 (σSq • (1 : Matrix ι ι ℝ))) α =
      (1 - 2 * α * σSq) ^ (-(Fintype.card ι : ℝ) / 2) := by
  have hS : (σSq • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hσ
  have hb : 0 < 1 - 2 * α * σSq := by linarith
  simp_rw [norm_sq_eq_inner_one_toEuclideanLin]
  rw [mgf_inner_toEuclideanLin_multivariateGaussian hS Matrix.isHermitian_one
      (posDef_pencil_sqrt_smul_one hσ hα)]
  have hpencil : (1 : Matrix ι ι ℝ) - (2 * α) • ((1 : Matrix ι ι ℝ) * (σSq • (1 : Matrix ι ι ℝ))) =
      (1 - 2 * α * σSq) • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.one_mul, smul_smul, sub_smul, one_smul]
  rw [hpencil, Matrix.det_smul, Matrix.det_one, mul_one, ← Real.rpow_natCast,
    ← Real.rpow_mul hb.le]
  congr 1
  ring

/-- **Cumulant-generating function of the squared Euclidean norm under an isotropic Gaussian**:
for `0 ≤ σSq` and `2 * α * σSq < 1` (including `σSq = 0`),
`cgf (fun x ↦ ‖x‖ ^ 2) (multivariateGaussian 0 (σSq • 1)) α =
  -(card ι / 2) * log (1 - 2 * α * σSq)`. -/
theorem cgf_norm_sq_multivariateGaussian_smul_one
    {σSq α : ℝ} (hσ : 0 ≤ σSq) (hα : 2 * α * σSq < 1) :
    cgf (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2)
        (multivariateGaussian 0 (σSq • (1 : Matrix ι ι ℝ))) α =
      -(Fintype.card ι : ℝ) / 2 * Real.log (1 - 2 * α * σSq) := by
  have hb : 0 < 1 - 2 * α * σSq := by linarith
  rw [cgf, mgf_norm_sq_multivariateGaussian_smul_one hσ hα, Real.log_rpow hb]

/-- Exponential (`exp (cgf)`) representation of the squared-norm moment-generating function under
`multivariateGaussian 0 (σSq • 1)` for `0 ≤ σSq` and `2 * α * σSq < 1`. -/
theorem mgf_norm_sq_multivariateGaussian_smul_one_eq_exp
    {σSq α : ℝ} (hσ : 0 ≤ σSq) (hα : 2 * α * σSq < 1) :
    mgf (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2)
        (multivariateGaussian 0 (σSq • (1 : Matrix ι ι ℝ))) α =
      Real.exp (-(Fintype.card ι : ℝ) / 2 * Real.log (1 - 2 * α * σSq)) := by
  rw [← cgf_norm_sq_multivariateGaussian_smul_one hσ hα,
    exp_cgf (integrable_exp_mul_norm_sq_multivariateGaussian_smul_one hσ hα)]

end IsotropicMGF

section Whitening

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι] [DecidableEq ι]

/-- Pushing `multivariateGaussian 0 (σSq • S)` forward along `Q.toEuclideanLin` yields the
isotropic law `multivariateGaussian 0 (σSq • 1)` whenever `0 ≤ σSq`, `S.PosSemidef`, and
`Q * S * Qᵀ = 1`. -/
theorem map_toEuclideanLin_multivariateGaussian_smul_one
    {S Q : Matrix ι ι ℝ} {σSq : ℝ} (hσ : 0 ≤ σSq) (hS : S.PosSemidef) (hQ : Q * S * Qᵀ = 1) :
    (multivariateGaussian 0 (σSq • S)).map Q.toEuclideanLin =
      multivariateGaussian 0 (σSq • (1 : Matrix ι ι ℝ)) := by
  have h := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι) (hS.smul hσ) Q 0
  have hcov : Q * (σSq • S) * Qᵀ = σSq • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hQ]
  simpa only [add_zero, map_zero, hcov] using h

/-- **Covariance whitening pushforward (positive-semidefinite form)**: if `X` has law
`multivariateGaussian 0 (σSq • S)` under `μ` with `0 ≤ σSq`, `S.PosSemidef`, and
`Q * S * Qᵀ = 1`, then `ω ↦ Q.toEuclideanLin (X ω)` has law `multivariateGaussian 0 (σSq • 1)`. -/
theorem HasLaw.toEuclideanLin_multivariateGaussian_smul_one
    {X : Ω → EuclideanSpace ℝ ι} {S Q : Matrix ι ι ℝ} {σSq : ℝ}
    (hX : HasLaw X (multivariateGaussian 0 (σSq • S)) μ)
    (hσ : 0 ≤ σSq) (hS : S.PosSemidef) (hQ : Q * S * Qᵀ = 1) :
    HasLaw (fun ω ↦ Q.toEuclideanLin (X ω))
      (multivariateGaussian 0 (σSq • (1 : Matrix ι ι ℝ))) μ := by
  have hfun : (Q.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
      ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) Q) :=
    funext fun x ↦ (Matrix.toEuclideanCLM_apply Q x).symm
  have hmeas : Measurable (Q.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) := by
    rw [hfun]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) Q).continuous.measurable
  exact (HasLaw.mk hmeas.aemeasurable
    (map_toEuclideanLin_multivariateGaussian_smul_one hσ hS hQ)).fun_comp hX

/-- **Covariance whitening pushforward (positive-definite inverse form)**: if `X` has law
`multivariateGaussian 0 (σSq • S)` under `μ` with `0 ≤ σSq`, `S.PosDef`, and `Qᵀ * Q = S⁻¹`, then
`ω ↦ Q.toEuclideanLin (X ω)` has law `multivariateGaussian 0 (σSq • 1)`. -/
theorem HasLaw.toEuclideanLin_multivariateGaussian_smul_one_of_posDef
    {X : Ω → EuclideanSpace ℝ ι} {S Q : Matrix ι ι ℝ} {σSq : ℝ}
    (hX : HasLaw X (multivariateGaussian 0 (σSq • S)) μ)
    (hσ : 0 ≤ σSq) (hS : S.PosDef) (hQ : Qᵀ * Q = S⁻¹) :
    HasLaw (fun ω ↦ Q.toEuclideanLin (X ω))
      (multivariateGaussian 0 (σSq • (1 : Matrix ι ι ℝ))) μ :=
  HasLaw.toEuclideanLin_multivariateGaussian_smul_one hX hσ hS.posSemidef
    (PaperLib.Matrix.mul_mul_transpose_eq_one (isUnit_iff_ne_zero.mpr hS.det_pos.ne') hQ)

end Whitening

/-! ### 4. Scaled Chi-Squared Chernoff Upper-Tail Inequality and Asymptotic Decay -/

section ChernoffUpperTail

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]

/-- **Scaled chi-squared Cramér–Chernoff upper-tail inequality**: for `0 < σSq < c`, under the
centered isotropic Gaussian law `multivariateGaussian 0 (σSq • 1)` on `EuclideanSpace ℝ ι`,
`ℙ(‖x‖² ≥ card ι · c) ≤ exp (-(card ι / 2) · chiSquaredRate (c / σSq))`. -/
theorem measureReal_norm_sq_ge_multivariateGaussian_smul_one_le
    {σSq c : ℝ} (hσ : 0 < σSq) (hc : σSq < c) :
    (multivariateGaussian 0 (σSq • (1 : Matrix ι ι ℝ))).real
        {x : EuclideanSpace ℝ ι | (Fintype.card ι : ℝ) * c ≤ ‖x‖ ^ 2} ≤
      Real.exp (-(Fintype.card ι : ℝ) / 2 * chiSquaredRate (c / σSq)) := by
  have hc_pos : 0 < c := hσ.trans hc
  set α : ℝ := (c - σSq) / (2 * c * σSq)
  have hα_nonneg : 0 ≤ α := div_nonneg (sub_nonneg.mpr hc.le) (by positivity)
  have h1sub : 1 - 2 * α * σSq = (c / σSq)⁻¹ := by
    dsimp only [α]
    field_simp
    ring
  have hα_dom : 2 * α * σSq < 1 := by
    have hpos_inv : 0 < (c / σSq)⁻¹ := inv_pos.mpr (div_pos hc_pos hσ)
    linarith
  have hαc : α * c = (c / σSq - 1) / 2 := by
    dsimp only [α]
    field_simp
  calc
    (multivariateGaussian 0 (σSq • (1 : Matrix ι ι ℝ))).real
        {x : EuclideanSpace ℝ ι | (Fintype.card ι : ℝ) * c ≤ ‖x‖ ^ 2}
      ≤ Real.exp (-α * ((Fintype.card ι : ℝ) * c)) *
          mgf (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2)
            (multivariateGaussian 0 (σSq • (1 : Matrix ι ι ℝ))) α :=
        measure_ge_le_exp_mul_mgf ((Fintype.card ι : ℝ) * c) hα_nonneg
          (integrable_exp_mul_norm_sq_multivariateGaussian_smul_one hσ.le hα_dom)
    _ = Real.exp (-α * ((Fintype.card ι : ℝ) * c) +
          (-(Fintype.card ι : ℝ) / 2 * Real.log (1 - 2 * α * σSq))) := by
        rw [mgf_norm_sq_multivariateGaussian_smul_one_eq_exp hσ.le hα_dom, ← Real.exp_add]
    _ = Real.exp (-(Fintype.card ι : ℝ) / 2 * chiSquaredRate (c / σSq)) := by
        congr 1
        have hmul : -α * ((Fintype.card ι : ℝ) * c) = -(Fintype.card ι : ℝ) * (α * c) := by ring
        rw [hmul, hαc, h1sub, Real.log_inv, chiSquaredRate_def]
        ring

/-- **Whitened Gaussian squared-norm Chernoff upper-tail bound (positive-semidefinite form)**:
if `HasLaw X (multivariateGaussian 0 (σSq • S)) P`, `S.PosSemidef`, `Q * S * Qᵀ = 1`, and
`0 < σSq < c`, then
`P.real {ω | card ι · c ≤ ‖Q (X ω)‖²} ≤ exp (-(card ι / 2) · chiSquaredRate (c / σSq))`. -/
theorem HasLaw.measureReal_norm_sq_toEuclideanLin_ge_le_of_posSemidef
    {X : Ω → EuclideanSpace ℝ ι} {S Q : Matrix ι ι ℝ} {σSq c : ℝ}
    (hX : HasLaw X (multivariateGaussian 0 (σSq • S)) P)
    (hS : S.PosSemidef) (hQ : Q * S * Qᵀ = 1) (hσ : 0 < σSq) (hc : σSq < c) :
    P.real {ω | (Fintype.card ι : ℝ) * c ≤ ‖Q.toEuclideanLin (X ω)‖ ^ 2} ≤
      Real.exp (-(Fintype.card ι : ℝ) / 2 * chiSquaredRate (c / σSq)) := by
  have hY := HasLaw.toEuclideanLin_multivariateGaussian_smul_one hX hσ.le hS hQ
  have hmeas_set : MeasurableSet
      {y : EuclideanSpace ℝ ι | (Fintype.card ι : ℝ) * c ≤ ‖y‖ ^ 2} :=
    (isClosed_le continuous_const (continuous_norm.pow 2)).measurableSet
  have heq : P.real {ω | (Fintype.card ι : ℝ) * c ≤ ‖Q.toEuclideanLin (X ω)‖ ^ 2} =
      (multivariateGaussian 0 (σSq • (1 : Matrix ι ι ℝ))).real
        {y : EuclideanSpace ℝ ι | (Fintype.card ι : ℝ) * c ≤ ‖y‖ ^ 2} := by
    rw [← hY.map_eq]
    simp only [measureReal_def]
    rw [Measure.map_apply_of_aemeasurable hY.aemeasurable hmeas_set]
    rfl
  rw [heq]
  exact measureReal_norm_sq_ge_multivariateGaussian_smul_one_le hσ hc

/-- **Whitened Gaussian squared-norm Chernoff upper-tail bound (positive-definite inverse form)**:
if `S.PosDef`, `Qᵀ * Q = S⁻¹`, `0 < σSq < c`, and `HasLaw X (multivariateGaussian 0 (σSq • S)) P`,
then `P.real {ω | card ι · c ≤ ‖Q (X ω)‖²} ≤ exp (-(card ι / 2) · chiSquaredRate (c / σSq))`. -/
theorem HasLaw.measureReal_norm_sq_toEuclideanLin_ge_le
    {X : Ω → EuclideanSpace ℝ ι} {S Q : Matrix ι ι ℝ} {σSq c : ℝ}
    (hX : HasLaw X (multivariateGaussian 0 (σSq • S)) P)
    (hS : S.PosDef) (hQ : Qᵀ * Q = S⁻¹) (hσ : 0 < σSq) (hc : σSq < c) :
    P.real {ω | (Fintype.card ι : ℝ) * c ≤ ‖Q.toEuclideanLin (X ω)‖ ^ 2} ≤
      Real.exp (-(Fintype.card ι : ℝ) / 2 * chiSquaredRate (c / σSq)) :=
  HasLaw.measureReal_norm_sq_toEuclideanLin_ge_le_of_posSemidef hX hS.posSemidef
    (PaperLib.Matrix.mul_mul_transpose_eq_one (isUnit_iff_ne_zero.mpr hS.det_pos.ne') hQ) hσ hc

end ChernoffUpperTail

section AsymptoticDecay

/-- **Subexponential-times-exponential asymptotic decay**: if `a n → 1`, `d n → ∞`, `0 < δ`, and
`δ ≤ b n` eventually along `atTop`, then `(a n) ^ (d n) * exp (-(d n : ℝ) / 2 * b n) → 0`
as `n → ∞`. -/
theorem tendsto_pow_mul_exp_neg_mul_atTop_nhds_zero
    {a b : ℕ → ℝ} {d : ℕ → ℕ} {δ : ℝ}
    (ha : Tendsto a atTop (nhds 1)) (hd : Tendsto d atTop atTop) (hδ : 0 < δ)
    (hb : ∀ᶠ n in atTop, δ ≤ b n) :
    Tendsto (fun n : ℕ ↦ (a n) ^ (d n) * Real.exp (-(d n : ℝ) / 2 * b n))
      atTop (nhds 0) := by
  have h1lt : (1 : ℝ) < Real.exp (δ / 4) := Real.one_lt_exp_iff.mpr (by positivity)
  have ha_ev : ∀ᶠ n in atTop, 0 < a n ∧ a n < Real.exp (δ / 4) :=
    ha.eventually (Ioo_mem_nhds zero_lt_one h1lt)
  have hq_lt : Real.exp (-(δ / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Tendsto (fun n : ℕ ↦ (Real.exp (-(δ / 4))) ^ (d n)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hq_lt).comp hd
  refine squeeze_zero' ?_ ?_ hgeom
  · filter_upwards [ha_ev] with n hn
    exact mul_nonneg (pow_nonneg hn.1.le _) (Real.exp_pos _).le
  · filter_upwards [ha_ev, hb] with n hn hbn
    have hpow : (a n) ^ (d n) ≤ Real.exp ((d n : ℝ) * (δ / 4)) := by
      calc
        (a n) ^ (d n) ≤ (Real.exp (δ / 4)) ^ (d n) :=
          pow_le_pow_left₀ hn.1.le hn.2.le (d n)
        _ = Real.exp ((d n : ℝ) * (δ / 4)) := (Real.exp_nat_mul (δ / 4) (d n)).symm
    have hd_nonneg : 0 ≤ (d n : ℝ) := Nat.cast_nonneg (d n)
    have hexp_b : Real.exp (-(d n : ℝ) / 2 * b n) ≤
        Real.exp (-(d n : ℝ) / 2 * δ) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      (a n) ^ (d n) * Real.exp (-(d n : ℝ) / 2 * b n)
        ≤ Real.exp ((d n : ℝ) * (δ / 4)) * Real.exp (-(d n : ℝ) / 2 * δ) :=
          mul_le_mul hpow hexp_b (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-(d n : ℝ) * (δ / 4)) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ = (Real.exp (-(δ / 4))) ^ (d n) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring

/-- **Asymptotic Gaussian upper-tail exponential decay with subexponential prefactor**: if
`a n → 1`, `d n → ∞`, `σSq n → σ₀` with `0 < σ₀`, and `σ₀ < c`, then on
`EuclideanSpace ℝ (Fin (d n))`,
`(a n) ^ (d n) * ℙ_{N(0, σSq n · I)}(‖x‖² ≥ d n · c) → 0` as `n → ∞`. -/
theorem tendsto_pow_mul_measureReal_norm_sq_ge_multivariateGaussian_smul_one_zero
    {a σSq : ℕ → ℝ} {d : ℕ → ℕ} {σ₀ c : ℝ}
    (ha : Tendsto a atTop (nhds 1)) (hd : Tendsto d atTop atTop)
    (hσ₀ : 0 < σ₀) (hσ : Tendsto σSq atTop (nhds σ₀)) (hc : σ₀ < c) :
    Tendsto (fun n : ℕ ↦ (a n) ^ (d n) *
        (multivariateGaussian 0
          (σSq n • (1 : Matrix (Fin (d n)) (Fin (d n)) ℝ))).real
          {x : EuclideanSpace ℝ (Fin (d n)) | (d n : ℝ) * c ≤ ‖x‖ ^ 2})
      atTop (nhds 0) := by
  have hc_pos : 0 < c := hσ₀.trans hc
  have hdiv_pos : 0 < c / σ₀ := div_pos hc_pos hσ₀
  have hdiv_ne : c / σ₀ ≠ 1 := (one_lt_div hσ₀ |>.mpr hc).ne'
  have hrate_pos : 0 < chiSquaredRate (c / σ₀) := chiSquaredRate_pos hdiv_pos hdiv_ne
  set δ : ℝ := chiSquaredRate (c / σ₀) / 2
  have hδ : 0 < δ := half_pos hrate_pos
  have hratio : Tendsto (fun n : ℕ ↦ c / σSq n) atTop (nhds (c / σ₀)) :=
    Filter.Tendsto.div tendsto_const_nhds hσ hσ₀.ne'
  have hrate_tendsto :
      Tendsto (fun n : ℕ ↦ chiSquaredRate (c / σSq n)) atTop
        (nhds (chiSquaredRate (c / σ₀))) :=
    (continuousAt_chiSquaredRate hdiv_pos.ne').tendsto.comp hratio
  have hb_ev : ∀ᶠ n in atTop, δ ≤ chiSquaredRate (c / σSq n) := by
    have hlt : δ < chiSquaredRate (c / σ₀) := half_lt_self hrate_pos
    exact (hrate_tendsto.eventually (Ioi_mem_nhds hlt)).mono fun _ hn ↦ hn.le
  have ha_ev : ∀ᶠ n in atTop, 0 < a n :=
    ha.eventually (Ioi_mem_nhds zero_lt_one)
  have hσ_ev : ∀ᶠ n in atTop, 0 < σSq n ∧ σSq n < c :=
    hσ.eventually (Ioo_mem_nhds hσ₀ hc)
  refine squeeze_zero' ?_ ?_
    (tendsto_pow_mul_exp_neg_mul_atTop_nhds_zero ha hd hδ hb_ev)
  · filter_upwards [ha_ev] with n hn
    exact mul_nonneg (pow_nonneg hn.le _) measureReal_nonneg
  · filter_upwards [ha_ev, hσ_ev] with n han hσn
    have htail := measureReal_norm_sq_ge_multivariateGaussian_smul_one_le
      (ι := Fin (d n)) hσn.1 hσn.2
    simp only [Fintype.card_fin] at htail
    exact mul_le_mul_of_nonneg_left htail (pow_nonneg han.le _)

/-- **Asymptotic Gaussian upper-tail exponential decay**: if `d n → ∞`, `σSq n → σ₀` with
`0 < σ₀`, and `σ₀ < c`, then on `EuclideanSpace ℝ (Fin (d n))`,
`ℙ_{N(0, σSq n · I)}(‖x‖² ≥ d n · c) → 0` as `n → ∞`. -/
theorem tendsto_measureReal_norm_sq_ge_multivariateGaussian_smul_one_zero
    {σSq : ℕ → ℝ} {d : ℕ → ℕ} {σ₀ c : ℝ}
    (hd : Tendsto d atTop atTop)
    (hσ₀ : 0 < σ₀) (hσ : Tendsto σSq atTop (nhds σ₀)) (hc : σ₀ < c) :
    Tendsto (fun n : ℕ ↦
        (multivariateGaussian 0
          (σSq n • (1 : Matrix (Fin (d n)) (Fin (d n)) ℝ))).real
          {x : EuclideanSpace ℝ (Fin (d n)) | (d n : ℝ) * c ≤ ‖x‖ ^ 2})
      atTop (nhds 0) := by
  simpa only [one_pow, one_mul] using
    tendsto_pow_mul_measureReal_norm_sq_ge_multivariateGaussian_smul_one_zero
      (tendsto_const_nhds (x := (1 : ℝ))) hd hσ₀ hσ hc

end AsymptoticDecay

end ProbabilityTheory

end PaperLib
