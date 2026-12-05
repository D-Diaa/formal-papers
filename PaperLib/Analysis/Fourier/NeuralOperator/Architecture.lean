module

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import PaperLib.Analysis.Fourier.NeuralOperator.SobolevOps
public import PaperLib.Analysis.Approximation.OperatorApproximation.TauberWiener
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Spectral Convolution Layers, GELU Activation, and Fourier Neural Operator Architecture

This module formalizes multi-layer Fourier neural operators on `UnitAddTorus (Fin d)` under
standard Lean axioms:
1. **Gaussian Error Linear Unit (`Real.gelu`)**: integral representation bridging
   `Real.standardNormalCDF` and `Real.gelu` from
   `PaperLib.Analysis.Approximation.ActivationLipschitz`
   (`Real.standardNormalCDF_eq_half_add_integral`, `Real.gelu_eq_integral`), $C^\infty$ smoothness,
   global Lipschitz continuity, non-polynomiality, and the Tauber–Wiener property
   (`Real.isTauberWiener_gelu`).
2. **Matrix-Valued Periodic Convolution (`UnitAddTorus.matrixTorusConv`,
   `UnitAddTorus.spectralConvCLM`)**: a.e. congruence, Cauchy–Schwarz $L^2$ bound, linearity, and
   real cosine/sine Fourier multiplier formulas.
3. **Architecture & Sobolev Realizations (`UnitAddTorus.FourierLayer`, `UnitAddTorus.FourierChain`,
   `UnitAddTorus.FourierNeuralOperator`, `UnitAddTorus.SobolevFNO`)**: pointwise evaluation, a.e.
   congruence, representative independence under `FirstWeightZero`, and $H^s \to H^{s'}$ operators.

## Main declarations

* `Real.standardNormalCDF_eq_half_add_integral`, `Real.gelu_eq_integral`, `Real.contDiff_gelu`,
  `Real.exists_lipschitzWith_gelu`, `Real.not_exists_polynomial_gelu`, `Real.isTauberWiener_gelu`.
* `UnitAddTorus.matrixTorusConv`, `UnitAddTorus.matrixTorusConv_add`,
  `UnitAddTorus.matrixTorusConv_smul`, `UnitAddTorus.torusCosCoeff_matrixTorusConv`,
  `UnitAddTorus.torusSinCoeff_matrixTorusConv`, `UnitAddTorus.spectralConvCLM`.
* `UnitAddTorus.FourierLayer`, `UnitAddTorus.FourierChain`, `UnitAddTorus.FourierNeuralOperator`,
  `UnitAddTorus.SobolevFNO`.
-/
public section
noncomputable section
open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff Convolution ENNReal InnerProductSpace NNReal Polynomial Real

/-! ### 1. Gaussian Error Linear Unit (`Real.gelu`) -/
namespace Real
private def gaussDensity (t : ℝ) : ℝ := Real.exp (-t ^ 2 / 2)

private theorem contDiff_gaussDensity : ContDiff ℝ ∞ gaussDensity :=
  Real.contDiff_exp.comp ((contDiff_id.pow 2).neg.div_const 2)

private theorem hasDerivAt_gaussIntegral (x : ℝ) : HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u,
    Real.exp (-t ^ 2 / 2)) (Real.exp (-x ^ 2 / 2)) x :=
  let hc : Continuous gaussDensity := contDiff_gaussDensity.continuous
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem contDiff_gaussIntegral : ContDiff ℝ ∞ (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, Real.exp (-t
    ^ 2 / 2)) := by
  rw [contDiff_infty]; intro k; cases k with
  | zero =>
      exact contDiff_zero.2
        (Differentiable.continuous fun x ↦ (hasDerivAt_gaussIntegral x).differentiableAt)
  | succ k =>
      rw [Nat.cast_add_one, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hasDerivAt_gaussIntegral x).differentiableAt, by simp, ?_⟩
      rw [show deriv (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, Real.exp (-t ^ 2 / 2)) = gaussDensity from
        funext fun x ↦ (hasDerivAt_gaussIntegral x).deriv]
      exact contDiff_gaussDensity.of_le (by simp)

/-- Integral representation of `Real.standardNormalCDF`:
`\Phi(x) = 1/2 + (1/\sqrt{2\pi}) \int_0^x e^{-t^2/2}\,dt`. -/
theorem standardNormalCDF_eq_half_add_integral (x : ℝ) :
    standardNormalCDF x =
      1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2) := by
  let g : ℝ → ℝ :=
    fun u ↦ 1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * ∫ t in (0 : ℝ)..u, Real.exp (-t ^ 2 / 2)
  have hderiv : ∀ u : ℝ, HasDerivAt (fun y ↦ standardNormalCDF y - g y) 0 u := fun u ↦ by
    have hg : HasDerivAt g ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-u ^ 2 / 2)) u :=
      ((hasDerivAt_gaussIntegral u).const_mul (1 / Real.sqrt (2 * Real.pi))).const_add (1 / 2 : ℝ)
    have hpdf : ProbabilityTheory.gaussianPDFReal 0 1 u =
        (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-u ^ 2 / 2) := by
      simp [ProbabilityTheory.gaussianPDFReal, one_div, neg_div]
    have hsub := (hasDerivAt_standardNormalCDF u).sub (hpdf ▸ hg)
    rwa [sub_self] at hsub
  have hdiff : Differentiable ℝ (fun y ↦ standardNormalCDF y - g y) :=
    fun u ↦ (hderiv u).differentiableAt
  have hconst := is_const_of_deriv_eq_zero hdiff (fun u ↦ (hderiv u).deriv) x 0
  have h0 : standardNormalCDF 0 - g 0 = 0 := by
    simp [g, standardNormalCDF_zero]
  dsimp only [g] at hconst
  linarith [hconst.trans h0]

/-- Integral representation of `Real.gelu`:
`\mathrm{GELU}(x) = x(1/2 + (1/\sqrt{2\pi}) \int_0^x e^{-t^2/2}\,dt)`. -/
theorem gelu_eq_integral (x : ℝ) :
    gelu x =
      x * (1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2)) := by
  rw [gelu_def, standardNormalCDF_eq_half_add_integral]

private theorem gelu_eq_integral_fn :
    gelu = fun x : ℝ ↦
      x * (1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2)) :=
  funext gelu_eq_integral

/-- `Real.gelu` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_gelu : ContDiff ℝ ∞ gelu := by
  rw [gelu_eq_integral_fn]
  exact contDiff_id.mul (contDiff_const.add (contDiff_const.mul contDiff_gaussIntegral))

private theorem hasDerivAt_gelu_integral (x : ℝ) : HasDerivAt gelu (1 / 2 + (1 / Real.sqrt (2 *
    Real.pi)) * (∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2)) + x * ((1 / Real.sqrt (2 * Real.pi)) *
    Real.exp (-x ^ 2 / 2))) x := by
  let g : ℝ → ℝ := fun u ↦
    1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * ∫ t in (0 : ℝ)..u, Real.exp (-t ^ 2 / 2)
  have hg : HasDerivAt g ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x ^ 2 / 2)) x :=
    ((hasDerivAt_gaussIntegral x).const_mul (1 / Real.sqrt (2 * Real.pi))).const_add (1 / 2 : ℝ)
  have hmul : HasDerivAt (fun u ↦ u * g u) (1 * g x + x * ((1 / Real.sqrt (2 * Real.pi)) *
      Real.exp (-x ^ 2 / 2))) x := (hasDerivAt_id' x).mul hg
  rw [gelu_eq_integral_fn]
  simpa only [one_mul, g] using hmul

private theorem deriv_gelu_eq (x : ℝ) :
    deriv gelu x =
      1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * (∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2)) +
        x * ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x ^ 2 / 2)) :=
  (hasDerivAt_gelu_integral x).deriv

private theorem hasDerivAt_deriv_gelu (x : ℝ) : HasDerivAt (deriv gelu) ((2 - x ^ 2) / Real.sqrt (2
    * Real.pi) * Real.exp (-x ^ 2 / 2)) x := by
  rw [show deriv gelu = fun u : ℝ ↦ 1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * (∫ t in (0 : ℝ)..u,
    Real.exp (-t ^ 2 / 2)) + u * ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-u ^ 2 / 2)) from
    funext deriv_gelu_eq]
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 / 2 +
        (1 / Real.sqrt (2 * Real.pi)) * ∫ t in (0 : ℝ)..u, Real.exp (-t ^ 2 / 2))
      ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x ^ 2 / 2)) x :=
    ((hasDerivAt_gaussIntegral x).const_mul (1 / Real.sqrt (2 * Real.pi))).const_add (1 / 2 : ℝ)
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (1 * x + x * 1) x := by
    rw [show (fun u : ℝ ↦ u ^ 2) = (fun u : ℝ ↦ u) * (fun u : ℝ ↦ u) from funext fun u ↦ sq u]
    exact (hasDerivAt_id' x).mul (hasDerivAt_id' x)
  have hquad : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2) (-((1 * x + x * 1) / 2)) x := by
    rw [show (fun u : ℝ ↦ -u ^ 2 / 2) = -(fun u : ℝ ↦ u ^ 2 / 2) from funext fun u ↦ neg_div _ _]
    exact (hsq.div_const 2).neg
  have hexp := HasDerivAt.exp hquad
  have h2 : HasDerivAt (fun u : ℝ ↦ u * ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-u ^ 2 / 2)))
      (1 * ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x ^ 2 / 2)) +
        x * ((1 / Real.sqrt (2 * Real.pi)) * (Real.exp (-x ^ 2 / 2) *
          (-((1 * x + x * 1) / 2))))) x :=
    (hasDerivAt_id' x).mul (hexp.const_mul (1 / Real.sqrt (2 * Real.pi)))
  have hsum : HasDerivAt (fun u : ℝ ↦ 1 / 2 +
      (1 / Real.sqrt (2 * Real.pi)) * (∫ t in (0 : ℝ)..u, Real.exp (-t ^ 2 / 2)) +
        u * ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-u ^ 2 / 2))) _ x := h1.add h2
  convert hsum using 1; ring

private theorem abs_gaussIntegral_le (x : ℝ) :
    |∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2)| ≤ Real.exp (1 / 2) := by
  have h_nonneg : ∀ y : ℝ, 0 ≤ y →
      |∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2 / 2)| ≤ Real.exp (1 / 2) := fun y hy ↦ by
    have hdom : ∀ t ∈ Set.Icc (0 : ℝ) y,
        Real.exp (-t ^ 2 / 2) ≤ Real.exp (1 / 2) * Real.exp (-t) := fun t _ ↦ by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t - 1)])
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) volume 0 y :=
      contDiff_gaussDensity.continuous.intervalIntegrable 0 y
    have hint_neg : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t)) volume 0 y :=
      (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 y
    have hnn := intervalIntegral.integral_nonneg (μ := volume) hy
      fun t _ ↦ (Real.exp_pos (-t ^ 2 / 2)).le
    have hle := intervalIntegral.integral_mono_on hy hint1 (hint_neg.const_mul (Real.exp (1 / 2)))
      hdom
    have hftc : ∫ t in (0 : ℝ)..y, Real.exp (-t) = 1 - Real.exp (-y) := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) y,
          HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-t)) t := fun t _ ↦ by
        have hneg_id : HasDerivAt (fun u : ℝ ↦ -u) (-1) t := by
          rw [show (fun u : ℝ ↦ -u) = -(fun u : ℝ ↦ u) from rfl]; exact (hasDerivAt_id' t).neg
        have hexp_neg := HasDerivAt.exp hneg_id
        rw [show (fun u : ℝ ↦ -Real.exp (-u)) = -(fun u : ℝ ↦ Real.exp (-u)) from rfl]
        convert hexp_neg.neg using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_neg]; simp; ring
    rw [abs_of_nonneg hnn]
    calc (∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2 / 2))
        ≤ Real.exp (1 / 2) * (1 - Real.exp (-y)) := by
          simpa [intervalIntegral.integral_const_mul, hftc] using hle
      _ ≤ Real.exp (1 / 2) := by nlinarith [Real.exp_pos (-y), Real.exp_pos (1 / 2)]
  rcases le_or_gt 0 x with hx | hx
  · exact h_nonneg x hx
  · have hneg := intervalIntegral.integral_comp_neg (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (a := 0)
      (b := -x)
    simp only [neg_zero, neg_neg, neg_sq] at hneg
    rw [intervalIntegral.integral_symm x 0, abs_neg, ← hneg]
    exact h_nonneg (-x) (by linarith)

/-- `Real.gelu` is globally Lipschitz continuous on `ℝ`. -/
theorem exists_lipschitzWith_gelu : ∃ K : ℝ≥0, LipschitzWith K gelu := by
  let C : ℝ := 1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * (Real.exp (1 / 2) + 1)
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨Real.toNNReal C,
    lipschitzWith_of_nnNorm_deriv_le (contDiff_gelu.differentiable (by simp)) fun x ↦ ?_⟩
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal C hC_nn, coe_nnNorm, Real.norm_eq_abs, deriv_gelu_eq]
  have hsqrt_pos : 0 < 1 / Real.sqrt (2 * Real.pi) := by positivity
  have hx_exp : |x| * Real.exp (-x ^ 2 / 2) ≤ 1 := by
    have h3 : |x| ≤ Real.exp (x ^ 2 / 2) := by
      nlinarith [sq_nonneg (|x| - 1), sq_abs x, Real.add_one_le_exp (x ^ 2 / 2)]
    calc
      |x| * Real.exp (-x ^ 2 / 2)
          ≤ Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show x ^ 2 / 2 + (-x ^ 2 / 2) = 0 by ring, Real.exp_zero]
  have htri1 := abs_add_le
    (1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2))
    (x * ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x ^ 2 / 2)))
  have htri2 := abs_add_le (1 / 2 : ℝ)
    ((1 / Real.sqrt (2 * Real.pi)) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2))
  have hterm1 : |(1 / Real.sqrt (2 * Real.pi)) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2)| ≤
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (1 / 2) := by
    rw [abs_mul, abs_of_pos hsqrt_pos]
    exact mul_le_mul_of_nonneg_left (abs_gaussIntegral_le x) hsqrt_pos.le
  have hterm2 : |x * ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x ^ 2 / 2))| ≤
      1 / Real.sqrt (2 * Real.pi) := by
    rw [abs_mul, abs_mul, abs_of_pos hsqrt_pos, abs_of_pos (Real.exp_pos _)]; nlinarith
  have habs_half : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  dsimp only [C]; linarith

private theorem hasDerivAt_poly_eval (p : ℝ[X]) (x : ℝ) : HasDerivAt (fun u : ℝ ↦ p.eval u)
    (p.derivative.eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [Polynomial.eval_add, Polynomial.derivative_add]; exact hp.add hq
  | monomial n a =>
      have hpow : ∀ k : ℕ, HasDerivAt (fun u : ℝ ↦ u ^ k) ((k : ℝ) * x ^ (k - 1)) x := fun k ↦ by
        induction k with
        | zero => simpa using hasDerivAt_const x (1 : ℝ)
        | succ k ih =>
            cases k with
            | zero => simpa using hasDerivAt_id' x
            | succ m =>
                rw [show (fun u : ℝ ↦ u ^ (m + 1 + 1)) = (fun u : ℝ ↦ u ^ (m + 1)) * (fun u : ℝ ↦
                  u) from funext fun u ↦ pow_succ u _]
                convert ih.mul (hasDerivAt_id' x) using 1
                simp [pow_succ]; ring
      simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
      convert (hpow n).const_mul a using 1; ring

/-- `Real.gelu` does not coincide on `ℝ` with any polynomial `p : ℝ[X]`. -/
theorem not_exists_polynomial_gelu : ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, gelu x = p.eval x := by
  rintro ⟨p, hp⟩
  let q : ℝ[X] := p.derivative.derivative
  have hderiv1 : deriv gelu = fun x : ℝ ↦ p.derivative.eval x := by
    ext x; rw [funext hp]; exact (hasDerivAt_poly_eval p x).deriv
  have hderiv2 : ∀ x : ℝ,
      q.eval x = (2 - x ^ 2) / Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2) := fun x ↦ by
    have h2 : deriv (deriv gelu) x = q.eval x := by
      rw [hderiv1]; exact (hasDerivAt_poly_eval p.derivative x).deriv
    exact h2.symm.trans (hasDerivAt_deriv_gelu x).deriv
  have hbdd : ∀ x : ℝ, |q.eval x| ≤ 2 / Real.sqrt (2 * Real.pi) := fun x ↦ by
    rw [hderiv2 x, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.2 Real.two_pi_pos), abs_of_pos
      (Real.exp_pos _)]
    have hnum : |2 - x ^ 2| * Real.exp (-x ^ 2 / 2) ≤ 2 := by
      have h1 : |2 - x ^ 2| ≤ 2 * Real.exp (x ^ 2 / 2) := by
        have htri := abs_sub (2 : ℝ) (x ^ 2)
        have habs : |(2 : ℝ)| = 2 := by norm_num
        linarith [abs_of_nonneg (sq_nonneg x), Real.add_one_le_exp (x ^ 2 / 2)]
      calc
        |2 - x ^ 2| * Real.exp (-x ^ 2 / 2)
            ≤ (2 * Real.exp (x ^ 2 / 2)) * Real.exp (-x ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 2 := by
            rw [mul_assoc, ← Real.exp_add, show x ^ 2 / 2 + (-x ^ 2 / 2) = 0 by ring,
              Real.exp_zero, mul_one]
    calc
      |2 - x ^ 2| / Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2)
          = (|2 - x ^ 2| * Real.exp (-x ^ 2 / 2)) / Real.sqrt (2 * Real.pi) := by ring
      _ ≤ 2 / Real.sqrt (2 * Real.pi) :=
            div_le_div_of_nonneg_right hnum (Real.sqrt_pos.2 Real.two_pi_pos).le
  have hdeg : q.degree ≤ 0 :=
    Polynomial.isBoundedUnder_abs_atTop_iff.mp
      ⟨2 / Real.sqrt (2 * Real.pi), Filter.eventually_map.mpr (Eventually.of_forall hbdd)⟩
  have hconst : q.eval 0 = q.eval (Real.sqrt 2) := by
    rw [Polynomial.eq_C_of_degree_le_zero hdeg]; simp
  have h0 : q.eval 0 = 2 / Real.sqrt (2 * Real.pi) := by simpa using hderiv2 0
  have h2_val : q.eval (Real.sqrt 2) = 0 := by
    rw [hderiv2 (Real.sqrt 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  linarith [div_pos zero_lt_two (Real.sqrt_pos.2 Real.two_pi_pos)]

/-- **GELU is Tauber–Wiener**: the Gaussian error linear unit satisfies
`PaperLib.Real.IsTauberWiener`. -/
theorem isTauberWiener_gelu : PaperLib.Real.IsTauberWiener gelu :=
  PaperLib.Real.isTauberWiener_of_contDiff_not_polynomial contDiff_gelu fun p ↦ by
    by_contra hp; push Not at hp; exact not_exists_polynomial_gelu ⟨p, hp⟩
end Real

/-! ### 2. Matrix-Valued Periodic Convolution and Fourier Multiplier Representation -/
namespace UnitAddTorus
section MatrixTorusConv
private theorem isNegInvariant_unitAddTorus (d : ℕ) :
    (volume : Measure (UnitAddTorus (Fin d))).IsNegInvariant := by
  have : (volume : Measure UnitAddCircle).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular (volume : Measure UnitAddCircle)
  infer_instance

/-- **Matrix-valued periodic convolution** on `UnitAddTorus (Fin d)` with respect to normalized
Haar probability measure `volume`: `(matrixTorusConv κ v x) i = ∑ j : Fin m, ∫ y, κ i j (x - y) *
(v y) j`. -/
def matrixTorusConv {d m n : ℕ} (κ : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d) → ℝ)) (v :
    UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)) (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ
    (Fin n) :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin m, ∫ y : UnitAddTorus (Fin d), κ i j (x - y) * (v y) j

/-- Definitional unfolding of `UnitAddTorus.matrixTorusConv`. -/
theorem matrixTorusConv_def {d m n : ℕ} (κ : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d) → ℝ)) (v
    : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)) (x : UnitAddTorus (Fin d)) : matrixTorusConv
    κ v x = WithLp.toLp 2 fun i ↦ ∑ j : Fin m, ∫ y : UnitAddTorus (Fin d), κ i j (x - y) * (v y) j
    := by
  rfl

/-- Coordinatewise evaluation of `UnitAddTorus.matrixTorusConv`. -/
@[simp, grind =]
theorem matrixTorusConv_apply {d m n : ℕ} (κ : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d) → ℝ))
    (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)) (x : UnitAddTorus (Fin d)) (i : Fin n) :
    (matrixTorusConv κ v x) i = ∑ j : Fin m, ∫ y : UnitAddTorus (Fin d), κ i j (x - y) * (v y) j :=
    by rfl

/-- Zero kernel gives identically zero `matrixTorusConv`. -/
@[simp, grind =]
theorem matrixTorusConv_zero_left {d m n : ℕ} (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : UnitAddTorus (Fin d)) : matrixTorusConv (0 : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d)
    → ℝ)) v x = 0 := by
  ext i; simp [matrixTorusConv_apply]

/-- Zero input field gives identically zero `matrixTorusConv`. -/
@[simp, grind =]
theorem matrixTorusConv_zero_right {d m n : ℕ} (κ : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d) →
    ℝ)) (x : UnitAddTorus (Fin d)) : matrixTorusConv κ 0 x = 0 := by
  ext i; simp [matrixTorusConv_apply]

private theorem memLp_coord {d m : ℕ} {v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)} (hv :
    MemLp v 2 (volume : Measure (UnitAddTorus (Fin d)))) (j : Fin m) : MemLp (fun y ↦ (v y) j) 2
    (volume : Measure (UnitAddTorus (Fin d))) :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp_memLp' hv

/-- Pointwise everywhere congruence of `matrixTorusConv` under almost-everywhere modifications of
the kernel and input field. -/
theorem matrixTorusConv_congr_ae {d m n : ℕ} {κ₁ κ₂ : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d)
    → ℝ)} {v₁ v₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)} (hκ : ∀ i j, κ₁ i j =ᵐ[volume]
    κ₂ i j) (hv : v₁ =ᵐ[volume] v₂) (x : UnitAddTorus (Fin d)) : matrixTorusConv κ₁ v₁ x =
    matrixTorusConv κ₂ v₂ x := by
  have : (volume : Measure (UnitAddTorus (Fin d))).IsNegInvariant := isNegInvariant_unitAddTorus d
  ext i; simp only [matrixTorusConv_apply]
  refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ?_
  have hshift :=
    ((volume : Measure (UnitAddTorus (Fin d))).measurePreserving_sub_left
      x).quasiMeasurePreserving.ae_eq_comp (hκ i j)
  filter_upwards [hshift, hv] with y hy1 hy2
  dsimp only [Function.comp_apply] at hy1 ⊢
  rw [hy1, hy2]

private theorem memLp_shift_sub {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ} (hf : MemLp f 2 (volume :
    Measure (UnitAddTorus (Fin d)))) (x : UnitAddTorus (Fin d)) : MemLp (fun y : UnitAddTorus (Fin
    d) ↦ f (x - y)) 2 (volume : Measure (UnitAddTorus (Fin d))) := by
  have : (volume : Measure (UnitAddTorus (Fin d))).IsNegInvariant := isNegInvariant_unitAddTorus d
  exact hf.comp_measurePreserving
    ((volume : Measure (UnitAddTorus (Fin d))).measurePreserving_sub_left x)

private theorem norm_toLp_shift_sub_eq {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ} (hf : MemLp f 2
    (volume : Measure (UnitAddTorus (Fin d)))) (x : UnitAddTorus (Fin d)) : ‖(memLp_shift_sub hf
    x).toLp (fun y ↦ f (x - y))‖ = ‖hf.toLp f‖ := by
  have : (volume : Measure (UnitAddTorus (Fin d))).IsNegInvariant := isNegInvariant_unitAddTorus d
  have hsq : ‖(memLp_shift_sub hf x).toLp (fun y ↦ f (x - y))‖ ^ 2 = ‖hf.toLp f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    have h1 : (∫ y : UnitAddTorus (Fin d),
        ⟪(memLp_shift_sub hf x).toLp (fun z ↦ f (x - z)) y,
          (memLp_shift_sub hf x).toLp (fun z ↦ f (x - z)) y⟫_ℝ) =
        ∫ y : UnitAddTorus (Fin d), ⟪f (x - y), f (x - y)⟫_ℝ :=
      integral_congr_ae ((MemLp.coeFn_toLp (memLp_shift_sub hf x)).mono fun y hy ↦ by
        dsimp only at hy ⊢; rw [hy])
    have h2 : (∫ y : UnitAddTorus (Fin d), ⟪hf.toLp f y, hf.toLp f y⟫_ℝ) =
        ∫ y : UnitAddTorus (Fin d), ⟪f y, f y⟫_ℝ :=
      integral_congr_ae ((MemLp.coeFn_toLp hf).mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
    rw [h1, h2]
    exact integral_sub_left_eq_self (fun y : UnitAddTorus (Fin d) ↦ ⟪f y, f y⟫_ℝ) volume x
  nlinarith [norm_nonneg ((memLp_shift_sub hf x).toLp (fun y ↦ f (x - y))),
    norm_nonneg (hf.toLp f)]

private theorem abs_entry_conv_le {d : ℕ} {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f 2 (volume : Measure (UnitAddTorus (Fin d))))
    (hg : MemLp g 2 (volume : Measure (UnitAddTorus (Fin d)))) (x : UnitAddTorus (Fin d)) :
    |∫ y : UnitAddTorus (Fin d), f (x - y) * g y| ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  let F := (memLp_shift_sub hf x).toLp (fun y ↦ f (x - y))
  let G := hg.toLp g
  have heq : (∫ y : UnitAddTorus (Fin d), f (x - y) * g y) = ⟪F, G⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_shift_sub hf x), MemLp.coeFn_toLp hg] with y hy1 hy2
    simp [F, G, hy1, hy2, mul_comm]
  rw [heq]; exact (abs_real_inner_le_norm F G).trans_eq (by rw [norm_toLp_shift_sub_eq hf x])

private theorem integrable_shift_mul {d : ℕ} {f g : UnitAddTorus (Fin d) → ℝ} (hf : MemLp f 2
    (volume : Measure (UnitAddTorus (Fin d)))) (hg : MemLp g 2 (volume : Measure (UnitAddTorus (Fin
    d)))) (x : UnitAddTorus (Fin d)) : Integrable (fun y : UnitAddTorus (Fin d) ↦ f (x - y) * g y)
    volume := by
  refine (L2.integrable_inner (𝕜 := ℝ) ((memLp_shift_sub hf x).toLp (fun y ↦ f (x - y)))
    (hg.toLp g)).congr ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_shift_sub hf x), MemLp.coeFn_toLp hg] with y hy1 hy2
  simp [hy1, hy2, mul_comm]

private theorem integrable_finset_sum_fn {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable
    (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem sum_coord_norm_sq_eq {d m : ℕ} {v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin
    m)} (hv : MemLp v 2 (volume : Measure (UnitAddTorus (Fin d)))) : ∑ j : Fin m, ‖(memLp_coord hv
    j).toLp (fun y ↦ (v y) j)‖ ^ 2 = ‖hv.toLp v‖ ^ 2 := by
  have hsq_int (j : Fin m) : Integrable (fun y : UnitAddTorus (Fin d) ↦ ((v y) j) ^ 2) volume := by
    refine (L2.integrable_inner (𝕜 := ℝ) ((memLp_coord hv j).toLp _)
      ((memLp_coord hv j).toLp _)).congr ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_coord hv j)] with y hy; simp [hy, sq]
  have hterm (j : Fin m) : ‖(memLp_coord hv j).toLp (fun y ↦ (v y) j)‖ ^ 2 =
      ∫ y : UnitAddTorus (Fin d), ((v y) j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_coord hv j)] with y hy; simp [hy, sq]
  simp_rw [hterm]
  rw [← integral_finsetSum _ fun j _ ↦ hsq_int j, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hv] with y hy
  rw [hy, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Pointwise Cauchy–Schwarz Frobenius norm bound for `matrixTorusConv`: `‖matrixTorusConv κ v x‖ ≤
√(∑ i, ∑ j, ‖κ i j‖_{L²}²) * ‖v‖_{L²}`. -/
theorem norm_matrixTorusConv_le {d m n : ℕ} {κ : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d) → ℝ)}
    {v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)} (hκ : ∀ i j, MemLp (κ i j) 2 (volume :
    Measure (UnitAddTorus (Fin d)))) (hv : MemLp v 2 (volume : Measure (UnitAddTorus (Fin d)))) (x
    : UnitAddTorus (Fin d)) : ‖matrixTorusConv κ v x‖ ≤ Real.sqrt (∑ i : Fin n, ∑ j : Fin m, ‖(hκ i
    j).toLp (κ i j)‖ ^ 2) * ‖hv.toLp v‖ := by
  let F : ℝ := ∑ i : Fin n, ∑ j : Fin m, ‖(hκ i j).toLp (κ i j)‖ ^ 2
  have hF_nn : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖matrixTorusConv κ v x‖ ^ 2 ≤ (Real.sqrt F * ‖hv.toLp v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hF_nn, EuclideanSpace.norm_sq_eq]
    have hrow (i : Fin n) : ‖(matrixTorusConv κ v x) i‖ ^ 2 ≤
        (∑ j : Fin m, ‖(hκ i j).toLp (κ i j)‖ ^ 2) * ‖hv.toLp v‖ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, matrixTorusConv_apply]
      have h1 : |∑ j : Fin m, ∫ y, κ i j (x - y) * (v y) j| ≤
          ∑ j : Fin m, ‖(hκ i j).toLp (κ i j)‖ *
            ‖(memLp_coord hv j).toLp (fun y ↦ (v y) j)‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ abs_entry_conv_le (hκ i j) (memLp_coord hv j) x)
      calc
        (∑ j : Fin m, ∫ y, κ i j (x - y) * (v y) j) ^ 2
            = |∑ j : Fin m, ∫ y, κ i j (x - y) * (v y) j| ^ 2 := (sq_abs _).symm
        _ ≤ (∑ j : Fin m, ‖(hκ i j).toLp (κ i j)‖ *
              ‖(memLp_coord hv j).toLp (fun y ↦ (v y) j)‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ ≤ (∑ j : Fin m, ‖(hκ i j).toLp (κ i j)‖ ^ 2) *
              (∑ j : Fin m, ‖(memLp_coord hv j).toLp (fun y ↦ (v y) j)‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = (∑ j : Fin m, ‖(hκ i j).toLp (κ i j)‖ ^ 2) * ‖hv.toLp v‖ ^ 2 := by
              rw [sum_coord_norm_sq_eq hv]
    exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (Finset.sum_mul _ _ _).symm
  nlinarith [norm_nonneg (matrixTorusConv κ v x),
    mul_nonneg (Real.sqrt_nonneg F) (norm_nonneg (hv.toLp v))]

private theorem integrable_entry_conv {d : ℕ} {f g : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f
    volume) (hg : Integrable g volume) : Integrable (fun x : UnitAddTorus (Fin d) ↦ ∫ y :
    UnitAddTorus (Fin d), f (x - y) * g y) volume := by
  have heq : (fun x : UnitAddTorus (Fin d) ↦ ∫ y : UnitAddTorus (Fin d), f (x - y) * g y) =
      (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) := by
    ext x; simp only [convolution_def, ContinuousLinearMap.mul_apply', mul_comm]
  rw [heq]; exact hg.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hf

private def singleChannelCLM {n : ℕ} (i : Fin n) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))

private theorem singleChannelCLM_apply {n : ℕ} (i : Fin n) (c : ℝ) (j : Fin n) :
    (singleChannelCLM i c) j = if j = i then c else 0 := by
  change (c • EuclideanSpace.single i (1 : ℝ)) j = _
  by_cases h : j = i <;> simp [EuclideanSpace.single, h]

private theorem piLp_finset_sum_apply {ι α : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ α) (i : α) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Integrability of `matrixTorusConv κ v` when all entries of `κ` and `v` are integrable. -/
theorem integrable_matrixTorusConv {d m n : ℕ} {κ : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d) →
    ℝ)} {v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)} (hκ : ∀ i j, Integrable (κ i j)
    volume) (hv : Integrable v volume) : Integrable (matrixTorusConv κ v) volume := by
  have hcoord (i : Fin n) :
      Integrable (fun x : UnitAddTorus (Fin d) ↦ (matrixTorusConv κ v x) i) volume := by
    simp_rw [matrixTorusConv_apply]
    exact integrable_finset_sum_fn Finset.univ fun j _ ↦
      integrable_entry_conv (hκ i j)
        ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).integrable_comp hv)
  refine (integrable_finset_sum_fn Finset.univ fun i _ ↦
    (singleChannelCLM i).integrable_comp (hcoord i)).congr (Eventually.of_forall fun x ↦ ?_)
  ext i
  rw [piLp_finset_sum_apply, Finset.sum_eq_single i
    (fun b _ hbi ↦ by simp [singleChannelCLM_apply, hbi.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp [singleChannelCLM_apply]

/-- `MemLp` regularity of `matrixTorusConv κ v` in `L²` when `κ` and `v` have `L²` entries. -/
theorem memLp_matrixTorusConv {d m n : ℕ} {κ : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d) → ℝ)}
    {v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)} (hκ : ∀ i j, MemLp (κ i j) 2 (volume :
    Measure (UnitAddTorus (Fin d)))) (hv : MemLp v 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    MemLp (matrixTorusConv κ v) 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  MemLp.of_bound
    (integrable_matrixTorusConv (fun i j ↦ (hκ i j).integrable one_le_two)
      (hv.integrable one_le_two)).aestronglyMeasurable
    (Real.sqrt (∑ i : Fin n, ∑ j : Fin m, ‖(hκ i j).toLp (κ i j)‖ ^ 2) * ‖hv.toLp v‖)
    (Eventually.of_forall (norm_matrixTorusConv_le hκ hv))

private theorem mFourierCoeff_ofReal_eq_torusCoeff {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ} (hf :
    Integrable f volume) (k : Fin d → ℤ) : mFourierCoeff (fun z ↦ (f z : ℂ)) k = ((torusCosCoeff f
    k : ℝ) : ℂ) + ((torusSinCoeff f k : ℝ) : ℂ) * I := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, torusCosCoeff_def f k,
    torusSinCoeff_def f k]
  have h1 : Integrable (fun z : UnitAddTorus (Fin d) ↦ (mFourier (-k) z).re * f z) volume :=
    hf.bdd_mul (Complex.continuous_re.comp (mFourier (-k)).continuous).aestronglyMeasurable
      (Eventually.of_forall fun z ↦
        (Complex.abs_re_le_norm _).trans (norm_mFourier_apply (-k) z).le)
  have h2 : Integrable (fun z : UnitAddTorus (Fin d) ↦ (mFourier (-k) z).im * f z) volume :=
    hf.bdd_mul (Complex.continuous_im.comp (mFourier (-k)).continuous).aestronglyMeasurable
      (Eventually.of_forall fun z ↦
        (Complex.abs_im_le_norm _).trans (norm_mFourier_apply (-k) z).le)
  have hfun : (fun z : UnitAddTorus (Fin d) ↦ mFourier (-k) z • (f z : ℂ)) =
      fun z ↦ Complex.ofRealCLM ((mFourier (-k) z).re * f z) +
        Complex.ofRealCLM ((mFourier (-k) z).im * f z) * I := by
    funext z; apply Complex.ext <;> simp [smul_eq_mul, Complex.ofRealCLM_apply]
  rw [hfun, integral_add (Complex.ofRealCLM.integrable_comp h1) ((Complex.ofRealCLM.integrable_comp
    h2).mul_const I), integral_mul_const, Complex.ofRealCLM.integral_comp_comm h1,
    Complex.ofRealCLM.integral_comp_comm h2]
  simp only [Complex.ofRealCLM_apply, smul_eq_mul]

private theorem torusCoeff_entry_conv {d m : ℕ} {f : UnitAddTorus (Fin d) → ℝ} {v : UnitAddTorus
    (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : Integrable f volume) (hv : Integrable v volume) (k :
    Fin d → ℤ) (j : Fin m) : torusCosCoeff (fun x ↦ ∫ y, f (x - y) * (v y) j) k = torusCosCoeff f k
    * (torusCosCoeff v k) j - torusSinCoeff f k * (torusSinCoeff v k) j ∧ torusSinCoeff (fun x ↦ ∫
    y, f (x - y) * (v y) j) k = torusCosCoeff f k * (torusSinCoeff v k) j + torusSinCoeff f k *
    (torusCosCoeff v k) j := by
  let pj : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hvj : Integrable (fun y ↦ (v y) j) volume := pj.integrable_comp hv
  have hmul := mFourierCoeff_torusConv (Complex.ofRealCLM.integrable_comp hf)
    (Complex.ofRealCLM.integrable_comp hvj) k
  have hconv_c : torusConv (fun z ↦ Complex.ofRealCLM (f z)) (fun z ↦ Complex.ofRealCLM ((v z) j)) =
      fun x ↦ ((∫ y, f (x - y) * (v y) j : ℝ) : ℂ) := by
    ext x; rw [torusConv_apply]; simp only [Complex.ofRealCLM_apply]
    rw [show (fun y : UnitAddTorus (Fin d) ↦ (f (x - y) : ℂ) * ((v y) j : ℂ)) =
      fun y ↦ ((f (x - y) * (v y) j : ℝ) : ℂ) from funext fun _ ↦ (Complex.ofReal_mul _ _).symm]
    exact integral_ofReal
  change mFourierCoeff (torusConv (fun z ↦ Complex.ofRealCLM (f z))
      (fun z ↦ Complex.ofRealCLM ((v z) j))) k = _ at hmul
  rw [hconv_c] at hmul; simp only [Complex.ofRealCLM_apply] at hmul
  rw [mFourierCoeff_ofReal_eq_torusCoeff (integrable_entry_conv hf hvj) k,
    mFourierCoeff_ofReal_eq_torusCoeff hf k, mFourierCoeff_ofReal_eq_torusCoeff hvj k] at hmul
  have hpj_cos : torusCosCoeff (fun x ↦ (v x) j) k = (torusCosCoeff v k) j :=
    torusCosCoeff_comp_clm pj hv k
  have hpj_sin : torusSinCoeff (fun x ↦ (v x) j) k = (torusSinCoeff v k) j :=
    torusSinCoeff_comp_clm pj hv k
  have hre := congrArg Complex.re hmul
  have him := congrArg Complex.im hmul
  simp only [add_re, mul_re, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im] at hre him
  rw [hpj_cos, hpj_sin] at hre him
  exact ⟨by linarith, by linarith⟩

/-- **Cosine Fourier multiplier identity** for `matrixTorusConv`. -/
theorem torusCosCoeff_matrixTorusConv {d m n : ℕ} {κ : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d)
    → ℝ)} {v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)} (hκ : ∀ i j, Integrable (κ i j)
    volume) (hv : Integrable v volume) (k : Fin d → ℤ) (i : Fin n) : (torusCosCoeff
    (matrixTorusConv κ v) k) i = ∑ j : Fin m, (torusCosCoeff (κ i j) k * (torusCosCoeff v k) j -
    torusSinCoeff (κ i j) k * (torusSinCoeff v k) j) := by
  change (EuclideanSpace.proj i) (torusCosCoeff (matrixTorusConv κ v) k) = _
  rw [← torusCosCoeff_comp_clm (EuclideanSpace.proj i) (integrable_matrixTorusConv hκ hv) k,
    show (fun x ↦ (EuclideanSpace.proj i) (matrixTorusConv κ v x)) =
      fun x ↦ ∑ j : Fin m, ∫ y, κ i j (x - y) * (v y) j from rfl]
  let g : Fin m → UnitAddTorus (Fin d) → ℝ := fun j x ↦ ∫ y, κ i j (x - y) * (v y) j
  have hg_int (j : Fin m) : Integrable (g j) volume := integrable_entry_conv (hκ i j)
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).integrable_comp hv)
  have hsum (s : Finset (Fin m)) :
      torusCosCoeff (fun x ↦ ∑ j ∈ s, g j x) k = ∑ j ∈ s, torusCosCoeff (g j) k := by
    induction s using Finset.induction_on with
    | empty => simpa using torusCosCoeff_const (0 : ℝ) k
    | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (torusCosCoeff_add (hg_int a) (integrable_finset_sum_fn s fun j _ ↦ hg_int j)
          k).trans (congrArg _ ih)
  exact (hsum Finset.univ).trans
    (Finset.sum_congr rfl fun j _ ↦ (torusCoeff_entry_conv (hκ i j) hv k j).1)

/-- **Sine Fourier multiplier identity** for `matrixTorusConv`. -/
theorem torusSinCoeff_matrixTorusConv {d m n : ℕ} {κ : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d)
    → ℝ)} {v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)} (hκ : ∀ i j, Integrable (κ i j)
    volume) (hv : Integrable v volume) (k : Fin d → ℤ) (i : Fin n) : (torusSinCoeff
    (matrixTorusConv κ v) k) i = ∑ j : Fin m, (torusCosCoeff (κ i j) k * (torusSinCoeff v k) j +
    torusSinCoeff (κ i j) k * (torusCosCoeff v k) j) := by
  change (EuclideanSpace.proj i) (torusSinCoeff (matrixTorusConv κ v) k) = _
  rw [← torusSinCoeff_comp_clm (EuclideanSpace.proj i) (integrable_matrixTorusConv hκ hv) k,
    show (fun x ↦ (EuclideanSpace.proj i) (matrixTorusConv κ v x)) =
      fun x ↦ ∑ j : Fin m, ∫ y, κ i j (x - y) * (v y) j from rfl]
  let g : Fin m → UnitAddTorus (Fin d) → ℝ := fun j x ↦ ∫ y, κ i j (x - y) * (v y) j
  have hg_int (j : Fin m) : Integrable (g j) volume := integrable_entry_conv (hκ i j)
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).integrable_comp hv)
  have hsum (s : Finset (Fin m)) :
      torusSinCoeff (fun x ↦ ∑ j ∈ s, g j x) k = ∑ j ∈ s, torusSinCoeff (g j) k := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (torusSinCoeff_add (hg_int a) (integrable_finset_sum_fn s fun j _ ↦ hg_int j)
          k).trans (congrArg _ ih)
  exact (hsum Finset.univ).trans
    (Finset.sum_congr rfl fun j _ ↦ (torusCoeff_entry_conv (hκ i j) hv k j).2)

/-- Linearity of `matrixTorusConv` in the input field under `L²` integrability. -/
theorem matrixTorusConv_add {d m n : ℕ}
    {κ : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d) → ℝ)}
    {u w : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hκ : ∀ i j, MemLp (κ i j) 2 (volume : Measure (UnitAddTorus (Fin d))))
    (hu : MemLp u 2 (volume : Measure (UnitAddTorus (Fin d))))
    (hw : MemLp w 2 (volume : Measure (UnitAddTorus (Fin d))))
    (x : UnitAddTorus (Fin d)) :
    matrixTorusConv κ (u + w) x = matrixTorusConv κ u x + matrixTorusConv κ w x := by
  ext i
  simp only [matrixTorusConv_apply, Pi.add_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let κij := κ i j
  change ∫ y, κij (x - y) * ((u y) j + (w y) j) = _
  rw [show (fun y : UnitAddTorus (Fin d) ↦ κij (x - y) * ((u y) j + (w y) j)) =
      fun y ↦ κij (x - y) * (u y) j + κij (x - y) * (w y) j by funext y; ring]
  exact integral_add (integrable_shift_mul (hκ i j) (memLp_coord hu j) x)
    (integrable_shift_mul (hκ i j) (memLp_coord hw j) x)

/-- Scalar-multiplication linearity of `matrixTorusConv` in the input field. -/
theorem matrixTorusConv_smul {d m n : ℕ}
    (κ : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d) → ℝ)) (c : ℝ)
    (u : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)) (x : UnitAddTorus (Fin d)) :
    matrixTorusConv κ (c • u) x = c • matrixTorusConv κ u x := by
  ext i
  simp only [matrixTorusConv_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let κij := κ i j
  change ∫ y, κij (x - y) * (c * (u y) j) = _
  rw [show (fun y : UnitAddTorus (Fin d) ↦ κij (x - y) * (c * (u y) j)) =
      fun y ↦ c * (κij (x - y) * (u y) j) by funext y; ring, integral_const_mul]

private def spectralConvLM {d m n : ℕ} (κ : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d) → ℝ))
    (hκ : ∀ i j, MemLp (κ i j) 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (UnitAddTorus (Fin d))) →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (UnitAddTorus (Fin d))) where
  toFun v := (memLp_matrixTorusConv hκ (Lp.memLp v)).toLp (matrixTorusConv κ v)
  map_add' u v := by
    apply Lp.ext_iff.2
    filter_upwards [MemLp.coeFn_toLp (memLp_matrixTorusConv hκ (Lp.memLp (u + v))), Lp.coeFn_add
      ((memLp_matrixTorusConv hκ (Lp.memLp u)).toLp (matrixTorusConv κ u)) ((memLp_matrixTorusConv
      hκ (Lp.memLp v)).toLp (matrixTorusConv κ v)), MemLp.coeFn_toLp (memLp_matrixTorusConv hκ
      (Lp.memLp u)), MemLp.coeFn_toLp (memLp_matrixTorusConv hκ (Lp.memLp v))] with x hx huv hu hv
    rw [hx, huv, Pi.add_apply, hu, hv, matrixTorusConv_congr_ae (fun _ _ ↦ EventuallyEq.rfl)
      (Lp.coeFn_add u v) x]
    ext i; simp only [matrixTorusConv_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let κij := κ i j
    change ∫ y, κij (x - y) * ((u y + v y) j) = _
    rw [show (fun y : UnitAddTorus (Fin d) ↦ κij (x - y) * ((u y + v y) j)) =
      fun y ↦ κij (x - y) * (u y) j + κij (x - y) * (v y) j by funext y; simp [mul_add]]
    exact integral_add (integrable_shift_mul (hκ i j) (memLp_coord (Lp.memLp u) j) x)
      (integrable_shift_mul (hκ i j) (memLp_coord (Lp.memLp v) j) x)
  map_smul' c u := by
    apply Lp.ext_iff.2
    filter_upwards [MemLp.coeFn_toLp (memLp_matrixTorusConv hκ (Lp.memLp (c • u))), Lp.coeFn_smul c
      ((memLp_matrixTorusConv hκ (Lp.memLp u)).toLp (matrixTorusConv κ u)), MemLp.coeFn_toLp
      (memLp_matrixTorusConv hκ (Lp.memLp u))] with x hx hcu hu
    rw [RingHom.id_apply, hx, hcu, Pi.smul_apply, hu, matrixTorusConv_congr_ae (fun _ _ ↦
      EventuallyEq.rfl) (Lp.coeFn_smul c u) x]
    ext i; simp only [matrixTorusConv_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let κij := κ i j
    change ∫ y, κij (x - y) * ((c • (u : _ → _)) y) j = _
    rw [show (fun y : UnitAddTorus (Fin d) ↦ κij (x - y) * ((c • (u : _ → _)) y) j) =
      fun y ↦ c * (κij (x - y) * (u y) j) by
      funext y; simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]; ring, integral_const_mul]

/-- **Continuous linear spectral convolution operator** on `L²(\mathbb{T}^d; \mathbb{R}^m)`
associated with an `L²` matrix kernel `κ`. -/
def spectralConvCLM {d m n : ℕ} (κ : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d) → ℝ)) (hκ : ∀ i
    j, MemLp (κ i j) 2 (volume : Measure (UnitAddTorus (Fin d)))) : Lp (EuclideanSpace ℝ (Fin m)) 2
    (volume : Measure (UnitAddTorus (Fin d))) →L[ℝ] Lp (EuclideanSpace ℝ (Fin n)) 2 (volume :
    Measure (UnitAddTorus (Fin d))) :=
  (spectralConvLM κ hκ).mkContinuous
    (Real.sqrt (∑ i : Fin n, ∑ j : Fin m, ‖(hκ i j).toLp (κ i j)‖ ^ 2))
    fun v ↦ by
      let C := Real.sqrt (∑ i : Fin n, ∑ j : Fin m, ‖(hκ i j).toLp (κ i j)‖ ^ 2)
      have hC0 : 0 ≤ C := Real.sqrt_nonneg _
      let hv := Lp.memLp v; let w := spectralConvLM κ hκ v
      have hw_ae : (w : UnitAddTorus (Fin d) → _) =ᵐ[volume] matrixTorusConv κ v :=
        MemLp.coeFn_toLp (memLp_matrixTorusConv hκ hv)
      have hv_eq : ‖hv.toLp v‖ = ‖v‖ := congrArg norm (Lp.ext (MemLp.coeFn_toLp hv))
      have hsq : ‖w‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← show (∫ _ : UnitAddTorus (Fin d),
          (C * ‖v‖) ^ 2) = (C * ‖v‖) ^ 2 by simp]
        refine integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) w w) (integrable_const _) ?_
        filter_upwards [hw_ae] with x hx
        rw [real_inner_self_eq_norm_sq, hx, ← hv_eq]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_matrixTorusConv_le hκ hv x) 2
      change ‖w‖ ≤ C * ‖v‖; nlinarith [norm_nonneg w, mul_nonneg hC0 (norm_nonneg v)]

/-- Almost-everywhere evaluation of `spectralConvCLM` agrees with `matrixTorusConv`. -/
theorem coeFn_spectralConvCLM {d m n : ℕ} (κ : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d) → ℝ))
    (hκ : ∀ i j, MemLp (κ i j) 2 (volume : Measure (UnitAddTorus (Fin d)))) (v : Lp (EuclideanSpace
    ℝ (Fin m)) 2 (volume : Measure (UnitAddTorus (Fin d)))) : (spectralConvCLM κ hκ v :
    UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume] matrixTorusConv κ v :=
  MemLp.coeFn_toLp (memLp_matrixTorusConv hκ (Lp.memLp v))

/-- Operator-norm bound for `spectralConvCLM`. -/
theorem opNorm_spectralConvCLM_le {d m n : ℕ} (κ : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d) →
    ℝ)) (hκ : ∀ i j, MemLp (κ i j) 2 (volume : Measure (UnitAddTorus (Fin d)))) : ‖spectralConvCLM
    κ hκ‖ ≤ Real.sqrt (∑ i : Fin n, ∑ j : Fin m, ‖(hκ i j).toLp (κ i j)‖ ^ 2) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Cosine Fourier multiplier formula for `spectralConvCLM`. -/
theorem torusCosCoeff_spectralConvCLM {d m n : ℕ} (κ : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d)
    → ℝ)) (hκ : ∀ i j, MemLp (κ i j) 2 (volume : Measure (UnitAddTorus (Fin d)))) (v : Lp
    (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) (i :
    Fin n) : (torusCosCoeff (spectralConvCLM κ hκ v) k) i = ∑ j : Fin m, (torusCosCoeff (κ i j) k *
    (torusCosCoeff v k) j - torusSinCoeff (κ i j) k * (torusSinCoeff v k) j) := by
  rw [torusCosCoeff_congr_ae (coeFn_spectralConvCLM κ hκ v) k]
  exact torusCosCoeff_matrixTorusConv (fun i' j' ↦ (hκ i' j').integrable one_le_two)
    ((Lp.memLp v).integrable one_le_two) k i

/-- Sine Fourier multiplier formula for `spectralConvCLM`. -/
theorem torusSinCoeff_spectralConvCLM {d m n : ℕ} (κ : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d)
    → ℝ)) (hκ : ∀ i j, MemLp (κ i j) 2 (volume : Measure (UnitAddTorus (Fin d)))) (v : Lp
    (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) (i :
    Fin n) : (torusSinCoeff (spectralConvCLM κ hκ v) k) i = ∑ j : Fin m, (torusCosCoeff (κ i j) k *
    (torusSinCoeff v k) j + torusSinCoeff (κ i j) k * (torusCosCoeff v k) j) := by
  rw [torusSinCoeff_congr_ae (coeFn_spectralConvCLM κ hκ v) k]
  exact torusSinCoeff_matrixTorusConv (fun i' j' ↦ (hκ i' j').integrable one_le_two)
    ((Lp.memLp v).integrable one_le_two) k i
end MatrixTorusConv

/-! ### 3. Fourier Layers, Chains, Multi-Layer FNOs, and Bundled Sobolev Realizations -/
section Architecture
/-- **Single Fourier neural operator layer** $K_\ell$ on `UnitAddTorus (Fin d)` mapping `m`
channels to `n` channels via local weight `weight`, nonlocal periodic convolution kernel `kernel`,
and spatial bias field `bias`. -/
@[ext]
structure FourierLayer (d m n : ℕ) where
  /-- Pointwise channel-mixing matrix $W \in \mathbb{R}^{n \times m}$. -/
  weight : Matrix (Fin n) (Fin m) ℝ
  /-- Periodic matrix convolution kernel $\kappa \in L^2(\mathbb{T}^d; \mathbb{R}^{n \times m})$. -/
  kernel : Matrix (Fin n) (Fin m) (UnitAddTorus (Fin d) → ℝ)
  /-- Entrywise $L^2$ membership of `kernel`. -/
  kernel_memLp : ∀ i j, MemLp (kernel i j) 2 (volume : Measure (UnitAddTorus (Fin d)))
  /-- Spatial bias field $b \in L^2(\mathbb{T}^d; \mathbb{R}^n)$. -/
  bias : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin n)
  /-- $L^2$ membership of `bias`. -/
  bias_memLp : MemLp bias 2 (volume : Measure (UnitAddTorus (Fin d)))
namespace FourierLayer
/-- Pointwise evaluation of a `FourierLayer` with scalar activation `σ : ℝ → ℝ`: $K(v)(x)_i =
\sigma\bigl((W v(x))_i + (\mathcal{C}_\kappa v(x))_i + b(x)_i\bigr)$. -/
def evalFn {d m n : ℕ} (σ : ℝ → ℝ) (L : FourierLayer d m n) (v : UnitAddTorus (Fin d) →
    EuclideanSpace ℝ (Fin m)) (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    σ ((L.weight.mulVec (WithLp.ofLp (v x))) i + (matrixTorusConv L.kernel v x) i + (L.bias x) i)

/-- Definitional unfolding of `FourierLayer.evalFn`. -/
theorem evalFn_def {d m n : ℕ} (σ : ℝ → ℝ) (L : FourierLayer d m n) (v : UnitAddTorus (Fin d) →
    EuclideanSpace ℝ (Fin m)) (x : UnitAddTorus (Fin d)) : L.evalFn σ v x = WithLp.toLp 2 fun i ↦ σ
    ((L.weight.mulVec (WithLp.ofLp (v x))) i + (matrixTorusConv L.kernel v x) i + (L.bias x) i) :=
    by rfl

/-- Coordinatewise evaluation of `FourierLayer.evalFn`. -/
@[simp, grind =]
theorem evalFn_apply {d m n : ℕ} (σ : ℝ → ℝ) (L : FourierLayer d m n) (v : UnitAddTorus (Fin d) →
    EuclideanSpace ℝ (Fin m)) (x : UnitAddTorus (Fin d)) (i : Fin n) : (L.evalFn σ v x) i = σ
    ((L.weight.mulVec (WithLp.ofLp (v x))) i + (matrixTorusConv L.kernel v x) i + (L.bias x) i) :=
    by rfl

/-- Almost-everywhere congruence of `FourierLayer.evalFn` for any activation `σ`. -/
theorem evalFn_congr_ae {d m n : ℕ} (σ : ℝ → ℝ) (L : FourierLayer d m n) {v₁ v₂ : UnitAddTorus (Fin
    d) → EuclideanSpace ℝ (Fin m)} (hv : v₁ =ᵐ[volume] v₂) : L.evalFn σ v₁ =ᵐ[volume] L.evalFn σ v₂
    := by
  filter_upwards [hv] with x hx
  ext i; simp only [evalFn_apply, hx, matrixTorusConv_congr_ae (fun _ _ ↦ EventuallyEq.rfl) hv x]

/-- When `L.weight = 0`, `L.evalFn σ v` is pointwise everywhere independent of the
almost-everywhere representative of `v`. -/
theorem evalFn_eq_of_ae_eq_of_weight_zero {d m n : ℕ} (σ : ℝ → ℝ) (L : FourierLayer d m n) (hw :
    L.weight = 0) {v₁ v₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)} (hv : v₁ =ᵐ[volume] v₂)
    : L.evalFn σ v₁ = L.evalFn σ v₂ := by
  ext x i; simp only [evalFn_apply, hw, Matrix.zero_mulVec, Pi.zero_apply, zero_add]
  rw [matrixTorusConv_congr_ae (fun _ _ ↦ EventuallyEq.rfl) hv x]
end FourierLayer
/-- Nonempty composable chain of `FourierLayer`s on `UnitAddTorus (Fin d)`. -/
inductive FourierChain (d : ℕ) : ℕ → ℕ → Type
  /-- Single Fourier layer `K_1 : m → n`. -/
  | single {m n : ℕ} (layer : FourierLayer d m n) : FourierChain d m n
  /-- Prepend a head layer `K_1 : m → k` before a tail chain `K_L ∘ ⋯ ∘ K_2 : k → n`. -/
  | cons {m k n : ℕ} (head : FourierLayer d m k) (tail : FourierChain d k n) :
      FourierChain d m n
namespace FourierChain
/-- Number of Fourier layers (depth $L \ge 1$) in a `FourierChain`. -/
def length {d : ℕ} : {m n : ℕ} → FourierChain d m n → ℕ
  | _, _, single _ => 1
  | _, _, cons _ tail => tail.length + 1

/-- Depth of a `single` `FourierChain` is `1`. -/
@[simp, grind =]
theorem length_single {d m n : ℕ} (L : FourierLayer d m n) : (single L).length = 1 := by rfl

/-- Depth of `cons head tail` is `tail.length + 1`. -/
@[simp, grind =]
theorem length_cons {d m k n : ℕ} (head : FourierLayer d m k) (tail : FourierChain d k n) : (cons
    head tail).length = tail.length + 1 := by rfl

/-- Every `FourierChain` has positive depth `1 ≤ c.length`. -/
theorem length_pos {d m n : ℕ} (c : FourierChain d m n) : 1 ≤ c.length := by
  cases c <;> simp

/-- Pointwise evaluation of a `FourierChain` with activation `σ : ℝ → ℝ`. -/
def evalFn {d : ℕ} (σ : ℝ → ℝ) :
    {m n : ℕ} → FourierChain d m n →
      (UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)) →
        (UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin n))
  | _, _, single L, v => L.evalFn σ v
  | _, _, cons head tail, v => tail.evalFn σ (head.evalFn σ v)

/-- Evaluation of `FourierChain.single`. -/
@[simp, grind =]
theorem evalFn_single {d m n : ℕ} (σ : ℝ → ℝ) (L : FourierLayer d m n) (v : UnitAddTorus (Fin d) →
    EuclideanSpace ℝ (Fin m)) : (single L).evalFn σ v = L.evalFn σ v := by rfl

/-- Evaluation of `FourierChain.cons`. -/
@[simp, grind =]
theorem evalFn_cons {d m k n : ℕ} (σ : ℝ → ℝ) (head : FourierLayer d m k) (tail : FourierChain d k
    n) (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)) : (cons head tail).evalFn σ v =
    tail.evalFn σ (head.evalFn σ v) := by rfl

/-- Almost-everywhere congruence of `FourierChain.evalFn` for any activation `σ`. -/
theorem evalFn_congr_ae {d m n : ℕ} (σ : ℝ → ℝ) (c : FourierChain d m n) {v₁ v₂ : UnitAddTorus (Fin
    d) → EuclideanSpace ℝ (Fin m)} (hv : v₁ =ᵐ[volume] v₂) : c.evalFn σ v₁ =ᵐ[volume] c.evalFn σ v₂
    := by
  induction c with
  | single L => exact L.evalFn_congr_ae σ hv
  | cons head tail ih => exact ih (head.evalFn_congr_ae σ hv)

/-- Predicate stating that the first Fourier layer in the chain has local weight `0`. -/
def FirstWeightZero {d : ℕ} : {m n : ℕ} → FourierChain d m n → Prop
  | _, _, single L => L.weight = 0
  | _, _, cons head _ => head.weight = 0

/-- `FirstWeightZero` on `FourierChain.single`. -/
@[simp, grind =]
theorem firstWeightZero_single {d m n : ℕ} (L : FourierLayer d m n) : (single L).FirstWeightZero ↔
    L.weight = 0 := by rfl

/-- `FirstWeightZero` on `FourierChain.cons`. -/
@[simp, grind =]
theorem firstWeightZero_cons {d m k n : ℕ} (head : FourierLayer d m k) (tail : FourierChain d k n)
    : (cons head tail).FirstWeightZero ↔ head.weight = 0 := by rfl

/-- When the first layer has `weight = 0`, `c.evalFn σ v` is pointwise everywhere independent of
the almost-everywhere representative of `v`. -/
theorem evalFn_eq_of_ae_eq_of_firstWeightZero {d m n : ℕ} (σ : ℝ → ℝ) (c : FourierChain d m n) (hw
    : c.FirstWeightZero) {v₁ v₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)} (hv : v₁
    =ᵐ[volume] v₂) : c.evalFn σ v₁ = c.evalFn σ v₂ := by
  cases c with
  | single L =>
      rw [firstWeightZero_single] at hw
      exact L.evalFn_eq_of_ae_eq_of_weight_zero σ hw hv
  | cons head tail =>
      rw [firstWeightZero_cons] at hw
      simp only [evalFn_cons, head.evalFn_eq_of_ae_eq_of_weight_zero σ hw hv]
end FourierChain
/-- **Multi-layer Fourier Neural Operator** $\mathcal{N} = Q \circ K_L \circ \cdots \circ K_1 \circ
P$ on `UnitAddTorus (Fin d)` mapping `d_a`-channel fields to `d_u`-channel fields via an affine
lifting layer `lift` ($P$), a `FourierChain` `chain` ($K_L \circ \cdots \circ K_1$), and an affine
projection layer `proj` ($Q$). -/
@[ext]
structure FourierNeuralOperator (d d_a d_u : ℕ) where
  /-- Latent channel width entering the first Fourier layer. -/
  latentIn : ℕ
  /-- Latent channel width exiting the final Fourier layer. -/
  latentOut : ℕ
  /-- Pointwise affine lifting layer $P \colon \mathbb{R}^{d_a} \to
  \mathbb{R}^{\mathrm{latentIn}}$. -/
  lift : NeuralNetwork.AffineLayer d_a latentIn
  /-- Composable chain of Fourier layers $K_L \circ \cdots \circ K_1$. -/
  chain : FourierChain d latentIn latentOut
  /-- Pointwise affine projection layer $Q \colon \mathbb{R}^{\mathrm{latentOut}} \to
  \mathbb{R}^{d_u}$. -/
  proj : NeuralNetwork.AffineLayer latentOut d_u
namespace FourierNeuralOperator
/-- Number of Fourier layers $L \ge 1$ in `N`. -/
def length {d d_a d_u : ℕ} (N : FourierNeuralOperator d d_a d_u) : ℕ := N.chain.length

/-- Definitional unfolding of `FourierNeuralOperator.length`. -/
theorem length_def {d d_a d_u : ℕ} (N : FourierNeuralOperator d d_a d_u) : N.length =
    N.chain.length := by rfl

/-- Pointwise lifting map $P(v)(x) = R_{\mathrm{lift}} v(x) + c_{\mathrm{lift}}$. -/
def liftFn {d d_a d_u : ℕ} (N : FourierNeuralOperator d d_a d_u) (v : UnitAddTorus (Fin d) →
    EuclideanSpace ℝ (Fin d_a)) (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin N.latentIn) :=
  WithLp.toLp 2 (N.lift.eval (WithLp.ofLp (v x)))

/-- Definitional unfolding of `FourierNeuralOperator.liftFn`. -/
theorem liftFn_def {d d_a d_u : ℕ} (N : FourierNeuralOperator d d_a d_u)
    (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d_a)) (x : UnitAddTorus (Fin d)) :
    N.liftFn v x = WithLp.toLp 2 (N.lift.eval (WithLp.ofLp (v x))) := by rfl

/-- Pointwise evaluation of `FourierNeuralOperator.liftFn`. -/
@[simp, grind =]
theorem liftFn_apply {d d_a d_u : ℕ} (N : FourierNeuralOperator d d_a d_u)
    (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d_a)) (x : UnitAddTorus (Fin d)) :
    N.liftFn v x = WithLp.toLp 2 (N.lift.eval (WithLp.ofLp (v x))) := by rfl

/-- Pointwise projection map $Q(w)(x) = R_{\mathrm{proj}} w(x) + c_{\mathrm{proj}}$. -/
def projFn {d d_a d_u : ℕ} (N : FourierNeuralOperator d d_a d_u) (w : UnitAddTorus (Fin d) →
    EuclideanSpace ℝ (Fin N.latentOut)) (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d_u) :=
  WithLp.toLp 2 (N.proj.eval (WithLp.ofLp (w x)))

/-- Definitional unfolding of `FourierNeuralOperator.projFn`. -/
theorem projFn_def {d d_a d_u : ℕ} (N : FourierNeuralOperator d d_a d_u)
    (w : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin N.latentOut)) (x : UnitAddTorus (Fin d)) :
    N.projFn w x = WithLp.toLp 2 (N.proj.eval (WithLp.ofLp (w x))) := by rfl

/-- Pointwise evaluation of `FourierNeuralOperator.projFn`. -/
@[simp, grind =]
theorem projFn_apply {d d_a d_u : ℕ} (N : FourierNeuralOperator d d_a d_u)
    (w : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin N.latentOut)) (x : UnitAddTorus (Fin d)) :
    N.projFn w x = WithLp.toLp 2 (N.proj.eval (WithLp.ofLp (w x))) := by rfl

/-- Pointwise evaluation $(Q \circ K_L \circ \cdots \circ K_1 \circ P)(v)$ of a
`FourierNeuralOperator` with scalar activation `σ : ℝ → ℝ`. -/
def evalFn {d d_a d_u : ℕ} (σ : ℝ → ℝ) (N : FourierNeuralOperator d d_a d_u) (v : UnitAddTorus (Fin
    d) → EuclideanSpace ℝ (Fin d_a)) : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d_u) :=
  N.projFn (N.chain.evalFn σ (N.liftFn v))

/-- Definitional unfolding of `FourierNeuralOperator.evalFn`. -/
theorem evalFn_def {d d_a d_u : ℕ} (σ : ℝ → ℝ) (N : FourierNeuralOperator d d_a d_u) (v :
    UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d_a)) : N.evalFn σ v = N.projFn (N.chain.evalFn σ
    (N.liftFn v)) := by rfl

/-- Pointwise evaluation formula for `FourierNeuralOperator.evalFn`. -/
@[simp, grind =]
theorem evalFn_apply {d d_a d_u : ℕ} (σ : ℝ → ℝ) (N : FourierNeuralOperator d d_a d_u) (v :
    UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d_a)) (x : UnitAddTorus (Fin d)) : N.evalFn σ v x
    = WithLp.toLp 2 (N.proj.eval (WithLp.ofLp (N.chain.evalFn σ (N.liftFn v) x))) := by rfl

/-- Almost-everywhere congruence of `FourierNeuralOperator.evalFn` for any activation `σ`. -/
theorem evalFn_congr_ae {d d_a d_u : ℕ} (σ : ℝ → ℝ) (N : FourierNeuralOperator d d_a d_u) {v₁ v₂ :
    UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d_a)} (hv : v₁ =ᵐ[volume] v₂) : N.evalFn σ v₁
    =ᵐ[volume] N.evalFn σ v₂ := by
  have hlift : N.liftFn v₁ =ᵐ[volume] N.liftFn v₂ := hv.mono fun x hx ↦ by simp [liftFn, hx]
  exact (N.chain.evalFn_congr_ae σ hlift).mono fun x hx ↦ by simp [evalFn_apply, hx]

/-- Predicate stating that the first Fourier layer of `N` has local weight `0`. -/
def FirstWeightZero {d d_a d_u : ℕ} (N : FourierNeuralOperator d d_a d_u) : Prop :=
  N.chain.FirstWeightZero

/-- Definitional unfolding of `FourierNeuralOperator.FirstWeightZero`. -/
theorem firstWeightZero_def {d d_a d_u : ℕ} (N : FourierNeuralOperator d d_a d_u) :
    N.FirstWeightZero ↔ N.chain.FirstWeightZero := by rfl

/-- **Representative independence**: when `N.FirstWeightZero` holds (the first Fourier layer has
`weight = 0`), `N.evalFn σ v` is pointwise everywhere independent of the almost-everywhere
representative of `v`. -/
theorem evalFn_eq_of_ae_eq_of_firstWeightZero {d d_a d_u : ℕ} (σ : ℝ → ℝ) (N :
    FourierNeuralOperator d d_a d_u) (hw : N.FirstWeightZero) {v₁ v₂ : UnitAddTorus (Fin d) →
    EuclideanSpace ℝ (Fin d_a)} (hv : v₁ =ᵐ[volume] v₂) : N.evalFn σ v₁ = N.evalFn σ v₂ := by
  have hlift : N.liftFn v₁ =ᵐ[volume] N.liftFn v₂ := hv.mono fun x hx ↦ by simp [liftFn, hx]
  rw [evalFn_def, evalFn_def, N.chain.evalFn_eq_of_ae_eq_of_firstWeightZero σ hw hlift]
end FourierNeuralOperator
/-- **Bundled Sobolev realization of a Fourier Neural Operator** mapping
`PeriodicEuclideanSobolev d s d_a` continuously into `PeriodicEuclideanSobolev d s' d_u` and
agreeing almost everywhere with `arch.evalFn σ` on underlying $L^2$ representatives. -/
structure SobolevFNO (σ : ℝ → ℝ) (d d_a d_u : ℕ) (s s' : ℝ) where
  /-- Underlying multi-layer Fourier neural operator architecture. -/
  arch : FourierNeuralOperator d d_a d_u
  /-- Realized nonlinear operator $H^s(\mathbb{T}^d; \mathbb{R}^{d_a}) \to H^{s'}(\mathbb{T}^d;
  \mathbb{R}^{d_u})$. -/
  op : PeriodicEuclideanSobolev d s d_a → PeriodicEuclideanSobolev d s' d_u
  /-- Global continuity of `op` from $H^s$ to $H^{s'}$. -/
  continuous_op : Continuous op
  /-- Almost-everywhere agreement of `(op a).val` with `arch.evalFn σ a.val`. -/
  ae_eq_evalFn : ∀ a : PeriodicEuclideanSobolev d s d_a,
    (op a).val =ᵐ[volume] arch.evalFn σ a.val
end Architecture

end UnitAddTorus
