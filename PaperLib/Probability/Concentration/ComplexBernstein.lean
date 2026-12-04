module

public import PaperLib.Probability.Concentration.SubGamma
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Vec
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Bechar–Wang–Zhou–So Complex Gaussian Quadratic-Linear Concentration Inequality

This module establishes the complex Gaussian quadratic-linear sub-gamma moment-generating bound and
its resulting Bernstein-type quantile tail inequality for proper (circularly symmetric) complex
Gaussian random vectors:

Given a Hermitian matrix `M : Matrix ι ι ℂ`, a complex vector `m : ι → ℂ`, a real offset `m₀ : ℝ`,
and a standard circularly symmetric complex Gaussian vector `a ~ CN(0, I)` (modeled canonically via
`TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)`), for any `τ ∈ (0, 1]` and
slack variables `x, y : ℝ` satisfying
1. `√(‖M‖_F ^ 2 + 2 * ∑ i, ‖m i‖ ^ 2) ≤ x` (equivalently `‖[vec M; √2 m]‖₂ ≤ x`),
2. `0 ≤ y` and `(y • 1 + M).PosSemidef`,
3. `(M.trace).re - √(2 * Real.log (1 / τ)) * x - Real.log (1 / τ) * y + m₀ ≥ 0`,
we prove that
`1 - τ ≤ P {ω | 0 ≤ (star (a ω) ⬝ᵥ M *ᵥ (a ω) + 2 * (star m ⬝ᵥ (a ω))).re + m₀}`.

## Main declarations

* `ProbabilityTheory.properComplexGaussianMeasure_map_unitary`: unitary invariance of the
  standard proper complex Gaussian law `properComplexGaussianMeasure 0 1`.
* `ProbabilityTheory.properComplexGaussianMeasure_zero_one_eq_map_pi`: representation of
  `properComplexGaussianMeasure 0 1` as the linear pushforward of an independent standard real
  Gaussian product on `ι ⊕ ι`.
* `ProbabilityTheory.hasSubGammaMGF_quadLinear_gaussianReal`: one-dimensional noncentral Gaussian
  quadratic-linear sub-gamma MGF bound.
* `ProbabilityTheory.hasSubGammaMGF_trace_sub_re_quadForm_properComplexGaussian`,
  `ProbabilityTheory.HasLaw.hasSubGammaMGF_trace_sub_re_quadForm_properComplexGaussian`: sub-gamma
  moment-generating bound for `(M.trace).re - Re(aᴴ M a + 2 mᴴ a)`.
* `ProbabilityTheory.norm_stacked_vec_sq_eq`: squared Euclidean norm identity for `[vec M; √2 m]`.
* `ProbabilityTheory.HasLaw.measureReal_re_quadForm_ge_of_properComplexGaussian`,
  `ProbabilityTheory.HasLaw.measureReal_re_quadForm_ge_of_properComplexGaussian_frobenius`,
  `ProbabilityTheory.HasLaw.measureReal_re_quadForm_ge_of_properComplexGaussian_stacked`:
  complex Bernstein-type probability lower bounds in entrywise, Frobenius, and stacked-vector forms.
* `ProbabilityTheory.exists_nontrivial_complexBernstein_witness`,
  `ProbabilityTheory.exists_complexBernstein_converse_counterexample`: non-vacuity and
  converse-implication sharpness witnesses.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ComplexOrder ENNReal Matrix MatrixOrder NNReal

/-! ### 1. Unitary invariance and coordinate decomposition of standard complex Gaussians -/

namespace ProbabilityTheory

section UnitaryAndProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Unitary invariance of the standard proper complex Gaussian law**: for any unitary matrix
`U ∈ Matrix.unitaryGroup ι ℂ`, pushing forward `properComplexGaussianMeasure 0 1` by `z ↦ U *ᵥ z`
preserves `properComplexGaussianMeasure 0 1`. -/
theorem properComplexGaussianMeasure_map_unitary {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)).map (fun z ↦ U *ᵥ z) =
      properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) := by
  have hcov : U * (1 : Matrix ι ι ℂ) * Uᴴ = 1 := by
    rw [Matrix.mul_one]
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  simpa only [Matrix.mulVec_zero, add_zero, hcov] using
    map_affine_properComplexGaussianMeasure (0 : ι → ℂ) Matrix.PosSemidef.one U 0

/-- **Product real-Gaussian representation of `properComplexGaussianMeasure 0 1`**: pushing forward
`Measure.pi (fun _ : ι ⊕ ι ↦ gaussianReal 0 1)` by
`x ↦ (i ↦ (√2)⁻¹ * (x (Sum.inl i) + x (Sum.inr i) * I))` yields
`properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)`. -/
theorem properComplexGaussianMeasure_zero_one_eq_map_pi :
    properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) =
      (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1).map
        (fun (x : ι ⊕ ι → ℝ) (i : ι) ↦
          ((√2 : ℝ)⁻¹ : ℂ) * ((x (Sum.inl i) : ℂ) + (x (Sum.inr i) : ℂ) * Complex.I)) := by
  have hsmul : multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι)) ((2⁻¹ : ℝ) • 1) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1).map
        (fun z : EuclideanSpace ℝ (ι ⊕ ι) ↦ (√2 : ℝ)⁻¹ • z) := by
    have h := map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (ι ⊕ ι)) Matrix.PosSemidef.one 0 (√2 : ℝ)⁻¹
    simp only [smul_zero, add_zero, zero_add, inv_pow, Real.sq_sqrt zero_le_two] at h
    exact h.symm
  rw [properComplexGaussianMeasure_def, complexGaussianRealCovariance_def]
  simp only [map_zero, Matrix.realify_one]
  rw [hsmul, multivariateGaussian_one_eq_map_pi 0,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (fun f ↦ (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1).map f) (funext fun x ↦ ?_)
  ext i
  simp only [Function.comp_apply, complexToRealEuclidean_symm_apply, PiLp.smul_apply,
    smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  ring

end UnitaryAndProduct

end ProbabilityTheory

/-! ### 2. One-dimensional noncentral Gaussian quadratic-linear sub-gamma MGF -/

namespace ProbabilityTheory

section ScalarSubGamma

private lemma neg_log_one_add_add_le_sq_div_two {w : ℝ} (hw : 0 ≤ w) :
    -Real.log (1 + w) + w ≤ w ^ 2 / 2 := by
  have hsg := (hasSubGammaMGF_const_sub_gammaMeasure (a := 1) (r := 1) zero_lt_one
    zero_lt_one).mgf_le (t := w) hw (by simp)
  simp only [NNReal.coe_one, div_one, one_pow, NNReal.coe_zero, zero_mul, sub_zero] at hsg
  have hm : mgf (fun x : ℝ ↦ 1 - x) (gammaMeasure 1 1) w = Real.exp (-Real.log (1 + w) + w) := by
    rw [show (fun x : ℝ ↦ 1 - x) = fun x : ℝ ↦ 1 + (-id) x from funext fun _ ↦ sub_eq_add_neg _ _,
      mgf_const_add, mgf_neg,
      TauCeti.Probability.mgf_id_gammaMeasure zero_lt_one zero_lt_one (by linarith),
      show 1 - -w / (1 : ℝ) = 1 + w by ring, Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
    congr 1; ring
  rw [hm] at hsg; linarith [Real.exp_le_exp.mp hsg]

private lemma neg_half_log_one_add_add_half_le {lam y t : ℝ}
    (hy : 0 ≤ y) (hlam : 0 ≤ lam + y) (ht : 0 ≤ t) (hyt : y * t < 1) :
    -(1 / 2 : ℝ) * Real.log (1 + t * lam) + t * lam / 2 ≤
      (lam ^ 2 / 2) * t ^ 2 / (2 * (1 - y * t)) := by
  have hden : 0 < 1 - y * t := sub_pos.mpr hyt
  have h1_ge : 1 - y * t ≤ 1 + t * lam := by nlinarith
  rcases le_total 0 (t * lam) with hu | hu
  · have hden_le : 1 - y * t ≤ 1 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left (neg_log_one_add_add_le_sq_div_two hu)
      (by positivity : (0 : ℝ) ≤ 1 / 2)
    have hdiv : ((lam ^ 2 / 2) * t ^ 2 / 2) / (1 : ℝ) ≤
        ((lam ^ 2 / 2) * t ^ 2 / 2) / (1 - y * t) :=
      div_le_div_of_nonneg_left (by positivity) hden hden_le
    calc -(1 / 2 : ℝ) * Real.log (1 + t * lam) + t * lam / 2
        = (1 / 2 : ℝ) * (-Real.log (1 + t * lam) + t * lam) := by ring
      _ ≤ (1 / 2 : ℝ) * ((t * lam) ^ 2 / 2) := hmul
      _ = ((lam ^ 2 / 2) * t ^ 2 / 2) / (1 : ℝ) := by ring
      _ ≤ ((lam ^ 2 / 2) * t ^ 2 / 2) / (1 - y * t) := hdiv
      _ = (lam ^ 2 / 2) * t ^ 2 / (2 * (1 - y * t)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
  · set x : ℝ := -(t * lam)
    have hx0 : 0 ≤ x := neg_nonneg.mpr hu
    have hx1 : x < 1 := by dsimp [x]; linarith
    have hmul := mul_le_mul_of_nonneg_left (Real.neg_log_one_sub_sub_le hx0 hx1)
      (by positivity : (0 : ℝ) ≤ 1 / 2)
    have hdiv : (x ^ 2 / 2) / (2 * (1 - x)) ≤ ((lam ^ 2 / 2) * t ^ 2) / (2 * (1 - y * t)) := by
      have hnum : x ^ 2 / 2 = (lam ^ 2 / 2) * t ^ 2 := by dsimp [x]; ring
      rw [hnum]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by dsimp [x]; linarith)
    calc -(1 / 2 : ℝ) * Real.log (1 + t * lam) + t * lam / 2
        = (1 / 2 : ℝ) * (-Real.log (1 - x) - x) := by
          dsimp [x]; rw [show 1 - -(t * lam) = 1 + t * lam by ring]; ring
      _ ≤ (1 / 2 : ℝ) * (x ^ 2 / (2 * (1 - x))) := hmul
      _ = (x ^ 2 / 2) / (2 * (1 - x)) := by ring
      _ ≤ ((lam ^ 2 / 2) * t ^ 2) / (2 * (1 - y * t)) := hdiv

private lemma integrable_quadLinear_gaussianReal {lam b t : ℝ} (h1 : 0 < 1 + t * lam) :
    Integrable (fun z : ℝ ↦ Real.exp (t * (lam / 2 - lam / 2 * z ^ 2 - √2 * b * z)))
      (gaussianReal 0 1) := by
  set eps : ℝ := (1 + t * lam) / 2
  have heps : 0 < eps := half_pos h1
  set w : ℝ := (-(t * lam) + eps) / 2
  have hw_dom : 2 * (1 : ℝ) * w < 1 := by dsimp [w, eps]; linarith
  have hint_sq : Integrable (fun z : ℝ ↦ Real.exp (w * z ^ 2)) (gaussianReal 0 1) := by
    have hmem := (mem_integrableExpSet_mul_sq_gaussianReal_iff w 1).mpr hw_dom
    simpa [integrableExpSet] using hmem
  refine (hint_sq.const_mul (Real.exp (t * lam / 2 + (t * b) ^ 2 / eps))).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ (√(eps / 2) * z + (√2 * t * b) / (2 * √(eps / 2))) ^ 2 := sq_nonneg _
  have hsqrt_eps : √(eps / 2) ^ 2 = eps / 2 := Real.sq_sqrt (by positivity)
  have hsqrt_ne : √(eps / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hquad : (√(eps / 2) * z + (√2 * t * b) / (2 * √(eps / 2))) ^ 2 =
      (eps / 2) * z ^ 2 + √2 * t * b * z + (t * b) ^ 2 / eps := by
    calc (√(eps / 2) * z + (√2 * t * b) / (2 * √(eps / 2))) ^ 2
        = √(eps / 2) ^ 2 * z ^ 2 +
            (2 * √(eps / 2) * ((√2 * t * b) / (2 * √(eps / 2)))) * z +
            ((√2 * t * b) / (2 * √(eps / 2))) ^ 2 := by ring
      _ = (eps / 2) * z ^ 2 + √2 * t * b * z +
            ((√2) ^ 2 * (t * b) ^ 2) / (4 * √(eps / 2) ^ 2) := by
          have hcross : 2 * √(eps / 2) * ((√2 * t * b) / (2 * √(eps / 2))) = √2 * t * b := by
            field_simp [hsqrt_ne]
          have hpow : ((√2 * t * b) / (2 * √(eps / 2))) ^ 2 =
              ((√2) ^ 2 * (t * b) ^ 2) / (4 * √(eps / 2) ^ 2) := by ring
          rw [hcross, hpow, hsqrt_eps]
      _ = (eps / 2) * z ^ 2 + √2 * t * b * z + (t * b) ^ 2 / eps := by
          rw [hsqrt_eps, Real.sq_sqrt zero_le_two]
          field_simp [heps.ne']
          ring
  have hlin : -(√2 * t * b * z) ≤ (eps / 2) * z ^ 2 + (t * b) ^ 2 / eps := by linarith
  have hrew : (t * lam / 2 + (t * b) ^ 2 / eps) + w * z ^ 2 =
      t * lam / 2 - (t * lam / 2) * z ^ 2 + ((eps / 2) * z ^ 2 + (t * b) ^ 2 / eps) := by
    dsimp [w]; ring
  linarith [show t * (lam / 2 - lam / 2 * z ^ 2 - √2 * b * z) =
      t * lam / 2 - (t * lam / 2) * z ^ 2 + -(√2 * t * b * z) by ring]

/-- **One-dimensional noncentral Gaussian quadratic-linear sub-gamma MGF bound**:
for `z ~ N(0, 1)` and `y ≥ 0` with `lam + y ≥ 0`, the shifted quadratic-linear form
`lam / 2 - lam / 2 * z ^ 2 - √2 * b * z` has a right-tail sub-gamma MGF with variance factor
`lam ^ 2 / 2 + 2 * b ^ 2` and scale parameter `y`. -/
theorem hasSubGammaMGF_quadLinear_gaussianReal {lam b y : ℝ} (hy : 0 ≤ y) (hlam : 0 ≤ lam + y) :
    HasSubGammaMGF (fun z : ℝ ↦ lam / 2 - lam / 2 * z ^ 2 - √2 * b * z)
      (NNReal.mk (lam ^ 2 / 2 + 2 * b ^ 2) (by positivity)) (NNReal.mk y hy)
      (gaussianReal 0 1) := by
  rw [hasSubGammaMGF_iff]
  refine ⟨fun t ht hyt ↦ ?_, fun t ht hyt ↦ ?_⟩
  · have hyt' : y * t < 1 := by simpa using hyt
    have h1_pos : 0 < 1 + t * lam := by nlinarith
    exact integrable_quadLinear_gaussianReal h1_pos
  · have hyt' : y * t < 1 := by simpa using hyt
    have hden : 0 < 1 - y * t := sub_pos.mpr hyt'
    have hden_le : 1 - y * t ≤ 1 := by nlinarith
    have h1_ge : 1 - y * t ≤ 1 + t * lam := by nlinarith
    have h1_pos : 0 < 1 + t * lam := hden.trans_le h1_ge
    rcases eq_or_ne lam 0 with rfl | hlam_ne
    · have hfn : (fun z : ℝ ↦ (0 : ℝ) / 2 - 0 / 2 * z ^ 2 - √2 * b * z) =
          fun z : ℝ ↦ -(√2 * b) * z := by funext z; ring
      rw [hfn]
      have hmgf_eq : mgf (fun z : ℝ ↦ -(√2 * b) * z) (gaussianReal 0 1) t =
          mgf id (gaussianReal 0 1) (-(√2 * b) * t) := by
        simp only [mgf, id_eq]; congr 1; funext z; ring_nf
      rw [hmgf_eq, mgf_id_gaussianReal]
      refine Real.exp_le_exp.mpr ?_
      simp only [NNReal.coe_one, one_mul, zero_mul, zero_add, NNReal.coe_mk,
        zero_pow two_ne_zero, zero_div]
      have hsq_eq : (-(√2 * b) * t) ^ 2 / 2 = b ^ 2 * t ^ 2 := by
        calc (-(√2 * b) * t) ^ 2 / 2
            = ((√2) ^ 2 * b ^ 2 * t ^ 2) / 2 := by ring
          _ = b ^ 2 * t ^ 2 := by rw [Real.sq_sqrt zero_le_two]; ring
      rw [hsq_eq]
      calc b ^ 2 * t ^ 2
          = (2 * b ^ 2) * t ^ 2 / 2 := by ring
        _ ≤ (2 * b ^ 2) * t ^ 2 / (2 * (1 - y * t)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    · set m : ℝ := -(√2 * b / lam)
      set s : ℝ := -(t * lam / 2)
      have hs : s < 2⁻¹ := by dsimp [s]; linarith
      have hm2 : m ^ 2 = 2 * b ^ 2 / lam ^ 2 := by
        dsimp [m]
        rw [neg_sq, div_pow, mul_pow, Real.sq_sqrt zero_le_two]
      have hcomp (z : ℝ) : t * (lam / 2 - lam / 2 * z ^ 2 - √2 * b * z) =
          (t * lam / 2 + t * b ^ 2 / lam) + s * (z - m) ^ 2 := by
        calc t * (lam / 2 - lam / 2 * z ^ 2 - √2 * b * z)
            = t * lam / 2 - (t * lam / 2) * z ^ 2 - t * √2 * b * z := by ring
          _ = (t * lam / 2 + t * b ^ 2 / lam) +
                (s * z ^ 2 - 2 * s * m * z + s * m ^ 2) := by
              rw [hm2]
              dsimp [m, s]
              field_simp [hlam_ne]
              ring
          _ = (t * lam / 2 + t * b ^ 2 / lam) + s * (z - m) ^ 2 := by ring
      have hint_shift : Integrable (fun z : ℝ ↦ Real.exp (s * (z - m) ^ 2)) (gaussianReal 0 1) := by
        have hint0 := integrable_quadLinear_gaussianReal (lam := lam) (b := b) (t := t) h1_pos
        have hrew : (fun z : ℝ ↦ Real.exp (s * (z - m) ^ 2)) =
            fun z : ℝ ↦ Real.exp (-(t * lam / 2 + t * b ^ 2 / lam)) *
              Real.exp (t * (lam / 2 - lam / 2 * z ^ 2 - √2 * b * z)) := by
          funext z; rw [hcomp z, ← Real.exp_add]; congr 1; ring
        rw [hrew]
        exact hint0.const_mul _
      have hmgf_split : mgf (fun z : ℝ ↦ lam / 2 - lam / 2 * z ^ 2 - √2 * b * z)
          (gaussianReal 0 1) t =
          Real.exp (t * lam / 2 + t * b ^ 2 / lam) *
            mgf (fun z : ℝ ↦ (z - m) ^ 2) (gaussianReal 0 1) s := by
        simp only [mgf]
        simp_rw [hcomp, Real.exp_add]
        exact integral_const_mul _ _
      have hmap : (gaussianReal (0 : ℝ) 1).map (fun z : ℝ ↦ z - m) = gaussianReal (-m) 1 := by
        have h : (gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (fun z ↦ -m + z) =
            gaussianReal (0 + -m) 1 := gaussianReal_map_const_add (-m)
        simpa only [zero_add, add_comm (-m), ← sub_eq_add_neg, zero_sub] using h
      have hmgf_shift : mgf (fun z : ℝ ↦ (z - m) ^ 2) (gaussianReal 0 1) s =
          (1 - 2 * s) ^ (-1 / 2 : ℝ) * Real.exp ((-m) ^ 2 * s / (1 - 2 * s)) := by
        have hm := mgf_map (μ := gaussianReal (0 : ℝ) 1) (X := fun x : ℝ ↦ x ^ 2)
          (Y := fun z : ℝ ↦ z - m) (t := s) (by fun_prop) (by fun_prop)
        rw [← mgf_sq_gaussianReal_one (-m) hs, ← hmap]
        exact hm.symm
      have h12s : 1 - 2 * s = 1 + t * lam := by dsimp [s]; ring
      have hm_sq : (-m) ^ 2 = 2 * b ^ 2 / lam ^ 2 := by
        dsimp [m]
        rw [neg_neg, div_pow, mul_pow, Real.sq_sqrt zero_le_two]
      have hcomb : Real.exp (t * lam / 2 + t * b ^ 2 / lam) *
          ((1 - 2 * s) ^ (-1 / 2 : ℝ) * Real.exp ((-m) ^ 2 * s / (1 - 2 * s))) =
          Real.exp ((-(1 / 2 : ℝ) * Real.log (1 + t * lam) + t * lam / 2) +
            b ^ 2 * t ^ 2 / (1 + t * lam)) := by
        rw [h12s, Real.rpow_def_of_pos h1_pos, hm_sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp [s]
        field_simp [hlam_ne, h1_pos.ne']
        ring
      rw [hmgf_split, hmgf_shift, hcomb]
      refine Real.exp_le_exp.mpr ?_
      have hlog := neg_half_log_one_add_add_half_le hy hlam ht hyt'
      have hlin_b : b ^ 2 * t ^ 2 / (1 + t * lam) ≤ (2 * b ^ 2) * t ^ 2 / (2 * (1 - y * t)) := by
        calc b ^ 2 * t ^ 2 / (1 + t * lam)
            ≤ b ^ 2 * t ^ 2 / (1 - y * t) :=
              div_le_div_of_nonneg_left (by positivity) hden h1_ge
          _ = (2 * b ^ 2) * t ^ 2 / (2 * (1 - y * t)) := by
              simp only [div_eq_mul_inv, mul_inv]; ring
      calc (-(1 / 2 : ℝ) * Real.log (1 + t * lam) + t * lam / 2) +
            b ^ 2 * t ^ 2 / (1 + t * lam)
          ≤ (lam ^ 2 / 2) * t ^ 2 / (2 * (1 - y * t)) +
              (2 * b ^ 2) * t ^ 2 / (2 * (1 - y * t)) := add_le_add hlog hlin_b
        _ = ((NNReal.mk (lam ^ 2 / 2 + 2 * b ^ 2) (by positivity) : ℝ≥0) : ℝ) * t ^ 2 /
              (2 * (1 - ((NNReal.mk y hy : ℝ≥0) : ℝ) * t)) := by
            simp only [NNReal.coe_mk]; ring

end ScalarSubGamma

end ProbabilityTheory

/-! ### 3. Sub-gamma MGF for complex Gaussian quadratic-linear forms -/

namespace ProbabilityTheory

section ComplexQuadSubGamma

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma unitary_eigenvalue_add_nonneg {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {y : ℝ}
    (hyM : (y • (1 : Matrix ι ι ℂ) + M).PosSemidef) (i : ι) :
    0 ≤ hM.eigenvalues i + y := by
  let v : ι → ℂ := ⇑(hM.eigenvectorBasis i)
  have hquad : 0 ≤ (star v ⬝ᵥ (y • (1 : Matrix ι ι ℂ) + M) *ᵥ v).re :=
    (Complex.nonneg_iff.mp (hyM.dotProduct_mulVec_nonneg v)).1
  have hv_norm : star v ⬝ᵥ v = 1 := by
    have h1 := (orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal) i i
    simp only [ite_true, EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa only [dotProduct_comm] using h1
  have hMv : M *ᵥ v = (hM.eigenvalues i : ℂ) • v := hM.mulVec_eigenvectorBasis i
  have hmul : (y • (1 : Matrix ι ι ℂ) + M) *ᵥ v = ((y + hM.eigenvalues i : ℝ) : ℂ) • v := by
    ext j
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMv, Pi.add_apply,
      Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_add]
    ring
  rw [hmul, dotProduct_smul, hv_norm, smul_eq_mul, mul_one, Complex.ofReal_re] at hquad
  linarith

private lemma complexQuadForm_coord_eq (d : ℝ) (c : ℂ) (z₁ z₂ : ℝ) :
    d - (star (((√2 : ℝ)⁻¹ : ℂ) * ((z₁ : ℂ) + (z₂ : ℂ) * Complex.I)) *
      ((d : ℂ) * (((√2 : ℝ)⁻¹ : ℂ) * ((z₁ : ℂ) + (z₂ : ℂ) * Complex.I))) +
      2 * (star c * (((√2 : ℝ)⁻¹ : ℂ) * ((z₁ : ℂ) + (z₂ : ℂ) * Complex.I)))).re =
      d / 2 - d / 2 * z₁ ^ 2 - √2 * c.re * z₁ +
        (d / 2 - d / 2 * z₂ ^ 2 - √2 * c.im * z₂) := by
  set r : ℝ := (√2)⁻¹
  have hcoe : ((√2 : ℂ)⁻¹) = (r : ℂ) := by simp [r]
  have hr2 : r ^ 2 = 2⁻¹ := by
    dsimp [r]
    rw [inv_pow, Real.sq_sqrt zero_le_two]
  have h2r : 2 * r = √2 := by
    dsimp [r]
    calc 2 * (√2)⁻¹ = (√2) ^ 2 * (√2)⁻¹ := by rw [Real.sq_sqrt zero_le_two]
      _ = √2 := by
          have hs : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
          field_simp [hs]
  rw [hcoe]
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  linear_combination
    (-d * (z₁ ^ 2 + z₂ ^ 2)) * hr2 - (c.re * z₁ + c.im * z₂) * h2r

private lemma unitary_sum_normSq_vec {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (m : ι → ℂ) :
    ∑ i : ι, Complex.normSq ((Uᴴ *ᵥ m) i) = ∑ i : ι, Complex.normSq (m i) := by
  have hUU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hdot : star (Uᴴ *ᵥ m) ⬝ᵥ (Uᴴ *ᵥ m) = star m ⬝ᵥ m := by
    calc star (Uᴴ *ᵥ m) ⬝ᵥ (Uᴴ *ᵥ m)
        = (star m ᵥ* (Uᴴ)ᴴ) ⬝ᵥ (Uᴴ *ᵥ m) := by rw [Matrix.star_mulVec]
      _ = star m ⬝ᵥ ((Uᴴ)ᴴ *ᵥ (Uᴴ *ᵥ m)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star m ⬝ᵥ ((U * Uᴴ) *ᵥ m) := by
          rw [Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec]
      _ = star m ⬝ᵥ m := by rw [hUU, Matrix.one_mulVec]
  have hre := congrArg Complex.re hdot
  simp only [dotProduct, Complex.re_sum] at hre
  have hnorm (z : ℂ) : (star z * z).re = Complex.normSq z := by
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
    exact (Complex.normSq_eq_norm_sq z).symm
  simp_rw [Pi.star_apply, hnorm] at hre
  exact hre

/-- Nonnegativity of the entrywise Frobenius-linear variance proxy for complex matrices and
vectors. -/
lemma sum_normSq_nonneg {κ : Type*} [Fintype κ] (M : Matrix κ κ ℂ) (m : κ → ℂ) :
    0 ≤ (∑ i, ∑ j, Complex.normSq (M i j)) + 2 * ∑ i, Complex.normSq (m i) :=
  add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _))

/-- **Sub-gamma MGF for complex Gaussian quadratic-linear forms (canonical measure)**:
for a Hermitian matrix `M : Matrix ι ι ℂ`, a vector `m : ι → ℂ`, and `y ≥ 0` such that
`y • 1 + M` is positive semidefinite, under `a ~ CN(0, I)` (`properComplexGaussianMeasure 0 1`),
the random variable `(M.trace).re - (star a ⬝ᵥ M *ᵥ a + 2 * (star m ⬝ᵥ a)).re` satisfies
`HasSubGammaMGF` with variance proxy `∑ i, ∑ j, ‖M i j‖² + 2 * ∑ i, ‖m i‖²` and scale `y`. -/
theorem hasSubGammaMGF_trace_sub_re_quadForm_properComplexGaussian (M : Matrix ι ι ℂ)
    (hM : M.IsHermitian) (m : ι → ℂ) {y : ℝ} (hy : 0 ≤ y)
    (hyM : (y • (1 : Matrix ι ι ℂ) + M).PosSemidef) :
    HasSubGammaMGF
      (fun a : ι → ℂ ↦ (M.trace).re - (star a ⬝ᵥ M *ᵥ a + 2 * (star m ⬝ᵥ a)).re)
      (NNReal.mk ((∑ i, ∑ j, Complex.normSq (M i j)) + 2 * ∑ i, Complex.normSq (m i))
        (sum_normSq_nonneg M m))
      (NNReal.mk y hy) (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) := by
  let U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hM.eigenvectorUnitary.prop
  have hdiag : Uᴴ * M * U = Matrix.diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hM.conjStarAlgAut_star_eigenvectorUnitary
  let tm : ι → ℂ := Uᴴ *ᵥ m
  let toComplex : (ι ⊕ ι → ℝ) → (ι → ℂ) := fun x i ↦
    ((√2 : ℝ)⁻¹ : ℂ) * ((x (Sum.inl i) : ℂ) + (x (Sum.inr i) : ℂ) * Complex.I)
  let phi : (ι ⊕ ι → ℝ) → (ι → ℂ) := fun x ↦ U *ᵥ toComplex x
  let μPi : Measure (ι ⊕ ι → ℝ) := Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1
  have hmap_phi : μPi.map phi = properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) := by
    have hcomp : phi = (fun z : ι → ℂ ↦ U *ᵥ z) ∘ toComplex := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← properComplexGaussianMeasure_zero_one_eq_map_pi,
      properComplexGaussianMeasure_map_unitary hU]
  let lam : ι ⊕ ι → ℝ := Sum.elim hM.eigenvalues hM.eigenvalues
  let b : ι ⊕ ι → ℝ := Sum.elim (fun i ↦ (tm i).re) (fun i ↦ (tm i).im)
  let Xk : (ι ⊕ ι) → (ι ⊕ ι → ℝ) → ℝ := fun k x ↦
    lam k / 2 - lam k / 2 * x k ^ 2 - √2 * b k * x k
  have hindep : iIndepFun Xk μPi := by
    have hcoord : iIndepFun (fun k (x : ι ⊕ ι → ℝ) ↦ x k) μPi :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    exact hcoord.comp (fun k z ↦ lam k / 2 - lam k / 2 * z ^ 2 - √2 * b k * z)
      (fun k ↦ by fun_prop)
  have hXk_sg : ∀ k ∈ (Finset.univ : Finset (ι ⊕ ι)),
      HasSubGammaMGF (Xk k) (NNReal.mk (lam k ^ 2 / 2 + 2 * b k ^ 2) (by positivity))
        (NNReal.mk y hy) μPi := by
    intro k _
    have hlam_k : 0 ≤ lam k + y := by
      rcases k with i | i
      · exact unitary_eigenvalue_add_nonneg hM hyM i
      · exact unitary_eigenvalue_add_nonneg hM hyM i
    have heval : (μPi.map fun f : ι ⊕ ι → ℝ ↦ f k) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : ι ⊕ ι ↦ gaussianReal 0 1) k).map_eq
    have hbase := hasSubGammaMGF_quadLinear_gaussianReal (b := b k) hy hlam_k
    rw [← heval] at hbase
    exact HasSubGammaMGF.of_map
      (X := fun z : ℝ ↦ lam k / 2 - lam k / 2 * z ^ 2 - √2 * b k * z)
      (measurable_pi_apply k).aemeasurable hbase
  have hsum_sg := HasSubGammaMGF.sum_of_iIndepFun hindep hXk_sg
  have hv_eq : (∑ k : ι ⊕ ι, NNReal.mk (lam k ^ 2 / 2 + 2 * b k ^ 2) (by positivity)) =
      NNReal.mk ((∑ i, ∑ j, Complex.normSq (M i j)) + 2 * ∑ i, Complex.normSq (m i))
        (sum_normSq_nonneg M m) := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sum, Fintype.sum_sum_type]
    simp only [NNReal.coe_mk, lam, b, Sum.elim_inl, Sum.elim_inr]
    have htm_norm : ∑ i : ι, Complex.normSq (tm i) = ∑ i : ι, Complex.normSq (m i) :=
      unitary_sum_normSq_vec hU m
    have hM_frob : ∑ i : ι, ∑ j : ι, Complex.normSq (M i j) =
        ∑ i : ι, hM.eigenvalues i ^ 2 := by
      open scoped Matrix.Norms.Frobenius in
      have hf := Matrix.frobenius_norm_sq_conj_unitary U M hU
      rw [hdiag, Matrix.frobenius_norm_sq_eq_sum_normSq,
        Matrix.frobenius_norm_sq_eq_sum_normSq] at hf
      have hdiag_sum :
          ∑ i : ι, ∑ j : ι, Complex.normSq
            (Matrix.diagonal (fun k ↦ (hM.eigenvalues k : ℂ)) i j) =
            ∑ i : ι, hM.eigenvalues i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp [Complex.normSq_ofReal, sq]
        · intro j _ hji
          simp [Matrix.diagonal_apply_ne _ hji.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      linarith
    have halg :
        ∑ x : ι, (hM.eigenvalues x ^ 2 / 2 + 2 * (tm x).re ^ 2) +
          ∑ x : ι, (hM.eigenvalues x ^ 2 / 2 + 2 * (tm x).im ^ 2) =
          (∑ i : ι, hM.eigenvalues i ^ 2) + 2 * ∑ i : ι, Complex.normSq (tm i) := by
      rw [← Finset.sum_add_distrib]
      simp_rw [Complex.normSq_apply, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  have hsup_le : (Finset.univ : Finset (ι ⊕ ι)).sup (fun _ ↦ NNReal.mk y hy) ≤ NNReal.mk y hy :=
    Finset.sup_le fun _ _ ↦ le_rfl
  have hsum_sg' : HasSubGammaMGF (fun x : ι ⊕ ι → ℝ ↦ ∑ k, Xk k x)
      (NNReal.mk ((∑ i, ∑ j, Complex.normSq (M i j)) + 2 * ∑ i, Complex.normSq (m i))
        (sum_normSq_nonneg M m))
      (NNReal.mk y hy) μPi :=
    hv_eq ▸ hsum_sg.mono le_rfl hsup_le
  have hcomp_eq (x : ι ⊕ ι → ℝ) :
      (M.trace).re - (star (phi x) ⬝ᵥ M *ᵥ (phi x) + 2 * (star m ⬝ᵥ phi x)).re =
        ∑ k, Xk k x := by
    dsimp only [phi]
    have htr : (M.trace).re = ∑ i : ι, hM.eigenvalues i := by
      rw [hM.trace_eq_sum_eigenvalues, Complex.re_sum]
      simp
    have hquad_u : star (U *ᵥ toComplex x) ⬝ᵥ M *ᵥ (U *ᵥ toComplex x) =
        ∑ i : ι, (hM.eigenvalues i : ℂ) * (star (toComplex x i) * toComplex x i) := by
      have h1 : star (U *ᵥ toComplex x) ⬝ᵥ M *ᵥ (U *ᵥ toComplex x) =
          star (toComplex x) ⬝ᵥ (Uᴴ * M * U) *ᵥ toComplex x := by
        calc star (U *ᵥ toComplex x) ⬝ᵥ M *ᵥ (U *ᵥ toComplex x)
            = (star (toComplex x) ᵥ* Uᴴ) ⬝ᵥ (M *ᵥ (U *ᵥ toComplex x)) := by
                rw [Matrix.star_mulVec]
          _ = star (toComplex x) ⬝ᵥ (Uᴴ *ᵥ (M *ᵥ (U *ᵥ toComplex x))) :=
                (Matrix.dotProduct_mulVec _ _ _).symm
          _ = star (toComplex x) ⬝ᵥ ((Uᴴ * M * U) *ᵥ toComplex x) := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, hdiag]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
    have hlin_u : star m ⬝ᵥ (U *ᵥ toComplex x) = ∑ i : ι, star (tm i) * toComplex x i := by
      have h1 : star m ⬝ᵥ (U *ᵥ toComplex x) = star (Uᴴ *ᵥ m) ⬝ᵥ toComplex x := by
        calc star m ⬝ᵥ (U *ᵥ toComplex x)
            = (star m ᵥ* U) ⬝ᵥ toComplex x := Matrix.dotProduct_mulVec _ _ _
          _ = (star m ᵥ* (Uᴴ)ᴴ) ⬝ᵥ toComplex x := by rw [Matrix.conjTranspose_conjTranspose]
          _ = star (Uᴴ *ᵥ m) ⬝ᵥ toComplex x := by rw [← Matrix.star_mulVec]
      simpa [tm, dotProduct] using h1
    rw [htr, hquad_u, hlin_u]
    simp only [Complex.add_re, Complex.re_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Fintype.sum_sum_type]
    simp only [Xk, lam, b, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord := complexQuadForm_coord_eq (hM.eigenvalues i) (tm i)
      (x (Sum.inl i)) (x (Sum.inr i))
    have hmul_assoc :
        star (toComplex x i) * ((hM.eigenvalues i : ℂ) * toComplex x i) =
          (hM.eigenvalues i : ℂ) * (star (toComplex x i) * toComplex x i) :=
      mul_left_comm _ _ _
    dsimp [toComplex] at hmul_assoc ⊢
    rw [← hmul_assoc]
    exact hcoord
  have hmeas_obj : Measurable
      (fun a : ι → ℂ ↦ (M.trace).re - (star a ⬝ᵥ M *ᵥ a + 2 * (star m ⬝ᵥ a)).re) :=
    (by fun_prop : Continuous fun a : ι → ℂ ↦
      (M.trace).re - (star a ⬝ᵥ M *ᵥ a + 2 * (star m ⬝ᵥ a)).re).measurable
  rw [← hmap_phi, hasSubGammaMGF_iff]
  refine ⟨fun t ht hct ↦ (integrable_map_measure (by fun_prop) (by fun_prop)).mpr ?_,
    fun t ht hct ↦ ?_⟩
  · simp only [Function.comp_def]
    simp_rw [hcomp_eq]
    exact hsum_sg'.integrable_exp_mul ht hct
  · rw [mgf_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def]
    simp_rw [hcomp_eq]
    exact hsum_sg'.mgf_le ht hct

/-- **Sub-gamma MGF for complex Gaussian quadratic-linear forms (`HasLaw` form)**:
if `a` has law `properComplexGaussianMeasure 0 1` under `P`, `M` is Hermitian, and
`(y • 1 + M).PosSemidef` with `y ≥ 0`, then
`(M.trace).re - (star a ⬝ᵥ M *ᵥ a + 2 * (star m ⬝ᵥ a)).re`
satisfies `HasSubGammaMGF` under `P`. -/
theorem HasLaw.hasSubGammaMGF_trace_sub_re_quadForm_properComplexGaussian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {a : Ω → ι → ℂ}
    (ha : HasLaw a (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P)
    (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (m : ι → ℂ) {y : ℝ} (hy : 0 ≤ y)
    (hyM : (y • (1 : Matrix ι ι ℂ) + M).PosSemidef) :
    HasSubGammaMGF
      (fun ω ↦ (M.trace).re - (star (a ω) ⬝ᵥ M *ᵥ (a ω) + 2 * (star m ⬝ᵥ a ω)).re)
      (NNReal.mk ((∑ i, ∑ j, Complex.normSq (M i j)) + 2 * ∑ i, Complex.normSq (m i))
        (sum_normSq_nonneg M m))
      (NNReal.mk y hy) P := by
  have hbase := ProbabilityTheory.hasSubGammaMGF_trace_sub_re_quadForm_properComplexGaussian
    M hM m hy hyM
  rw [← ha.map_eq] at hbase
  exact HasSubGammaMGF.of_map
    (X := fun z : ι → ℂ ↦
      (M.trace).re - (star z ⬝ᵥ M *ᵥ z + 2 * (star m ⬝ᵥ z)).re)
    ha.aemeasurable hbase

end ComplexQuadSubGamma

end ProbabilityTheory

/-! ### 4. Bechar–Wang–Zhou–So complex Bernstein-type concentration inequalities -/

namespace ProbabilityTheory

section BernsteinBounds

/-- Squared Euclidean norm identity linking entrywise sums, Frobenius norm, and the stacked
vector `[vec M; √2 m]`. -/
theorem norm_stacked_vec_sq_eq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (m : ι → ℂ) :
    ‖WithLp.toLp 2 (Sum.elim M.vec (fun i ↦ (√2 : ℂ) * m i))‖ ^ 2 =
      (∑ i, ∑ j, Complex.normSq (M i j)) + 2 * ∑ i, Complex.normSq (m i) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.vec, ← Complex.normSq_eq_norm_sq, Complex.normSq_mul, Complex.normSq_ofReal,
    Real.mul_self_sqrt zero_le_two, ← Finset.mul_sum]
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm identity linking entrywise squared norms
`(∑ i, ∑ j, Complex.normSq (M i j)) + 2 * ∑ i, Complex.normSq (m i)`
with `‖M‖ ^ 2 + 2 * ∑ i, ‖m i‖ ^ 2`. -/
theorem frobenius_norm_sq_add_two_sum_norm_sq_eq {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (m : ι → ℂ) :
    (∑ i, ∑ j, Complex.normSq (M i j)) + 2 * ∑ i, Complex.normSq (m i) =
      ‖M‖ ^ 2 + 2 * ∑ i, ‖m i‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Complex.normSq_eq_norm_sq]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Complex Gaussian quadratic-linear Bernstein-type inequality (entrywise norm form)**:
for `a ~ CN(0, I)`, Hermitian `M`, vector `m`, real offset `m₀`, outage level `τ ∈ (0, 1]`, and
slack parameters `x, y : ℝ` satisfying
1. `√((∑ i, ∑ j, Complex.normSq (M i j)) + 2 * ∑ i, Complex.normSq (m i)) ≤ x`,
2. `0 ≤ y` and `(y • 1 + M).PosSemidef`,
3. `(M.trace).re - √(2 * Real.log (1 / τ)) * x - Real.log (1 / τ) * y + m₀ ≥ 0`,
we have `1 - τ ≤ P.real {ω | 0 ≤ (star (a ω) ⬝ᵥ M *ᵥ (a ω) + 2 * (star m ⬝ᵥ a ω)).re + m₀}`. -/
theorem HasLaw.measureReal_re_quadForm_ge_of_properComplexGaussian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → ι → ℂ} (ha : HasLaw a (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (m : ι → ℂ) (m₀ : ℝ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {x y : ℝ}
    (hx : √((∑ i, ∑ j, Complex.normSq (M i j)) + 2 * ∑ i, Complex.normSq (m i)) ≤ x)
    (hy0 : 0 ≤ y) (hyM : (y • (1 : Matrix ι ι ℂ) + M).PosSemidef)
    (hm₀ : (M.trace).re - √(2 * Real.log (1 / τ)) * x - Real.log (1 / τ) * y + m₀ ≥ 0) :
    1 - τ ≤ P.real {ω | 0 ≤ (star (a ω) ⬝ᵥ M *ᵥ (a ω) + 2 * (star m ⬝ᵥ a ω)).re + m₀} := by
  have hv0 : 0 ≤ (∑ i, ∑ j, Complex.normSq (M i j)) + 2 * ∑ i, Complex.normSq (m i) :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Complex.normSq_nonneg _)
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _))
  set v : ℝ≥0 :=
    NNReal.mk ((∑ i, ∑ j, Complex.normSq (M i j)) + 2 * ∑ i, Complex.normSq (m i)) hv0
  set c : ℝ≥0 := NNReal.mk y hy0
  set X : Ω → ℝ := fun ω ↦ (M.trace).re - (star (a ω) ⬝ᵥ M *ᵥ (a ω) + 2 * (star m ⬝ᵥ a ω)).re
  have hsg : HasSubGammaMGF X v c P :=
    ha.hasSubGammaMGF_trace_sub_re_quadForm_properComplexGaussian M hM m hy0 hyM
  set s : ℝ := Real.log (1 / τ)
  have hs0 : 0 ≤ s := Real.log_nonneg ((one_le_div hτ0).mpr hτ1)
  have hv_le : √(2 * (v : ℝ) * s) ≤ √(2 * s) * x := by
    rw [show 2 * (v : ℝ) * s = (2 * s) * (v : ℝ) by ring, Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)
  have hquant_le : √(2 * (v : ℝ) * s) + (c : ℝ) * s ≤ (M.trace).re + m₀ := by
    have hc_eq : (c : ℝ) * s = Real.log (1 / τ) * y := mul_comm _ _
    have hsqrt_eq : √(2 * s) * x = √(2 * Real.log (1 / τ)) * x := rfl
    linarith
  set good : Set Ω := {ω | 0 ≤ (star (a ω) ⬝ᵥ M *ᵥ (a ω) + 2 * (star m ⬝ᵥ a ω)).re + m₀}
  set bad : Set Ω := {ω | √(2 * (v : ℝ) * s) + (c : ℝ) * s < X ω}
  have hcompl_sub : goodᶜ ⊆ bad := by
    intro ω hω
    simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    simp only [bad, Set.mem_ofPred_eq, X]
    linarith
  have hgood_meas : NullMeasurableSet good P := by
    obtain ⟨a₀, ha₀_meas, ha₀_ae⟩ := ha.aemeasurable
    let good₀ : Set Ω := {ω | 0 ≤ (star (a₀ ω) ⬝ᵥ M *ᵥ (a₀ ω) + 2 * (star m ⬝ᵥ a₀ ω)).re + m₀}
    have hcont : Continuous fun z : ι → ℂ ↦
        (star z ⬝ᵥ M *ᵥ z + 2 * (star m ⬝ᵥ z)).re + m₀ := by fun_prop
    have hmeas₀ : MeasurableSet good₀ := measurableSet_Ici.preimage (hcont.measurable.comp ha₀_meas)
    refine hmeas₀.nullMeasurableSet.congr ?_
    filter_upwards [ha₀_ae] with ω hω
    simp only [good₀, good, Set.mem_ofPred_eq, hω]
  have hbad_le : P.real bad ≤ τ := by
    refine (hsg.measureReal_gt_quantile_le hs0).trans_eq ?_
    rw [show -s = Real.log τ by dsimp [s]; rw [one_div, Real.log_inv, neg_neg]]
    exact Real.exp_log hτ0
  have hprob : P.real good + P.real goodᶜ = 1 := by
    simpa [measureReal_def] using measureReal_add_measureReal_compl₀ hgood_meas
  have hcompl_le : P.real goodᶜ ≤ τ := (measureReal_mono hcompl_sub).trans hbad_le
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Complex Gaussian quadratic-linear Bernstein-type inequality (Frobenius norm form)**:
for `a ~ CN(0, I)`, Hermitian `M`, vector `m`, real offset `m₀`, outage level `τ ∈ (0, 1]`, and
slack parameters `x, y : ℝ` satisfying `√(‖M‖ ^ 2 + 2 * ∑ i, ‖m i‖ ^ 2) ≤ x`, `0 ≤ y`,
`(y • 1 + M).PosSemidef`, and
`(M.trace).re - √(2 * Real.log (1 / τ)) * x - Real.log (1 / τ) * y + m₀ ≥ 0`,
we have `1 - τ ≤ P.real {ω | 0 ≤ (star (a ω) ⬝ᵥ M *ᵥ (a ω) + 2 * (star m ⬝ᵥ a ω)).re + m₀}`. -/
theorem HasLaw.measureReal_re_quadForm_ge_of_properComplexGaussian_frobenius
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → ι → ℂ} (ha : HasLaw a (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (m : ι → ℂ) (m₀ : ℝ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {x y : ℝ}
    (hx : √(‖M‖ ^ 2 + 2 * ∑ i, ‖m i‖ ^ 2) ≤ x)
    (hy0 : 0 ≤ y) (hyM : (y • (1 : Matrix ι ι ℂ) + M).PosSemidef)
    (hm₀ : (M.trace).re - √(2 * Real.log (1 / τ)) * x - Real.log (1 / τ) * y + m₀ ≥ 0) :
    1 - τ ≤ P.real {ω | 0 ≤ (star (a ω) ⬝ᵥ M *ᵥ (a ω) + 2 * (star m ⬝ᵥ a ω)).re + m₀} :=
  ha.measureReal_re_quadForm_ge_of_properComplexGaussian hM m m₀ hτ0 hτ1
    ((frobenius_norm_sq_add_two_sum_norm_sq_eq M m).symm ▸ hx) hy0 hyM hm₀

/-- **Complex Gaussian quadratic-linear Bernstein-type inequality (stacked vector norm form)**:
for `a ~ CN(0, I)`, Hermitian `M`, vector `m`, real offset `m₀`, outage level `τ ∈ (0, 1]`, and
slack parameters `x, y : ℝ` satisfying
`‖WithLp.toLp 2 (Sum.elim M.vec (fun i ↦ (√2 : ℂ) * m i))‖ ≤ x`, `0 ≤ y`, `(y • 1 + M).PosSemidef`,
and `(M.trace).re - √(2 * Real.log (1 / τ)) * x - Real.log (1 / τ) * y + m₀ ≥ 0`,
we have `1 - τ ≤ P.real {ω | 0 ≤ (star (a ω) ⬝ᵥ M *ᵥ (a ω) + 2 * (star m ⬝ᵥ a ω)).re + m₀}`. -/
theorem HasLaw.measureReal_re_quadForm_ge_of_properComplexGaussian_stacked
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → ι → ℂ} (ha : HasLaw a (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (m : ι → ℂ) (m₀ : ℝ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {x y : ℝ}
    (hx : ‖WithLp.toLp 2 (Sum.elim M.vec (fun i ↦ (√2 : ℂ) * m i))‖ ≤ x)
    (hy0 : 0 ≤ y) (hyM : (y • (1 : Matrix ι ι ℂ) + M).PosSemidef)
    (hm₀ : (M.trace).re - √(2 * Real.log (1 / τ)) * x - Real.log (1 / τ) * y + m₀ ≥ 0) :
    1 - τ ≤ P.real {ω | 0 ≤ (star (a ω) ⬝ᵥ M *ᵥ (a ω) + 2 * (star m ⬝ᵥ a ω)).re + m₀} := by
  have hx' : √((∑ i, ∑ j, Complex.normSq (M i j)) + 2 * ∑ i, Complex.normSq (m i)) ≤ x := by
    rw [← norm_stacked_vec_sq_eq M m, Real.sqrt_sq (norm_nonneg _)]
    exact hx
  exact ha.measureReal_re_quadForm_ge_of_properComplexGaussian hM m m₀ hτ0 hτ1 hx' hy0 hyM hm₀

end BernsteinBounds

/-! ### 5. Non-vacuity and converse-sharpness witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius in
/-- **Non-vacuity witness**: for `ι = Fin 2`, there exist a non-diagonal Hermitian matrix `M`, a
nonzero vector `m`, an outage threshold `τ = exp (-1) ∈ (0, 1]`, and explicit slack parameters
`(x, y, m₀)` jointly satisfying all hypotheses of the complex Bernstein-type inequality and yielding
`1 - τ ≤ P.real {ω | 0 ≤ (star (a ω) ⬝ᵥ M *ᵥ (a ω) + 2 * (star m ⬝ᵥ a ω)).re + m₀}`. -/
theorem exists_nontrivial_complexBernstein_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℂ) (m : Fin 2 → ℂ) (m₀ τ x y : ℝ),
      M.IsHermitian ∧ M ≠ 0 ∧ m ≠ 0 ∧ 0 < τ ∧ τ ≤ 1 ∧
        ‖WithLp.toLp 2 (Sum.elim M.vec (fun i ↦ (√2 : ℂ) * m i))‖ ≤ x ∧
        0 ≤ y ∧ (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) + M).PosSemidef ∧
        (M.trace).re - √(2 * Real.log (1 / τ)) * x - Real.log (1 / τ) * y + m₀ ≥ 0 ∧
        1 - τ ≤ (properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)).real
          {a | 0 ≤ (star a ⬝ᵥ M *ᵥ a + 2 * (star m ⬝ᵥ a)).re + m₀} := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, Complex.I], ![-Complex.I, 2]]
  let m : Fin 2 → ℂ := ![1, -Complex.I]
  have hM_herm : M.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hM_ne : M ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [M] at h00
  have hm_ne : m ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    simp [m] at h0
  have hM_psd : ((0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + M).PosSemidef := by
    rw [zero_smul, zero_add]
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hM_herm, fun v ↦ ?_⟩
    have hquad : star v ⬝ᵥ M *ᵥ v =
        2 * (star (v 0) * v 0 + star (v 1) * v 1) +
          Complex.I * (star (v 0) * v 1 - star (v 1) * v 0) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, M, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply]
      ring
    rw [hquad, Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · simp
      nlinarith [sq_nonneg ((v 0).re + (v 1).im), sq_nonneg ((v 0).re - (v 1).im),
        sq_nonneg ((v 0).im - (v 1).re), sq_nonneg ((v 0).im + (v 1).re)]
    · simp
      ring
  have hstack_le : ‖WithLp.toLp 2 (Sum.elim M.vec (fun i ↦ (√2 : ℂ) * m i))‖ ≤ 4 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_stacked_vec_sq_eq]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    simp only [Fin.sum_univ_two, M, m, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.normSq_I, Complex.normSq_neg]
    norm_num
  have hlaw : HasLaw (id : (Fin 2 → ℂ) → (Fin 2 → ℂ))
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have htr : (M.trace).re = 4 := by
    simp [M, Matrix.trace]
    norm_num
  have hlin : (M.trace).re - √(2 * Real.log (1 / Real.exp (-1))) * 4 -
      Real.log (1 / Real.exp (-1)) * 0 + 6 ≥ 0 := by
    rw [htr, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    have hsqrt2 : √(2 * 1) ≤ 2 := by
      rw [mul_one, Real.sqrt_le_iff]; norm_num
    linarith
  have hprob := hlaw.measureReal_re_quadForm_ge_of_properComplexGaussian_stacked hM_herm m 6
    (Real.exp_pos (-1)) (Real.exp_le_one_iff.mpr (by norm_num)) hstack_le le_rfl hM_psd hlin
  refine ⟨M, m, 6, Real.exp (-1), 4, 0, hM_herm, hM_ne, hm_ne,
    Real.exp_pos (-1), Real.exp_le_one_iff.mpr (by norm_num), hstack_le, le_rfl, hM_psd, hlin, ?_⟩
  simpa using hprob

/-- **Converse-implication sharpness counterexample**: on `ι = Fin 1` with `M = -1`, `m = 0`,
`m₀ = 1`, and `τ = exp (-1) ∈ (0, 1]`, the quadratic outage event
`0 ≤ (star a ⬝ᵥ M *ᵥ a + 2 * (star m ⬝ᵥ a)).re + m₀` holds with probability exact `1 - τ`,
yet no slack pair `(x, y : ℝ)` satisfies the Bernstein-type LMI/SOCP conditions. This witnesses
why only the sufficiency direction (`LMI/SOCP ⇒ outage probability ≥ 1 - τ`) holds in general. -/
theorem exists_complexBernstein_converse_counterexample :
    ∃ (M : Matrix (Fin 1) (Fin 1) ℂ) (m : Fin 1 → ℂ) (m₀ τ : ℝ),
      M.IsHermitian ∧ 0 < τ ∧ τ ≤ 1 ∧
        1 - τ ≤ (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)).real
          {a | 0 ≤ (star a ⬝ᵥ M *ᵥ a + 2 * (star m ⬝ᵥ a)).re + m₀} ∧
        ¬ ∃ (x y : ℝ),
          ‖WithLp.toLp 2 (Sum.elim M.vec (fun i ↦ (√2 : ℂ) * m i))‖ ≤ x ∧
            0 ≤ y ∧ (y • (1 : Matrix (Fin 1) (Fin 1) ℂ) + M).PosSemidef ∧
            (M.trace).re - √(2 * Real.log (1 / τ)) * x - Real.log (1 / τ) * y + m₀ ≥ 0 := by
  let M : Matrix (Fin 1) (Fin 1) ℂ := -(1 : Matrix (Fin 1) (Fin 1) ℂ)
  let m : Fin 1 → ℂ := 0
  let m₀ : ℝ := 1
  let τ : ℝ := Real.exp (-1)
  have hM_herm : M.IsHermitian := (Matrix.isHermitian_one).neg
  have hτ0 : 0 < τ := Real.exp_pos (-1)
  have hτ1 : τ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  let μPi : Measure (Fin 1 ⊕ Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ⊕ Fin 1 ↦ gaussianReal 0 1
  let toC : (Fin 1 ⊕ Fin 1 → ℝ) → (Fin 1 → ℂ) := fun x i ↦
    ((√2 : ℝ)⁻¹ : ℂ) * ((x (Sum.inl i) : ℂ) + (x (Sum.inr i) : ℂ) * Complex.I)
  have hmap : μPi.map toC = properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
    properComplexGaussianMeasure_zero_one_eq_map_pi.symm
  let S : (Fin 1 ⊕ Fin 1 → ℝ) → ℝ := fun x ↦ ∑ k : Fin 1 ⊕ Fin 1, x k ^ 2
  have hlaw_S : HasLaw S (chiSquaredMeasure 2) μPi := by
    have hindep : iIndepFun (fun k (x : Fin 1 ⊕ Fin 1 → ℝ) ↦ x k) μPi :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    have hcard : (Fintype.card (Fin 1 ⊕ Fin 1) : ℝ) = 2 := by norm_num
    simpa only [S, hcard] using iIndepFun.hasLaw_sum_sq_gaussian hindep fun k ↦
      ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval _ k).map_eq⟩
  have hprob_eq : (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)).real
      {a | 0 ≤ (star a ⬝ᵥ M *ᵥ a + 2 * (star m ⬝ᵥ a)).re + m₀} = 1 - τ := by
    let E : Set (Fin 1 → ℂ) := {a | 0 ≤ (star a ⬝ᵥ M *ᵥ a + 2 * (star m ⬝ᵥ a)).re + m₀}
    have hE_meas : MeasurableSet E := by
      have hcont : Continuous fun a : Fin 1 → ℂ ↦
          (star a ⬝ᵥ M *ᵥ a + 2 * (star m ⬝ᵥ a)).re + m₀ := by fun_prop
      exact measurableSet_Ici.preimage hcont.measurable
    have hpre : toC ⁻¹' E = S ⁻¹' Iic 2 := by
      ext x
      have hnsq : Complex.normSq (toC x 0) = (x (Sum.inl 0) ^ 2 + x (Sum.inr 0) ^ 2) / 2 := by
        simp only [toC, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal,
          Real.mul_self_sqrt zero_le_two]
        have him : Complex.normSq ((x (Sum.inl 0) : ℂ) + (x (Sum.inr 0) : ℂ) * Complex.I) =
            x (Sum.inl 0) ^ 2 + x (Sum.inr 0) ^ 2 := by
          simp [Complex.normSq_apply]; ring
        rw [him]
        ring
      have hquad_eval :
          (star (toC x) ⬝ᵥ M *ᵥ toC x + 2 * (star m ⬝ᵥ toC x)).re + m₀ =
            1 - (x (Sum.inl 0) ^ 2 + x (Sum.inr 0) ^ 2) / 2 := by
        have hterm : star (toC x) ⬝ᵥ M *ᵥ toC x + 2 * (star m ⬝ᵥ toC x) =
            -(star (toC x 0) * toC x 0) := by
          simp [M, m, dotProduct, Matrix.mulVec]
        rw [hterm, Complex.neg_re, Complex.star_def, Complex.conj_mul']
        norm_cast
        rw [← Complex.normSq_eq_norm_sq, hnsq]
        simp [m₀]; ring
      simp only [Set.mem_preimage, Set.mem_Iic, E, Set.mem_ofPred_eq, hquad_eval, S,
        Fintype.sum_sum_type, Fin.sum_univ_one]
      constructor <;> intro h <;> linarith
    let _ : IsProbabilityMeasure (expMeasure (1 / 2 : ℝ)) :=
      isProbabilityMeasure_expMeasure (by positivity)
    rw [← hmap, measureReal_def, Measure.map_apply (by fun_prop) hE_meas, hpre,
      ← Measure.map_apply (by fun_prop) measurableSet_Iic, hlaw_S.map_eq, chiSquaredMeasure_two]
    have hcdf := cdf_expMeasure_eq (r := (1 / 2 : ℝ)) (by positivity) 2
    rw [cdf_eq_real, measureReal_def] at hcdf
    simpa [τ] using hcdf
  refine ⟨M, m, m₀, τ, hM_herm, hτ0, hτ1, hprob_eq.ge, ?_⟩
  rintro ⟨x, y, hx, hy0, hyM, hm₀⟩
  have hx1 : 1 ≤ x := by
    have hsq : 1 ≤ ‖WithLp.toLp 2 (Sum.elim M.vec (fun i ↦ (√2 : ℂ) * m i))‖ ^ 2 := by
      rw [norm_stacked_vec_sq_eq]
      simp [M, m]
    have h1 : 1 ≤ ‖WithLp.toLp 2 (Sum.elim M.vec (fun i ↦ (√2 : ℂ) * m i))‖ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (Sum.elim M.vec (fun i ↦ (√2 : ℂ) * m i)))]
    linarith
  have hy1 : 1 ≤ y := by
    have hquad := hyM.dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℂ))
    have hre := (Complex.nonneg_iff.mp hquad).1
    simp [M, dotProduct, Matrix.mulVec] at hre
    linarith
  have hlog1 : Real.log (1 / τ) = 1 := by
    dsimp [τ]
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have htr : (M.trace).re = -1 := by
    simp [M, Matrix.trace]
  rw [htr, hlog1, mul_one, one_mul] at hm₀
  dsimp [m₀] at hm₀
  have hsqrt2 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
  have hx_pos : 0 < x := by linarith
  nlinarith

end Witnesses

end ProbabilityTheory
