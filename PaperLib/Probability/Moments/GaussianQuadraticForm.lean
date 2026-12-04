module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Moments and Variance of Gaussian Quadratic Forms

This module establishes univariate raw third and fourth non-central moments of real Gaussian
distributions, second and fourth norm-moment formulas for complex additive white Gaussian noise
perturbations, and integrability, expectation, variance, and second moment formulas for quadratic
forms of independent heteroscedastic non-centered real Gaussian vectors.

## Main declarations

- `ProbabilityTheory.integral_pow_three_gaussianReal_noncentral`:
  raw third moment `∫ x, x ^ 3 ∂gaussianReal μ v = μ ^ 3 + 3 * μ * v`.
- `ProbabilityTheory.integral_pow_four_gaussianReal_zero`,
  `ProbabilityTheory.integral_pow_four_gaussianReal_noncentral`:
  raw fourth moments of centered and general real Gaussian distributions.
- `ProbabilityTheory.integral_normSq_add_complexGaussian`,
  `ProbabilityTheory.integral_normPowFour_add_complexGaussian`:
  second and fourth norm moments of `z + w` for `z ∈ L²` (resp. `z ∈ L⁴`) independent of
  centered complex Gaussian noise `w` (requiring only marginal `N(0, v / 2)` real and imaginary
  parts for the second moment, and independent components for the fourth moment).
- `ProbabilityTheory.integrable_dotProduct_mulVec_gaussian`,
  `ProbabilityTheory.integrable_sq_dotProduct_mulVec_gaussian`:
  integrability and square-integrability of quadratic forms `X ⬝ᵥ (A *ᵥ X)` for heteroscedastic
  Gaussian coordinates.
- `ProbabilityTheory.integral_dotProduct_mulVec_gaussian`,
  `ProbabilityTheory.variance_dotProduct_mulVec_gaussian`,
  `ProbabilityTheory.integral_sq_dotProduct_mulVec_gaussian`:
  trace formulas for the expectation, variance, and second moment of `X ⬝ᵥ (A *ᵥ X)`.
-/

public section

open MeasureTheory Matrix Finset
open scoped NNReal ENNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Univariate Non-Central Real Gaussian Moments -/

section UnivariateGaussianMoments

private lemma integrable_sub_pow_gaussianReal (μ : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ (x - μ) ^ k) (gaussianReal μ v) := by
  have h0 : Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 v) :=
    TauCeti.integrable_pow_gaussianReal 0 v k
  have hmap : (gaussianReal μ v).map (fun x : ℝ ↦ x - μ) = gaussianReal 0 v := by
    simpa using gaussianReal_map_sub_const (μ := μ) (v := v) μ
  rw [← hmap] at h0
  exact (integrable_map_measure h0.aestronglyMeasurable (by fun_prop)).mp h0

private lemma integral_sub_pow_odd_gaussianReal (μ : ℝ) (v : ℝ≥0) (n : ℕ) :
    ∫ x : ℝ, (x - μ) ^ (2 * n + 1) ∂gaussianReal μ v = 0 := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal μ v n
  simpa only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal] using h

/-- The raw third moment of `gaussianReal μ v` is `μ ^ 3 + 3 * μ * v`. -/
theorem integral_pow_three_gaussianReal_noncentral (μ : ℝ) (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 3 ∂gaussianReal μ v = μ ^ 3 + 3 * μ * (v : ℝ) := by
  have hexp : (fun x : ℝ ↦ x ^ 3) =
      fun x ↦ ((x - μ) ^ 3 + 3 * μ * (x - μ) ^ 2) + (3 * μ ^ 2 * (x - μ) + μ ^ 3) := by
    ext x
    ring
  have h1 : Integrable (fun x : ℝ ↦ (x - μ) ^ 3) (gaussianReal μ v) :=
    integrable_sub_pow_gaussianReal μ v 3
  have h2 : Integrable (fun x : ℝ ↦ 3 * μ * (x - μ) ^ 2) (gaussianReal μ v) :=
    (integrable_sub_pow_gaussianReal μ v 2).const_mul _
  have h3 : Integrable (fun x : ℝ ↦ 3 * μ ^ 2 * (x - μ)) (gaussianReal μ v) := by
    simpa only [pow_one] using (integrable_sub_pow_gaussianReal μ v 1).const_mul (3 * μ ^ 2)
  have h4 : Integrable (fun _ : ℝ ↦ μ ^ 3) (gaussianReal μ v) := integrable_const _
  rw [hexp, integral_add (h1.fun_add h2) (h3.fun_add h4), integral_add h1 h2, integral_add h3 h4,
    integral_const_mul, integral_const_mul, integral_const]
  have hm1 : ∫ x : ℝ, (x - μ) ^ 1 ∂gaussianReal μ v = 0 :=
    integral_sub_pow_odd_gaussianReal μ v 0
  have hm2 : ∫ x : ℝ, (x - μ) ^ 2 ∂gaussianReal μ v = (v : ℝ) := by
    simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal μ v 1
  have hm3 : ∫ x : ℝ, (x - μ) ^ 3 ∂gaussianReal μ v = 0 :=
    integral_sub_pow_odd_gaussianReal μ v 1
  simp only [pow_one] at hm1
  rw [hm3, hm2, hm1]
  simp only [probReal_univ, one_smul]
  ring

/-- The raw fourth moment of a centered real Gaussian `gaussianReal 0 v` is `3 * v ^ 2`. -/
theorem integral_pow_four_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  simpa only [sub_zero] using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v

/-- The raw fourth moment of `gaussianReal μ v` is `μ ^ 4 + 6 * μ ^ 2 * v + 3 * v ^ 2`. -/
theorem integral_pow_four_gaussianReal_noncentral (μ : ℝ) (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal μ v = μ ^ 4 + 6 * μ ^ 2 * (v : ℝ) + 3 * (v : ℝ) ^ 2 := by
  have hexp : (fun x : ℝ ↦ x ^ 4) =
      fun x ↦ (((x - μ) ^ 4 + 4 * μ * (x - μ) ^ 3) + 6 * μ ^ 2 * (x - μ) ^ 2) +
        (4 * μ ^ 3 * (x - μ) + μ ^ 4) := by
    ext x
    ring
  have h1 : Integrable (fun x : ℝ ↦ (x - μ) ^ 4) (gaussianReal μ v) :=
    integrable_sub_pow_gaussianReal μ v 4
  have h2 : Integrable (fun x : ℝ ↦ 4 * μ * (x - μ) ^ 3) (gaussianReal μ v) :=
    (integrable_sub_pow_gaussianReal μ v 3).const_mul _
  have h3 : Integrable (fun x : ℝ ↦ 6 * μ ^ 2 * (x - μ) ^ 2) (gaussianReal μ v) :=
    (integrable_sub_pow_gaussianReal μ v 2).const_mul _
  have h4 : Integrable (fun x : ℝ ↦ 4 * μ ^ 3 * (x - μ)) (gaussianReal μ v) := by
    simpa only [pow_one] using (integrable_sub_pow_gaussianReal μ v 1).const_mul (4 * μ ^ 3)
  have h5 : Integrable (fun _ : ℝ ↦ μ ^ 4) (gaussianReal μ v) := integrable_const _
  rw [hexp, integral_add ((h1.fun_add h2).fun_add h3) (h4.fun_add h5),
    integral_add (h1.fun_add h2) h3, integral_add h1 h2, integral_add h4 h5,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
  have hm1 : ∫ x : ℝ, (x - μ) ^ 1 ∂gaussianReal μ v = 0 :=
    integral_sub_pow_odd_gaussianReal μ v 0
  have hm2 : ∫ x : ℝ, (x - μ) ^ 2 ∂gaussianReal μ v = (v : ℝ) := by
    simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal μ v 1
  have hm3 : ∫ x : ℝ, (x - μ) ^ 3 ∂gaussianReal μ v = 0 :=
    integral_sub_pow_odd_gaussianReal μ v 1
  have hm4 : ∫ x : ℝ, (x - μ) ^ 4 ∂gaussianReal μ v = 3 * (v : ℝ) ^ 2 :=
    TauCeti.Probability.integral_sub_pow_four_gaussianReal μ v
  simp only [pow_one] at hm1
  rw [hm4, hm3, hm2, hm1]
  simp only [probReal_univ, one_smul]
  ring

end UnivariateGaussianMoments

/-! ### Complex Additive White Gaussian Noise Moment Perturbations -/

section ComplexAWGNMoments

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := by
  refine ⟨?_⟩
  have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  rw [h4, ENNReal.mul_inv (by simp) (by simp), ← two_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

private lemma memLp_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P)
    (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp X p P :=
  hX.memLp (memLp_id_gaussianReal' p hp)

private lemma integrable_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) : Integrable X P :=
  (memLp_of_hasLaw_gaussianReal hX 1 (by simp)).integrable le_rfl

private lemma integral_eq_zero_of_hasLaw_gaussianReal_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, X ω ∂P = 0 := by
  rw [hX.integral_eq, integral_id_gaussianReal]

private lemma integral_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) :
    ∫ ω, X ω ^ 2 ∂P = (v : ℝ) + μ ^ 2 := by
  have hcomp : ∫ ω, X ω ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂gaussianReal μ v :=
    hX.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  rw [hcomp, TauCeti.Probability.integral_sq_gaussianReal]

private lemma integral_pow_three_of_hasLaw_gaussianReal_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, X ω ^ 3 ∂P = 0 := by
  have hcomp : ∫ ω, X ω ^ 3 ∂P = ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 v :=
    hX.integral_comp (f := fun x : ℝ ↦ x ^ 3) (by fun_prop)
  rw [hcomp, integral_pow_three_gaussianReal_noncentral]
  ring

private lemma integral_pow_four_of_hasLaw_gaussianReal_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, X ω ^ 4 ∂P = 3 * (v : ℝ) ^ 2 := by
  have hcomp : ∫ ω, X ω ^ 4 ∂P = ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v :=
    hX.integral_comp (f := fun x : ℝ ↦ x ^ 4) (by fun_prop)
  rw [hcomp, integral_pow_four_gaussianReal_zero]

private lemma memLp_re_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {z : Ω → ℂ}
    {p : ℝ≥0∞} (hz : MemLp z p P) : MemLp (fun ω ↦ (z ω).re) p P :=
  Complex.reCLM.comp_memLp' hz

private lemma memLp_im_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {z : Ω → ℂ}
    {p : ℝ≥0∞} (hz : MemLp z p P) : MemLp (fun ω ↦ (z ω).im) p P :=
  Complex.imCLM.comp_memLp' hz

private lemma integrable_comp_mul_comp_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z w : Ω → ℂ} (hind : IndepFun z w P) {φ ψ : ℂ → ℝ} (hφ : Continuous φ)
    (hψ : Continuous ψ) (hφ_int : Integrable (fun ω ↦ φ (z ω)) P)
    (hψ_int : Integrable (fun ω ↦ ψ (w ω)) P) :
    Integrable (fun ω ↦ φ (z ω) * ψ (w ω)) P ∧
      ∫ ω, φ (z ω) * ψ (w ω) ∂P = (∫ ω, φ (z ω) ∂P) * ∫ ω, ψ (w ω) ∂P := by
  have hind' : (fun ω ↦ φ (z ω)) ⟂ᵢ[P] (fun ω ↦ ψ (w ω)) :=
    hind.comp hφ.measurable hψ.measurable
  exact ⟨hind'.integrable_mul hφ_int hψ_int,
    hind'.integral_fun_mul_eq_mul_integral hφ_int.aestronglyMeasurable
      hψ_int.aestronglyMeasurable⟩

/-- Second norm moment of `z + w` for `z ∈ L²(P)` independent of complex noise `w` whose real and
imaginary parts each have marginal law `gaussianReal 0 (v / 2)` (independence between the real and
imaginary parts of `w` is not required here, unlike in
`integral_normPowFour_add_complexGaussian`). -/
theorem integral_normSq_add_complexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {z w : Ω → ℂ} {v : ℝ≥0}
    (hz : MemLp z 2 P)
    (hw_re : HasLaw (fun ω ↦ (w ω).re) (gaussianReal 0 (v / 2)) P)
    (hw_im : HasLaw (fun ω ↦ (w ω).im) (gaussianReal 0 (v / 2)) P)
    (hind : IndepFun z w P) :
    ∫ ω, ‖z ω + w ω‖ ^ 2 ∂P = (∫ ω, ‖z ω‖ ^ 2 ∂P) + (v : ℝ) := by
  have hz_re : Integrable (fun ω ↦ (z ω).re) P := (memLp_re_of_memLp hz).integrable one_le_two
  have hz_im : Integrable (fun ω ↦ (z ω).im) P := (memLp_im_of_memLp hz).integrable one_le_two
  have hw_re_int : Integrable (fun ω ↦ (w ω).re) P := integrable_of_hasLaw_gaussianReal hw_re
  have hw_im_int : Integrable (fun ω ↦ (w ω).im) P := integrable_of_hasLaw_gaussianReal hw_im
  have hw_re_sq : Integrable (fun ω ↦ (w ω).re ^ 2) P :=
    (memLp_of_hasLaw_gaussianReal hw_re 2 (by simp)).integrable_sq
  have hw_im_sq : Integrable (fun ω ↦ (w ω).im ^ 2) P :=
    (memLp_of_hasLaw_gaussianReal hw_im 2 (by simp)).integrable_sq
  have hz_sq : Integrable (fun ω ↦ ‖z ω‖ ^ 2) P := hz.integrable_norm_pow'
  have hc1 := integrable_comp_mul_comp_of_indepFun hind Complex.continuous_re
    Complex.continuous_re hz_re hw_re_int
  have hc2 := integrable_comp_mul_comp_of_indepFun hind Complex.continuous_im
    Complex.continuous_im hz_im hw_im_int
  have hexp : (fun ω ↦ ‖z ω + w ω‖ ^ 2) = fun ω ↦
      (‖z ω‖ ^ 2 + ((w ω).re ^ 2 + (w ω).im ^ 2)) +
        2 * ((z ω).re * (w ω).re + (z ω).im * (w ω).im) := by
    ext ω
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  rw [hexp]
  have h_add₁ : ∫ ω, (‖z ω‖ ^ 2 + ((w ω).re ^ 2 + (w ω).im ^ 2)) +
      2 * ((z ω).re * (w ω).re + (z ω).im * (w ω).im) ∂P =
      (∫ ω, ‖z ω‖ ^ 2 + ((w ω).re ^ 2 + (w ω).im ^ 2) ∂P) +
        ∫ ω, 2 * ((z ω).re * (w ω).re + (z ω).im * (w ω).im) ∂P :=
    integral_add (hz_sq.add (hw_re_sq.add hw_im_sq)) ((hc1.1.add hc2.1).const_mul 2)
  have h_add₂ : ∫ ω, ‖z ω‖ ^ 2 + ((w ω).re ^ 2 + (w ω).im ^ 2) ∂P =
      (∫ ω, ‖z ω‖ ^ 2 ∂P) + ∫ ω, (w ω).re ^ 2 + (w ω).im ^ 2 ∂P :=
    integral_add hz_sq (hw_re_sq.add hw_im_sq)
  have h_add₃ : ∫ ω, (w ω).re ^ 2 + (w ω).im ^ 2 ∂P =
      (∫ ω, (w ω).re ^ 2 ∂P) + ∫ ω, (w ω).im ^ 2 ∂P :=
    integral_add hw_re_sq hw_im_sq
  have h_add₄ : ∫ ω, (z ω).re * (w ω).re + (z ω).im * (w ω).im ∂P =
      (∫ ω, (z ω).re * (w ω).re ∂P) + ∫ ω, (z ω).im * (w ω).im ∂P :=
    integral_add hc1.1 hc2.1
  rw [h_add₁, h_add₂, h_add₃, integral_const_mul, h_add₄, hc1.2, hc2.2,
    integral_eq_zero_of_hasLaw_gaussianReal_zero hw_re,
    integral_eq_zero_of_hasLaw_gaussianReal_zero hw_im,
    integral_sq_of_hasLaw_gaussianReal hw_re, integral_sq_of_hasLaw_gaussianReal hw_im]
  have hv2 : ((v / 2 : ℝ≥0) : ℝ) = (v : ℝ) / 2 := by push_cast; ring
  rw [hv2]
  ring

/-- Fourth norm moment of `z + w` for `z ∈ L⁴(P)` independent of centered circularly symmetric
complex Gaussian noise `w` with independent real and imaginary parts of variance `v / 2`. -/
theorem integral_normPowFour_add_complexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {z w : Ω → ℂ} {v : ℝ≥0}
    (hz : MemLp z 4 P)
    (hw_re : HasLaw (fun ω ↦ (w ω).re) (gaussianReal 0 (v / 2)) P)
    (hw_im : HasLaw (fun ω ↦ (w ω).im) (gaussianReal 0 (v / 2)) P)
    (hind : IndepFun z w P)
    (hw_ind : IndepFun (fun ω ↦ (w ω).re) (fun ω ↦ (w ω).im) P) :
    ∫ ω, ‖z ω + w ω‖ ^ 4 ∂P =
      (∫ ω, ‖z ω‖ ^ 4 ∂P) + 4 * (v : ℝ) * (∫ ω, ‖z ω‖ ^ 2 ∂P) + 2 * (v : ℝ) ^ 2 := by
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hz_re4 : MemLp (fun ω ↦ (z ω).re) 4 P := memLp_re_of_memLp hz
  have hz_im4 : MemLp (fun ω ↦ (z ω).im) 4 P := memLp_im_of_memLp hz
  have hz_re2 : MemLp (fun ω ↦ (z ω).re) 2 P := hz_re4.mono_exponent (by norm_num)
  have hz_im2 : MemLp (fun ω ↦ (z ω).im) 2 P := hz_im4.mono_exponent (by norm_num)
  have hz_re_int : Integrable (fun ω ↦ (z ω).re) P := hz_re2.integrable one_le_two
  have hz_im_int : Integrable (fun ω ↦ (z ω).im) P := hz_im2.integrable one_le_two
  have hz_normSq2 : MemLp (fun ω ↦ ‖z ω‖ ^ 2) 2 P := by
    have hmul : MemLp (fun ω ↦ ‖z ω‖ * ‖z ω‖) 2 P := hz.norm.fun_mul hz.norm
    simpa only [← sq] using hmul
  have hz_normSq_int : Integrable (fun ω ↦ ‖z ω‖ ^ 2) P := hz_normSq2.integrable one_le_two
  have hz_normPow4_int : Integrable (fun ω ↦ ‖z ω‖ ^ 4) P := by
    simpa only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul] using hz_normSq2.integrable_sq
  have hz_re_sq_int : Integrable (fun ω ↦ (z ω).re ^ 2) P := hz_re2.integrable_sq
  have hz_im_sq_int : Integrable (fun ω ↦ (z ω).im ^ 2) P := hz_im2.integrable_sq
  have hz_re_im_int : Integrable (fun ω ↦ (z ω).re * (z ω).im) P :=
    (hz_re2.fun_mul hz_im2).integrable le_rfl
  have hz_normSq_re_int : Integrable (fun ω ↦ ‖z ω‖ ^ 2 * (z ω).re) P :=
    (hz_normSq2.fun_mul hz_re2).integrable le_rfl
  have hz_normSq_im_int : Integrable (fun ω ↦ ‖z ω‖ ^ 2 * (z ω).im) P :=
    (hz_normSq2.fun_mul hz_im2).integrable le_rfl
  have hw_re4 : MemLp (fun ω ↦ (w ω).re) 4 P := memLp_of_hasLaw_gaussianReal hw_re 4 (by simp)
  have hw_im4 : MemLp (fun ω ↦ (w ω).im) 4 P := memLp_of_hasLaw_gaussianReal hw_im 4 (by simp)
  have hw_re2 : MemLp (fun ω ↦ (w ω).re) 2 P := hw_re4.mono_exponent (by norm_num)
  have hw_im2 : MemLp (fun ω ↦ (w ω).im) 2 P := hw_im4.mono_exponent (by norm_num)
  have hw_re_int : Integrable (fun ω ↦ (w ω).re) P := hw_re2.integrable one_le_two
  have hw_im_int : Integrable (fun ω ↦ (w ω).im) P := hw_im2.integrable one_le_two
  have hw_re_sq2 : MemLp (fun ω ↦ (w ω).re ^ 2) 2 P := by
    simpa only [← sq] using hw_re4.fun_mul hw_re4
  have hw_im_sq2 : MemLp (fun ω ↦ (w ω).im ^ 2) 2 P := by
    simpa only [← sq] using hw_im4.fun_mul hw_im4
  have hw_re_sq_int : Integrable (fun ω ↦ (w ω).re ^ 2) P := hw_re2.integrable_sq
  have hw_im_sq_int : Integrable (fun ω ↦ (w ω).im ^ 2) P := hw_im2.integrable_sq
  have hw_re_p4_int : Integrable (fun ω ↦ (w ω).re ^ 4) P := by
    simpa only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul] using hw_re_sq2.integrable_sq
  have hw_im_p4_int : Integrable (fun ω ↦ (w ω).im ^ 4) P := by
    simpa only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul] using hw_im_sq2.integrable_sq
  have hw_ind_re_im :
      Integrable (fun ω ↦ (w ω).re * (w ω).im) P ∧
        ∫ ω, (w ω).re * (w ω).im ∂P = 0 := by
    refine ⟨hw_ind.integrable_mul hw_re_int hw_im_int, ?_⟩
    rw [hw_ind.integral_fun_mul_eq_mul_integral hw_re_int.aestronglyMeasurable
      hw_im_int.aestronglyMeasurable, integral_eq_zero_of_hasLaw_gaussianReal_zero hw_re]
    simp
  have hw_ind_sq_sq :
      Integrable (fun ω ↦ (w ω).re ^ 2 * (w ω).im ^ 2) P ∧
        ∫ ω, (w ω).re ^ 2 * (w ω).im ^ 2 ∂P = ((v / 2 : ℝ≥0) : ℝ) ^ 2 := by
    have hsq_ind : (fun ω ↦ (w ω).re ^ 2) ⟂ᵢ[P] (fun ω ↦ (w ω).im ^ 2) :=
      hw_ind.comp (continuous_pow 2).measurable (continuous_pow 2).measurable
    refine ⟨hsq_ind.integrable_mul hw_re_sq_int hw_im_sq_int, ?_⟩
    rw [hsq_ind.integral_fun_mul_eq_mul_integral hw_re_sq_int.aestronglyMeasurable
      hw_im_sq_int.aestronglyMeasurable, integral_sq_of_hasLaw_gaussianReal hw_re,
      integral_sq_of_hasLaw_gaussianReal hw_im]
    ring
  have hw_re_im_sq :
      Integrable (fun ω ↦ (w ω).re * (w ω).im ^ 2) P ∧
        ∫ ω, (w ω).re * (w ω).im ^ 2 ∂P = 0 := by
    have h_ind : (fun ω ↦ (w ω).re) ⟂ᵢ[P] (fun ω ↦ (w ω).im ^ 2) :=
      hw_ind.comp measurable_id (continuous_pow 2).measurable
    refine ⟨h_ind.integrable_mul hw_re_int hw_im_sq_int, ?_⟩
    rw [h_ind.integral_fun_mul_eq_mul_integral hw_re_int.aestronglyMeasurable
      hw_im_sq_int.aestronglyMeasurable, integral_eq_zero_of_hasLaw_gaussianReal_zero hw_re]
    simp
  have hw_re_sq_im :
      Integrable (fun ω ↦ (w ω).re ^ 2 * (w ω).im) P ∧
        ∫ ω, (w ω).re ^ 2 * (w ω).im ∂P = 0 := by
    have h_ind : (fun ω ↦ (w ω).re ^ 2) ⟂ᵢ[P] (fun ω ↦ (w ω).im) :=
      hw_ind.comp (continuous_pow 2).measurable measurable_id
    refine ⟨h_ind.integrable_mul hw_re_sq_int hw_im_int, ?_⟩
    rw [h_ind.integral_fun_mul_eq_mul_integral hw_re_sq_int.aestronglyMeasurable
      hw_im_int.aestronglyMeasurable, integral_eq_zero_of_hasLaw_gaussianReal_zero hw_im]
    simp
  have hw_re_p3_int : Integrable (fun ω ↦ (w ω).re ^ 3) P := by
    have h3 : (fun ω ↦ (w ω).re ^ 3) = fun ω ↦ (w ω).re * (w ω).re ^ 2 := by
      ext ω; ring
    rw [h3]
    exact (hw_re2.fun_mul hw_re_sq2).integrable le_rfl
  have hw_im_p3_int : Integrable (fun ω ↦ (w ω).im ^ 3) P := by
    have h3 : (fun ω ↦ (w ω).im ^ 3) = fun ω ↦ (w ω).im * (w ω).im ^ 2 := by
      ext ω; ring
    rw [h3]
    exact (hw_im2.fun_mul hw_im_sq2).integrable le_rfl
  have hw_re_normSq :
      Integrable (fun ω ↦ (w ω).re ^ 3 + (w ω).re * (w ω).im ^ 2) P ∧
        ∫ ω, (w ω).re ^ 3 + (w ω).re * (w ω).im ^ 2 ∂P = 0 := by
    refine ⟨hw_re_p3_int.fun_add hw_re_im_sq.1, ?_⟩
    have h := integral_add hw_re_p3_int hw_re_im_sq.1
    rw [h, integral_pow_three_of_hasLaw_gaussianReal_zero hw_re, hw_re_im_sq.2, add_zero]
  have hw_im_normSq :
      Integrable (fun ω ↦ (w ω).re ^ 2 * (w ω).im + (w ω).im ^ 3) P ∧
        ∫ ω, (w ω).re ^ 2 * (w ω).im + (w ω).im ^ 3 ∂P = 0 := by
    refine ⟨hw_re_sq_im.1.fun_add hw_im_p3_int, ?_⟩
    have h := integral_add hw_re_sq_im.1 hw_im_p3_int
    rw [h, hw_re_sq_im.2, integral_pow_three_of_hasLaw_gaussianReal_zero hw_im, zero_add]
  have hW4_int :
      Integrable (fun ω ↦ (w ω).re ^ 4 + 2 * ((w ω).re ^ 2 * (w ω).im ^ 2) +
        (w ω).im ^ 4) P :=
    (hw_re_p4_int.fun_add (hw_ind_sq_sq.1.const_mul 2)).fun_add hw_im_p4_int
  have hW4_val :
      ∫ ω, (w ω).re ^ 4 + 2 * ((w ω).re ^ 2 * (w ω).im ^ 2) + (w ω).im ^ 4 ∂P =
        8 * ((v / 2 : ℝ≥0) : ℝ) ^ 2 := by
    have h1 := integral_add (hw_re_p4_int.fun_add (hw_ind_sq_sq.1.const_mul 2)) hw_im_p4_int
    have h2 := integral_add hw_re_p4_int (hw_ind_sq_sq.1.const_mul 2)
    rw [h1, h2, integral_const_mul, integral_pow_four_of_hasLaw_gaussianReal_zero hw_re,
      hw_ind_sq_sq.2, integral_pow_four_of_hasLaw_gaussianReal_zero hw_im]
    ring
  have ht1 := integrable_comp_mul_comp_of_indepFun hind
    (φ := fun x : ℂ ↦ x.re ^ 2) (ψ := fun x : ℂ ↦ x.re ^ 2)
    (by fun_prop) (by fun_prop) hz_re_sq_int hw_re_sq_int
  have ht2 := integrable_comp_mul_comp_of_indepFun hind
    (φ := fun x : ℂ ↦ x.re * x.im) (ψ := fun x : ℂ ↦ x.re * x.im)
    (by fun_prop) (by fun_prop) hz_re_im_int hw_ind_re_im.1
  have ht3 := integrable_comp_mul_comp_of_indepFun hind
    (φ := fun x : ℂ ↦ x.im ^ 2) (ψ := fun x : ℂ ↦ x.im ^ 2)
    (by fun_prop) (by fun_prop) hz_im_sq_int hw_im_sq_int
  have ht4 := integrable_comp_mul_comp_of_indepFun hind
    (φ := fun x : ℂ ↦ ‖x‖ ^ 2) (ψ := fun x : ℂ ↦ x.re ^ 2 + x.im ^ 2)
    (by fun_prop) (by fun_prop) hz_normSq_int (hw_re_sq_int.fun_add hw_im_sq_int)
  have ht5 := integrable_comp_mul_comp_of_indepFun hind
    (φ := fun x : ℂ ↦ ‖x‖ ^ 2 * x.re) (ψ := fun x : ℂ ↦ x.re)
    (by fun_prop) (by fun_prop) hz_normSq_re_int hw_re_int
  have ht6 := integrable_comp_mul_comp_of_indepFun hind
    (φ := fun x : ℂ ↦ ‖x‖ ^ 2 * x.im) (ψ := fun x : ℂ ↦ x.im)
    (by fun_prop) (by fun_prop) hz_normSq_im_int hw_im_int
  have ht7 := integrable_comp_mul_comp_of_indepFun hind
    (φ := fun x : ℂ ↦ x.re) (ψ := fun x : ℂ ↦ x.re ^ 3 + x.re * x.im ^ 2)
    (by fun_prop) (by fun_prop) hz_re_int hw_re_normSq.1
  have ht8 := integrable_comp_mul_comp_of_indepFun hind
    (φ := fun x : ℂ ↦ x.im) (ψ := fun x : ℂ ↦ x.re ^ 2 * x.im + x.im ^ 3)
    (by fun_prop) (by fun_prop) hz_im_int hw_im_normSq.1
  have hexp : (fun ω ↦ ‖z ω + w ω‖ ^ 4) = fun ω ↦
      (‖z ω‖ ^ 4 + ((w ω).re ^ 4 + 2 * ((w ω).re ^ 2 * (w ω).im ^ 2) + (w ω).im ^ 4)) +
        ((4 * ((z ω).re ^ 2 * (w ω).re ^ 2 +
            2 * ((z ω).re * (z ω).im * ((w ω).re * (w ω).im)) +
            (z ω).im ^ 2 * (w ω).im ^ 2) +
          2 * (‖z ω‖ ^ 2 * ((w ω).re ^ 2 + (w ω).im ^ 2))) +
        (4 * ((‖z ω‖ ^ 2 * (z ω).re) * (w ω).re + (‖z ω‖ ^ 2 * (z ω).im) * (w ω).im) +
          4 * ((z ω).re * ((w ω).re ^ 3 + (w ω).re * (w ω).im ^ 2) +
            (z ω).im * ((w ω).re ^ 2 * (w ω).im + (w ω).im ^ 3)))) := by
    ext ω
    have hn : ‖z ω + w ω‖ ^ 4 = (‖z ω + w ω‖ ^ 2) ^ 2 := by ring
    have hz_n : ‖z ω‖ ^ 2 = (z ω).re ^ 2 + (z ω).im ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hz_p4 : ‖z ω‖ ^ 4 = ((z ω).re ^ 2 + (z ω).im ^ 2) ^ 2 := by
      calc
        ‖z ω‖ ^ 4 = (‖z ω‖ ^ 2) ^ 2 := by ring
        _ = ((z ω).re ^ 2 + (z ω).im ^ 2) ^ 2 := by rw [hz_n]
    rw [hn, hz_p4, hz_n]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  have hintA1 : Integrable (fun ω ↦
      4 * ((z ω).re ^ 2 * (w ω).re ^ 2 +
        2 * ((z ω).re * (z ω).im * ((w ω).re * (w ω).im)) +
        (z ω).im ^ 2 * (w ω).im ^ 2)) P :=
    ((ht1.1.fun_add (ht2.1.const_mul 2)).fun_add ht3.1).const_mul 4
  have hintA : Integrable (fun ω ↦
      4 * ((z ω).re ^ 2 * (w ω).re ^ 2 +
        2 * ((z ω).re * (z ω).im * ((w ω).re * (w ω).im)) +
        (z ω).im ^ 2 * (w ω).im ^ 2) +
      2 * (‖z ω‖ ^ 2 * ((w ω).re ^ 2 + (w ω).im ^ 2))) P :=
    hintA1.fun_add (ht4.1.const_mul 2)
  have hintB : Integrable (fun ω ↦
      4 * ((‖z ω‖ ^ 2 * (z ω).re) * (w ω).re + (‖z ω‖ ^ 2 * (z ω).im) * (w ω).im) +
      4 * ((z ω).re * ((w ω).re ^ 3 + (w ω).re * (w ω).im ^ 2) +
        (z ω).im * ((w ω).re ^ 2 * (w ω).im + (w ω).im ^ 3))) P :=
    ((ht5.1.fun_add ht6.1).const_mul 4).fun_add ((ht7.1.fun_add ht8.1).const_mul 4)
  rw [hexp]
  have hi0 := integral_add (hz_normPow4_int.fun_add hW4_int) (hintA.fun_add hintB)
  have hi1 := integral_add hz_normPow4_int hW4_int
  have hi2 := integral_add hintA hintB
  have hiA := integral_add hintA1 (ht4.1.const_mul 2)
  have hiA1a := integral_add (ht1.1.fun_add (ht2.1.const_mul 2)) ht3.1
  have hiA1b := integral_add ht1.1 (ht2.1.const_mul 2)
  have hiB := integral_add ((ht5.1.fun_add ht6.1).const_mul 4) ((ht7.1.fun_add ht8.1).const_mul 4)
  have hiB1 := integral_add ht5.1 ht6.1
  have hiB2 := integral_add ht7.1 ht8.1
  have hiw2 := integral_add hw_re_sq_int hw_im_sq_int
  rw [hi0, hi1, hi2, hiA, integral_const_mul, hiA1a, hiA1b, integral_const_mul,
    integral_const_mul, hiB, integral_const_mul, hiB1, integral_const_mul, hiB2]
  rw [hW4_val, ht1.2, ht2.2, hw_ind_re_im.2, ht3.2, ht4.2, ht5.2, ht6.2, ht7.2, ht8.2,
    hw_re_normSq.2, hw_im_normSq.2,
    integral_eq_zero_of_hasLaw_gaussianReal_zero hw_re,
    integral_eq_zero_of_hasLaw_gaussianReal_zero hw_im,
    hiw2, integral_sq_of_hasLaw_gaussianReal hw_re, integral_sq_of_hasLaw_gaussianReal hw_im]
  have hre_im_sq_sum : (∫ ω, (z ω).re ^ 2 ∂P) + ∫ ω, (z ω).im ^ 2 ∂P = ∫ ω, ‖z ω‖ ^ 2 ∂P := by
    have hadd := integral_add hz_re_sq_int hz_im_sq_int
    rw [← hadd]
    congr with ω
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hv2 : ((v / 2 : ℝ≥0) : ℝ) = (v : ℝ) / 2 := by push_cast; ring
  rw [hv2]
  simp only [mul_zero, add_zero, show (0 : ℝ) ^ 2 = 0 by norm_num]
  have hlin : (∫ ω, (z ω).re ^ 2 ∂P) * ((v : ℝ) / 2) +
      (∫ ω, (z ω).im ^ 2 ∂P) * ((v : ℝ) / 2) =
      ((v : ℝ) / 2) * ∫ ω, ‖z ω‖ ^ 2 ∂P := by
    rw [← hre_im_sq_sum]
    ring
  linarith [hlin]

end ComplexAWGNMoments

/-! ### Gaussian Vector Quadratic Forms -/

section GaussianQuadraticForms

private lemma memLp_coord_of_hasLaw_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ι → ℝ} {μ : ι → ℝ} {v : ι → ℝ≥0}
    (hLaw : ∀ i, HasLaw (fun ω ↦ X ω i) (gaussianReal (μ i) (v i)) P)
    (i : ι) (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (fun ω ↦ X ω i) p P :=
  memLp_of_hasLaw_gaussianReal (hLaw i) p hp

private lemma memLp_dotProduct_mulVec_gaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] {X : Ω → ι → ℝ} {μ : ι → ℝ} {v : ι → ℝ≥0}
    (hLaw : ∀ i, HasLaw (fun ω ↦ X ω i) (gaussianReal (μ i) (v i)) P) (A : Matrix ι ι ℝ) :
    MemLp (fun ω ↦ X ω ⬝ᵥ (A *ᵥ X ω)) 2 P := by
  have hexp : (fun ω ↦ X ω ⬝ᵥ (A *ᵥ X ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, A i j * (X ω i * X ω j) := by
    ext ω
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexp]
  refine memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦ ?_
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hi : MemLp (fun ω ↦ X ω i) 4 P := memLp_coord_of_hasLaw_gaussianReal hLaw i 4 (by simp)
  have hj : MemLp (fun ω ↦ X ω j) 4 P := memLp_coord_of_hasLaw_gaussianReal hLaw j 4 (by simp)
  exact (hi.fun_mul hj).const_mul (A i j)

/-- A real quadratic form in heteroscedastic Gaussian random variables is integrable. -/
theorem integrable_dotProduct_mulVec_gaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {X : Ω → ι → ℝ} {μ : ι → ℝ} {v : ι → ℝ≥0}
    (hLaw : ∀ i, HasLaw (fun ω ↦ X ω i) (gaussianReal (μ i) (v i)) P)
    (A : Matrix ι ι ℝ) :
    Integrable (fun ω ↦ X ω ⬝ᵥ (A *ᵥ X ω)) P :=
  (memLp_dotProduct_mulVec_gaussian hLaw A).integrable one_le_two

/-- The square of a real quadratic form in heteroscedastic Gaussian random variables
is integrable. -/
theorem integrable_sq_dotProduct_mulVec_gaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι]
    {X : Ω → ι → ℝ} {μ : ι → ℝ} {v : ι → ℝ≥0}
    (hLaw : ∀ i, HasLaw (fun ω ↦ X ω i) (gaussianReal (μ i) (v i)) P)
    (A : Matrix ι ι ℝ) :
    Integrable (fun ω ↦ (X ω ⬝ᵥ (A *ᵥ X ω)) ^ 2) P :=
  (memLp_dotProduct_mulVec_gaussian hLaw A).integrable_sq

private lemma integral_coord_mul_coord_gaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq ι] {X : Ω → ι → ℝ} {μ : ι → ℝ}
    {v : ι → ℝ≥0} (hInd : iIndepFun (fun i ω ↦ X ω i) P)
    (hLaw : ∀ i, HasLaw (fun ω ↦ X ω i) (gaussianReal (μ i) (v i)) P) (i j : ι) :
    ∫ ω, X ω i * X ω j ∂P = μ i * μ j + if i = j then (v i : ℝ) else 0 := by
  by_cases hij : i = j
  · subst hij
    have hsq : (fun ω ↦ X ω i * X ω i) = fun ω ↦ X ω i ^ 2 := by ext ω; ring
    rw [hsq, integral_sq_of_hasLaw_gaussianReal (hLaw i)]
    simp only [ite_true]
    ring
  · have hi_int : Integrable (fun ω ↦ X ω i) P := integrable_of_hasLaw_gaussianReal (hLaw i)
    have hj_int : Integrable (fun ω ↦ X ω j) P := integrable_of_hasLaw_gaussianReal (hLaw j)
    have hind_ij : (fun ω ↦ X ω i) ⟂ᵢ[P] (fun ω ↦ X ω j) := hInd.indepFun hij
    rw [hind_ij.integral_fun_mul_eq_mul_integral hi_int.aestronglyMeasurable
      hj_int.aestronglyMeasurable, (hLaw i).integral_eq, (hLaw j).integral_eq,
      integral_id_gaussianReal, integral_id_gaussianReal]
    simp [hij]

/-- Expectation of a quadratic form `X ⬝ᵥ (A *ᵥ X)` for independent Gaussian coordinates
`X_i ~ gaussianReal (μ i) (v i)`. -/
theorem integral_dotProduct_mulVec_gaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι]
    {X : Ω → ι → ℝ} {μ : ι → ℝ} {v : ι → ℝ≥0}
    (hInd : iIndepFun (fun i ω ↦ X ω i) P)
    (hLaw : ∀ i, HasLaw (fun ω ↦ X ω i) (gaussianReal (μ i) (v i)) P)
    (A : Matrix ι ι ℝ) :
    ∫ ω, X ω ⬝ᵥ (A *ᵥ X ω) ∂P =
      (A * (Matrix.vecMulVec μ μ + Matrix.diagonal (fun i ↦ (v i : ℝ)))).trace := by
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hint : ∀ i j : ι, Integrable (fun ω ↦ A i j * (X ω i * X ω j)) P := fun i j ↦
    have hpair : MemLp (fun ω ↦ X ω i * X ω j) 2 P :=
      (memLp_coord_of_hasLaw_gaussianReal hLaw i 4 (by simp)).fun_mul
        (memLp_coord_of_hasLaw_gaussianReal hLaw j 4 (by simp))
    (hpair.integrable one_le_two).const_mul _
  have hexp : (fun ω ↦ X ω ⬝ᵥ (A *ᵥ X ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, A i j * (X ω i * X ω j) := by
    ext ω
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexp, integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ
    fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint _ j, integral_const_mul,
    integral_coord_mul_coord_gaussian hInd hLaw]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp only [ite_true]
  · simp only [hij, Ne.symm hij, ite_false, add_zero]; ring

private lemma integral_triple_centered_gaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ι → ℝ} {v : ι → ℝ≥0}
    (hInd : iIndepFun (fun i ω ↦ Y ω i) P)
    (hLaw : ∀ i, HasLaw (fun ω ↦ Y ω i) (gaussianReal 0 (v i)) P) (k i j : ι) :
    ∫ ω, Y ω k * (Y ω i * Y ω j) ∂P = 0 := by
  have hae : ∀ a, AEMeasurable (fun ω ↦ Y ω a) P := fun a ↦ (hLaw a).aemeasurable
  have h1 : ∀ a, Integrable (fun ω ↦ Y ω a) P := fun a ↦ integrable_of_hasLaw_gaussianReal (hLaw a)
  have h2 : ∀ a b, Integrable (fun ω ↦ Y ω a * Y ω b) P := fun a b ↦
    have hpair : MemLp (fun ω ↦ Y ω a * Y ω b) 1 P :=
      (memLp_coord_of_hasLaw_gaussianReal hLaw a 2 (by simp)).fun_mul
        (memLp_coord_of_hasLaw_gaussianReal hLaw b 2 (by simp))
    hpair.integrable le_rfl
  have hind_mul : ∀ a b c, a ≠ b → a ≠ c →
      ∫ ω, Y ω a * (Y ω b * Y ω c) ∂P = 0 := fun a b c hab hac ↦ by
    have h_ind : (fun ω ↦ Y ω a) ⟂ᵢ[P] (fun ω ↦ Y ω b * Y ω c) :=
      hInd.indepFun_mul_right₀ hae a b c hab hac
    rw [h_ind.integral_fun_mul_eq_mul_integral (h1 a).aestronglyMeasurable
      (h2 b c).aestronglyMeasurable, integral_eq_zero_of_hasLaw_gaussianReal_zero (hLaw a),
      zero_mul]
  by_cases hki : k = i
  · by_cases hkj : k = j
    · subst hki hkj
      have h3 : (fun ω ↦ Y ω k * (Y ω k * Y ω k)) = fun ω ↦ Y ω k ^ 3 := by ext ω; ring
      rw [h3, integral_pow_three_of_hasLaw_gaussianReal_zero (hLaw k)]
    · have hswap : (fun ω ↦ Y ω k * (Y ω i * Y ω j)) = fun ω ↦ Y ω j * (Y ω k * Y ω i) := by
        ext ω; ring
      rw [hswap]
      exact hind_mul j k i (Ne.symm hkj) (hki ▸ Ne.symm hkj)
  · by_cases hkj : k = j
    · have hswap : (fun ω ↦ Y ω k * (Y ω i * Y ω j)) = fun ω ↦ Y ω i * (Y ω k * Y ω j) := by
        ext ω; ring
      rw [hswap]
      exact hind_mul i k j (Ne.symm hki) (hkj ▸ Ne.symm hki)
    · exact hind_mul k i j hki hkj

private lemma integral_isolated_mul_triple_centered_gaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ι → ℝ} {v : ι → ℝ≥0}
    (hInd : iIndepFun (fun i ω ↦ Y ω i) P)
    (hLaw : ∀ i, HasLaw (fun ω ↦ Y ω i) (gaussianReal 0 (v i)) P)
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    ∫ ω, Y ω a * (Y ω b * Y ω c * Y ω d) ∂P = 0 := by
  classical
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  let S : Finset ι := {a}
  let T : Finset ι := {b, c, d}
  have hdisj : Disjoint S T := by
    simp only [S, T, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨hab, hac, had⟩
  have hae : ∀ u, AEMeasurable (fun ω ↦ Y ω u) P := fun u ↦ (hLaw u).aemeasurable
  have hST : IndepFun (fun ω (u : S) ↦ Y ω u.1) (fun ω (u : T) ↦ Y ω u.1) P :=
    hInd.indepFun_finset₀ S T hdisj hae
  let φ : (S → ℝ) → ℝ := fun f ↦ f ⟨a, by simp [S]⟩
  let ψ : (T → ℝ) → ℝ := fun f ↦
    f ⟨b, by simp [T]⟩ * f ⟨c, by simp [T]⟩ * f ⟨d, by simp [T]⟩
  have hφ : Measurable φ := (continuous_apply _).measurable
  have hψ : Measurable ψ := by dsimp only [ψ]; fun_prop
  have hind_comp : (fun ω ↦ Y ω a) ⟂ᵢ[P] (fun ω ↦ Y ω b * Y ω c * Y ω d) :=
    hST.comp hφ hψ
  have ha_int : Integrable (fun ω ↦ Y ω a) P := integrable_of_hasLaw_gaussianReal (hLaw a)
  have hbc2 : MemLp (fun ω ↦ Y ω b * Y ω c) 2 P :=
    (memLp_coord_of_hasLaw_gaussianReal hLaw b 4 (by simp)).fun_mul
      (memLp_coord_of_hasLaw_gaussianReal hLaw c 4 (by simp))
  have hd2 : MemLp (fun ω ↦ Y ω d) 2 P := memLp_coord_of_hasLaw_gaussianReal hLaw d 2 (by simp)
  have hbcd1 : MemLp (fun ω ↦ Y ω b * Y ω c * Y ω d) 1 P := hbc2.fun_mul hd2
  have hbcd_int : Integrable (fun ω ↦ Y ω b * Y ω c * Y ω d) P := hbcd1.integrable le_rfl
  rw [hind_comp.integral_fun_mul_eq_mul_integral ha_int.aestronglyMeasurable
    hbcd_int.aestronglyMeasurable, integral_eq_zero_of_hasLaw_gaussianReal_zero (hLaw a), zero_mul]

private lemma integral_quad_centered_gaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq ι] {Y : Ω → ι → ℝ} {v : ι → ℝ≥0}
    (hInd : iIndepFun (fun i ω ↦ Y ω i) P)
    (hLaw : ∀ i, HasLaw (fun ω ↦ Y ω i) (gaussianReal 0 (v i)) P) (i j k l : ι) :
    ∫ ω, (Y ω i * Y ω j - if i = j then (v i : ℝ) else 0) *
      (Y ω k * Y ω l - if k = l then (v k : ℝ) else 0) ∂P =
      (if i = k ∧ j = l then (v i : ℝ) * (v j : ℝ) else 0) +
        (if i = l ∧ j = k then (v i : ℝ) * (v j : ℝ) else 0) := by
  let δ (a b : ι) : ℝ := if a = b then (v a : ℝ) else 0
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have ha2 (a : ι) : MemLp (fun ω ↦ Y ω a) 4 P :=
    memLp_coord_of_hasLaw_gaussianReal hLaw a 4 (by simp)
  have hpair2 (a b : ι) : MemLp (fun ω ↦ Y ω a * Y ω b) 2 P := (ha2 a).fun_mul (ha2 b)
  have hpair_int (a b : ι) : Integrable (fun ω ↦ Y ω a * Y ω b) P :=
    (hpair2 a b).integrable one_le_two
  have hpair_val (a b : ι) : ∫ ω, Y ω a * Y ω b ∂P = δ a b := by
    simpa [δ] using integral_coord_mul_coord_gaussian hInd hLaw a b
  have hquad1 : MemLp (fun ω ↦ Y ω i * Y ω j * (Y ω k * Y ω l)) 1 P :=
    (hpair2 i j).fun_mul (hpair2 k l)
  have hquad_int : Integrable (fun ω ↦ Y ω i * Y ω j * (Y ω k * Y ω l)) P :=
    hquad1.integrable le_rfl
  have hexp : (fun ω ↦ (Y ω i * Y ω j - δ i j) * (Y ω k * Y ω l - δ k l)) =
      fun ω ↦ (Y ω i * Y ω j * (Y ω k * Y ω l) - δ i j * (Y ω k * Y ω l)) -
        (δ k l * (Y ω i * Y ω j) - δ i j * δ k l) := by
    ext ω
    ring
  have hs1 : Integrable (fun ω ↦
      Y ω i * Y ω j * (Y ω k * Y ω l) - δ i j * (Y ω k * Y ω l)) P :=
    hquad_int.sub ((hpair_int k l).const_mul _)
  have hs2 : Integrable (fun ω ↦ δ k l * (Y ω i * Y ω j) - δ i j * δ k l) P :=
    ((hpair_int i j).const_mul _).sub (integrable_const _)
  rw [show (if i = j then (v i : ℝ) else 0) = δ i j from rfl,
    show (if k = l then (v k : ℝ) else 0) = δ k l from rfl, hexp,
    integral_sub hs1 hs2, integral_sub hquad_int ((hpair_int k l).const_mul _),
    integral_sub ((hpair_int i j).const_mul _) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const, hpair_val i j, hpair_val k l]
  simp only [probReal_univ, one_smul]
  have hmid : ∫ ω, Y ω i * Y ω j * (Y ω k * Y ω l) ∂P - δ i j * δ k l =
      (if i = k ∧ j = l then (v i : ℝ) * (v j : ℝ) else 0) +
        (if i = l ∧ j = k then (v i : ℝ) * (v j : ℝ) else 0) := by
    have hind_sq (a b : ι) (hab : a ≠ b) :
        ∫ ω, Y ω a ^ 2 * Y ω b ^ 2 ∂P = (v a : ℝ) * (v b : ℝ) := by
      have ha_sq : Integrable (fun ω ↦ Y ω a ^ 2) P :=
        ((ha2 a).mono_exponent (by norm_num)).integrable_sq
      have hb_sq : Integrable (fun ω ↦ Y ω b ^ 2) P :=
        ((ha2 b).mono_exponent (by norm_num)).integrable_sq
      have h_ind : (fun ω ↦ Y ω a ^ 2) ⟂ᵢ[P] (fun ω ↦ Y ω b ^ 2) :=
        (hInd.indepFun hab).comp (continuous_pow 2).measurable (continuous_pow 2).measurable
      rw [h_ind.integral_fun_mul_eq_mul_integral ha_sq.aestronglyMeasurable
        hb_sq.aestronglyMeasurable, integral_sq_of_hasLaw_gaussianReal (hLaw a),
        integral_sq_of_hasLaw_gaussianReal (hLaw b)]
      simp
    by_cases h1 : i = j ∧ j = k ∧ k = l
    · rcases h1 with ⟨rfl, rfl, rfl⟩
      have h4 : (fun ω ↦ Y ω i * Y ω i * (Y ω i * Y ω i)) = fun ω ↦ Y ω i ^ 4 := by
        ext ω; ring
      rw [h4, integral_pow_four_of_hasLaw_gaussianReal_zero (hLaw i)]
      simp only [δ, ite_true, and_self]
      ring
    · by_cases h2 : i = j ∧ k = l ∧ i ≠ k
      · rcases h2 with ⟨rfl, rfl, hik⟩
        have hsq : (fun ω ↦ Y ω i * Y ω i * (Y ω k * Y ω k)) =
            fun ω ↦ Y ω i ^ 2 * Y ω k ^ 2 := by ext ω; ring
        rw [hsq, hind_sq i k hik]
        simp [δ, hik]
      · by_cases h3 : i = k ∧ j = l ∧ i ≠ j
        · rcases h3 with ⟨rfl, rfl, hij⟩
          have hsq : (fun ω ↦ Y ω i * Y ω j * (Y ω i * Y ω j)) =
              fun ω ↦ Y ω i ^ 2 * Y ω j ^ 2 := by ext ω; ring
          rw [hsq, hind_sq i j hij]
          simp [δ, hij, hij.symm]
        · by_cases h4 : i = l ∧ j = k ∧ i ≠ j
          · rcases h4 with ⟨rfl, rfl, hij⟩
            have hsq : (fun ω ↦ Y ω i * Y ω j * (Y ω j * Y ω i)) =
                fun ω ↦ Y ω i ^ 2 * Y ω j ^ 2 := by ext ω; ring
            rw [hsq, hind_sq i j hij]
            simp [δ, hij, hij.symm]
          · have hzero : ∫ ω, Y ω i * Y ω j * (Y ω k * Y ω l) ∂P = 0 := by
              by_cases hi : i ≠ j ∧ i ≠ k ∧ i ≠ l
              · have hrew : (fun ω ↦ Y ω i * Y ω j * (Y ω k * Y ω l)) =
                    fun ω ↦ Y ω i * (Y ω j * Y ω k * Y ω l) := by ext ω; ring
                rw [hrew]
                exact integral_isolated_mul_triple_centered_gaussian hInd hLaw hi.1 hi.2.1 hi.2.2
              · by_cases hj : j ≠ i ∧ j ≠ k ∧ j ≠ l
                · have hrew : (fun ω ↦ Y ω i * Y ω j * (Y ω k * Y ω l)) =
                      fun ω ↦ Y ω j * (Y ω i * Y ω k * Y ω l) := by ext ω; ring
                  rw [hrew]
                  exact integral_isolated_mul_triple_centered_gaussian hInd hLaw hj.1 hj.2.1 hj.2.2
                · by_cases hk : k ≠ i ∧ k ≠ j ∧ k ≠ l
                  · have hrew : (fun ω ↦ Y ω i * Y ω j * (Y ω k * Y ω l)) =
                        fun ω ↦ Y ω k * (Y ω i * Y ω j * Y ω l) := by ext ω; ring
                    rw [hrew]
                    exact integral_isolated_mul_triple_centered_gaussian
                      hInd hLaw hk.1 hk.2.1 hk.2.2
                  · by_cases hl : l ≠ i ∧ l ≠ j ∧ l ≠ k
                    · have hrew : (fun ω ↦ Y ω i * Y ω j * (Y ω k * Y ω l)) =
                          fun ω ↦ Y ω l * (Y ω i * Y ω j * Y ω k) := by ext ω; ring
                      rw [hrew]
                      exact integral_isolated_mul_triple_centered_gaussian
                        hInd hLaw hl.1 hl.2.1 hl.2.2
                    · exfalso
                      grind
            have hδ : δ i j * δ k l = 0 := by simp [δ]; grind
            rw [hzero, hδ]
            simp only [sub_zero]
            grind
  linarith

private lemma trace_mul_vecMulVec_eq_dotProduct {ι : Type*} [Fintype ι]
    (B : Matrix ι ι ℝ) (μ : ι → ℝ) :
    (B * Matrix.vecMulVec μ μ).trace = μ ⬝ᵥ (B *ᵥ μ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Variance of a symmetric real quadratic form `X ⬝ᵥ (A *ᵥ X)` for independent heteroscedastic
Gaussian coordinates `X_i ~ gaussianReal (μ i) (v i)`. -/
theorem variance_dotProduct_mulVec_gaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι]
    {X : Ω → ι → ℝ} {μ : ι → ℝ} {v : ι → ℝ≥0}
    (hInd : iIndepFun (fun i ω ↦ X ω i) P)
    (hLaw : ∀ i, HasLaw (fun ω ↦ X ω i) (gaussianReal (μ i) (v i)) P)
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    Var[fun ω ↦ X ω ⬝ᵥ (A *ᵥ X ω); P] =
      2 * (A * Matrix.diagonal (fun i ↦ (v i : ℝ)) * A *
        Matrix.diagonal (fun i ↦ (v i : ℝ))).trace +
      4 * (μ ⬝ᵥ (A *ᵥ (Matrix.diagonal (fun i ↦ (v i : ℝ)) *ᵥ (A *ᵥ μ)))) := by
  let Y : Ω → ι → ℝ := fun ω i ↦ X ω i - μ i
  have hY_law : ∀ i, HasLaw (fun ω ↦ Y ω i) (gaussianReal 0 (v i)) P := fun i ↦ by
    simpa only [Y, sub_self] using gaussianReal_sub_const (hLaw i) (μ i)
  have hY_ind : iIndepFun (fun i ω ↦ Y ω i) P :=
    Kernel.iIndepFun.comp hInd (fun i x ↦ x - μ i) fun i ↦ measurable_id.sub_const (μ i)
  let L : Ω → ℝ := fun ω ↦ 2 * ((A *ᵥ μ) ⬝ᵥ Y ω)
  let Q : Ω → ℝ := fun ω ↦ Y ω ⬝ᵥ (A *ᵥ Y ω)
  have hL_memLp : MemLp L 2 P := by
    have hsum : L = fun ω ↦ ∑ i : ι, (2 * (A *ᵥ μ) i) * Y ω i := by
      ext ω
      simp only [L, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum]
    exact memLp_finsetSum Finset.univ fun i _ ↦
      (memLp_coord_of_hasLaw_gaussianReal hY_law i 2 (by simp)).const_mul _
  have hQ_memLp : MemLp Q 2 P := memLp_dotProduct_mulVec_gaussian hY_law A
  have hsplit : (fun ω ↦ X ω ⬝ᵥ (A *ᵥ X ω)) = fun ω ↦ μ ⬝ᵥ (A *ᵥ μ) + (L ω + Q ω) := by
    ext ω
    have hX : ∀ i, X ω i = μ i + Y ω i := fun i ↦ (add_sub_cancel (μ i) (X ω i)).symm
    simp only [L, Q, dotProduct, Matrix.mulVec]
    have hsym : ∀ i j, A i j = A j i := fun i j ↦ (hA.apply i j).symm
    calc
      ∑ i : ι, X ω i * ∑ j : ι, A i j * X ω j
        = ∑ i : ι, ∑ j : ι, A i j * (μ i + Y ω i) * (μ j + Y ω j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hX i, hX j]; ring
      _ = (∑ i : ι, ∑ j : ι, A i j * μ i * μ j) +
            (2 * ∑ i : ι, ∑ j : ι, A i j * μ j * Y ω i) +
            ∑ i : ι, ∑ j : ι, A i j * Y ω i * Y ω j := by
          have hcross : ∑ i : ι, ∑ j : ι, A i j * Y ω i * μ j =
              ∑ i : ι, ∑ j : ι, A i j * μ j * Y ω i := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          have hcross2 : ∑ i : ι, ∑ j : ι, A i j * μ i * Y ω j =
              ∑ i : ι, ∑ j : ι, A i j * μ j * Y ω i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hsym j i]
          simp_rw [show ∀ i j, A i j * (μ i + Y ω i) * (μ j + Y ω j) =
              A i j * μ i * μ j + A i j * μ i * Y ω j + A i j * Y ω i * μ j +
                A i j * Y ω i * Y ω j from fun i j ↦ by ring,
            Finset.sum_add_distrib]
          rw [hcross2, hcross]
          ring
      _ = (∑ i : ι, μ i * ∑ j : ι, A i j * μ j) +
            (2 * ∑ i : ι, (∑ j : ι, A i j * μ j) * Y ω i +
              ∑ i : ι, Y ω i * ∑ j : ι, A i j * Y ω j) := by
          have h1 : (∑ i : ι, ∑ j : ι, A i j * μ i * μ j) =
              ∑ i : ι, μ i * ∑ j : ι, A i j * μ j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          have h2 : (∑ i : ι, ∑ j : ι, A i j * μ j * Y ω i) =
              ∑ i : ι, (∑ j : ι, A i j * μ j) * Y ω i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
          have h3 : (∑ i : ι, ∑ j : ι, A i j * Y ω i * Y ω j) =
              ∑ i : ι, Y ω i * ∑ j : ι, A i j * Y ω j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [h1, h2, h3, add_assoc]
  have hLQ_ae : AEStronglyMeasurable (fun ω ↦ L ω + Q ω) P :=
    (hL_memLp.add hQ_memLp).aestronglyMeasurable
  rw [hsplit, variance_const_add hLQ_ae _, variance_fun_add hL_memLp hQ_memLp]
  have hL_int_eq_zero : ∫ ω, L ω ∂P = 0 := by
    have hsum : L = fun ω ↦ ∑ i : ι, (2 * (A *ᵥ μ) i) * Y ω i := by
      ext ω; simp only [L, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, integral_finsetSum Finset.univ fun i _ ↦
      (integrable_of_hasLaw_gaussianReal (hY_law i)).const_mul _]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, integral_eq_zero_of_hasLaw_gaussianReal_zero (hY_law i), mul_zero]
  have hcov_zero : cov[L, Q; P] = 0 := by
    rw [covariance_eq_sub hL_memLp hQ_memLp, hL_int_eq_zero, zero_mul, sub_zero]
    have hexp_LQ : (L * Q) = fun ω ↦ ∑ k : ι, ∑ i : ι, ∑ j : ι,
        (2 * (A *ᵥ μ) k * A i j) * (Y ω k * (Y ω i * Y ω j)) := by
      ext ω
      have hL_eq : L ω = ∑ k : ι, (2 * (A *ᵥ μ) k) * Y ω k := by
        simp only [L, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hQ_eq : Q ω = ∑ i : ι, ∑ j : ι, A i j * (Y ω i * Y ω j) := by
        simp only [Q, dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Pi.mul_apply, hL_eq, hQ_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have htriple_int : ∀ k i j : ι,
        Integrable (fun ω ↦ (2 * (A *ᵥ μ) k * A i j) * (Y ω k * (Y ω i * Y ω j))) P :=
      fun k i j ↦ by
        have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
        have hY4 : ∀ a, MemLp (fun ω ↦ Y ω a) 4 P :=
          fun a ↦ memLp_coord_of_hasLaw_gaussianReal hY_law a 4 (by simp)
        have hYij2 : MemLp (fun ω ↦ Y ω i * Y ω j) 2 P := (hY4 i).fun_mul (hY4 j)
        have hYk2 : MemLp (fun ω ↦ Y ω k) 2 P := (hY4 k).mono_exponent (by norm_num)
        have hprod1 : MemLp (fun ω ↦ Y ω k * (Y ω i * Y ω j)) 1 P := hYk2.fun_mul hYij2
        exact (hprod1.integrable le_rfl).const_mul _
    rw [show P[L * Q] = ∫ ω, (L * Q) ω ∂P from rfl, hexp_LQ,
      integral_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ htriple_int k i j]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ htriple_int k i j]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ htriple_int k i j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul, integral_triple_centered_gaussian hY_ind hY_law k i j, mul_zero]
  have hvar_L : Var[L; P] =
      4 * (μ ⬝ᵥ (A *ᵥ (Matrix.diagonal (fun i ↦ (v i : ℝ)) *ᵥ (A *ᵥ μ)))) := by
    have hsum : L = fun ω ↦ ∑ i : ι, (2 * (A *ᵥ μ) i) * Y ω i := by
      ext ω; simp only [L, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hterm_memLp : ∀ i : ι, MemLp (fun ω ↦ (2 * (A *ᵥ μ) i) * Y ω i) 2 P := fun i ↦
      (memLp_coord_of_hasLaw_gaussianReal hY_law i 2 (by simp)).const_mul _
    rw [hsum, variance_fun_sum hterm_memLp]
    have hcov_ij : ∀ i j : ι,
        cov[fun ω ↦ (2 * (A *ᵥ μ) i) * Y ω i, fun ω ↦ (2 * (A *ᵥ μ) j) * Y ω j; P] =
          if i = j then 4 * (A *ᵥ μ) i ^ 2 * (v i : ℝ) else 0 := fun i j ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right]
      by_cases hij : i = j
      · subst hij
        rw [covariance_self (hY_law i).aemeasurable, (hY_law i).variance_eq,
          variance_id_gaussianReal]
        simp; ring
      · rw [(hY_ind.indepFun hij).covariance_eq_zero
          (memLp_coord_of_hasLaw_gaussianReal hY_law i 2 (by simp))
          (memLp_coord_of_hasLaw_gaussianReal hY_law j 2 (by simp))]
        simp [hij]
    simp only [hcov_ij, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [show (∑ i : ι, 4 * (A *ᵥ μ) i ^ 2 * (v i : ℝ)) =
        4 * ∑ i : ι, (A *ᵥ μ) i ^ 2 * (v i : ℝ) by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring]
    congr 1
    have hsym_vec : ∀ u : ι → ℝ, μ ⬝ᵥ (A *ᵥ u) = (A *ᵥ μ) ⬝ᵥ u := fun u ↦ by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hA.apply j i]; ring
    rw [hsym_vec]
    simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hvar_Q : Var[Q; P] =
      2 * (A * Matrix.diagonal (fun i ↦ (v i : ℝ)) * A *
        Matrix.diagonal (fun i ↦ (v i : ℝ))).trace := by
    let δ (i j : ι) : ℝ := if i = j then (v i : ℝ) else 0
    let Z (i j : ι) (ω : Ω) : ℝ := Y ω i * Y ω j - δ i j
    have hEQ : P[Q] = ∑ i : ι, ∑ j : ι, A i j * δ i j := by
      have h0 : P[Q] = (A * (Matrix.vecMulVec (0 : ι → ℝ) 0 +
          Matrix.diagonal (fun i ↦ (v i : ℝ)))).trace :=
        integral_dotProduct_mulVec_gaussian hY_ind hY_law A
      rw [h0]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply,
        Matrix.vecMulVec_apply, Matrix.diagonal_apply, δ]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
    have hZ2 : ∀ i j : ι, MemLp (Z i j) 2 P := fun i j ↦
      ((memLp_coord_of_hasLaw_gaussianReal hY_law i 4 (by simp)).fun_mul
        (memLp_coord_of_hasLaw_gaussianReal hY_law j 4 (by simp))).sub (memLp_const (δ i j))
    have hZZ_int : ∀ i j k l : ι,
        Integrable (fun ω ↦ (A i j * A k l) * (Z i j ω * Z k l ω)) P := fun i j k l ↦
      have hZZ1 : MemLp (fun ω ↦ Z i j ω * Z k l ω) 1 P := (hZ2 i j).fun_mul (hZ2 k l)
      (hZZ1.integrable le_rfl).const_mul _
    have hQsub : (fun ω ↦ (Q ω - P[Q]) ^ 2) =
        fun ω ↦ ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
          (A i j * A k l) * (Z i j ω * Z k l ω) := by
      ext ω
      have hQZ : Q ω - P[Q] = ∑ i : ι, ∑ j : ι, A i j * Z i j ω := by
        rw [hEQ]
        simp only [Q, Z, dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hQZ, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [variance_eq_integral hQ_memLp.aemeasurable, hQsub]
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
        hZZ_int i j k l]
    have hquad_eval : ∀ i j : ι,
        ∫ ω, ∑ k : ι, ∑ l : ι, (A i j * A k l) * (Z i j ω * Z k l ω) ∂P =
          2 * (A i j * A j i * (v i : ℝ) * (v j : ℝ)) := fun i j ↦ by
      rw [integral_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
        hZZ_int i j k l]
      simp_rw [integral_finsetSum Finset.univ fun l _ ↦ hZZ_int i j _ l, integral_const_mul]
      have hZ_eval : ∀ k l : ι, ∫ ω, Z i j ω * Z k l ω ∂P =
          (if i = k ∧ j = l then (v i : ℝ) * (v j : ℝ) else 0) +
            (if i = l ∧ j = k then (v i : ℝ) * (v j : ℝ) else 0) :=
        fun k l ↦ integral_quad_centered_gaussian hY_ind hY_law i j k l
      simp_rw [hZ_eval, mul_add, Finset.sum_add_distrib]
      have hterm1 : ∑ k : ι, ∑ l : ι, A i j * A k l *
          (if i = k ∧ j = l then (v i : ℝ) * (v j : ℝ) else 0) =
          A i j * A i j * (v i : ℝ) * (v j : ℝ) := by
        rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp),
          Finset.sum_eq_single j (fun l _ hl ↦ by simp [Ne.symm hl]) (by simp)]
        simp only [true_and, ite_true]
        ring
      have hterm2 : ∑ k : ι, ∑ l : ι, A i j * A k l *
          (if i = l ∧ j = k then (v i : ℝ) * (v j : ℝ) else 0) =
          A i j * A j i * (v i : ℝ) * (v j : ℝ) := by
        rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp),
          Finset.sum_eq_single i (fun l _ hl ↦ by simp [Ne.symm hl]) (by simp)]
        simp only [and_true, ite_true]
        ring
      rw [hterm1, hterm2, hA.apply j i]
      ring
    simp_rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ
      fun k _ ↦ integrable_finsetSum Finset.univ fun l _ ↦ hZZ_int _ j k l, hquad_eval,
      ← Finset.mul_sum]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_zero]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hvar_L, hcov_zero, hvar_Q]
  ring

/-- Second moment of a symmetric real quadratic form `X ⬝ᵥ (A *ᵥ X)` for independent
heteroscedastic Gaussian coordinates `X_i ~ gaussianReal (μ i) (v i)`. -/
theorem integral_sq_dotProduct_mulVec_gaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι]
    {X : Ω → ι → ℝ} {μ : ι → ℝ} {v : ι → ℝ≥0}
    (hInd : iIndepFun (fun i ω ↦ X ω i) P)
    (hLaw : ∀ i, HasLaw (fun ω ↦ X ω i) (gaussianReal (μ i) (v i)) P)
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    ∫ ω, (X ω ⬝ᵥ (A *ᵥ X ω)) ^ 2 ∂P =
      (A * (Matrix.vecMulVec μ μ + Matrix.diagonal (fun i ↦ (v i : ℝ)))).trace ^ 2 +
      2 * (A * (Matrix.vecMulVec μ μ + Matrix.diagonal (fun i ↦ (v i : ℝ))) * A *
        (Matrix.vecMulVec μ μ + Matrix.diagonal (fun i ↦ (v i : ℝ)))).trace -
      2 * (A * Matrix.vecMulVec μ μ * A * Matrix.vecMulVec μ μ).trace := by
  have hQ_memLp : MemLp (fun ω ↦ X ω ⬝ᵥ (A *ᵥ X ω)) 2 P :=
    memLp_dotProduct_mulVec_gaussian hLaw A
  have hvar := variance_eq_sub hQ_memLp
  have hmean := integral_dotProduct_mulVec_gaussian hInd hLaw A
  have hv := variance_dotProduct_mulVec_gaussian hInd hLaw hA
  have hsq : ∫ ω, (X ω ⬝ᵥ (A *ᵥ X ω)) ^ 2 ∂P =
      (∫ ω, X ω ⬝ᵥ (A *ᵥ X ω) ∂P) ^ 2 + Var[fun ω ↦ X ω ⬝ᵥ (A *ᵥ X ω); P] := by
    simp only [Pi.pow_apply] at hvar
    linarith
  rw [hsq, hmean, hv]
  let M : Matrix ι ι ℝ := Matrix.vecMulVec μ μ
  let D : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ (v i : ℝ))
  have hexp_tr : (A * (M + D) * A * (M + D)).trace =
      (A * M * A * M).trace + (A * M * A * D).trace + (A * D * A * M).trace +
        (A * D * A * D).trace := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    ring
  have hcross_eq : (A * M * A * D).trace = (A * D * A * M).trace := by
    have h1 : A * M * A * D = (A * M) * (A * D) := by simp only [Matrix.mul_assoc]
    have h2 : A * D * A * M = (A * D) * (A * M) := by simp only [Matrix.mul_assoc]
    rw [h1, h2, Matrix.trace_mul_comm]
  have hdot_eq : (A * D * A * M).trace = μ ⬝ᵥ (A *ᵥ (D *ᵥ (A *ᵥ μ))) := by
    rw [show A * D * A * M = (A * D * A) * Matrix.vecMulVec μ μ from rfl,
      trace_mul_vecMulVec_eq_dotProduct, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [show Matrix.vecMulVec μ μ = M from rfl,
    show Matrix.diagonal (fun i ↦ (v i : ℝ)) = D from rfl, hexp_tr, hcross_eq, hdot_eq]
  ring

end GaussianQuadraticForms

end ProbabilityTheory
