module

public import PaperLib.Statistics.Bayesian.NormalInverseGamma
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Gaussian.Density
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Misspecified Isotropic Gaussian Likelihood, Empirical Process, and Posterior Denominator Bounds

This module provides foundational statistical inequalities for isotropic multivariate Gaussian
models under misspecification, organized into six components:

1. **Isotropic Gaussian sampling representations and sub-Gaussianity**: affine pushforward
   representation from i.i.d. standard normal coordinates, centering shift, and sub-Gaussian
   vector certification.
2. **Gaussian profile likelihood upper bounds**: upper bounds on the isotropic Gaussian density
   and log-likelihood ratio obtained by profiling out the variance parameter.
3. **Exact moments of isotropic Gaussian log-likelihood ratios and empirical residuals**:
   `L^2`-integrability, exact expectation, Kullback--Leibler upper bound relative to the
   misspecified reference variance, exact variance, and Chebyshev tail bounds.
4. **Finite-union-of-subspaces Gaussian empirical process tail bound**: non-asymptotic deviation
   bound for the supremum of normalized inner products over a finite union of bounded balls in
   low-dimensional subspaces.
5. **Jensen--Chebyshev posterior denominator lower bound**: high-probability lower bound on
   prior-averaged exponential log-likelihood ratios from uniform mean and variance controls.
6. **Non-degenerate witness**: explicit evaluation on `EuclideanSpace ℝ (Fin 2)`.

All results rely only on standard Lean axioms.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Real
open scoped NNReal ENNReal RealInnerProductSpace

/-! ### 1. Isotropic Multivariate Gaussian Sampling Representation & Sub-Gaussianity -/

/-- Sampling representation of `N(μ, v I_n)` as an affine pushforward of the product of `n`
independent standard normal laws. -/
theorem multivariateGaussian_smul_one_eq_map_pi_stdGaussian {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {v : ℝ} (hv : 0 < v) :
    multivariateGaussian μ (v • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (fun z ↦ μ + Real.sqrt v • WithLp.toLp 2 z) := by
  have h1 := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n)) (Matrix.PosSemidef.one (n := Fin n) (R := ℝ)) μ (Real.sqrt v)
  rw [smul_zero, add_zero, Real.sq_sqrt hv.le] at h1
  rw [← h1, multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian, Measure.map_map]
  · rfl
  · fun_prop
  · exact (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable

/-- Translation representation of `N(μ, v I_n)` as the shift of `N(0, v I_n)` by `μ`. -/
theorem multivariateGaussian_smul_one_eq_map_zero {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {v : ℝ} (hv : 0 < v) :
    multivariateGaussian μ (v • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (v • (1 : Matrix (Fin n) (Fin n) ℝ))).map (fun ε ↦ μ + ε) := by
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n))
    ((Matrix.PosSemidef.one (n := Fin n) (R := ℝ)).smul hv.le) μ 1
  simpa using h.symm

private lemma hasSubgaussianMGF_id_stdGaussianReal_aux :
    HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
  · rw [mgf_id_gaussianReal]
    simp

/-- A centered isotropic Gaussian vector `ε ~ N(0, v I_n)` is sub-Gaussian with variance proxy
`v`. -/
theorem isSubgaussianVec_multivariateGaussian_zero_smul_one {n : ℕ} {v : ℝ} (hv : 0 < v) :
    IsSubgaussianVec (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (Real.toNNReal v)
      (multivariateGaussian 0 (v • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  let Pπ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hindep : iIndepFun (fun i (z : Fin n → ℝ) ↦ z i) Pπ :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hcoord : ∀ i : Fin n, HasSubgaussianMGF (fun z : Fin n → ℝ ↦ z i) 1 Pπ := by
    intro i
    have hmp : MeasurePreserving (Function.eval i) Pπ (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · exact hmp.integrable_comp_of_integrable
        (hasSubgaussianMGF_id_stdGaussianReal_aux.integrable_exp_mul t)
    · have hmgf : mgf (fun z : Fin n → ℝ ↦ z i) Pπ t = mgf id (gaussianReal 0 1) t := by
        unfold mgf
        rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
        rfl
      rw [hmgf]
      exact hasSubgaussianMGF_id_stdGaussianReal_aux.mgf_le t
  have hvec1 : IsSubgaussianVec (fun z : Fin n → ℝ ↦ WithLp.toLp 2 z) 1 Pπ :=
    isSubgaussianVec_euclideanSpace_of_iIndepFun hindep hcoord
  have hvecv :
      IsSubgaussianVec (fun z : Fin n → ℝ ↦ Real.sqrt v • WithLp.toLp 2 z)
        (Real.toNNReal v) Pπ := by
    have hsmul := hvec1.const_smul (Real.sqrt v)
    have hc : ‖Real.sqrt v‖₊ ^ 2 * (1 : ℝ≥0) = Real.toNNReal v := by
      ext
      simp [Real.sq_sqrt hv.le, hv.le]
    rwa [hc] at hsmul
  rw [multivariateGaussian_smul_one_eq_map_pi_stdGaussian 0 hv]
  have hf_meas : Measurable (fun z : Fin n → ℝ ↦ (0 : EuclideanSpace ℝ (Fin n)) +
      Real.sqrt v • WithLp.toLp 2 z) := by
    simp only [zero_add]
    exact (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.const_smul (Real.sqrt v)
  rw [isSubgaussianVec_iff]
  intro u
  have hu := hvecv.hasSubgaussianMGF_inner u
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hmeas : AEStronglyMeasurable
        (fun ε : EuclideanSpace ℝ (Fin n) ↦ Real.exp (t * inner ℝ u (id ε)))
        (Pπ.map fun z ↦ (0 : EuclideanSpace ℝ (Fin n)) + Real.sqrt v • WithLp.toLp 2 z) := by
      fun_prop
    change Integrable (fun ω ↦ Real.exp (t * inner ℝ u (id ω)))
      (Pπ.map fun z ↦ (0 : EuclideanSpace ℝ (Fin n)) + Real.sqrt v • WithLp.toLp 2 z)
    rw [integrable_map_measure hmeas hf_meas.aemeasurable]
    simpa [Function.comp_def] using hu.integrable_exp_mul t
  · have hmgf :
        mgf (fun ε ↦ inner ℝ u (id ε))
          (Pπ.map fun z ↦ (0 : EuclideanSpace ℝ (Fin n)) + Real.sqrt v • WithLp.toLp 2 z) t =
        mgf (fun z ↦ inner ℝ u (Real.sqrt v • WithLp.toLp 2 z)) Pπ t := by
      unfold mgf
      rw [integral_map hf_meas.aemeasurable (by fun_prop)]
      simp
    change mgf (fun ε ↦ inner ℝ u (id ε))
      (Pπ.map fun z ↦ (0 : EuclideanSpace ℝ (Fin n)) + Real.sqrt v • WithLp.toLp 2 z) t ≤ _
    rw [hmgf]
    exact hu.mgf_le t

/-! ### 2. Gaussian Profile Likelihood Upper Bound -/

/-- Profile likelihood upper bound for the isotropic Gaussian density obtained by maximizing
over the variance parameter `v > 0`. -/
theorem multivariateGaussianPDFReal_smul_one_le_profile {n : ℕ} (hn : 0 < n)
    (μ y : EuclideanSpace ℝ (Fin n)) {v : ℝ} (hv : 0 < v)
    (hQ : 0 < (n : ℝ)⁻¹ * ‖y - μ‖ ^ 2) :
    TauCeti.Probability.multivariateGaussianPDFReal μ
        (v • (1 : Matrix (Fin n) (Fin n) ℝ)) y ≤
      (2 * Real.pi * ((n : ℝ)⁻¹ * ‖y - μ‖ ^ 2)) ^ (-(n : ℝ) / 2) *
        Real.exp (-(n : ℝ) / 2) := by
  set Qhat : ℝ := (n : ℝ)⁻¹ * ‖y - μ‖ ^ 2
  rw [ProbabilityTheory.multivariateGaussianPDFReal_smul_one μ hv y, Fintype.card_fin]
  have hLpos : 0 < (2 * Real.pi * v) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - μ‖ ^ 2 / (2 * v)) := by
    positivity
  have hRpos : 0 < (2 * Real.pi * Qhat) ^ (-(n : ℝ) / 2) * Real.exp (-(n : ℝ) / 2) := by
    positivity
  rw [← Real.log_le_log_iff hLpos hRpos]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_rpow (by positivity), Real.log_rpow (by positivity),
    Real.log_exp, Real.log_exp]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnorm : ‖y - μ‖ ^ 2 = (n : ℝ) * Qhat := by
    simp only [Qhat]
    field_simp [hn_pos.ne']
  have hlog_ineq : Real.log (Qhat / v) ≤ Qhat / v - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hQ hv)
  have hlog_sub : Real.log (2 * Real.pi * Qhat) - Real.log (2 * Real.pi * v) =
      Real.log (Qhat / v) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp [Real.pi_pos.ne', hv.ne']
  have hdiff :
      -(n : ℝ) / 2 * Real.log (2 * Real.pi * Qhat) + -(n : ℝ) / 2 -
        (-(n : ℝ) / 2 * Real.log (2 * Real.pi * v) + -‖y - μ‖ ^ 2 / (2 * v)) =
      (n : ℝ) / 2 * ((Qhat / v - 1) - Real.log (Qhat / v)) := by
    rw [hnorm, ← hlog_sub]
    ring
  linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2) (sub_nonneg.mpr hlog_ineq)]

/-- Profiled upper bound for the isotropic Gaussian log-likelihood ratio against a reference
density `N(μRef, vRef I_n)`. -/
theorem log_ratio_multivariateGaussianPDFReal_le_profile {n : ℕ} (hn : 0 < n)
    (μ μRef y : EuclideanSpace ℝ (Fin n)) {v vRef : ℝ} (hv : 0 < v) (hvRef : 0 < vRef)
    (hQ : 0 < (n : ℝ)⁻¹ * ‖y - μ‖ ^ 2) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ
          (v • (1 : Matrix (Fin n) (Fin n) ℝ)) y /
        TauCeti.Probability.multivariateGaussianPDFReal μRef
          (vRef • (1 : Matrix (Fin n) (Fin n) ℝ)) y) ≤
      (n : ℝ) / 2 * Real.log (vRef / ((n : ℝ)⁻¹ * ‖y - μ‖ ^ 2)) - (n : ℝ) / 2 +
        (n : ℝ) * ((n : ℝ)⁻¹ * ‖y - μRef‖ ^ 2) / (2 * vRef) := by
  set Qhat : ℝ := (n : ℝ)⁻¹ * ‖y - μ‖ ^ 2
  have hpdf_pos : 0 < TauCeti.Probability.multivariateGaussianPDFReal μ
      (v • (1 : Matrix (Fin n) (Fin n) ℝ)) y := by
    rw [ProbabilityTheory.multivariateGaussianPDFReal_smul_one μ hv y]; positivity
  have href_pos : 0 < TauCeti.Probability.multivariateGaussianPDFReal μRef
      (vRef • (1 : Matrix (Fin n) (Fin n) ℝ)) y := by
    rw [ProbabilityTheory.multivariateGaussianPDFReal_smul_one μRef hvRef y]; positivity
  have hprof := multivariateGaussianPDFReal_smul_one_le_profile hn μ y hv hQ
  calc
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ
          (v • (1 : Matrix (Fin n) (Fin n) ℝ)) y /
        TauCeti.Probability.multivariateGaussianPDFReal μRef
          (vRef • (1 : Matrix (Fin n) (Fin n) ℝ)) y)
      ≤ Real.log (((2 * Real.pi * Qhat) ^ (-(n : ℝ) / 2) * Real.exp (-(n : ℝ) / 2)) /
          TauCeti.Probability.multivariateGaussianPDFReal μRef
            (vRef • (1 : Matrix (Fin n) (Fin n) ℝ)) y) := by
        exact Real.log_le_log (div_pos hpdf_pos href_pos)
          (div_le_div_of_nonneg_right hprof href_pos.le)
    _ = (n : ℝ) / 2 * Real.log (vRef / Qhat) - (n : ℝ) / 2 +
          (n : ℝ) * ((n : ℝ)⁻¹ * ‖y - μRef‖ ^ 2) / (2 * vRef) := by
        rw [ProbabilityTheory.multivariateGaussianPDFReal_smul_one μRef hvRef y, Fintype.card_fin]
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_rpow (by positivity), Real.log_rpow (by positivity),
          Real.log_exp, Real.log_exp]
        have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
        have hlog_div :
            Real.log (2 * Real.pi * vRef) - Real.log (2 * Real.pi * Qhat) =
              Real.log (vRef / Qhat) := by
          rw [← Real.log_div (by positivity) (by positivity)]
          congr 1
          field_simp [Real.pi_pos.ne', hQ.ne']
        have hmul : (n : ℝ) * ((n : ℝ)⁻¹ * ‖y - μRef‖ ^ 2) = ‖y - μRef‖ ^ 2 := by
          field_simp [hn_ne]
        rw [hmul, ← hlog_div]
        ring

/-! ### 3. Exact Expectation and Variance of Isotropic Gaussian Log-Likelihood Ratio & Residual -/

/-- Exact quadratic expansion of the negative isotropic Gaussian log-likelihood ratio. -/
theorem negLLR_isotropic_eq {n : ℕ} (μ μRef y : EuclideanSpace ℝ (Fin n))
    {v vRef : ℝ} (hv : 0 < v) (hvRef : 0 < vRef) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal μRef
          (vRef • (1 : Matrix (Fin n) (Fin n) ℝ)) y /
        TauCeti.Probability.multivariateGaussianPDFReal μ
          (v • (1 : Matrix (Fin n) (Fin n) ℝ)) y) =
      (n : ℝ) / 2 * Real.log (v / vRef) +
        ‖y - μ‖ ^ 2 / (2 * v) - ‖y - μRef‖ ^ 2 / (2 * vRef) := by
  rw [ProbabilityTheory.multivariateGaussianPDFReal_smul_one μRef hvRef y,
    ProbabilityTheory.multivariateGaussianPDFReal_smul_one μ hv y, Fintype.card_fin]
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_rpow (by positivity), Real.log_rpow (by positivity),
    Real.log_exp, Real.log_exp]
  have hlog :
      Real.log (2 * Real.pi * v) - Real.log (2 * Real.pi * vRef) = Real.log (v / vRef) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp [Real.pi_pos.ne', hvRef.ne']
  rw [← hlog]
  ring

private lemma memLp_two_quad_stdGaussian (a b : ℝ) :
    MemLp (fun x : ℝ ↦ a * x + b * x ^ 2) 2 (gaussianReal 0 1) := by
  have hq := TauCeti.memLp_two_eval_gaussianReal 0 1
    (Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2)
  simpa using hq

private lemma integral_quad_stdGaussian (a b : ℝ) :
    ∫ x : ℝ, (a * x + b * x ^ 2) ∂gaussianReal 0 1 = b := by
  have h1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := by
    simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    TauCeti.integrable_pow_gaussianReal 0 1 2
  rw [integral_add (h1.const_mul a) (h2.const_mul b), integral_const_mul, integral_const_mul]
  have hm1 : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have hm2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  rw [hm1, hm2]
  ring

private lemma variance_quad_stdGaussian (a b : ℝ) :
    variance (fun x : ℝ ↦ a * x + b * x ^ 2) (gaussianReal 0 1) = a ^ 2 + 2 * b ^ 2 := by
  rw [variance_eq_integral (memLp_two_quad_stdGaussian a b).aemeasurable,
    integral_quad_stdGaussian a b]
  have h1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := by
    simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    TauCeti.integrable_pow_gaussianReal 0 1 2
  have h3 : Integrable (fun x : ℝ ↦ x ^ 3) (gaussianReal 0 1) :=
    TauCeti.integrable_pow_gaussianReal 0 1 3
  have h4 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) :=
    TauCeti.integrable_pow_gaussianReal 0 1 4
  have hcongr :
      (fun x : ℝ ↦ (a * x + b * x ^ 2 - b) ^ 2) =
        fun x : ℝ ↦ b ^ 2 * x ^ 4 + (2 * a * b) * x ^ 3 + (a ^ 2 - 2 * b ^ 2) * x ^ 2 +
          (-(2 * a * b)) * x + b ^ 2 := by
    ext x; ring
  rw [hcongr]
  have hint12 : Integrable (fun x : ℝ ↦ b ^ 2 * x ^ 4 + (2 * a * b) * x ^ 3)
      (gaussianReal 0 1) := (h4.const_mul _).add (h3.const_mul _)
  have hint123 : Integrable
      (fun x : ℝ ↦ b ^ 2 * x ^ 4 + (2 * a * b) * x ^ 3 + (a ^ 2 - 2 * b ^ 2) * x ^ 2)
      (gaussianReal 0 1) := hint12.add (h2.const_mul _)
  have hint1234 : Integrable
      (fun x : ℝ ↦ b ^ 2 * x ^ 4 + (2 * a * b) * x ^ 3 + (a ^ 2 - 2 * b ^ 2) * x ^ 2 +
        (-(2 * a * b)) * x) (gaussianReal 0 1) := hint123.add (h1.const_mul _)
  rw [integral_add hint1234 (integrable_const _),
    integral_add hint123 (h1.const_mul _),
    integral_add hint12 (h2.const_mul _),
    integral_add (h4.const_mul _) (h3.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const]
  have hm1 : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have hm2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hm3 : ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1 = 0 := by
    have hcm := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
    simpa [centralMoment, integral_id_gaussianReal] using hcm
  have hm4 : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  rw [hm1, hm2, hm3, hm4]
  simp only [probReal_univ, one_smul]
  ring

private lemma memLp_finsetSum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_two_coordQuad_pi {n : ℕ} (c₀ : ℝ) (a b : Fin n → ℝ) :
    MemLp (fun z : Fin n → ℝ ↦ c₀ + ∑ i : Fin n, (a i * z i + b i * (z i) ^ 2))
      2 (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  refine (memLp_const c₀).add (memLp_finsetSum_aux Finset.univ fun i _ ↦ ?_)
  have hmp : MeasurePreserving (Function.eval i)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
  exact (memLp_two_quad_stdGaussian (a i) (b i)).comp_measurePreserving hmp

private lemma integral_coordQuad_pi {n : ℕ} (c₀ : ℝ) (a b : Fin n → ℝ) :
    ∫ z : Fin n → ℝ, (c₀ + ∑ i : Fin n, (a i * z i + b i * (z i) ^ 2))
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
      c₀ + ∑ i : Fin n, b i := by
  let Pπ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hint : ∀ i : Fin n, Integrable (fun z : Fin n → ℝ ↦ a i * z i + b i * (z i) ^ 2) Pπ := by
    intro i
    have hmp : MeasurePreserving (Function.eval i) Pπ (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
    exact hmp.integrable_comp_of_integrable
      ((memLp_two_quad_stdGaussian (a i) (b i)).integrable one_le_two)
  rw [integral_add (integrable_const c₀) (integrable_finsetSum Finset.univ fun i _ ↦ hint i),
    integral_const, probReal_univ, one_smul,
    integral_finsetSum Finset.univ fun i _ ↦ hint i]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmp : MeasurePreserving (Function.eval i) Pπ (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
  have him :
      ∫ z : Fin n → ℝ, (a i * z i + b i * z i ^ 2) ∂Pπ =
        ∫ x : ℝ, (a i * x + b i * x ^ 2) ∂gaussianReal 0 1 := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
  exact him.trans (integral_quad_stdGaussian (a i) (b i))

private lemma variance_coordQuad_pi {n : ℕ} (c₀ : ℝ) (a b : Fin n → ℝ) :
    variance (fun z : Fin n → ℝ ↦ c₀ + ∑ i : Fin n, (a i * z i + b i * (z i) ^ 2))
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
      ∑ i : Fin n, (a i ^ 2 + 2 * b i ^ 2) := by
  let Pπ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hsum_meas : AEStronglyMeasurable
      (fun z : Fin n → ℝ ↦ ∑ i : Fin n, (a i * z i + b i * (z i) ^ 2)) Pπ := by
    fun_prop
  rw [variance_const_add hsum_meas c₀]
  have hpi := variance_sum_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1)
    (X := fun i x ↦ a i * x + b i * x ^ 2) (fun i ↦ memLp_two_quad_stdGaussian (a i) (b i))
  have hsum_eq :
      (∑ i : Fin n, fun ω : Fin n → ℝ ↦ a i * ω i + b i * ω i ^ 2) =
        fun z : Fin n → ℝ ↦ ∑ i : Fin n, (a i * z i + b i * (z i) ^ 2) := by
    ext z
    simp
  rw [← hsum_eq, hpi]
  exact Finset.sum_congr rfl fun i _ ↦ variance_quad_stdGaussian (a i) (b i)

private lemma norm_sq_affine_eq {n : ℕ} (μ₀ μ : EuclideanSpace ℝ (Fin n)) (s : ℝ)
    (z : Fin n → ℝ) :
    ‖(μ₀ + s • WithLp.toLp 2 z) - μ‖ ^ 2 =
      ‖μ₀ - μ‖ ^ 2 + ∑ i : Fin n, (2 * s * (μ₀ i - μ i) * z i + s ^ 2 * (z i) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (μ₀ i + s * z i - μ i) ^ 2 =
    (μ₀ i - μ i) ^ 2 + (2 * s * (μ₀ i - μ i) * z i + s ^ 2 * z i ^ 2)
  ring

private lemma negLLR_affine_eq {n : ℕ} (μ₀ μ μRef : EuclideanSpace ℝ (Fin n))
    {σ₀2 v vRef : ℝ} (hσ : 0 < σ₀2) (hv : 0 < v) (hvRef : 0 < vRef) (z : Fin n → ℝ) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal μRef
          (vRef • (1 : Matrix (Fin n) (Fin n) ℝ)) (μ₀ + Real.sqrt σ₀2 • WithLp.toLp 2 z) /
        TauCeti.Probability.multivariateGaussianPDFReal μ
          (v • (1 : Matrix (Fin n) (Fin n) ℝ)) (μ₀ + Real.sqrt σ₀2 • WithLp.toLp 2 z)) =
      ((n : ℝ) / 2 * Real.log (v / vRef) +
          ‖μ₀ - μ‖ ^ 2 / (2 * v) - ‖μ₀ - μRef‖ ^ 2 / (2 * vRef)) +
        ∑ i : Fin n,
          (Real.sqrt σ₀2 * ((μ₀ i - μ i) / v - (μ₀ i - μRef i) / vRef) * z i +
            (σ₀2 / 2 * (v⁻¹ - vRef⁻¹)) * (z i) ^ 2) := by
  rw [negLLR_isotropic_eq μ μRef _ hv hvRef,
    norm_sq_affine_eq μ₀ μ (Real.sqrt σ₀2) z,
    norm_sq_affine_eq μ₀ μRef (Real.sqrt σ₀2) z,
    Real.sq_sqrt hσ.le]
  rw [add_div, add_div, Finset.sum_div, Finset.sum_div]
  have hsub :
      (∑ i : Fin n, (2 * Real.sqrt σ₀2 * (μ₀ i - μ i) * z i + σ₀2 * z i ^ 2) / (2 * v)) -
      (∑ i : Fin n, (2 * Real.sqrt σ₀2 * (μ₀ i - μRef i) * z i + σ₀2 * z i ^ 2) / (2 * vRef)) =
      ∑ i : Fin n,
        (Real.sqrt σ₀2 * ((μ₀ i - μ i) / v - (μ₀ i - μRef i) / vRef) * z i +
          (σ₀2 / 2 * (v⁻¹ - vRef⁻¹)) * z i ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hv.ne', hvRef.ne']
    ring
  linarith

private lemma measurable_isoAffine {n : ℕ} (μ₀ : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    Measurable (fun z : Fin n → ℝ ↦ μ₀ + s • WithLp.toLp 2 z) :=
  measurable_const.add ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.const_smul s)

private lemma memLp_two_isoGaussian_coordQuad {n : ℕ} (μ₀ : EuclideanSpace ℝ (Fin n))
    {σ₀2 : ℝ} (hσ : 0 < σ₀2) (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : Measurable g)
    (c₀ : ℝ) (a b : Fin n → ℝ)
    (hcomp : ∀ z : Fin n → ℝ,
      g (μ₀ + Real.sqrt σ₀2 • WithLp.toLp 2 z) =
        c₀ + ∑ i : Fin n, (a i * z i + b i * (z i) ^ 2)) :
    MemLp g 2 (multivariateGaussian μ₀ (σ₀2 • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  rw [multivariateGaussian_smul_one_eq_map_pi_stdGaussian μ₀ hσ,
    memLp_map_measure_iff hg.aestronglyMeasurable
      (measurable_isoAffine μ₀ (Real.sqrt σ₀2)).aemeasurable]
  have hfun :
      g ∘ (fun z : Fin n → ℝ ↦ μ₀ + Real.sqrt σ₀2 • WithLp.toLp 2 z) =
        fun z : Fin n → ℝ ↦ c₀ + ∑ i : Fin n, (a i * z i + b i * (z i) ^ 2) :=
    funext hcomp
  rw [hfun]
  exact memLp_two_coordQuad_pi c₀ a b

private lemma integral_isoGaussian_coordQuad {n : ℕ} (μ₀ : EuclideanSpace ℝ (Fin n))
    {σ₀2 : ℝ} (hσ : 0 < σ₀2) (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : Measurable g)
    (c₀ : ℝ) (a b : Fin n → ℝ)
    (hcomp : ∀ z : Fin n → ℝ,
      g (μ₀ + Real.sqrt σ₀2 • WithLp.toLp 2 z) =
        c₀ + ∑ i : Fin n, (a i * z i + b i * (z i) ^ 2)) :
    ∫ y, g y ∂multivariateGaussian μ₀ (σ₀2 • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      c₀ + ∑ i : Fin n, b i := by
  rw [multivariateGaussian_smul_one_eq_map_pi_stdGaussian μ₀ hσ,
    integral_map (measurable_isoAffine μ₀ (Real.sqrt σ₀2)).aemeasurable hg.aestronglyMeasurable]
  simp_rw [hcomp]
  exact integral_coordQuad_pi c₀ a b

private lemma variance_isoGaussian_coordQuad {n : ℕ} (μ₀ : EuclideanSpace ℝ (Fin n))
    {σ₀2 : ℝ} (hσ : 0 < σ₀2) (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : Measurable g)
    (c₀ : ℝ) (a b : Fin n → ℝ)
    (hcomp : ∀ z : Fin n → ℝ,
      g (μ₀ + Real.sqrt σ₀2 • WithLp.toLp 2 z) =
        c₀ + ∑ i : Fin n, (a i * z i + b i * (z i) ^ 2)) :
    variance g (multivariateGaussian μ₀ (σ₀2 • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      ∑ i : Fin n, (a i ^ 2 + 2 * b i ^ 2) := by
  rw [multivariateGaussian_smul_one_eq_map_pi_stdGaussian μ₀ hσ,
    variance_map hg.aemeasurable (measurable_isoAffine μ₀ (Real.sqrt σ₀2)).aemeasurable]
  have hfun :
      g ∘ (fun z : Fin n → ℝ ↦ μ₀ + Real.sqrt σ₀2 • WithLp.toLp 2 z) =
        fun z : Fin n → ℝ ↦ c₀ + ∑ i : Fin n, (a i * z i + b i * (z i) ^ 2) :=
    funext hcomp
  rw [hfun]
  exact variance_coordQuad_pi c₀ a b

private lemma measurable_negLLR_isotropic {n : ℕ} (μ μRef : EuclideanSpace ℝ (Fin n))
    (v vRef : ℝ) :
    Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal μRef
          (vRef • (1 : Matrix (Fin n) (Fin n) ℝ)) y /
        TauCeti.Probability.multivariateGaussianPDFReal μ
          (v • (1 : Matrix (Fin n) (Fin n) ℝ)) y)) :=
  ((TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _).div
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _)).log

/-- Square-integrability of the isotropic Gaussian negative log-likelihood ratio under
`N(μ₀, σ₀2 I_n)`. -/
theorem memLp_negLLR_isotropic {n : ℕ} (μ₀ μ μRef : EuclideanSpace ℝ (Fin n))
    {σ₀2 v vRef : ℝ} (hσ : 0 < σ₀2) (hv : 0 < v) (hvRef : 0 < vRef) :
    MemLp
      (fun y ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal μRef
            (vRef • (1 : Matrix (Fin n) (Fin n) ℝ)) y /
          TauCeti.Probability.multivariateGaussianPDFReal μ
            (v • (1 : Matrix (Fin n) (Fin n) ℝ)) y))
      2 (multivariateGaussian μ₀ (σ₀2 • (1 : Matrix (Fin n) (Fin n) ℝ))) :=
  memLp_two_isoGaussian_coordQuad μ₀ hσ _ (measurable_negLLR_isotropic μ μRef v vRef)
    ((n : ℝ) / 2 * Real.log (v / vRef) +
      ‖μ₀ - μ‖ ^ 2 / (2 * v) - ‖μ₀ - μRef‖ ^ 2 / (2 * vRef))
    (fun i ↦ Real.sqrt σ₀2 * ((μ₀ i - μ i) / v - (μ₀ i - μRef i) / vRef))
    (fun _ ↦ σ₀2 / 2 * (v⁻¹ - vRef⁻¹))
    (negLLR_affine_eq μ₀ μ μRef hσ hv hvRef)

/-- Integrability of the isotropic Gaussian negative log-likelihood ratio under
`N(μ₀, σ₀2 I_n)`. -/
theorem integrable_negLLR_isotropic {n : ℕ} (μ₀ μ μRef : EuclideanSpace ℝ (Fin n))
    {σ₀2 v vRef : ℝ} (hσ : 0 < σ₀2) (hv : 0 < v) (hvRef : 0 < vRef) :
    Integrable
      (fun y ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal μRef
            (vRef • (1 : Matrix (Fin n) (Fin n) ℝ)) y /
          TauCeti.Probability.multivariateGaussianPDFReal μ
            (v • (1 : Matrix (Fin n) (Fin n) ℝ)) y))
      (multivariateGaussian μ₀ (σ₀2 • (1 : Matrix (Fin n) (Fin n) ℝ))) :=
  (memLp_negLLR_isotropic μ₀ μ μRef hσ hv hvRef).integrable one_le_two

/-- Exact expectation of the isotropic Gaussian negative log-likelihood ratio under
`N(μ₀, σ₀2 I_n)`. -/
theorem integral_negLLR_isotropic {n : ℕ} (hn : 0 < n)
    (μ₀ μ μRef : EuclideanSpace ℝ (Fin n))
    {σ₀2 v vRef : ℝ} (hσ : 0 < σ₀2) (hv : 0 < v) (hvRef : 0 < vRef) :
    ∫ y, Real.log (TauCeti.Probability.multivariateGaussianPDFReal μRef
            (vRef • (1 : Matrix (Fin n) (Fin n) ℝ)) y /
          TauCeti.Probability.multivariateGaussianPDFReal μ
            (v • (1 : Matrix (Fin n) (Fin n) ℝ)) y)
        ∂multivariateGaussian μ₀ (σ₀2 • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (n : ℝ) / 2 * (Real.log (v / vRef) +
        (σ₀2 + (n : ℝ)⁻¹ * ‖μ₀ - μ‖ ^ 2) / v -
        (σ₀2 + (n : ℝ)⁻¹ * ‖μ₀ - μRef‖ ^ 2) / vRef) := by
  rw [integral_isoGaussian_coordQuad μ₀ hσ _ (measurable_negLLR_isotropic μ μRef v vRef)
    ((n : ℝ) / 2 * Real.log (v / vRef) +
      ‖μ₀ - μ‖ ^ 2 / (2 * v) - ‖μ₀ - μRef‖ ^ 2 / (2 * vRef))
    (fun i ↦ Real.sqrt σ₀2 * ((μ₀ i - μ i) / v - (μ₀ i - μRef i) / vRef))
    (fun _ ↦ σ₀2 / 2 * (v⁻¹ - vRef⁻¹))
    (negLLR_affine_eq μ₀ μ μRef hσ hv hvRef)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp [hn_ne, hv.ne', hvRef.ne']
  ring

/-- Upper bound on the expected isotropic negative log-likelihood ratio when the reference
variance equals the misspecified oracle variance `σ₀2 + n⁻¹ ‖μ₀ - μRef‖^2`. -/
theorem integral_negLLR_isotropic_le_of_refVar {n : ℕ} (hn : 0 < n)
    (μ₀ μ μRef : EuclideanSpace ℝ (Fin n))
    {σ₀2 v vRef : ℝ} (hσ : 0 < σ₀2) (hv : 0 < v)
    (hvRef : vRef = σ₀2 + (n : ℝ)⁻¹ * ‖μ₀ - μRef‖ ^ 2) :
    ∫ y, Real.log (TauCeti.Probability.multivariateGaussianPDFReal μRef
            (vRef • (1 : Matrix (Fin n) (Fin n) ℝ)) y /
          TauCeti.Probability.multivariateGaussianPDFReal μ
            (v • (1 : Matrix (Fin n) (Fin n) ℝ)) y)
        ∂multivariateGaussian μ₀ (σ₀2 • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤
      (n : ℝ) / 2 * ((v - vRef) ^ 2 / (v * vRef) +
        |(n : ℝ)⁻¹ * ‖μ₀ - μ‖ ^ 2 - (n : ℝ)⁻¹ * ‖μ₀ - μRef‖ ^ 2| / v) := by
  have hvRef_pos : 0 < vRef := by
    rw [hvRef]
    have hnn : 0 ≤ (n : ℝ)⁻¹ * ‖μ₀ - μRef‖ ^ 2 := by positivity
    linarith
  rw [integral_negLLR_isotropic hn μ₀ μ μRef hσ hv hvRef_pos]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hlog : Real.log (v / vRef) ≤ v / vRef - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hv hvRef_pos)
  have hcancel : (σ₀2 + (n : ℝ)⁻¹ * ‖μ₀ - μRef‖ ^ 2) / vRef = 1 := by
    rw [← hvRef, div_self hvRef_pos.ne']
  have hsplit :
      (σ₀2 + (n : ℝ)⁻¹ * ‖μ₀ - μ‖ ^ 2) / v =
        vRef / v + ((n : ℝ)⁻¹ * ‖μ₀ - μ‖ ^ 2 - (n : ℝ)⁻¹ * ‖μ₀ - μRef‖ ^ 2) / v := by
    rw [hvRef]
    ring
  have habs :
      ((n : ℝ)⁻¹ * ‖μ₀ - μ‖ ^ 2 - (n : ℝ)⁻¹ * ‖μ₀ - μRef‖ ^ 2) / v ≤
        |(n : ℝ)⁻¹ * ‖μ₀ - μ‖ ^ 2 - (n : ℝ)⁻¹ * ‖μ₀ - μRef‖ ^ 2| / v :=
    div_le_div_of_nonneg_right (le_abs_self _) hv.le
  have hquad : v / vRef - 1 + vRef / v - 1 = (v - vRef) ^ 2 / (v * vRef) := by
    field_simp [hv.ne', hvRef_pos.ne']
    ring
  rw [hcancel, hsplit]
  linarith

/-- Exact variance of the isotropic Gaussian negative log-likelihood ratio under
`N(μ₀, σ₀2 I_n)`. -/
theorem variance_negLLR_isotropic {n : ℕ} (μ₀ μ μRef : EuclideanSpace ℝ (Fin n))
    {σ₀2 v vRef : ℝ} (hσ : 0 < σ₀2) (hv : 0 < v) (hvRef : 0 < vRef) :
    variance
      (fun y ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal μRef
            (vRef • (1 : Matrix (Fin n) (Fin n) ℝ)) y /
          TauCeti.Probability.multivariateGaussianPDFReal μ
            (v • (1 : Matrix (Fin n) (Fin n) ℝ)) y))
      (multivariateGaussian μ₀ (σ₀2 • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      σ₀2 * (∑ i : Fin n, ((μ₀ i - μ i) / v - (μ₀ i - μRef i) / vRef) ^ 2) +
        (n : ℝ) * σ₀2 ^ 2 / 2 * (v⁻¹ - vRef⁻¹) ^ 2 := by
  rw [variance_isoGaussian_coordQuad μ₀ hσ _ (measurable_negLLR_isotropic μ μRef v vRef)
    ((n : ℝ) / 2 * Real.log (v / vRef) +
      ‖μ₀ - μ‖ ^ 2 / (2 * v) - ‖μ₀ - μRef‖ ^ 2 / (2 * vRef))
    (fun i ↦ Real.sqrt σ₀2 * ((μ₀ i - μ i) / v - (μ₀ i - μRef i) / vRef))
    (fun _ ↦ σ₀2 / 2 * (v⁻¹ - vRef⁻¹))
    (negLLR_affine_eq μ₀ μ μRef hσ hv hvRef),
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt hσ.le]
  · ring

private lemma empResidual_affine_eq {n : ℕ} (μ₀ μRef : EuclideanSpace ℝ (Fin n))
    {σ₀2 : ℝ} (hσ : 0 < σ₀2) (z : Fin n → ℝ) :
    (n : ℝ)⁻¹ * ‖(μ₀ + Real.sqrt σ₀2 • WithLp.toLp 2 z) - μRef‖ ^ 2 -
        (σ₀2 + (n : ℝ)⁻¹ * ‖μ₀ - μRef‖ ^ 2) =
      (-σ₀2) + ∑ i : Fin n,
        ((2 * (n : ℝ)⁻¹ * Real.sqrt σ₀2 * (μ₀ i - μRef i)) * z i +
          ((n : ℝ)⁻¹ * σ₀2) * (z i) ^ 2) := by
  rw [norm_sq_affine_eq μ₀ μRef (Real.sqrt σ₀2) z, Real.sq_sqrt hσ.le,
    mul_add, Finset.mul_sum]
  have hsum :
      ∑ i : Fin n, (n : ℝ)⁻¹ * (2 * Real.sqrt σ₀2 * (μ₀ i - μRef i) * z i + σ₀2 * z i ^ 2) =
        ∑ i : Fin n,
          (2 * (n : ℝ)⁻¹ * Real.sqrt σ₀2 * (μ₀ i - μRef i) * z i +
            (n : ℝ)⁻¹ * σ₀2 * z i ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  ring

private lemma memLp_empResidual_isotropic {n : ℕ} (μ₀ μRef : EuclideanSpace ℝ (Fin n))
    {σ₀2 : ℝ} (hσ : 0 < σ₀2) :
    MemLp
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (n : ℝ)⁻¹ * ‖y - μRef‖ ^ 2 - (σ₀2 + (n : ℝ)⁻¹ * ‖μ₀ - μRef‖ ^ 2))
      2 (multivariateGaussian μ₀ (σ₀2 • (1 : Matrix (Fin n) (Fin n) ℝ))) :=
  memLp_two_isoGaussian_coordQuad μ₀ hσ _
    (by fun_prop)
    (-σ₀2)
    (fun i ↦ 2 * (n : ℝ)⁻¹ * Real.sqrt σ₀2 * (μ₀ i - μRef i))
    (fun _ ↦ (n : ℝ)⁻¹ * σ₀2)
    (empResidual_affine_eq μ₀ μRef hσ)

/-- The centered empirical average squared residual around `μRef` has mean zero under
`N(μ₀, σ₀2 I_n)`. -/
theorem integral_empResidual_isotropic {n : ℕ} (hn : 0 < n)
    (μ₀ μRef : EuclideanSpace ℝ (Fin n)) {σ₀2 : ℝ} (hσ : 0 < σ₀2) :
    ∫ y, ((n : ℝ)⁻¹ * ‖y - μRef‖ ^ 2 - (σ₀2 + (n : ℝ)⁻¹ * ‖μ₀ - μRef‖ ^ 2))
        ∂multivariateGaussian μ₀ (σ₀2 • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0 := by
  rw [integral_isoGaussian_coordQuad μ₀ hσ _
    (by fun_prop)
    (-σ₀2)
    (fun i ↦ 2 * (n : ℝ)⁻¹ * Real.sqrt σ₀2 * (μ₀ i - μRef i))
    (fun _ ↦ (n : ℝ)⁻¹ * σ₀2)
    (empResidual_affine_eq μ₀ μRef hσ)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp [hn_ne]
  ring

/-- Exact variance of the centered empirical average squared residual around `μRef` under
`N(μ₀, σ₀2 I_n)`. -/
theorem variance_empResidual_isotropic {n : ℕ} (hn : 0 < n)
    (μ₀ μRef : EuclideanSpace ℝ (Fin n)) {σ₀2 : ℝ} (hσ : 0 < σ₀2) :
    variance
      (fun y ↦ (n : ℝ)⁻¹ * ‖y - μRef‖ ^ 2 - (σ₀2 + (n : ℝ)⁻¹ * ‖μ₀ - μRef‖ ^ 2))
      (multivariateGaussian μ₀ (σ₀2 • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      4 * σ₀2 / (n : ℝ) * ((n : ℝ)⁻¹ * ‖μ₀ - μRef‖ ^ 2) + 2 * σ₀2 ^ 2 / (n : ℝ) := by
  rw [variance_isoGaussian_coordQuad μ₀ hσ _
    (by fun_prop)
    (-σ₀2)
    (fun i ↦ 2 * (n : ℝ)⁻¹ * Real.sqrt σ₀2 * (μ₀ i - μRef i))
    (fun _ ↦ (n : ℝ)⁻¹ * σ₀2)
    (empResidual_affine_eq μ₀ μRef hσ),
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hsum1 :
      ∑ i : Fin n, (2 * (n : ℝ)⁻¹ * Real.sqrt σ₀2 * (μ₀ i - μRef i)) ^ 2 =
        4 * σ₀2 / (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (μ₀ i - μRef i) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : Real.sqrt σ₀2 ^ 2 = σ₀2 := Real.sq_sqrt hσ.le
    calc
      (2 * (n : ℝ)⁻¹ * Real.sqrt σ₀2 * (μ₀ i - μRef i)) ^ 2
        = 4 * ((n : ℝ)⁻¹) ^ 2 * Real.sqrt σ₀2 ^ 2 * (μ₀ i - μRef i) ^ 2 := by ring
      _ = 4 * ((n : ℝ)⁻¹) ^ 2 * σ₀2 * (μ₀ i - μRef i) ^ 2 := by rw [hsq]
      _ = 4 * σ₀2 / (n : ℝ) * ((n : ℝ)⁻¹ * (μ₀ i - μRef i) ^ 2) := by
          field_simp [hn_ne]
  rw [hsum1]
  have hsum2 : (n : ℝ) * (2 * ((n : ℝ)⁻¹ * σ₀2) ^ 2) = 2 * σ₀2 ^ 2 / (n : ℝ) := by
    field_simp [hn_ne]
  rw [hsum2]

/-- Chebyshev deviation bound for the empirical average squared residual around the oracle
reference variance `σ₀2 + n⁻¹ ‖μ₀ - μRef‖^2`. -/
theorem measure_empResidual_ge_le {n : ℕ} (hn : 0 < n)
    (μ₀ μRef : EuclideanSpace ℝ (Fin n)) {σ₀2 t : ℝ} (hσ : 0 < σ₀2) (ht : 0 < t) :
    (multivariateGaussian μ₀ (σ₀2 • (1 : Matrix (Fin n) (Fin n) ℝ))).real
      {y | t ≤ |(n : ℝ)⁻¹ * ‖y - μRef‖ ^ 2 - (σ₀2 + (n : ℝ)⁻¹ * ‖μ₀ - μRef‖ ^ 2)|} ≤
      (4 * σ₀2 * ((n : ℝ)⁻¹ * ‖μ₀ - μRef‖ ^ 2) + 2 * σ₀2 ^ 2) / ((n : ℝ) * t ^ 2) := by
  let P₀ := multivariateGaussian μ₀ (σ₀2 • (1 : Matrix (Fin n) (Fin n) ℝ))
  let X : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ (n : ℝ)⁻¹ * ‖y - μRef‖ ^ 2 - (σ₀2 + (n : ℝ)⁻¹ * ‖μ₀ - μRef‖ ^ 2)
  have hmem : MemLp X 2 P₀ := memLp_empResidual_isotropic μ₀ μRef hσ
  have hmean : ∫ y, X y ∂P₀ = 0 := integral_empResidual_isotropic hn μ₀ μRef hσ
  have hvar : variance X P₀ =
      4 * σ₀2 / (n : ℝ) * ((n : ℝ)⁻¹ * ‖μ₀ - μRef‖ ^ 2) + 2 * σ₀2 ^ 2 / (n : ℝ) :=
    variance_empResidual_isotropic hn μ₀ μRef hσ
  have hcheb := meas_ge_le_variance_div_sq hmem ht
  change P₀ {y | t ≤ |X y - ∫ z, X z ∂P₀|} ≤ ENNReal.ofReal (variance X P₀ / t ^ 2) at hcheb
  rw [hmean] at hcheb
  simp only [sub_zero] at hcheb
  have hreal : P₀.real {y | t ≤ |X y|} ≤ variance X P₀ / t ^ 2 := by
    have hnn : 0 ≤ variance X P₀ / t ^ 2 := div_nonneg (variance_nonneg X P₀) (sq_nonneg t)
    calc
      P₀.real {y | t ≤ |X y|} = (P₀ {y | t ≤ |X y|}).toReal := rfl
      _ ≤ (ENNReal.ofReal (variance X P₀ / t ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = variance X P₀ / t ^ 2 := ENNReal.toReal_ofReal hnn
  have halg :
      (4 * σ₀2 / (n : ℝ) * ((n : ℝ)⁻¹ * ‖μ₀ - μRef‖ ^ 2) + 2 * σ₀2 ^ 2 / (n : ℝ)) / t ^ 2 =
        (4 * σ₀2 * ((n : ℝ)⁻¹ * ‖μ₀ - μRef‖ ^ 2) + 2 * σ₀2 ^ 2) / ((n : ℝ) * t ^ 2) := by
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    field_simp [hn_ne, ht.ne']
  exact hreal.trans_eq (by rw [hvar, halg])

/-! ### 4. Finite-Union-of-Subspaces Gaussian Empirical Process Supremum Tail Bound -/

/-- Non-asymptotic deviation bound for the supremum of normalized inner products between an
isotropic Gaussian noise vector and a finite union of `R`-balls in subspaces of dimension at
most `d`. -/
theorem measure_exists_subspace_inner_gt_le {n : ℕ} (hn : 0 < n) {σ₀2 : ℝ} (hσ : 0 < σ₀2)
    {ι : Type*} (s : Finset ι) (V : ι → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {d : ℕ} (hd : 0 < d) (hdim : ∀ j ∈ s, Module.finrank ℝ (V j) ≤ d)
    {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : 0 < t) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (σ₀2 • (1 : Matrix (Fin n) (Fin n) ℝ))).real
      {ε : EuclideanSpace ℝ (Fin n) |
        ∃ j ∈ s, ∃ v ∈ V j, ‖v‖ ≤ R ∧ t < (2 / (n : ℝ)) * |inner ℝ ε v|} ≤
      2 * (s.card : ℝ) * (d : ℝ) *
        Real.exp (-((n : ℝ) ^ 2 * t ^ 2) / (8 * σ₀2 * R ^ 2 * (d : ℝ))) := by
  let Pε := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    (σ₀2 • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hsubg : IsSubgaussianVec (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (Real.toNNReal σ₀2) Pε :=
    isSubgaussianVec_multivariateGaussian_zero_smul_one hσ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let u : ℝ := (n : ℝ) * t / (2 * R * Real.sqrt (d : ℝ))
  have hu_pos : 0 < u := by positivity
  let b : ∀ j : ι, OrthonormalBasis (Fin (Module.finrank ℝ (V j))) ℝ (V j) :=
    fun j ↦ stdOrthonormalBasis ℝ (V j)
  have hsubset :
      {ε : EuclideanSpace ℝ (Fin n) |
        ∃ j ∈ s, ∃ v ∈ V j, ‖v‖ ≤ R ∧ t < (2 / (n : ℝ)) * |inner ℝ ε v|} ⊆
      ⋃ j ∈ s, ⋃ r : Fin (Module.finrank ℝ (V j)),
        {ε : EuclideanSpace ℝ (Fin n) | u ≤
          |inner ℝ ((b j r : V j) : EuclideanSpace ℝ (Fin n)) ε|} := by
    intro ε hε
    rcases hε with ⟨j, hj, v, hv_mem, hv_norm, hlt⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    by_contra hnone
    push Not at hnone
    have hle_u : ∀ r : Fin (Module.finrank ℝ (V j)),
        |inner ℝ ε ((b j r : V j) : EuclideanSpace ℝ (Fin n))| ≤ u := fun r ↦ by
      rw [real_inner_comm]
      exact (hnone j hj r).le
    let v' : V j := ⟨v, hv_mem⟩
    have hv_eq : v = ∑ r : Fin (Module.finrank ℝ (V j)),
        inner ℝ (b j r) v' • ((b j r : V j) : EuclideanSpace ℝ (Fin n)) := by
      have hrepr := ((b j).sum_repr' v').symm
      have hval := congrArg Subtype.val hrepr
      simpa [v'] using hval
    have hinner :
        inner ℝ ε v = ∑ r : Fin (Module.finrank ℝ (V j)),
          inner ℝ (b j r) v' * inner ℝ ε ((b j r : V j) : EuclideanSpace ℝ (Fin n)) := by
      conv_lhs => rw [hv_eq]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [real_inner_smul_right]
    have hcs_sq :
        inner ℝ ε v ^ 2 ≤
          (∑ r : Fin (Module.finrank ℝ (V j)), inner ℝ (b j r) v' ^ 2) *
          (∑ r : Fin (Module.finrank ℝ (V j)),
            inner ℝ ε ((b j r : V j) : EuclideanSpace ℝ (Fin n)) ^ 2) := by
      rw [hinner]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hparseval :
        ∑ r : Fin (Module.finrank ℝ (V j)), inner ℝ (b j r) v' ^ 2 = ‖v‖ ^ 2 := by
      have hp := (b j).sum_sq_inner_right v'
      simpa [v'] using hp
    have hsum_eps :
        ∑ r : Fin (Module.finrank ℝ (V j)),
            inner ℝ ε ((b j r : V j) : EuclideanSpace ℝ (Fin n)) ^ 2 ≤
          (d : ℝ) * u ^ 2 := by
      calc
        ∑ r : Fin (Module.finrank ℝ (V j)),
            inner ℝ ε ((b j r : V j) : EuclideanSpace ℝ (Fin n)) ^ 2
          ≤ ∑ _r : Fin (Module.finrank ℝ (V j)), u ^ 2 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [← sq_abs]
            exact sq_le_sq'
              (by linarith [abs_nonneg (inner ℝ ε ((b j r : V j) : EuclideanSpace ℝ (Fin n))),
                hu_pos])
              (hle_u r)
        _ = (Module.finrank ℝ (V j) : ℝ) * u ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ) * u ^ 2 := by
            gcongr
            exact_mod_cast hdim j hj
    have hsq_bound : inner ℝ ε v ^ 2 ≤ ((n : ℝ) * t / 2) ^ 2 := by
      calc
        inner ℝ ε v ^ 2
          ≤ ‖v‖ ^ 2 * ((d : ℝ) * u ^ 2) := by
            rw [hparseval] at hcs_sq
            exact hcs_sq.trans (mul_le_mul_of_nonneg_left hsum_eps (sq_nonneg _))
        _ ≤ R ^ 2 * ((d : ℝ) * u ^ 2) := by
            gcongr
        _ = ((n : ℝ) * t / 2) ^ 2 := by
            simp only [u]
            have hdsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
            field_simp [hR.ne', (Real.sqrt_pos.mpr hd_pos).ne']
            nlinarith [hdsq]
    have habs_le : |inner ℝ ε v| ≤ (n : ℝ) * t / 2 := by
      have h1 := Real.sqrt_le_sqrt hsq_bound
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h1
      exact h1
    have hcontr : (2 / (n : ℝ)) * |inner ℝ ε v| ≤ t := by
      calc
        (2 / (n : ℝ)) * |inner ℝ ε v| ≤ (2 / (n : ℝ)) * ((n : ℝ) * t / 2) :=
          mul_le_mul_of_nonneg_left habs_le (by positivity)
        _ = t := by field_simp [hn_pos.ne']
    linarith
  have hsingle : ∀ j : ι, ∀ r : Fin (Module.finrank ℝ (V j)),
      Pε.real {ε : EuclideanSpace ℝ (Fin n) |
        u ≤ |inner ℝ ((b j r : V j) : EuclideanSpace ℝ (Fin n)) ε|} ≤
      2 * Real.exp (-((n : ℝ) ^ 2 * t ^ 2) / (8 * σ₀2 * R ^ 2 * (d : ℝ))) := by
    intro j r
    have hnorm1 : ‖((b j r : V j) : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := by
      have h1 : ‖b j r‖ = 1 := (b j).orthonormal.1 r
      have h2 : ‖((b j r : V j) : EuclideanSpace ℝ (Fin n))‖ = ‖b j r‖ := rfl
      rw [h2, h1]
    have hmgf := hsubg.hasSubgaussianMGF_inner_of_norm_le_one hnorm1
    have hcpos : (0 : ℝ≥0) < Real.toNNReal σ₀2 := Real.toNNReal_pos.mpr hσ
    have htail := hmgf.measure_abs_ge_le hcpos hu_pos.le
    have hexp :
        -u ^ 2 / (2 * (Real.toNNReal σ₀2 : ℝ)) =
          -((n : ℝ) ^ 2 * t ^ 2) / (8 * σ₀2 * R ^ 2 * (d : ℝ)) := by
      simp only [u, Real.coe_toNNReal σ₀2 hσ.le]
      have hdsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
      rw [div_pow, mul_pow, mul_pow, mul_pow, hdsq]
      field_simp [hσ.ne', hR.ne', hd_pos.ne']
      ring
    rw [hexp] at htail
    exact htail
  have hmono :
      Pε.real {ε : EuclideanSpace ℝ (Fin n) |
          ∃ j ∈ s, ∃ v ∈ V j, ‖v‖ ≤ R ∧ t < (2 / (n : ℝ)) * |inner ℝ ε v|} ≤
        Pε.real (⋃ j ∈ s, ⋃ r : Fin (Module.finrank ℝ (V j)),
          {ε : EuclideanSpace ℝ (Fin n) |
            u ≤ |inner ℝ ((b j r : V j) : EuclideanSpace ℝ (Fin n)) ε|}) :=
    measureReal_mono hsubset (measure_ne_top Pε _)
  have hunion1 :
      Pε.real (⋃ j ∈ s, ⋃ r : Fin (Module.finrank ℝ (V j)),
          {ε : EuclideanSpace ℝ (Fin n) |
            u ≤ |inner ℝ ((b j r : V j) : EuclideanSpace ℝ (Fin n)) ε|}) ≤
        ∑ j ∈ s, Pε.real (⋃ r : Fin (Module.finrank ℝ (V j)),
          {ε : EuclideanSpace ℝ (Fin n) |
            u ≤ |inner ℝ ((b j r : V j) : EuclideanSpace ℝ (Fin n)) ε|}) :=
    measureReal_biUnion_finset_le s _
  have hunion2 :
      ∑ j ∈ s, Pε.real (⋃ r : Fin (Module.finrank ℝ (V j)),
          {ε : EuclideanSpace ℝ (Fin n) |
            u ≤ |inner ℝ ((b j r : V j) : EuclideanSpace ℝ (Fin n)) ε|}) ≤
        ∑ j ∈ s, (d : ℝ) *
          (2 * Real.exp (-((n : ℝ) ^ 2 * t ^ 2) / (8 * σ₀2 * R ^ 2 * (d : ℝ)))) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hi :
        Pε.real (⋃ r ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ (V j)))),
            {ε : EuclideanSpace ℝ (Fin n) |
              u ≤ |inner ℝ ((b j r : V j) : EuclideanSpace ℝ (Fin n)) ε|}) ≤
          ∑ r ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ (V j)))),
            Pε.real {ε : EuclideanSpace ℝ (Fin n) |
              u ≤ |inner ℝ ((b j r : V j) : EuclideanSpace ℝ (Fin n)) ε|} :=
      measureReal_biUnion_finset_le Finset.univ _
    have hseteq :
        (⋃ r : Fin (Module.finrank ℝ (V j)),
          {ε : EuclideanSpace ℝ (Fin n) |
            u ≤ |inner ℝ ((b j r : V j) : EuclideanSpace ℝ (Fin n)) ε|}) =
        (⋃ r ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ (V j)))),
          {ε : EuclideanSpace ℝ (Fin n) |
            u ≤ |inner ℝ ((b j r : V j) : EuclideanSpace ℝ (Fin n)) ε|}) := by
      simp
    rw [hseteq]
    calc
      Pε.real (⋃ r ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ (V j)))),
          {ε : EuclideanSpace ℝ (Fin n) |
            u ≤ |inner ℝ ((b j r : V j) : EuclideanSpace ℝ (Fin n)) ε|})
        ≤ ∑ r : Fin (Module.finrank ℝ (V j)),
            Pε.real {ε : EuclideanSpace ℝ (Fin n) |
              u ≤ |inner ℝ ((b j r : V j) : EuclideanSpace ℝ (Fin n)) ε|} := hi
      _ ≤ ∑ _r : Fin (Module.finrank ℝ (V j)),
            (2 * Real.exp (-((n : ℝ) ^ 2 * t ^ 2) / (8 * σ₀2 * R ^ 2 * (d : ℝ)))) :=
          Finset.sum_le_sum fun r _ ↦ hsingle j r
      _ = (Module.finrank ℝ (V j) : ℝ) *
            (2 * Real.exp (-((n : ℝ) ^ 2 * t ^ 2) / (8 * σ₀2 * R ^ 2 * (d : ℝ)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) *
            (2 * Real.exp (-((n : ℝ) ^ 2 * t ^ 2) / (8 * σ₀2 * R ^ 2 * (d : ℝ)))) := by
          gcongr
          exact_mod_cast hdim j hj
  calc
    Pε.real {ε : EuclideanSpace ℝ (Fin n) |
        ∃ j ∈ s, ∃ v ∈ V j, ‖v‖ ≤ R ∧ t < (2 / (n : ℝ)) * |inner ℝ ε v|}
      ≤ ∑ j ∈ s, (d : ℝ) *
          (2 * Real.exp (-((n : ℝ) ^ 2 * t ^ 2) / (8 * σ₀2 * R ^ 2 * (d : ℝ)))) :=
        hmono.trans (hunion1.trans hunion2)
    _ = 2 * (s.card : ℝ) * (d : ℝ) *
          Real.exp (-((n : ℝ) ^ 2 * t ^ 2) / (8 * σ₀2 * R ^ 2 * (d : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-! ### 5. Jensen + Chebyshev Posterior Denominator Lower Bound -/

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  let m : ℝ := ∫ ω, f ω ∂μ
  have hnn : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have hexp :
      ∫ ω, (f ω - m) ^ 2 ∂μ = (∫ ω, f ω ^ 2 ∂μ) - m ^ 2 := by
    have h1 : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * m * f ω) + m ^ 2 := by
      ext ω; ring
    have hsub : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * f ω) μ :=
      hf2.sub (hf.const_mul (2 * m))
    have hadd :
        ∫ ω, ((f ω ^ 2 - 2 * m * f ω) + m ^ 2) ∂μ =
          (∫ ω, (f ω ^ 2 - 2 * m * f ω) ∂μ) + ∫ _ω : Ω, m ^ 2 ∂μ :=
      integral_add hsub (integrable_const (m ^ 2))
    rw [h1, hadd, integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change (∫ ω, f ω ^ 2 ∂μ) - 2 * m * m + m ^ 2 = (∫ ω, f ω ^ 2 ∂μ) - m ^ 2
    ring
  linarith

private lemma ofReal_exp_integral_le_lintegral {Θ : Type*} [MeasurableSpace Θ]
    (πMeasure : Measure Θ) [IsProbabilityMeasure πMeasure] {f : Θ → ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable f πMeasure) :
    ENNReal.ofReal (Real.exp (∫ θ, f θ ∂πMeasure)) ≤
      ∫⁻ θ, ENNReal.ofReal (Real.exp (f θ)) ∂πMeasure := by
  by_cases htop : ∫⁻ θ, ENNReal.ofReal (Real.exp (f θ)) ∂πMeasure = ⊤
  · rw [htop]; exact le_top
  · have hexp_int : Integrable (fun θ ↦ Real.exp (f θ)) πMeasure := by
      refine ⟨(Real.continuous_exp.measurable.comp hf_meas).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact lt_top_iff_ne_top.mpr htop
    have hjensen : Real.exp (∫ θ, f θ ∂πMeasure) ≤ ∫ θ, Real.exp (f θ) ∂πMeasure :=
      convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hf_int hexp_int
    calc
      ENNReal.ofReal (Real.exp (∫ θ, f θ ∂πMeasure))
        ≤ ENNReal.ofReal (∫ θ, Real.exp (f θ) ∂πMeasure) := ENNReal.ofReal_le_ofReal hjensen
      _ = ∫⁻ θ, ENNReal.ofReal (Real.exp (f θ)) ∂πMeasure :=
          ofReal_integral_eq_lintegral_ofReal hexp_int
            (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)

/-- High-probability lower bound on the prior-integrated exponential log-likelihood ratio
`∫⁻ θ, exp (L θ y) ∂π`, obtained by applying Jensen's inequality in `θ` and Chebyshev's
inequality in `y`. -/
theorem measure_integral_exp_lt_le_of_mean_var {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y]
    {P : Measure Y} [IsProbabilityMeasure P]
    (πMeasure : Measure Θ) [IsProbabilityMeasure πMeasure]
    {L : Θ → Y → ℝ} {A B δ : ℝ} (hδ : 0 < δ)
    (hL_meas : Measurable (Function.uncurry L))
    (hL_int : Integrable (Function.uncurry L) (πMeasure.prod P))
    (hL_sq_int : Integrable (fun p : Θ × Y ↦ L p.1 p.2 ^ 2) (πMeasure.prod P))
    (hmean : ∀ θ, ∫ y, (-L θ y) ∂P ≤ A)
    (hvar : ∀ θ, variance (fun y ↦ -L θ y) P ≤ B) :
    P.real {y : Y | ∫⁻ θ, ENNReal.ofReal (Real.exp (L θ y)) ∂πMeasure <
        ENNReal.ofReal (Real.exp (-(A + δ)))} ≤
      B / δ ^ 2 := by
  let W : Y → ℝ := fun y ↦ ∫ θ, (-L θ y) ∂πMeasure
  let μL : Θ → ℝ := fun θ ↦ ∫ y, (-L θ y) ∂P
  have hnegL_int : Integrable (Function.uncurry fun θ y ↦ -L θ y) (πMeasure.prod P) := hL_int.neg
  have hW_int : Integrable W P := hnegL_int.integral_prod_right
  have hμL_int : Integrable μL πMeasure := hnegL_int.integral_prod_left
  have hW_mean_eq : ∫ y, W y ∂P = ∫ θ, μL θ ∂πMeasure :=
    (integral_integral_swap hnegL_int).symm
  have hW_mean_le : ∫ y, W y ∂P ≤ A := by
    rw [hW_mean_eq]
    calc
      ∫ θ, μL θ ∂πMeasure ≤ ∫ _θ, A ∂πMeasure := integral_mono hμL_int (integrable_const A) hmean
      _ = A := by simp
  have hW_meas : AEStronglyMeasurable W P :=
    (hL_meas.neg.stronglyMeasurable.integral_prod_left).aestronglyMeasurable
  have hW_sq_ae : ∀ᵐ y ∂P, W y ^ 2 ≤ ∫ θ, L θ y ^ 2 ∂πMeasure := by
    filter_upwards [hL_int.prod_left_ae, hL_sq_int.prod_left_ae] with y hy1 hy2
    have hsq := sq_integral_le_integral_sq hy1.neg (by simpa using hy2)
    simpa [W] using hsq
  have hW_memLp : MemLp W 2 P := by
    rw [memLp_two_iff_integrable_sq_norm hW_meas]
    refine (hL_sq_int.integral_prod_right).mono'
      (hW_meas.norm.pow 2) ?_
    filter_upwards [hW_sq_ae] with y hy
    simpa [Real.norm_eq_abs, sq_abs] using hy
  have hμL_sq_ae : ∀ᵐ θ ∂πMeasure, μL θ ^ 2 ≤ ∫ y, L θ y ^ 2 ∂P := by
    filter_upwards [hL_int.prod_right_ae, hL_sq_int.prod_right_ae] with θ hθ1 hθ2
    have hsq := sq_integral_le_integral_sq hθ1.neg (by simpa using hθ2)
    simpa [μL] using hsq
  have hμL_meas : StronglyMeasurable μL :=
    hL_meas.neg.stronglyMeasurable.integral_prod_right
  have hμL_sq_int : Integrable (fun θ ↦ μL θ ^ 2) πMeasure := by
    refine (hL_sq_int.integral_prod_left).mono' (hμL_meas.pow 2).aestronglyMeasurable ?_
    filter_upwards [hμL_sq_ae] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (μL θ))]
    exact hθ
  have hcenter_sq_int :
      Integrable (fun p : Θ × Y ↦ (-L p.1 p.2 - μL p.1) ^ 2) (πMeasure.prod P) := by
    have hdom : Integrable (fun p : Θ × Y ↦ 2 * L p.1 p.2 ^ 2 + 2 * μL p.1 ^ 2)
        (πMeasure.prod P) :=
      (hL_sq_int.const_mul 2).add ((hμL_sq_int.comp_fst P).const_mul 2)
    have hcenter_meas :
        AEStronglyMeasurable (fun p : Θ × Y ↦ (-L p.1 p.2 - μL p.1) ^ 2) (πMeasure.prod P) :=
      ((hL_meas.neg.sub (hμL_meas.measurable.comp measurable_fst)).pow_const 2).aestronglyMeasurable
    refine hdom.mono' hcenter_meas ?_
    refine Filter.Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (-L p.1 p.2 + μL p.1)]
  have hW_var_le : variance W P ≤ B := by
    rw [variance_eq_integral hW_memLp.aemeasurable]
    have hpt : ∀ᵐ y ∂P, (W y - ∫ y', W y' ∂P) ^ 2 ≤ ∫ θ, (-L θ y - μL θ) ^ 2 ∂πMeasure := by
      filter_upwards [hL_int.prod_left_ae, hcenter_sq_int.prod_left_ae] with y hy1 hy2
      have hy_neg : Integrable (fun θ ↦ -L θ y) πMeasure := hy1.neg
      have hsub_eq : W y - ∫ y', W y' ∂P = ∫ θ, (-L θ y - μL θ) ∂πMeasure := by
        rw [hW_mean_eq, ← integral_sub hy_neg hμL_int]
      rw [hsub_eq]
      exact sq_integral_le_integral_sq (hy_neg.sub hμL_int) hy2
    have hint_lhs : Integrable (fun y ↦ (W y - ∫ y', W y' ∂P) ^ 2) P :=
      (hW_memLp.sub (memLp_const _)).integrable_sq
    calc
      ∫ y, (W y - ∫ y', W y' ∂P) ^ 2 ∂P
        ≤ ∫ y, (∫ θ, (-L θ y - μL θ) ^ 2 ∂πMeasure) ∂P :=
          integral_mono_ae hint_lhs hcenter_sq_int.integral_prod_right hpt
      _ = ∫ θ, (∫ y, (-L θ y - μL θ) ^ 2 ∂P) ∂πMeasure :=
          (integral_integral_swap hcenter_sq_int).symm
      _ ≤ ∫ _θ, B ∂πMeasure := by
          refine integral_mono_ae hcenter_sq_int.integral_prod_left (integrable_const B) ?_
          filter_upwards [hL_sq_int.prod_right_ae] with θ _
          have hmeas_θ : Measurable (fun y ↦ -L θ y) :=
            (hL_meas.comp (measurable_const.prodMk measurable_id)).neg
          rw [← variance_eq_integral hmeas_θ.aemeasurable]
          exact hvar θ
      _ = B := by simp
  have hbad_ae : ∀ᵐ y ∂P,
      y ∈ {y : Y | ∫⁻ θ, ENNReal.ofReal (Real.exp (L θ y)) ∂πMeasure <
          ENNReal.ofReal (Real.exp (-(A + δ)))} →
      y ∈ {y : Y | δ ≤ |W y - P[W]|} := by
    filter_upwards [hL_int.prod_left_ae] with y hy_int hy_bad
    have hy_bad' :
        ∫⁻ θ, ENNReal.ofReal (Real.exp (L θ y)) ∂πMeasure <
          ENNReal.ofReal (Real.exp (-(A + δ))) := hy_bad
    have hmeas_y : Measurable (fun θ ↦ L θ y) :=
      hL_meas.comp (measurable_id.prodMk measurable_const)
    have hjensen := ofReal_exp_integral_le_lintegral πMeasure hmeas_y hy_int
    have hnegW : ∫ θ, L θ y ∂πMeasure = -W y := by
      simp [W, integral_neg]
    rw [hnegW] at hjensen
    have hlt_enn :
        ENNReal.ofReal (Real.exp (-W y)) < ENNReal.ofReal (Real.exp (-(A + δ))) :=
      lt_of_le_of_lt hjensen hy_bad'
    have hlt_exp : Real.exp (-W y) < Real.exp (-(A + δ)) :=
      (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp hlt_enn
    have hlt_neg : -W y < -(A + δ) := Real.exp_lt_exp.mp hlt_exp
    have hgt : δ < W y - P[W] := by linarith
    exact le_trans hgt.le (le_abs_self _)
  have hmeas_le :
      P {y : Y | ∫⁻ θ, ENNReal.ofReal (Real.exp (L θ y)) ∂πMeasure <
          ENNReal.ofReal (Real.exp (-(A + δ)))} ≤
        P {y : Y | δ ≤ |W y - P[W]|} :=
    measure_mono_ae hbad_ae
  have hcheb : P {y : Y | δ ≤ |W y - P[W]|} ≤ ENNReal.ofReal (variance W P / δ ^ 2) :=
    meas_ge_le_variance_div_sq hW_memLp hδ
  have hB_nonneg : 0 ≤ B := le_trans (variance_nonneg W P) hW_var_le
  have hbound_enn :
      P {y : Y | ∫⁻ θ, ENNReal.ofReal (Real.exp (L θ y)) ∂πMeasure <
          ENNReal.ofReal (Real.exp (-(A + δ)))} ≤
        ENNReal.ofReal (B / δ ^ 2) :=
    hmeas_le.trans (hcheb.trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hW_var_le (sq_nonneg δ))))
  calc
    P.real {y : Y | ∫⁻ θ, ENNReal.ofReal (Real.exp (L θ y)) ∂πMeasure <
        ENNReal.ofReal (Real.exp (-(A + δ)))}
      = (P {y : Y | ∫⁻ θ, ENNReal.ofReal (Real.exp (L θ y)) ∂πMeasure <
          ENNReal.ofReal (Real.exp (-(A + δ)))}).toReal := rfl
    _ ≤ (ENNReal.ofReal (B / δ ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_enn
    _ = B / δ ^ 2 := ENNReal.toReal_ofReal (div_nonneg hB_nonneg (sq_nonneg δ))

/-! ### 6. Non-Degenerate Witness -/

/-- Concrete non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` simultaneously verifying
the profile likelihood bound, the exact expected negative log-likelihood ratio, and the exact
variance of the negative log-likelihood ratio. -/
theorem exists_misspecifiedOracleAnnulus_witness :
    ∃ (μ₀ μ μRef y : EuclideanSpace ℝ (Fin 2)) (σ₀2 v vRef : ℝ),
      0 < σ₀2 ∧ 0 < v ∧ 0 < vRef ∧ 0 < (2 : ℝ)⁻¹ * ‖y - μ‖ ^ 2 ∧
      TauCeti.Probability.multivariateGaussianPDFReal μ
          (v • (1 : Matrix (Fin 2) (Fin 2) ℝ)) y ≤
        (2 * Real.pi * ((2 : ℝ)⁻¹ * ‖y - μ‖ ^ 2)) ^ (-(2 : ℝ) / 2) *
          Real.exp (-(2 : ℝ) / 2) ∧
      ∫ x, Real.log (TauCeti.Probability.multivariateGaussianPDFReal μRef
              (vRef • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x /
            TauCeti.Probability.multivariateGaussianPDFReal μ
              (v • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x)
          ∂multivariateGaussian μ₀ (σ₀2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        (2 : ℝ) / 2 * (Real.log (v / vRef) +
          (σ₀2 + (2 : ℝ)⁻¹ * ‖μ₀ - μ‖ ^ 2) / v -
          (σ₀2 + (2 : ℝ)⁻¹ * ‖μ₀ - μRef‖ ^ 2) / vRef) ∧
      0 < variance
        (fun x ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal μRef
              (vRef • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x /
            TauCeti.Probability.multivariateGaussianPDFReal μ
              (v • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x))
        (multivariateGaussian μ₀ (σ₀2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  let μ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let μRef : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  have hQ : (0 : ℝ) < (2 : ℝ)⁻¹ * ‖y - μ‖ ^ 2 := by
    have hnorm : ‖y - μ‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [y, μ, Fin.sum_univ_two]
      norm_num
    rw [hnorm]
    norm_num
  refine ⟨μ₀, μ, μRef, y, 1, 2, 1, by norm_num, by norm_num, by norm_num, hQ, ?_, ?_, ?_⟩
  · simpa using multivariateGaussianPDFReal_smul_one_le_profile (n := 2) (by decide)
      μ y (v := 2) (by norm_num) (by simpa using hQ)
  · simpa using integral_negLLR_isotropic (n := 2) (by decide) μ₀ μ μRef
      (σ₀2 := 1) (v := 2) (vRef := 1) (by norm_num) (by norm_num) (by norm_num)
  · rw [variance_negLLR_isotropic μ₀ μ μRef (by norm_num) (by norm_num) (by norm_num)]
    simp [μ₀, μ, μRef, Fin.sum_univ_two]
    norm_num

end ProbabilityTheory
