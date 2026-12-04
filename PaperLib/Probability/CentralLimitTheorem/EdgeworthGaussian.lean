module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.Probability.Cdf

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Hermite Identities and Edgeworth Gaussian-Mixture Bridge

Fundamental differential, cumulative, and Fourier identities for probabilists' Hermite-weighted
standard Gaussian densities, finite Edgeworth signed densities and cumulative distribution
functions, uniform domination by a variance-$2$ Gaussian density, and the positive
Gaussian-mixture bridge for Esseen smoothing.

## Main declarations

- **Hermite–Gaussian differential, cumulative, and Fourier identities**:
  `ProbabilityTheory.hasDerivAt_neg_hermite_mul_gaussianPDFReal`,
  `ProbabilityTheory.integrable_hermite_mul_gaussianPDFReal`,
  `ProbabilityTheory.integral_Iic_hermite_succ_mul_gaussianPDFReal`,
  `ProbabilityTheory.integral_hermite_succ_mul_gaussianPDFReal_eq_zero`,
  `ProbabilityTheory.integral_cexp_I_mul_hermite_mul_gaussianPDFReal`.
- **Finite Edgeworth signed density, CDF, and characteristic function**:
  `ProbabilityTheory.finiteEdgeworthDensity`, `ProbabilityTheory.edgeworthCdf`,
  `ProbabilityTheory.finiteEdgeworthCharFun`,
  `ProbabilityTheory.continuous_finiteEdgeworthDensity`,
  `ProbabilityTheory.integrable_finiteEdgeworthDensity`,
  `ProbabilityTheory.integral_finiteEdgeworthDensity_eq_one`,
  `ProbabilityTheory.hasDerivAt_edgeworthCdf`,
  `ProbabilityTheory.integral_Iic_finiteEdgeworthDensity`,
  `ProbabilityTheory.integral_cexp_I_mul_finiteEdgeworthDensity`.
- **Gaussian domination bounds**:
  `ProbabilityTheory.abs_hermite_mul_gaussianPDFReal_le_gaussianPDFReal_two`,
  `ProbabilityTheory.exists_bound_abs_sum_hermite_mul_gaussianPDFReal`.
- **Positive Gaussian-mixture smoothing bridge**:
  `ProbabilityTheory.edgeworthBlendDensity`, `ProbabilityTheory.edgeworthBlendMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_edgeworthBlendMeasure`,
  `ProbabilityTheory.cdf_edgeworthBlendMeasure_eq`,
  `ProbabilityTheory.charFun_edgeworthBlendMeasure_eq`,
  `ProbabilityTheory.abs_cdf_edgeworthBlendMeasure_sub_le`,
  `ProbabilityTheory.blendWithGaussianTwo`,
  `ProbabilityTheory.isProbabilityMeasure_blendWithGaussianTwo`,
  `ProbabilityTheory.cdf_blendWithGaussianTwo_eq`,
  `ProbabilityTheory.charFun_blendWithGaussianTwo_eq`,
  `ProbabilityTheory.cdf_blendWithGaussianTwo_sub_edgeworthBlendMeasure`,
  `ProbabilityTheory.charFun_blendWithGaussianTwo_sub_edgeworthBlendMeasure`,
  `ProbabilityTheory.measure_blendProb_eq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Hermite–Gaussian Differential, Cumulative, and Fourier Identities -/

section HermiteGaussian

/-- **Rodrigues differential identity**: the derivative of `-H_k(x) φ(x)` with respect to `x`
equals `H_{k+1}(x) φ(x)`, where `H_k = Polynomial.hermite k` is the `k`-th probabilists'
Hermite polynomial and `φ = gaussianPDFReal 0 1` is the standard Gaussian density. -/
theorem hasDerivAt_neg_hermite_mul_gaussianPDFReal (k : ℕ) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ -(Polynomial.aeval t (Polynomial.hermite k) * gaussianPDFReal 0 1 t))
      (Polynomial.aeval x (Polynomial.hermite (k + 1)) * gaussianPDFReal 0 1 x) x := by
  have hpdf : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
    simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
  refine ((((Polynomial.hermite k).hasDerivAt_aeval x).mul hpdf).neg).congr_deriv ?_
  rw [Polynomial.hermite_succ]
  simp only [map_sub, map_mul, aeval_X]
  ring

private lemma integrable_aeval_gaussianReal (p : ℤ[X]) :
    Integrable (fun t : ℝ ↦ Polynomial.aeval t p) (gaussianReal 0 1) := by
  induction p using Polynomial.induction_on' with
  | monomial n c =>
    have hpow : Integrable (fun t : ℝ ↦ t ^ n) (gaussianReal 0 1) := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hnorm : Integrable (fun t : ℝ ↦ ‖t ^ n‖) (gaussianReal 0 1) := by
          simpa only [id_eq, norm_pow] using
            (memLp_id_gaussianReal (μ := 0) (v := 1) n).integrable_norm_pow hn
        exact hnorm.mono' (by fun_prop) (Eventually.of_forall fun _ ↦ le_rfl)
    simpa [aeval_monomial] using hpow.const_mul (c : ℝ)
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq

/-- Every Hermite polynomial weighted by the standard Gaussian density `φ` is Lebesgue integrable
on `ℝ`. -/
theorem integrable_hermite_mul_gaussianPDFReal (m : ℕ) :
    Integrable (fun t : ℝ ↦ Polynomial.aeval t (Polynomial.hermite m) * gaussianPDFReal 0 1 t)
      volume := by
  refine ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    one_ne_zero).mp (integrable_aeval_gaussianReal (Polynomial.hermite m))).congr ?_
  exact Eventually.of_forall fun _ ↦ by simp [smul_eq_mul, mul_comm]

private lemma tendsto_polynomial_mul_exp_neg_sq_atTop (p : ℝ[X]) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ p.eval x * Real.exp (-c * x ^ 2)) atTop (𝓝 0) := by
  let q : ℝ[X] := p.sum fun i a ↦ Polynomial.monomial i (|a| / c ^ i)
  have hq : Tendsto (fun x : ℝ ↦ q.eval (c * x) * Real.exp (-c * x)) atTop (𝓝 0) := by
    have hlim := (Polynomial.tendsto_div_exp_atTop q).comp (Filter.tendsto_id.const_mul_atTop hc)
    refine hlim.congr fun x ↦ ?_
    simp [Function.comp_apply, id_eq, Real.exp_neg, div_eq_mul_inv]
  refine squeeze_zero_norm' ?_ hq
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hpoly : |p.eval x| ≤ q.eval (c * x) := by
    rw [Polynomial.eval_eq_sum]
    dsimp only [q]
    rw [Polynomial.eval_sum]
    calc
      |p.sum fun i a ↦ a * x ^ i|
        ≤ p.sum fun i a ↦ |a * x ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ = p.sum fun i a ↦ (Polynomial.monomial i (|a| / c ^ i)).eval (c * x) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only
        rw [Polynomial.eval_monomial, abs_mul, abs_of_nonneg (pow_nonneg hx0 i), mul_pow]
        field_simp [pow_ne_zero i hc.ne']
  have hxsq : x ≤ x ^ 2 := by nlinarith
  have hexp : Real.exp (-c * x ^ 2) ≤ Real.exp (-c * x) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul hpoly hexp (Real.exp_pos _).le (le_trans (abs_nonneg _) hpoly)

private lemma tendsto_hermite_mul_gaussianPDFReal_atBot (k : ℕ) :
    Tendsto (fun t : ℝ ↦ Polynomial.aeval t (Polynomial.hermite k) * gaussianPDFReal 0 1 t)
      atBot (𝓝 0) := by
  let p : ℝ[X] := (Polynomial.hermite k).map (algebraMap ℤ ℝ)
  have htop := (tendsto_polynomial_mul_exp_neg_sq_atTop (p.comp (-Polynomial.X))
    (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  rw [mul_zero] at htop
  have hbot := htop.comp tendsto_neg_atBot_atTop
  refine hbot.congr fun t ↦ ?_
  simp only [Function.comp_apply, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
    neg_neg, Polynomial.eval_map, Polynomial.aeval_def,
    TauCeti.Probability.gaussianPDFReal_zero_one, p]
  have hexp : Real.exp (-(1 / 2 : ℝ) * (-t) ^ 2) = Real.exp (-(t ^ 2 / 2)) := by congr 1; ring
  rw [hexp]
  ring

/-- **Semi-infinite Hermite–Gaussian integral**: for every `k : ℕ` and `x : ℝ`,
`∫ t in (-∞, x], H_{k+1}(t) φ(t) dt = -H_k(x) φ(x)`. -/
theorem integral_Iic_hermite_succ_mul_gaussianPDFReal (k : ℕ) (x : ℝ) :
    ∫ t in Set.Iic x, Polynomial.aeval t (Polynomial.hermite (k + 1)) * gaussianPDFReal 0 1 t =
      -(Polynomial.aeval x (Polynomial.hermite k) * gaussianPDFReal 0 1 x) := by
  have hlim : Tendsto
      (fun t : ℝ ↦ -(Polynomial.aeval t (Polynomial.hermite k) * gaussianPDFReal 0 1 t))
      atBot (𝓝 0) := by
    simpa using (tendsto_hermite_mul_gaussianPDFReal_atBot k).neg
  rw [integral_Iic_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hasDerivAt_neg_hermite_mul_gaussianPDFReal k t)
    (integrable_hermite_mul_gaussianPDFReal (k + 1)).integrableOn hlim, sub_zero]

/-- **Vanishing full-line integral**: for every `k : ℕ`, `∫ t : ℝ, H_{k+1}(t) φ(t) dt = 0`. -/
theorem integral_hermite_succ_mul_gaussianPDFReal_eq_zero (k : ℕ) :
    ∫ t : ℝ, Polynomial.aeval t (Polynomial.hermite (k + 1)) * gaussianPDFReal 0 1 t = 0 := by
  have hbot : Tendsto
      (fun t : ℝ ↦ -(Polynomial.aeval t (Polynomial.hermite k) * gaussianPDFReal 0 1 t))
      atBot (𝓝 0) := by
    simpa using (tendsto_hermite_mul_gaussianPDFReal_atBot k).neg
  have htop : Tendsto
      (fun t : ℝ ↦ -(Polynomial.aeval t (Polynomial.hermite k) * gaussianPDFReal 0 1 t))
      atTop (𝓝 0) := by
    have h1 := (tendsto_polynomial_mul_exp_neg_sq_atTop
      ((Polynomial.hermite k).map (algebraMap ℤ ℝ)) (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (-(Real.sqrt (2 * Real.pi))⁻¹)
    rw [mul_zero] at h1
    refine h1.congr fun t ↦ ?_
    simp only [Polynomial.eval_map, Polynomial.aeval_def,
      TauCeti.Probability.gaussianPDFReal_zero_one]
    have hexp : Real.exp (-(1 / 2 : ℝ) * t ^ 2) = Real.exp (-(t ^ 2 / 2)) := by congr 1; ring
    rw [hexp]
    ring
  rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_neg_hermite_mul_gaussianPDFReal k)
    (integrable_hermite_mul_gaussianPDFReal (k + 1)) hbot htop, sub_self]

private lemma integrable_cexp_I_mul_hermite_mul_gaussianPDFReal (k : ℕ) (t : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
      ((Polynomial.aeval x (Polynomial.hermite k) * gaussianPDFReal 0 1 x : ℝ) : ℂ)) volume := by
  have hreal := (integrable_hermite_mul_gaussianPDFReal k).norm
  have hpoly : Continuous (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite k)) :=
    (Polynomial.hermite k).continuous_eval₂ (algebraMap ℤ ℝ)
  have hpdf : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]; fun_prop
  have haes : AEStronglyMeasurable
      (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        ((Polynomial.aeval x (Polynomial.hermite k) * gaussianPDFReal 0 1 x : ℝ) : ℂ))
      volume :=
    ((Complex.continuous_exp.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp (hpoly.mul hpdf))).aestronglyMeasurable
  refine hreal.mono' haes (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_exp, Complex.norm_real]
  have hre : (Complex.I * (t : ℂ) * (x : ℂ)).re = 0 := by simp [mul_assoc]
  rw [hre, Real.exp_zero, one_mul]

/-- **Fourier transform of Hermite-weighted standard Gaussian density**: for every `k : ℕ` and
`t : ℝ`, `∫ x : ℝ, exp(i t x) H_k(x) φ(x) dx = (i t)^k exp(-t^2 / 2)`. -/
theorem integral_cexp_I_mul_hermite_mul_gaussianPDFReal (k : ℕ) (t : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        ((Polynomial.aeval x (Polynomial.hermite k) * gaussianPDFReal 0 1 x : ℝ) : ℂ) =
      (Complex.I * (t : ℂ)) ^ k * Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
  induction k with
  | zero =>
    have h0 := charFun_gaussianReal (μ := 0) (v := 1) t
    rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul one_ne_zero] at h0
    simp only [hermite_zero, map_one, one_mul, pow_zero, Complex.ofReal_zero, mul_zero, zero_mul,
      NNReal.coe_one, Complex.ofReal_one, zero_sub] at h0 ⊢
    refine Eq.trans ?_ h0
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.real_smul, mul_comm]
    congr 2
    ring
  | succ k ih =>
    let u : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))
    let u' : ℝ → ℂ := fun x ↦ (Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))
    let v : ℝ → ℂ := fun x ↦
      ((-(Polynomial.aeval x (Polynomial.hermite k) * gaussianPDFReal 0 1 x) : ℝ) : ℂ)
    let v' : ℝ → ℂ := fun x ↦
      ((Polynomial.aeval x (Polynomial.hermite (k + 1)) * gaussianPDFReal 0 1 x : ℝ) : ℂ)
    have hu : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (t : ℂ) * (s : ℂ))
          (Complex.I * (t : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (t : ℂ))
      simpa [u, u', mul_comm] using hlin.cexp
    have hv : ∀ x : ℝ, HasDerivAt v (v' x) x := fun x ↦ by
      have hc := (Complex.ofRealCLM.hasFDerivAt (x :=
        -(Polynomial.aeval x (Polynomial.hermite k) * gaussianPDFReal 0 1 x))).comp x
        (hasDerivAt_neg_hermite_mul_gaussianPDFReal k x).hasFDerivAt
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul, Complex.ofRealCLM_apply] using
        hc.hasDerivAt
    have huv' : Integrable (u * v') volume :=
      integrable_cexp_I_mul_hermite_mul_gaussianPDFReal (k + 1) t
    have hu'v : Integrable (u' * v) volume := by
      refine ((integrable_cexp_I_mul_hermite_mul_gaussianPDFReal k t).const_mul
        (-(Complex.I * (t : ℂ)))).congr (Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.mul_apply, u', v, Complex.ofReal_neg]
      ring
    have huv : Integrable (u * v) volume := by
      refine (integrable_cexp_I_mul_hermite_mul_gaussianPDFReal k t).neg.congr
        (Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.mul_apply, Pi.neg_apply, u, v, Complex.ofReal_neg]
      ring
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ ↦ hu x) (fun x _ ↦ hv x) huv' hu'v huv
    have hleft : ∫ x : ℝ, u x * v' x =
        ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
          ((Polynomial.aeval x (Polynomial.hermite (k + 1)) * gaussianPDFReal 0 1 x : ℝ) : ℂ) :=
      rfl
    have hright : ∫ x : ℝ, u' x * v x =
        -(Complex.I * (t : ℂ)) * ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
          ((Polynomial.aeval x (Polynomial.hermite k) * gaussianPDFReal 0 1 x : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [u', v, Complex.ofReal_neg]
      ring
    rw [← hleft, hibp, hright, ih, pow_succ']
    ring

end HermiteGaussian

/-! ### 2. Finite Edgeworth Signed Density, CDF, and Characteristic Function -/

section EdgeworthExpansions

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y : ℝ ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {μ : Measure ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun y : ℝ ↦ ∑ i ∈ s, f i y) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite order-`N` Edgeworth signed density with coefficient sequence `c : ℕ → ℝ`:
`φ_{N,c}(y) = φ(y) + ∑_{k=1}^N c_k H_k(y) φ(y)`. -/
def finiteEdgeworthDensity (N : ℕ) (c : ℕ → ℝ) (y : ℝ) : ℝ :=
  gaussianPDFReal 0 1 y +
    ∑ k ∈ Finset.Icc 1 N,
      c k * (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y)

/-- Functional form of `ProbabilityTheory.finiteEdgeworthDensity`. -/
lemma finiteEdgeworthDensity_def (N : ℕ) (c : ℕ → ℝ) :
    finiteEdgeworthDensity N c = fun y ↦ gaussianPDFReal 0 1 y + ∑ k ∈ Finset.Icc 1 N,
      c k * (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y) := rfl

/-- Evaluation formula for `ProbabilityTheory.finiteEdgeworthDensity`. -/
@[grind =] lemma finiteEdgeworthDensity_apply (N : ℕ) (c : ℕ → ℝ) (y : ℝ) :
    finiteEdgeworthDensity N c y = gaussianPDFReal 0 1 y + ∑ k ∈ Finset.Icc 1 N,
      c k * (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y) := rfl

/-- Order-`0` `finiteEdgeworthDensity` reduces to the standard Gaussian density
`gaussianPDFReal 0 1`. -/
@[simp] lemma finiteEdgeworthDensity_zero (c : ℕ → ℝ) (y : ℝ) :
    finiteEdgeworthDensity 0 c y = gaussianPDFReal 0 1 y := by
  simp [finiteEdgeworthDensity_apply]

/-- Continuity of the finite Edgeworth signed density `finiteEdgeworthDensity N c`. -/
theorem continuous_finiteEdgeworthDensity (N : ℕ) (c : ℕ → ℝ) :
    Continuous (finiteEdgeworthDensity N c) := by
  have hpdf : Continuous (gaussianPDFReal 0 1) := by rw [gaussianPDFReal_def]; fun_prop
  unfold finiteEdgeworthDensity
  refine hpdf.add (continuous_sum_finset _ fun k _ ↦ ?_)
  exact continuous_const.mul (((Polynomial.hermite k).continuous_eval₂ (algebraMap ℤ ℝ)).mul hpdf)

/-- Lebesgue integrability of the finite Edgeworth signed density `finiteEdgeworthDensity N c`. -/
theorem integrable_finiteEdgeworthDensity (N : ℕ) (c : ℕ → ℝ) :
    Integrable (finiteEdgeworthDensity N c) volume := by
  unfold finiteEdgeworthDensity
  refine (integrable_gaussianPDFReal 0 1).add (integrable_sum_finset _ fun k _ ↦ ?_)
  exact (integrable_hermite_mul_gaussianPDFReal k).const_mul (c k)

/-- Total mass of the finite Edgeworth signed density equals `1`. -/
theorem integral_finiteEdgeworthDensity_eq_one (N : ℕ) (c : ℕ → ℝ) :
    ∫ y : ℝ, finiteEdgeworthDensity N c y = 1 := by
  unfold finiteEdgeworthDensity
  rw [integral_add (integrable_gaussianPDFReal 0 1)
      (integrable_sum_finset _ fun k _ ↦ (integrable_hermite_mul_gaussianPDFReal k).const_mul _),
    integral_gaussianPDFReal_eq_one 0 one_ne_zero,
    integral_finsetSum _ fun k _ ↦ (integrable_hermite_mul_gaussianPDFReal k).const_mul _]
  have hsum : ∑ k ∈ Finset.Icc 1 N,
      ∫ y : ℝ, c k * (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [integral_const_mul, ← Nat.sub_add_cancel hk1,
      integral_hermite_succ_mul_gaussianPDFReal_eq_zero, mul_zero]
  rw [hsum, add_zero]

/-- Finite order-`N` Edgeworth cumulative distribution function with coefficient sequence `c`:
`Φ_{N,c}(x) = Φ(x) - ∑_{k=1}^N c_k H_{k-1}(x) φ(x)`. -/
def edgeworthCdf (N : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x -
    ∑ k ∈ Finset.Icc 1 N,
      c k * (Polynomial.aeval x (Polynomial.hermite (k - 1)) * gaussianPDFReal 0 1 x)

/-- Functional form of `ProbabilityTheory.edgeworthCdf`. -/
lemma edgeworthCdf_def (N : ℕ) (c : ℕ → ℝ) :
    edgeworthCdf N c = fun x ↦ cdf (gaussianReal 0 1) x -
      ∑ k ∈ Finset.Icc 1 N,
        c k * (Polynomial.aeval x (Polynomial.hermite (k - 1)) * gaussianPDFReal 0 1 x) := rfl

/-- Evaluation formula for `ProbabilityTheory.edgeworthCdf`. -/
@[grind =] lemma edgeworthCdf_apply (N : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    edgeworthCdf N c x = cdf (gaussianReal 0 1) x -
      ∑ k ∈ Finset.Icc 1 N,
        c k * (Polynomial.aeval x (Polynomial.hermite (k - 1)) * gaussianPDFReal 0 1 x) := rfl

/-- Order-`0` `edgeworthCdf` reduces to the standard Gaussian CDF `cdf (gaussianReal 0 1)`. -/
@[simp] lemma edgeworthCdf_zero (c : ℕ → ℝ) (x : ℝ) :
    edgeworthCdf 0 c x = cdf (gaussianReal 0 1) x := by simp [edgeworthCdf_apply]

/-- Derivative of `edgeworthCdf N c` equals `finiteEdgeworthDensity N c` everywhere on `ℝ`. -/
theorem hasDerivAt_edgeworthCdf (N : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (edgeworthCdf N c) (finiteEdgeworthDensity N c x) x := by
  have hcdf : HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 x) x :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 N,
        c k * (Polynomial.aeval t (Polynomial.hermite (k - 1)) * gaussianPDFReal 0 1 t))
      (∑ k ∈ Finset.Icc 1 N,
        -(c k * (Polynomial.aeval x (Polynomial.hermite k) * gaussianPDFReal 0 1 x))) x := by
    refine HasDerivAt.fun_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hd := ((hasDerivAt_neg_hermite_mul_gaussianPDFReal (k - 1) x).const_mul (c k)).fun_neg
    rw [Nat.sub_add_cancel hk1] at hd
    simpa only [mul_neg, neg_neg] using hd
  refine (hcdf.sub hsum).congr_deriv ?_
  simp only [finiteEdgeworthDensity_apply, sub_neg_eq_add, Finset.sum_neg_distrib]

/-- Semi-infinite integral of `finiteEdgeworthDensity N c` over `(-∞, x]` equals
`edgeworthCdf N c x`. -/
theorem integral_Iic_finiteEdgeworthDensity (N : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    ∫ y in Set.Iic x, finiteEdgeworthDensity N c y = edgeworthCdf N c x := by
  unfold finiteEdgeworthDensity edgeworthCdf
  rw [integral_add (integrable_gaussianPDFReal 0 1).integrableOn
      (integrable_sum_finset _ fun k _ ↦
        (integrable_hermite_mul_gaussianPDFReal k).const_mul _).integrableOn,
    TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero x,
    ← TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero x,
    integral_finsetSum _ fun k _ ↦
      ((integrable_hermite_mul_gaussianPDFReal k).const_mul _).integrableOn,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [integral_const_mul, ← Nat.sub_add_cancel hk1,
    integral_Iic_hermite_succ_mul_gaussianPDFReal (k - 1) x, Nat.sub_add_cancel hk1]
  ring

/-- Finite order-`N` Edgeworth characteristic function with coefficient sequence `c`:
`exp(-t^2 / 2) * (1 + ∑_{k=1}^N c_k (i t)^k)`. -/
def finiteEdgeworthCharFun (N : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (-((t : ℂ) ^ 2 / 2)) *
    (1 + ∑ k ∈ Finset.Icc 1 N, (c k : ℂ) * (Complex.I * (t : ℂ)) ^ k)

/-- Functional form of `ProbabilityTheory.finiteEdgeworthCharFun`. -/
lemma finiteEdgeworthCharFun_def (N : ℕ) (c : ℕ → ℝ) :
    finiteEdgeworthCharFun N c = fun t : ℝ ↦ Complex.exp (-((t : ℂ) ^ 2 / 2)) *
      (1 + ∑ k ∈ Finset.Icc 1 N, (c k : ℂ) * (Complex.I * (t : ℂ)) ^ k) := rfl

/-- Evaluation formula for `ProbabilityTheory.finiteEdgeworthCharFun`. -/
@[grind =] lemma finiteEdgeworthCharFun_apply (N : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    finiteEdgeworthCharFun N c t = Complex.exp (-((t : ℂ) ^ 2 / 2)) *
      (1 + ∑ k ∈ Finset.Icc 1 N, (c k : ℂ) * (Complex.I * (t : ℂ)) ^ k) := rfl

/-- Order-`0` `finiteEdgeworthCharFun` reduces to the standard Gaussian characteristic function. -/
@[simp] lemma finiteEdgeworthCharFun_zero (c : ℕ → ℝ) (t : ℝ) :
    finiteEdgeworthCharFun 0 c t = Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
  simp [finiteEdgeworthCharFun_apply]

/-- Fourier transform of `finiteEdgeworthDensity N c` equals `finiteEdgeworthCharFun N c`. -/
theorem integral_cexp_I_mul_finiteEdgeworthDensity (N : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    ∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) * (finiteEdgeworthDensity N c y : ℂ) =
      finiteEdgeworthCharFun N c t := by
  have h0_int : Integrable (fun y : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) * (gaussianPDFReal 0 1 y : ℂ)) volume := by
    simpa using integrable_cexp_I_mul_hermite_mul_gaussianPDFReal 0 t
  have hk_int : ∀ k ∈ Finset.Icc 1 N, Integrable (fun y : ℝ ↦
      (c k : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) *
        ((Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y : ℝ) : ℂ)))
      volume := fun k _ ↦ (integrable_cexp_I_mul_hermite_mul_gaussianPDFReal k t).const_mul _
  have hsplit : (fun y : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) * (finiteEdgeworthDensity N c y : ℂ)) =
      fun y : ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) * (gaussianPDFReal 0 1 y : ℂ) +
        ∑ k ∈ Finset.Icc 1 N, (c k : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) *
          ((Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y : ℝ) : ℂ)) := by
    ext y
    simp only [finiteEdgeworthDensity_apply, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, integral_add h0_int (integrable_sum_finset _ hk_int),
    integral_finsetSum _ hk_int]
  have h0_val : ∫ y : ℝ,
      Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) * (gaussianPDFReal 0 1 y : ℂ) =
      Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
    simpa using integral_cexp_I_mul_hermite_mul_gaussianPDFReal 0 t
  rw [h0_val, finiteEdgeworthCharFun_apply, mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_cexp_I_mul_hermite_mul_gaussianPDFReal k t]
  ring

end EdgeworthExpansions

/-! ### 3. Domination by a Variance-2 Gaussian Density -/

section GaussianTwoDomination

private lemma gaussianPDFReal_zero_one_eq_mul_gaussianPDFReal_zero_two (y : ℝ) :
    gaussianPDFReal 0 1 y =
      Real.sqrt 2 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) * gaussianPDFReal 0 2 y := by
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, mul_one, NNReal.coe_ofNat]
  have hsqrt : Real.sqrt (2 * Real.pi * 2) = Real.sqrt 2 * Real.sqrt (2 * Real.pi) := by
    rw [show 2 * Real.pi * 2 = 2 * (2 * Real.pi) by ring, Real.sqrt_mul (by positivity)]
  rw [hsqrt, mul_inv]
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)
      = ((Real.sqrt 2 * (Real.sqrt 2)⁻¹) * (Real.sqrt (2 * Real.pi))⁻¹) *
          (Real.exp (-(1 / 4 : ℝ) * y ^ 2) * Real.exp (-y ^ 2 / (2 * 2))) := by
        rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), one_mul, ← Real.exp_add]
        congr 2
        ring
    _ = Real.sqrt 2 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) *
          ((Real.sqrt 2)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / (2 * 2))) := by
        ring

/-- **Domination by a variance-2 Gaussian density**: for every `k : ℕ`, there exists `B ≥ 0`
such that `|H_k(y) φ(y)| ≤ B φ_{0,2}(y)` for all `y : ℝ`. -/
theorem abs_hermite_mul_gaussianPDFReal_le_gaussianPDFReal_two (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ,
      |Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y| ≤
        B * gaussianPDFReal 0 2 y := by
  let p : ℝ[X] := (Polynomial.hermite k).map (algebraMap ℤ ℝ)
  let g : ℝ → ℝ := fun y ↦ |p.eval y| * (Real.sqrt 2 * Real.exp (-(1 / 4 : ℝ) * y ^ 2))
  have hg_cont : Continuous g := p.continuous.abs.mul (by fun_prop)
  have hg_top : Tendsto g atTop (𝓝 0) := by
    have h1 := (tendsto_polynomial_mul_exp_neg_sq_atTop p
      (by norm_num : (0 : ℝ) < 1 / 4)).abs.const_mul (Real.sqrt 2)
    simp only [abs_zero, mul_zero] at h1
    refine h1.congr fun y ↦ ?_
    simp only [g, abs_mul, abs_of_pos (Real.exp_pos _)]
    ring
  have hg_bot : Tendsto g atBot (𝓝 0) := by
    have h1 := ((tendsto_polynomial_mul_exp_neg_sq_atTop (p.comp (-Polynomial.X))
      (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_neg_atBot_atTop).abs.const_mul (Real.sqrt 2)
    simp only [abs_zero, mul_zero] at h1
    refine h1.congr fun y ↦ ?_
    simp only [g, Function.comp_apply, Polynomial.eval_comp, Polynomial.eval_neg,
      Polynomial.eval_X, neg_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(1 / 4 : ℝ) * (-y) ^ 2) = Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
      congr 1; ring
    rw [hexp]
    ring
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hg_top.eventually (Iio_mem_nhds zero_lt_one))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (hg_bot.eventually (Iio_mem_nhds zero_lt_one))
  let R : ℝ := max (|R₁|) (|R₂|)
  have hbdd : BddAbove (g '' Set.Icc (-R) R) := isCompact_Icc.bddAbove_image hg_cont.continuousOn
  refine ⟨max 1 (sSup (g '' Set.Icc (-R) R)), le_max_of_le_left zero_le_one, fun y ↦ ?_⟩
  have hrew : |Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y| =
      g y * gaussianPDFReal 0 2 y := by
    rw [gaussianPDFReal_zero_one_eq_mul_gaussianPDFReal_zero_two, ← mul_assoc, abs_mul,
      abs_of_pos (gaussianPDFReal_pos 0 2 y two_ne_zero),
      abs_mul, abs_of_pos (by positivity : 0 < Real.sqrt 2 * Real.exp (-(1 / 4 : ℝ) * y ^ 2))]
    simp only [g, p, Polynomial.eval_map, Polynomial.aeval_def]
  rw [hrew]
  refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_pos 0 2 y two_ne_zero).le
  by_cases hy : y ∈ Set.Icc (-R) R
  · exact (le_csSup hbdd ⟨y, hy, rfl⟩).trans (le_max_right _ _)
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
    refine (le_of_lt ?_).trans (le_max_left _ _)
    rcases hy with hlt | hgt
    · refine hR₂ y ?_
      have : |R₂| ≤ R := le_max_right _ _
      linarith [neg_abs_le R₂]
    · refine hR₁ y ?_
      have : R₁ ≤ R := (le_abs_self R₁).trans (le_max_left _ _)
      linarith

/-- Any finite Edgeworth perturbation sum is dominated by a positive multiple of `φ_{0,2}`. -/
theorem exists_bound_abs_sum_hermite_mul_gaussianPDFReal (N : ℕ) (c : ℕ → ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ y : ℝ,
      |∑ k ∈ Finset.Icc 1 N,
        c k * (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y)| ≤
        A * gaussianPDFReal 0 2 y := by
  choose B hB0 hB using abs_hermite_mul_gaussianPDFReal_le_gaussianPDFReal_two
  refine ⟨1 + ∑ k ∈ Finset.Icc 1 N, |c k| * B k, ?_, fun y ↦ ?_⟩
  · have hsum0 : 0 ≤ ∑ k ∈ Finset.Icc 1 N, |c k| * B k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (hB0 k)
    linarith
  · calc
      |∑ k ∈ Finset.Icc 1 N,
          c k * (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y)|
        ≤ ∑ k ∈ Finset.Icc 1 N,
            |c k * (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 N, |c k| * (B k * gaussianPDFReal 0 2 y) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hB k y) (abs_nonneg _)
      _ = (∑ k ∈ Finset.Icc 1 N, |c k| * B k) * gaussianPDFReal 0 2 y := by
          simp_rw [← mul_assoc, ← Finset.sum_mul]
      _ ≤ (1 + ∑ k ∈ Finset.Icc 1 N, |c k| * B k) * gaussianPDFReal 0 2 y := by
          refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_pos 0 2 y two_ne_zero).le
          linarith

end GaussianTwoDomination

/-! ### 4. Positive Gaussian-Mixture Bridge for Esseen Smoothing -/

section GaussianMixtureBridge

/-- Nonnegative Gaussian-smoothed Edgeworth density `(φ_{N,c}(y) + A φ_{0,2}(y)) / (1 + A)`. -/
def edgeworthBlendDensity (N : ℕ) (c : ℕ → ℝ) (A : ℝ) (y : ℝ) : ℝ :=
  (finiteEdgeworthDensity N c y + A * gaussianPDFReal 0 2 y) / (1 + A)

/-- Functional form of `ProbabilityTheory.edgeworthBlendDensity`. -/
lemma edgeworthBlendDensity_def (N : ℕ) (c : ℕ → ℝ) (A : ℝ) :
    edgeworthBlendDensity N c A = fun y ↦
      (finiteEdgeworthDensity N c y + A * gaussianPDFReal 0 2 y) / (1 + A) := rfl

/-- Evaluation formula for `ProbabilityTheory.edgeworthBlendDensity`. -/
@[grind =] lemma edgeworthBlendDensity_apply (N : ℕ) (c : ℕ → ℝ) (A : ℝ) (y : ℝ) :
    edgeworthBlendDensity N c A y =
      (finiteEdgeworthDensity N c y + A * gaussianPDFReal 0 2 y) / (1 + A) := rfl

/-- Strict positivity of `edgeworthBlendDensity N c A` when `A > 0` dominates the Edgeworth
correction terms against `φ_{0,2}`. -/
theorem edgeworthBlendDensity_pos (N : ℕ) (c : ℕ → ℝ) {A : ℝ} (hA0 : 0 < A)
    (hA : ∀ y : ℝ,
      |∑ k ∈ Finset.Icc 1 N,
        c k * (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y)| ≤
        A * gaussianPDFReal 0 2 y) (y : ℝ) :
    0 < edgeworthBlendDensity N c A y := by
  rw [edgeworthBlendDensity_apply]
  refine div_pos ?_ (by linarith)
  have hphi : 0 < gaussianPDFReal 0 1 y := gaussianPDFReal_pos 0 1 y one_ne_zero
  have habs := neg_abs_le (∑ k ∈ Finset.Icc 1 N,
    c k * (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y))
  have hbound := hA y
  rw [finiteEdgeworthDensity_apply]
  linarith

/-- Uniform upper bound on `edgeworthBlendDensity N c A`. -/
theorem edgeworthBlendDensity_le (N : ℕ) (c : ℕ → ℝ) {A : ℝ} (hA0 : 0 < A)
    (hA : ∀ y : ℝ,
      |∑ k ∈ Finset.Icc 1 N,
        c k * (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y)| ≤
        A * gaussianPDFReal 0 2 y) (y : ℝ) :
    edgeworthBlendDensity N c A y ≤ (1 + 2 * A) / ((1 + A) * Real.sqrt (2 * Real.pi)) := by
  have h1A : 0 < 1 + A := by linarith
  have hpdf1 : gaussianPDFReal 0 1 y ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [gaussianPDFReal_def]; dsimp only
    have hsq : Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) = Real.sqrt (2 * Real.pi) := by simp
    rw [sub_zero, hsq]
    have hexp : Real.exp (-y ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by norm_num; nlinarith [sq_nonneg y])
    simpa using mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)))
  have hpdf2 : gaussianPDFReal 0 2 y ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_ofNat]
    have hexp : Real.exp (-y ^ 2 / (2 * 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
    have hinv : (Real.sqrt (2 * Real.pi * 2))⁻¹ ≤ (Real.sqrt (2 * Real.pi))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by linarith [Real.pi_pos]))
    calc
      (Real.sqrt (2 * Real.pi * 2))⁻¹ * Real.exp (-y ^ 2 / (2 * 2))
        ≤ (Real.sqrt (2 * Real.pi * 2))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by simpa using hinv
  have hnum : finiteEdgeworthDensity N c y + A * gaussianPDFReal 0 2 y ≤
      (1 + 2 * A) * (Real.sqrt (2 * Real.pi))⁻¹ := by
    have habs := le_abs_self (∑ k ∈ Finset.Icc 1 N,
      c k * (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y))
    have hbound := hA y
    rw [finiteEdgeworthDensity_apply]; nlinarith
  rw [edgeworthBlendDensity_apply,
    div_le_div_iff₀ h1A (mul_pos h1A (Real.sqrt_pos.mpr (by positivity)))]
  calc
    (finiteEdgeworthDensity N c y + A * gaussianPDFReal 0 2 y) *
        ((1 + A) * Real.sqrt (2 * Real.pi))
      ≤ ((1 + 2 * A) * (Real.sqrt (2 * Real.pi))⁻¹) * ((1 + A) * Real.sqrt (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = (1 + 2 * A) * (1 + A) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi)) := by ring
    _ = (1 + 2 * A) * (1 + A) := by
        rw [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), mul_one]

private lemma continuous_edgeworthBlendDensity (N : ℕ) (c : ℕ → ℝ) (A : ℝ) :
    Continuous (edgeworthBlendDensity N c A) := by
  have hpdf2 : Continuous (gaussianPDFReal 0 2) := by rw [gaussianPDFReal_def]; fun_prop
  exact ((continuous_finiteEdgeworthDensity N c).add (continuous_const.mul hpdf2)).div_const
    (1 + A)

private lemma integrable_edgeworthBlendDensity (N : ℕ) (c : ℕ → ℝ) (A : ℝ) :
    Integrable (edgeworthBlendDensity N c A) volume :=
  ((integrable_finiteEdgeworthDensity N c).add
    ((integrable_gaussianPDFReal 0 2).const_mul A)).div_const (1 + A)

/-- Borel measure on `ℝ` with density `edgeworthBlendDensity N c A` with respect to Lebesgue
measure. -/
def edgeworthBlendMeasure (N : ℕ) (c : ℕ → ℝ) (A : ℝ) : Measure ℝ :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (edgeworthBlendDensity N c A y))

/-- Definitional unfolding of `ProbabilityTheory.edgeworthBlendMeasure`. -/
lemma edgeworthBlendMeasure_def (N : ℕ) (c : ℕ → ℝ) (A : ℝ) :
    edgeworthBlendMeasure N c A =
      volume.withDensity (fun y ↦ ENNReal.ofReal (edgeworthBlendDensity N c A y)) := rfl

/-- When `A > 0` dominates the Edgeworth correction terms against `φ_{0,2}`, the smoothed mixture
`edgeworthBlendMeasure N c A` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_edgeworthBlendMeasure (N : ℕ) (c : ℕ → ℝ) {A : ℝ} (hA0 : 0 < A)
    (hA : ∀ y : ℝ,
      |∑ k ∈ Finset.Icc 1 N,
        c k * (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y)| ≤
        A * gaussianPDFReal 0 2 y) :
    IsProbabilityMeasure (edgeworthBlendMeasure N c A) := by
  refine ⟨?_⟩
  rw [edgeworthBlendMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_edgeworthBlendDensity N c A)
      (Eventually.of_forall fun y ↦ (edgeworthBlendDensity_pos N c hA0 hA y).le)]
  have hint : ∫ y : ℝ, edgeworthBlendDensity N c A y = 1 := by
    unfold edgeworthBlendDensity
    rw [integral_div, integral_add (integrable_finiteEdgeworthDensity N c)
        ((integrable_gaussianPDFReal 0 2).const_mul A), integral_const_mul,
      integral_finiteEdgeworthDensity_eq_one, integral_gaussianPDFReal_eq_one 0 two_ne_zero,
      mul_one, div_self (by linarith : 1 + A ≠ 0)]
  rw [hint, ENNReal.ofReal_one]

/-- Exact linear identity for the CDF of `edgeworthBlendMeasure N c A`. -/
theorem cdf_edgeworthBlendMeasure_eq (N : ℕ) (c : ℕ → ℝ) {A : ℝ} (hA0 : 0 < A)
    (hA : ∀ y : ℝ,
      |∑ k ∈ Finset.Icc 1 N,
        c k * (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y)| ≤
        A * gaussianPDFReal 0 2 y) (x : ℝ) :
    (1 + A) * cdf (edgeworthBlendMeasure N c A) x =
      edgeworthCdf N c x + A * cdf (gaussianReal 0 2) x := by
  have := isProbabilityMeasure_edgeworthBlendMeasure N c hA0 hA
  rw [cdf_eq_real, edgeworthBlendMeasure_def,
    TauCeti.Probability.measureReal_withDensity_ofReal
      (Eventually.of_forall fun y ↦ (edgeworthBlendDensity_pos N c hA0 hA y).le)
      measurableSet_Iic (integrable_edgeworthBlendDensity N c A).integrableOn.aemeasurable]
  have h1A : 1 + A ≠ 0 := by linarith
  have hmul : (1 + A) * ∫ y in Set.Iic x, edgeworthBlendDensity N c A y =
      ∫ y in Set.Iic x, (finiteEdgeworthDensity N c y + A * gaussianPDFReal 0 2 y) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun y _ ↦ ?_
    rw [edgeworthBlendDensity_apply, mul_div_cancel₀ _ h1A]
  rw [hmul, integral_add (integrable_finiteEdgeworthDensity N c).integrableOn
      ((integrable_gaussianPDFReal 0 2).const_mul A).integrableOn,
    integral_const_mul, integral_Iic_finiteEdgeworthDensity,
    TauCeti.Probability.integral_Iic_gaussianPDFReal 0 two_ne_zero x,
    ← TauCeti.Probability.cdf_gaussianReal_eq 0 two_ne_zero x]

/-- Exact linear identity for the characteristic function of `edgeworthBlendMeasure N c A`. -/
theorem charFun_edgeworthBlendMeasure_eq (N : ℕ) (c : ℕ → ℝ) {A : ℝ} (hA0 : 0 < A)
    (hA : ∀ y : ℝ,
      |∑ k ∈ Finset.Icc 1 N,
        c k * (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y)| ≤
        A * gaussianPDFReal 0 2 y) (t : ℝ) :
    ((1 + A : ℝ) : ℂ) * charFun (edgeworthBlendMeasure N c A) t =
      finiteEdgeworthCharFun N c t + (A : ℂ) * charFun (gaussianReal 0 2) t := by
  rw [charFun_apply_real, edgeworthBlendMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal
      (continuous_edgeworthBlendDensity N c A).aemeasurable
      (Eventually.of_forall fun y ↦ (edgeworthBlendDensity_pos N c hA0 hA y).le)]
  have h1A : ((1 + A : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hmul : ((1 + A : ℝ) : ℂ) *
      ∫ y : ℝ, edgeworthBlendDensity N c A y • Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) =
      ∫ y : ℝ, (Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) *
          (finiteEdgeworthDensity N c y : ℂ) +
        (A : ℂ) * (gaussianPDFReal 0 2 y • Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [edgeworthBlendDensity_apply, Complex.real_smul, Complex.ofReal_div, ← mul_assoc,
      mul_div_cancel₀ _ h1A, Complex.ofReal_add, Complex.ofReal_mul, Complex.real_smul]
    have hexp : Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) =
        Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) := by congr 1; ring
    rw [hexp]; ring
  have h1_int : Integrable (fun y : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) *
        (finiteEdgeworthDensity N c y : ℂ)) volume := by
    refine (integrable_finiteEdgeworthDensity N c).norm.mono' ?_ (Eventually.of_forall fun y ↦ ?_)
    · exact ((Complex.continuous_exp.comp (by fun_prop)).mul
        (Complex.continuous_ofReal.comp
          (continuous_finiteEdgeworthDensity N c))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp, Complex.norm_real,
        show (Complex.I * (t : ℂ) * (y : ℂ)).re = 0 by simp [mul_assoc], Real.exp_zero, one_mul]
  have h2_int : Integrable (fun y : ℝ ↦
      (A : ℂ) * (gaussianPDFReal 0 2 y • Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I))) volume := by
    refine (((integrable_gaussianPDFReal 0 2).norm).const_mul ‖(A : ℂ)‖).mono' ?_
      (Eventually.of_forall fun y ↦ ?_)
    · have hpdf2 : Continuous (gaussianPDFReal 0 2) := by rw [gaussianPDFReal_def]; fun_prop
      exact (continuous_const.mul
        (hpdf2.smul (Complex.continuous_exp.comp (by fun_prop)))).aestronglyMeasurable
    · rw [norm_mul, norm_smul, Real.norm_eq_abs, Complex.norm_exp,
        show ((t : ℂ) * (y : ℂ) * Complex.I).re = 0 by simp [mul_assoc], Real.exp_zero, mul_one]
  rw [hmul, integral_add h1_int h2_int, integral_const_mul,
    integral_cexp_I_mul_finiteEdgeworthDensity, charFun_apply_real,
    integral_gaussianReal_eq_integral_smul two_ne_zero]

/-- Uniform Lipschitz bound on `cdf (edgeworthBlendMeasure N c A)`. -/
theorem abs_cdf_edgeworthBlendMeasure_sub_le (N : ℕ) (c : ℕ → ℝ) {A : ℝ} (hA0 : 0 < A)
    (hA : ∀ y : ℝ,
      |∑ k ∈ Finset.Icc 1 N,
        c k * (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y)| ≤
        A * gaussianPDFReal 0 2 y) (x y : ℝ) :
    |cdf (edgeworthBlendMeasure N c A) x - cdf (edgeworthBlendMeasure N c A) y| ≤
      (1 + 2 * A) / ((1 + A) * Real.sqrt (2 * Real.pi)) * |x - y| := by
  have := isProbabilityMeasure_edgeworthBlendMeasure N c hA0 hA
  wlog hyx : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this y x (le_of_not_ge hyx)
  rw [abs_of_nonneg (sub_nonneg.mpr (monotone_cdf _ hyx)), abs_of_nonneg (sub_nonneg.mpr hyx),
    TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity
      (edgeworthBlendMeasure_def N c A)
      (continuous_edgeworthBlendDensity N c A).aemeasurable
      (Eventually.of_forall fun t ↦ (edgeworthBlendDensity_pos N c hA0 hA t).le) y x]
  calc
    ∫ t in y..x, edgeworthBlendDensity N c A t
      ≤ ∫ _ in y..x, (1 + 2 * A) / ((1 + A) * Real.sqrt (2 * Real.pi)) :=
        intervalIntegral.integral_mono_on hyx
          (integrable_edgeworthBlendDensity N c A).intervalIntegrable
          intervalIntegrable_const fun t _ ↦ edgeworthBlendDensity_le N c hA0 hA t
    _ = (1 + 2 * A) / ((1 + A) * Real.sqrt (2 * Real.pi)) * (x - y) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Convex mixture `(1 + A)⁻¹ μ + (A / (1 + A)) N(0, 2)` of a Borel measure `μ` with the
variance-`2` centered Gaussian law. -/
def blendWithGaussianTwo (μ : Measure ℝ) (A : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1 + A)⁻¹) • μ + ENNReal.ofReal (A / (1 + A)) • gaussianReal 0 2

/-- Definitional unfolding of `ProbabilityTheory.blendWithGaussianTwo`. -/
lemma blendWithGaussianTwo_def (μ : Measure ℝ) (A : ℝ) :
    blendWithGaussianTwo μ A =
      ENNReal.ofReal ((1 + A)⁻¹) • μ + ENNReal.ofReal (A / (1 + A)) • gaussianReal 0 2 := rfl

/-- For any probability measure `μ` on `ℝ` and `A ≥ 0`, `blendWithGaussianTwo μ A` is a Borel
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_blendWithGaussianTwo (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {A : ℝ} (hA : 0 ≤ A) :
    IsProbabilityMeasure (blendWithGaussianTwo μ A) := by
  refine ⟨?_⟩
  rw [blendWithGaussianTwo_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (inv_nonneg.mpr (by linarith)) (div_nonneg hA (by linarith))]
  have hsum : (1 + A)⁻¹ + A / (1 + A) = 1 := by field_simp [show 1 + A ≠ 0 by linarith]
  rw [hsum, ENNReal.ofReal_one]

/-- Exact linear identity for the CDF of `blendWithGaussianTwo μ A`. -/
theorem cdf_blendWithGaussianTwo_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {A : ℝ} (hA : 0 ≤ A) (x : ℝ) :
    (1 + A) * cdf (blendWithGaussianTwo μ A) x =
      cdf μ x + A * cdf (gaussianReal 0 2) x := by
  have := isProbabilityMeasure_blendWithGaussianTwo μ hA
  have h1A : 1 + A ≠ 0 := by linarith
  have h0a : 0 ≤ (1 + A)⁻¹ * cdf μ x := mul_nonneg (inv_nonneg.mpr (by linarith)) (cdf_nonneg μ x)
  have h0b : 0 ≤ (A / (1 + A)) * cdf (gaussianReal 0 2) x :=
    mul_nonneg (div_nonneg hA (by linarith)) (cdf_nonneg (gaussianReal 0 2) x)
  rw [cdf_eq_real, blendWithGaussianTwo_def, measureReal_def, add_apply, smul_apply, smul_apply,
    ← ofReal_cdf μ x, ← ofReal_cdf (gaussianReal 0 2) x, smul_eq_mul, smul_eq_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith)),
    ← ENNReal.ofReal_mul (div_nonneg hA (by linarith)),
    ← ENNReal.ofReal_add h0a h0b, ENNReal.toReal_ofReal (add_nonneg h0a h0b)]
  field_simp [h1A]

/-- Exact linear identity for the characteristic function of `blendWithGaussianTwo μ A`. -/
theorem charFun_blendWithGaussianTwo_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {A : ℝ} (hA : 0 ≤ A) (t : ℝ) :
    ((1 + A : ℝ) : ℂ) * charFun (blendWithGaussianTwo μ A) t =
      charFun μ t + (A : ℂ) * charFun (gaussianReal 0 2) t := by
  have h1A : ((1 + A : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hint_exp : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
      Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) ν := fun ν _ ↦ by
    refine (integrable_const (1 : ℝ)).mono'
      (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Complex.norm_exp, show ((t : ℂ) * (x : ℂ) * Complex.I).re = 0 by simp [mul_assoc],
      Real.exp_zero]
  rw [charFun_apply_real, blendWithGaussianTwo_def,
    integral_add_measure ((hint_exp μ).smul_measure ENNReal.ofReal_ne_top)
      ((hint_exp (gaussianReal 0 2)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (by linarith)),
    ENNReal.toReal_ofReal (div_nonneg hA (by linarith)),
    ← charFun_apply_real, ← charFun_apply_real, Complex.real_smul, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_div]
  field_simp [h1A]

/-- Exact cancellation of the variance-`2` Gaussian smoothing component in CDF differences. -/
theorem cdf_blendWithGaussianTwo_sub_edgeworthBlendMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (N : ℕ) (c : ℕ → ℝ) {A : ℝ} (hA0 : 0 < A)
    (hA : ∀ y : ℝ,
      |∑ k ∈ Finset.Icc 1 N,
        c k * (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y)| ≤
        A * gaussianPDFReal 0 2 y) (x : ℝ) :
    cdf (blendWithGaussianTwo μ A) x - cdf (edgeworthBlendMeasure N c A) x =
      (cdf μ x - edgeworthCdf N c x) / (1 + A) := by
  have h1 := cdf_blendWithGaussianTwo_eq μ hA0.le x
  have h2 := cdf_edgeworthBlendMeasure_eq N c hA0 hA x
  rw [eq_div_iff (by linarith : 1 + A ≠ 0)]
  linarith

/-- Exact cancellation of the variance-`2` Gaussian smoothing component in characteristic-function
differences. -/
theorem charFun_blendWithGaussianTwo_sub_edgeworthBlendMeasure (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (N : ℕ) (c : ℕ → ℝ) {A : ℝ} (hA0 : 0 < A)
    (hA : ∀ y : ℝ,
      |∑ k ∈ Finset.Icc 1 N,
        c k * (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y)| ≤
        A * gaussianPDFReal 0 2 y) (t : ℝ) :
    charFun (blendWithGaussianTwo μ A) t - charFun (edgeworthBlendMeasure N c A) t =
      (charFun μ t - finiteEdgeworthCharFun N c t) / ((1 + A : ℝ) : ℂ) := by
  have h1 := charFun_blendWithGaussianTwo_eq μ hA0.le t
  have h2 := charFun_edgeworthBlendMeasure_eq N c hA0 hA t
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (by linarith : 1 + A ≠ 0))]
  linear_combination h1 - h2

/-- Combined probability-measure and exact `(1 + A)` cancellation bridge for `blendWithGaussianTwo`
against `edgeworthBlendMeasure`. -/
theorem measure_blendProb_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (N : ℕ) (c : ℕ → ℝ) {A : ℝ} (hA0 : 0 < A)
    (hA : ∀ y : ℝ,
      |∑ k ∈ Finset.Icc 1 N,
        c k * (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y)| ≤
        A * gaussianPDFReal 0 2 y) :
    IsProbabilityMeasure (blendWithGaussianTwo μ A) ∧
      (∀ x : ℝ,
        cdf (blendWithGaussianTwo μ A) x - cdf (edgeworthBlendMeasure N c A) x =
          (cdf μ x - edgeworthCdf N c x) / (1 + A)) ∧
      (∀ t : ℝ,
        charFun (blendWithGaussianTwo μ A) t - charFun (edgeworthBlendMeasure N c A) t =
          (charFun μ t - finiteEdgeworthCharFun N c t) / ((1 + A : ℝ) : ℂ)) :=
  ⟨isProbabilityMeasure_blendWithGaussianTwo μ hA0.le,
    cdf_blendWithGaussianTwo_sub_edgeworthBlendMeasure μ N c hA0 hA,
    charFun_blendWithGaussianTwo_sub_edgeworthBlendMeasure μ N c hA0 hA⟩

end GaussianMixtureBridge

end ProbabilityTheory
