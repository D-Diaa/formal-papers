module

public import PaperLib.Probability.StochasticCalculus.ItoProcess
public import PaperLib.Probability.StochasticDifferentialEquation.EulerMaruyamaStrong
public import PaperLib.Probability.StochasticDifferentialEquation.Milstein
public import PaperLib.Probability.StochasticDifferentialEquation.MilsteinStrong

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import PaperLib.Probability.StochasticDifferentialEquation.EulerMaruyamaExponential
import PaperLib.Probability.StochasticDifferentialEquation.MilsteinIntegrability
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Exponential Transfer and Sharpness Witnesses for the Milstein Scheme

Establishes sharp quadratic-Gaussian exponential integrability thresholds ($2\beta h < 1$) and
closed-form moment formulas, uniform-in-time maximal $L^4(P)$ exponential bounds for both the
Milstein scheme (`ProbabilityTheory.milsteinGrid`) and autonomous Brownian Itô SDE solutions,
strong order-$1$ exponential-composition transfer $O(h^2)$ in mean-square sup-norm (both under
the general step-size threshold $2 M^2 h \le 1/4$ and unconditionally for all $h \ge 0$ when
$b\,b' \le 0$), and concrete sharpness / threshold witnesses under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.integrable_exp_add_mul_sq_sub_gaussianReal_iff`
* `ProbabilityTheory.integral_exp_add_mul_sq_sub_gaussianReal`
* `ProbabilityTheory.integral_exp_add_mul_sq_sub_gaussianReal_le`
* `ProbabilityTheory.milsteinExpStepThreshold`, `_def`, `_apply`, `_pos`
* `ProbabilityTheory.milsteinExpStrongErrorConst`, `_def`, `_apply`, `_nonneg`
* `ProbabilityTheory.memLp_four_partialSups_exp_milsteinGrid`
* `ProbabilityTheory.memLp_four_partialSups_exp_itoProcess`
* `ProbabilityTheory.integrable_partialSups_exp_milsteinGrid_sub_sq`
* `ProbabilityTheory.integral_partialSups_exp_milsteinGrid_sub_sq_le`
* `ProbabilityTheory.integral_partialSups_exp_milsteinGrid_sub_sq_le_of_nonpos`
* `ProbabilityTheory.integral_partialSups_exp_milsteinGrid_div_sub_sq_le_of_nonpos`
* `ProbabilityTheory.exists_milsteinGrid_const_coeff_zero_error_witness`
* `ProbabilityTheory.exists_milsteinGrid_exp_moment_sharp_threshold_witness`
-/

public section
noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Quadratic-Gaussian exponential moments -/

section QuadraticGaussianExp

/-- **Sharp quadratic-Gaussian exponential integrability threshold**: for a centered Gaussian law
`gaussianReal 0 h` of variance `h ≥ 0`, $\exp(\alpha x + \beta(x^2 - h))$ is integrable if and
only if $2\beta h < 1$. -/
theorem integrable_exp_add_mul_sq_sub_gaussianReal_iff (α β : ℝ) (h : ℝ≥0) :
    Integrable (fun x ↦ Real.exp (α * x + β * (x ^ 2 - (h : ℝ)))) (gaussianReal 0 h) ↔
      2 * β * (h : ℝ) < 1 := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [gaussianReal_zero_var, integrable_dirac]
  · have hh_pos : (0 : ℝ) < h := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hh)
    have hmap : Measure.map (fun z : ℝ ↦ Real.sqrt (h : ℝ) * z) (gaussianReal 0 1) =
        gaussianReal 0 h := by
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1; ext; simp [Real.sq_sqrt (NNReal.coe_nonneg h)]
    rw [← hmap, integrable_map_measure (by fun_prop) (by fun_prop)]
    let γ := α * Real.sqrt (h : ℝ)
    let θ := β * (h : ℝ)
    have hcomp : ((fun x ↦ Real.exp (α * x + β * (x ^ 2 - (h : ℝ)))) ∘
        fun z : ℝ ↦ Real.sqrt (h : ℝ) * z) =
        fun z : ℝ ↦ Real.exp (-θ) * Real.exp (γ * z + θ * z ^ 2) := by
      ext z; dsimp [Function.comp, γ, θ]
      rw [← Real.exp_add]; congr 1
      have hsq : (Real.sqrt (h : ℝ) * z) ^ 2 = (h : ℝ) * z ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg h)]
      rw [hsq]; ring
    rw [hcomp, integrable_const_mul_iff (IsUnit.mk0 _ (Real.exp_pos (-θ)).ne')]
    change Integrable (fun z ↦ Real.exp (γ * z + θ * z ^ 2)) (gaussianReal 0 1) ↔
      2 * β * (h : ℝ) < 1
    rw [show 2 * β * (h : ℝ) = 2 * θ by dsimp [θ]; ring]
    constructor
    · intro hint
      by_contra hge; push Not at hge
      have hvol : Integrable
          (fun z : ℝ ↦ Real.exp (γ * z + θ * z ^ 2) * (gaussianPDF 0 1 z).toReal) volume := by
        rwa [gaussianReal_of_var_ne_zero 0 one_ne_zero,
          integrable_withDensity_iff (measurable_gaussianPDF 0 1)
            (.of_forall fun _ ↦ ENNReal.coe_lt_top)] at hint
      have hrewrite (z : ℝ) : Real.exp (γ * z + θ * z ^ 2) * (gaussianPDF 0 1 z).toReal =
          (1 / Real.sqrt (2 * Real.pi)) * Real.exp (γ * z + (θ - 1 / 2) * z ^ 2) := by
        rw [toReal_gaussianPDF, mul_comm]
        simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
        rw [mul_assoc, ← Real.exp_add, one_div]
        exact congrArg _ (congrArg Real.exp (by ring))
      simp_rw [hrewrite] at hvol
      have hvol' : Integrable (fun z : ℝ ↦ Real.exp (γ * z + (θ - 1 / 2) * z ^ 2)) volume :=
        ((integrable_const_mul_iff (IsUnit.mk0 (1 / Real.sqrt (2 * Real.pi))
          (one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))))) _).mp hvol
      let S : Set ℝ := if 0 ≤ γ then Ici 0 else Iic 0
      have hS_inf : volume S = ∞ := by dsimp [S]; split_ifs <;> simp
      have hle_one : ∀ z ∈ S, (1 : ℝ) ≤ Real.exp (γ * z + (θ - 1 / 2) * z ^ 2) := fun z hz ↦ by
        rw [Real.one_le_exp_iff]
        have h1 : 0 ≤ (θ - 1 / 2) * z ^ 2 := mul_nonneg (by linarith) (sq_nonneg z)
        have h2 : 0 ≤ γ * z := by
          dsimp [S] at hz; split_ifs at hz with hγ
          · exact mul_nonneg hγ hz
          · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hγ) hz
        linarith
      have hfin := (hvol'.integrableOn (s := S)).hasFiniteIntegral
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)] at hfin
      have hlt := (setLIntegral_mono (g := fun z ↦ ENNReal.ofReal
          (Real.exp (γ * z + (θ - 1 / 2) * z ^ 2)))
        (by fun_prop) fun z hz ↦ ENNReal.ofReal_le_ofReal (hle_one z hz)).trans_lt hfin
      rw [ENNReal.ofReal_one, setLIntegral_one, hS_inf] at hlt
      exact lt_irrefl ∞ hlt
    · intro hlt
      let ε : ℝ := (1 - 2 * θ) / 4
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hdom_int : Integrable
          (fun z : ℝ ↦ Real.exp (γ ^ 2 / (4 * ε)) * Real.exp ((θ + ε) * z ^ 2))
          (gaussianReal 0 1) := by
        refine Integrable.const_mul ?_ _
        have hmem : (1 : ℝ) ∈ integrableExpSet (fun z ↦ (θ + ε) * z ^ 2) (gaussianReal 0 1) := by
          rw [mem_integrableExpSet_mul_sq_gaussianReal_iff]; dsimp [ε]; linarith
        simpa [integrableExpSet] using hmem
      refine hdom_int.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ (Real.sqrt ε * z - γ / (2 * Real.sqrt ε)) ^ 2 := sq_nonneg _
      have hexpnd : (Real.sqrt ε * z - γ / (2 * Real.sqrt ε)) ^ 2 =
          ε * z ^ 2 - γ * z + γ ^ 2 / (4 * ε) := by
        have hε0 : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
        field_simp; rw [Real.sq_sqrt hε.le]; ring
      linarith

/-- **Exact quadratic-Gaussian exponential moment**: for `2 * β * h < 1`,
$\mathbb{E}[\exp(\alpha \Delta W + \beta(\Delta W^2 - h))]
= (1 - 2\beta h)^{-1/2}\exp(-\beta h + \frac{\alpha^2 h}{2(1 - 2\beta h)})$. -/
theorem integral_exp_add_mul_sq_sub_gaussianReal (α : ℝ) {β : ℝ} {h : ℝ≥0}
    (hβ : 2 * β * (h : ℝ) < 1) :
    ∫ x, Real.exp (α * x + β * (x ^ 2 - (h : ℝ))) ∂(gaussianReal 0 h) =
      (1 - 2 * β * (h : ℝ)) ^ (-1 / 2 : ℝ) *
        Real.exp (-β * (h : ℝ) + α ^ 2 * (h : ℝ) / (2 * (1 - 2 * β * (h : ℝ)))) := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [gaussianReal_zero_var]
  · have hh_pos : (0 : ℝ) < h := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hh)
    have hb_pos : 0 < 1 - 2 * β * (h : ℝ) := by linarith
    have hmap : Measure.map (fun z : ℝ ↦ Real.sqrt (h : ℝ) * z) (gaussianReal 0 1) =
        gaussianReal 0 h := by
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1; ext; simp [Real.sq_sqrt (NNReal.coe_nonneg h)]
    rw [← hmap, integral_map (by fun_prop) (by fun_prop),
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, smul_eq_mul]
    let c : ℝ := (1 - 2 * β * (h : ℝ)) / 2
    have hc_pos : 0 < c := by dsimp [c]; linarith
    let m : ℝ := α * Real.sqrt (h : ℝ) / (1 - 2 * β * (h : ℝ))
    let E : ℝ := -β * (h : ℝ) + α ^ 2 * (h : ℝ) / (2 * (1 - 2 * β * (h : ℝ)))
    have hcomplete (z : ℝ) :
        -z ^ 2 / 2 +
            (α * (Real.sqrt (h : ℝ) * z) + β * ((Real.sqrt (h : ℝ) * z) ^ 2 - (h : ℝ))) =
          -c * (z - m) ^ 2 + E := by
      have hsq : (Real.sqrt (h : ℝ) * z) ^ 2 = (h : ℝ) * z ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg h)]
      rw [hsq]; dsimp [c, m, E]
      have hne : 1 - 2 * β * (h : ℝ) ≠ 0 := hb_pos.ne'
      have hrt : Real.sqrt (h : ℝ) ^ 2 = (h : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg h)
      field_simp; nlinarith [hrt]
    simp_rw [mul_assoc, ← Real.exp_add, hcomplete, Real.exp_add (-c * (_ - m) ^ 2) E]
    rw [integral_const_mul, integral_mul_const]
    have hshift : (∫ z : ℝ, Real.exp (-c * (z - m) ^ 2)) = Real.sqrt (Real.pi / c) := by
      simpa only [sub_eq_add_neg] using
        (integral_add_right_eq_self (fun z : ℝ ↦ Real.exp (-c * z ^ 2)) (-m)).trans
          (integral_gaussian c)
    rw [hshift]
    have hfactor : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / c) =
        (1 - 2 * β * (h : ℝ)) ^ (-1 / 2 : ℝ) := by
      have hdiv : Real.pi / c = (2 * Real.pi) / (1 - 2 * β * (h : ℝ)) := by dsimp [c]; field_simp
      rw [hdiv, Real.sqrt_div (by positivity), show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
        Real.rpow_neg hb_pos.le, ← Real.sqrt_eq_rpow]
      have hp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp
    rw [← mul_assoc, hfactor]
    dsimp [E]; ring_nf

/-- **Sub-exponential upper bound for quadratic-Gaussian increments**: whenever
`2 * β * h ≤ 1 / 2` (in particular for all `h ≥ 0` when `β ≤ 0`),
$\mathbb{E}[\exp(\alpha \Delta W + \beta(\Delta W^2 - h))] \le \exp((\alpha^2 + |\beta|) h)$. -/
theorem integral_exp_add_mul_sq_sub_gaussianReal_le (α : ℝ) {β : ℝ} {h : ℝ≥0}
    (hβ : 2 * β * (h : ℝ) ≤ 1 / 2) :
    ∫ x, Real.exp (α * x + β * (x ^ 2 - (h : ℝ))) ∂(gaussianReal 0 h) ≤
      Real.exp ((α ^ 2 + |β|) * (h : ℝ)) := by
  rw [integral_exp_add_mul_sq_sub_gaussianReal α (by linarith)]
  let u : ℝ := β * (h : ℝ)
  have hu : u ≤ 1 / 4 := by dsimp [u]; linarith
  have hb_pos : 0 < 1 - 2 * u := by linarith
  have hα : α ^ 2 * (h : ℝ) / (2 * (1 - 2 * u)) ≤ α ^ 2 * (h : ℝ) := by
    have hden : 1 ≤ 2 * (1 - 2 * u) := by linarith
    exact (div_le_iff₀ (by linarith)).mpr
      (le_mul_of_one_le_right (mul_nonneg (sq_nonneg α) (NNReal.coe_nonneg h)) hden)
  have hquad : (1 - 2 * u) ^ (-1 / 2 : ℝ) * Real.exp (-u) ≤ Real.exp |u| := by
    rcases le_or_gt u 0 with hu0 | hu0
    · rw [abs_of_nonpos hu0]
      have hrpow : (1 - 2 * u) ^ (-1 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      exact mul_le_of_le_one_left (Real.exp_pos _).le hrpow
    · rw [abs_of_pos hu0]
      have hpoly : 1 ≤ Real.exp (4 * u) * (1 - 2 * u) := by
        have hq := Real.quadratic_le_exp_of_nonneg (x := 4 * u) (by linarith)
        have h1 : 1 ≤ (1 + 4 * u + (4 * u) ^ 2 / 2) * (1 - 2 * u) := by
          have : 0 ≤ 2 * u * (1 - 8 * u ^ 2) :=
            mul_nonneg (by linarith) (by nlinarith)
          linarith [show (1 + 4 * u + (4 * u) ^ 2 / 2) * (1 - 2 * u) =
            1 + 2 * u * (1 - 8 * u ^ 2) by ring]
        exact h1.trans (mul_le_mul_of_nonneg_right hq hb_pos.le)
      have hsq_le : ((1 - 2 * u) ^ (-1 / 2 : ℝ)) ^ 2 ≤ (Real.exp (2 * u)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le,
          show (-1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one, ← Real.exp_nat_mul,
          show (2 : ℕ) * (2 * u) = 4 * u by ring]
        exact (inv_le_iff_one_le_mul₀ hb_pos).mpr hpoly
      have hle_exp : (1 - 2 * u) ^ (-1 / 2 : ℝ) ≤ Real.exp (2 * u) :=
        le_of_sq_le_sq hsq_le (Real.exp_pos _).le
      calc (1 - 2 * u) ^ (-1 / 2 : ℝ) * Real.exp (-u)
          ≤ Real.exp (2 * u) * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right hle_exp (Real.exp_pos _).le
        _ = Real.exp u := by rw [← Real.exp_add]; congr 1; ring
  have habs_u : |u| = |β| * (h : ℝ) := by
    dsimp [u]; rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg h)]
  calc (1 - 2 * β * (h : ℝ)) ^ (-1 / 2 : ℝ) *
        Real.exp (-β * (h : ℝ) + α ^ 2 * (h : ℝ) / (2 * (1 - 2 * β * (h : ℝ))))
      = ((1 - 2 * u) ^ (-1 / 2 : ℝ) * Real.exp (-u)) *
          Real.exp (α ^ 2 * (h : ℝ) / (2 * (1 - 2 * u))) := by
        dsimp [u]
        rw [show -β * (h : ℝ) = -(β * (h : ℝ)) by ring,
          show 2 * β * (h : ℝ) = 2 * (β * (h : ℝ)) by ring, Real.exp_add, mul_assoc]
    _ ≤ Real.exp |u| * Real.exp (α ^ 2 * (h : ℝ)) :=
        mul_le_mul hquad (Real.exp_le_exp.mpr hα) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp ((α ^ 2 + |β|) * (h : ℝ)) := by
        rw [← Real.exp_add, habs_u]; congr 1; ring

end QuadraticGaussianExp

/-! ### 2. Constants and Exponential Maximal $L^4$ Transfer for Milstein -/

section MilsteinExpTransfer

/-- Explicit step-size threshold `1 / (8 * max M 1 ^ 2)` ensuring finite $8$-th exponential
moments along `milsteinGrid` for arbitrary bounded $C_b^2$ diffusion coefficients. -/
def milsteinExpStepThreshold (M : ℝ) : ℝ := 1 / (8 * (max M 1) ^ 2)

/-- Function-level unfolding of `milsteinExpStepThreshold`. -/
theorem milsteinExpStepThreshold_def :
    milsteinExpStepThreshold = fun M : ℝ ↦ 1 / (8 * (max M 1) ^ 2) := by rfl

/-- Applied unfolding of `milsteinExpStepThreshold`. -/
@[simp, grind =]
theorem milsteinExpStepThreshold_apply (M : ℝ) :
    milsteinExpStepThreshold M = 1 / (8 * (max M 1) ^ 2) := by rfl

/-- Strict positivity of `milsteinExpStepThreshold`. -/
theorem milsteinExpStepThreshold_pos (M : ℝ) : 0 < milsteinExpStepThreshold M := by
  rw [milsteinExpStepThreshold_apply]
  have h1 : 0 < max M 1 := zero_lt_one.trans_le (le_max_right M 1)
  positivity

/-- Explicit step-independent constant governing the strong order-$1$ mean-square error of
$\exp(Y^{\mathrm{Mil}}_n) - \exp(Y_{n h})$ on $[0, T]$. -/
def milsteinExpStrongErrorConst (B₀ M : ℝ) (T : ℝ≥0) : ℝ :=
  8 * Real.exp (2 * B₀ + (2 * |M| + 14 * M ^ 2) * (T : ℝ)) *
    Real.sqrt (milsteinStrongFourthErrorConst M T)

/-- Function-level unfolding of `milsteinExpStrongErrorConst`. -/
theorem milsteinExpStrongErrorConst_def :
    milsteinExpStrongErrorConst = fun (B₀ M : ℝ) (T : ℝ≥0) ↦
      8 * Real.exp (2 * B₀ + (2 * |M| + 14 * M ^ 2) * (T : ℝ)) *
        Real.sqrt (milsteinStrongFourthErrorConst M T) := by rfl

/-- Applied unfolding of `milsteinExpStrongErrorConst`. -/
@[simp, grind =]
theorem milsteinExpStrongErrorConst_apply (B₀ M : ℝ) (T : ℝ≥0) :
    milsteinExpStrongErrorConst B₀ M T =
      8 * Real.exp (2 * B₀ + (2 * |M| + 14 * M ^ 2) * (T : ℝ)) *
        Real.sqrt (milsteinStrongFourthErrorConst M T) := by rfl

/-- Nonnegativity of `milsteinExpStrongErrorConst`. -/
theorem milsteinExpStrongErrorConst_nonneg (B₀ M : ℝ) (T : ℝ≥0) :
    0 ≤ milsteinExpStrongErrorConst B₀ M T := by
  rw [milsteinExpStrongErrorConst_apply]; positivity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma pow_four_abs (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]

private lemma add_pow_four_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b), sq_nonneg (a ^ 2 - b ^ 2)]

private lemma memLp_two_sq_of_four {f : Ω → ℝ} (hf : MemLp f 4 P) :
    MemLp (fun ω ↦ (f ω) ^ 2) 2 P :=
  (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2)).mpr
    ((hf.integrable_norm_rpow (by norm_num) (by simp)).congr (.of_forall fun ω ↦ by
      dsimp only [Pi.pow_apply]; rw [ENNReal.toReal_ofNat, show (4 : ℝ) = (4 : ℕ) by norm_num,
        Real.rpow_natCast, Real.norm_eq_abs, pow_four_abs]; ring))

private lemma int4_of_memLp {f : Ω → ℝ} (hf : MemLp f 4 P) : Integrable (fun ω ↦ (f ω) ^ 4) P :=
  (memLp_two_sq_of_four hf).integrable_sq.congr (.of_forall fun _ ↦ by dsimp only; ring)

private lemma memLp_four_of_int4 {f : Ω → ℝ} (hm : AEStronglyMeasurable f P)
    (hf4 : Integrable (fun ω ↦ (f ω) ^ 4) P) : MemLp f 4 P :=
  (integrable_norm_rpow_iff hm (by norm_num) (by simp)).mp (hf4.congr (.of_forall fun _ ↦ by
    dsimp only; rw [ENNReal.toReal_ofNat, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
      Real.norm_eq_abs, pow_four_abs]))

private lemma ps_pi (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (partialSups f n) ω = partialSups (fun k ↦ f k ω) n := by
  induction n with | zero => simp | succ _ ih => simp [ih]

private lemma ps_comp_mono {g : ℕ → ℝ} {φ : ℝ → ℝ} (hmono : MonotoneOn φ (Ici 0)) {n : ℕ}
    (hg0 : ∀ k ≤ n, 0 ≤ g k) : partialSups (fun k ↦ φ (g k)) n = φ (partialSups g n) := by
  have hex : ∀ m, ∃ j ≤ m, partialSups g m = g j := fun m ↦ by
    induction m with
    | zero => exact ⟨0, le_rfl, partialSups_zero g⟩
    | succ k ih =>
      obtain ⟨j, hj, hje⟩ := ih; rw [show partialSups g (k + 1) = partialSups g k ⊔ g (k + 1) from
        partialSups_succ g k, hje]
      exact (le_total (g j) (g (k + 1))).elim (fun h ↦ ⟨k + 1, le_rfl, sup_eq_right.mpr h⟩)
        (fun h ↦ ⟨j, hj.trans k.le_succ, sup_eq_left.mpr h⟩)
  obtain ⟨j₀, hj₀, heq₀⟩ := hex n
  exact le_antisymm (partialSups_le _ n _ fun k hk ↦ hmono (hg0 k hk) (heq₀ ▸ hg0 j₀ hj₀)
    (le_partialSups_of_le g hk)) (heq₀ ▸ le_partialSups_of_le (fun k ↦ φ (g k)) hj₀)

private lemma aesm_ps {f : ℕ → Ω → ℝ} {n : ℕ} (hf : ∀ k ≤ n, AEStronglyMeasurable (f k) P) :
    AEStronglyMeasurable (fun ω ↦ partialSups (fun k ↦ f k ω) n) P := by
  induction n with
  | zero => simpa using hf 0 le_rfl
  | succ m ih =>
    rw [show (fun ω ↦ partialSups (fun k ↦ f k ω) (m + 1)) =
      (fun ω ↦ partialSups (fun k ↦ f k ω) m) ⊔ f (m + 1) from
      funext fun _ ↦ partialSups_succ _ m]
    exact (ih fun k hk ↦ hf k (hk.trans m.le_succ)).sup (hf (m + 1) le_rfl)

private lemma int_ps_nonneg {f : ℕ → Ω → ℝ} {n : ℕ} (hpos : ∀ k ≤ n, ∀ ω, 0 ≤ f k ω)
    (hf : ∀ k ≤ n, Integrable (f k) P) :
    Integrable (fun ω ↦ partialSups (fun k ↦ f k ω) n) P := by
  induction n with
  | zero => simpa using hf 0 le_rfl
  | succ m ih =>
    have ih' := ih (fun k hk ↦ hpos k (hk.trans m.le_succ)) (fun k hk ↦ hf k (hk.trans m.le_succ))
    rw [show (fun ω ↦ partialSups (fun k ↦ f k ω) (m + 1)) =
      (fun ω ↦ partialSups (fun k ↦ f k ω) m) ⊔ f (m + 1) from
      funext fun _ ↦ partialSups_succ _ m]
    refine (ih'.add (hf (m + 1) le_rfl)).mono'
      (ih'.aestronglyMeasurable.sup (hf (m + 1) le_rfl).aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    have h0 := (hpos 0 (Nat.zero_le _) ω).trans
      (le_partialSups_of_le (fun k ↦ f k ω) (Nat.zero_le m))
    rw [Pi.sup_apply, Real.norm_of_nonneg (le_sup_of_le_left h0), Pi.add_apply]
    exact sup_le (by linarith [hpos (m + 1) le_rfl ω]) (by linarith)

private lemma ps_norm_sq_eq (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    (partialSups (fun k ω' ↦ ‖Z k ω'‖) N ω) ^ 2 = partialSups (fun k ↦ (Z k ω) ^ 2) N := by
  rw [ps_pi, ← ps_comp_mono (fun _ hx _ _ h ↦ pow_le_pow_left₀ hx h 2) (fun _ _ ↦ norm_nonneg _)]
  exact congrArg (fun g ↦ partialSups g N) (funext fun k ↦ sq_abs (Z k ω))

private lemma int_mul_le_sq {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf2 : ∫ ω, (f ω) ^ 2 ∂P ≤ A ^ 2)
    (hg2 : ∫ ω, (g ω) ^ 2 ∂P ≤ B ^ 2) :
    Integrable (fun ω ↦ f ω * g ω) P ∧ ∫ ω, f ω * g ω ∂P ≤ A * B :=
  ⟨hf.integrable_mul hg, le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (mul_nonneg hA hB)
    ((sq_integral_mul_le_integral_sq_mul_integral_sq hf hg).trans
      ((mul_le_mul hf2 hg2 (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg A)).trans_eq
        (by ring)))⟩

private lemma abs_exp_sub_exp_le (u v : ℝ) :
    |Real.exp u - Real.exp v| ≤ (Real.exp u + Real.exp v) * |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, add_comm, abs_sub_comm u v]; exact this v u (le_of_not_ge huv)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huv)),
    abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv),
    show Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring]
  exact (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u - v)])
    (Real.exp_pos v).le).trans (mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos u])
      (sub_nonneg.mpr huv))

private lemma sm_milstein_grid {hW : IsFilteredPreBrownianReal ℱ W P} {Y₀ : Ω → ℝ}
    (hY₀ : StronglyMeasurable[ℱ 0] Y₀) {μ b : ℝ → ℝ} (hμ : Measurable μ)
    (hb : Measurable b) (hb' : Measurable (deriv b)) (h : ℝ≥0) (k : ℕ) :
    StronglyMeasurable[ℱ (uniformTimeGrid h k)]
      (milsteinGrid μ b (deriv b) (uniformTimeGrid h) W Y₀ k) :=
  stronglyMeasurable_milsteinGrid hμ hb hb' ((monotone_uniformTimeGrid h).monotoneOn _)
    hW.adapted (by rw [uniformTimeGrid_zero]; exact hY₀) le_rfl

private lemma quadGauss_normalizer_ge_one {α β : ℝ} {h : ℝ≥0} (hβ : 2 * β * (h : ℝ) < 1) :
    1 ≤ (1 - 2 * β * (h : ℝ)) ^ (-1 / 2 : ℝ) *
      Real.exp (-β * (h : ℝ) + α ^ 2 * (h : ℝ) / (2 * (1 - 2 * β * (h : ℝ)))) := by
  let u : ℝ := β * (h : ℝ)
  have hu : 1 - 2 * u > 0 := by dsimp [u]; linarith
  have h1 : 1 - 2 * u ≤ Real.exp (-2 * u) := by
    have h := Real.add_one_le_exp (-2 * u)
    linarith
  have hrpow : Real.exp u ≤ (1 - 2 * u) ^ (-1 / 2 : ℝ) := by
    have hpow := Real.rpow_le_rpow_of_nonpos hu h1 (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    refine (le_of_eq ?_).trans hpow
    rw [← Real.exp_mul]; congr 1; ring
  have hbase : 1 ≤ (1 - 2 * u) ^ (-1 / 2 : ℝ) * Real.exp (-u) := by
    calc (1 : ℝ) = Real.exp u * Real.exp (-u) := by rw [← Real.exp_add]; simp
      _ ≤ (1 - 2 * u) ^ (-1 / 2 : ℝ) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le
  have hquad_nn : 0 ≤ α ^ 2 * (h : ℝ) / (2 * (1 - 2 * u)) := by
    dsimp [u] at hu ⊢; positivity
  calc (1 : ℝ) ≤ (1 - 2 * u) ^ (-1 / 2 : ℝ) * Real.exp (-u) := hbase
    _ ≤ (1 - 2 * u) ^ (-1 / 2 : ℝ) *
          (Real.exp (-u) * Real.exp (α ^ 2 * (h : ℝ) / (2 * (1 - 2 * u)))) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.exp_pos _).le
        (Real.one_le_exp hquad_nn)) (by positivity)
    _ = (1 - 2 * β * (h : ℝ)) ^ (-1 / 2 : ℝ) *
          Real.exp (-β * (h : ℝ) + α ^ 2 * (h : ℝ) / (2 * (1 - 2 * β * (h : ℝ)))) := by
      rw [mul_assoc, ← Real.exp_add]; dsimp [u]; congr 2; ring

private lemma integrable_quadGauss_mul_past [IsProbabilityMeasure P]
    {hW : IsFilteredPreBrownianReal ℱ W P} {k : ℕ} {h : ℝ≥0}
    {Z α β : Ω → ℝ} (hZ_sm : StronglyMeasurable[ℱ (uniformTimeGrid h k)] Z)
    (hZ1_int : Integrable Z P)
    (hα_meas : Measurable[ℱ (uniformTimeGrid h k)] α)
    (hβ_meas : Measurable[ℱ (uniformTimeGrid h k)] β)
    {A B : ℝ} (_hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hα_bdd : ∀ ω, |α ω| ≤ A) (hβ_bdd : ∀ ω, |β ω| ≤ B)
    (hquad : ∀ ω, 2 * β ω * (h : ℝ) ≤ 1 / 2) :
    let τ := uniformTimeGrid h
    let ΔW : Ω → ℝ := fun ω ↦ W (τ (k + 1)) ω - W (τ k) ω
    Integrable (fun ω ↦ Z ω * Real.exp (α ω * ΔW ω + β ω * (ΔW ω ^ 2 - (h : ℝ)))) P ∧
      P[fun ω ↦ Z ω * Real.exp (α ω * ΔW ω + β ω * (ΔW ω ^ 2 - (h : ℝ))) | ℱ (τ k)] =ᵐ[P]
        fun ω ↦ Z ω *
          ((1 - 2 * β ω * (h : ℝ)) ^ (-1 / 2 : ℝ) *
            Real.exp (-β ω * (h : ℝ) + (α ω) ^ 2 * (h : ℝ) / (2 * (1 - 2 * β ω * (h : ℝ))))) := by
  intro τ ΔW
  have hτ_mono := monotone_uniformTimeGrid h
  have hstep : τ k ≤ τ (k + 1) := hτ_mono k.le_succ
  have hΔW_meas : Measurable ΔW :=
    ((hW.adapted (τ (k + 1))).mono (ℱ.le _) le_rfl).sub
      ((hW.adapted (τ k)).mono (ℱ.le _) le_rfl)
  have hind : Indep (MeasurableSpace.comap ΔW inferInstance) (ℱ (τ k)) P :=
    hW.indep_sub hstep
  have hlaw : HasLaw ΔW (gaussianReal 0 h) P := by
    have hdiff : τ (k + 1) - τ k = h := by
      ext; rw [NNReal.coe_sub hstep]; exact coe_uniformTimeGrid_succ_sub h k
    have hsub := hW.hasLaw_sub_of_le hstep
    rwa [hdiff] at hsub
  have hZ_norm_int : Integrable (fun ω ↦ |Z ω|) P := hZ1_int.abs
  have hm_prod : AEStronglyMeasurable
      (fun ω ↦ Z ω * Real.exp (α ω * ΔW ω + β ω * (ΔW ω ^ 2 - (h : ℝ)))) P :=
    (((hZ_sm.mono (ℱ.le _)).measurable).mul
      (((hα_meas.mono (ℱ.le _) le_rfl).mul hΔW_meas).add
        ((hβ_meas.mono (ℱ.le _) le_rfl).mul
          ((hΔW_meas.pow_const 2).sub measurable_const))).exp).aestronglyMeasurable
  have hint : Integrable (fun ω ↦ Z ω * Real.exp (α ω * ΔW ω + β ω * (ΔW ω ^ 2 - (h : ℝ)))) P := by
    rcases eq_or_ne h 0 with rfl | hh_ne
    · have hΔW0 : ΔW =ᵐ[P] 0 := by
        have hdirac : HasLaw ΔW (Measure.dirac 0) P := by
          simpa [gaussianReal_zero_var] using hlaw
        have h0_eq : P {ω | ΔW ω ≠ 0} = 0 := by
          have hs : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
          rw [show {ω | ΔW ω ≠ 0} = ΔW ⁻¹' ({0}ᶜ) from rfl, ← Measure.map_apply hΔW_meas hs,
            hdirac.map_eq, Measure.dirac_apply' _ hs]
          simp
        rw [Filter.EventuallyEq, Filter.eventually_iff, mem_ae_iff]
        exact h0_eq
      refine hZ1_int.congr (hΔW0.mono fun ω h0 ↦ by simp [h0])
    · have hh_pos : (0 : ℝ) < h := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hh_ne)
      let θ₀ : ℝ := 1 / (4 * (h : ℝ))
      have hθ₀_pos : 0 < θ₀ := by positivity
      have hexp_G_int : Integrable (fun ω ↦ Real.exp (A * |ΔW ω| + θ₀ * ΔW ω ^ 2)) P := by
        have hp_int : Integrable (fun x : ℝ ↦ Real.exp (A * x + θ₀ * (x ^ 2 - (h : ℝ))))
            (gaussianReal 0 h) :=
          (integrable_exp_add_mul_sq_sub_gaussianReal_iff A θ₀ h).mpr (by
            dsimp [θ₀]; field_simp; norm_num)
        have hn_int : Integrable (fun x : ℝ ↦ Real.exp (-A * x + θ₀ * (x ^ 2 - (h : ℝ))))
            (gaussianReal 0 h) :=
          (integrable_exp_add_mul_sq_sub_gaussianReal_iff (-A) θ₀ h).mpr (by
            dsimp [θ₀]; field_simp; norm_num)
        have hsum := ((hlaw.integrable_comp hp_int).add
          (hlaw.integrable_comp hn_int)).const_mul (Real.exp (θ₀ * (h : ℝ)))
        refine hsum.mono' (by fun_prop) (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        change _ ≤ Real.exp (θ₀ * (h : ℝ)) *
          (Real.exp (A * ΔW ω + θ₀ * (ΔW ω ^ 2 - (h : ℝ))) +
            Real.exp (-A * ΔW ω + θ₀ * (ΔW ω ^ 2 - (h : ℝ))))
        rcases le_or_gt 0 (ΔW ω) with hΔ | hΔ
        · rw [abs_of_nonneg hΔ]
          have heq1 : Real.exp (A * ΔW ω + θ₀ * ΔW ω ^ 2) =
              Real.exp (θ₀ * (h : ℝ)) * Real.exp (A * ΔW ω + θ₀ * (ΔW ω ^ 2 - (h : ℝ))) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [heq1]
          nlinarith [Real.exp_pos (θ₀ * (h : ℝ)),
            Real.exp_pos (-A * ΔW ω + θ₀ * (ΔW ω ^ 2 - (h : ℝ)))]
        · rw [abs_of_neg hΔ]
          have heq2 : Real.exp (A * (-ΔW ω) + θ₀ * ΔW ω ^ 2) =
              Real.exp (θ₀ * (h : ℝ)) * Real.exp (-A * ΔW ω + θ₀ * (ΔW ω ^ 2 - (h : ℝ))) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [heq2]
          nlinarith [Real.exp_pos (θ₀ * (h : ℝ)),
            Real.exp_pos (A * ΔW ω + θ₀ * (ΔW ω ^ 2 - (h : ℝ)))]
      have hZ_abs_meas : Measurable (fun ω ↦ |Z ω|) :=
        continuous_abs.measurable.comp (hZ_sm.mono (ℱ.le _)).measurable
      have hZ_abs_filt : Measurable[ℱ (τ k)] (fun ω ↦ |Z ω|) :=
        continuous_abs.measurable.comp hZ_sm.measurable
      have hZ_indep : IndepFun (fun ω ↦ |Z ω|) ΔW P := by
        have h1 : Indep (.comap ΔW inferInstance) (.comap (fun ω ↦ |Z ω|) inferInstance) P :=
          indep_of_indep_of_le_right hind hZ_abs_filt.comap_le
        exact ((IndepFun_iff_Indep (fun ω ↦ |Z ω|) ΔW P).mpr h1.symm)
      have hG_ind : IndepFun (fun ω ↦ |Z ω|)
          (fun ω ↦ Real.exp (A * |ΔW ω| + θ₀ * ΔW ω ^ 2)) P :=
        hZ_indep.comp measurable_id (by fun_prop : Measurable fun x : ℝ ↦
          Real.exp (A * |x| + θ₀ * x ^ 2))
      have hdom := (hG_ind.integrable_mul hZ_norm_int hexp_G_int).const_mul (Real.exp (B * (h : ℝ)))
      refine hdom.mono' hm_prod (.of_forall fun ω ↦ ?_)
      simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul,
        abs_of_nonneg (Real.exp_pos _).le]
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hlin : α ω * ΔW ω ≤ A * |ΔW ω| :=
        (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hα_bdd ω) (abs_nonneg _))
      have hβ_neg : -β ω * (h : ℝ) ≤ B * (h : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [neg_le_abs (β ω), hβ_bdd ω]) hh_pos.le
      have hβ_sq : β ω * ΔW ω ^ 2 ≤ θ₀ * ΔW ω ^ 2 := by
        have hβθ : β ω ≤ θ₀ := by
          have := hquad ω; dsimp [θ₀]; rw [le_div_iff₀ (by positivity)]; linarith
        exact mul_le_mul_of_nonneg_right hβθ (sq_nonneg _)
      linarith [show β ω * (ΔW ω ^ 2 - (h : ℝ)) = β ω * ΔW ω ^ 2 + (-β ω * (h : ℝ)) by ring]
  let X_in : Ω → (ℝ × ℝ × ℝ) := fun ω ↦ (Z ω, α ω, β ω)
  have hX_meas : Measurable[ℱ (τ k)] X_in :=
    hZ_sm.measurable.prodMk (hα_meas.prodMk hβ_meas)
  let g_fn : ((ℝ × ℝ × ℝ) × ℝ) → ℝ :=
    fun p ↦ p.1.1 * Real.exp (p.1.2.1 * p.2 + p.1.2.2 * (p.2 ^ 2 - (h : ℝ)))
  have hg_sm : StronglyMeasurable g_fn := (by fun_prop : Measurable g_fn).stronglyMeasurable
  have hce := condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le (τ k)) hX_meas hΔW_meas hind hg_sm
    (hint.congr (.of_forall fun ω ↦ by simp [g_fn, X_in]))
  refine ⟨hint, ?_⟩
  filter_upwards [hce] with ω hω
  change P[fun ω' ↦ g_fn (X_in ω', ΔW ω') | ℱ (τ k)] ω = _
  rw [hω]; dsimp only [g_fn, X_in]
  rw [hlaw.map_eq, integral_const_mul]
  exact congrArg (Z ω * ·) (integral_exp_add_mul_sq_sub_gaussianReal (α ω) (by linarith [hquad ω]))

private lemma milstein_exp_mart_bound [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P) {Y₀ : Ω → ℝ} (hY₀ : StronglyMeasurable[ℱ 0] Y₀)
    {B₀ : ℝ} (hY₀_le : ∀ ω, Y₀ ω ≤ B₀) {μ b : ℝ → ℝ} (hμ : Measurable μ) (hb : Measurable b)
    (hb' : Measurable (deriv b)) {M : ℝ} (hM : 0 ≤ M) (hμ_bdd : ∀ x, |μ x| ≤ M)
    (hb_bdd : ∀ x, |b x| ≤ M) (hb'_bdd : ∀ x, |deriv b x| ≤ M)
    {h T : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ))
    (hquad : ∀ x, 4 * (b x * deriv b x) * (h : ℝ) ≤ 1 / 2) :
    let τ := uniformTimeGrid h
    let Ym := milsteinGrid μ b (deriv b) τ W Y₀
    MemLp (fun ω ↦ partialSups (fun n ↦ Real.exp (Ym n ω)) N) 4 P ∧
      ∫ ω, (partialSups (fun n ↦ Real.exp (Ym n ω)) N) ^ 4 ∂P ≤
        4 * Real.exp (4 * B₀ + (4 * M + 28 * M ^ 2) * (T : ℝ)) := by
  intro τ Ym
  have hτ_mono := monotone_uniformTimeGrid h
  have hdt (k : ℕ) : ((τ (k + 1) : ℝ) - τ k) = (h : ℝ) := coe_uniformTimeGrid_succ_sub h k
  let ΔW (k : ℕ) (ω : Ω) : ℝ := W (τ (k + 1)) ω - W (τ k) ω
  let α (k : ℕ) (ω : Ω) : ℝ := 2 * b (Ym k ω)
  let β (k : ℕ) (ω : Ω) : ℝ := b (Ym k ω) * deriv b (Ym k ω)
  let f (k : ℕ) (ω : Ω) : ℝ :=
    (1 - 2 * β k ω * (h : ℝ)) ^ (-1 / 2 : ℝ) *
      Real.exp (-β k ω * (h : ℝ) + (α k ω) ^ 2 * (h : ℝ) / (2 * (1 - 2 * β k ω * (h : ℝ))))
  let stepExp (k : ℕ) (ω : Ω) : ℝ :=
    Real.exp (α k ω * ΔW k ω + β k ω * (ΔW k ω ^ 2 - (h : ℝ))) / f k ω
  let M_mart : ℕ → Ω → ℝ := Nat.rec (fun _ ↦ 1) fun k prev ω ↦ prev ω * stepExp k ω
  let Fprod : ℕ → Ω → ℝ := Nat.rec (fun _ ↦ 1) fun k prev ω ↦ prev ω * f k ω
  have hα_bdd (k : ℕ) (ω : Ω) : |α k ω| ≤ 2 * M := by
    dsimp [α]; rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hb_bdd _) (by positivity)
  have hβ_bdd (k : ℕ) (ω : Ω) : |β k ω| ≤ M ^ 2 := by
    dsimp [β]; rw [abs_mul, sq]; exact mul_le_mul (hb_bdd _) (hb'_bdd _) (abs_nonneg _) hM
  have hβ_quad (k : ℕ) (ω : Ω) : 2 * β k ω * (h : ℝ) ≤ 1 / 2 := by
    dsimp [β]; linarith [hquad (Ym k ω)]
  have hf_ge1 (k : ℕ) (ω : Ω) : 1 ≤ f k ω :=
    quadGauss_normalizer_ge_one (by linarith [hβ_quad k ω])
  have hf_le (k : ℕ) (ω : Ω) : f k ω ≤ Real.exp (5 * M ^ 2 * (h : ℝ)) := by
    dsimp [f]
    rw [← integral_exp_add_mul_sq_sub_gaussianReal (α k ω) (by linarith [hβ_quad k ω])]
    refine (integral_exp_add_mul_sq_sub_gaussianReal_le (α k ω) (hβ_quad k ω)).trans
      (Real.exp_le_exp.mpr ?_)
    have ha2 : (α k ω) ^ 2 ≤ (2 * M) ^ 2 :=
      sq_abs (α k ω) ▸ pow_le_pow_left₀ (abs_nonneg _) (hα_bdd k ω) 2
    exact mul_le_mul_of_nonneg_right (by linarith [hβ_bdd k ω]) (NNReal.coe_nonneg h)
  have hM_pos (n : ℕ) (ω : Ω) : 0 < M_mart n ω := by
    induction n with
    | zero => dsimp [M_mart]; positivity
    | succ k ih =>
      dsimp [M_mart, stepExp]
      exact mul_pos ih (div_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one (hf_ge1 k ω)))
  have hα_meas (k : ℕ) : Measurable[ℱ (τ k)] (α k) :=
    (measurable_const.mul hb).comp (sm_milstein_grid (hW := hW) hY₀ hμ hb hb' h k).measurable
  have hβ_meas (k : ℕ) : Measurable[ℱ (τ k)] (β k) :=
    (hb.mul hb').comp (sm_milstein_grid (hW := hW) hY₀ hμ hb hb' h k).measurable
  have hf_meas (k : ℕ) : Measurable[ℱ (τ k)] (f k) := by
    dsimp [f]
    have h1 : Measurable[ℱ (τ k)] (fun ω ↦ 1 - 2 * β k ω * (h : ℝ)) :=
      measurable_const.sub ((measurable_const.mul (hβ_meas k)).mul measurable_const)
    have h2 : Measurable[ℱ (τ k)] (fun ω ↦ -β k ω * (h : ℝ) +
        (α k ω) ^ 2 * (h : ℝ) / (2 * (1 - 2 * β k ω * (h : ℝ)))) :=
      ((hβ_meas k).neg.mul measurable_const).add
        ((((hα_meas k).pow_const 2).mul measurable_const).div (measurable_const.mul h1))
    exact (h1.pow_const (-1 / 2 : ℝ)).mul h2.exp
  let 𝒢 : Filtration ℕ mΩ :=
    ⟨fun k ↦ ℱ (τ k), fun _ _ hij ↦ ℱ.mono (hτ_mono hij), fun _ ↦ ℱ.le _⟩
  have hM_sm : StronglyAdapted 𝒢 M_mart := by
    intro n
    induction n with
    | zero => exact stronglyMeasurable_const
    | succ k ih =>
      dsimp only [M_mart, stepExp]
      have hprev := ih.mono (ℱ.mono (hτ_mono k.le_succ))
      have hα' := (hα_meas k).stronglyMeasurable.mono (ℱ.mono (hτ_mono k.le_succ))
      have hβ' := (hβ_meas k).stronglyMeasurable.mono (ℱ.mono (hτ_mono k.le_succ))
      have hf' := (hf_meas k).stronglyMeasurable.mono (ℱ.mono (hτ_mono k.le_succ))
      have hΔW' : StronglyMeasurable[ℱ (τ (k + 1))] (ΔW k) :=
        ((hW.adapted (τ (k + 1))).stronglyMeasurable).sub
          ((hW.adapted (τ k)).stronglyMeasurable.mono (ℱ.mono (hτ_mono k.le_succ)))
      have harg_sm : StronglyMeasurable[ℱ (τ (k + 1))]
          (fun ω ↦ α k ω * ΔW k ω + β k ω * (ΔW k ω ^ 2 - (h : ℝ))) :=
        (hα'.mul hΔW').add (hβ'.mul ((hΔW'.pow 2).sub stronglyMeasurable_const))
      have hexp_sm : StronglyMeasurable[ℱ (τ (k + 1))]
          (fun ω ↦ Real.exp (α k ω * ΔW k ω + β k ω * (ΔW k ω ^ 2 - (h : ℝ)))) :=
        Real.continuous_exp.comp_stronglyMeasurable harg_sm
      exact hprev.mul (hexp_sm.div hf')
  have hM_sq_all : ∀ k : ℕ, Integrable (fun ω ↦ (M_mart k ω) ^ 2) P ∧
      ∫ ω, (M_mart k ω) ^ 2 ∂P ≤ Real.exp (18 * M ^ 2 * ((k : ℝ) * (h : ℝ))) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [M_mart], by simp [M_mart]⟩
    | succ k ih =>
      obtain ⟨hk_sq, hk_le⟩ := ih
      let Z : Ω → ℝ := fun ω ↦ (M_mart k ω) ^ 2 / (f k ω) ^ 2
      have hZ_sm : StronglyMeasurable[ℱ (τ k)] Z :=
        ((hM_sm k).pow 2).div ((hf_meas k).stronglyMeasurable.pow 2)
      have hZ_le_M2 (ω : Ω) : 0 ≤ Z ω ∧ Z ω ≤ (M_mart k ω) ^ 2 := by
        have hfpos : 0 < f k ω := lt_of_lt_of_le zero_lt_one (hf_ge1 k ω)
        refine ⟨by dsimp [Z]; positivity, div_le_self (sq_nonneg _) ?_⟩
        nlinarith [hf_ge1 k ω]
      have hZ_int : Integrable Z P :=
        hk_sq.mono' ((hZ_sm.mono (ℱ.le _)).aestronglyMeasurable) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hZ_le_M2 ω).1]; exact (hZ_le_M2 ω).2)
      obtain ⟨h_int, h_ce⟩ := integrable_quadGauss_mul_past (hW := hW) hZ_sm hZ_int
        (measurable_const.mul (hα_meas k) : Measurable[ℱ (τ k)] (fun ω ↦ 2 * α k ω))
        (measurable_const.mul (hβ_meas k) : Measurable[ℱ (τ k)] (fun ω ↦ 2 * β k ω))
        (by positivity : 0 ≤ 4 * M) (by positivity : 0 ≤ 2 * M ^ 2)
        (fun ω ↦ by
          change |2 * α k ω| ≤ 4 * M
          rw [abs_mul, abs_of_nonneg (by positivity)]; linarith [hα_bdd k ω])
        (fun ω ↦ by
          change |2 * β k ω| ≤ 2 * M ^ 2
          rw [abs_mul, abs_of_nonneg (by positivity)]; linarith [hβ_bdd k ω])
        (fun ω ↦ by dsimp [β]; linarith [hquad (Ym k ω)])
      have hMk1_sq_eq : (fun ω ↦ (M_mart (k + 1) ω) ^ 2) = fun ω ↦
          Z ω * Real.exp ((2 * α k ω) * ΔW k ω + (2 * β k ω) * (ΔW k ω ^ 2 - (h : ℝ))) := by
        ext ω
        change (M_mart k ω * (Real.exp (α k ω * ΔW k ω + β k ω * (ΔW k ω ^ 2 - (h : ℝ))) /
            f k ω)) ^ 2 =
          (M_mart k ω ^ 2 / f k ω ^ 2) *
            Real.exp (2 * α k ω * ΔW k ω + 2 * β k ω * (ΔW k ω ^ 2 - (h : ℝ)))
        rw [mul_pow, div_pow, ← Real.exp_nat_mul]
        have harg : (2 : ℕ) * (α k ω * ΔW k ω + β k ω * (ΔW k ω ^ 2 - (h : ℝ))) =
            2 * α k ω * ΔW k ω + 2 * β k ω * (ΔW k ω ^ 2 - (h : ℝ)) := by
          push_cast; ring
        rw [harg]; ring
      have h_int' : Integrable (fun ω ↦ (M_mart (k + 1) ω) ^ 2) P := by
        rwa [hMk1_sq_eq]
      refine ⟨h_int', ?_⟩
      rw [← integral_condExp (ℱ.le (τ k)) (f := fun ω ↦ (M_mart (k + 1) ω) ^ 2)]
      have hce_le : P[fun ω ↦ (M_mart (k + 1) ω) ^ 2 | ℱ (τ k)] ≤ᵐ[P]
          fun ω ↦ Real.exp (18 * M ^ 2 * (h : ℝ)) * (M_mart k ω) ^ 2 := by
        rw [hMk1_sq_eq]
        refine h_ce.mono fun ω hω ↦ ?_
        have hω' : P[fun ω' ↦ Z ω' *
            Real.exp ((2 * α k ω') * ΔW k ω' + (2 * β k ω') * (ΔW k ω' ^ 2 - (h : ℝ))) |
              ℱ (τ k)] ω =
            Z ω * ((1 - 2 * (2 * β k ω) * (h : ℝ)) ^ (-1 / 2 : ℝ) *
              Real.exp (-(2 * β k ω) * (h : ℝ) +
                (2 * α k ω) ^ 2 * (h : ℝ) / (2 * (1 - 2 * (2 * β k ω) * (h : ℝ))))) := hω
        rw [hω']
        have hMom_le : (1 - 2 * (2 * β k ω) * (h : ℝ)) ^ (-1 / 2 : ℝ) *
              Real.exp (-(2 * β k ω) * (h : ℝ) +
                (2 * α k ω) ^ 2 * (h : ℝ) / (2 * (1 - 2 * (2 * β k ω) * (h : ℝ)))) ≤
            Real.exp (18 * M ^ 2 * (h : ℝ)) := by
          rw [← integral_exp_add_mul_sq_sub_gaussianReal (2 * α k ω)
            (by dsimp [β]; linarith [hquad (Ym k ω)])]
          refine (integral_exp_add_mul_sq_sub_gaussianReal_le (2 * α k ω)
            (by dsimp [β]; linarith [hquad (Ym k ω)])).trans (Real.exp_le_exp.mpr ?_)
          have ha2 : (2 * α k ω) ^ 2 ≤ (4 * M) ^ 2 := by
            rw [mul_pow]; have := sq_abs (α k ω) ▸ pow_le_pow_left₀ (abs_nonneg _)
              (hα_bdd k ω) 2
            nlinarith
          have hb1 : |2 * β k ω| ≤ 2 * M ^ 2 := by
            rw [abs_mul, abs_of_nonneg (by positivity)]; linarith [hβ_bdd k ω]
          exact mul_le_mul_of_nonneg_right (by linarith) (NNReal.coe_nonneg h)
        calc Z ω * ((1 - 2 * (2 * β k ω) * (h : ℝ)) ^ (-1 / 2 : ℝ) *
              Real.exp (-(2 * β k ω) * (h : ℝ) +
                (2 * α k ω) ^ 2 * (h : ℝ) / (2 * (1 - 2 * (2 * β k ω) * (h : ℝ)))))
            ≤ Z ω * Real.exp (18 * M ^ 2 * (h : ℝ)) :=
              mul_le_mul_of_nonneg_left hMom_le (hZ_le_M2 ω).1
          _ ≤ (M_mart k ω) ^ 2 * Real.exp (18 * M ^ 2 * (h : ℝ)) :=
              mul_le_mul_of_nonneg_right (hZ_le_M2 ω).2 (Real.exp_pos _).le
          _ = Real.exp (18 * M ^ 2 * (h : ℝ)) * (M_mart k ω) ^ 2 := by ring
      refine (integral_mono_ae integrable_condExp (hk_sq.const_mul _) hce_le).trans ?_
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hk_le (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]; congr 1; push_cast; ring
  have hM_lp2 (k : ℕ) : MemLp (M_mart k) 2 P :=
    (memLp_two_iff_integrable_sq ((hM_sm k).mono (ℱ.le _)).aestronglyMeasurable).mpr
      (hM_sq_all k).1
  have hM_mart : Martingale M_mart 𝒢 P := by
    refine martingale_nat hM_sm (fun k ↦ (hM_lp2 k).integrable one_le_two) fun k ↦ ?_
    let Z₁ : Ω → ℝ := fun ω ↦ M_mart k ω / f k ω
    have hZ₁_sm : StronglyMeasurable[ℱ (τ k)] Z₁ :=
      (hM_sm k).div (hf_meas k).stronglyMeasurable
    have hZ₁_int : Integrable Z₁ P :=
      ((hM_lp2 k).integrable one_le_two).mono'
        (hZ₁_sm.mono (ℱ.le _)).aestronglyMeasurable (.of_forall fun ω ↦ by
          dsimp [Z₁]; rw [abs_div,
            abs_of_nonneg (lt_of_lt_of_le zero_lt_one (hf_ge1 k ω)).le,
            abs_of_nonneg (hM_pos k ω).le]
          exact div_le_self (hM_pos k ω).le (hf_ge1 k ω))
    obtain ⟨_, h_ce1⟩ := integrable_quadGauss_mul_past (hW := hW) hZ₁_sm hZ₁_int
      (hα_meas k) (hβ_meas k) (by positivity : 0 ≤ 2 * M) (sq_nonneg M) (hα_bdd k) (hβ_bdd k)
      (hβ_quad k)
    have hMk1_eq : M_mart (k + 1) = fun ω ↦ Z₁ ω *
        Real.exp (α k ω * ΔW k ω + β k ω * (ΔW k ω ^ 2 - (h : ℝ))) := by
      ext ω; dsimp [M_mart, stepExp, Z₁]; ring
    rw [hMk1_eq]
    exact (h_ce1.mono fun ω hω ↦ by
      dsimp only at hω ⊢
      have hω' : P[fun ω' ↦ Z₁ ω' * Real.exp (α k ω' * ΔW k ω' + β k ω' * (ΔW k ω' ^ 2 - ↑h)) |
          ℱ (τ k)] ω = Z₁ ω * f k ω := hω
      rw [hω']; dsimp only [Z₁]
      exact (div_mul_cancel₀ (M_mart k ω) (lt_of_lt_of_le zero_lt_one (hf_ge1 k ω)).ne').symm)
  have hF_le (n : ℕ) (hn : n ≤ N) (ω : Ω) :
      Fprod n ω ≤ Real.exp (5 * M ^ 2 * (T : ℝ)) := by
    have h1 : Fprod n ω ≤ Real.exp (5 * M ^ 2 * ((n : ℝ) * (h : ℝ))) := by
      induction n with
      | zero => simp [Fprod]
      | succ k ih =>
        have ih' := ih (Nat.le_of_succ_le hn)
        change Fprod k ω * f k ω ≤ _
        refine (mul_le_mul ih' (hf_le k ω) (lt_of_lt_of_le zero_lt_one (hf_ge1 k ω)).le
          (Real.exp_pos _).le).trans_eq ?_
        rw [← Real.exp_add]; congr 1; push_cast; ring
    exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (NNReal.coe_nonneg h)).trans hNh)
      (by positivity)))
  have hExp_pt (n : ℕ) (hn : n ≤ N) (ω : Ω) :
      Real.exp (2 * Ym n ω) ≤
        Real.exp (2 * B₀ + (2 * M + 5 * M ^ 2) * (T : ℝ)) * ‖M_mart n ω‖ := by
    have hsplit (m : ℕ) : Real.exp (2 * Ym m ω) =
        Real.exp (2 * Y₀ ω + 2 * ∑ k ∈ Finset.range m, μ (Ym k ω) * (h : ℝ)) *
          (Fprod m ω * M_mart m ω) := by
      induction m with
      | zero => simp [Ym, Fprod, M_mart]
      | succ k ih =>
        have hstep_Ym : 2 * Ym (k + 1) ω = (2 * Ym k ω) + 2 * μ (Ym k ω) * (h : ℝ) +
            (α k ω * ΔW k ω + β k ω * (ΔW k ω ^ 2 - (h : ℝ))) := by
          change 2 * milsteinGrid μ b (deriv b) τ W Y₀ (k + 1) ω = _
          rw [milsteinGrid_succ, milsteinStep_apply, eulerMaruyamaStep_apply,
            doubleItoIncrement_apply, hdt k]
          dsimp [Ym, α, β, ΔW]; ring
        have hfpos : 0 < f k ω := lt_of_lt_of_le zero_lt_one (hf_ge1 k ω)
        rw [hstep_Ym, Real.exp_add, Real.exp_add, ih]
        have hsum_exp : Real.exp (2 * Y₀ ω + 2 * ∑ j ∈ Finset.range (k + 1), μ (Ym j ω) * (h : ℝ)) =
            Real.exp (2 * Y₀ ω + 2 * ∑ j ∈ Finset.range k, μ (Ym j ω) * (h : ℝ)) *
              Real.exp (2 * (μ (Ym k ω) * (h : ℝ))) := by
          rw [Finset.sum_range_succ, mul_add, ← add_assoc, Real.exp_add]
        have hstep_eq : f k ω * stepExp k ω =
            Real.exp (α k ω * ΔW k ω + β k ω * (ΔW k ω ^ 2 - (h : ℝ))) := by
          dsimp only [stepExp]; exact mul_div_cancel₀ _ hfpos.ne'
        have hF_succ : Fprod (k + 1) ω = Fprod k ω * f k ω := rfl
        have hM_succ : M_mart (k + 1) ω = M_mart k ω * stepExp k ω := rfl
        rw [hF_succ, hM_succ, hsum_exp, ← hstep_eq]; ring_nf
        simp_rw [mul_comm (h : ℝ) (μ (Ym _ ω))]; ring
    rw [hsplit n, Real.norm_of_nonneg (hM_pos n ω).le]
    have hdrift : 2 * Y₀ ω + 2 * ∑ k ∈ Finset.range n, μ (Ym k ω) * (h : ℝ) ≤
        2 * B₀ + 2 * M * (T : ℝ) := by
      have hsum_le : ∑ k ∈ Finset.range n, μ (Ym k ω) * (h : ℝ) ≤ M * (T : ℝ) := by
        refine (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (hμ_bdd _)) (NNReal.coe_nonneg h)).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc (n : ℝ) * (M * (h : ℝ)) = M * ((n : ℝ) * (h : ℝ)) := by ring
          _ ≤ M * (T : ℝ) := mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (NNReal.coe_nonneg h)).trans hNh)
              hM
      linarith [hY₀_le ω]
    have hprod : Real.exp (2 * Y₀ ω + 2 * ∑ k ∈ Finset.range n, μ (Ym k ω) * (h : ℝ)) *
          Fprod n ω ≤
        Real.exp (2 * B₀ + (2 * M + 5 * M ^ 2) * (T : ℝ)) := by
      refine (mul_le_mul (Real.exp_le_exp.mpr hdrift) (hF_le n hn ω) ?_
        (Real.exp_pos _).le).trans_eq ?_
      · clear hdrift
        induction n with
        | zero => simp [Fprod]
        | succ k ih =>
          exact mul_nonneg (ih (Nat.le_of_succ_le hn))
            (lt_of_lt_of_le zero_lt_one (hf_ge1 k ω)).le
      · rw [← Real.exp_add]; congr 1; ring
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hprod (hM_pos n ω).le
  let C_det : ℝ := Real.exp (2 * B₀ + (2 * M + 5 * M ^ 2) * (T : ℝ))
  have hps_Z2_int : Integrable (fun ω ↦ (partialSups (fun k ω' ↦ ‖M_mart k ω'‖) N ω) ^ 2) P := by
    rw [funext (ps_norm_sq_eq M_mart N)]
    exact int_ps_nonneg (fun _ _ _ ↦ sq_nonneg _) fun k _ ↦ (hM_sq_all k).1
  let S : Ω → ℝ := fun ω ↦ partialSups (fun n ↦ Real.exp (Ym n ω)) N
  have hS_meas : AEStronglyMeasurable S P :=
    aesm_ps fun k _ ↦ Real.continuous_exp.comp_aestronglyMeasurable
      (((sm_milstein_grid (hW := hW) hY₀ hμ hb hb' h k).mono (ℱ.le _)).aestronglyMeasurable)
  have hS4_le : ∀ ω, (S ω) ^ 4 ≤
      C_det ^ 2 * (partialSups (fun k ω' ↦ ‖M_mart k ω'‖) N ω) ^ 2 := fun ω ↦ by
    have hS2 : (S ω) ^ 2 = partialSups (fun n ↦ Real.exp (2 * Ym n ω)) N := by
      rw [← ps_comp_mono (fun _ hx _ _ hle ↦ pow_le_pow_left₀ hx hle 2)
        (fun _ _ ↦ (Real.exp_pos _).le)]
      exact congrArg (fun g ↦ partialSups g N)
        (funext fun _ ↦ by rw [← Real.exp_nat_mul]; congr 1)
    have hle1 : partialSups (fun n ↦ Real.exp (2 * Ym n ω)) N ≤
        C_det * partialSups (fun k ω' ↦ ‖M_mart k ω'‖) N ω := by
      rw [ps_pi]; exact partialSups_le _ N _ fun n hn ↦ (hExp_pt n hn ω).trans
        (mul_le_mul_of_nonneg_left (le_partialSups_of_le (fun k ↦ ‖M_mart k ω‖) hn) (by positivity))
    have hnn := (Real.exp_pos _).le.trans
      (le_partialSups_of_le (fun n ↦ Real.exp (2 * Ym n ω)) (Nat.zero_le N))
    calc (S ω) ^ 4 = (partialSups (fun n ↦ Real.exp (2 * Ym n ω)) N) ^ 2 := by rw [← hS2]; ring
      _ ≤ (C_det * partialSups (fun k ω' ↦ ‖M_mart k ω'‖) N ω) ^ 2 := pow_le_pow_left₀ hnn hle1 2
      _ = C_det ^ 2 * (partialSups (fun k ω' ↦ ‖M_mart k ω'‖) N ω) ^ 2 := by ring
  have hS4_int : Integrable (fun ω ↦ (S ω) ^ 4) P :=
    (hps_Z2_int.const_mul (C_det ^ 2)).mono' (hS_meas.pow 4)
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hS4_le ω)
  refine ⟨memLp_four_of_int4 hS_meas hS4_int, (integral_mono hS4_int
    (hps_Z2_int.const_mul (C_det ^ 2)) hS4_le).trans ?_⟩
  rw [integral_const_mul]
  have hMN_le : ∫ ω, ‖M_mart N ω‖ ^ 2 ∂P ≤ Real.exp (18 * M ^ 2 * (T : ℝ)) := by
    simp_rw [Real.norm_eq_abs, sq_abs]
    exact (hM_sq_all N).2.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hNh (by positivity)))
  have hdoob := (hM_mart.integral_sq_partialSups_norm_le N (hM_lp2 N)).trans
    (mul_le_mul_of_nonneg_left hMN_le (by positivity : (0 : ℝ) ≤ 4))
  exact (mul_le_mul_of_nonneg_left hdoob (sq_nonneg _)).trans_eq (by
    dsimp [C_det]; rw [← Real.exp_nat_mul, mul_comm _ (4 * _), mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring)

/-- Fourth-moment $L^4(P)$ membership of $\max_{n \le N} \exp(Y^{\mathrm{Mil}}_n)$ under the
quadratic stability condition $4 b(x) b'(x) h \le 1/2$. -/
theorem memLp_four_partialSups_exp_milsteinGrid (hW : IsFilteredPreBrownianReal ℱ W P)
    {Y₀ : Ω → ℝ} (hY₀ : StronglyMeasurable[ℱ 0] Y₀) {B₀ : ℝ} (hY₀_le : ∀ ω, Y₀ ω ≤ B₀)
    {μ b : ℝ → ℝ} (hμ : Measurable μ) (hb : Measurable b) (hb' : Measurable (deriv b))
    {M : ℝ} (hM : 0 ≤ M) (hμ_bdd : ∀ x, |μ x| ≤ M) (hb_bdd : ∀ x, |b x| ≤ M)
    (hb'_bdd : ∀ x, |deriv b x| ≤ M) {h T : ℝ≥0} {N : ℕ}
    (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ))
    (hquad : ∀ x, 4 * (b x * deriv b x) * (h : ℝ) ≤ 1 / 2) :
    MemLp (fun ω ↦ partialSups
      (fun n ↦ Real.exp (milsteinGrid μ b (deriv b) (uniformTimeGrid h) W Y₀ n ω)) N) 4 P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (milstein_exp_mart_bound hW hY₀ hY₀_le hμ hb hb' hM hμ_bdd hb_bdd hb'_bdd hNh hquad).1

/-- Fourth-moment $L^4(P)$ membership of $\max_{n \le N} \exp(Y_{nh})$ for an autonomous
bounded Brownian Itô process. -/
theorem memLp_four_partialSups_exp_itoProcess {Y₀ : Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {B₀ : ℝ} (hY₀_le : ∀ ω, Y₀ ω ≤ B₀) {μ b : ℝ → ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsBrownianItoProcess hW Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) Y)
    {M : ℝ} (hμ_bdd : ∀ x, |μ x| ≤ M) (hb_bdd : ∀ x, |b x| ≤ M)
    {h T : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ)) :
    MemLp (fun ω ↦ partialSups (fun n ↦ Real.exp (Y (uniformTimeGrid h n) ω)) N) 4 P :=
  memLp_four_partialSups_exp_isBrownianItoProcess_grid hc hY₀_le hY hμ_bdd hb_bdd hNh

private lemma milstein_exp_transfer_core {Y₀ : Ω → ℝ} {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {B₀ : ℝ} (hY₀_le : ∀ ω, Y₀ ω ≤ B₀)
    {μ b : ℝ → ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsBrownianItoProcess hW Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) Y)
    (hμ : ContDiff ℝ 2 μ) (hb : ContDiff ℝ 2 b) {M : ℝ} (hM : 0 ≤ M)
    (hμ₀ : ∀ x, |μ x| ≤ M) (hμ₁ : ∀ x, |deriv μ x| ≤ M) (hμ₂ : ∀ x, |deriv (deriv μ) x| ≤ M)
    (hb₀ : ∀ x, |b x| ≤ M) (hb₁ : ∀ x, |deriv b x| ≤ M) (hb₂ : ∀ x, |deriv (deriv b) x| ≤ M)
    {h T : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ))
    (hquad : ∀ x, 4 * (b x * deriv b x) * (h : ℝ) ≤ 1 / 2) :
    let τ := uniformTimeGrid h
    let Ym := milsteinGrid μ b (deriv b) τ W Y₀
    Integrable (fun ω ↦ partialSups
      (fun n ↦ (Real.exp (Ym n ω) - Real.exp (Y (τ n) ω)) ^ 2) N) P ∧
      ∫ ω, partialSups
        (fun n ↦ (Real.exp (Ym n ω) - Real.exp (Y (τ n) ω)) ^ 2) N ∂P ≤
        milsteinExpStrongErrorConst B₀ M T * (h : ℝ) ^ 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro τ Ym
  have hμm : Measurable μ := hμ.continuous.measurable
  have hbm : Measurable b := hb.continuous.measurable
  have hb'm : Measurable (deriv b) := (hb.deriv' (n := 1)).continuous.measurable
  obtain ⟨hSem_lp4, hSem_le⟩ :=
    milstein_exp_mart_bound hW hY.stronglyMeasurable_init hY₀_le hμm hbm hb'm hM hμ₀ hb₀ hb₁
      hNh hquad
  have hSY_lp4 :=
    memLp_four_partialSups_exp_isBrownianItoProcess_grid hc hY₀_le hY hμ₀ hb₀ hNh
  have hSY_le' :=
    integral_pow_four_partialSups_exp_isBrownianItoProcess_grid_le hc hY₀_le hY hμ₀ hb₀ hNh
  have hSY_le : ∫ ω, (partialSups (fun n ↦ Real.exp (Y (τ n) ω)) N) ^ 4 ∂P ≤
      4 * Real.exp (4 * B₀ + (4 * M + 28 * M ^ 2) * (T : ℝ)) := by
    refine hSY_le'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have : 8 * M ^ 2 ≤ 28 * M ^ 2 := by nlinarith [sq_nonneg M]
    linarith [mul_le_mul_of_nonneg_right (add_le_add_left this (4 * M)) (NNReal.coe_nonneg T)]
  have hE4_int' :=
    integrable_partialSups_milsteinGrid_sub_pow_four hW hc hY hμ hb hM hμ₀ hb₀ hb₁ h N
  have hE4_le' :=
    integral_partialSups_milsteinGrid_sub_pow_four_le hW hc hY hμ hb hM hμ₀ hμ₁ hμ₂ hb₀ hb₁ hb₂ hNh
  have hE4_eq : (fun ω ↦ partialSups (fun n ↦ (Ym n ω - Y (τ n) ω) ^ 4) N) =
      fun ω ↦ partialSups
        (fun n ↦ (milsteinGrid μ b (deriv b) (fun k ↦ k • h) W Y₀ n ω - Y (n • h) ω) ^ 4) N := by
    ext ω; dsimp only [Ym, τ]
    have hgrid : uniformTimeGrid h = fun k ↦ k • h := funext (uniformTimeGrid_eq_nsmul h)
    rw [hgrid]
  have hE4_int : Integrable (fun ω ↦ partialSups (fun n ↦ (Ym n ω - Y (τ n) ω) ^ 4) N) P := by
    rwa [hE4_eq]
  have hE4_le : ∫ ω, partialSups (fun n ↦ (Ym n ω - Y (τ n) ω) ^ 4) N ∂P ≤
      milsteinStrongFourthErrorConst M T * (h : ℝ) ^ 4 := by
    rw [hE4_eq]; exact hE4_le'
  let Sem : Ω → ℝ := fun ω ↦ partialSups (fun n ↦ Real.exp (Ym n ω)) N
  let SY : Ω → ℝ := fun ω ↦ partialSups (fun n ↦ Real.exp (Y (τ n) ω)) N
  let E4 : Ω → ℝ := fun ω ↦ partialSups (fun n ↦ (Ym n ω - Y (τ n) ω) ^ 4) N
  let F : Ω → ℝ := fun ω ↦ (Sem ω + SY ω) ^ 2
  let G : Ω → ℝ := fun ω ↦ Real.sqrt (E4 ω)
  have hSem4 := int4_of_memLp hSem_lp4
  have hSY4 := int4_of_memLp hSY_lp4
  have hF_lp := memLp_two_sq_of_four (hSem_lp4.add hSY_lp4)
  have hG2_eq : (fun ω ↦ (G ω) ^ 2) = E4 :=
    funext fun ω ↦ Real.sq_sqrt ((by positivity : (0 : ℝ) ≤ (Ym 0 ω - Y (τ 0) ω) ^ 4).trans
      (le_partialSups_of_le (fun n ↦ (Ym n ω - Y (τ n) ω) ^ 4) (Nat.zero_le N)))
  have hG_lp := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hE4_int.aestronglyMeasurable)).mpr
    (hG2_eq ▸ hE4_int)
  let A : ℝ := 8 * Real.exp (2 * B₀ + (2 * M + 14 * M ^ 2) * (T : ℝ))
  let B : ℝ := Real.sqrt (milsteinStrongFourthErrorConst M T) * (h : ℝ) ^ 2
  have hF2_le : ∫ ω, (F ω) ^ 2 ∂P ≤ A ^ 2 := by
    refine (integral_mono hF_lp.integrable_sq ((hSem4.const_mul 8).add (hSY4.const_mul 8))
      fun ω ↦ by
        change ((Sem ω + SY ω) ^ 2) ^ 2 ≤ _
        rw [show ((Sem ω + SY ω) ^ 2) ^ 2 = (Sem ω + SY ω) ^ 4 by ring]
        exact add_pow_four_le (Sem ω) (SY ω)).trans ?_
    simp only [Pi.add_apply]; rw [integral_add (hSem4.const_mul 8) (hSY4.const_mul 8),
      integral_const_mul, integral_const_mul]
    have hA2 : A ^ 2 = 64 * Real.exp (4 * B₀ + (4 * M + 28 * M ^ 2) * (T : ℝ)) := by
      dsimp [A]; rw [mul_pow, ← Real.exp_nat_mul]
      rw [show (2 : ℕ) * (2 * B₀ + (2 * M + 14 * M ^ 2) * (T : ℝ)) =
        4 * B₀ + (4 * M + 28 * M ^ 2) * (T : ℝ) by push_cast; ring]; norm_num
    linarith
  have hG2_le : ∫ ω, (G ω) ^ 2 ∂P ≤ B ^ 2 := by
    rw [hG2_eq]; exact hE4_le.trans_eq (by
      dsimp [B]; rw [mul_pow, Real.sq_sqrt (milsteinStrongFourthErrorConst_nonneg M T)]; ring)
  obtain ⟨hFG_int, hFG_le⟩ := int_mul_le_sq hF_lp hG_lp (by dsimp [A]; positivity)
    (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) hF2_le hG2_le
  have hpt_dom : ∀ ω, partialSups
      (fun n ↦ (Real.exp (Ym n ω) - Real.exp (Y (τ n) ω)) ^ 2) N ≤ F ω * G ω := fun ω ↦
    partialSups_le _ N _ fun n hn ↦ by
      have hmvt := pow_le_pow_left₀ (abs_nonneg _) (abs_exp_sub_exp_le (Ym n ω) (Y (τ n) ω)) 2
      rw [sq_abs, mul_pow, sq_abs] at hmvt
      have hsum_le := add_le_add (le_partialSups_of_le (fun j ↦ Real.exp (Ym j ω)) hn)
        (le_partialSups_of_le (fun j ↦ Real.exp (Y (τ j) ω)) hn)
      have herr_sq : (Ym n ω - Y (τ n) ω) ^ 2 ≤ G ω := by
        rw [← Real.sqrt_sq (sq_nonneg _)]; refine Real.sqrt_le_sqrt ?_
        rw [show ((Ym n ω - Y (τ n) ω) ^ 2) ^ 2 = (Ym n ω - Y (τ n) ω) ^ 4 by ring]
        exact le_partialSups_of_le (fun j ↦ (Ym j ω - Y (τ j) ω) ^ 4) hn
      exact hmvt.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hsum_le 2)
        herr_sq (sq_nonneg _) (sq_nonneg _))
  have hps_int : Integrable (fun ω ↦ partialSups
      (fun n ↦ (Real.exp (Ym n ω) - Real.exp (Y (τ n) ω)) ^ 2) N) P :=
    hFG_int.mono' (aesm_ps fun k _ ↦ ((Real.continuous_exp.comp_stronglyMeasurable
      ((sm_milstein_grid (hW := hW) hY.stronglyMeasurable_init hμm hbm hb'm h k).mono
        (ℱ.le _))).sub
      (Real.continuous_exp.comp_stronglyMeasurable
        ((hY.stronglyAdapted (τ k)).mono (ℱ.le _)))).pow 2 |>.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg ((sq_nonneg _).trans (le_partialSups_of_le
          (fun n ↦ (Real.exp (Ym n ω) - Real.exp (Y (τ n) ω)) ^ 2) (Nat.zero_le N)))]
        exact hpt_dom ω)
  refine ⟨hps_int, (integral_mono hps_int hFG_int hpt_dom).trans (hFG_le.trans_eq ?_)⟩
  dsimp [A, B]; rw [milsteinExpStrongErrorConst_apply, abs_of_nonneg hM]; ring

/-- Integrability of the running maximum squared exponential Milstein error on $[0, T]$. -/
theorem integrable_partialSups_exp_milsteinGrid_sub_sq {Y₀ : Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {B₀ : ℝ} (hY₀_le : ∀ ω, Y₀ ω ≤ B₀) {μ b : ℝ → ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsBrownianItoProcess hW Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) Y)
    (hμ : ContDiff ℝ 2 μ) (hb : ContDiff ℝ 2 b) {M : ℝ} (hM : 0 ≤ M)
    (hμ₀ : ∀ x, |μ x| ≤ M) (hμ₁ : ∀ x, |deriv μ x| ≤ M) (hμ₂ : ∀ x, |deriv (deriv μ) x| ≤ M)
    (hb₀ : ∀ x, |b x| ≤ M) (hb₁ : ∀ x, |deriv b x| ≤ M) (hb₂ : ∀ x, |deriv (deriv b) x| ≤ M)
    {h T : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ))
    (hquad : ∀ x, 4 * (b x * deriv b x) * (h : ℝ) ≤ 1 / 2) :
    Integrable (fun ω ↦ partialSups
      (fun n ↦ (Real.exp (milsteinGrid μ b (deriv b) (uniformTimeGrid h) W Y₀ n ω) -
        Real.exp (Y (uniformTimeGrid h n) ω)) ^ 2) N) P :=
  (milstein_exp_transfer_core hc hY₀_le hY hμ hb hM hμ₀ hμ₁ hμ₂ hb₀ hb₁ hb₂ hNh hquad).1

/-- **Uniform strong order-$1$ exponential-composition transfer**: under the explicit step-size
threshold `(h : ℝ) ≤ milsteinExpStepThreshold M`,
$\mathbb{E}[\max_{n \le N} (\exp(Y^{\mathrm{Mil}}_n) - \exp(Y_{n h}))^2] \le
C_{\exp}(B_0, M, T)\,h^2$. -/
theorem integral_partialSups_exp_milsteinGrid_sub_sq_le {Y₀ : Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {B₀ : ℝ} (hY₀_le : ∀ ω, Y₀ ω ≤ B₀) {μ b : ℝ → ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsBrownianItoProcess hW Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) Y)
    (hμ : ContDiff ℝ 2 μ) (hb : ContDiff ℝ 2 b) {M : ℝ} (hM : 0 ≤ M)
    (hμ₀ : ∀ x, |μ x| ≤ M) (hμ₁ : ∀ x, |deriv μ x| ≤ M) (hμ₂ : ∀ x, |deriv (deriv μ) x| ≤ M)
    (hb₀ : ∀ x, |b x| ≤ M) (hb₁ : ∀ x, |deriv b x| ≤ M) (hb₂ : ∀ x, |deriv (deriv b) x| ≤ M)
    {h T : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ))
    (hh_le : (h : ℝ) ≤ milsteinExpStepThreshold M) :
    ∫ ω, partialSups
      (fun n ↦ (Real.exp (milsteinGrid μ b (deriv b) (uniformTimeGrid h) W Y₀ n ω) -
        Real.exp (Y (uniformTimeGrid h n) ω)) ^ 2) N ∂P ≤
      milsteinExpStrongErrorConst B₀ M T * (h : ℝ) ^ 2 := by
  refine (milstein_exp_transfer_core hc hY₀_le hY hμ hb hM hμ₀ hμ₁ hμ₂ hb₀ hb₁ hb₂ hNh
    fun x ↦ ?_).2
  have hM1 : M ^ 2 ≤ (max M 1) ^ 2 := pow_le_pow_left₀ hM (le_max_left M 1) 2
  have h1pos : (0 : ℝ) < (max M 1) ^ 2 := by
    have : 0 < max M 1 := zero_lt_one.trans_le (le_max_right M 1); positivity
  have hbb' : b x * deriv b x ≤ M ^ 2 :=
    (le_abs_self _).trans (by rw [abs_mul, sq]; exact mul_le_mul (hb₀ x) (hb₁ x) (abs_nonneg _) hM)
  have hh4 : 4 * (b x * deriv b x) * (h : ℝ) ≤ 4 * (max M 1) ^ 2 * (h : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbb'.trans hM1) (by positivity))
      (NNReal.coe_nonneg h)
  rw [milsteinExpStepThreshold_apply] at hh_le
  have hh8 : 4 * (max M 1) ^ 2 * (h : ℝ) ≤ 1 / 2 := by
    calc 4 * (max M 1) ^ 2 * (h : ℝ)
        ≤ 4 * (max M 1) ^ 2 * (1 / (8 * (max M 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hh_le (by positivity)
      _ = 1 / 2 := by field_simp [h1pos.ne']; norm_num
  exact hh4.trans hh8

/-- **Unconditional strong order-$1$ exponential-composition transfer for non-positive
$b b' \le 0$**: holds for **every** step size `h ≥ 0` with `(N : ℝ) * h ≤ T` without any
step-size restriction. -/
theorem integral_partialSups_exp_milsteinGrid_sub_sq_le_of_nonpos {Y₀ : Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {B₀ : ℝ} (hY₀_le : ∀ ω, Y₀ ω ≤ B₀) {μ b : ℝ → ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsBrownianItoProcess hW Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) Y)
    (hμ : ContDiff ℝ 2 μ) (hb : ContDiff ℝ 2 b) {M : ℝ} (hM : 0 ≤ M)
    (hμ₀ : ∀ x, |μ x| ≤ M) (hμ₁ : ∀ x, |deriv μ x| ≤ M) (hμ₂ : ∀ x, |deriv (deriv μ) x| ≤ M)
    (hb₀ : ∀ x, |b x| ≤ M) (hb₁ : ∀ x, |deriv b x| ≤ M) (hb₂ : ∀ x, |deriv (deriv b) x| ≤ M)
    (hnonpos : ∀ x, b x * deriv b x ≤ 0)
    {h T : ℝ≥0} {N : ℕ} (hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ)) :
    ∫ ω, partialSups
      (fun n ↦ (Real.exp (milsteinGrid μ b (deriv b) (uniformTimeGrid h) W Y₀ n ω) -
        Real.exp (Y (uniformTimeGrid h n) ω)) ^ 2) N ∂P ≤
      milsteinExpStrongErrorConst B₀ M T * (h : ℝ) ^ 2 :=
  (milstein_exp_transfer_core hc hY₀_le hY hμ hb hM hμ₀ hμ₁ hμ₂ hb₀ hb₁ hb₂ hNh fun x ↦
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hnonpos x))
      (NNReal.coe_nonneg h)).trans (by norm_num)).2

/-- Uniform $h = T / N$ form of `integral_partialSups_exp_milsteinGrid_sub_sq_le_of_nonpos`. -/
theorem integral_partialSups_exp_milsteinGrid_div_sub_sq_le_of_nonpos {Y₀ : Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {B₀ : ℝ} (hY₀_le : ∀ ω, Y₀ ω ≤ B₀) {μ b : ℝ → ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsBrownianItoProcess hW Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) Y)
    (hμ : ContDiff ℝ 2 μ) (hb : ContDiff ℝ 2 b) {M : ℝ} (hM : 0 ≤ M)
    (hμ₀ : ∀ x, |μ x| ≤ M) (hμ₁ : ∀ x, |deriv μ x| ≤ M) (hμ₂ : ∀ x, |deriv (deriv μ) x| ≤ M)
    (hb₀ : ∀ x, |b x| ≤ M) (hb₁ : ∀ x, |deriv b x| ≤ M) (hb₂ : ∀ x, |deriv (deriv b) x| ≤ M)
    (hnonpos : ∀ x, b x * deriv b x ≤ 0)
    (T : ℝ≥0) {N : ℕ} (hN : 1 ≤ N) :
    let h : ℝ≥0 := T / N
    ∫ ω, partialSups
      (fun n ↦ (Real.exp (milsteinGrid μ b (deriv b) (uniformTimeGrid h) W Y₀ n ω) -
        Real.exp (Y (uniformTimeGrid h n) ω)) ^ 2) N ∂P ≤
      milsteinExpStrongErrorConst B₀ M T * (h : ℝ) ^ 2 := by
  intro h
  have hNh : (N : ℝ) * (h : ℝ) ≤ (T : ℝ) := by
    dsimp [h]; push_cast
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  exact integral_partialSups_exp_milsteinGrid_sub_sq_le_of_nonpos hc hY₀_le hY hμ hb hM hμ₀ hμ₁
    hμ₂ hb₀ hb₁ hb₂ hnonpos hNh

end MilsteinExpTransfer

/-! ### 3. Concrete Non-Vacuity and Sharp Threshold Witnesses -/

section MilsteinExpWitnesses

private lemma const_coeff_zero_error_of_witness
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {μ b : ℝ → ℝ} (hμ_val : ∀ x, μ x = -1) (hb_val : ∀ x, b x = 1)
    (hb'_val : ∀ x, deriv b x = 0)
    (Y : ℝ≥0 → Ω → ℝ)
    (hY : IsBrownianItoProcess hW 0 (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) Y)
    (N : ℕ) :
    let h : ℝ≥0 := (1 : ℝ≥0) / N
    ∫ ω, partialSups
      (fun n ↦ (Real.exp (milsteinGrid μ b (deriv b) (uniformTimeGrid h) W 0 n ω) -
        Real.exp (Y (uniformTimeGrid h n) ω)) ^ 2) N ∂P = 0 := by
  intro h
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := uniformTimeGrid h
  have hμ_eq : (fun s ω ↦ μ (Y s ω)) = fun _ _ ↦ (-1 : ℝ) := funext fun s ↦ funext fun ω ↦
    hμ_val (Y s ω)
  have hb_eq : (fun s ω ↦ b (Y s ω)) = fun _ _ ↦ (1 : ℝ) := funext fun s ↦ funext fun ω ↦
    hb_val (Y s ω)
  have hY_eq : ∀ t : ℝ≥0, Y t =ᵐ[P] fun ω ↦ -(t : ℝ) + W t ω := fun t ↦ by
    have hYd_ae := hY.ae_eq_decomp t
    have h1_ae := (hW.itoIntegral_one_indist hc).ae_eq_eval t
    filter_upwards [hYd_ae, h1_ae] with ω hYd h1
    have hdrift : ∫ s, μ (Y s ω) ∂timeMeasure t = -(t : ℝ) := by
      simp_rw [hμ_val]; rw [timeMeasure_def, ← nnvolume_def, setIntegral_const, smul_eq_mul,
        Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]; ring
    have hdiff : hW.itoIntegral (fun s ω' ↦ b (Y s ω')) t ω = W t ω := by
      rw [hb_eq]; exact h1
    rw [hYd, Pi.zero_apply, zero_add, hdrift, hdiff]
  have hW0 : ∀ᵐ ω ∂P, W 0 ω = 0 := hW.eval_zero_ae_eq_zero
  have hYm_eq : ∀ᵐ ω ∂P, ∀ n : ℕ,
      milsteinGrid μ b (deriv b) τ W 0 n ω = -(τ n : ℝ) + W (τ n) ω :=
    hW0.mono fun ω hω0 n ↦ by
      induction n with
      | zero => simp [τ, uniformTimeGrid_zero, show W 0 ω = 0 from hω0]
      | succ k ih =>
        rw [milsteinGrid_succ, ih, milsteinStep_apply, eulerMaruyamaStep_apply,
          doubleItoIncrement_apply, hb'_val, hμ_val, hb_val]
        have hdt : ((τ (k + 1) : ℝ) - τ k) = (h : ℝ) := coe_uniformTimeGrid_succ_sub h k
        have hτ1 : (τ (k + 1) : ℝ) = (τ k : ℝ) + (h : ℝ) := by linarith
        rw [hτ1]; ring
  have hall_Y : ∀ᵐ ω ∂P, ∀ n ≤ N, Y (τ n) ω = -(τ n : ℝ) + W (τ n) ω := by
    rw [ae_all_iff]; intro n
    by_cases hn : n ≤ N
    · exact (hY_eq (τ n)).mono fun ω hω _ ↦ hω
    · exact .of_forall fun _ hbad ↦ (hn hbad).elim
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hYm_eq, hall_Y] with ω hYm hYa
  dsimp only [Pi.zero_apply]
  refine le_antisymm (partialSups_le _ N _ fun n hn ↦ ?_) ?_
  · rw [hYm n, hYa n hn, sub_self, zero_pow two_ne_zero]
  · refine (sq_nonneg _).trans (le_partialSups_of_le
      (fun n ↦ (Real.exp (milsteinGrid μ b (deriv b) (uniformTimeGrid h) W 0 n ω) -
        Real.exp (Y (uniformTimeGrid h n) ω)) ^ 2) (Nat.zero_le N))

/-- **Exact zero-error constant-coefficient witness**: there exist a nontrivial continuous filtered
Wiener space, a bounded constant-coefficient $C_b^2$ autonomous SDE solution $Y$ satisfying
$b b' \le 0$ and the hypotheses of `integral_partialSups_exp_milsteinGrid_div_sub_sq_le_of_nonpos`,
for which the Milstein approximation and $\exp(Y^{\mathrm{Mil}})$ match $Y$ and $\exp(Y)$
almost surely everywhere on the uniform grid. -/
theorem exists_milsteinGrid_const_coeff_zero_error_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P)
      (μ b : ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0),
      Nontrivial Ω ∧ 0 < T ∧
      (∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) ∧
      IsBrownianItoProcess hW 0 (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) Y ∧
      ContDiff ℝ 2 μ ∧ ContDiff ℝ 2 b ∧
      (∀ x, |μ x| ≤ 1) ∧ (∀ x, |deriv μ x| ≤ 1) ∧ (∀ x, |deriv (deriv μ) x| ≤ 1) ∧
      (∀ x, |b x| ≤ 1) ∧ (∀ x, |deriv b x| ≤ 1) ∧ (∀ x, |deriv (deriv b) x| ≤ 1) ∧
      (∀ x, b x * deriv b x ≤ 0) ∧
      ∀ N : ℕ, 1 ≤ N →
        let h : ℝ≥0 := T / N
        ∫ ω, partialSups
          (fun n ↦ (Real.exp (milsteinGrid μ b (deriv b) (uniformTimeGrid h) W 0 n ω) -
            Real.exp (Y (uniformTimeGrid h n) ω)) ^ 2) N ∂P = 0 := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hW, _, hnt, hcW, _, _⟩ := exists_nontrivial_isBrownianItoProcess
  have hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω := .of_forall hcW
  let μ : ℝ → ℝ := fun _ ↦ -1
  let b : ℝ → ℝ := fun _ ↦ 1
  obtain ⟨Y, hY⟩ := exists_isBrownianItoProcess_of_lipschitz_bdd hW hc stronglyMeasurable_zero
    MemLp.zero (fun _ ↦ by norm_num : ∀ x, |μ x| ≤ 1) (fun _ ↦ by norm_num : ∀ x, |b x| ≤ 1)
    (fun _ _ ↦ by simp [μ] : ∀ x y, |μ x - μ y| ≤ 0 * |x - y|)
    (fun _ _ ↦ by simp [b] : ∀ x y, |b x - b y| ≤ 0 * |x - y|)
  have hderiv_μ : deriv μ = 0 := deriv_const' (-1 : ℝ)
  have hderiv_b : deriv b = 0 := deriv_const' (1 : ℝ)
  have hderiv2_μ : deriv (deriv μ) = 0 := by rw [hderiv_μ]; exact deriv_const' (0 : ℝ)
  have hderiv2_b : deriv (deriv b) = 0 := by rw [hderiv_b]; exact deriv_const' (0 : ℝ)
  refine ⟨Ω, mΩ, P, hP, ℱ, W, hW, μ, b, Y, 1, hnt, zero_lt_one, hc, hY, contDiff_const,
    contDiff_const, fun _ ↦ by norm_num, fun x ↦ by rw [hderiv_μ]; norm_num,
    fun x ↦ by rw [hderiv2_μ]; norm_num, fun _ ↦ by norm_num,
    fun x ↦ by rw [hderiv_b]; norm_num, fun x ↦ by rw [hderiv2_b]; norm_num,
    fun x ↦ by rw [hderiv_b]; norm_num, fun N _ ↦
      const_coeff_zero_error_of_witness hW hc (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun x ↦ by rw [hderiv_b]; rfl) Y hY N⟩

/-- **Sharp quadratic-Gaussian threshold witness**: on unit variance `gaussianReal 0 1`,
`2 * β * 1 < 1` is both necessary and sufficient for exponential integrability: `β = 1/4` is
integrable with exact expectation `√2 * exp(-1/4)`, whereas `β = 1/2` fails integrability. -/
theorem exists_milsteinGrid_exp_moment_sharp_threshold_witness :
    Integrable (fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * (x ^ 2 - 1))) (gaussianReal 0 1) ∧
    ∫ x : ℝ, Real.exp ((1 / 4 : ℝ) * (x ^ 2 - 1)) ∂(gaussianReal 0 1) =
      Real.sqrt 2 * Real.exp (-1 / 4) ∧
    ¬ Integrable (fun x : ℝ ↦ Real.exp ((1 / 2 : ℝ) * (x ^ 2 - 1))) (gaussianReal 0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (integrable_exp_add_mul_sq_sub_gaussianReal_iff 0 (1 / 4) 1).mpr (by norm_num)
  · have h := integral_exp_add_mul_sq_sub_gaussianReal 0 (β := 1 / 4) (h := 1) (by norm_num)
    simp only [zero_mul, zero_add, zero_pow two_ne_zero, zero_div, add_zero, NNReal.coe_one,
      mul_one] at h
    rw [h]
    have hsqrt : (1 - 2 * (1 / 4 : ℝ)) ^ (-1 / 2 : ℝ) = Real.sqrt 2 := by
      rw [show (1 - 2 * (1 / 4 : ℝ)) = (2 : ℝ)⁻¹ by norm_num,
        Real.inv_rpow (by norm_num), show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), inv_inv, ← Real.sqrt_eq_rpow]
    rw [hsqrt, neg_div]
  · simpa using mt (integrable_exp_add_mul_sq_sub_gaussianReal_iff 0 (1 / 2) 1).mp (by norm_num)

end MilsteinExpWitnesses

end ProbabilityTheory

end



