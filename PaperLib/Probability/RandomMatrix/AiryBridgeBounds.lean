module

public import PaperLib.Probability.StochasticAiry.LocalTime
public import PaperLib.Probability.StochasticAiry.ReflectedBridge
public import PaperLib.Probability.StochasticAiry.WhiteNoise

import PaperLib.Probability.StochasticAiry.ChenSelfIntersection
import PaperLib.Probability.StochasticAiry.FormDomain
import PaperLib.Probability.StochasticAiry.LocalTimeBounds
import PaperLib.Probability.StochasticAiry.LocalTimeMeasurability
import PaperLib.Probability.StochasticAiry.ReflectedCoupling
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Short-Time Analytic and Reflected Brownian Bridge Bounds for the Stochastic Airy Variance

Establishes elementary Gaussian/exponential integral inequalities, reflected Brownian bridge
maximal-deviation sub-Gaussian tails and exponential moments, Airy-potential exponential moments,
and self-intersection local-time exponential-moment bounds under standard Lean axioms.

## Main declarations

* `PaperLib.Probability.bridgeMaxDev`: maximal deviation of the reflected Brownian bridge
  `X_t^{x,x}` from its starting point `x` on `[0, t]`.
* `PaperLib.Probability.bridgeMaxDev_tail`: sub-Gaussian tail bound for `bridgeMaxDev`.
* `PaperLib.Probability.lintegral_exp_bridgeMaxDev_le`: exponential moment bound for
  `bridgeMaxDev`.
* `PaperLib.Probability.lintegral_exp_neg_airyPotential_le`: exponential Airy-potential moment
  bound for `reflectedLocalTime`.
* `PaperLib.Probability.lintegral_halfLineL2NormSq_pow_mul_exp_le`: polynomial-exponential
  moment bounds for `halfLineL2NormSq (reflectedLocalTime t x B ω)`.
* `PaperLib.Probability.originBoundaryLocalTime_eq_zero_of_bridgeMaxDev_lt`: vanishing of the
  origin boundary local time when `bridgeMaxDev t x B ω < x`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.Probability

section VarianceAnalyticHelpers

/-- Integrability of `x ↦ exp(-a * x)` on `(0, ∞)` for `a > 0`. -/
theorem integrableOn_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x)) (Set.Ioi (0 : ℝ)) volume := by
  have h := integrableOn_exp_mul_Ioi (a := -a) (by linarith) (0 : ℝ)
  simpa only [neg_mul] using h

/-- Exact evaluation `∫ x in (0, ∞), exp(-a * x) = a⁻¹` for `a > 0`. -/
theorem integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x) = a⁻¹ := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -a⁻¹ * Real.exp (-a * t)) (Real.exp (-a * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -a * t) (-a) x := by
      simpa using (hasDerivAt_id x).const_mul (-a)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (Real.exp (-a * x) * -a) x :=
      (Real.hasDerivAt_exp (-a * x)).comp x h1
    have h3 : -a⁻¹ * (Real.exp (-a * x) * -a) = Real.exp (-a * x) := by field_simp [ha.ne']
    simpa only [h3] using h2.const_mul (-a⁻¹)
  have htend : Tendsto (fun t : ℝ ↦ -a⁻¹ * Real.exp (-a * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -a * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa only [mul_zero] using h2.const_mul (-a⁻¹)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_Ioi_exp_neg_mul ha) htend]
  simp

/-- Lebesgue integral `∫⁻ x in (0, ∞), ofReal (exp(-a * x)) = ofReal a⁻¹` for `a > 0`. -/
theorem lintegral_Ioi_exp_neg_mul_le {a : ℝ} (ha : 0 < a) :
    (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * x))) = ENNReal.ofReal a⁻¹ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_exp_neg_mul ha)
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), integral_Ioi_exp_neg_mul ha]

/-- Gaussian `ℝ≥0∞` integral `∫⁻ x, ofReal (exp(-b * x^2)) = ofReal (√(π / b))` for `b > 0`. -/
theorem lintegral_exp_neg_mul_sq_eq {b : ℝ} (hb : 0 < b) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-b * x ^ 2))) =
      ENNReal.ofReal (Real.sqrt (Real.pi / b)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hb)
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), integral_gaussian b]

/-- Half-line Gaussian `ℝ≥0∞` integral bound for `exp(-b * x^2)`. -/
theorem lintegral_Ioi_exp_neg_mul_sq_le {b : ℝ} (hb : 0 < b) :
    (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-b * x ^ 2))) ≤
      ENNReal.ofReal (Real.sqrt (Real.pi / b)) :=
  (setLIntegral_le_lintegral _ _).trans_eq (lintegral_exp_neg_mul_sq_eq hb)

/-- Double half-line integral bound for `exp(-a * x) * exp(-b * (x - y)^2)`. -/
theorem lintegral_Ioi_Ioi_exp_neg_mul_exp_sub_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-a * x) * Real.exp (-b * (x - y) ^ 2))) ≤
      ENNReal.ofReal (a⁻¹ * Real.sqrt (Real.pi / b)) := by
  have hinner (x : ℝ) :
      (∫⁻ y in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-a * x) * Real.exp (-b * (x - y) ^ 2))) ≤
        ENNReal.ofReal (Real.exp (-a * x)) * ENNReal.ofReal (Real.sqrt (Real.pi / b)) := by
    simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    calc (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-b * (x - y) ^ 2)))
        ≤ ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-b * (x - y) ^ 2)) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-b * u ^ 2)) :=
          lintegral_sub_left_eq_self (μ := volume)
            (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-b * u ^ 2))) x
      _ = ENNReal.ofReal (Real.sqrt (Real.pi / b)) := lintegral_exp_neg_mul_sq_eq hb
  calc (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-a * x) * Real.exp (-b * (x - y) ^ 2)))
      ≤ ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-a * x)) * ENNReal.ofReal (Real.sqrt (Real.pi / b)) :=
        lintegral_mono hinner
    _ = (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * x))) *
          ENNReal.ofReal (Real.sqrt (Real.pi / b)) :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (a⁻¹ * Real.sqrt (Real.pi / b)) := by
        rw [lintegral_Ioi_exp_neg_mul_le ha, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]

/-- Double half-line integral bound for `exp(-a * x^2) * exp(-b * (x - y)^2)`. -/
theorem lintegral_Ioi_Ioi_exp_sq_exp_sub_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-a * x ^ 2) * Real.exp (-b * (x - y) ^ 2))) ≤
      ENNReal.ofReal (Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / b)) := by
  have hinner (x : ℝ) :
      (∫⁻ y in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-a * x ^ 2) * Real.exp (-b * (x - y) ^ 2))) ≤
        ENNReal.ofReal (Real.exp (-a * x ^ 2)) * ENNReal.ofReal (Real.sqrt (Real.pi / b)) := by
    simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    calc (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-b * (x - y) ^ 2)))
        ≤ ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-b * (x - y) ^ 2)) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-b * u ^ 2)) :=
          lintegral_sub_left_eq_self (μ := volume)
            (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-b * u ^ 2))) x
      _ = ENNReal.ofReal (Real.sqrt (Real.pi / b)) := lintegral_exp_neg_mul_sq_eq hb
  calc (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-a * x ^ 2) * Real.exp (-b * (x - y) ^ 2)))
      ≤ ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-a * x ^ 2)) * ENNReal.ofReal (Real.sqrt (Real.pi / b)) :=
        lintegral_mono hinner
    _ = (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * x ^ 2))) *
          ENNReal.ofReal (Real.sqrt (Real.pi / b)) :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.sqrt (Real.pi / a)) * ENNReal.ofReal (Real.sqrt (Real.pi / b)) := by
        gcongr; exact lintegral_Ioi_exp_neg_mul_sq_le ha
    _ = ENNReal.ofReal (Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / b)) :=
        (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm

/-- Elementary inequality `exp x - 1 ≤ x * exp x` for all `x : ℝ`. -/
theorem exp_sub_one_le_mul_exp {x : ℝ} : Real.exp x - 1 ≤ x * Real.exp x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne'] at h2
  linarith

/-- Elementary inequality `|exp u - 1| ≤ |u| * exp |u|` for all `u : ℝ`. -/
theorem abs_exp_sub_one_le (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (by linarith [Real.one_le_exp hu])]
    exact exp_sub_one_le_mul_exp
  · rw [abs_of_neg hu, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr hu.le])]
    have h1 : Real.exp (-u) - 1 ≤ -u * Real.exp (-u) := exp_sub_one_le_mul_exp
    have h2 : 1 - Real.exp u = Real.exp u * (Real.exp (-u) - 1) := by
      rw [mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [neg_sub, h2]
    have hexp_le : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu.le
    calc Real.exp u * (Real.exp (-u) - 1)
        ≤ 1 * (-u * Real.exp (-u)) :=
          mul_le_mul hexp_le h1 (by linarith [Real.one_le_exp (neg_nonneg.mpr hu.le)]) zero_le_one
      _ = -u * Real.exp (-u) := one_mul _

/-- Elementary inequality `|exp(-a) - exp(-b)| ≤ |a - b| * exp(-b + |a - b|)`. -/
theorem abs_exp_neg_sub_exp_neg_le (a b : ℝ) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| * Real.exp (-b + |a - b|) := by
  have hfact : Real.exp (-a) - Real.exp (-b) = Real.exp (-b) * (Real.exp (b - a) - 1) := by
    rw [mul_sub, ← Real.exp_add, mul_one]; congr 2; ring
  rw [hfact, abs_mul, abs_of_pos (Real.exp_pos (-b)), Real.exp_add]
  calc Real.exp (-b) * |Real.exp (b - a) - 1|
      ≤ Real.exp (-b) * (|b - a| * Real.exp |b - a|) :=
        mul_le_mul_of_nonneg_left (abs_exp_sub_one_le (b - a)) (Real.exp_pos _).le
    _ = |a - b| * (Real.exp (-b) * Real.exp |a - b|) := by rw [abs_sub_comm b a]; ring

/-- Second-order exponential remainder bound `exp x - 1 - x ≤ x^2 * exp x` for `x ≥ 0`. -/
theorem exp_sub_one_sub_le_sq_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 - x ≤ x ^ 2 * Real.exp x := by
  let k : ℝ → ℝ := fun t ↦ Real.exp (-t) * (1 + t) + t ^ 2 - 1
  have hk_deriv (t : ℝ) : HasDerivAt k (t * (2 - Real.exp (-t))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      simpa only [Function.comp_def, mul_neg_one] using h
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    convert ((h1.mul h2).add h3).sub_const 1 using 1; ring
  have hk_mono : MonotoneOn k (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hk_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hk_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hk_deriv t).deriv]
    have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht0)
    nlinarith
  have hk0 : k 0 ≤ k x := hk_mono (by simp) hx hx
  have hk0_val : k 0 = 0 := by simp [k]
  rw [hk0_val] at hk0
  have hmul := mul_le_mul_of_nonneg_left hk0 (Real.exp_pos x).le
  simp only [mul_zero, k] at hmul
  have hexp_cancel : Real.exp x * (Real.exp (-x) * (1 + x) + x ^ 2 - 1) =
      (1 + x + x ^ 2 * Real.exp x) - Real.exp x := by
    rw [mul_sub, mul_add, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
      mul_one]; ring
  rw [hexp_cancel] at hmul
  linarith

/-- Linearization remainder bound for `exp U * (exp W - 1) - W` when `0 ≤ W ≤ U`. -/
theorem exp_mul_exp_sub_one_sub_le {U W : ℝ} (hW : 0 ≤ W) (hWU : W ≤ U) :
    0 ≤ Real.exp U * (Real.exp W - 1) - W ∧
      Real.exp U * (Real.exp W - 1) - W ≤ 2 * U * W * Real.exp (2 * U) := by
  have hU : 0 ≤ U := hW.trans hWU
  have h1 : W ≤ Real.exp W - 1 := by linarith [Real.add_one_le_exp W]
  have h2 : 1 ≤ Real.exp U := Real.one_le_exp hU
  refine ⟨by nlinarith, ?_⟩
  have hdecomp : Real.exp U * (Real.exp W - 1) - W =
      (Real.exp U - 1) * (Real.exp W - 1) + (Real.exp W - 1 - W) := by ring
  rw [hdecomp]
  have hA : Real.exp U - 1 ≤ U * Real.exp U := exp_sub_one_le_mul_exp
  have hB : Real.exp W - 1 ≤ W * Real.exp W := exp_sub_one_le_mul_exp
  have hC : Real.exp W - 1 - W ≤ W ^ 2 * Real.exp W := exp_sub_one_sub_le_sq_mul_exp hW
  have hexpW_le : Real.exp W ≤ Real.exp U := Real.exp_le_exp.mpr hWU
  have hexpU_le : Real.exp U ≤ Real.exp (2 * U) := Real.exp_le_exp.mpr (by linarith)
  have hexp2 : Real.exp U * Real.exp W ≤ Real.exp (2 * U) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hterm1 : (Real.exp U - 1) * (Real.exp W - 1) ≤ U * W * Real.exp (2 * U) := by
    calc (Real.exp U - 1) * (Real.exp W - 1)
        ≤ (U * Real.exp U) * (W * Real.exp W) :=
          mul_le_mul hA hB (by linarith) (mul_nonneg hU (Real.exp_pos _).le)
      _ = U * W * (Real.exp U * Real.exp W) := by ring
      _ ≤ U * W * Real.exp (2 * U) := mul_le_mul_of_nonneg_left hexp2 (mul_nonneg hU hW)
  have hterm2 : Real.exp W - 1 - W ≤ U * W * Real.exp (2 * U) := by
    calc Real.exp W - 1 - W
        ≤ W ^ 2 * Real.exp W := hC
      _ = W * W * Real.exp W := by ring
      _ ≤ U * W * Real.exp (2 * U) := by
          have h1' : W * W ≤ U * W := mul_le_mul_of_nonneg_right hWU hW
          exact mul_le_mul h1' (hexpW_le.trans hexpU_le) (Real.exp_pos _).le (mul_nonneg hU hW)
  linarith

/-- Iterated Cauchy–Schwarz inequality in `ℝ≥0∞` with exponents `(4, 4, 2)`. -/
theorem lintegral_cs_twice {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {f g h : α → ℝ≥0∞} (hf : AEMeasurable f ν) (hg : AEMeasurable g ν) (hh : AEMeasurable h ν) :
    (∫⁻ x, f x * g x * h x ∂ν) ≤
      (∫⁻ x, f x ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ) *
      (∫⁻ x, g x ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ) *
      (∫⁻ x, h x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
  have h22 : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν h22 (hf.mul hg) hh
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν h22
    (hf.pow_const (2 : ℝ)) (hg.pow_const (2 : ℝ))
  have hpow4 (u : α → ℝ≥0∞) (x : α) : (u x ^ (2 : ℝ)) ^ (2 : ℝ) = u x ^ (4 : ℝ) := by
    rw [← ENNReal.rpow_mul]; norm_num
  have hmul_pow (x : α) : (f x * g x) ^ (2 : ℝ) = f x ^ (2 : ℝ) * g x ^ (2 : ℝ) :=
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  have hfg2 : (∫⁻ x, (f x * g x) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≤
      (∫⁻ x, f x ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ) * (∫⁻ x, g x ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ) := by
    have h2' : (∫⁻ x, (f x * g x) ^ (2 : ℝ) ∂ν) ≤
        (∫⁻ x, f x ^ (4 : ℝ) ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ (4 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
      simpa only [Pi.mul_apply, hmul_pow, hpow4] using h2
    calc (∫⁻ x, (f x * g x) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
        ≤ ((∫⁻ x, f x ^ (4 : ℝ) ∂ν) ^ (1 / 2 : ℝ) *
            (∫⁻ x, g x ^ (4 : ℝ) ∂ν) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow h2' (by norm_num)
      _ = (∫⁻ x, f x ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ) * (∫⁻ x, g x ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]; norm_num
  calc (∫⁻ x, f x * g x * h x ∂ν)
      ≤ (∫⁻ x, (f x * g x) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) *
          (∫⁻ x, h x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
        simpa only [Pi.mul_apply] using h1
    _ ≤ ((∫⁻ x, f x ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ) * (∫⁻ x, g x ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ)) *
          (∫⁻ x, h x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by gcongr

end VarianceAnalyticHelpers

section VarianceBridgeBounds

/-- Maximal deviation `sup_{s ∈ [0, t]} |X_t^{x,x}(s) - x|` of the reflected Brownian bridge. -/
def bridgeMaxDev {Ω_B : Type*} (t x : ℝ) (B : ℝ≥0 → Ω_B → ℝ) (ω : Ω_B × ℝ) : ℝ :=
  sSup ((fun s : ℝ ↦ |reflectedBrownianBridge t x B s.toNNReal ω - x|) '' Set.Icc (0 : ℝ) t)

/-- Nonnegativity of `bridgeMaxDev t x B ω` for `t ≥ 0`. -/
theorem bridgeMaxDev_nonneg {Ω_B : Type*} {t : ℝ} (ht : 0 ≤ t) (x : ℝ)
    (B : ℝ≥0 → Ω_B → ℝ) (ω : Ω_B × ℝ) : 0 ≤ bridgeMaxDev t x B ω := by
  have hcont : Continuous fun s : ℝ ↦ |reflectedBrownianBridge t x B s.toNNReal ω - x| :=
    continuous_abs.comp (((continuous_reflectedBrownianBridge t x B ω).comp
      continuous_real_toNNReal).sub continuous_const)
  have hbdd : BddAbove ((fun s : ℝ ↦ |reflectedBrownianBridge t x B s.toNNReal ω - x|) ''
      Set.Icc (0 : ℝ) t) := (isCompact_Icc.image hcont).bddAbove
  exact (abs_nonneg _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, ht⟩, rfl⟩)

/-- Pointwise bound `|X_t^{x,x}(s) - x| ≤ bridgeMaxDev t x B ω` for `s ∈ [0, t]`. -/
theorem abs_reflectedBrownianBridge_sub_le_bridgeMaxDev {Ω_B : Type*} {t : ℝ}
    (x : ℝ) (B : ℝ≥0 → Ω_B → ℝ) (ω : Ω_B × ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) t) :
    |reflectedBrownianBridge t x B s.toNNReal ω - x| ≤ bridgeMaxDev t x B ω := by
  have hcont : Continuous fun r : ℝ ↦ |reflectedBrownianBridge t x B r.toNNReal ω - x| :=
    continuous_abs.comp (((continuous_reflectedBrownianBridge t x B ω).comp
      continuous_real_toNNReal).sub continuous_const)
  exact le_csSup (isCompact_Icc.image hcont).bddAbove ⟨s, hs, rfl⟩

private lemma ofReal_bridgeMaxDev_eq_iSup_rat {Ω_B : Type*} {t : ℝ} (ht : 0 < t) (x : ℝ)
    (B : ℝ≥0 → Ω_B → ℝ) (ω : Ω_B × ℝ) :
    ENNReal.ofReal (bridgeMaxDev t x B ω) =
      ⨆ q : ℚ, if (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ t then
        ENNReal.ofReal |reflectedBrownianBridge t x B (q : ℝ).toNNReal ω - x| else 0 := by
  have hcont : Continuous fun r : ℝ ↦ |reflectedBrownianBridge t x B r.toNNReal ω - x| :=
    continuous_abs.comp (((continuous_reflectedBrownianBridge t x B ω).comp
      continuous_real_toNNReal).sub continuous_const)
  have hle_rhs : (⨆ r : ℚ, if (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ t then
      ENNReal.ofReal |reflectedBrownianBridge t x B (r : ℝ).toNNReal ω - x| else 0) ≤
      ENNReal.ofReal (bridgeMaxDev t x B ω) := by
    refine iSup_le fun q ↦ ?_
    split_ifs with hq
    · exact ENNReal.ofReal_le_ofReal (abs_reflectedBrownianBridge_sub_le_bridgeMaxDev x B ω hq)
    · exact bot_le
  refine le_antisymm ?_ hle_rhs
  have hfin : (⨆ r : ℚ, if (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ t then
      ENNReal.ofReal |reflectedBrownianBridge t x B (r : ℝ).toNNReal ω - x| else 0) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_rhs
  have hne : ((fun r : ℝ ↦ |reflectedBrownianBridge t x B r.toNNReal ω - x|) ''
      Set.Icc (0 : ℝ) t).Nonempty := ⟨_, ⟨0, ⟨le_rfl, ht.le⟩, rfl⟩⟩
  obtain ⟨s, hs, hs_eq⟩ := (isCompact_Icc.image hcont).sSup_mem hne
  change ENNReal.ofReal (sSup _) ≤ _
  rw [← hs_eq]
  refine (ENNReal.ofReal_le_iff_le_toReal hfin).mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
  have hlo : max (0 : ℝ) (s - δ / 2) < min t (s + δ / 2) :=
    max_lt (lt_min ht (by linarith [hs.1])) (lt_min (by linarith [hs.2]) (by linarith))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo
  have hq_mem : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ t :=
    ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩
  have hdist : dist (q : ℝ) s < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right (0 : ℝ) (s - δ / 2), min_le_right t (s + δ / 2)]
  have hval := hclose hdist
  rw [Real.dist_eq] at hval
  have hq_le : ENNReal.ofReal |reflectedBrownianBridge t x B (q : ℝ).toNNReal ω - x| ≤
      ⨆ r : ℚ, if (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ t then
        ENNReal.ofReal |reflectedBrownianBridge t x B (r : ℝ).toNNReal ω - x| else 0 := by
    refine le_trans ?_ (le_iSup _ q); rw [ite_eq_left_iff.mpr fun h ↦ absurd hq_mem h]
  have hq_toReal : |reflectedBrownianBridge t x B (q : ℝ).toNNReal ω - x| ≤
      (⨆ r : ℚ, if (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ t then
        ENNReal.ofReal |reflectedBrownianBridge t x B (r : ℝ).toNNReal ω - x| else 0).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp hq_le
  linarith [(abs_sub_lt_iff.mp hval).2]

/-- Borel measurability of `bridgeMaxDev t x B` for `t > 0`. -/
theorem measurable_bridgeMaxDev {Ω_B : Type*} [MeasurableSpace Ω_B]
    {B : ℝ≥0 → Ω_B → ℝ} (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Measurable (bridgeMaxDev t x B) := by
  have heq : bridgeMaxDev t x B = fun ω ↦
      (⨆ q : ℚ, if (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ t then
        ENNReal.ofReal |reflectedBrownianBridge t x B (q : ℝ).toNNReal ω - x| else 0).toReal := by
    ext ω
    rw [← ofReal_bridgeMaxDev_eq_iSup_rat ht x B ω,
      ENNReal.toReal_ofReal (bridgeMaxDev_nonneg ht.le x B ω)]
  rw [heq]
  refine ENNReal.measurable_toReal.comp (Measurable.iSup fun q ↦ ?_)
  by_cases hq : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ t
  · simp only [hq, and_self, ↓reduceIte]
    exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((measurable_reflectedBrownianBridge hB_meas t x (q : ℝ).toNNReal).sub measurable_const))
  · simp only [hq, ↓reduceIte]; exact measurable_const

/-- Joint Borel measurability of `(x, ω) ↦ bridgeMaxDev t x B ω` for `t > 0`. -/
theorem measurable_bridgeMaxDev_joint {Ω_B : Type*} [MeasurableSpace Ω_B]
    {B : ℝ≥0 → Ω_B → ℝ} (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) {t : ℝ} (ht : 0 < t) :
    Measurable (fun r : ℝ × (Ω_B × ℝ) ↦ bridgeMaxDev t r.1 B r.2) := by
  have heq : (fun r : ℝ × (Ω_B × ℝ) ↦ bridgeMaxDev t r.1 B r.2) = fun r ↦
      (⨆ q : ℚ, if (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ t then
        ENNReal.ofReal |reflectedBrownianBridge t r.1 B (q : ℝ).toNNReal r.2 - r.1|
      else 0).toReal := by
    ext ⟨x, ω⟩
    rw [← ofReal_bridgeMaxDev_eq_iSup_rat ht x B ω,
      ENNReal.toReal_ofReal (bridgeMaxDev_nonneg ht.le x B ω)]
  rw [heq]
  refine ENNReal.measurable_toReal.comp (Measurable.iSup fun q ↦ ?_)
  by_cases hq : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ t
  · simp only [hq, and_self, ↓reduceIte]
    exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      (((measurable_uncurry_reflectedBrownianBridge hB_meas).comp
        (measurable_const.prodMk (measurable_fst.prodMk
          (measurable_const.prodMk measurable_snd)))).sub measurable_fst))
  · simp only [hq, ↓reduceIte]; exact measurable_const

private lemma brownian_sup_pos_tail_one {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hBm : ∀ s : ℝ≥0, Measurable (B s)) (hBc : ∀ ω, Continuous (B · ω)) {a : ℝ} (ha : 0 < a) :
    P_B {ω | ∃ s ≤ (1 : ℝ≥0), a < B s ω} ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) := by
  have _ : IsProbabilityMeasure P_B := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hfilt := hB.toIsPreBrownianReal.isFilteredPreBrownianReal_natural
    (fun t ↦ (hBm t).stronglyMeasurable)
  have hrc : ∀ᵐ ω ∂P_B, ∀ t < (1 : ℝ≥0),
      ContinuousWithinAt (fun u ↦ exponentialMartingale a B u ω) (Set.Ioi t) t :=
    Eventually.of_forall fun ω _ _ ↦ by
      simp_rw [exponentialMartingale_def]
      exact ((((hBc ω).const_mul a).sub
        ((NNReal.continuous_coe.const_mul _).div_const 2)).rexp).continuousWithinAt
  let ε : ℝ≥0 := (Real.exp (a ^ 2 / 2)).toNNReal
  have hε_coe : (ε : ℝ) = Real.exp (a ^ 2 / 2) := Real.coe_toNNReal _ (Real.exp_pos _).le
  have hdoob :=
    Submartingale.mul_measure_exists_le_lt_le
      (hfilt.martingale_exponentialMartingale a).submartingale
      (fun t ω ↦ (exponentialMartingale_pos a B t ω).le) hrc ε
  rw [hB.toIsPreBrownianReal.integral_exponentialMartingale a 1, ENNReal.ofReal_one] at hdoob
  have hsub_ev : {ω | ∃ s ≤ (1 : ℝ≥0), a < B s ω} ⊆
      {ω | ∃ s ≤ (1 : ℝ≥0), (ε : ℝ) < exponentialMartingale a B s ω} := by
    rintro ω ⟨s, hs1, has⟩; refine ⟨s, hs1, ?_⟩; rw [hε_coe, exponentialMartingale_def]
    exact Real.exp_lt_exp.mpr (by
      have hs1' : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
      nlinarith [sq_nonneg a])
  have hle : (ε : ℝ≥0∞) * P_B {ω | ∃ s ≤ (1 : ℝ≥0), a < B s ω} ≤ 1 :=
    (by gcongr : (ε : ℝ≥0∞) * P_B _ ≤ _).trans hdoob
  have hε_ne0 : (ε : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (Subtype.coe_ne_coe.mp (hε_coe.trans_ne (Real.exp_pos _).ne'))
  calc P_B {ω | ∃ s ≤ (1 : ℝ≥0), a < B s ω}
      ≤ 1 / (ε : ℝ≥0∞) := (ENNReal.le_div_iff_mul_le (Or.inl hε_ne0)
        (Or.inl ENNReal.coe_ne_top)).mpr (by rwa [mul_comm])
    _ = ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) := by
        rw [one_div, ← ENNReal.ofReal_coe_nnreal, hε_coe,
          ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]

private lemma brownian_sup_abs_tail {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hBm : ∀ s : ℝ≥0, Measurable (B s)) (hBc : ∀ ω, Continuous (B · ω))
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    P_B {ω | ∃ s ≤ t.toNNReal, a < |B s ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / (2 * t)))) := by
  let c : ℝ≥0 := t.toNNReal
  have hc_pos : 0 < c := Real.toNNReal_pos.mpr ht
  have hc_coe : (c : ℝ) = t := Real.coe_toNNReal t ht.le
  let B' : ℝ≥0 → Ω_B → ℝ := fun r ω ↦ (Real.sqrt (c : ℝ))⁻¹ * B (c * r) ω
  have hB' : IsBrownianReal B' P_B := hB.smul hc_pos.ne'
  have hB'm : ∀ r : ℝ≥0, Measurable (B' r) := fun r ↦ measurable_const.mul (hBm (c * r))
  have hB'c : ∀ ω, Continuous (B' · ω) := fun ω ↦
    continuous_const.mul ((hBc ω).comp (continuous_const.mul continuous_id))
  have hnegB' : IsBrownianReal (fun r ω ↦ -B' r ω) P_B := hB'.neg
  have hnegB'm : ∀ r : ℝ≥0, Measurable (fun ω ↦ -B' r ω) := fun r ↦ (hB'm r).neg
  have hnegB'c : ∀ ω, Continuous (fun r ↦ -B' r ω) := fun ω ↦ (hB'c ω).neg
  let a' : ℝ := a / Real.sqrt t
  have ha' : 0 < a' := div_pos ha (Real.sqrt_pos.mpr ht)
  have hsub : {ω | ∃ s ≤ c, a < |B s ω|} ⊆
      {ω | ∃ r ≤ (1 : ℝ≥0), a' < B' r ω} ∪ {ω | ∃ r ≤ (1 : ℝ≥0), a' < -B' r ω} := by
    rintro ω ⟨s, hsc, hs⟩
    let r : ℝ≥0 := s / c
    have hr1 : r ≤ 1 := div_le_one_of_le₀ hsc bot_le
    have hcr : c * r = s := mul_div_cancel₀ s hc_pos.ne'
    have hsq : Real.sqrt (c : ℝ) = Real.sqrt t := by rw [hc_coe]
    have hlt' : a' < |B' r ω| := by
      simp only [B', hcr, hsq, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht)), a',
        div_eq_inv_mul]
      exact mul_lt_mul_of_pos_left hs (inv_pos.mpr (Real.sqrt_pos.mpr ht))
    rcases lt_abs.mp hlt' with hpos | hneg
    · exact Or.inl ⟨r, hr1, hpos⟩
    · exact Or.inr ⟨r, hr1, hneg⟩
  have hexp_eq : -(a' ^ 2 / 2) = -(a ^ 2 / (2 * t)) := by
    simp only [a', div_pow, Real.sq_sqrt ht.le]; ring
  calc P_B {ω | ∃ s ≤ c, a < |B s ω|}
      ≤ P_B ({ω | ∃ r ≤ (1 : ℝ≥0), a' < B' r ω} ∪ {ω | ∃ r ≤ (1 : ℝ≥0), a' < -B' r ω}) :=
        measure_mono hsub
    _ ≤ P_B {ω | ∃ r ≤ (1 : ℝ≥0), a' < B' r ω} + P_B {ω | ∃ r ≤ (1 : ℝ≥0), a' < -B' r ω} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(a' ^ 2 / 2))) + ENNReal.ofReal (Real.exp (-(a' ^ 2 / 2))) :=
        add_le_add (brownian_sup_pos_tail_one hB' hB'm hB'c ha')
          (brownian_sup_pos_tail_one hnegB' hnegB'm hnegB'c ha')
    _ = ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / (2 * t)))) := by
        rw [hexp_eq, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1; ring

/-- Sub-Gaussian tail bound for `bridgeMaxDev t x B` under `reflectedBridgeMeasure P_B`. -/
theorem bridgeMaxDev_tail {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hBm : ∀ s : ℝ≥0, Measurable (B s)) (hBc : ∀ ω, Continuous (B · ω))
    {t x r : ℝ} (ht : 0 < t) (hx : 0 < x) (hr : 0 < r) :
    reflectedBridgeMeasure P_B {ω | r < bridgeMaxDev t x B ω} ≤
      ENNReal.ofReal (4 * Real.exp (-(r ^ 2 / (8 * t)))) := by
  let S : Set (ℝ≥0 → ℝ) :=
    ⋃ q : {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ t}, {f | r < |f (q : ℝ).toNNReal - x|}
  have hS_meas : MeasurableSet S :=
    MeasurableSet.iUnion fun q ↦ measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((measurable_pi_apply (q : ℝ).toNNReal).sub measurable_const))
  have hev_eq : {ω | r < bridgeMaxDev t x B ω} =
      (fun ω s ↦ reflectedBrownianBridge t x B s ω) ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, Set.mem_iUnion, Subtype.exists]
    constructor
    · intro hlt
      have hlt' : ENNReal.ofReal r < ENNReal.ofReal (bridgeMaxDev t x B ω) :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_trans hr hlt)).mpr hlt
      rw [ofReal_bridgeMaxDev_eq_iSup_rat ht x B ω, lt_iSup_iff] at hlt'
      obtain ⟨q, hq⟩ := hlt'
      by_cases hqm : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ t
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hqm h] at hq
        exact ⟨q, hqm, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp hq⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqm] at hq
        exact absurd hq (not_lt.mpr bot_le)
    · rintro ⟨q, hqm, hq⟩
      exact hq.trans_le (abs_reflectedBrownianBridge_sub_le_bridgeMaxDev x B ω hqm)
  have hrn := lintegral_reflectedBrownianBridge_le_two_mul hB hBm ht hx
    (F := S.indicator fun _ ↦ (1 : ℝ≥0∞)) (measurable_const.indicator hS_meas)
  have hlhs : (∫⁻ ω, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (fun s ↦ reflectedBrownianBridge t x B s ω)
      ∂reflectedBridgeMeasure P_B) = reflectedBridgeMeasure P_B {ω | r < bridgeMaxDev t x B ω} := by
    rw [hev_eq]
    have hind : (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (fun s ↦ reflectedBrownianBridge t x B s ω)) =
        ((fun ω s ↦ reflectedBrownianBridge t x B s ω) ⁻¹' S).indicator (1 : Ω_B × ℝ → ℝ≥0∞) := by
      ext ω; by_cases h : (fun s ↦ reflectedBrownianBridge t x B s ω) ∈ S <;> simp [h]
    rw [hind, lintegral_indicator_one
      (hS_meas.preimage (measurable_path_reflectedBrownianBridge hBm t x))]
  have hrhs_sub : {ω_B | (fun s ↦ |x + brownianBridge t.toNNReal B s ω_B|) ∈ S} ⊆
      {ω_B | ∃ s ≤ t.toNNReal, r / 2 < |B s ω_B|} := by
    rintro ω_B hmem
    simp only [Set.mem_ofPred_eq, S, Set.mem_iUnion, Subtype.exists] at hmem
    obtain ⟨q, ⟨hq0, hqt⟩, hq⟩ := hmem
    let s : ℝ≥0 := (q : ℝ).toNNReal
    have hs_le : s ≤ t.toNNReal := Real.toNNReal_le_toNNReal hqt
    have habs_le : |(|x + brownianBridge t.toNNReal B s ω_B|) - x| ≤
        |brownianBridge t.toNNReal B s ω_B| := by
      simpa only [abs_of_pos hx, add_sub_cancel_left] using
        abs_abs_sub_abs_le (x + brownianBridge t.toNNReal B s ω_B) x
    have hbr_gt : r < |brownianBridge t.toNNReal B s ω_B| := hq.trans_le habs_le
    rw [brownianBridge_of_le (Real.toNNReal_pos.mpr ht) hs_le] at hbr_gt
    have hfrac_le : |(s : ℝ) / (t.toNNReal : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg s.coe_nonneg t.toNNReal.coe_nonneg)]
      exact (div_le_one (by simpa [Real.coe_toNNReal t ht.le] using ht)).mpr
        (by exact_mod_cast hs_le)
    have htri : |B s ω_B - (s : ℝ) / (t.toNNReal : ℝ) * B t.toNNReal ω_B| ≤
        |B s ω_B| + |B t.toNNReal ω_B| := by
      calc |B s ω_B - (s : ℝ) / (t.toNNReal : ℝ) * B t.toNNReal ω_B|
          ≤ |B s ω_B| + |(s : ℝ) / (t.toNNReal : ℝ) * B t.toNNReal ω_B| := abs_sub _ _
        _ = |B s ω_B| + |(s : ℝ) / (t.toNNReal : ℝ)| * |B t.toNNReal ω_B| := by rw [abs_mul]
        _ ≤ |B s ω_B| + 1 * |B t.toNNReal ω_B| := by gcongr
        _ = |B s ω_B| + |B t.toNNReal ω_B| := by rw [one_mul]
    by_cases h1 : r / 2 < |B s ω_B|
    · exact ⟨s, hs_le, h1⟩
    · exact ⟨t.toNNReal, le_rfl, by linarith⟩
  have hrhs_le : (∫⁻ ω_B, S.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (fun s ↦ |x + brownianBridge t.toNNReal B s ω_B|) ∂P_B) ≤
      P_B {ω_B | ∃ s ≤ t.toNNReal, r / 2 < |B s ω_B|} := by
    have hle_ind : ∀ ω_B, S.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (fun s ↦ |x + brownianBridge t.toNNReal B s ω_B|) ≤
        {ω_B | ∃ s ≤ t.toNNReal, r / 2 < |B s ω_B|}.indicator (1 : Ω_B → ℝ≥0∞) ω_B := fun ω_B ↦ by
      by_cases h : (fun s ↦ |x + brownianBridge t.toNNReal B s ω_B|) ∈ S
      · simp [h, hrhs_sub h]
      · simp [h]
    exact (lintegral_mono hle_ind).trans (lintegral_indicator_one_le _)
  calc reflectedBridgeMeasure P_B {ω | r < bridgeMaxDev t x B ω}
      ≤ 2 * P_B {ω_B | ∃ s ≤ t.toNNReal, r / 2 < |B s ω_B|} := by
        rw [← hlhs]; exact hrn.trans (mul_le_mul_right hrhs_le 2)
    _ ≤ 2 * ENNReal.ofReal (2 * Real.exp (-((r / 2) ^ 2 / (2 * t)))) := by
        gcongr; exact brownian_sup_abs_tail hB hBm hBc ht (half_pos hr)
    _ = ENNReal.ofReal (4 * Real.exp (-(r ^ 2 / (8 * t)))) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring_nf

/-- Exponential moment bound for `bridgeMaxDev t x B` under `reflectedBridgeMeasure P_B`. -/
theorem lintegral_exp_bridgeMaxDev_le {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hBm : ∀ s : ℝ≥0, Measurable (B s)) (hBc : ∀ ω, Continuous (B · ω))
    {α t x : ℝ} (hα : 0 < α) (ht : 0 < t) (hx : 0 < x) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (α * bridgeMaxDev t x B ω)) ∂reflectedBridgeMeasure P_B) ≤
      ENNReal.ofReal (1 + 4 * α * Real.sqrt (8 * Real.pi * t) * Real.exp (2 * α ^ 2 * t)) := by
  have _ : IsProbabilityMeasure P_B := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let μ := reflectedBridgeMeasure P_B
  let M := bridgeMaxDev t x B
  have hM_nn : ∀ ω, 0 ≤ M ω := bridgeMaxDev_nonneg ht.le x B
  have hM_meas : Measurable M := measurable_bridgeMaxDev hBm ht x
  have hcont_f : Continuous fun r : ℝ ↦ α * Real.exp (α * r) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hpt (ω : Ω_B × ℝ) : ENNReal.ofReal (Real.exp (α * M ω)) =
      1 + ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (α * Real.exp (α * r)) * Set.indicator {u : ℝ | u < M ω} (fun _ ↦ 1) r := by
    have hftc : Real.exp (α * M ω) - 1 = ∫ r in (0 : ℝ)..(M ω), α * Real.exp (α * r) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r : ℝ ↦ Real.exp (α * r)) (f' := fun r : ℝ ↦ α * Real.exp (α * r))
        (a := 0) (b := M ω)
        (fun r _ ↦ by
          have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (α * s)) (Real.exp (α * r) * α) r :=
            (Real.hasDerivAt_exp (α * r)).comp r (by simpa using (hasDerivAt_id r).const_mul α)
          simpa only [mul_comm] using hd)
        (hcont_f.intervalIntegrable _ _)
      simpa only [mul_zero, Real.exp_zero] using h.symm
    have heq_Ioo : ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (α * Real.exp (α * r)) * Set.indicator {u : ℝ | u < M ω} (fun _ ↦ 1) r =
        ∫⁻ r in Set.Ioc (0 : ℝ) (M ω), ENNReal.ofReal (α * Real.exp (α * r)) := by
      have h1 : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
          ENNReal.ofReal (α * Real.exp (α * r)) * Set.indicator {u : ℝ | u < M ω} (fun _ ↦ 1) r =
          (Set.Iio (M ω)).indicator (fun r ↦ ENNReal.ofReal (α * Real.exp (α * r))) r :=
        Eventually.of_forall fun r ↦ by by_cases hr : r < M ω <;> simp [hr]
      rw [lintegral_congr_ae h1, lintegral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio,
        show Set.Iio (M ω) ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) (M ω) by ext r; simp [and_comm],
        Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hint_Ioc : IntegrableOn (fun r : ℝ ↦ α * Real.exp (α * r)) (Set.Ioc (0 : ℝ) (M ω))
        volume := hcont_f.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [heq_Ioo, ← ofReal_integral_eq_lintegral_ofReal hint_Ioc
      (Eventually.of_forall fun _ ↦ mul_nonneg hα.le (Real.exp_pos _).le),
      ← intervalIntegral.integral_of_le (hM_nn ω), ← hftc,
      show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num,
      ← ENNReal.ofReal_add zero_le_one (by linarith [Real.one_le_exp (mul_nonneg hα.le (hM_nn ω))])]
    congr 1; ring
  have hton : (∫⁻ ω, (∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (α * Real.exp (α * r)) *
          Set.indicator {u : ℝ | u < M ω} (fun _ ↦ 1) r) ∂μ) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (α * Real.exp (α * r)) * μ {ω | r < M ω} := by
    let F : (Ω_B × ℝ) → ℝ → ℝ≥0∞ := fun ω r ↦
      ENNReal.ofReal (α * Real.exp (α * r)) *
        ({q : (Ω_B × ℝ) × ℝ | q.2 < M q.1}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, r))
    have hjm : Measurable (Function.uncurry F) :=
      (ENNReal.measurable_ofReal.comp (measurable_const.mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_snd)))).mul
        (measurable_const.indicator (measurableSet_lt measurable_snd (hM_meas.comp measurable_fst)))
    have hswap := lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Set.Ioi (0 : ℝ)))
      hjm.aemeasurable
    refine (lintegral_congr fun ω ↦ lintegral_congr fun r ↦ ?_).trans
      (hswap.trans (lintegral_congr fun r ↦ ?_))
    · dsimp only [F]; by_cases hr : r < M ω <;> simp [hr]
    · dsimp only [F]
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      have hset : (fun ω ↦ {q : (Ω_B × ℝ) × ℝ | q.2 < M q.1}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (ω, r)) = {ω | r < M ω}.indicator (1 : Ω_B × ℝ → ℝ≥0∞) := by
        ext ω; by_cases hr : r < M ω <;> simp [hr]
      rw [hset, lintegral_indicator_one (measurableSet_lt measurable_const hM_meas)]
  have htail_int : (∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (α * Real.exp (α * r)) * μ {ω | r < M ω}) ≤
      ENNReal.ofReal (4 * α * Real.sqrt (8 * Real.pi * t) * Real.exp (2 * α ^ 2 * t)) := by
    calc (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (α * Real.exp (α * r)) * μ {ω | r < M ω})
        ≤ ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (α * Real.exp (α * r)) *
            ENNReal.ofReal (4 * Real.exp (-(r ^ 2 / (8 * t)))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
          gcongr; exact bridgeMaxDev_tail hB hBm hBc ht hx hr
      _ ≤ ∫⁻ r : ℝ, ENNReal.ofReal (4 * α * Real.exp (2 * α ^ 2 * t)) *
            ENNReal.ofReal (Real.exp (-(1 / (8 * t)) * (r - 4 * α * t) ^ 2)) := by
          refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun r ↦ ?_)
          rw [← ENNReal.ofReal_mul (mul_nonneg hα.le (Real.exp_pos _).le),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          have hexp : α * r + -(r ^ 2 / (8 * t)) =
              2 * α ^ 2 * t + -(1 / (8 * t)) * (r - 4 * α * t) ^ 2 := by
            field_simp [ht.ne']; ring
          calc α * Real.exp (α * r) * (4 * Real.exp (-(r ^ 2 / (8 * t))))
              = 4 * α * (Real.exp (α * r) * Real.exp (-(r ^ 2 / (8 * t)))) := by ring
            _ = 4 * α * Real.exp (α * r + -(r ^ 2 / (8 * t))) := by rw [← Real.exp_add]
            _ = 4 * α * Real.exp (2 * α ^ 2 * t + -(1 / (8 * t)) * (r - 4 * α * t) ^ 2) := by
                rw [hexp]
            _ = 4 * α * Real.exp (2 * α ^ 2 * t) *
                  Real.exp (-(1 / (8 * t)) * (r - 4 * α * t) ^ 2) := by rw [Real.exp_add]; ring
      _ = ENNReal.ofReal (4 * α * Real.exp (2 * α ^ 2 * t)) *
            ENNReal.ofReal (Real.sqrt (Real.pi / (1 / (8 * t)))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          have htr := lintegral_sub_right_eq_self (μ := volume)
            (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-(1 / (8 * t)) * u ^ 2))) (4 * α * t)
          exact htr.trans (lintegral_exp_neg_mul_sq_eq (by positivity))
      _ = ENNReal.ofReal (4 * α * Real.sqrt (8 * Real.pi * t) * Real.exp (2 * α ^ 2 * t)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show Real.pi / (1 / (8 * t)) = 8 * Real.pi * t by field_simp [ht.ne']]
          ring
  calc (∫⁻ ω, ENNReal.ofReal (Real.exp (α * M ω)) ∂μ)
      = (∫⁻ _ : Ω_B × ℝ, (1 : ℝ≥0∞) ∂μ) +
          ∫⁻ ω, (∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (α * Real.exp (α * r)) *
              Set.indicator {u : ℝ | u < M ω} (fun _ ↦ 1) r) ∂μ := by
        simp_rw [hpt]
        exact lintegral_add_left measurable_const _
    _ = 1 + ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (α * Real.exp (α * r)) * μ {ω | r < M ω} := by
        rw [lintegral_const, measure_univ, mul_one, hton]
    _ ≤ ENNReal.ofReal 1 +
          ENNReal.ofReal (4 * α * Real.sqrt (8 * Real.pi * t) * Real.exp (2 * α ^ 2 * t)) := by
        rw [ENNReal.ofReal_one]; gcongr
    _ = ENNReal.ofReal (1 + 4 * α * Real.sqrt (8 * Real.pi * t) * Real.exp (2 * α ^ 2 * t)) :=
        (ENNReal.ofReal_add zero_le_one (by positivity)).symm

/-- Fourth-moment bound `O(t^2)` for `bridgeMaxDev t x B`. -/
theorem lintegral_bridgeMaxDev_pow4_le {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hBm : ∀ s : ℝ≥0, Measurable (B s)) (hBc : ∀ ω, Continuous (B · ω))
    {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    (∫⁻ ω, ENNReal.ofReal (bridgeMaxDev t x B ω ^ 4) ∂reflectedBridgeMeasure P_B) ≤
      ENNReal.ofReal (24 * (1 + 4 * Real.sqrt (8 * Real.pi) * Real.exp 2) * t ^ 2) := by
  have h1 : ∀ ω, bridgeMaxDev t x B ω ^ 4 ≤
      24 * t ^ 2 * Real.exp ((Real.sqrt t)⁻¹ * bridgeMaxDev t x B ω) := fun ω ↦ by
    let u : ℝ := (Real.sqrt t)⁻¹ * bridgeMaxDev t x B ω
    have hu : 0 ≤ u := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (bridgeMaxDev_nonneg ht.le x B ω)
    have hpow : u ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp u :=
      Real.pow_div_factorial_le_exp u hu 4
    have hfact : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfact] at hpow
    have hM : bridgeMaxDev t x B ω ^ 4 = t ^ 2 * u ^ 4 := by
      simp only [u, mul_pow, inv_pow]
      have hsq : Real.sqrt t ^ 4 = t ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt ht.le]
      rw [hsq]; field_simp [ht.ne']
    rw [hM]; nlinarith
  calc (∫⁻ ω, ENNReal.ofReal (bridgeMaxDev t x B ω ^ 4) ∂reflectedBridgeMeasure P_B)
      ≤ ∫⁻ ω, ENNReal.ofReal (24 * t ^ 2) *
          ENNReal.ofReal (Real.exp ((Real.sqrt t)⁻¹ * bridgeMaxDev t x B ω))
          ∂reflectedBridgeMeasure P_B :=
        lintegral_mono fun ω ↦ by
          rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (h1 ω)
    _ = ENNReal.ofReal (24 * t ^ 2) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp ((Real.sqrt t)⁻¹ * bridgeMaxDev t x B ω))
          ∂reflectedBridgeMeasure P_B := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (24 * t ^ 2) *
          ENNReal.ofReal (1 + 4 * (Real.sqrt t)⁻¹ * Real.sqrt (8 * Real.pi * t) *
            Real.exp (2 * ((Real.sqrt t)⁻¹) ^ 2 * t)) := by
        gcongr
        exact lintegral_exp_bridgeMaxDev_le hB hBm hBc (inv_pos.mpr (Real.sqrt_pos.mpr ht)) ht hx
    _ = ENNReal.ofReal (24 * (1 + 4 * Real.sqrt (8 * Real.pi) * Real.exp 2) * t ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hsq1 : Real.sqrt (8 * Real.pi * t) = Real.sqrt (8 * Real.pi) * Real.sqrt t :=
          Real.sqrt_mul (by positivity) t
        have hsq2 : ((Real.sqrt t)⁻¹) ^ 2 * t = 1 := by
          rw [inv_pow, Real.sq_sqrt ht.le]; exact inv_mul_cancel₀ ht.ne'
        rw [hsq1, show 2 * (Real.sqrt t)⁻¹ ^ 2 * t = 2 * ((Real.sqrt t)⁻¹ ^ 2 * t) by ring, hsq2]
        field_simp [(Real.sqrt_pos.mpr ht).ne']

/-- Exponential Airy-potential moment bound for `reflectedLocalTime t x B`. -/
theorem lintegral_exp_neg_airyPotential_le {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hBm : ∀ s : ℝ≥0, Measurable (B s)) (hBc : ∀ ω, Continuous (B · ω))
    {α t x : ℝ} (hα : 0 < α) (ht : 0 < t) (ht1 : t ≤ 1) (hx : 0 < x) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-α * halfLineInner (reflectedLocalTime t x B ω) airyPotential))
        ∂reflectedBridgeMeasure P_B) ≤
      ENNReal.ofReal ((1 + 4 * α * Real.sqrt (8 * Real.pi) * Real.exp (2 * α ^ 2)) *
        Real.exp (-α * t * x)) := by
  have hae := ae_halfLineInner_reflectedLocalTime_airyPotential hB hBm ht hx
  have hle_ae : (fun ω ↦ ENNReal.ofReal (Real.exp
      (-α * halfLineInner (reflectedLocalTime t x B ω) airyPotential)))
      ≤ᵐ[reflectedBridgeMeasure P_B]
      fun ω ↦ ENNReal.ofReal (Real.exp (-α * t * x)) *
        ENNReal.ofReal (Real.exp (α * t * bridgeMaxDev t x B ω)) := by
    filter_upwards [hae] with ω hω
    rw [hω, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hint_ge : t * (x - bridgeMaxDev t x B ω) ≤
        ∫ s in Set.Icc (0 : ℝ) t, reflectedBrownianBridge t x B s.toNNReal ω := by
      have hcont : Continuous fun s : ℝ ↦ reflectedBrownianBridge t x B s.toNNReal ω :=
        (continuous_reflectedBrownianBridge t x B ω).comp continuous_real_toNNReal
      have h1 : ∫ _ in Set.Icc (0 : ℝ) t, (x - bridgeMaxDev t x B ω) ≤
          ∫ s in Set.Icc (0 : ℝ) t, reflectedBrownianBridge t x B s.toNNReal ω := by
        refine setIntegral_mono_on
          (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
          hcont.integrableOn_Icc measurableSet_Icc fun s hs ↦ ?_
        have hdev := abs_reflectedBrownianBridge_sub_le_bridgeMaxDev x B ω hs
        linarith [(abs_le.mp hdev).1]
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal ht.le, smul_eq_mul] at h1
      exact h1
    nlinarith
  calc (∫⁻ ω, ENNReal.ofReal
          (Real.exp (-α * halfLineInner (reflectedLocalTime t x B ω) airyPotential))
          ∂reflectedBridgeMeasure P_B)
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-α * t * x)) *
          ENNReal.ofReal (Real.exp (α * t * bridgeMaxDev t x B ω))
          ∂reflectedBridgeMeasure P_B := lintegral_mono_ae hle_ae
    _ = ENNReal.ofReal (Real.exp (-α * t * x)) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (α * t * bridgeMaxDev t x B ω))
          ∂reflectedBridgeMeasure P_B := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (-α * t * x)) *
          ENNReal.ofReal (1 + 4 * (α * t) * Real.sqrt (8 * Real.pi * t) *
            Real.exp (2 * (α * t) ^ 2 * t)) := by
        gcongr; exact lintegral_exp_bridgeMaxDev_le hB hBm hBc (mul_pos hα ht) ht hx
    _ ≤ ENNReal.ofReal ((1 + 4 * α * Real.sqrt (8 * Real.pi) * Real.exp (2 * α ^ 2)) *
          Real.exp (-α * t * x)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp (-α * t * x))]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        have hsq : Real.sqrt (8 * Real.pi * t) ≤ Real.sqrt (8 * Real.pi) :=
          Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
        have ht3 : t ^ 3 ≤ 1 := by nlinarith [sq_nonneg t]
        have hexp : Real.exp (2 * (α * t) ^ 2 * t) ≤ Real.exp (2 * α ^ 2) :=
          Real.exp_le_exp.mpr (by
            rw [show 2 * (α * t) ^ 2 * t = 2 * α ^ 2 * t ^ 3 by ring]
            nlinarith [sq_nonneg α])
        have hat : α * t ≤ α := by nlinarith
        have h4 : 4 * (α * t) * Real.sqrt (8 * Real.pi * t) * Real.exp (2 * (α * t) ^ 2 * t) ≤
            4 * α * Real.sqrt (8 * Real.pi) * Real.exp (2 * α ^ 2) := by
          gcongr
        linarith

/-- Polynomial-exponential moment bound for `halfLineL2NormSq (reflectedLocalTime t x B)`. -/
theorem lintegral_halfLineL2NormSq_pow_mul_exp_le {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hBm : ∀ s : ℝ≥0, Measurable (B s)) (lam : ℝ) (hlam : 0 ≤ lam) (k : ℕ) :
    ∃ C > 0, ∀ {t x : ℝ}, 0 < t → t ≤ 1 → 0 < x →
      (∫⁻ ω, ENNReal.ofReal (halfLineL2NormSq (reflectedLocalTime t x B ω) ^ k *
            Real.exp (lam * halfLineL2NormSq (reflectedLocalTime t x B ω)))
          ∂reflectedBridgeMeasure P_B) ≤
        ENNReal.ofReal (C * t ^ ((3 * (k : ℝ)) / 2)) := by
  obtain ⟨c, hc, hint_sq⟩ := integrable_exp_sq_unitBrownianSelfInter hB hBm
  let a : ℝ := lam * 8 + 1
  have ha : 0 < a := by positivity
  let M : ℝ := (Nat.factorial k : ℝ) * Real.exp ((a + 1) ^ 2 / (4 * c))
  have hM_pos : 0 < M := by positivity
  have hdom (u : ℝ) (hu : 0 ≤ u) : u ^ k * Real.exp (a * u) ≤ M * Real.exp (c * u ^ 2) := by
    have hpow : u ^ k / (Nat.factorial k : ℝ) ≤ Real.exp u :=
      Real.pow_div_factorial_le_exp u hu k
    have hpow' : u ^ k ≤ (Nat.factorial k : ℝ) * Real.exp u := by
      have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have := (div_le_iff₀ hfac_pos).mp hpow
      linarith
    have hquad : (a + 1) * u ≤ (a + 1) ^ 2 / (4 * c) + c * u ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt c * u - (a + 1) / (2 * Real.sqrt c)) ^ 2 := sq_nonneg _
      have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
      have hsc2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
      have hexp : (Real.sqrt c * u - (a + 1) / (2 * Real.sqrt c)) ^ 2 =
          c * u ^ 2 - (a + 1) * u + (a + 1) ^ 2 / (4 * c) := by
        field_simp [hsc, hc.ne']
        rw [hsc2]; ring
      linarith
    calc u ^ k * Real.exp (a * u)
        ≤ (Nat.factorial k : ℝ) * Real.exp u * Real.exp (a * u) :=
          mul_le_mul_of_nonneg_right hpow' (Real.exp_pos _).le
      _ = (Nat.factorial k : ℝ) * Real.exp ((a + 1) * u) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (Nat.factorial k : ℝ) * Real.exp ((a + 1) ^ 2 / (4 * c) + c * u ^ 2) := by
          gcongr
      _ = M * Real.exp (c * u ^ 2) := by rw [Real.exp_add]; simp only [M]; ring
  let I : ℝ := ∫ ω_B, Real.exp (c * unitBrownianSelfInter B ω_B ^ 2) ∂P_B
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let C : ℝ := 4 * Real.sqrt 2 * (8 : ℝ) ^ k * M * (I + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {t x} ht ht1 hx ↦ ?_⟩
  let Φ : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((max u 0) ^ k * Real.exp (lam * max u 0))
  have hΦ_mono : Monotone Φ := fun u v huv ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hmax : max u 0 ≤ max v 0 := max_le_max_right 0 huv
    exact mul_le_mul (pow_le_pow_left₀ (le_max_right _ _) hmax k)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmax hlam))
      (Real.exp_pos _).le (pow_nonneg (le_max_right _ _) k)
  have hΦ_cont : Continuous Φ := ENNReal.continuous_ofReal.comp
    (((continuous_id.max continuous_const).pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const))))
  have hbound := lintegral_halfLineL2NormSq_reflectedLocalTime_le hB hBm ht hx hΦ_mono hΦ_cont
  have hlhs_eq : ∀ ω, ENNReal.ofReal (halfLineL2NormSq (reflectedLocalTime t x B ω) ^ k *
        Real.exp (lam * halfLineL2NormSq (reflectedLocalTime t x B ω))) =
      Φ (halfLineL2NormSq (reflectedLocalTime t x B ω)) := fun ω ↦ by
    simp only [Φ, max_eq_left (halfLineL2NormSq_nonneg _)]
  simp_rw [hlhs_eq]
  have hscale : (t / 2) ^ (3 / 2 : ℝ) ≤ t ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hscale1 : (t / 2) ^ (3 / 2 : ℝ) ≤ 1 :=
    hscale.trans (Real.rpow_le_one ht.le ht1 (by norm_num))
  have hpow_rpow : (t ^ (3 / 2 : ℝ)) ^ k = t ^ ((3 * (k : ℝ)) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; ring
  have hrhs_pt (ω_B : Ω_B) : Φ (8 * (t / 2) ^ (3 / 2 : ℝ) * unitBrownianSelfInter B ω_B) ≤
      ENNReal.ofReal ((8 : ℝ) ^ k * t ^ ((3 * (k : ℝ)) / 2) * M) *
        ENNReal.ofReal (Real.exp (c * unitBrownianSelfInter B ω_B ^ 2)) := by
    have hL_nn : 0 ≤ unitBrownianSelfInter B ω_B := unitBrownianSelfInter_nonneg B ω_B
    have harg_nn : 0 ≤ 8 * (t / 2) ^ (3 / 2 : ℝ) * unitBrownianSelfInter B ω_B := by positivity
    simp only [Φ, max_eq_left harg_nn]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (8 * (t / 2) ^ (3 / 2 : ℝ) * unitBrownianSelfInter B ω_B) ^ k ≤
        (8 : ℝ) ^ k * t ^ ((3 * (k : ℝ)) / 2) * unitBrownianSelfInter B ω_B ^ k := by
      rw [mul_pow, mul_pow, ← hpow_rpow]
      gcongr
    have h2 : Real.exp (lam * (8 * (t / 2) ^ (3 / 2 : ℝ) * unitBrownianSelfInter B ω_B)) ≤
        Real.exp (a * unitBrownianSelfInter B ω_B) := by
      refine Real.exp_le_exp.mpr ?_
      have hlam8 : lam * (8 * (t / 2) ^ (3 / 2 : ℝ)) ≤ lam * 8 := by nlinarith
      have : lam * (8 * (t / 2) ^ (3 / 2 : ℝ)) ≤ a := by simp only [a]; linarith
      nlinarith
    calc (8 * (t / 2) ^ (3 / 2 : ℝ) * unitBrownianSelfInter B ω_B) ^ k *
            Real.exp (lam * (8 * (t / 2) ^ (3 / 2 : ℝ) * unitBrownianSelfInter B ω_B))
        ≤ ((8 : ℝ) ^ k * t ^ ((3 * (k : ℝ)) / 2) * unitBrownianSelfInter B ω_B ^ k) *
            Real.exp (a * unitBrownianSelfInter B ω_B) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ = (8 : ℝ) ^ k * t ^ ((3 * (k : ℝ)) / 2) *
            (unitBrownianSelfInter B ω_B ^ k * Real.exp (a * unitBrownianSelfInter B ω_B)) := by
          ring
      _ ≤ (8 : ℝ) ^ k * t ^ ((3 * (k : ℝ)) / 2) *
            (M * Real.exp (c * unitBrownianSelfInter B ω_B ^ 2)) :=
          mul_le_mul_of_nonneg_left (hdom _ hL_nn) (by positivity)
      _ = (8 : ℝ) ^ k * t ^ ((3 * (k : ℝ)) / 2) * M *
            Real.exp (c * unitBrownianSelfInter B ω_B ^ 2) := by ring
  calc (∫⁻ ω, Φ (halfLineL2NormSq (reflectedLocalTime t x B ω)) ∂reflectedBridgeMeasure P_B)
      ≤ ENNReal.ofReal (4 * Real.sqrt 2) *
          ∫⁻ ω_B, Φ (8 * (t / 2) ^ (3 / 2 : ℝ) * unitBrownianSelfInter B ω_B) ∂P_B := hbound
    _ ≤ ENNReal.ofReal (4 * Real.sqrt 2) *
          (ENNReal.ofReal ((8 : ℝ) ^ k * t ^ ((3 * (k : ℝ)) / 2) * M) *
            ∫⁻ ω_B, ENNReal.ofReal (Real.exp (c * unitBrownianSelfInter B ω_B ^ 2)) ∂P_B) := by
        gcongr
        exact (lintegral_mono hrhs_pt).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    _ = ENNReal.ofReal (4 * Real.sqrt 2 * (8 : ℝ) ^ k * M * I * t ^ ((3 * (k : ℝ)) / 2)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_sq
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [I]; ring
    _ ≤ ENNReal.ofReal (C * t ^ ((3 * (k : ℝ)) / 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [C]; nlinarith [Real.rpow_nonneg ht.le ((3 * (k : ℝ)) / 2)]

/-- Vanishing of `originBoundaryLocalTime t x B ω` when `bridgeMaxDev t x B ω < x`. -/
theorem originBoundaryLocalTime_eq_zero_of_bridgeMaxDev_lt {Ω_B : Type*}
    {t x : ℝ} (ht : 0 < t) {B : ℝ≥0 → Ω_B → ℝ} {ω : Ω_B × ℝ}
    (hlt : bridgeMaxDev t x B ω < x) :
    originBoundaryLocalTime t x B ω = 0 := by
  let δ : ℝ := x - bridgeMaxDev t x B ω
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hev : ∀ᶠ n : ℕ in atTop, localTimeScale n < δ :=
    tendsto_localTimeScale.eventually (gt_mem_nhds hδ)
  have hzero : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((1 / (2 * localTimeScale n)) * ∫ s in Set.Ioc (0 : ℝ) t,
        (Set.Ico (0 : ℝ) (localTimeScale n)).indicator (fun _ ↦ (1 : ℝ))
          (reflectedBrownianBridge t x B s.toNNReal ω)) = 0 := by
    filter_upwards [hev] with n hn
    have hind : ∀ s ∈ Set.Ioc (0 : ℝ) t,
        (Set.Ico (0 : ℝ) (localTimeScale n)).indicator (fun _ ↦ (1 : ℝ))
          (reflectedBrownianBridge t x B s.toNNReal ω) = 0 := fun s hs ↦ by
      refine Set.indicator_of_notMem ?_ _
      intro hmem
      have hdev := abs_reflectedBrownianBridge_sub_le_bridgeMaxDev x B ω ⟨hs.1.le, hs.2⟩
      have hge : δ ≤ reflectedBrownianBridge t x B s.toNNReal ω := by
        dsimp only [δ]; linarith [(abs_le.mp hdev).1]
      linarith [hmem.2]
    rw [setIntegral_eq_zero_of_forall_eq_zero hind, mul_zero, ENNReal.ofReal_zero]
  rw [originBoundaryLocalTime_def, pathOriginBoundaryLocalTime_def,
    ite_eq_left_iff.mpr fun h ↦ absurd ht h,
    (tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm)).liminf_eq, ENNReal.toReal_zero]

/-- If the local-time inner product `⟨L_t^{x,x}, L_t^{y,y}⟩` is nonzero, then `|x - y|` is bounded
by the sum of the maximal bridge deviations `bridgeMaxDev t x B q.1 + bridgeMaxDev t y B q.2`. -/
theorem halfLineInner_ne_zero_imp_le_add_bridgeMaxDev {Ω_B : Type*}
    {t x y : ℝ} (ht : 0 < t) {B : ℝ≥0 → Ω_B → ℝ} {q : (Ω_B × ℝ) × (Ω_B × ℝ)}
    (hne : halfLineInner (reflectedLocalTime t x B q.1) (reflectedLocalTime t y B q.2) ≠ 0) :
    |x - y| ≤ bridgeMaxDev t x B q.1 + bridgeMaxDev t y B q.2 := by
  obtain ⟨s₁, hs₁, s₂, hs₂, heq⟩ :=
    exists_mem_Icc_eq_of_halfLineInner_reflectedLocalTime_ne_zero hne
  have hs₁' : (s₁ : ℝ) ∈ Set.Icc (0 : ℝ) t :=
    ⟨s₁.coe_nonneg, (NNReal.coe_le_coe.mpr hs₁.2).trans_eq (Real.coe_toNNReal t ht.le)⟩
  have hs₂' : (s₂ : ℝ) ∈ Set.Icc (0 : ℝ) t :=
    ⟨s₂.coe_nonneg, (NNReal.coe_le_coe.mpr hs₂.2).trans_eq (Real.coe_toNNReal t ht.le)⟩
  have h1 := abs_reflectedBrownianBridge_sub_le_bridgeMaxDev x B q.1 hs₁'
  have h2 := abs_reflectedBrownianBridge_sub_le_bridgeMaxDev y B q.2 hs₂'
  rw [Real.toNNReal_coe] at h1 h2
  calc |x - y|
      = |(x - reflectedBrownianBridge t x B s₁ q.1) +
          (reflectedBrownianBridge t y B s₂ q.2 - y)| := by rw [heq]; ring_nf
    _ ≤ |x - reflectedBrownianBridge t x B s₁ q.1| +
          |reflectedBrownianBridge t y B s₂ q.2 - y| := abs_add_le _ _
    _ = |reflectedBrownianBridge t x B s₁ q.1 - x| +
          |reflectedBrownianBridge t y B s₂ q.2 - y| := by rw [abs_sub_comm x]
    _ ≤ bridgeMaxDev t x B q.1 + bridgeMaxDev t y B q.2 := add_le_add h1 h2

/-- Gaussian spatial-separation tail bound for two independent reflected Brownian bridges started
at `x, y > 0` to overlap within time `t > 0`. -/
theorem overlap_measure_le {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hBm : ∀ s : ℝ≥0, Measurable (B s)) (hBc : ∀ ω, Continuous (B · ω))
    {t x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    ((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B))
        {q : (Ω_B × ℝ) × (Ω_B × ℝ) |
          |x - y| ≤ bridgeMaxDev t x B q.1 + bridgeMaxDev t y B q.2} ≤
      ENNReal.ofReal (8 * Real.exp (-((x - y) ^ 2 / (72 * t)))) := by
  have _ : IsProbabilityMeasure P_B := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let μ := reflectedBridgeMeasure P_B
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    exact (measure_mono (Set.subset_univ _)).trans (by rw [measure_univ]; norm_num)
  · have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    let r : ℝ := |x - y| / 3
    have hr : 0 < r := by positivity
    have hsub : {q : (Ω_B × ℝ) × (Ω_B × ℝ) |
        |x - y| ≤ bridgeMaxDev t x B q.1 + bridgeMaxDev t y B q.2} ⊆
        ({ω₁ | r < bridgeMaxDev t x B ω₁} ×ˢ Set.univ) ∪
          (Set.univ ×ˢ {ω₂ | r < bridgeMaxDev t y B ω₂}) := by
      rintro ⟨ω₁, ω₂⟩ hle
      change |x - y| ≤ bridgeMaxDev t x B ω₁ + bridgeMaxDev t y B ω₂ at hle
      by_cases h1 : r < bridgeMaxDev t x B ω₁
      · exact Or.inl ⟨h1, trivial⟩
      · exact Or.inr ⟨trivial, by
          change r < bridgeMaxDev t y B ω₂; dsimp only [r] at h1 ⊢; linarith [hpos]⟩
    have hexp : -(r ^ 2 / (8 * t)) = -((x - y) ^ 2 / (72 * t)) := by
      dsimp only [r]; rw [div_pow, sq_abs]; ring
    calc (μ.prod μ) {q | |x - y| ≤ bridgeMaxDev t x B q.1 + bridgeMaxDev t y B q.2}
        ≤ (μ.prod μ) (({ω₁ | r < bridgeMaxDev t x B ω₁} ×ˢ Set.univ) ∪
            (Set.univ ×ˢ {ω₂ | r < bridgeMaxDev t y B ω₂})) := measure_mono hsub
      _ ≤ (μ.prod μ) ({ω₁ | r < bridgeMaxDev t x B ω₁} ×ˢ Set.univ) +
            (μ.prod μ) (Set.univ ×ˢ {ω₂ | r < bridgeMaxDev t y B ω₂}) :=
          measure_union_le _ _
      _ = μ {ω₁ | r < bridgeMaxDev t x B ω₁} +
            μ {ω₂ | r < bridgeMaxDev t y B ω₂} := by
          rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]
      _ ≤ ENNReal.ofReal (4 * Real.exp (-(r ^ 2 / (8 * t)))) +
            ENNReal.ofReal (4 * Real.exp (-(r ^ 2 / (8 * t)))) :=
          add_le_add (bridgeMaxDev_tail hB hBm hBc ht hx hr)
            (bridgeMaxDev_tail hB hBm hBc ht hy hr)
      _ = ENNReal.ofReal (8 * Real.exp (-((x - y) ^ 2 / (72 * t)))) := by
          rw [hexp, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

/-- Uniform product-measure polynomial-exponential moment bound for the sum of local-time `L²`
norms `‖L_t^{x,x}‖₂² + ‖L_t^{y,y}‖₂²` of two independent reflected Brownian bridges. -/
theorem lintegral_prod_L2_pow_mul_exp_le {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hBm : ∀ s : ℝ≥0, Measurable (B s)) (lam : ℝ) (hlam : 0 ≤ lam) (k : ℕ) :
    ∃ C > 0, ∀ {t x y : ℝ}, 0 < t → t ≤ 1 → 0 < x → 0 < y →
      (∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
          ENNReal.ofReal ((halfLineL2NormSq (reflectedLocalTime t x B q.1) +
              halfLineL2NormSq (reflectedLocalTime t y B q.2)) ^ k *
            Real.exp (lam * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
              halfLineL2NormSq (reflectedLocalTime t y B q.2))))
          ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B))) ≤
        ENNReal.ofReal (C * t ^ ((3 * (k : ℝ)) / 2)) := by
  have _ : IsProbabilityMeasure P_B := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Ck, hCk_pos, hCk⟩ := lintegral_halfLineL2NormSq_pow_mul_exp_le hB hBm lam hlam k
  obtain ⟨C0, hC0_pos, hC0⟩ := lintegral_halfLineL2NormSq_pow_mul_exp_le hB hBm lam hlam 0
  refine ⟨2 ^ (k + 1) * Ck * C0, by positivity, fun {t x y} ht ht1 hx hy ↦ ?_⟩
  let μ := reflectedBridgeMeasure P_B
  let f1 (z : ℝ) (m : ℕ) : Ω_B × ℝ → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (halfLineL2NormSq (reflectedLocalTime t z B ω) ^ m *
      Real.exp (lam * halfLineL2NormSq (reflectedLocalTime t z B ω)))
  have hf1_m (z : ℝ) (m : ℕ) : Measurable (f1 z m) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_halfLineL2NormSq_reflectedLocalTime hBm t z).pow_const m).mul
        (Real.measurable_exp.comp
          (measurable_const.mul (measurable_halfLineL2NormSq_reflectedLocalTime hBm t z))))
  have hpt (q : (Ω_B × ℝ) × (Ω_B × ℝ)) :
      ENNReal.ofReal ((halfLineL2NormSq (reflectedLocalTime t x B q.1) +
            halfLineL2NormSq (reflectedLocalTime t y B q.2)) ^ k *
          Real.exp (lam * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
            halfLineL2NormSq (reflectedLocalTime t y B q.2)))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ k) * (f1 x k q.1 * f1 y 0 q.2 + f1 x 0 q.1 * f1 y k q.2) := by
    have ha : 0 ≤ halfLineL2NormSq (reflectedLocalTime t x B q.1) := halfLineL2NormSq_nonneg _
    have hb : 0 ≤ halfLineL2NormSq (reflectedLocalTime t y B q.2) := halfLineL2NormSq_nonneg _
    have hpow : (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
          halfLineL2NormSq (reflectedLocalTime t y B q.2)) ^ k ≤
        (2 : ℝ) ^ k * (halfLineL2NormSq (reflectedLocalTime t x B q.1) ^ k +
          halfLineL2NormSq (reflectedLocalTime t y B q.2) ^ k) := by
      have hmax : halfLineL2NormSq (reflectedLocalTime t x B q.1) +
          halfLineL2NormSq (reflectedLocalTime t y B q.2) ≤
          2 * max (halfLineL2NormSq (reflectedLocalTime t x B q.1))
            (halfLineL2NormSq (reflectedLocalTime t y B q.2)) := by
        linarith [le_max_left (halfLineL2NormSq (reflectedLocalTime t x B q.1))
            (halfLineL2NormSq (reflectedLocalTime t y B q.2)),
          le_max_right (halfLineL2NormSq (reflectedLocalTime t x B q.1))
            (halfLineL2NormSq (reflectedLocalTime t y B q.2))]
      calc (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
              halfLineL2NormSq (reflectedLocalTime t y B q.2)) ^ k
          ≤ (2 * max (halfLineL2NormSq (reflectedLocalTime t x B q.1))
              (halfLineL2NormSq (reflectedLocalTime t y B q.2))) ^ k :=
            pow_le_pow_left₀ (add_nonneg ha hb) hmax k
        _ = (2 : ℝ) ^ k * (max (halfLineL2NormSq (reflectedLocalTime t x B q.1))
              (halfLineL2NormSq (reflectedLocalTime t y B q.2))) ^ k := mul_pow _ _ k
        _ ≤ (2 : ℝ) ^ k * (halfLineL2NormSq (reflectedLocalTime t x B q.1) ^ k +
              halfLineL2NormSq (reflectedLocalTime t y B q.2) ^ k) := by
            gcongr
            rcases le_total (halfLineL2NormSq (reflectedLocalTime t x B q.1))
                (halfLineL2NormSq (reflectedLocalTime t y B q.2)) with h | h
            · rw [max_eq_right h]; linarith [pow_nonneg ha k]
            · rw [max_eq_left h]; linarith [pow_nonneg hb k]
    dsimp only [f1]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (lam * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
          halfLineL2NormSq (reflectedLocalTime t y B q.2))) =
        Real.exp (lam * halfLineL2NormSq (reflectedLocalTime t x B q.1)) *
          Real.exp (lam * halfLineL2NormSq (reflectedLocalTime t y B q.2)) := by
      rw [mul_add, Real.exp_add]
    rw [hexp]
    have hmul := mul_le_mul_of_nonneg_right hpow (mul_nonneg
      (Real.exp_pos (lam * halfLineL2NormSq (reflectedLocalTime t x B q.1))).le
      (Real.exp_pos (lam * halfLineL2NormSq (reflectedLocalTime t y B q.2))).le)
    refine hmul.trans_eq ?_; simp only [pow_zero, one_mul]; ring
  have hC0x : (∫⁻ ω, f1 x 0 ω ∂μ) ≤ ENNReal.ofReal C0 := by
    simpa only [f1, Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one] using hC0 ht ht1 hx
  have hC0y : (∫⁻ ω, f1 y 0 ω ∂μ) ≤ ENNReal.ofReal C0 := by
    simpa only [f1, Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one] using hC0 ht ht1 hy
  calc (∫⁻ q, ENNReal.ofReal ((halfLineL2NormSq (reflectedLocalTime t x B q.1) +
            halfLineL2NormSq (reflectedLocalTime t y B q.2)) ^ k *
          Real.exp (lam * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
            halfLineL2NormSq (reflectedLocalTime t y B q.2)))) ∂(μ.prod μ))
      ≤ ∫⁻ q, ENNReal.ofReal ((2 : ℝ) ^ k) *
          (f1 x k q.1 * f1 y 0 q.2 + f1 x 0 q.1 * f1 y k q.2) ∂(μ.prod μ) := lintegral_mono hpt
    _ = ENNReal.ofReal ((2 : ℝ) ^ k) *
          ((∫⁻ q, f1 x k q.1 * f1 y 0 q.2 ∂(μ.prod μ)) +
            ∫⁻ q, f1 x 0 q.1 * f1 y k q.2 ∂(μ.prod μ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_add_left
          (((hf1_m x k).comp measurable_fst).mul ((hf1_m y 0).comp measurable_snd)) _
    _ = ENNReal.ofReal ((2 : ℝ) ^ k) *
          ((∫⁻ ω, f1 x k ω ∂μ) * (∫⁻ ω, f1 y 0 ω ∂μ) +
            (∫⁻ ω, f1 x 0 ω ∂μ) * (∫⁻ ω, f1 y k ω ∂μ)) := by
        rw [lintegral_prod_mul (hf1_m x k).aemeasurable (hf1_m y 0).aemeasurable,
          lintegral_prod_mul (hf1_m x 0).aemeasurable (hf1_m y k).aemeasurable]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ k) *
          (ENNReal.ofReal (Ck * t ^ ((3 * (k : ℝ)) / 2)) * ENNReal.ofReal C0 +
            ENNReal.ofReal C0 * ENNReal.ofReal (Ck * t ^ ((3 * (k : ℝ)) / 2))) := by
        gcongr
        · exact hCk ht ht1 hx
        · exact hCk ht ht1 hy
    _ = ENNReal.ofReal (2 ^ (k + 1) * Ck * C0 * t ^ ((3 * (k : ℝ)) / 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC0_pos.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [pow_succ]; ring

end VarianceBridgeBounds

end PaperLib.Probability
