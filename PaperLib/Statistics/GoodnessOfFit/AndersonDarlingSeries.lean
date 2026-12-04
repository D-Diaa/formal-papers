module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Marsaglia–Marsaglia Anderson–Darling Series and Limit Moments

This module defines the Marsaglia–Marsaglia Anderson–Darling asymptotic CDF
`Statistics.andersonDarlingAsymptoticCdf` and the Karhunen–Loève limit measure/variable
(`Statistics.andersonDarlingLimitMeasure`, `Statistics.andersonDarlingLimitRV`), proves uniform
bounds and summability of the Marsaglia–Marsaglia series, and establishes exact first and second
moments $\mathbb{E}[A_\infty^2] = 1$ and $\mathrm{Var}(A_\infty^2) = \frac{2}{3}(\pi^2 - 9)$
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Statistics

/-! ### 1. Marsaglia–Marsaglia Series Definitions, Bounds, and Summability -/

section SeriesDefs

/-- Series coefficient $a_j = \frac{(-1)^j \sqrt{2}(4j+1)\Gamma(j+1/2)}{j!}$ in the
Marsaglia–Marsaglia Anderson–Darling CDF representation. -/
def andersonDarlingCdfCoeff (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * Real.sqrt 2 * (4 * (j : ℝ) + 1) * Real.Gamma ((j : ℝ) + 1 / 2) /
    (Nat.factorial j : ℝ)

theorem andersonDarlingCdfCoeff_def (j : ℕ) :
    andersonDarlingCdfCoeff j = (-1 : ℝ) ^ j * Real.sqrt 2 * (4 * (j : ℝ) + 1) *
      Real.Gamma ((j : ℝ) + 1 / 2) / (Nat.factorial j : ℝ) := by
  rfl

/-- Integrand $\exp\bigl(\frac{1}{8}\frac{x b}{y^2 x + b}\bigr) e^{-y^2}$ in the
Marsaglia–Marsaglia Anderson–Darling CDF formula. -/
def andersonDarlingIntegrand (x b y : ℝ) : ℝ :=
  Real.exp ((1 / 8 : ℝ) * (x * b) / (y ^ 2 * x + b)) * Real.exp (-y ^ 2)

theorem andersonDarlingIntegrand_def (x b y : ℝ) :
    andersonDarlingIntegrand x b y =
      Real.exp ((1 / 8 : ℝ) * (x * b) / (y ^ 2 * x + b)) * Real.exp (-y ^ 2) := by
  rfl

/-- Marsaglia–Marsaglia scale parameter $b_j = \frac{1}{8}(4j+1)^2\pi^2$. -/
def andersonDarlingScale (j : ℕ) : ℝ :=
  (1 / 8 : ℝ) * (4 * (j : ℝ) + 1) ^ 2 * Real.pi ^ 2

theorem andersonDarlingScale_def (j : ℕ) :
    andersonDarlingScale j = (1 / 8 : ℝ) * (4 * (j : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by
  rfl

/-- $j$-th series term in the Marsaglia–Marsaglia Anderson–Darling asymptotic CDF. -/
def andersonDarlingTerm (x : ℝ) (j : ℕ) : ℝ :=
  andersonDarlingCdfCoeff j * (x * andersonDarlingScale j) ^ (-1 / 2 : ℝ) *
    Real.exp (-andersonDarlingScale j / x) *
    ∫ y in Set.Ioi (0 : ℝ), andersonDarlingIntegrand x (andersonDarlingScale j) y

theorem andersonDarlingTerm_def (x : ℝ) (j : ℕ) :
    andersonDarlingTerm x j = andersonDarlingCdfCoeff j *
      (x * andersonDarlingScale j) ^ (-1 / 2 : ℝ) *
      Real.exp (-andersonDarlingScale j / x) *
      ∫ y in Set.Ioi (0 : ℝ), andersonDarlingIntegrand x (andersonDarlingScale j) y := by
  rfl

/-- Marsaglia–Marsaglia Anderson–Darling asymptotic CDF $G(x)$ (set to `0` for $x \le 0$). -/
def andersonDarlingAsymptoticCdf (x : ℝ) : ℝ :=
  if 0 < x then ∑' j : ℕ, andersonDarlingTerm x j else 0

theorem andersonDarlingAsymptoticCdf_def (x : ℝ) :
    andersonDarlingAsymptoticCdf x = if 0 < x then ∑' j : ℕ, andersonDarlingTerm x j else 0 := by
  rfl

theorem andersonDarlingAsymptoticCdf_of_pos {x : ℝ} (hx : 0 < x) :
    andersonDarlingAsymptoticCdf x = ∑' j : ℕ, andersonDarlingTerm x j := by
  rw [andersonDarlingAsymptoticCdf_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

@[simp] theorem andersonDarlingAsymptoticCdf_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    andersonDarlingAsymptoticCdf x = 0 := by
  rw [andersonDarlingAsymptoticCdf_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

/-- Asymptotic Anderson–Darling p-value complement $1 - G(x)$. -/
def andersonDarlingPValueComplement (x : ℝ) : ℝ :=
  1 - andersonDarlingAsymptoticCdf x

theorem andersonDarlingPValueComplement_def (x : ℝ) :
    andersonDarlingPValueComplement x = 1 - andersonDarlingAsymptoticCdf x := by
  rfl

theorem andersonDarlingIntegrand_continuous {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) :
    Continuous (andersonDarlingIntegrand x b) := by
  have hfun : andersonDarlingIntegrand x b = fun y ↦
      Real.exp ((1 / 8 : ℝ) * (x * b) / (y ^ 2 * x + b)) * Real.exp (-y ^ 2) :=
    funext fun y ↦ andersonDarlingIntegrand_def x b y
  rw [hfun]
  have hden : Continuous (fun y : ℝ ↦ y ^ 2 * x + b) :=
    ((continuous_pow 2).mul continuous_const).add continuous_const
  exact (Real.continuous_exp.comp (Continuous.div continuous_const hden fun y ↦ by
    have : 0 < y ^ 2 * x + b := by positivity
    exact this.ne')).mul (Real.continuous_exp.comp (continuous_pow 2 |>.neg))

theorem andersonDarlingIntegrand_exp_le {x b y : ℝ} (hx : 0 < x) (hb : 0 < b) :
    (1 / 8 : ℝ) * (x * b) / (y ^ 2 * x + b) ≤ x / 8 := by
  rw [div_le_iff₀ (by positivity)]
  have h0 : 0 ≤ y ^ 2 * x ^ 2 := by positivity
  linarith

/-- Integrability of `andersonDarlingIntegrand x b` on `(0, ∞)` for every `x > 0` and `b > 0`. -/
theorem integrableOn_andersonDarlingIntegrand {x b : ℝ} (hx : 0 < x) (hb : 0 < b) :
    IntegrableOn (andersonDarlingIntegrand x b) (Set.Ioi 0) := by
  have hi : IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ 2)) (Set.Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 0) (b := 1)
      (by norm_num) two_pos one_pos
  refine (hi.const_mul (Real.exp (x / 8))).mono'
    (andersonDarlingIntegrand_continuous hx.le hb).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
  rw [Real.norm_of_nonneg (by rw [andersonDarlingIntegrand_def]; positivity),
    andersonDarlingIntegrand_def]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (andersonDarlingIntegrand_exp_le hx hb))
    (Real.exp_pos _).le

theorem gamma_add_half_div_factorial_le (j : ℕ) :
    Real.Gamma ((j : ℝ) + 1 / 2) / (Nat.factorial j : ℝ) ≤ Real.sqrt Real.pi := by
  induction j with
  | zero => norm_num [Real.Gamma_one_half_eq]
  | succ j ih =>
    have hne : (j : ℝ) + 1 / 2 ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one, show (j : ℝ) + 1 + 1 / 2 = (j : ℝ) + 1 / 2 + 1 by ring,
      Real.Gamma_add_one hne, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hratio : ((j : ℝ) + 1 / 2) / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hfrac : ((j : ℝ) + 1 / 2) * Real.Gamma ((j : ℝ) + 1 / 2) /
        (((j : ℝ) + 1) * (Nat.factorial j : ℝ)) =
        (((j : ℝ) + 1 / 2) / ((j : ℝ) + 1)) *
          (Real.Gamma ((j : ℝ) + 1 / 2) / (Nat.factorial j : ℝ)) := by field_simp
    rw [hfrac]
    exact (mul_le_mul hratio ih (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      (Nat.cast_nonneg _)) zero_le_one).trans_eq (one_mul _)

/-- Pointwise exponential decay bound on `andersonDarlingTerm x j` for $x > 0$. -/
theorem abs_andersonDarlingTerm_le {x : ℝ} (hx : 0 < x) (j : ℕ) :
    |andersonDarlingTerm x j| ≤
      (2 / Real.sqrt x) * Real.exp (x / 8) * Real.exp (-andersonDarlingScale j / x) := by
  let b := andersonDarlingScale j
  have hb : 0 < b := by dsimp [b]; rw [andersonDarlingScale_def]; positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hj1 : 0 < 4 * (j : ℝ) + 1 := by positivity
  have hsqrt_eq : (x * b) ^ (-1 / 2 : ℝ) =
      ((4 * (j : ℝ) + 1) * Real.pi * Real.sqrt (x * (1 / 8 : ℝ)))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, show x * b = (x * (1 / 8 : ℝ)) * ((4 * (j : ℝ) + 1) * Real.pi) ^ 2 by
        dsimp only [b]; rw [andersonDarlingScale_def]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_comm (Real.sqrt _)]
  have hcoeff_bd : |andersonDarlingCdfCoeff j * (x * b) ^ (-1 / 2 : ℝ)| ≤
      Real.sqrt 2 / (Real.sqrt Real.pi * Real.sqrt (x * (1 / 8 : ℝ))) := by
    rw [andersonDarlingCdfCoeff_def, hsqrt_eq, abs_mul, abs_div, abs_mul, abs_mul, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos hj1, abs_of_pos (Real.Gamma_pos_of_pos (by positivity)),
      abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial j : ℝ)),
      abs_of_pos (by positivity :
        (0 : ℝ) < ((4 * (j : ℝ) + 1) * Real.pi * Real.sqrt (x * (1 / 8 : ℝ)))⁻¹)]
    rw [show Real.sqrt 2 * (4 * (j : ℝ) + 1) * Real.Gamma ((j : ℝ) + 1 / 2) /
        (Nat.factorial j : ℝ) * ((4 * (j : ℝ) + 1) * Real.pi * Real.sqrt (x * (1 / 8 : ℝ)))⁻¹ =
        (Real.Gamma ((j : ℝ) + 1 / 2) / (Nat.factorial j : ℝ)) *
          (Real.sqrt 2 / (Real.pi * Real.sqrt (x * (1 / 8 : ℝ)))) by
        field_simp [hj1.ne', hpi.ne']]
    refine (mul_le_mul_of_nonneg_right (gamma_add_half_div_factorial_le j)
      (by positivity)).trans_eq ?_
    field_simp [Real.sqrt_ne_zero'.mpr hpi]; rw [Real.sq_sqrt hpi.le]
  have hint_nn : 0 ≤ ∫ y in Set.Ioi (0 : ℝ), andersonDarlingIntegrand x b y :=
    setIntegral_nonneg measurableSet_Ioi fun y _ ↦ by rw [andersonDarlingIntegrand_def]; positivity
  have hint_le : ∫ y in Set.Ioi (0 : ℝ), andersonDarlingIntegrand x b y ≤
      Real.exp (x / 8) * (Real.sqrt Real.pi / 2) := by
    have hi : IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ 2)) (Set.Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 0) (b := 1)
        (by norm_num) two_pos one_pos
    have hmono : ∫ y in Set.Ioi (0 : ℝ), andersonDarlingIntegrand x b y ≤
        ∫ y in Set.Ioi (0 : ℝ), Real.exp (x / 8) * Real.exp (-y ^ 2) := by
      refine setIntegral_mono_on (integrableOn_andersonDarlingIntegrand hx hb)
        (hi.const_mul _) measurableSet_Ioi fun y _ ↦ ?_
      rw [andersonDarlingIntegrand_def]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (andersonDarlingIntegrand_exp_le hx hb)) (Real.exp_pos _).le
    refine hmono.trans_eq ?_
    rw [integral_const_mul, show (fun y : ℝ ↦ Real.exp (-y ^ 2)) =
        fun y ↦ Real.exp (-1 * y ^ 2) from funext fun y ↦ by ring_nf,
      integral_gaussian_Ioi 1, div_one]
  rw [andersonDarlingTerm_def, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg hint_nn]
  have h1 := mul_le_mul hcoeff_bd (le_rfl : Real.exp (-b / x) ≤ Real.exp (-b / x))
    (Real.exp_pos _).le (by positivity)
  refine (mul_le_mul h1 hint_le hint_nn (by positivity)).trans_eq ?_
  have h8 : Real.sqrt (1 / 8 : ℝ) = (2 * Real.sqrt 2)⁻¹ := by
    rw [one_div, Real.sqrt_inv, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq zero_le_two]
  rw [Real.sqrt_mul hx.le, h8]
  field_simp [Real.sqrt_ne_zero'.mpr hpi, Real.sqrt_ne_zero'.mpr zero_lt_two,
    Real.sqrt_ne_zero'.mpr hx]
  dsimp [b]; rw [Real.sq_sqrt zero_le_two]

/-- Summability of the Marsaglia–Marsaglia Anderson–Darling series for every `x > 0`. -/
theorem summable_andersonDarlingTerm {x : ℝ} (hx : 0 < x) :
    Summable (andersonDarlingTerm x) := by
  let C₀ : ℝ := (2 / Real.sqrt x) * Real.exp (x / 8)
  let r : ℝ := Real.exp (-((1 / 8 : ℝ) * Real.pi ^ 2 / x))
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (Real.exp_pos _).le hr₁).mul_left
    C₀) fun j ↦ ?_
  rw [Real.norm_eq_abs]
  refine (abs_andersonDarlingTerm_le hx j).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hj : (j : ℝ) ≤ (4 * (j : ℝ) + 1) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
  have hmul := mul_le_mul_of_nonneg_left hj (show 0 ≤ (1 / 8 : ℝ) * Real.pi ^ 2 / x by positivity)
  calc -andersonDarlingScale j / x
      = -((1 / 8 : ℝ) * Real.pi ^ 2 / x * (4 * (j : ℝ) + 1) ^ 2) := by
        rw [andersonDarlingScale_def]; ring
    _ ≤ -((1 / 8 : ℝ) * Real.pi ^ 2 / x * (j : ℝ)) := neg_le_neg hmul
    _ = (j : ℝ) * -((1 / 8 : ℝ) * Real.pi ^ 2 / x) := by ring

end SeriesDefs

/-! ### 2. Karhunen–Loève Limit Measure, Random Variable, and Exact Moments -/

section LimitMeasureAndMoments

/-- Canonical probability measure for the Anderson–Darling Karhunen–Loève limit representation,
the countably infinite product $\bigotimes_{j=0}^\infty \mathcal{N}(0, 1)$. -/
def andersonDarlingLimitMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1

theorem andersonDarlingLimitMeasure_def :
    andersonDarlingLimitMeasure = Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1 := by
  rfl

instance instIsProbabilityMeasureAndersonDarlingLimitMeasure :
    IsProbabilityMeasure andersonDarlingLimitMeasure := by
  rw [andersonDarlingLimitMeasure_def]; infer_instance

/-- Karhunen–Loève series representation $A_\infty^2 = \sum_{j=0}^\infty \frac{Z_j^2}{(j+1)(j+2)}$
for the asymptotic Anderson–Darling random variable. -/
def andersonDarlingLimitRV (z : ℕ → ℝ) : ℝ :=
  ∑' j : ℕ, (((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ * (z j) ^ 2

theorem andersonDarlingLimitRV_def (z : ℕ → ℝ) :
    andersonDarlingLimitRV z = ∑' j : ℕ, (((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ * (z j) ^ 2 := by
  rfl

private noncomputable def adWeight (j : ℕ) : ℝ := (((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹

private lemma adWeight_eq (j : ℕ) :
    adWeight j = ((j : ℝ) + 1)⁻¹ - (((j + 1 : ℕ) : ℝ) + 1)⁻¹ := by
  dsimp [adWeight]; push_cast; field_simp; ring

private noncomputable def adLimitTermENN (j : ℕ) (z : ℕ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (adWeight j * (z j) ^ 2)

private noncomputable def adLimitENN (z : ℕ → ℝ) : ℝ≥0∞ := ∑' j : ℕ, adLimitTermENN j z

private lemma ad_weight_hasSum_one : Summable adWeight ∧ ∑' j : ℕ, adWeight j = 1 := by
  have hpart := adWeight_eq
  have htend : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, adWeight j) atTop (𝓝 1) := by
    have hsum : ∀ N : ℕ, ∑ j ∈ Finset.range N, adWeight j = 1 - ((N : ℝ) + 1)⁻¹ := fun N ↦ by
      simp_rw [hpart, Finset.sum_range_sub' (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) N]; simp
    simp_rw [hsum]
    have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub hinv
  have hs := (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by dsimp [adWeight]; positivity) 1).mpr
    htend
  exact ⟨hs.summable, hs.tsum_eq⟩

private lemma ad_weight_sq_tsum :
    Summable (fun j : ℕ ↦ (adWeight j) ^ 2) ∧
      ∑' j : ℕ, (adWeight j) ^ 2 = Real.pi ^ 2 / 3 - 3 := by
  have hz := hasSum_zeta_two.summable
  have h1 : Summable (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹ ^ 2) :=
    ((summable_nat_add_iff 1).mpr hz).congr fun j ↦ by simp
  have h1_val : ∑' j : ℕ, ((j : ℝ) + 1)⁻¹ ^ 2 = Real.pi ^ 2 / 6 := by
    have h := hz.tsum_eq_zero_add
    rw [show (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 by simp, zero_add, hasSum_zeta_two.tsum_eq] at h
    refine (tsum_congr fun j ↦ ?_).trans h.symm
    push_cast; rw [one_div, ← inv_pow]
  have h2 : Summable (fun j : ℕ ↦ ((j : ℝ) + 2)⁻¹ ^ 2) :=
    ((summable_nat_add_iff 1).mpr h1).congr fun j ↦ by push_cast; ring
  have h2_val : ∑' j : ℕ, ((j : ℝ) + 2)⁻¹ ^ 2 = Real.pi ^ 2 / 6 - 1 := by
    have h := h1.tsum_eq_zero_add
    simp only [Nat.cast_zero, zero_add, inv_one, one_pow] at h
    rw [h1_val] at h
    rw [show (fun j : ℕ ↦ ((j : ℝ) + 2)⁻¹ ^ 2) = fun j ↦ (((j + 1 : ℕ) : ℝ) + 1)⁻¹ ^ 2 from
      funext fun j ↦ by push_cast; ring]
    linarith
  have hw := ad_weight_hasSum_one
  have hid : ∀ j : ℕ, (adWeight j) ^ 2 =
      ((j : ℝ) + 1)⁻¹ ^ 2 + ((j : ℝ) + 2)⁻¹ ^ 2 - 2 * adWeight j := fun j ↦ by
    dsimp [adWeight]; field_simp; ring
  simp_rw [hid]
  refine ⟨(h1.add h2).sub (hw.1.mul_left 2), ?_⟩
  rw [(h1.add h2).tsum_sub (hw.1.mul_left 2), h1.tsum_add h2, tsum_mul_left, h1_val, h2_val, hw.2]
  ring

private lemma measurable_adLimitTermENN (j : ℕ) : Measurable (adLimitTermENN j) :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_pi_apply j).pow_const 2))

private lemma measurable_adLimitENN : Measurable adLimitENN :=
  Measurable.tsum measurable_adLimitTermENN

/-- Each coordinate projection under `andersonDarlingLimitMeasure` has standard normal law. -/
theorem adLimit_map_eval (j : ℕ) :
    andersonDarlingLimitMeasure.map (fun z ↦ z j) = gaussianReal 0 1 := by
  rw [andersonDarlingLimitMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) j

private lemma lintegral_adLimitTermENN (j : ℕ) :
    ∫⁻ z, adLimitTermENN j z ∂andersonDarlingLimitMeasure = ENNReal.ofReal (adWeight j) := by
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq.congr
      (Eventually.of_forall fun x ↦ by simp)
  have hcomp : ∫⁻ z, adLimitTermENN j z ∂andersonDarlingLimitMeasure =
      ∫⁻ x : ℝ, ENNReal.ofReal (adWeight j * x ^ 2) ∂gaussianReal 0 1 := by
    rw [← adLimit_map_eval j, lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (adWeight j * x ^ 2))
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const 2)))
      (measurable_pi_apply j)]
    rfl
  rw [hcomp, ← ofReal_integral_eq_lintegral_ofReal (hsq_int.const_mul (adWeight j))
      (Eventually.of_forall fun x ↦ by dsimp [adWeight]; positivity),
    integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal 0 1]
  simp

private lemma lintegral_adLimitENN_eq_one :
    ∫⁻ z, adLimitENN z ∂andersonDarlingLimitMeasure = 1 := by
  rw [show adLimitENN = fun z ↦ ∑' j : ℕ, adLimitTermENN j z from rfl,
    lintegral_tsum fun j ↦ (measurable_adLimitTermENN j).aemeasurable]
  simp_rw [lintegral_adLimitTermENN]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by dsimp [adWeight]; positivity)
      ad_weight_hasSum_one.1,
    ad_weight_hasSum_one.2, ENNReal.ofReal_one]

/-- `andersonDarlingLimitRV` equals the `toReal` of the `ℝ≥0∞` series everywhere on `ℕ → ℝ`. -/
theorem adLimitRV_ae_eq_toReal :
    andersonDarlingLimitRV =ᵐ[andersonDarlingLimitMeasure]
      fun z ↦ (∑' j : ℕ, ENNReal.ofReal ((((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ * (z j) ^ 2)).toReal :=
  Eventually.of_forall fun z ↦ by
    dsimp only
    rw [andersonDarlingLimitRV_def, ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top]
    exact tsum_congr fun j ↦ (ENNReal.toReal_ofReal (by positivity)).symm

private lemma integrable_pow_four_gaussianReal :
    Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := by
  refine (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_rpow (by norm_num)
    (by norm_num) |>.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [id_eq, Real.norm_eq_abs]
  have h4 : ((4 : ℝ≥0) : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
  rw [h4, Real.rpow_natCast, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]

private lemma lintegral_adLimitTermENN_mul (j k : ℕ) :
    ∫⁻ z, adLimitTermENN j z * adLimitTermENN k z ∂andersonDarlingLimitMeasure =
      ENNReal.ofReal (adWeight j * adWeight k + if j = k then 2 * (adWeight j) ^ 2 else 0) := by
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    have hcomp : ∫⁻ z, adLimitTermENN j z * adLimitTermENN j z ∂andersonDarlingLimitMeasure =
        ∫⁻ x : ℝ, ENNReal.ofReal ((adWeight j) ^ 2 * x ^ 4) ∂gaussianReal 0 1 := by
      rw [← adLimit_map_eval j,
        lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal ((adWeight j) ^ 2 * x ^ 4))
          (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const 4)))
          (measurable_pi_apply j)]
      congr 1; ext z
      rw [adLimitTermENN, ← ENNReal.ofReal_mul (by dsimp [adWeight]; positivity)]
      congr 1; ring
    have h4val := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h4val
    rw [hcomp, ← ofReal_integral_eq_lintegral_ofReal
        (integrable_pow_four_gaussianReal.const_mul ((adWeight j) ^ 2))
        (Eventually.of_forall fun x ↦ by dsimp [adWeight]; positivity),
      integral_const_mul, h4val]
    congr 1; ring
  · simp only [hjk, ↓reduceIte, add_zero]
    have hpair : andersonDarlingLimitMeasure.map (fun z ↦ (z j, z k)) =
        (gaussianReal 0 1).prod (gaussianReal 0 1) := by
      rw [andersonDarlingLimitMeasure_def]
      exact Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ gaussianReal 0 1) hjk
    have hmeas_p : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (adWeight j * p.1 ^ 2) * ENNReal.ofReal (adWeight k * p.2 ^ 2)) :=
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_fst.pow_const 2))).mul
        (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_snd.pow_const 2)))
    have hlhs : ∫⁻ z, adLimitTermENN j z * adLimitTermENN k z ∂andersonDarlingLimitMeasure =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (adWeight j * p.1 ^ 2) *
          ENNReal.ofReal (adWeight k * p.2 ^ 2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      rw [← hpair, lintegral_map (f := fun p : ℝ × ℝ ↦
          ENNReal.ofReal (adWeight j * p.1 ^ 2) * ENNReal.ofReal (adWeight k * p.2 ^ 2))
        hmeas_p ((measurable_pi_apply j).prodMk (measurable_pi_apply k))]
      rfl
    have hae : ∀ c : ℝ, AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (c * x ^ 2)) (gaussianReal 0 1) :=
      fun _ ↦ (ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_id.pow_const 2))).aemeasurable
    have heval : ∀ i : ℕ, ∫⁻ x : ℝ, ENNReal.ofReal (adWeight i * x ^ 2) ∂gaussianReal 0 1 =
        ENNReal.ofReal (adWeight i) := fun i ↦ by
      rw [← lintegral_adLimitTermENN i, ← adLimit_map_eval i,
        lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (adWeight i * x ^ 2))
          (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const 2)))
          (measurable_pi_apply i)]
      rfl
    rw [hlhs, lintegral_prod_mul (hae (adWeight j)) (hae (adWeight k)), heval j, heval k,
      ENNReal.ofReal_mul (by dsimp [adWeight]; positivity)]

private lemma ad_diag_hasSum :
    Summable (fun p : ℕ × ℕ ↦ if p.1 = p.2 then 2 * (adWeight p.1) ^ 2 else 0) ∧
      ∑' p : ℕ × ℕ, (if p.1 = p.2 then 2 * (adWeight p.1) ^ 2 else 0) =
        (2 / 3 : ℝ) * (Real.pi ^ 2 - 9) := by
  let d : ℕ × ℕ → ℝ := fun p ↦ if p.1 = p.2 then 2 * (adWeight p.1) ^ 2 else 0
  have hinj : Function.Injective (fun j : ℕ ↦ (j, j)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have h1 : HasSum (fun j : ℕ ↦ d (j, j)) (∑' j : ℕ, 2 * (adWeight j) ^ 2) := by
    simp only [d, ↓reduceIte]; exact (ad_weight_sq_tsum.1.mul_left 2).hasSum
  have hhas : HasSum d (∑' j : ℕ, 2 * (adWeight j) ^ 2) :=
    (Function.Injective.hasSum_iff hinj (f := d) fun ⟨a, b⟩ hmem ↦ by
      simp only [Set.mem_range, Prod.ext_iff, not_exists] at hmem
      exact ite_eq_right fun hab ↦ hmem a ⟨rfl, hab⟩).mp h1
  refine ⟨hhas.summable, hhas.tsum_eq.trans ?_⟩
  rw [tsum_mul_left, ad_weight_sq_tsum.2]; ring

private lemma ad_double_sum_hasSum :
    Summable (fun p : ℕ × ℕ ↦
      adWeight p.1 * adWeight p.2 + if p.1 = p.2 then 2 * (adWeight p.1) ^ 2 else 0) ∧
      ∑' p : ℕ × ℕ,
        (adWeight p.1 * adWeight p.2 + if p.1 = p.2 then 2 * (adWeight p.1) ^ 2 else 0) =
        1 + (2 / 3 : ℝ) * (Real.pi ^ 2 - 9) := by
  have hw := ad_weight_hasSum_one
  have hs_prod : Summable (fun p : ℕ × ℕ ↦ adWeight p.1 * adWeight p.2) :=
    hw.1.mul_of_nonneg hw.1 (fun _ ↦ by dsimp [adWeight]; positivity)
      (fun _ ↦ by dsimp [adWeight]; positivity)
  have hsum_w := hw.1.hasSum.mul hw.1.hasSum hs_prod
  rw [hw.2, mul_one] at hsum_w
  refine ⟨hs_prod.add ad_diag_hasSum.1, ?_⟩
  rw [hs_prod.tsum_add ad_diag_hasSum.1, hsum_w.tsum_eq, ad_diag_hasSum.2]

private lemma lintegral_adLimitENN_sq :
    ∫⁻ z, (adLimitENN z) ^ 2 ∂andersonDarlingLimitMeasure =
      ENNReal.ofReal (1 + (2 / 3 : ℝ) * (Real.pi ^ 2 - 9)) := by
  have hsq_eq : (fun z ↦ (adLimitENN z) ^ 2) =
      fun z ↦ ∑' p : ℕ × ℕ, adLimitTermENN p.1 z * adLimitTermENN p.2 z := funext fun z ↦ by
    rw [sq]; dsimp only [adLimitENN]
    rw [← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    exact tsum_prod.symm
  have hae : ∀ p : ℕ × ℕ,
      AEMeasurable (fun z ↦ adLimitTermENN p.1 z * adLimitTermENN p.2 z)
        andersonDarlingLimitMeasure :=
    fun p ↦ ((measurable_adLimitTermENN p.1).mul (measurable_adLimitTermENN p.2)).aemeasurable
  rw [hsq_eq, lintegral_tsum hae]
  simp_rw [lintegral_adLimitTermENN_mul]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by dsimp [adWeight]; positivity)
      ad_double_sum_hasSum.1,
    ad_double_sum_hasSum.2]

/-- Almost sure finiteness of the extended-real Karhunen–Loève limit series. -/
theorem adLimitENN_ae_lt_top :
    ∀ᵐ z ∂andersonDarlingLimitMeasure,
      ∑' j : ℕ, ENNReal.ofReal ((((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ * (z j) ^ 2) < ⊤ :=
  ae_lt_top measurable_adLimitENN (by
    change ∫⁻ z, adLimitENN z ∂andersonDarlingLimitMeasure ≠ ⊤
    rw [lintegral_adLimitENN_eq_one]; exact ENNReal.one_ne_top)

/-- Measurability (a.e.) of `andersonDarlingLimitRV` under `andersonDarlingLimitMeasure`. -/
theorem aemeasurable_andersonDarlingLimitRV :
    AEMeasurable andersonDarlingLimitRV andersonDarlingLimitMeasure :=
  (ENNReal.measurable_toReal.comp measurable_adLimitENN).aemeasurable.congr
    adLimitRV_ae_eq_toReal.symm

/-- Integrability of `andersonDarlingLimitRV` under `andersonDarlingLimitMeasure`. -/
theorem integrable_andersonDarlingLimitRV :
    Integrable andersonDarlingLimitRV andersonDarlingLimitMeasure := by
  have hm : AEStronglyMeasurable andersonDarlingLimitRV andersonDarlingLimitMeasure :=
    aemeasurable_andersonDarlingLimitRV.aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral]
  have hae_norm : (fun z ↦ ‖andersonDarlingLimitRV z‖ₑ) =ᵐ[andersonDarlingLimitMeasure]
      adLimitENN := by
    filter_upwards [adLimitRV_ae_eq_toReal, adLimitENN_ae_lt_top] with z hz hfin
    rw [hz, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal hfin.ne
  rw [lintegral_congr_ae hae_norm, lintegral_adLimitENN_eq_one]
  exact ENNReal.one_lt_top

/-- Square-integrability (`MemLp 2`) of `andersonDarlingLimitRV` under
`andersonDarlingLimitMeasure`. -/
theorem memLp_andersonDarlingLimitRV_two :
    MemLp andersonDarlingLimitRV 2 andersonDarlingLimitMeasure := by
  have hm : AEStronglyMeasurable andersonDarlingLimitRV andersonDarlingLimitMeasure :=
    aemeasurable_andersonDarlingLimitRV.aestronglyMeasurable
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm).mpr ?_
  have hae_sq : (fun z ↦ ‖andersonDarlingLimitRV z‖ₑ ^ (2 : ℝ)) =ᵐ[andersonDarlingLimitMeasure]
      fun z ↦ (adLimitENN z) ^ 2 := by
    filter_upwards [adLimitRV_ae_eq_toReal, adLimitENN_ae_lt_top] with z hz hfin
    rw [hz, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.rpow_two]
    exact congrArg (· ^ 2) (ENNReal.ofReal_toReal hfin.ne)
  simp only [ENNReal.toReal_ofNat]
  rw [lintegral_congr_ae hae_sq, lintegral_adLimitENN_sq]
  exact ENNReal.ofReal_lt_top

/-- Asymptotic mean of the Anderson–Darling limit variable: $\mathbb{E}[A_\infty^2] = 1$. -/
theorem integral_andersonDarlingLimitRV_eq_one :
    ∫ z, andersonDarlingLimitRV z ∂andersonDarlingLimitMeasure = 1 := by
  have hnn : ∀ᵐ z ∂andersonDarlingLimitMeasure, 0 ≤ andersonDarlingLimitRV z :=
    Eventually.of_forall fun z ↦ by
      rw [andersonDarlingLimitRV_def]; exact tsum_nonneg fun _ ↦ by positivity
  have hae_ofReal :
      (fun z ↦ ENNReal.ofReal (andersonDarlingLimitRV z)) =ᵐ[andersonDarlingLimitMeasure]
      adLimitENN := by
    filter_upwards [adLimitRV_ae_eq_toReal, adLimitENN_ae_lt_top] with z hz hfin
    rw [hz]
    exact ENNReal.ofReal_toReal hfin.ne
  rw [integral_eq_lintegral_of_nonneg_ae hnn integrable_andersonDarlingLimitRV.aestronglyMeasurable,
    lintegral_congr_ae hae_ofReal, lintegral_adLimitENN_eq_one, ENNReal.toReal_one]

/-- Asymptotic variance of the Anderson–Darling limit variable:
$\mathrm{Var}(A_\infty^2) = \frac{2}{3}(\pi^2 - 9)$. -/
theorem variance_andersonDarlingLimitRV_eq :
    variance andersonDarlingLimitRV andersonDarlingLimitMeasure =
      (2 / 3 : ℝ) * (Real.pi ^ 2 - 9) := by
  have hae_sq :
      (fun z ↦ ENNReal.ofReal ((andersonDarlingLimitRV z) ^ 2)) =ᵐ[andersonDarlingLimitMeasure]
      fun z ↦ (adLimitENN z) ^ 2 := by
    filter_upwards [adLimitRV_ae_eq_toReal, adLimitENN_ae_lt_top] with z hz hfin
    rw [hz, ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    exact congrArg (· ^ 2) (ENNReal.ofReal_toReal hfin.ne)
  have hint_sq : ∫ z, (andersonDarlingLimitRV z) ^ 2 ∂andersonDarlingLimitMeasure =
      1 + (2 / 3 : ℝ) * (Real.pi ^ 2 - 9) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z ↦ sq_nonneg _)
        (memLp_andersonDarlingLimitRV_two.aestronglyMeasurable.pow 2),
      lintegral_congr_ae hae_sq, lintegral_adLimitENN_sq, ENNReal.toReal_ofReal]
    nlinarith [Real.pi_gt_d2]
  rw [variance_eq_sub memLp_andersonDarlingLimitRV_two, Pi.pow_def, hint_sq,
    integral_andersonDarlingLimitRV_eq_one]
  ring

end LimitMeasureAndMoments

end Statistics
