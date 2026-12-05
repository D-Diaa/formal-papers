module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Probability.Finance.BlackScholes.Extension

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Probability.Finance.BlackScholes.Greeks

/-!
# Multi-Asset Black–Scholes Basket Options

Convexity, coordinatewise monotonicity, exact risk-neutral Lipschitz and subgradient/gradient
bounds, two-asset PDE operators, and single-asset axis boundary reductions for European basket
call options under correlated multivariate geometric Brownian motion, building on
`TauCeti.BlackScholes` and `ProbabilityTheory.multivariateGaussian`.

## Main declarations

- **Single-asset call regularity**: `ProbabilityTheory.deriv_callPrice_spot_mem_Icc`,
  `ProbabilityTheory.strictConvexOn_callPrice_spot`, `ProbabilityTheory.convexOn_callPrice_spot`,
  `ProbabilityTheory.convexOn_callValue_spot`.
- **Basket GBM model & pricing**: `ProbabilityTheory.basketTerminalSpot`,
  `ProbabilityTheory.basketCallPayoff`, `ProbabilityTheory.basketCallPrice`,
  `ProbabilityTheory.basketCallPrice_zero`, `ProbabilityTheory.basketCallPrice_nonneg`,
  `ProbabilityTheory.basketCallPrice_intrinsic_le`, `ProbabilityTheory.basketCallPrice_le`.
- **Integrability, convexity, monotonicity, Lipschitz & gradient bounds**:
  `ProbabilityTheory.integrable_basketTerminalSpot`,
  `ProbabilityTheory.integral_basketTerminalSpot`,
  `ProbabilityTheory.integrable_basketCallPayoff`, `ProbabilityTheory.convexOn_basketCallPrice`,
  `ProbabilityTheory.basketCallPrice_mono`, `ProbabilityTheory.monotone_basketCallPrice`,
  `ProbabilityTheory.abs_basketCallPrice_sub_le_abs`,
  `ProbabilityTheory.abs_basketCallPrice_sub_le`,
  `ProbabilityTheory.mem_Icc_of_forall_subgradient_basketCallPrice`,
  `ProbabilityTheory.subgradient_bounds_of_basketCallPrice`,
  `ProbabilityTheory.gradient_bounds_of_hasFDerivAt_basketCallPrice`,
  `ProbabilityTheory.gradient_bounds_of_hasGradientAt_basketCallPrice`,
  `ProbabilityTheory.subgradient_eq_zero_of_weight_zero`.
- **Two-asset PDE operators & boundary reductions**: `ProbabilityTheory.basketCorrCovMatrix2`,
  `ProbabilityTheory.posSemidef_basketCorrCovMatrix2`,
  `ProbabilityTheory.not_posSemidef_basketCorrCovMatrix2`,
  `ProbabilityTheory.bs2Operator`, `ProbabilityTheory.bs2ReverseOperator`,
  `ProbabilityTheory.bs2Operator_comp_sub_eq_neg_bs2ReverseOperator`,
  `ProbabilityTheory.bs2Operator_of_singleAsset_fst`,
  `ProbabilityTheory.bs2Operator_of_singleAsset_snd`,
  `ProbabilityTheory.basketCallPrice_eq_riskNeutralPrice_of_support_singleton`,
  `ProbabilityTheory.basketCallPrice_eq_callValue_of_support_singleton`,
  `ProbabilityTheory.basketCallPrice_fin2_snd_zero`,
  `ProbabilityTheory.basketCallPrice_fin2_fst_zero`.
- **Non-vacuity & sharpness witnesses**: `ProbabilityTheory.exists_basketCallPrice_fin2_witness`,
  `ProbabilityTheory.exists_neg_weight_not_monotone_basketCallPrice`,
  `ProbabilityTheory.exists_not_posSemidef_integral_basketTerminalSpot_ne`.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Real Set TauCeti.BlackScholes
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Single-Asset Black–Scholes Call Convexity and Delta Bounds -/

section SingleAsset

variable {s r σ K τ : ℝ}

/-- The Black–Scholes call delta lies in `[0, 1]` at every positive spot, strike, and remaining
maturity for nonzero volatility. -/
theorem deriv_callPrice_spot_mem_Icc (hs : 0 < s) (hK : 0 < K) (hσ : σ ≠ 0) (hτ : 0 < τ) :
    deriv (fun x ↦ callPrice x r σ K τ) s ∈ Icc 0 1 :=
  Ioo_subset_Icc_self (deriv_callPrice_spot_mem_Ioo hs hK hσ hτ)

/-- The closed-form Black–Scholes call price is strictly convex in the spot on `(0, ∞)` when
`K > 0`, `σ > 0`, and `τ > 0`. -/
theorem strictConvexOn_callPrice_spot (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    StrictConvexOn ℝ (Ioi 0) (fun s ↦ callPrice s r σ K τ) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0)
    (fun s hs ↦
      (hasDerivAt_callPrice_spot (r := r) hs hK hσ.ne' hτ).continuousAt.continuousWithinAt)
    fun s hs ↦ ?_
  rw [interior_Ioi] at hs
  simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] using
    deriv_deriv_callPrice_spot_pos (r := r) hs hK hσ hτ

/-- The closed-form Black–Scholes call price is convex in the spot on `(0, ∞)` when `K > 0`,
`σ > 0`, and `τ > 0`. -/
theorem convexOn_callPrice_spot (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    ConvexOn ℝ (Ioi 0) (fun s ↦ callPrice s r σ K τ) :=
  (strictConvexOn_callPrice_spot (r := r) hK hσ hτ).convexOn

/-- The extended Black–Scholes call value is convex in the spot on `[0, ∞)` for every `σ > 0`,
`K > 0`, and `τ ≥ 0`. -/
theorem convexOn_callValue_spot (hσ : 0 < σ) (hK : 0 < K) (hτ : 0 ≤ τ) :
    ConvexOn ℝ (Ici 0) (fun s ↦ callValue s r σ K τ) := by
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · have hfn : (fun s ↦ callValue s r σ K 0) = (fun s ↦ s - K) ⊔ fun _ ↦ 0 := by
      ext s; simp [callValue_maturity_zero, posPart_def]
    rw [hfn]
    have haff : ConvexOn ℝ (Ici 0) (fun s : ℝ ↦ s - K) :=
      ((convexOn_id (convex_Ici 0)).add (convexOn_const (-K) (convex_Ici 0))).congr
        fun _ _ ↦ sub_eq_add_neg _ _
    exact haff.sup (convexOn_const 0 (convex_Ici 0))
  · have hcont : Continuous (fun s ↦ callValue s r σ K τ) :=
      (continuous_callValue (r := r) hσ hK).comp (continuous_id.prodMk continuous_const)
    refine (strictConvexOn_of_deriv2_pos (convex_Ici 0) hcont.continuousOn fun s hs ↦ ?_).convexOn
    rw [interior_Ici] at hs
    have hspot : (fun x ↦ callValue x r σ K τ) =ᶠ[𝓝 s] fun x ↦ callPrice x r σ K τ := by
      filter_upwards [Ioi_mem_nhds hs] with x hx; exact callValue_of_pos hx hτ_pos
    simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      hspot.deriv.deriv_eq] using deriv_deriv_callPrice_spot_pos (r := r) hs hK hσ hτ_pos

end SingleAsset

/-! ### 2. Multi-Asset Correlated GBM Terminal Spot, Basket Payoff, and Risk-Neutral Price -/

section BasketDefs

variable {ι : Type*}

/-- Risk-neutral terminal spot price of the `i`-th asset in a correlated geometric Brownian motion
basket after remaining maturity `τ`: `x i * exp ((r - (vol i) ^ 2 / 2) * τ + √τ * z i)`. -/
def basketTerminalSpot (r : ℝ) (vol : ι → ℝ) (τ : ℝ) (x z : EuclideanSpace ℝ ι) (i : ι) : ℝ :=
  x i * exp ((r - vol i ^ 2 / 2) * τ + √τ * z i)

theorem basketTerminalSpot_def (r : ℝ) (vol : ι → ℝ) (τ : ℝ) (x z : EuclideanSpace ℝ ι) (i : ι) :
    basketTerminalSpot r vol τ x z i = x i * exp ((r - vol i ^ 2 / 2) * τ + √τ * z i) := rfl

@[simp] theorem basketTerminalSpot_zero (r : ℝ) (vol : ι → ℝ) (x z : EuclideanSpace ℝ ι) (i : ι) :
    basketTerminalSpot r vol 0 x z i = x i := by simp [basketTerminalSpot_def]

@[simp] theorem basketTerminalSpot_zero_spot (r : ℝ) (vol : ι → ℝ) (τ : ℝ)
    (z : EuclideanSpace ℝ ι) (i : ι) : basketTerminalSpot r vol τ 0 z i = 0 := by
  simp [basketTerminalSpot_def]

theorem basketTerminalSpot_of_coord_zero {x : EuclideanSpace ℝ ι} {i : ι} (hxi : x i = 0)
    (r : ℝ) (vol : ι → ℝ) (τ : ℝ) (z : EuclideanSpace ℝ ι) :
    basketTerminalSpot r vol τ x z i = 0 := by simp [basketTerminalSpot_def, hxi]

theorem basketTerminalSpot_nonneg {x : EuclideanSpace ℝ ι} {i : ι} (hxi : 0 ≤ x i)
    (r : ℝ) (vol : ι → ℝ) (τ : ℝ) (z : EuclideanSpace ℝ ι) :
    0 ≤ basketTerminalSpot r vol τ x z i := mul_nonneg hxi (exp_pos _).le

theorem basketTerminalSpot_pos {x : EuclideanSpace ℝ ι} {i : ι} (hxi : 0 < x i)
    (r : ℝ) (vol : ι → ℝ) (τ : ℝ) (z : EuclideanSpace ℝ ι) :
    0 < basketTerminalSpot r vol τ x z i := mul_pos hxi (exp_pos _)

theorem basketTerminalSpot_add (r : ℝ) (vol : ι → ℝ) (τ : ℝ) (x y z : EuclideanSpace ℝ ι) (i : ι) :
    basketTerminalSpot r vol τ (x + y) z i =
      basketTerminalSpot r vol τ x z i + basketTerminalSpot r vol τ y z i := by
  simp [basketTerminalSpot_def, add_mul]

theorem basketTerminalSpot_smul (r : ℝ) (vol : ι → ℝ) (τ : ℝ) (c : ℝ)
    (x z : EuclideanSpace ℝ ι) (i : ι) :
    basketTerminalSpot r vol τ (c • x) z i = c * basketTerminalSpot r vol τ x z i := by
  simp [basketTerminalSpot_def, mul_assoc]

theorem continuous_basketTerminalSpot (r : ℝ) (vol : ι → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ ι)
    (i : ι) : Continuous (fun z : EuclideanSpace ℝ ι ↦ basketTerminalSpot r vol τ x z i) := by
  simp only [basketTerminalSpot_def]
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.add
    (continuous_const.mul (EuclideanSpace.proj i).continuous)))

theorem measurable_basketTerminalSpot (r : ℝ) (vol : ι → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ ι)
    (i : ι) : Measurable (fun z : EuclideanSpace ℝ ι ↦ basketTerminalSpot r vol τ x z i) := by
  simp only [basketTerminalSpot_def]
  exact measurable_const.mul (Real.measurable_exp.comp (measurable_const.add
    (measurable_const.mul ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (ι → ℝ))))))

variable [Fintype ι]

/-- Terminal European call payoff `((∑ i, w i * S_i(z)) - K)⁺` of a weighted multi-asset basket. -/
def basketCallPayoff (w : ι → ℝ) (K r : ℝ) (vol : ι → ℝ) (τ : ℝ)
    (x z : EuclideanSpace ℝ ι) : ℝ :=
  ((∑ i, w i * basketTerminalSpot r vol τ x z i) - K)⁺

theorem basketCallPayoff_def (w : ι → ℝ) (K r : ℝ) (vol : ι → ℝ) (τ : ℝ)
    (x z : EuclideanSpace ℝ ι) :
    basketCallPayoff w K r vol τ x z = ((∑ i, w i * basketTerminalSpot r vol τ x z i) - K)⁺ := rfl

theorem basketCallPayoff_eq_max (w : ι → ℝ) (K r : ℝ) (vol : ι → ℝ) (τ : ℝ)
    (x z : EuclideanSpace ℝ ι) :
    basketCallPayoff w K r vol τ x z =
      max ((∑ i, w i * basketTerminalSpot r vol τ x z i) - K) 0 := posPart_def _

@[simp] theorem basketCallPayoff_zero (w : ι → ℝ) (K r : ℝ) (vol : ι → ℝ)
    (x z : EuclideanSpace ℝ ι) : basketCallPayoff w K r vol 0 x z = ((∑ i, w i * x i) - K)⁺ := by
  simp [basketCallPayoff_def]

theorem basketCallPayoff_nonneg (w : ι → ℝ) (K r : ℝ) (vol : ι → ℝ) (τ : ℝ)
    (x z : EuclideanSpace ℝ ι) : 0 ≤ basketCallPayoff w K r vol τ x z := posPart_nonneg _

theorem continuous_basketCallPayoff (w : ι → ℝ) (K r : ℝ) (vol : ι → ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    Continuous (fun z : EuclideanSpace ℝ ι ↦ basketCallPayoff w K r vol τ x z) := by
  simp only [basketCallPayoff_eq_max, basketTerminalSpot_def]; fun_prop

theorem measurable_basketCallPayoff (w : ι → ℝ) (K r : ℝ) (vol : ι → ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    Measurable (fun z : EuclideanSpace ℝ ι ↦ basketCallPayoff w K r vol τ x z) :=
  (continuous_basketCallPayoff w K r vol τ x).measurable

private lemma abs_posPart_sub_posPart_le (a b : ℝ) : |a⁺ - b⁺| ≤ |a - b| := by
  simp only [posPart_def, abs_le]
  have hba : b - a ≤ |a - b| := by rw [abs_sub_comm]; exact le_abs_self _
  have hab : a - b ≤ |a - b| := le_abs_self _
  have h0 : 0 ≤ |a - b| := abs_nonneg _
  exact ⟨by linarith [(max_le (by linarith [le_max_left a 0]) (by linarith [le_max_right a 0]) :
      max b 0 ≤ max a 0 + |a - b|)],
    by linarith [(max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0]) :
      max a 0 ≤ max b 0 + |a - b|)]⟩

/-- Pointwise Lipschitz estimate for `basketCallPayoff` in the spot vector `x`. -/
theorem abs_basketCallPayoff_sub_le (w : ι → ℝ) (K r : ℝ) (vol : ι → ℝ) (τ : ℝ)
    (x y z : EuclideanSpace ℝ ι) :
    |basketCallPayoff w K r vol τ x z - basketCallPayoff w K r vol τ y z| ≤
      ∑ i, |w i| * |x i - y i| * exp ((r - vol i ^ 2 / 2) * τ + √τ * z i) := by
  rw [basketCallPayoff_def, basketCallPayoff_def]
  calc |((∑ i, w i * basketTerminalSpot r vol τ x z i) - K)⁺ -
        ((∑ i, w i * basketTerminalSpot r vol τ y z i) - K)⁺|
      ≤ |((∑ i, w i * basketTerminalSpot r vol τ x z i) - K) -
          ((∑ i, w i * basketTerminalSpot r vol τ y z i) - K)| := abs_posPart_sub_posPart_le _ _
    _ = |∑ i, w i * (x i - y i) * exp ((r - vol i ^ 2 / 2) * τ + √τ * z i)| := by
        rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp only [basketTerminalSpot_def]; ring
    _ ≤ ∑ i, |w i * (x i - y i) * exp ((r - vol i ^ 2 / 2) * τ + √τ * z i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |w i| * |x i - y i| * exp ((r - vol i ^ 2 / 2) * τ + √τ * z i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]

/-- Pointwise convexity of `basketCallPayoff` in the spot vector `x` for any real weights `w`. -/
theorem convexOn_basketCallPayoff (w : ι → ℝ) (K r : ℝ) (vol : ι → ℝ) (τ : ℝ)
    (z : EuclideanSpace ℝ ι) : ConvexOn ℝ univ (fun x ↦ basketCallPayoff w K r vol τ x z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [basketCallPayoff_eq_max, smul_eq_mul]
  have hsum : ∑ i, w i * basketTerminalSpot r vol τ (a • x + b • y) z i =
      a * (∑ i, w i * basketTerminalSpot r vol τ x z i) +
        b * (∑ i, w i * basketTerminalSpot r vol τ y z i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [basketTerminalSpot_add, basketTerminalSpot_smul, basketTerminalSpot_smul]; ring
  rw [hsum, show a * (∑ i, w i * basketTerminalSpot r vol τ x z i) +
      b * (∑ i, w i * basketTerminalSpot r vol τ y z i) - K =
      a * ((∑ i, w i * basketTerminalSpot r vol τ x z i) - K) +
        b * ((∑ i, w i * basketTerminalSpot r vol τ y z i) - K) by linear_combination K * hab]
  exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
    (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))

variable [DecidableEq ι]

/-- Discounted risk-neutral price of a multi-asset European basket call option under a correlated
zero-mean multivariate Gaussian increment `z ~ N(0, Sigma)`:
`exp (-r * τ) * ∫ z, basketCallPayoff w K r vol τ x z ∂multivariateGaussian 0 Sigma`. -/
def basketCallPrice (w : ι → ℝ) (K r : ℝ) (vol : ι → ℝ) (Sigma : Matrix ι ι ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  exp (-r * τ) * ∫ z, basketCallPayoff w K r vol τ x z ∂multivariateGaussian 0 Sigma

theorem basketCallPrice_def (w : ι → ℝ) (K r : ℝ) (vol : ι → ℝ) (Sigma : Matrix ι ι ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    basketCallPrice w K r vol Sigma τ x =
      exp (-r * τ) * ∫ z, basketCallPayoff w K r vol τ x z ∂multivariateGaussian 0 Sigma := rfl

@[simp] theorem basketCallPrice_zero (w : ι → ℝ) (K r : ℝ) (vol : ι → ℝ) (Sigma : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : basketCallPrice w K r vol Sigma 0 x = ((∑ i, w i * x i) - K)⁺ := by
  simp [basketCallPrice_def]

theorem basketCallPrice_nonneg (w : ι → ℝ) (K r : ℝ) (vol : ι → ℝ) (Sigma : Matrix ι ι ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ ι) : 0 ≤ basketCallPrice w K r vol Sigma τ x :=
  mul_nonneg (exp_pos _).le (integral_nonneg fun z ↦ basketCallPayoff_nonneg w K r vol τ x z)

/-! ### 3. Integrability, Martingale Expectation, Convexity, Monotonicity, and Bounds -/

private lemma integrable_exp_gbmFactor {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    (r : ℝ) (vol : ι → ℝ) (τ : ℝ) (i : ι) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ exp ((r - vol i ^ 2 / 2) * τ + √τ * z i))
      (multivariateGaussian 0 Sigma) := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hSigma
    (i := i)
  have hcomp : Integrable (fun z : EuclideanSpace ℝ ι ↦ exp (√τ * z i))
      (multivariateGaussian 0 Sigma) := by
    have hint : Integrable (fun u : ℝ ↦ exp (√τ * u))
        ((multivariateGaussian 0 Sigma).map fun z : EuclideanSpace ℝ ι ↦ z i) := by
      rw [hmp.map_eq]; exact integrable_exp_mul_gaussianReal √τ
    exact (integrable_map_measure (by fun_prop) hmp.measurable.aemeasurable).mp hint
  have hmul : (fun z : EuclideanSpace ℝ ι ↦ exp ((r - vol i ^ 2 / 2) * τ + √τ * z i)) =
      fun z ↦ exp ((r - vol i ^ 2 / 2) * τ) * exp (√τ * z i) := by ext z; exact exp_add _ _
  rw [hmul]; exact hcomp.const_mul _

private lemma integral_exp_gbmFactor {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    {vol : ι → ℝ} {i : ι} (hdiag : Sigma i i = vol i ^ 2) {τ : ℝ} (hτ : 0 ≤ τ) (r : ℝ) :
    ∫ z : EuclideanSpace ℝ ι, exp ((r - vol i ^ 2 / 2) * τ + √τ * z i)
        ∂multivariateGaussian 0 Sigma = exp (r * τ) := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hSigma
    (i := i)
  have hmul : (fun z : EuclideanSpace ℝ ι ↦ exp ((r - vol i ^ 2 / 2) * τ + √τ * z i)) =
      fun z ↦ exp ((r - vol i ^ 2 / 2) * τ) * exp (√τ * z i) := by ext z; exact exp_add _ _
  rw [hmul, integral_const_mul]
  have heval : ∫ z : EuclideanSpace ℝ ι, exp (√τ * z i) ∂multivariateGaussian 0 Sigma =
      ∫ u : ℝ, exp (√τ * u) ∂gaussianReal 0 (Sigma i i).toNNReal := by
    have hmap := integral_map (μ := multivariateGaussian 0 Sigma) hmp.measurable.aemeasurable
      (f := fun u : ℝ ↦ exp (√τ * u)) (by fun_prop)
    rw [hmp.map_eq] at hmap; simpa only [PiLp.zero_apply] using hmap.symm
  rw [heval]
  have hmgf : ∫ u : ℝ, exp (√τ * u) ∂gaussianReal 0 (Sigma i i).toNNReal =
      exp (0 * √τ + ((Sigma i i).toNNReal : ℝ) * (√τ) ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := (Sigma i i).toNNReal)) √τ
  rw [hmgf, Real.coe_toNNReal _ (hdiag ▸ sq_nonneg (vol i)), hdiag, sq_sqrt hτ, zero_mul, zero_add,
    ← exp_add]
  congr 1; ring

/-- Each coordinate terminal spot price is Bochner integrable under `multivariateGaussian 0 Sigma`
whenever `Sigma` is positive semidefinite. -/
theorem integrable_basketTerminalSpot {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    (r : ℝ) (vol : ι → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    Integrable (fun z ↦ basketTerminalSpot r vol τ x z i) (multivariateGaussian 0 Sigma) := by
  simpa only [basketTerminalSpot_def] using
    (integrable_exp_gbmFactor hSigma r vol τ i).const_mul (x i)

/-- Under a positive-semidefinite covariance matrix `Sigma` matching the coordinate variances
`Sigma i i = (vol i) ^ 2`, the risk-neutral expectation of the `i`-th terminal spot after maturity
`τ ≥ 0` is its forward value `x i * exp (r * τ)`. -/
theorem integral_basketTerminalSpot {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    {vol : ι → ℝ} {i : ι} (hdiag : Sigma i i = vol i ^ 2) {τ : ℝ} (hτ : 0 ≤ τ) (r : ℝ)
    (x : EuclideanSpace ℝ ι) :
    ∫ z, basketTerminalSpot r vol τ x z i ∂multivariateGaussian 0 Sigma = x i * exp (r * τ) := by
  simp only [basketTerminalSpot_def]
  rw [integral_const_mul, integral_exp_gbmFactor hSigma hdiag hτ r]

private lemma integrable_basketWeightedSum {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    (w : ι → ℝ) (r : ℝ) (vol : ι → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ ι) :
    Integrable (fun z ↦ ∑ i, w i * basketTerminalSpot r vol τ x z i)
      (multivariateGaussian 0 Sigma) :=
  integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_basketTerminalSpot hSigma r vol τ x i).const_mul (w i)

private lemma integral_basketWeightedSum {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    {vol : ι → ℝ} (hdiag : ∀ i, Sigma i i = vol i ^ 2) {τ : ℝ} (hτ : 0 ≤ τ)
    (w : ι → ℝ) (r : ℝ) (x : EuclideanSpace ℝ ι) :
    ∫ z, (∑ i, w i * basketTerminalSpot r vol τ x z i) ∂multivariateGaussian 0 Sigma =
      (∑ i, w i * x i) * exp (r * τ) := by
  rw [integral_finsetSum Finset.univ fun i _ ↦
    (integrable_basketTerminalSpot hSigma r vol τ x i).const_mul (w i), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_basketTerminalSpot hSigma (hdiag i) hτ r x]; ring

/-- The basket call payoff `((∑ i, w i * S_i(z)) - K)⁺` is Bochner integrable against
`multivariateGaussian 0 Sigma` for every positive-semidefinite covariance matrix `Sigma`. -/
theorem integrable_basketCallPayoff {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    (w : ι → ℝ) (K r : ℝ) (vol : ι → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ ι) :
    Integrable (fun z ↦ basketCallPayoff w K r vol τ x z) (multivariateGaussian 0 Sigma) := by
  have hbound : Integrable
      (fun z : EuclideanSpace ℝ ι ↦ |K| +
        ∑ i, |w i| * |x i| * exp ((r - vol i ^ 2 / 2) * τ + √τ * z i))
      (multivariateGaussian 0 Sigma) :=
    (integrable_const |K|).add (integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_exp_gbmFactor hSigma r vol τ i).const_mul (|w i| * |x i|))
  refine hbound.mono' (measurable_basketCallPayoff w K r vol τ x).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (basketCallPayoff_nonneg w K r vol τ x z), basketCallPayoff_eq_max]
  refine max_le ?_ (add_nonneg (abs_nonneg K) (Finset.sum_nonneg fun i _ ↦ by positivity))
  have hsum : ∑ i, w i * basketTerminalSpot r vol τ x z i ≤
      ∑ i, |w i| * |x i| * exp ((r - vol i ^ 2 / 2) * τ + √τ * z i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [basketTerminalSpot_def, ← mul_assoc]
    calc w i * x i * exp ((r - vol i ^ 2 / 2) * τ + √τ * z i)
        ≤ |w i * x i * exp ((r - vol i ^ 2 / 2) * τ + √τ * z i)| := le_abs_self _
      _ = |w i| * |x i| * exp ((r - vol i ^ 2 / 2) * τ + √τ * z i) := by
          rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]
  linarith [neg_le_abs K]

/-- The discounted basket call option price is convex on the entire spot space
`EuclideanSpace ℝ ι` for every positive-semidefinite covariance matrix `Sigma`. -/
theorem convexOn_basketCallPrice {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    (w : ι → ℝ) (K r : ℝ) (vol : ι → ℝ) (τ : ℝ) :
    ConvexOn ℝ univ (basketCallPrice w K r vol Sigma τ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [basketCallPrice_def, smul_eq_mul]
  have hpt : ∀ z : EuclideanSpace ℝ ι,
      basketCallPayoff w K r vol τ (a • x + b • y) z ≤
        a * basketCallPayoff w K r vol τ x z + b * basketCallPayoff w K r vol τ y z :=
    fun z ↦ (convexOn_basketCallPayoff w K r vol τ z).2 (mem_univ x) (mem_univ y) ha hb hab
  have hintX := (integrable_basketCallPayoff hSigma w K r vol τ x).const_mul a
  have hintY := (integrable_basketCallPayoff hSigma w K r vol τ y).const_mul b
  have hint : ∫ z, basketCallPayoff w K r vol τ (a • x + b • y) z ∂multivariateGaussian 0 Sigma ≤
      a * ∫ z, basketCallPayoff w K r vol τ x z ∂multivariateGaussian 0 Sigma +
        b * ∫ z, basketCallPayoff w K r vol τ y z ∂multivariateGaussian 0 Sigma := by
    calc ∫ z, basketCallPayoff w K r vol τ (a • x + b • y) z ∂multivariateGaussian 0 Sigma
        ≤ ∫ z, (a * basketCallPayoff w K r vol τ x z + b * basketCallPayoff w K r vol τ y z)
            ∂multivariateGaussian 0 Sigma :=
          integral_mono (integrable_basketCallPayoff hSigma w K r vol τ _) (hintX.add hintY) hpt
      _ = _ := by rw [integral_add hintX hintY, integral_const_mul, integral_const_mul]
  calc exp (-r * τ) * ∫ z, basketCallPayoff w K r vol τ (a • x + b • y) z
          ∂multivariateGaussian 0 Sigma
      ≤ exp (-r * τ) * (a * ∫ z, basketCallPayoff w K r vol τ x z ∂multivariateGaussian 0 Sigma +
          b * ∫ z, basketCallPayoff w K r vol τ y z ∂multivariateGaussian 0 Sigma) :=
        mul_le_mul_of_nonneg_left hint (exp_pos _).le
    _ = _ := by ring

/-- When all basket weights are nonnegative, the basket call price is coordinatewise nondecreasing
in the initial spot vector. -/
theorem basketCallPrice_mono {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosSemidef) (K r : ℝ) (vol : ι → ℝ) (τ : ℝ)
    {x y : EuclideanSpace ℝ ι} (hxy : ∀ i, x i ≤ y i) :
    basketCallPrice w K r vol Sigma τ x ≤ basketCallPrice w K r vol Sigma τ y := by
  simp only [basketCallPrice_def]
  refine mul_le_mul_of_nonneg_left
    (integral_mono (integrable_basketCallPayoff hSigma w K r vol τ x)
      (integrable_basketCallPayoff hSigma w K r vol τ y) fun z ↦ ?_) (exp_pos _).le
  simp only [basketCallPayoff_def]
  refine posPart_mono (sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ ?_) K)
  simp only [basketTerminalSpot_def]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hxy i) (exp_pos _).le) (hw i)

/-- Monotonicity of `basketCallPrice` composed with `WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι`
under nonnegative basket weights. -/
theorem monotone_basketCallPrice {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosSemidef) (K r : ℝ) (vol : ι → ℝ) (τ : ℝ) :
    Monotone (fun x : ι → ℝ ↦ basketCallPrice w K r vol Sigma τ (WithLp.toLp 2 x)) :=
  fun _ _ hxy ↦ basketCallPrice_mono hw hSigma K r vol τ hxy

/-- No-arbitrage intrinsic lower bound: the discounted basket call price dominates the discounted
intrinsic value `((∑ i, w i * x i) - K * exp (-r * τ))⁺`. -/
theorem basketCallPrice_intrinsic_le {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    {vol : ι → ℝ} (hdiag : ∀ i, Sigma i i = vol i ^ 2) {τ : ℝ} (hτ : 0 ≤ τ)
    (w : ι → ℝ) (K r : ℝ) (x : EuclideanSpace ℝ ι) :
    ((∑ i, w i * x i) - K * exp (-r * τ))⁺ ≤ basketCallPrice w K r vol Sigma τ x := by
  rw [posPart_def]
  refine max_le ?_ (basketCallPrice_nonneg w K r vol Sigma τ x)
  have hint_w := integrable_basketWeightedSum hSigma w r vol τ x
  have hle : ∫ z, ((∑ i, w i * basketTerminalSpot r vol τ x z i) - K)
        ∂multivariateGaussian 0 Sigma ≤
      ∫ z, basketCallPayoff w K r vol τ x z ∂multivariateGaussian 0 Sigma :=
    integral_mono (hint_w.sub (integrable_const K))
      (integrable_basketCallPayoff hSigma w K r vol τ x) fun z ↦ by
        rw [basketCallPayoff_eq_max]; exact le_max_left _ _
  rw [integral_sub hint_w (integrable_const K),
    integral_basketWeightedSum hSigma hdiag hτ w r x, integral_const, probReal_univ,
    one_smul] at hle
  rw [basketCallPrice_def]
  calc (∑ i, w i * x i) - K * exp (-r * τ)
      = exp (-r * τ) * ((∑ i, w i * x i) * exp (r * τ) - K) := by
        rw [mul_sub, ← mul_assoc, mul_comm (exp (-r * τ)), mul_assoc, ← exp_add]; simp [mul_comm]
    _ ≤ exp (-r * τ) * ∫ z, basketCallPayoff w K r vol τ x z ∂multivariateGaussian 0 Sigma :=
        mul_le_mul_of_nonneg_left hle (exp_pos _).le

/-- No-arbitrage upper bound: for nonnegative weights, strike, and spot coordinates, the basket
call price is at most the current basket value `∑ i, w i * x i`. -/
theorem basketCallPrice_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {K : ℝ} (hK : 0 ≤ K)
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef) {vol : ι → ℝ}
    (hdiag : ∀ i, Sigma i i = vol i ^ 2) {τ : ℝ} (hτ : 0 ≤ τ) (r : ℝ)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 ≤ x i) :
    basketCallPrice w K r vol Sigma τ x ≤ ∑ i, w i * x i := by
  have hle : ∫ z, basketCallPayoff w K r vol τ x z ∂multivariateGaussian 0 Sigma ≤
      ∫ z, (∑ i, w i * basketTerminalSpot r vol τ x z i) ∂multivariateGaussian 0 Sigma :=
    integral_mono (integrable_basketCallPayoff hSigma w K r vol τ x)
      (integrable_basketWeightedSum hSigma w r vol τ x) fun z ↦ by
      rw [basketCallPayoff_eq_max]
      exact max_le (sub_le_self _ hK)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (basketTerminalSpot_nonneg (hx i) _ _ _ _))
  rw [integral_basketWeightedSum hSigma hdiag hτ w r x] at hle
  rw [basketCallPrice_def]
  calc exp (-r * τ) * ∫ z, basketCallPayoff w K r vol τ x z ∂multivariateGaussian 0 Sigma
      ≤ exp (-r * τ) * ((∑ i, w i * x i) * exp (r * τ)) :=
        mul_le_mul_of_nonneg_left hle (exp_pos _).le
    _ = ∑ i, w i * x i := by
        rw [← mul_assoc, mul_comm (exp (-r * τ)), mul_assoc, ← exp_add]; simp

/-- Coordinatewise Lipschitz bound for `basketCallPrice` with arbitrary real weights `w`. -/
theorem abs_basketCallPrice_sub_le_abs {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    {vol : ι → ℝ} (hdiag : ∀ i, Sigma i i = vol i ^ 2) {τ : ℝ} (hτ : 0 ≤ τ)
    (w : ι → ℝ) (K r : ℝ) (x y : EuclideanSpace ℝ ι) :
    |basketCallPrice w K r vol Sigma τ x - basketCallPrice w K r vol Sigma τ y| ≤
      ∑ i, |w i| * |x i - y i| := by
  have hsub : basketCallPrice w K r vol Sigma τ x - basketCallPrice w K r vol Sigma τ y =
      exp (-r * τ) * ∫ z, (basketCallPayoff w K r vol τ x z - basketCallPayoff w K r vol τ y z)
        ∂multivariateGaussian 0 Sigma := by
    rw [basketCallPrice_def, basketCallPrice_def, ← mul_sub,
      ← integral_sub (integrable_basketCallPayoff hSigma w K r vol τ x)
        (integrable_basketCallPayoff hSigma w K r vol τ y)]
  rw [hsub, abs_mul, abs_of_pos (exp_pos _)]
  have hint_abs := ((integrable_basketCallPayoff hSigma w K r vol τ x).sub
    (integrable_basketCallPayoff hSigma w K r vol τ y)).abs
  have hint_terms : ∀ i ∈ (Finset.univ : Finset ι),
      Integrable (fun z : EuclideanSpace ℝ ι ↦
        |w i| * |x i - y i| * exp ((r - vol i ^ 2 / 2) * τ + √τ * z i))
        (multivariateGaussian 0 Sigma) :=
    fun i _ ↦ (integrable_exp_gbmFactor hSigma r vol τ i).const_mul (|w i| * |x i - y i|)
  have hint_le : |∫ z, (basketCallPayoff w K r vol τ x z - basketCallPayoff w K r vol τ y z)
        ∂multivariateGaussian 0 Sigma| ≤
      (∑ i, |w i| * |x i - y i|) * exp (r * τ) := by
    calc |∫ z, (basketCallPayoff w K r vol τ x z - basketCallPayoff w K r vol τ y z)
            ∂multivariateGaussian 0 Sigma|
        ≤ ∫ z, |basketCallPayoff w K r vol τ x z - basketCallPayoff w K r vol τ y z|
            ∂multivariateGaussian 0 Sigma := abs_integral_le_integral_abs
      _ ≤ ∫ z, (∑ i, |w i| * |x i - y i| * exp ((r - vol i ^ 2 / 2) * τ + √τ * z i))
            ∂multivariateGaussian 0 Sigma :=
          integral_mono hint_abs (integrable_finsetSum Finset.univ hint_terms)
            (abs_basketCallPayoff_sub_le w K r vol τ x y)
      _ = (∑ i, |w i| * |x i - y i|) * exp (r * τ) := by
          rw [integral_finsetSum Finset.univ hint_terms, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_const_mul, integral_exp_gbmFactor hSigma (hdiag i) hτ r]
  calc exp (-r * τ) * |∫ z, (basketCallPayoff w K r vol τ x z - basketCallPayoff w K r vol τ y z)
          ∂multivariateGaussian 0 Sigma|
      ≤ exp (-r * τ) * ((∑ i, |w i| * |x i - y i|) * exp (r * τ)) :=
        mul_le_mul_of_nonneg_left hint_le (exp_pos _).le
    _ = ∑ i, |w i| * |x i - y i| := by
        rw [← mul_assoc, mul_comm (exp (-r * τ)), mul_assoc, ← exp_add]; simp

/-- Exact coordinatewise Lipschitz bound for `basketCallPrice` with nonnegative weights `w`:
`|V(x) - V(y)| ≤ ∑ i, w i * |x i - y i|`. -/
theorem abs_basketCallPrice_sub_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosSemidef) {vol : ι → ℝ} (hdiag : ∀ i, Sigma i i = vol i ^ 2) {τ : ℝ}
    (hτ : 0 ≤ τ) (K r : ℝ) (x y : EuclideanSpace ℝ ι) :
    |basketCallPrice w K r vol Sigma τ x - basketCallPrice w K r vol Sigma τ y| ≤
      ∑ i, w i * |x i - y i| := by
  simpa only [abs_of_nonneg (hw _)] using abs_basketCallPrice_sub_le_abs hSigma hdiag hτ w K r x y

/-- Every vector `g` satisfying the global convex subgradient inequality for `basketCallPrice` at
`x` satisfies `0 ≤ g i ≤ w i` coordinatewise, unconditionally without assuming differentiability. -/
theorem mem_Icc_of_forall_subgradient_basketCallPrice {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef) {vol : ι → ℝ}
    (hdiag : ∀ i, Sigma i i = vol i ^ 2) {τ : ℝ} (hτ : 0 ≤ τ)
    {K r : ℝ} {x g : EuclideanSpace ℝ ι}
    (hg : ∀ y : EuclideanSpace ℝ ι,
      basketCallPrice w K r vol Sigma τ x + ⟪y - x, g⟫ ≤ basketCallPrice w K r vol Sigma τ y)
    (i : ι) : g i ∈ Icc 0 (w i) := by
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i (1 : ℝ)
  have he_inner : ⟪e, g⟫ = g i := by simp [e, EuclideanSpace.inner_single_left]
  constructor
  · have hsub := hg (x - e)
    have hdx : x - e - x = -e := by abel
    rw [hdx, inner_neg_left, he_inner] at hsub
    have hle : basketCallPrice w K r vol Sigma τ (x - e) ≤
        basketCallPrice w K r vol Sigma τ x := by
      refine basketCallPrice_mono hw hSigma K r vol τ fun j ↦ ?_
      change x j - e j ≤ x j
      have hej : 0 ≤ e j := by
        by_cases hji : j = i
        · subst hji; simp [e]
        · simp [e, EuclideanSpace.single, hji]
      linarith
    linarith
  · have hsub := hg (x + e)
    have hdx : x + e - x = e := by abel
    rw [hdx, he_inner] at hsub
    have hlip := abs_basketCallPrice_sub_le hw hSigma hdiag hτ K r (x + e) x
    have hsum : ∑ j, w j * |(x + e) j - x j| = w i := by
      calc ∑ j, w j * |(x + e) j - x j|
          = ∑ j, w j * |e j| := Finset.sum_congr rfl fun j _ ↦ by simp [add_sub_cancel_left]
        _ = w i * |e i| := Finset.sum_eq_single i
            (fun j _ hji ↦ by simp [e, EuclideanSpace.single, hji])
            (fun hi ↦ (hi (Finset.mem_univ i)).elim)
        _ = w i := by simp [e]
    rw [hsum] at hlip; linarith [(abs_le.mp hlip).2]

/-- Every convex subgradient `g ∈ ∂V(x)` of `basketCallPrice` (in the canonical inner-product
subdifferential `TauCeti.subdifferential`) satisfies `0 ≤ g i ∧ g i ≤ w i` for every `i`. -/
theorem subgradient_bounds_of_basketCallPrice {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef) {vol : ι → ℝ}
    (hdiag : ∀ i, Sigma i i = vol i ^ 2) {τ : ℝ} (hτ : 0 ≤ τ)
    {K r : ℝ} {x g : EuclideanSpace ℝ ι}
    (hg : g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun y ↦ (basketCallPrice w K r vol Sigma τ y : EReal)) x)
    (i : ι) : 0 ≤ g i ∧ g i ≤ w i :=
  mem_Icc_of_forall_subgradient_basketCallPrice hw hSigma hdiag hτ
    ((TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ ι))
      (basketCallPrice w K r vol Sigma τ)).mp hg) i

/-- If `basketCallPrice` has Fréchet derivative `f'` at `x`, then every directional partial
derivative `f' (EuclideanSpace.single i 1)` lies in `[0, w i]`. -/
theorem gradient_bounds_of_hasFDerivAt_basketCallPrice {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef) {vol : ι → ℝ}
    (hdiag : ∀ i, Sigma i i = vol i ^ 2) {τ : ℝ} (hτ : 0 ≤ τ)
    {K r : ℝ} {x : EuclideanSpace ℝ ι} {f' : EuclideanSpace ℝ ι →L[ℝ] ℝ}
    (hf' : HasFDerivAt (basketCallPrice w K r vol Sigma τ) f' x) (i : ι) :
    0 ≤ f' (EuclideanSpace.single i (1 : ℝ)) ∧ f' (EuclideanSpace.single i (1 : ℝ)) ≤ w i := by
  let g : EuclideanSpace ℝ ι := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm f'
  have hg_repr : ∀ v : EuclideanSpace ℝ ι, f' v = ⟪v, g⟫ := fun v ↦ by
    rw [real_inner_comm]; simp [g]
  have hsub : ∀ y : EuclideanSpace ℝ ι,
      basketCallPrice w K r vol Sigma τ x + ⟪y - x, g⟫ ≤ basketCallPrice w K r vol Sigma τ y := by
    intro y
    have hgrad : HasGradientAt (basketCallPrice w K r vol Sigma τ) g x :=
      hasFDerivAt_iff_hasGradientAt.mp hf'
    have hle := (convexOn_basketCallPrice hSigma w K r vol τ).inner_gradient_sub_le
      hgrad.differentiableAt y
    rw [hgrad.gradient, real_inner_comm] at hle; linarith
  have hbounds := mem_Icc_of_forall_subgradient_basketCallPrice hw hSigma hdiag hτ hsub i
  have hval : f' (EuclideanSpace.single i (1 : ℝ)) = g i := by
    rw [hg_repr, EuclideanSpace.inner_single_left]; simp
  rwa [hval]

/-- If `basketCallPrice` has gradient `g` at `x`, then `0 ≤ g i ∧ g i ≤ w i` for every `i`. -/
theorem gradient_bounds_of_hasGradientAt_basketCallPrice {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef) {vol : ι → ℝ}
    (hdiag : ∀ i, Sigma i i = vol i ^ 2) {τ : ℝ} (hτ : 0 ≤ τ)
    {K r : ℝ} {x g : EuclideanSpace ℝ ι}
    (hg : HasGradientAt (basketCallPrice w K r vol Sigma τ) g x) (i : ι) :
    0 ≤ g i ∧ g i ≤ w i := by
  have h := gradient_bounds_of_hasFDerivAt_basketCallPrice hw hSigma hdiag hτ hg.hasFDerivAt i
  simpa [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right] using h

/-- If asset `i` carries zero weight (`w i = 0`), every subgradient `g` of `basketCallPrice` has
vanishing `i`-th sensitivity `g i = 0`. -/
theorem subgradient_eq_zero_of_weight_zero {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef) {vol : ι → ℝ}
    (hdiag : ∀ j, Sigma j j = vol j ^ 2) {τ : ℝ} (hτ : 0 ≤ τ)
    {K r : ℝ} {x g : EuclideanSpace ℝ ι}
    (hg : g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun y ↦ (basketCallPrice w K r vol Sigma τ y : EReal)) x)
    {i : ι} (hwi : w i = 0) : g i = 0 := by
  have ⟨h0, h1⟩ := subgradient_bounds_of_basketCallPrice hw hSigma hdiag hτ hg i; linarith

/-! ### 4. Single-Coordinate Reductions and Two-Asset Black–Scholes PDE Operators -/

/-- If a spot vector `x` vanishes off a single coordinate `i₀`, the multi-asset basket call price
reduces identically to the single-asset risk-neutral call price of `w i₀ * x i₀`. -/
theorem basketCallPrice_eq_riskNeutralPrice_of_support_singleton {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosSemidef) {vol : ι → ℝ} {i₀ : ι} (hdiag : Sigma i₀ i₀ = vol i₀ ^ 2)
    (w : ι → ℝ) (K r τ : ℝ) {x : EuclideanSpace ℝ ι} (hx : ∀ i ≠ i₀, x i = 0) :
    basketCallPrice w K r vol Sigma τ x =
      riskNeutralPrice (fun s ↦ (s - K)⁺) (w i₀ * x i₀) r (vol i₀) τ := by
  have hpayoff : ∀ z : EuclideanSpace ℝ ι,
      basketCallPayoff w K r vol τ x z =
        (w i₀ * x i₀ * exp ((r - vol i₀ ^ 2 / 2) * τ + √τ * z i₀) - K)⁺ := fun z ↦ by
    rw [basketCallPayoff_def]
    have hsum : ∑ i, w i * basketTerminalSpot r vol τ x z i =
        w i₀ * basketTerminalSpot r vol τ x z i₀ :=
      Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [basketTerminalSpot_of_coord_zero (hx i hi),
        mul_zero]) (fun hi ↦ (hi (Finset.mem_univ i₀)).elim)
    rw [hsum, basketTerminalSpot_def, mul_assoc]
  rw [basketCallPrice_def, riskNeutralPrice_def]
  congr 1; simp_rw [hpayoff]
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hSigma
    (i := i₀)
  have hcont : Continuous
      (fun y : ℝ ↦ (w i₀ * x i₀ * exp ((r - vol i₀ ^ 2 / 2) * τ + √τ * y) - K)⁺) := by
    simp only [posPart_def]; fun_prop
  have heval : ∫ z : EuclideanSpace ℝ ι,
        (w i₀ * x i₀ * exp ((r - vol i₀ ^ 2 / 2) * τ + √τ * z i₀) - K)⁺
        ∂multivariateGaussian 0 Sigma =
      ∫ y : ℝ, (w i₀ * x i₀ * exp ((r - vol i₀ ^ 2 / 2) * τ + √τ * y) - K)⁺
        ∂gaussianReal 0 (Sigma i₀ i₀).toNNReal := by
    have hmap := integral_map (μ := multivariateGaussian 0 Sigma) hmp.measurable.aemeasurable
      hcont.aestronglyMeasurable
    rw [hmp.map_eq] at hmap; simpa only [PiLp.zero_apply] using hmap.symm
  rw [heval]
  have hlaw : (gaussianReal 0 1).map (fun u : ℝ ↦ vol i₀ * u) =
      gaussianReal 0 (Sigma i₀ i₀).toNNReal := by
    rw [gaussianReal_map_const_mul (vol i₀), mul_zero, mul_one]
    congr 1; ext; rw [Real.coe_toNNReal _ (hdiag ▸ sq_nonneg (vol i₀)), hdiag]; rfl
  rw [← hlaw, integral_map (by fun_prop) hcont.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [terminalSpot_def]; rw [show √τ * (vol i₀ * u) = vol i₀ * √τ * u by ring]

/-- If `x` vanishes off a single coordinate `i₀` with `0 ≤ w i₀ * x i₀`, `vol i₀ > 0`, `K > 0`,
and `τ ≥ 0`, then `basketCallPrice` agrees with `TauCeti.BlackScholes.callValue` (including at
`x i₀ = 0` and at maturity `τ = 0`). -/
theorem basketCallPrice_eq_callValue_of_support_singleton {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosSemidef) {vol : ι → ℝ} {i₀ : ι} (hdiag : Sigma i₀ i₀ = vol i₀ ^ 2)
    (hvol : 0 < vol i₀) {K : ℝ} (hK : 0 < K) {τ : ℝ} (hτ : 0 ≤ τ) (w : ι → ℝ) (r : ℝ)
    {x : EuclideanSpace ℝ ι} (hx0 : 0 ≤ w i₀ * x i₀) (hx : ∀ i ≠ i₀, x i = 0) :
    basketCallPrice w K r vol Sigma τ x = callValue (w i₀ * x i₀) r (vol i₀) K τ := by
  rw [basketCallPrice_eq_riskNeutralPrice_of_support_singleton hSigma hdiag w K r τ hx]
  rcases hx0.eq_or_lt with hzero | _
  · rw [← hzero, callValue_spot_zero hK.le, riskNeutralPrice_def]
    have hzero_int : (fun z : ℝ ↦ (terminalSpot 0 r (vol i₀) τ z - K)⁺) = fun _ ↦ 0 := by
      ext z; rw [terminalSpot_def, zero_mul, zero_sub, posPart_eq_zero]; linarith
    simp [hzero_int]
  · exact riskNeutralPrice_call_eq_callValue hvol hK hτ

end BasketDefs

section TwoAssetPDE

/-- Canonical `2 × 2` correlated covariance matrix with volatilities `σ₁, σ₂` and correlation `ρ`:
diagonal entries `σ₁ ^ 2, σ₂ ^ 2` and off-diagonal entries `ρ * σ₁ * σ₂`. -/
def basketCorrCovMatrix2 (σ₁ σ₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then σ₁ ^ 2 else σ₂ ^ 2) else ρ * σ₁ * σ₂

theorem basketCorrCovMatrix2_def (σ₁ σ₂ ρ : ℝ) :
    basketCorrCovMatrix2 σ₁ σ₂ ρ =
      Matrix.of fun i j ↦ if i = j then (if i = 0 then σ₁ ^ 2 else σ₂ ^ 2) else ρ * σ₁ * σ₂ := rfl

@[simp] theorem basketCorrCovMatrix2_apply_zero_zero (σ₁ σ₂ ρ : ℝ) :
    basketCorrCovMatrix2 σ₁ σ₂ ρ 0 0 = σ₁ ^ 2 := by simp [basketCorrCovMatrix2_def]

@[simp] theorem basketCorrCovMatrix2_apply_one_one (σ₁ σ₂ ρ : ℝ) :
    basketCorrCovMatrix2 σ₁ σ₂ ρ 1 1 = σ₂ ^ 2 := by simp [basketCorrCovMatrix2_def]

@[simp] theorem basketCorrCovMatrix2_apply_zero_one (σ₁ σ₂ ρ : ℝ) :
    basketCorrCovMatrix2 σ₁ σ₂ ρ 0 1 = ρ * σ₁ * σ₂ := by simp [basketCorrCovMatrix2_def]

@[simp] theorem basketCorrCovMatrix2_apply_one_zero (σ₁ σ₂ ρ : ℝ) :
    basketCorrCovMatrix2 σ₁ σ₂ ρ 1 0 = ρ * σ₁ * σ₂ := by simp [basketCorrCovMatrix2_def]

/-- The `2 × 2` correlated covariance matrix is positive semidefinite whenever `|ρ| ≤ 1`. -/
theorem posSemidef_basketCorrCovMatrix2 (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (basketCorrCovMatrix2 σ₁ σ₂ ρ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by
    ext i j; fin_cases i <;> fin_cases j <;> simp, fun v ↦ ?_⟩
  rw [show star v ⬝ᵥ basketCorrCovMatrix2 σ₁ σ₂ ρ *ᵥ v =
      (σ₁ * v 0 + ρ * σ₂ * v 1) ^ 2 + (1 - ρ ^ 2) * (σ₂ * v 1) ^ 2 by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
  have h1 : 0 ≤ 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 ≤ 1 := by
      simpa [sq_abs] using sq_le_sq' (by linarith [(abs_le.mp hρ).1]) (abs_le.mp hρ).2
    linarith
  positivity

/-- When `σ₁ ≠ 0`, `σ₂ ≠ 0`, and `1 < |ρ|`, the `2 × 2` matrix `basketCorrCovMatrix2 σ₁ σ₂ ρ` is not
positive semidefinite. -/
theorem not_posSemidef_basketCorrCovMatrix2 {σ₁ σ₂ ρ : ℝ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0)
    (hρ : 1 < |ρ|) : ¬ (basketCorrCovMatrix2 σ₁ σ₂ ρ).PosSemidef := by
  intro hpsd
  let s : ℝ := if 0 ≤ ρ then -1 else 1
  have hs_sq : s ^ 2 = 1 := by by_cases h : 0 ≤ ρ <;> simp [s, h]
  have hs_mul : ρ * s = -|ρ| := by
    by_cases h : 0 ≤ ρ
    · simp [s, h, abs_of_nonneg h]
    · push Not at h; simp [s, h.not_ge, abs_of_neg h]
  let v : Fin 2 → ℝ := ![σ₂, s * σ₁]
  have hnonneg : 0 ≤ star v ⬝ᵥ basketCorrCovMatrix2 σ₁ σ₂ ρ *ᵥ v :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
  have hval : star v ⬝ᵥ basketCorrCovMatrix2 σ₁ σ₂ ρ *ᵥ v = 2 * σ₁ ^ 2 * σ₂ ^ 2 * (1 - |ρ|) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
      basketCorrCovMatrix2_apply_zero_zero, basketCorrCovMatrix2_apply_zero_one,
      basketCorrCovMatrix2_apply_one_zero, basketCorrCovMatrix2_apply_one_one, v,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    calc σ₂ * (σ₁ ^ 2 * σ₂ + ρ * σ₁ * σ₂ * (s * σ₁)) +
          s * σ₁ * (ρ * σ₁ * σ₂ * σ₂ + σ₂ ^ 2 * (s * σ₁))
        = σ₁ ^ 2 * σ₂ ^ 2 * (1 + s ^ 2 + 2 * (ρ * s)) := by ring
      _ = 2 * σ₁ ^ 2 * σ₂ ^ 2 * (1 - |ρ|) := by rw [hs_sq, hs_mul]; ring
  rw [hval] at hnonneg
  have hpos : 0 < 2 * σ₁ ^ 2 * σ₂ ^ 2 := by positivity
  nlinarith

/-- Two-asset Black–Scholes PDE operator in calendar time `t`. -/
def bs2Operator (r σ₁ σ₂ ρ : ℝ) (U : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ :=
  deriv (fun u ↦ U u x y) t + r * x * deriv (fun s ↦ U t s y) x +
    r * y * deriv (fun s ↦ U t x s) y +
    σ₁ ^ 2 * x ^ 2 / 2 * deriv (deriv fun s ↦ U t s y) x +
    ρ * σ₁ * σ₂ * x * y * deriv (fun s ↦ deriv (fun v ↦ U t s v) y) x +
    σ₂ ^ 2 * y ^ 2 / 2 * deriv (deriv fun s ↦ U t x s) y - r * U t x y

theorem bs2Operator_def (r σ₁ σ₂ ρ : ℝ) (U : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    bs2Operator r σ₁ σ₂ ρ U t x y =
      deriv (fun u ↦ U u x y) t + r * x * deriv (fun s ↦ U t s y) x +
        r * y * deriv (fun s ↦ U t x s) y +
        σ₁ ^ 2 * x ^ 2 / 2 * deriv (deriv fun s ↦ U t s y) x +
        ρ * σ₁ * σ₂ * x * y * deriv (fun s ↦ deriv (fun v ↦ U t s v) y) x +
        σ₂ ^ 2 * y ^ 2 / 2 * deriv (deriv fun s ↦ U t x s) y - r * U t x y := rfl

/-- Time-reversed two-asset Black–Scholes convection–diffusion operator in maturity `τ`. -/
def bs2ReverseOperator (r σ₁ σ₂ ρ : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (τ x y : ℝ) : ℝ :=
  deriv (fun s ↦ u s x y) τ - r * x * deriv (fun s ↦ u τ s y) x -
    r * y * deriv (fun s ↦ u τ x s) y -
    σ₁ ^ 2 * x ^ 2 / 2 * deriv (deriv fun s ↦ u τ s y) x -
    ρ * σ₁ * σ₂ * x * y * deriv (fun s ↦ deriv (fun v ↦ u τ s v) y) x -
    σ₂ ^ 2 * y ^ 2 / 2 * deriv (deriv fun s ↦ u τ x s) y + r * u τ x y

theorem bs2ReverseOperator_def (r σ₁ σ₂ ρ : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (τ x y : ℝ) :
    bs2ReverseOperator r σ₁ σ₂ ρ u τ x y =
      deriv (fun s ↦ u s x y) τ - r * x * deriv (fun s ↦ u τ s y) x -
        r * y * deriv (fun s ↦ u τ x s) y -
        σ₁ ^ 2 * x ^ 2 / 2 * deriv (deriv fun s ↦ u τ s y) x -
        ρ * σ₁ * σ₂ * x * y * deriv (fun s ↦ deriv (fun v ↦ u τ s v) y) x -
        σ₂ ^ 2 * y ^ 2 / 2 * deriv (deriv fun s ↦ u τ x s) y + r * u τ x y := rfl

/-- Under time reversal `U(t, x, y) = u(T - t, x, y)`, the calendar-time two-asset Black–Scholes
operator is the negative of the time-reversed operator whenever `u(·, x, y)` is differentiable at
`T - t`. -/
theorem bs2Operator_comp_sub_eq_neg_bs2ReverseOperator (r σ₁ σ₂ ρ T t x y : ℝ)
    {u : ℝ → ℝ → ℝ → ℝ} (hu : DifferentiableAt ℝ (fun τ ↦ u τ x y) (T - t)) :
    bs2Operator r σ₁ σ₂ ρ (fun t' x' y' ↦ u (T - t') x' y') t x y =
      -bs2ReverseOperator r σ₁ σ₂ ρ u (T - t) x y := by
  have hdt : deriv (fun t' ↦ u (T - t') x y) t = -deriv (fun τ ↦ u τ x y) (T - t) :=
    (hu.hasDerivAt.comp_const_sub T t).deriv
  rw [bs2Operator_def, bs2ReverseOperator_def, hdt]; ring

private lemma deriv_callValue_mul {w x r σ K τ : ℝ} (hw : 0 < w) (hx : 0 < x)
    (hK : 0 < K) (hσ : σ ≠ 0) (hτ : 0 < τ) :
    deriv (fun s ↦ callValue (w * s) r σ K τ) x =
      w * deriv (fun s ↦ callValue s r σ K τ) (w * x) := by
  have hwx : 0 < w * x := mul_pos hw hx
  have hspot : (fun s ↦ callValue s r σ K τ) =ᶠ[𝓝 (w * x)] fun s ↦ callPrice s r σ K τ :=
    Eventually.mono (Ioi_mem_nhds hwx) fun _ hs ↦ callValue_of_pos hs hτ
  have hdP := (hasDerivAt_callPrice_spot (r := r) hwx hK hσ hτ).congr_of_eventuallyEq hspot
  have hmul : HasDerivAt (fun s : ℝ ↦ w * s) w x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul w
  have hcomp : HasDerivAt (fun s ↦ callValue (w * s) r σ K τ) _ x := hdP.comp x hmul
  rw [hcomp.deriv, hdP.deriv, mul_comm]

private lemma deriv_deriv_callValue_mul {w x r σ K τ : ℝ} (hw : 0 < w) (hx : 0 < x)
    (hK : 0 < K) (hσ : σ ≠ 0) (hτ : 0 < τ) :
    deriv (deriv fun s ↦ callValue (w * s) r σ K τ) x =
      w ^ 2 * deriv (deriv fun s ↦ callValue s r σ K τ) (w * x) := by
  have hwx : 0 < w * x := mul_pos hw hx
  have hspot : (fun s ↦ callValue s r σ K τ) =ᶠ[𝓝 (w * x)] fun s ↦ callPrice s r σ K τ :=
    Eventually.mono (Ioi_mem_nhds hwx) fun _ hs ↦ callValue_of_pos hs hτ
  have hderiv_ev : (deriv fun s ↦ callValue (w * s) r σ K τ) =ᶠ[𝓝 x]
      fun s ↦ w * deriv (fun u ↦ callValue u r σ K τ) (w * s) :=
    Eventually.mono (Ioi_mem_nhds hx) fun _ hs ↦ deriv_callValue_mul hw hs hK hσ hτ
  have hd2 := (hasDerivAt_deriv_callPrice_spot (r := r) hwx hK hσ hτ).congr_of_eventuallyEq
    hspot.deriv
  have hmul : HasDerivAt (fun s : ℝ ↦ w * s) w x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul w
  have hcomp : HasDerivAt (fun s ↦ w * deriv (fun u ↦ callValue u r σ K τ) (w * s)) _ x :=
    (hd2.comp x hmul).const_mul w
  rw [hderiv_ev.deriv_eq, hcomp.deriv, hd2.deriv]; ring

/-- The single-asset extended call `(t, x, y) ↦ callValue (w₁ * x) r σ₁ K (T - t)` satisfies the
two-asset Black–Scholes PDE identically for `w₁ > 0`, `x > 0`, `K > 0`, `σ₁ ≠ 0`, `t < T`. -/
theorem bs2Operator_of_singleAsset_fst {w₁ x r σ₁ σ₂ ρ K T t : ℝ} (y : ℝ)
    (hw₁ : 0 < w₁) (hx : 0 < x) (hK : 0 < K) (hσ₁ : σ₁ ≠ 0) (ht : t < T) :
    bs2Operator r σ₁ σ₂ ρ (fun u s _ ↦ callValue (w₁ * s) r σ₁ K (T - u)) t x y = 0 := by
  have hτ : 0 < T - t := sub_pos.2 ht
  rw [bs2Operator_def]; simp only [deriv_const', deriv_const, mul_zero, add_zero]
  rw [deriv_callValue_mul hw₁ hx hK hσ₁ hτ, deriv_deriv_callValue_mul hw₁ hx hK hσ₁ hτ]
  linear_combination callValue_pde (r := r) (σ := σ₁) (mul_pos hw₁ hx) hK ht

/-- The single-asset extended call `(t, x, y) ↦ callValue (w₂ * y) r σ₂ K (T - t)` satisfies the
two-asset Black–Scholes PDE identically for `w₂ > 0`, `y > 0`, `K > 0`, `σ₂ ≠ 0`, `t < T`. -/
theorem bs2Operator_of_singleAsset_snd {w₂ y r σ₁ σ₂ ρ K T t : ℝ} (x : ℝ)
    (hw₂ : 0 < w₂) (hy : 0 < y) (hK : 0 < K) (hσ₂ : σ₂ ≠ 0) (ht : t < T) :
    bs2Operator r σ₁ σ₂ ρ (fun u _ v ↦ callValue (w₂ * v) r σ₂ K (T - u)) t x y = 0 := by
  have hτ : 0 < T - t := sub_pos.2 ht
  rw [bs2Operator_def]; simp only [deriv_const', deriv_const, mul_zero, add_zero]
  rw [deriv_callValue_mul hw₂ hy hK hσ₂ hτ, deriv_deriv_callValue_mul hw₂ hy hK hσ₂ hτ]
  linear_combination callValue_pde (r := r) (σ := σ₂) (mul_pos hw₂ hy) hK ht

/-- Axis boundary reduction on `Fin 2` at `x 1 = 0`: the two-asset basket call price reduces to
the single-asset Black–Scholes call `callValue (w 0 * x 0) r (vol 0) K τ`. -/
theorem basketCallPrice_fin2_snd_zero {Sigma : Matrix (Fin 2) (Fin 2) ℝ}
    (hSigma : Sigma.PosSemidef) {vol : Fin 2 → ℝ} (hdiag0 : Sigma 0 0 = vol 0 ^ 2)
    (hvol0 : 0 < vol 0) {K : ℝ} (hK : 0 < K) {τ : ℝ} (hτ : 0 ≤ τ)
    (w : Fin 2 → ℝ) (r : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 ≤ w 0 * x 0) (hx1 : x 1 = 0) :
    basketCallPrice w K r vol Sigma τ x = callValue (w 0 * x 0) r (vol 0) K τ :=
  basketCallPrice_eq_callValue_of_support_singleton hSigma hdiag0 hvol0 hK hτ w r hx0 fun i hi ↦ by
    fin_cases i
    · exact (hi rfl).elim
    · exact hx1

/-- Axis boundary reduction on `Fin 2` at `x 0 = 0`: the two-asset basket call price reduces to
the single-asset Black–Scholes call `callValue (w 1 * x 1) r (vol 1) K τ`. -/
theorem basketCallPrice_fin2_fst_zero {Sigma : Matrix (Fin 2) (Fin 2) ℝ}
    (hSigma : Sigma.PosSemidef) {vol : Fin 2 → ℝ} (hdiag1 : Sigma 1 1 = vol 1 ^ 2)
    (hvol1 : 0 < vol 1) {K : ℝ} (hK : 0 < K) {τ : ℝ} (hτ : 0 ≤ τ)
    (w : Fin 2 → ℝ) (r : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx1 : 0 ≤ w 1 * x 1) (hx0 : x 0 = 0) :
    basketCallPrice w K r vol Sigma τ x = callValue (w 1 * x 1) r (vol 1) K τ :=
  basketCallPrice_eq_callValue_of_support_singleton hSigma hdiag1 hvol1 hK hτ w r hx1 fun i hi ↦ by
    fin_cases i
    · exact hx0
    · exact (hi rfl).elim

end TwoAssetPDE

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Positive non-vacuity witness on the `[Nontrivial]` space `EuclideanSpace ℝ (Fin 2)`: an
explicit correlated `2 × 2` PSD covariance matrix (`ρ = 1 / 2`) with positive weights, volatilities,
and maturity exhibits convexity, the exact Lipschitz bound, and strict positivity of
`basketCallPrice`. -/
theorem exists_basketCallPrice_fin2_witness :
    ∃ (w vol : Fin 2 → ℝ) (Sigma : Matrix (Fin 2) (Fin 2) ℝ) (K r τ : ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 < w i) ∧ (∀ i, 0 < vol i) ∧ 0 < τ ∧ Sigma.PosSemidef ∧
        (∀ i, Sigma i i = vol i ^ 2) ∧ ConvexOn ℝ univ (basketCallPrice w K r vol Sigma τ) ∧
        (∀ u v, |basketCallPrice w K r vol Sigma τ u - basketCallPrice w K r vol Sigma τ v| ≤
          ∑ i, w i * |u i - v i|) ∧ 0 < basketCallPrice w K r vol Sigma τ x := by
  let w : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  let vol : Fin 2 → ℝ := fun _ ↦ 1
  let Sigma : Matrix (Fin 2) (Fin 2) ℝ := basketCorrCovMatrix2 1 1 (1 / 2)
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  have hSigma : Sigma.PosSemidef := posSemidef_basketCorrCovMatrix2 1 1 (by norm_num)
  have hdiag : ∀ i : Fin 2, Sigma i i = vol i ^ 2 := fun i ↦ by fin_cases i <;> simp [Sigma, vol]
  have hw_pos : ∀ i : Fin 2, 0 < w i := fun _ ↦ by norm_num [w]
  refine ⟨w, vol, Sigma, 1, 0, 1, x, hw_pos, fun _ ↦ by norm_num [vol], by norm_num, hSigma, hdiag,
    convexOn_basketCallPrice hSigma w 1 0 vol 1,
    fun u v ↦ abs_basketCallPrice_sub_le (fun i ↦ (hw_pos i).le) hSigma hdiag zero_le_one 1 0 u v,
    ?_⟩
  have hlow := basketCallPrice_intrinsic_le hSigma hdiag zero_le_one w 1 0 x
  have hval : ((∑ i : Fin 2, w i * x i) - 1 * exp (-(0 : ℝ) * 1))⁺ = 1 := by
    simp [Fin.sum_univ_two, w, x]
  linarith

/-- Sharpness witness for nonnegativity of basket weights: on `Fin 2`, a negative weight breaks
coordinatewise monotonicity of `basketCallPrice`. -/
theorem exists_neg_weight_not_monotone_basketCallPrice :
    ∃ (w vol : Fin 2 → ℝ) (Sigma : Matrix (Fin 2) (Fin 2) ℝ) (K r τ : ℝ)
      (x y : EuclideanSpace ℝ (Fin 2)),
      Sigma.PosSemidef ∧ (∀ i, x i ≤ y i) ∧
        basketCallPrice w K r vol Sigma τ y < basketCallPrice w K r vol Sigma τ x := by
  let w : Fin 2 → ℝ := ![-1, 1]
  let vol : Fin 2 → ℝ := fun _ ↦ 1
  let Sigma : Matrix (Fin 2) (Fin 2) ℝ := basketCorrCovMatrix2 1 1 (1 / 2)
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  refine ⟨w, vol, Sigma, 0, 0, 0, x, y, posSemidef_basketCorrCovMatrix2 1 1 (by norm_num),
    fun i ↦ by fin_cases i <;> simp [x, y],
    by simp [basketCallPrice_zero, Fin.sum_univ_two, w, x, y]⟩

/-- Sharpness witness for positive semidefiniteness of `Sigma`: when `Sigma` matches the diagonal
variances `Sigma i i = (vol i) ^ 2` yet fails `Sigma.PosSemidef` (`ρ = 2` on `Fin 2`), the
risk-neutral forward expectation identity `∫ z, S_i(z) = x_i * exp (r * τ)` fails. -/
theorem exists_not_posSemidef_integral_basketTerminalSpot_ne :
    ∃ (vol : Fin 2 → ℝ) (Sigma : Matrix (Fin 2) (Fin 2) ℝ) (r τ : ℝ)
      (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      ¬ Sigma.PosSemidef ∧ (∀ j, Sigma j j = vol j ^ 2) ∧ 0 ≤ τ ∧
        ∫ z, basketTerminalSpot r vol τ x z i ∂multivariateGaussian 0 Sigma ≠
          x i * exp (r * τ) := by
  let vol : Fin 2 → ℝ := fun _ ↦ 1
  let Sigma : Matrix (Fin 2) (Fin 2) ℝ := basketCorrCovMatrix2 1 1 2
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hnotpsd : ¬ Sigma.PosSemidef :=
    not_posSemidef_basketCorrCovMatrix2 one_ne_zero one_ne_zero (by norm_num)
  refine ⟨vol, Sigma, 0, 1, x, 0, hnotpsd, fun j ↦ by fin_cases j <;> simp [Sigma, vol],
    zero_le_one, ?_⟩
  rw [multivariateGaussian_of_not_posSemidef 0 hnotpsd, integral_dirac]
  simp only [basketTerminalSpot_def, PiLp.zero_apply, mul_zero, add_zero, zero_sub, mul_one,
    vol, x, one_pow, exp_zero, Matrix.cons_val_zero]
  exact ne_of_lt (by simp [Real.exp_lt_one_iff])

end Witnesses

end ProbabilityTheory
