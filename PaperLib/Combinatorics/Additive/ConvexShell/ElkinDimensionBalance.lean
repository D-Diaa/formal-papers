module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension-Width Optimization and First-Moment Balance for Elkin's Thin Annulus

## Overview

In 1946, F. A. Behrend constructed subsets of `{1, ..., N}` avoiding nontrivial three-term
arithmetic progressions of size at least `c * N * (log N) ^ (-1 / 4) * 2 ^ (-2 * √(2 * log₂ N))`
by intersecting the integer grid with a single Euclidean sphere in dimension `d ≈ √(2 * log₂ N)`.
In 2010/2011, M. Elkin improved Behrend's bound by an unbounded factor of `√(log N)`, achieving
cardinality at least `c * N * (log N) ^ (1 / 4) * 2 ^ (-2 * √(2 * log₂ N))` via a thin spherical
annulus of normalized radial thickness `δ ≈ (d / 400) * N ^ (-2 / d)`, subsequently streamlined via
a torus averaging argument by B. Green and J. Wolf (2010).

This module develops the complete real-analytic optimization, integer-dimension rounding control,
base-`2` exponential bridge, polynomial-factor comparison against Behrend's barrier, torus box
density lower bound, and master first-moment balance inequality underlying Elkin's thin spherical
annulus theorem.

## Main results

* **Constants and optimal dimension schedule**:
  `elkinConst`, `elkinConst_def`, `elkinConst_pos`, `elkinConst_nonneg`, `elkinConst_ne_zero`,
  `elkinConst_lt_one`, `elkinConst_le_first_moment_coeff`,
  `elkinDim`, `elkinDim_def`, `elkinDim_zero`, `elkinDim_one`, `elkinDim_two`, `elkinDim_three`,
  `elkinDim_four`, `elkinDim_eight`, `elkinDim_sixteen`, `elkinDim_sixty_four`,
  `elkinDim_two_pow_two_mul_sq`, `two_le_elkinDim`, `one_le_elkinDim`, `elkinDim_pos`,
  `cast_elkinDim_pos`, `sqrt_cast_elkinDim_pos`, `elkinDim_mono`, `elkinDim_le_elkinDim`,
  `sqrt_two_mul_log_div_log_two_le_elkinDim`, `elkinDim_eq_ceil_of_four_le`,
  `elkinDim_lt_sqrt_add_one`, `elkinDim_le_three_mul_sqrt_log`, `exists_elkinDim_ge`.
* **Thin annulus width ratio** (parameterized by `c ≥ 0` and specialized at `c = 1 / 400`):
  `elkinWidthRatioOf`, `elkinWidthRatio`, `elkinWidthRatio_def`,
  `elkinWidthRatio_eq_elkinWidthRatioOf`, `elkinWidthRatioOf_zero`, `elkinWidthRatio_zero`,
  `elkinWidthRatio_one`, `elkinWidthRatio_two`, `elkinWidthRatio_four`,
  `elkinWidthRatioOf_nonneg`, `elkinWidthRatio_nonneg`, `elkinWidthRatioOf_pos`,
  `elkinWidthRatio_pos`, `elkinWidthRatioOf_div_sqrt_eq`, `elkinWidthRatio_div_sqrt_eq`,
  `sqrt_elkinDim_le_two_mul_rpow`, `elkinWidthRatioOf_le_two_mul_sqrt`,
  `elkinWidthRatioOf_div_sqrt_le`, `elkinWidthRatio_le_two_mul_sqrt`,
  `elkinWidthRatio_div_sqrt_le_two`.
* **Natural and base-`2` subexponential factors**:
  `elkinExpFactor`, `elkinExpFactor_def`, `elkinExpFactor_zero`, `elkinExpFactor_one`,
  `elkinExpFactor_pos`, `elkinExpFactor_le_one`, `elkinExpFactor_lt_one`, `elkinExpFactor_anti`,
  `elkinBaseTwoFactor`, `elkinBaseTwoFactor_def`, `elkinBaseTwoFactor_zero`,
  `elkinBaseTwoFactor_one`, `elkinBaseTwoFactor_four`, `elkinExpFactor_four`,
  `elkinBaseTwoFactor_two_pow_two_mul_sq`, `elkinExpFactor_two_pow_two_mul_sq`,
  `elkinExpFactor_eq_elkinBaseTwoFactor`, `elkinBaseTwoFactor_pos`, `elkinBaseTwoFactor_le_one`,
  `elkinBaseTwoFactor_lt_one`, `elkinBaseTwoFactor_anti`.
* **Polynomial prefactors and `√(log N)` separation over Behrend**:
  `elkinPolyFactor`, `elkinPolyFactor_def`, `elkinPolyFactor_zero`, `elkinPolyFactor_one`,
  `elkinPolyFactor_nonneg`, `elkinPolyFactor_pos`, `elkinPolyFactor_eq_sqrt_sqrt_log`,
  `elkinPolyFactor_pow_four`, `elkinPolyFactor_mono`, `elkinPolyFactor_le_sqrt_elkinDim`,
  `behrendPolyFactor`, `behrendPolyFactor_def`, `behrendPolyFactor_zero`, `behrendPolyFactor_one`,
  `behrendPolyFactor_nonneg`, `behrendPolyFactor_pos`, `behrendPolyFactor_anti_on`,
  `elkinPolyFactor_mul_behrendPolyFactor`, `behrendPolyFactor_eq_inv_elkinPolyFactor`,
  `elkinPolyFactor_eq_sqrt_log_mul_behrend`, `exists_threshold_elkin_gt_mul_barrier_of`,
  `exists_threshold_elkin_gt_mul_barrier`, `exists_threshold_elkin_gt_mul_behrend_of`,
  `exists_threshold_elkin_gt_mul_behrend`.
* **Half-modulus torus density and dimension-balance exponent optimization**:
  `half_torus_ratio_pos`, `half_torus_ratio_lt_half_pow`, `half_torus_ratio_pow_ge`,
  `dim_balance_am_gm_lower`, `dim_balance_exponent_eq`, `dim_balance_exponent_le`,
  `half_pow_mul_rpow_ge_half_mul_elkinExpFactor`.
* **Master first-moment balance and small-`N` singleton regime**:
  `elkin_master_first_moment_of_ge`, `elkin_master_first_moment_baseTwo_of_ge`,
  `elkin_master_first_moment_ge`, `elkin_master_first_moment_baseTwo_ge`,
  `elkin_bound_pos`, `elkin_bound_le_one_of_le_three`, `elkin_baseTwo_bound_le_one_of_le_three`.

## References

* M. Elkin (2011), *An improved construction of progression-free sets*, Israel J. Math. 184,
  93–128.
* B. Green and J. Wolf (2010), *A note on Elkin's improvement of Behrend's construction*, in
  *Additive Number Theory: Festschrift in Honor of Melvyn B. Nathanson*, Springer, New York,
  pp. 141–144.
* F. A. Behrend (1946), *On sets of integers which contain no three terms in arithmetical
  progression*, Proc. Nat. Acad. Sci. USA 32, 331–332.
-/

namespace Additive.ConvexShell.ElkinDimensionBalance

/-! ### 1. Numerical bounds on logarithms, exponentials, and the Elkin constant -/

/-- Positivity of `Real.log 2`. -/
private lemma log_two_pos' : 0 < Real.log 2 :=
  Real.log_pos one_lt_two

/-- Nonnegativity of `Real.log 2`. -/
private lemma log_two_nonneg' : 0 ≤ Real.log 2 :=
  log_two_pos'.le

/-- Explicit lower bound `1 / 2 < Real.log 2`. -/
private lemma log_two_gt_half : (1 : ℝ) / 2 < Real.log 2 := by
  have h : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  linarith

/-- Explicit upper bound `Real.log 2 < 1`. -/
private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  linarith

/-- Positivity of `Real.sqrt (2 * Real.log 2)`. -/
private lemma sqrt_two_log_two_pos : 0 < Real.sqrt (2 * Real.log 2) := by
  apply Real.sqrt_pos.mpr
  linarith [log_two_pos']

/-- Strict upper bound `Real.exp (1 / 2) < 2`, derived from `(Real.exp (1 / 2)) ^ 2 = Real.exp 1`
and `Real.exp 1 < 3 < 4`. -/
private lemma exp_half_lt_two : Real.exp ((1 : ℝ) / 2) < 2 := by
  have hexp_pos : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
  have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hlt4 : (Real.exp ((1 : ℝ) / 2)) ^ 2 < 4 := by
    rw [hsq]
    linarith [Real.exp_one_lt_d9]
  by_contra! hge
  have hge4 : 4 ≤ (Real.exp ((1 : ℝ) / 2)) ^ 2 := by
    nlinarith
  linarith

/-- For every natural number `N : ℕ`, `0 ≤ Real.log (N : ℝ)` under `Real.log 0 = 0`. -/
private lemma log_natCast_nonneg (N : ℕ) : 0 ≤ Real.log (N : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have h1 : (1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    exact Real.log_nonneg h1

/-- For every natural number `N ≥ 2`, `0 < Real.log (N : ℝ)`. -/
private lemma log_natCast_pos {N : ℕ} (hN : 2 ≤ N) : 0 < Real.log (N : ℝ) := by
  have h1 : (1 : ℝ) < (N : ℝ) := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  exact Real.log_pos h1

/-- Concrete numerical constant `1 / 50000` instantiating the quantitative Elkin lower bound for
shell density `3 / 32` and width constant `1 / 400`. -/
@[expose]
public noncomputable def elkinConst : ℝ :=
  1 / 50000

/-- Definitional unfolding of `elkinConst`. -/
public theorem elkinConst_def : elkinConst = 1 / 50000 :=
  rfl

/-- Strict positivity of `elkinConst`. -/
public theorem elkinConst_pos : 0 < elkinConst := by
  rw [elkinConst_def]
  norm_num

/-- Nonnegativity of `elkinConst`. -/
public theorem elkinConst_nonneg : 0 ≤ elkinConst :=
  elkinConst_pos.le

/-- Nonvanishing of `elkinConst`. -/
public theorem elkinConst_ne_zero : elkinConst ≠ 0 :=
  elkinConst_pos.ne'

/-- `elkinConst` is strictly less than `1`. -/
public theorem elkinConst_lt_one : elkinConst < 1 := by
  rw [elkinConst_def]
  norm_num

/-- Numerical dominance inequality comparing `elkinConst = 1 / 50000` against the combined
first-moment product constant `(3 / 32) * (1 / 400) * (1 / 2) * (1 / 2) = 3 / 51200`. -/
public theorem elkinConst_le_first_moment_coeff :
    elkinConst ≤ ((3 : ℝ) / 32) * (1 / 400) * (1 / 2) * (1 / 2) := by
  rw [elkinConst_def]
  norm_num

/-! ### 2. Optimal spherical-annulus dimension schedule `elkinDim` -/

/-- Optimal Euclidean dimension `d(N) = max 2 ⌈√(2 log N / log 2)⌉₊` for Elkin's thin spherical
annulus construction on `{1, ..., N}`. -/
@[expose]
public noncomputable def elkinDim (N : ℕ) : ℕ :=
  max 2 (Nat.ceil (Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2)))

/-- Definitional unfolding of `elkinDim`. -/
public theorem elkinDim_def (N : ℕ) :
    elkinDim N = max 2 (Nat.ceil (Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2))) :=
  rfl

/-- Evaluation of `elkinDim` at `N = 0` under `Real.log 0 = 0`. -/
@[scoped simp]
public theorem elkinDim_zero : elkinDim 0 = 2 := by
  simp [elkinDim]

/-- Evaluation of `elkinDim` at `N = 1`. -/
@[scoped simp]
public theorem elkinDim_one : elkinDim 1 = 2 := by
  simp [elkinDim]

/-- Helper identifying `⌈√x⌉₊ = k` from `(k - 1 : ℝ) ^ 2 < x` and `x ≤ (k : ℝ) ^ 2` when `k ≥ 1`. -/
private lemma ceil_sqrt_eq_of_sq_bounds {x : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hlo : ((k - 1 : ℕ) : ℝ) ^ 2 < x) (hhi : x ≤ (k : ℝ) ^ 2) :
    Nat.ceil (Real.sqrt x) = k := by
  have hx_nonneg : 0 ≤ x := le_of_lt (lt_of_le_of_lt (sq_nonneg _) hlo)
  rw [Nat.ceil_eq_iff (Nat.one_le_iff_ne_zero.mp hk)]
  constructor
  · have h1 : ((k - 1 : ℕ) : ℝ) = Real.sqrt (((k - 1 : ℕ) : ℝ) ^ 2) :=
      (Real.sqrt_sq (Nat.cast_nonneg _)).symm
    rw [h1]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlo
  · have h2 : (k : ℝ) = Real.sqrt ((k : ℝ) ^ 2) :=
      (Real.sqrt_sq (Nat.cast_nonneg _)).symm
    rw [h2]
    exact Real.sqrt_le_sqrt hhi

/-- Closed-form helper for dyadic powers `N = 2 ^ m`: if `2 ≤ k`, `(k - 1) ^ 2 < 2 * m`, and
`2 * m ≤ k ^ 2`, then `elkinDim (2 ^ m) = k`. -/
private lemma elkinDim_two_pow_of_sq_bounds {m k : ℕ} (hk : 2 ≤ k)
    (hlo : (k - 1) ^ 2 < 2 * m) (hhi : 2 * m ≤ k ^ 2) :
    elkinDim (2 ^ m) = k := by
  rw [elkinDim_def]
  have hlog_ne : Real.log 2 ≠ 0 := log_two_pos'.ne'
  have hdiv : 2 * Real.log ((2 ^ m : ℕ) : ℝ) / Real.log 2 = ((2 * m : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    field_simp [hlog_ne]
  rw [hdiv]
  have hceil : Nat.ceil (Real.sqrt ((2 * m : ℕ) : ℝ)) = k := by
    apply ceil_sqrt_eq_of_sq_bounds (by omega : 1 ≤ k)
    · exact_mod_cast hlo
    · exact_mod_cast hhi
  rw [hceil]
  exact max_eq_right hk

/-- Evaluation of `elkinDim` at `N = 2`. -/
@[scoped simp]
public theorem elkinDim_two : elkinDim 2 = 2 := by
  simpa using elkinDim_two_pow_of_sq_bounds (m := 1) (k := 2) (by decide) (by decide) (by decide)

/-- Evaluation of `elkinDim` at `N = 3`. -/
public theorem elkinDim_three : elkinDim 3 = 2 := by
  rw [elkinDim_def]
  have hlog2_gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog3_gt : 1.0986122885 < Real.log 3 := Real.log_three_gt_d9
  have hlog3_lt : Real.log 3 < 1.0986122888 := Real.log_three_lt_d9
  have hlog2_pos : 0 < Real.log 2 := log_two_pos'
  have hceil : Nat.ceil (Real.sqrt (2 * Real.log ((3 : ℕ) : ℝ) / Real.log 2)) = 2 := by
    apply ceil_sqrt_eq_of_sq_bounds (by decide : 1 ≤ 2)
    · push_cast
      rw [lt_div_iff₀ hlog2_pos]
      nlinarith
    · push_cast
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
  rw [hceil]
  exact max_self 2

/-- Evaluation of `elkinDim` at `N = 4`. -/
@[scoped simp]
public theorem elkinDim_four : elkinDim 4 = 2 :=
  elkinDim_two_pow_of_sq_bounds (m := 2) (k := 2) (by decide) (by decide) (by decide)

/-- Evaluation of `elkinDim` at `N = 8`, the first power of `2` where `elkinDim` exceeds `2`. -/
public theorem elkinDim_eight : elkinDim 8 = 3 :=
  elkinDim_two_pow_of_sq_bounds (m := 3) (k := 3) (by decide) (by decide) (by decide)

/-- Evaluation of `elkinDim` at `N = 16`. -/
public theorem elkinDim_sixteen : elkinDim 16 = 3 :=
  elkinDim_two_pow_of_sq_bounds (m := 4) (k := 3) (by decide) (by decide) (by decide)

/-- Evaluation of `elkinDim` at `N = 64`. -/
public theorem elkinDim_sixty_four : elkinDim 64 = 4 :=
  elkinDim_two_pow_of_sq_bounds (m := 6) (k := 4) (by decide) (by decide) (by decide)

/-- Exact closed-form evaluation along the dyadic quadratic sequence `N = 2 ^ (2 * k ^ 2)`:
for every `k ≥ 1`, `elkinDim (2 ^ (2 * k ^ 2)) = 2 * k`. -/
public theorem elkinDim_two_pow_two_mul_sq {k : ℕ} (hk : 1 ≤ k) :
    elkinDim (2 ^ (2 * k ^ 2)) = 2 * k := by
  apply elkinDim_two_pow_of_sq_bounds (by omega : 2 ≤ 2 * k)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hsub]
    have hgap : (2 * m + 1) ^ 2 + (4 * m + 3) = 2 * (2 * (m + 1) ^ 2) := by ring
    omega
  · have heq : 2 * (2 * k ^ 2) = (2 * k) ^ 2 := by ring
    exact heq.le

/-- Uniform lower bound `2 ≤ elkinDim N` for every `N : ℕ`. -/
public theorem two_le_elkinDim (N : ℕ) : 2 ≤ elkinDim N :=
  le_max_left 2 _

/-- Uniform lower bound `1 ≤ elkinDim N` for every `N : ℕ`. -/
public theorem one_le_elkinDim (N : ℕ) : 1 ≤ elkinDim N :=
  le_trans (by decide : 1 ≤ 2) (two_le_elkinDim N)

/-- Strict positivity `0 < elkinDim N` in `ℕ` for every `N : ℕ`. -/
public theorem elkinDim_pos (N : ℕ) : 0 < elkinDim N :=
  lt_of_lt_of_le (by decide : 0 < 2) (two_le_elkinDim N)

/-- Strict positivity `0 < (elkinDim N : ℝ)` in `ℝ` for every `N : ℕ`. -/
public theorem cast_elkinDim_pos (N : ℕ) : 0 < (elkinDim N : ℝ) := by
  exact_mod_cast elkinDim_pos N

/-- Strict positivity `0 < Real.sqrt (elkinDim N : ℝ)` for every `N : ℕ`. -/
public theorem sqrt_cast_elkinDim_pos (N : ℕ) : 0 < Real.sqrt (elkinDim N : ℝ) :=
  Real.sqrt_pos.mpr (cast_elkinDim_pos N)

/-- `elkinDim` is monotone on all of `ℕ`. -/
public theorem elkinDim_mono : Monotone elkinDim := by
  intro M N hMN
  rcases eq_or_ne M 0 with rfl | hM0
  · rw [elkinDim_zero]
    exact two_le_elkinDim N
  · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hMN_real : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
    have hlog_le : Real.log (M : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hM_pos hMN_real
    have hdiv_le :
        2 * Real.log (M : ℝ) / Real.log 2 ≤ 2 * Real.log (N : ℝ) / Real.log 2 := by
      apply div_le_div_of_nonneg_right _ log_two_nonneg'
      linarith
    have hsqrt_le :
        Real.sqrt (2 * Real.log (M : ℝ) / Real.log 2) ≤
          Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2) :=
      Real.sqrt_le_sqrt hdiv_le
    exact max_le_max_left 2 (Nat.ceil_mono hsqrt_le)

/-- Pointwise monotonicity wrapper for `elkinDim`. -/
public theorem elkinDim_le_elkinDim {M N : ℕ} (hMN : M ≤ N) : elkinDim M ≤ elkinDim N :=
  elkinDim_mono hMN

/-- The unrounded optimal dimension `√(2 log N / log 2)` never exceeds `elkinDim N`. -/
public theorem sqrt_two_mul_log_div_log_two_le_elkinDim (N : ℕ) :
    Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2) ≤ (elkinDim N : ℝ) := by
  calc
    Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2)
      ≤ (Nat.ceil (Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2)) : ℝ) := Nat.le_ceil _
    _ ≤ (elkinDim N : ℝ) := by
      exact_mod_cast le_max_right 2 _

/-- Helper: for `N ≥ 4`, the unrounded optimal dimension satisfies
`2 ≤ Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2)`. -/
private lemma two_le_sqrt_two_mul_log_div_log_two {N : ℕ} (hN : 4 ≤ N) :
    2 ≤ Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2) := by
  have h4N : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_ge : 2 * Real.log 2 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_four_eq]
    exact Real.log_le_log (by norm_num) h4N
  have hdiv_ge : (2 : ℝ) ^ 2 ≤ 2 * Real.log (N : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ log_two_pos']
    linarith
  calc
    (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq zero_le_two).symm
    _ ≤ Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2) := Real.sqrt_le_sqrt hdiv_ge

/-- Once `N ≥ 4`, the floor clamp `max 2` is inactive and
`elkinDim N = Nat.ceil (Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2))`. -/
public theorem elkinDim_eq_ceil_of_four_le {N : ℕ} (hN : 4 ≤ N) :
    elkinDim N = Nat.ceil (Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2)) := by
  rw [elkinDim_def]
  apply max_eq_right
  have h2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2) :=
    two_le_sqrt_two_mul_log_div_log_two hN
  have hceil2 : 2 = Nat.ceil (2 : ℝ) := by
    simp
  rw [hceil2]
  exact Nat.ceil_mono h2

/-- Ceiling upper bound `(elkinDim N : ℝ) < √(2 log N / log 2) + 1` for every `N ≥ 4`. -/
public theorem elkinDim_lt_sqrt_add_one {N : ℕ} (hN : 4 ≤ N) :
    (elkinDim N : ℝ) < Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2) + 1 := by
  rw [elkinDim_eq_ceil_of_four_le hN]
  apply Nat.ceil_lt_add_one
  exact Real.sqrt_nonneg _

/-- Explicit `O(√(log N))` upper bound `(elkinDim N : ℝ) ≤ 3 * Real.sqrt (Real.log (N : ℝ))`
for every `N ≥ 4`. -/
public theorem elkinDim_le_three_mul_sqrt_log {N : ℕ} (hN : 4 ≤ N) :
    (elkinDim N : ℝ) ≤ 3 * Real.sqrt (Real.log (N : ℝ)) := by
  set x := Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2)
  have hx2 : 2 ≤ x := two_le_sqrt_two_mul_log_div_log_two hN
  have hlt : (elkinDim N : ℝ) < x + 1 := elkinDim_lt_sqrt_add_one hN
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := log_natCast_nonneg N
  have hx_le : x ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by
    have h1 : 2 * Real.log (N : ℝ) / Real.log 2 ≤ (2 * Real.sqrt (Real.log (N : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hlog_nonneg, div_le_iff₀ log_two_pos']
      have hlog2 : (1 : ℝ) / 2 < Real.log 2 := log_two_gt_half
      nlinarith
    calc
      x ≤ Real.sqrt ((2 * Real.sqrt (Real.log (N : ℝ))) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 2 * Real.sqrt (Real.log (N : ℝ)) := by
        apply Real.sqrt_sq
        positivity
  have h32 : x + 1 ≤ (3 / 2 : ℝ) * x := by
    linarith
  calc
    (elkinDim N : ℝ) ≤ x + 1 := hlt.le
    _ ≤ (3 / 2 : ℝ) * x := h32
    _ ≤ (3 / 2 : ℝ) * (2 * Real.sqrt (Real.log (N : ℝ))) := by
      nlinarith
    _ = 3 * Real.sqrt (Real.log (N : ℝ)) := by
      ring

/-- Unboundedness of `elkinDim`: for every target dimension `D : ℕ`, there exists `N : ℕ` with
`D ≤ elkinDim N`. -/
public theorem exists_elkinDim_ge (D : ℕ) : ∃ N : ℕ, D ≤ elkinDim N := by
  refine ⟨2 ^ (2 * (D + 1) ^ 2), ?_⟩
  have hk : 1 ≤ D + 1 := Nat.succ_le_succ (Nat.zero_le D)
  rw [elkinDim_two_pow_two_mul_sq hk]
  omega

/-! ### 3. Thin spherical-annulus radial width ratio -/

/-- Parameterized normalized radial shell width `δ_c(N) = c * d(N) * N ^ (-2 / d(N))` for a width
constant `c : ℝ` and optimal dimension `d(N) = elkinDim N`. -/
@[expose]
public noncomputable def elkinWidthRatioOf (c : ℝ) (N : ℕ) : ℝ :=
  c * (elkinDim N : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / (elkinDim N : ℝ))

/-- Normalized radial shell width parameter `δ(N) = (d(N) / 400) * N ^ (-2 / d(N))`, the
specialization of `elkinWidthRatioOf` at `c = 1 / 400`. -/
@[expose]
public noncomputable def elkinWidthRatio (N : ℕ) : ℝ :=
  ((elkinDim N : ℝ) / 400) * (N : ℝ) ^ (-(2 : ℝ) / (elkinDim N : ℝ))

/-- Definitional unfolding of `elkinWidthRatio`. -/
public theorem elkinWidthRatio_def (N : ℕ) :
    elkinWidthRatio N =
      ((elkinDim N : ℝ) / 400) * (N : ℝ) ^ (-(2 : ℝ) / (elkinDim N : ℝ)) :=
  rfl

/-- `elkinWidthRatio` is the `c = 1 / 400` specialization of `elkinWidthRatioOf`. -/
public theorem elkinWidthRatio_eq_elkinWidthRatioOf (N : ℕ) :
    elkinWidthRatio N = elkinWidthRatioOf (1 / 400) N := by
  rw [elkinWidthRatio_def, elkinWidthRatioOf]
  ring

/-- Evaluation of `elkinWidthRatioOf c` at `N = 0` under `(0 : ℝ) ^ (-1 : ℝ) = 0`. -/
public theorem elkinWidthRatioOf_zero (c : ℝ) : elkinWidthRatioOf c 0 = 0 := by
  rw [elkinWidthRatioOf, elkinDim_zero]
  push_cast
  have hpow : (0 : ℝ) ^ (-(2 : ℝ) / 2) = 0 := Real.zero_rpow (by norm_num)
  rw [hpow]
  ring

/-- Evaluation of `elkinWidthRatio` at `N = 0` under `(0 : ℝ) ^ (-1 : ℝ) = 0`. -/
@[scoped simp]
public theorem elkinWidthRatio_zero : elkinWidthRatio 0 = 0 := by
  rw [elkinWidthRatio_eq_elkinWidthRatioOf, elkinWidthRatioOf_zero]

/-- Evaluation of `elkinWidthRatio` at `N = 1`. -/
@[scoped simp]
public theorem elkinWidthRatio_one : elkinWidthRatio 1 = 1 / 200 := by
  rw [elkinWidthRatio_def, elkinDim_one]
  push_cast
  norm_num

/-- Evaluation of `elkinWidthRatio` at `N = 2`. -/
public theorem elkinWidthRatio_two : elkinWidthRatio 2 = 1 / 400 := by
  rw [elkinWidthRatio_def, elkinDim_two]
  push_cast
  have hexp : -(2 : ℝ) / 2 = -1 := by
    norm_num
  rw [hexp, Real.rpow_neg_one]
  norm_num

/-- Evaluation of `elkinWidthRatio` at `N = 4`. -/
public theorem elkinWidthRatio_four : elkinWidthRatio 4 = 1 / 800 := by
  rw [elkinWidthRatio_def, elkinDim_four]
  push_cast
  have hexp : -(2 : ℝ) / 2 = -1 := by
    norm_num
  rw [hexp, Real.rpow_neg_one]
  norm_num

/-- Nonnegativity of `elkinWidthRatioOf c N` for `c ≥ 0` and every `N : ℕ`. -/
public theorem elkinWidthRatioOf_nonneg {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    0 ≤ elkinWidthRatioOf c N := by
  rw [elkinWidthRatioOf]
  exact mul_nonneg (mul_nonneg hc (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Nonnegativity of `elkinWidthRatio N` for every `N : ℕ`. -/
public theorem elkinWidthRatio_nonneg (N : ℕ) : 0 ≤ elkinWidthRatio N := by
  rw [elkinWidthRatio_eq_elkinWidthRatioOf]
  exact elkinWidthRatioOf_nonneg (by norm_num) N

/-- Strict positivity of `elkinWidthRatioOf c N` for `c > 0` and every `N ≥ 1`. -/
public theorem elkinWidthRatioOf_pos {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N) :
    0 < elkinWidthRatioOf c N := by
  rw [elkinWidthRatioOf]
  have hd_pos : 0 < (elkinDim N : ℝ) := cast_elkinDim_pos N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  exact mul_pos (mul_pos hc hd_pos) (Real.rpow_pos_of_pos hN_pos _)

/-- Strict positivity of `elkinWidthRatio N` for every `N ≥ 1`. -/
public theorem elkinWidthRatio_pos {N : ℕ} (hN : 1 ≤ N) : 0 < elkinWidthRatio N := by
  rw [elkinWidthRatio_eq_elkinWidthRatioOf]
  exact elkinWidthRatioOf_pos (by norm_num) hN

/-- Algebraic simplification of `elkinWidthRatioOf c N / Real.sqrt (elkinDim N : ℝ)` cancelling
`Real.sqrt (elkinDim N : ℝ)` from the numerator factor `elkinDim N`. -/
public theorem elkinWidthRatioOf_div_sqrt_eq (c : ℝ) (N : ℕ) :
    elkinWidthRatioOf c N / Real.sqrt (elkinDim N : ℝ) =
      c * Real.sqrt (elkinDim N : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / (elkinDim N : ℝ)) := by
  rw [elkinWidthRatioOf]
  have hsqrt_ne : Real.sqrt (elkinDim N : ℝ) ≠ 0 := (sqrt_cast_elkinDim_pos N).ne'
  have hsq : (elkinDim N : ℝ) = Real.sqrt (elkinDim N : ℝ) * Real.sqrt (elkinDim N : ℝ) :=
    (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  nth_rw 1 [hsq]
  field_simp [hsqrt_ne]

/-- Algebraic simplification of `elkinWidthRatio N / Real.sqrt (elkinDim N : ℝ)` cancelling
`Real.sqrt (elkinDim N : ℝ)` from the numerator factor `elkinDim N`. -/
public theorem elkinWidthRatio_div_sqrt_eq (N : ℕ) :
    elkinWidthRatio N / Real.sqrt (elkinDim N : ℝ) =
      (Real.sqrt (elkinDim N : ℝ) / 400) * (N : ℝ) ^ (-(2 : ℝ) / (elkinDim N : ℝ)) := by
  rw [elkinWidthRatio_eq_elkinWidthRatioOf, elkinWidthRatioOf_div_sqrt_eq]
  ring

/-- Parameter-free dimension-to-power comparison: for every `N ≥ 1`,
`Real.sqrt (elkinDim N : ℝ) ≤ 2 * (N : ℝ) ^ ((2 : ℝ) / (elkinDim N : ℝ))`. -/
public theorem sqrt_elkinDim_le_two_mul_rpow {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (elkinDim N : ℝ) ≤ 2 * (N : ℝ) ^ ((2 : ℝ) / (elkinDim N : ℝ)) := by
  set d := elkinDim N with hd_def
  have hd_pos : 0 < (d : ℝ) := cast_elkinDim_pos N
  have hd_nonneg : 0 ≤ (d : ℝ) := hd_pos.le
  by_cases hd_small : d ≤ 4
  · have hsqrt_le : Real.sqrt (d : ℝ) ≤ 2 := by
      have hd_cast : (d : ℝ) ≤ (2 : ℝ) ^ 2 := by
        have hd_real : (d : ℝ) ≤ 4 := by exact_mod_cast hd_small
        linarith
      calc
        Real.sqrt (d : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hd_cast
        _ = 2 := Real.sqrt_sq zero_le_two
    have hrpow_ge_one : 1 ≤ (N : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      exact Real.one_le_rpow hN1 (div_nonneg zero_le_two hd_nonneg)
    linarith
  · have hd_gt : 4 < d := Nat.lt_of_not_le hd_small
    set x := Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2)
    have hd_eq_ceil : d = Nat.ceil x := by
      have hmax : max 2 (Nat.ceil x) = d := hd_def.symm
      rcases max_choice 2 (Nat.ceil x) with h2 | hc
      · rw [h2] at hmax
        omega
      · rw [hc] at hmax
        exact hmax.symm
    have hx_gt : (4 : ℝ) < x := by
      have hceil_gt : 4 < Nat.ceil x := by omega
      exact Nat.lt_ceil.mp hceil_gt
    have hx_pos : 0 < x := by linarith
    have hd_lt : (d : ℝ) < x + 1 := by
      rw [hd_eq_ceil]
      exact Nat.ceil_lt_add_one hx_pos.le
    have hd_le_two_x : (d : ℝ) ≤ 2 * x := by linarith
    have hdiv_nonneg : 0 ≤ 2 * Real.log (N : ℝ) / Real.log 2 :=
      div_nonneg (mul_nonneg zero_le_two (log_natCast_nonneg N)) log_two_nonneg'
    have hx_sq : x ^ 2 = 2 * Real.log (N : ℝ) / Real.log 2 :=
      Real.sq_sqrt hdiv_nonneg
    have hx_sq_ge : (d : ℝ) ^ 2 / 4 ≤ x ^ 2 := by nlinarith
    have htwo_log_ge : (d : ℝ) ^ 2 / 8 ≤ 2 * Real.log (N : ℝ) := by
      have h1 : 2 * Real.log (N : ℝ) = Real.log 2 * x ^ 2 := by
        rw [hx_sq]
        exact (mul_div_cancel₀ _ log_two_pos'.ne').symm
      have hlog2 : (1 : ℝ) / 2 < Real.log 2 := log_two_gt_half
      nlinarith
    have hexp_arg_ge : (d : ℝ) / 8 ≤ Real.log (N : ℝ) * ((2 : ℝ) / (d : ℝ)) := by
      have hrew : Real.log (N : ℝ) * ((2 : ℝ) / (d : ℝ)) =
          (2 * Real.log (N : ℝ)) / (d : ℝ) := by ring
      rw [hrew, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) hd_pos]
      nlinarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hrpow_ge : (d : ℝ) / 8 + 1 ≤ (N : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
      rw [Real.rpow_def_of_pos hN_pos]
      calc
        (d : ℝ) / 8 + 1 ≤ Real.exp ((d : ℝ) / 8) := Real.add_one_le_exp _
        _ ≤ Real.exp (Real.log (N : ℝ) * ((2 : ℝ) / (d : ℝ))) :=
          Real.exp_le_exp.mpr hexp_arg_ge
    have hsqrt_le_lin : Real.sqrt (d : ℝ) ≤ 2 * ((d : ℝ) / 8 + 1) := by
      have hsq_d : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_nonneg
      have hnonneg_sq : 0 ≤ (Real.sqrt (d : ℝ) - 2) ^ 2 := sq_nonneg _
      nlinarith
    linarith

/-- Parameterized shell-regime width bound: for any nonnegative width constant `c ≥ 0` and any
`N ≥ 1`, `elkinWidthRatioOf c N ≤ 2 * c * Real.sqrt (elkinDim N : ℝ)`. -/
public theorem elkinWidthRatioOf_le_two_mul_sqrt {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (hN : 1 ≤ N) :
    elkinWidthRatioOf c N ≤ 2 * c * Real.sqrt (elkinDim N : ℝ) := by
  set d := elkinDim N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hrpow_pos : 0 < (N : ℝ) ^ ((2 : ℝ) / (d : ℝ)) :=
    Real.rpow_pos_of_pos hN_pos _
  have hneg : -(2 : ℝ) / (d : ℝ) = -((2 : ℝ) / (d : ℝ)) := by ring
  rw [elkinWidthRatioOf, hneg, Real.rpow_neg hN_pos.le]
  rw [← div_eq_mul_inv, div_le_iff₀ hrpow_pos]
  have hmain : Real.sqrt (d : ℝ) ≤ 2 * (N : ℝ) ^ ((2 : ℝ) / (d : ℝ)) :=
    sqrt_elkinDim_le_two_mul_rpow hN
  have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg d)
  calc
    c * (d : ℝ) = (c * Real.sqrt (d : ℝ)) * Real.sqrt (d : ℝ) := by
      rw [mul_assoc, hsq]
    _ ≤ (c * Real.sqrt (d : ℝ)) * (2 * (N : ℝ) ^ ((2 : ℝ) / (d : ℝ))) :=
      mul_le_mul_of_nonneg_left hmain (mul_nonneg hc (Real.sqrt_nonneg _))
    _ = 2 * c * Real.sqrt (d : ℝ) * (N : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by ring

/-- Parameterized normalized width bound `elkinWidthRatioOf c N / √(elkinDim N) ≤ 2 * c` for
`c ≥ 0` and `N ≥ 1`. -/
public theorem elkinWidthRatioOf_div_sqrt_le {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (hN : 1 ≤ N) :
    elkinWidthRatioOf c N / Real.sqrt (elkinDim N : ℝ) ≤ 2 * c := by
  rw [div_le_iff₀ (sqrt_cast_elkinDim_pos N)]
  exact elkinWidthRatioOf_le_two_mul_sqrt hc hN

/-- Uniform upper bound `elkinWidthRatio N ≤ 2 * Real.sqrt (elkinDim N : ℝ)` for every `N ≥ 1`,
ensuring that the thin annulus stays inside the controlled spherical-shell volume regime. -/
public theorem elkinWidthRatio_le_two_mul_sqrt {N : ℕ} (hN : 1 ≤ N) :
    elkinWidthRatio N ≤ 2 * Real.sqrt (elkinDim N : ℝ) := by
  rw [elkinWidthRatio_eq_elkinWidthRatioOf]
  have h := elkinWidthRatioOf_le_two_mul_sqrt (c := (1 : ℝ) / 400) (by norm_num) hN
  have hsqrt_nonneg : 0 ≤ Real.sqrt (elkinDim N : ℝ) := Real.sqrt_nonneg _
  linarith

/-- Normalized width bound `elkinWidthRatio N / Real.sqrt (elkinDim N : ℝ) ≤ 2` for every
`N ≥ 1`. -/
public theorem elkinWidthRatio_div_sqrt_le_two {N : ℕ} (hN : 1 ≤ N) :
    elkinWidthRatio N / Real.sqrt (elkinDim N : ℝ) ≤ 2 := by
  rw [div_le_iff₀ (sqrt_cast_elkinDim_pos N)]
  exact elkinWidthRatio_le_two_mul_sqrt hN

/-! ### 4. Natural vs. base-`2` subexponential factors and their exact bridge -/

/-- Natural-exponential Behrend–Elkin subexponential factor
`exp (-2 * √(2 * log 2) * √(log N))`. -/
@[expose]
public noncomputable def elkinExpFactor (N : ℕ) : ℝ :=
  Real.exp (-2 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log (N : ℝ)))

/-- Base-`2` Behrend–Elkin subexponential factor `2 ^ (-2 * √(2 * log₂ N))`. -/
@[expose]
public noncomputable def elkinBaseTwoFactor (N : ℕ) : ℝ :=
  (2 : ℝ) ^ (-2 * Real.sqrt (2 * Real.logb 2 (N : ℝ)))

/-- Definitional unfolding of `elkinExpFactor`. -/
public theorem elkinExpFactor_def (N : ℕ) :
    elkinExpFactor N =
      Real.exp (-2 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log (N : ℝ))) :=
  rfl

/-- Definitional unfolding of `elkinBaseTwoFactor`. -/
public theorem elkinBaseTwoFactor_def (N : ℕ) :
    elkinBaseTwoFactor N = (2 : ℝ) ^ (-2 * Real.sqrt (2 * Real.logb 2 (N : ℝ))) :=
  rfl

/-- Evaluation of `elkinExpFactor` at `N = 0` under `Real.log 0 = 0`. -/
@[scoped simp]
public theorem elkinExpFactor_zero : elkinExpFactor 0 = 1 := by
  simp [elkinExpFactor]

/-- Evaluation of `elkinExpFactor` at `N = 1`. -/
@[scoped simp]
public theorem elkinExpFactor_one : elkinExpFactor 1 = 1 := by
  simp [elkinExpFactor]

/-- Evaluation of `elkinBaseTwoFactor` at `N = 0` under `Real.logb 2 0 = 0`. -/
@[scoped simp]
public theorem elkinBaseTwoFactor_zero : elkinBaseTwoFactor 0 = 1 := by
  simp [elkinBaseTwoFactor]

/-- Evaluation of `elkinBaseTwoFactor` at `N = 1`. -/
@[scoped simp]
public theorem elkinBaseTwoFactor_one : elkinBaseTwoFactor 1 = 1 := by
  simp [elkinBaseTwoFactor]

/-- Strict positivity of `elkinExpFactor N` for every `N : ℕ`. -/
public theorem elkinExpFactor_pos (N : ℕ) : 0 < elkinExpFactor N :=
  Real.exp_pos _

/-- Upper bound `elkinExpFactor N ≤ 1` for every `N : ℕ`. -/
public theorem elkinExpFactor_le_one (N : ℕ) : elkinExpFactor N ≤ 1 := by
  rw [elkinExpFactor_def, Real.exp_le_one_iff]
  have h1 : 0 ≤ Real.sqrt (2 * Real.log 2) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_nonneg _
  nlinarith

/-- Strict inequality `elkinExpFactor N < 1` for every `N ≥ 2`. -/
public theorem elkinExpFactor_lt_one {N : ℕ} (hN : 2 ≤ N) : elkinExpFactor N < 1 := by
  rw [elkinExpFactor_def, Real.exp_lt_one_iff]
  have h1 : 0 < Real.sqrt (2 * Real.log 2) := sqrt_two_log_two_pos
  have h2 : 0 < Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_pos.mpr (log_natCast_pos hN)
  nlinarith

/-- `elkinExpFactor` is antitone on `ℕ`. -/
public theorem elkinExpFactor_anti : Antitone elkinExpFactor := by
  intro M N hMN
  rw [elkinExpFactor_def, elkinExpFactor_def, Real.exp_le_exp]
  rcases eq_or_ne M 0 with rfl | hM0
  · simp only [CharP.cast_eq_zero, Real.log_zero, Real.sqrt_zero, mul_zero]
    have h1 : 0 ≤ Real.sqrt (2 * Real.log 2) := Real.sqrt_nonneg _
    have h2 : 0 ≤ Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_nonneg _
    nlinarith
  · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hMN_real : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
    have hsqrt_le : Real.sqrt (Real.log (M : ℝ)) ≤ Real.sqrt (Real.log (N : ℝ)) :=
      Real.sqrt_le_sqrt (Real.log_le_log hM_pos hMN_real)
    have h1 : 0 ≤ Real.sqrt (2 * Real.log 2) := Real.sqrt_nonneg _
    nlinarith

/-- Exact algebraic bridge between `Real.log 2 * Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2)` and
`Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log (N : ℝ))` valid for every `N : ℕ`. -/
private lemma log_two_mul_sqrt_div_eq (N : ℕ) :
    Real.log 2 * Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2) =
      Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log (N : ℝ)) := by
  have hlog2_nonneg : 0 ≤ Real.log 2 := log_two_nonneg'
  have hsqrt_log2_ne : Real.sqrt (Real.log 2) ≠ 0 :=
    (Real.sqrt_pos.mpr log_two_pos').ne'
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := log_natCast_nonneg N
  rw [Real.sqrt_div (mul_nonneg zero_le_two hlogN_nonneg), Real.sqrt_mul zero_le_two]
  rw [Real.sqrt_mul zero_le_two]
  have hsq : Real.log 2 = Real.sqrt (Real.log 2) * Real.sqrt (Real.log 2) :=
    (Real.mul_self_sqrt hlog2_nonneg).symm
  nth_rw 1 [hsq]
  field_simp [hsqrt_log2_ne]

end Additive.ConvexShell.ElkinDimensionBalance

public section

namespace Additive.ConvexShell.ElkinDimensionBalance

/-- **Base-`2` exponential bridge**: for every `N : ℕ`,
`exp (-2 * √(2 * log 2) * √(log N)) = 2 ^ (-2 * √(2 * log₂ N))`. -/
theorem elkinExpFactor_eq_elkinBaseTwoFactor (N : ℕ) :
    elkinExpFactor N = elkinBaseTwoFactor N := by
  rw [elkinExpFactor_def, elkinBaseTwoFactor_def]
  rw [Real.rpow_def_of_pos zero_lt_two]
  congr 1
  have hlogb : 2 * Real.logb 2 (N : ℝ) = 2 * Real.log (N : ℝ) / Real.log 2 := by
    rw [Real.logb, mul_div_assoc]
  rw [hlogb]
  have hbridge :
      Real.log 2 * Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2) =
        Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log (N : ℝ)) :=
    log_two_mul_sqrt_div_eq N
  linarith

/-- Closed-form evaluation `elkinBaseTwoFactor (2 ^ (2 * k ^ 2)) = (1 / 16) ^ k` along the
dyadic quadratic sequence `N = 2 ^ (2 * k ^ 2)`. -/
theorem elkinBaseTwoFactor_two_pow_two_mul_sq (k : ℕ) :
    elkinBaseTwoFactor (2 ^ (2 * k ^ 2)) = ((1 : ℝ) / 16) ^ k := by
  rw [elkinBaseTwoFactor_def]
  have hcast : ((2 ^ (2 * k ^ 2) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * k ^ 2 : ℕ) := by
    push_cast
    rfl
  rw [hcast, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hsq : 2 * ((2 * k ^ 2 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) ^ 2 := by
    push_cast
    ring
  rw [hsq, Real.sqrt_sq (Nat.cast_nonneg (2 * k))]
  have hexp : -2 * ((2 * k : ℕ) : ℝ) = (-4 : ℝ) * (k : ℝ) := by
    push_cast
    ring
  rw [hexp, Real.rpow_mul zero_le_two (-4 : ℝ) (k : ℝ), Real.rpow_natCast]
  congr 1
  norm_num

/-- Closed-form evaluation `elkinExpFactor (2 ^ (2 * k ^ 2)) = (1 / 16) ^ k`. -/
theorem elkinExpFactor_two_pow_two_mul_sq (k : ℕ) :
    elkinExpFactor (2 ^ (2 * k ^ 2)) = ((1 : ℝ) / 16) ^ k := by
  rw [elkinExpFactor_eq_elkinBaseTwoFactor, elkinBaseTwoFactor_two_pow_two_mul_sq]

/-- Closed-form evaluation `elkinBaseTwoFactor 4 = 1 / 16`. -/
theorem elkinBaseTwoFactor_four : elkinBaseTwoFactor 4 = (1 : ℝ) / 16 := by
  have h4 : (4 : ℕ) = 2 ^ (2 * 1 ^ 2) := by
    norm_num
  rw [h4, elkinBaseTwoFactor_two_pow_two_mul_sq, pow_one]

/-- Closed-form evaluation `elkinExpFactor 4 = 1 / 16`. -/
theorem elkinExpFactor_four : elkinExpFactor 4 = (1 : ℝ) / 16 := by
  rw [elkinExpFactor_eq_elkinBaseTwoFactor, elkinBaseTwoFactor_four]

/-- Strict positivity of `elkinBaseTwoFactor N` for every `N : ℕ`. -/
theorem elkinBaseTwoFactor_pos (N : ℕ) : 0 < elkinBaseTwoFactor N := by
  rw [← elkinExpFactor_eq_elkinBaseTwoFactor]
  exact elkinExpFactor_pos N

/-- Upper bound `elkinBaseTwoFactor N ≤ 1` for every `N : ℕ`. -/
theorem elkinBaseTwoFactor_le_one (N : ℕ) : elkinBaseTwoFactor N ≤ 1 := by
  rw [← elkinExpFactor_eq_elkinBaseTwoFactor]
  exact elkinExpFactor_le_one N

/-- Strict inequality `elkinBaseTwoFactor N < 1` for every `N ≥ 2`. -/
theorem elkinBaseTwoFactor_lt_one {N : ℕ} (hN : 2 ≤ N) : elkinBaseTwoFactor N < 1 := by
  rw [← elkinExpFactor_eq_elkinBaseTwoFactor]
  exact elkinExpFactor_lt_one hN

/-- `elkinBaseTwoFactor` is antitone on `ℕ`. -/
theorem elkinBaseTwoFactor_anti : Antitone elkinBaseTwoFactor := by
  intro M N hMN
  rw [← elkinExpFactor_eq_elkinBaseTwoFactor, ← elkinExpFactor_eq_elkinBaseTwoFactor]
  exact elkinExpFactor_anti hMN

/-! ### 5. Polynomial factors `(log N) ^ (1 / 4)` vs. Behrend `(log N) ^ (-1 / 4)` -/

/-- Elkin's polynomial gain factor `(log N) ^ (1 / 4)`. -/
@[expose]
noncomputable def elkinPolyFactor (N : ℕ) : ℝ :=
  (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4)

/-- Behrend's classical sphere-pigeonhole polynomial loss factor `(log N) ^ (-1 / 4)`. -/
@[expose]
noncomputable def behrendPolyFactor (N : ℕ) : ℝ :=
  (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 4)

/-- Definitional unfolding of `elkinPolyFactor`. -/
theorem elkinPolyFactor_def (N : ℕ) :
    elkinPolyFactor N = (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) :=
  rfl

/-- Definitional unfolding of `behrendPolyFactor`. -/
theorem behrendPolyFactor_def (N : ℕ) :
    behrendPolyFactor N = (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 4) :=
  rfl

/-- Evaluation of `elkinPolyFactor` at `N = 0` under `Real.log 0 = 0` and `0 ^ (1 / 4) = 0`. -/
@[scoped simp]
theorem elkinPolyFactor_zero : elkinPolyFactor 0 = 0 := by
  rw [elkinPolyFactor_def]
  simp only [CharP.cast_eq_zero, Real.log_zero]
  exact Real.zero_rpow (by norm_num)

/-- Evaluation of `elkinPolyFactor` at `N = 1`. -/
@[scoped simp]
theorem elkinPolyFactor_one : elkinPolyFactor 1 = 0 := by
  rw [elkinPolyFactor_def]
  simp only [Nat.cast_one, Real.log_one]
  exact Real.zero_rpow (by norm_num)

/-- Evaluation of `behrendPolyFactor` at `N = 0` under `Real.log 0 = 0` and `0 ^ (-1 / 4) = 0`. -/
@[scoped simp]
theorem behrendPolyFactor_zero : behrendPolyFactor 0 = 0 := by
  rw [behrendPolyFactor_def]
  simp only [CharP.cast_eq_zero, Real.log_zero]
  exact Real.zero_rpow (by norm_num)

/-- Evaluation of `behrendPolyFactor` at `N = 1`. -/
@[scoped simp]
theorem behrendPolyFactor_one : behrendPolyFactor 1 = 0 := by
  rw [behrendPolyFactor_def]
  simp only [Nat.cast_one, Real.log_one]
  exact Real.zero_rpow (by norm_num)

/-- Nonnegativity of `elkinPolyFactor N` for every `N : ℕ`. -/
theorem elkinPolyFactor_nonneg (N : ℕ) : 0 ≤ elkinPolyFactor N :=
  Real.rpow_nonneg (log_natCast_nonneg N) _

/-- Nonnegativity of `behrendPolyFactor N` for every `N : ℕ`. -/
theorem behrendPolyFactor_nonneg (N : ℕ) : 0 ≤ behrendPolyFactor N :=
  Real.rpow_nonneg (log_natCast_nonneg N) _

/-- Strict positivity of `elkinPolyFactor N` for every `N ≥ 2`. -/
theorem elkinPolyFactor_pos {N : ℕ} (hN : 2 ≤ N) : 0 < elkinPolyFactor N :=
  Real.rpow_pos_of_pos (log_natCast_pos hN) _

/-- Strict positivity of `behrendPolyFactor N` for every `N ≥ 2`. -/
theorem behrendPolyFactor_pos {N : ℕ} (hN : 2 ≤ N) : 0 < behrendPolyFactor N :=
  Real.rpow_pos_of_pos (log_natCast_pos hN) _

/-- Representation of `elkinPolyFactor N` as an iterated square root `√(√(log N))` for `N ≥ 1`. -/
theorem elkinPolyFactor_eq_sqrt_sqrt_log {N : ℕ} (hN : 1 ≤ N) :
    elkinPolyFactor N = Real.sqrt (Real.sqrt (Real.log (N : ℝ))) := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg h1
  rw [elkinPolyFactor_def, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul hlog_nonneg]
  congr 1
  norm_num

/-- Fourth-power identity `(elkinPolyFactor N) ^ 4 = Real.log (N : ℝ)` for `N ≥ 1`. -/
theorem elkinPolyFactor_pow_four {N : ℕ} (hN : 1 ≤ N) :
    (elkinPolyFactor N) ^ 4 = Real.log (N : ℝ) := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg h1
  rw [elkinPolyFactor_def, ← Real.rpow_natCast, ← Real.rpow_mul hlog_nonneg]
  norm_num

/-- `elkinPolyFactor` is monotone on all of `ℕ`. -/
theorem elkinPolyFactor_mono : Monotone elkinPolyFactor := by
  intro M N hMN
  rcases eq_or_ne M 0 with rfl | hM0
  · rw [elkinPolyFactor_zero]
    exact elkinPolyFactor_nonneg N
  · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hMN_real : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
    rw [elkinPolyFactor_def, elkinPolyFactor_def]
    exact Real.rpow_le_rpow (log_natCast_nonneg M) (Real.log_le_log hM_pos hMN_real) (by norm_num)

/-- `behrendPolyFactor` is antitone on the non-degenerate integer range `2 ≤ M ≤ N`. -/
theorem behrendPolyFactor_anti_on {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    behrendPolyFactor N ≤ behrendPolyFactor M := by
  have hM_log_pos : 0 < Real.log (M : ℝ) := log_natCast_pos hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hMN_real : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
  have hneg : -(1 : ℝ) / 4 = -((1 : ℝ) / 4) := by
    norm_num
  rw [behrendPolyFactor_def, behrendPolyFactor_def, hneg]
  rw [Real.rpow_neg (log_natCast_nonneg N), Real.rpow_neg hM_log_pos.le]
  apply inv_anti₀ (Real.rpow_pos_of_pos hM_log_pos _)
  exact Real.rpow_le_rpow hM_log_pos.le (Real.log_le_log hM_pos hMN_real) (by norm_num)

/-- Reciprocal duality `elkinPolyFactor N * behrendPolyFactor N = 1` for every `N ≥ 2`. -/
theorem elkinPolyFactor_mul_behrendPolyFactor {N : ℕ} (hN : 2 ≤ N) :
    elkinPolyFactor N * behrendPolyFactor N = 1 := by
  have hlog_pos : 0 < Real.log (N : ℝ) := log_natCast_pos hN
  rw [elkinPolyFactor_def, behrendPolyFactor_def, ← Real.rpow_add hlog_pos]
  norm_num

/-- Inverse characterization `behrendPolyFactor N = (elkinPolyFactor N)⁻¹` for every `N ≥ 2`. -/
theorem behrendPolyFactor_eq_inv_elkinPolyFactor {N : ℕ} (hN : 2 ≤ N) :
    behrendPolyFactor N = (elkinPolyFactor N)⁻¹ := by
  have hne : elkinPolyFactor N ≠ 0 := (elkinPolyFactor_pos hN).ne'
  apply mul_left_cancel₀ hne
  rw [elkinPolyFactor_mul_behrendPolyFactor hN, mul_inv_cancel₀ hne]

/-- **Polynomial-to-dimension comparison**: for every `N ≥ 1`,
`elkinPolyFactor N = (log N) ^ (1 / 4) ≤ √(elkinDim N)`. -/
theorem elkinPolyFactor_le_sqrt_elkinDim {N : ℕ} (hN : 1 ≤ N) :
    elkinPolyFactor N ≤ Real.sqrt (elkinDim N : ℝ) := by
  rw [elkinPolyFactor_eq_sqrt_sqrt_log hN]
  apply Real.sqrt_le_sqrt
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg h1
  have hlog2_lt : Real.log 2 < 1 := log_two_lt_one
  have hlog_le_div : Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ log_two_pos']
    nlinarith
  calc
    Real.sqrt (Real.log (N : ℝ))
      ≤ Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2) := Real.sqrt_le_sqrt hlog_le_div
    _ ≤ (elkinDim N : ℝ) := sqrt_two_mul_log_div_log_two_le_elkinDim N

/-- **Exact `√(log N)` separation over Behrend**: for every `N ≥ 2`, Elkin's polynomial prefactor
equals `√(log N)` times Behrend's polynomial prefactor `(log N) ^ (-1 / 4)`. -/
theorem elkinPolyFactor_eq_sqrt_log_mul_behrend {N : ℕ} (hN : 2 ≤ N) :
    elkinPolyFactor N = Real.sqrt (Real.log (N : ℝ)) * behrendPolyFactor N := by
  have hlog_pos : 0 < Real.log (N : ℝ) := log_natCast_pos hN
  rw [elkinPolyFactor_def, behrendPolyFactor_def, Real.sqrt_eq_rpow]
  rw [← Real.rpow_add hlog_pos]
  congr 1
  norm_num

/-- **Parameterized unbounded multiplier divergence over the `2 ^ (-2 √(2 log₂ N))` barrier**:
for every positive constant `c > 0` and every real `K`, there exists `N₀ ≥ 2` such that for all
`N ≥ N₀`, `K * N * elkinBaseTwoFactor N ≤ c * N * elkinPolyFactor N * elkinBaseTwoFactor N`. -/
theorem exists_threshold_elkin_gt_mul_barrier_of {c : ℝ} (hc : 0 < c) (K : ℝ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      K * (N : ℝ) * elkinBaseTwoFactor N ≤
        c * (N : ℝ) * elkinPolyFactor N * elkinBaseTwoFactor N := by
  set M : ℝ := max 1 (K / c)
  have hM_ge_one : 1 ≤ M := le_max_left 1 (K / c)
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one hM_ge_one
  have hM_ge_K : K / c ≤ M := le_max_right 1 (K / c)
  refine ⟨max 2 (Nat.ceil (Real.exp (M ^ 4))), le_max_left 2 _, ?_⟩
  intro N hN
  have hN_ge_ceil : Nat.ceil (Real.exp (M ^ 4)) ≤ N :=
    le_trans (le_max_right 2 _) hN
  have hN_ge_exp : Real.exp (M ^ 4) ≤ (N : ℝ) := by
    calc
      Real.exp (M ^ 4) ≤ (Nat.ceil (Real.exp (M ^ 4)) : ℝ) := Nat.le_ceil _
      _ ≤ (N : ℝ) := by exact_mod_cast hN_ge_ceil
  have hlog_ge : M ^ 4 ≤ Real.log (N : ℝ) := by
    have hexp_log : M ^ 4 = Real.log (Real.exp (M ^ 4)) := (Real.log_exp (M ^ 4)).symm
    rw [hexp_log]
    exact Real.log_le_log (Real.exp_pos _) hN_ge_exp
  have hpoly_ge : M ≤ elkinPolyFactor N := by
    have hM4 : M = (M ^ 4) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM_nonneg]
      norm_num
    rw [hM4, elkinPolyFactor_def]
    exact Real.rpow_le_rpow (pow_nonneg hM_nonneg 4) hlog_ge (by norm_num)
  have hK_le : K ≤ c * elkinPolyFactor N := by
    have hKc : K / c ≤ elkinPolyFactor N := le_trans hM_ge_K hpoly_ge
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hKc
  have hprod_nonneg : 0 ≤ (N : ℝ) * elkinBaseTwoFactor N :=
    mul_nonneg (Nat.cast_nonneg N) (elkinBaseTwoFactor_pos N).le
  calc
    K * (N : ℝ) * elkinBaseTwoFactor N
      = K * ((N : ℝ) * elkinBaseTwoFactor N) := by ring
    _ ≤ (c * elkinPolyFactor N) * ((N : ℝ) * elkinBaseTwoFactor N) :=
        mul_le_mul_of_nonneg_right hK_le hprod_nonneg
    _ = c * (N : ℝ) * elkinPolyFactor N * elkinBaseTwoFactor N := by ring

/-- **Unbounded multiplier divergence over the bare `2 ^ (-2 √(2 log₂ N))` barrier**: for every
real constant `K`, there exists an explicit threshold `N₀ ≥ 2` such that for all `N ≥ N₀`,
`K * N * elkinBaseTwoFactor N ≤ elkinConst * N * elkinPolyFactor N * elkinBaseTwoFactor N`. -/
theorem exists_threshold_elkin_gt_mul_barrier (K : ℝ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      K * (N : ℝ) * elkinBaseTwoFactor N ≤
        elkinConst * (N : ℝ) * elkinPolyFactor N * elkinBaseTwoFactor N :=
  exists_threshold_elkin_gt_mul_barrier_of elkinConst_pos K

/-- **Parameterized unbounded multiplier divergence over Behrend's bound**: for every positive
constant `c > 0` and every real `K`, there exists `N₀ ≥ 3` such that for all `N ≥ N₀`,
`K * N * behrendPolyFactor N * elkinExpFactor N` is dominated by
`c * N * elkinPolyFactor N * elkinExpFactor N`. -/
theorem exists_threshold_elkin_gt_mul_behrend_of {c : ℝ} (hc : 0 < c) (K : ℝ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      K * (N : ℝ) * behrendPolyFactor N * elkinExpFactor N ≤
        c * (N : ℝ) * elkinPolyFactor N * elkinExpFactor N := by
  obtain ⟨N₁, _, hdom⟩ := exists_threshold_elkin_gt_mul_barrier_of hc (max 0 K)
  refine ⟨max 3 N₁, le_max_left 3 N₁, ?_⟩
  intro N hN
  have hN3 : 3 ≤ N := le_trans (le_max_left 3 N₁) hN
  have hN_ge_N1 : N₁ ≤ N := le_trans (le_max_right 3 N₁) hN
  have hlog_gt_one : 1 < Real.log (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hlog3 : 1.0986122885 < Real.log 3 := Real.log_three_gt_d9
    have hle : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h3
    linarith
  have hbeh_le_one : behrendPolyFactor N ≤ 1 := by
    have hpoly_ge_one : 1 ≤ elkinPolyFactor N := by
      rw [elkinPolyFactor_def]
      exact Real.one_le_rpow hlog_gt_one.le (by norm_num)
    rw [behrendPolyFactor_eq_inv_elkinPolyFactor (by omega)]
    exact inv_le_one_of_one_le₀ hpoly_ge_one
  have hbase := hdom N hN_ge_N1
  rw [← elkinExpFactor_eq_elkinBaseTwoFactor N] at hbase
  have hK_le_max : K ≤ max 0 K := le_max_right 0 K
  have hmax_nonneg : 0 ≤ max 0 K := le_max_left 0 K
  have hNE_nonneg : 0 ≤ (N : ℝ) * elkinExpFactor N :=
    mul_nonneg (Nat.cast_nonneg N) (elkinExpFactor_pos N).le
  have hbeh_nonneg : 0 ≤ behrendPolyFactor N := behrendPolyFactor_nonneg N
  have hstep1 : K * behrendPolyFactor N ≤ max 0 K := by nlinarith
  have hstep2 := mul_le_mul_of_nonneg_right hstep1 hNE_nonneg
  calc
    K * (N : ℝ) * behrendPolyFactor N * elkinExpFactor N
      = (K * behrendPolyFactor N) * ((N : ℝ) * elkinExpFactor N) := by ring
    _ ≤ max 0 K * ((N : ℝ) * elkinExpFactor N) := hstep2
    _ = max 0 K * (N : ℝ) * elkinExpFactor N := by ring
    _ ≤ c * (N : ℝ) * elkinPolyFactor N * elkinExpFactor N := hbase

/-- **Unbounded multiplier divergence over Behrend's bound**: for every real constant `K`, there
exists `N₀ ≥ 3` such that for all `N ≥ N₀`, Elkin's lower bound dominates `K` times Behrend's
`N * behrendPolyFactor N * elkinExpFactor N`. -/
theorem exists_threshold_elkin_gt_mul_behrend (K : ℝ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      K * (N : ℝ) * behrendPolyFactor N * elkinExpFactor N ≤
        elkinConst * (N : ℝ) * elkinPolyFactor N * elkinExpFactor N :=
  exists_threshold_elkin_gt_mul_behrend_of elkinConst_pos K

/-! ### 6. Half-modulus torus density and dimension-balance exponent optimization -/

/-- Strict positivity of the torus box-density factor `(H / (2 * H + 1)) ^ d` for `H ≥ 1`. -/
theorem half_torus_ratio_pos {d H : ℕ} (hH : 1 ≤ H) :
    0 < ((H : ℝ) / (2 * H + 1 : ℝ)) ^ d := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  exact pow_pos (div_pos hH_pos (by linarith)) d

/-- Strict upper bound `(H / (2 * H + 1)) ^ d < (1 / 2) ^ d` for `d ≥ 1`, recording that the
odd torus grid `{0, ..., H - 1} ^ d` inside `(ℤ / (2 * H + 1)ℤ) ^ d` occupies strictly less than
`2 ^ (-d)` of the torus. -/
theorem half_torus_ratio_lt_half_pow {d H : ℕ} (hd : 1 ≤ d) :
    ((H : ℝ) / (2 * H + 1 : ℝ)) ^ d < ((1 : ℝ) / 2) ^ d := by
  have hd_ne : d ≠ 0 := Nat.one_le_iff_ne_zero.mp hd
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hden_pos : (0 : ℝ) < 2 * (H : ℝ) + 1 := by linarith
  have hbase_lt : (H : ℝ) / (2 * H + 1 : ℝ) < (1 : ℝ) / 2 := by
    rw [div_lt_div_iff₀ hden_pos zero_lt_two]
    linarith
  exact pow_lt_pow_left₀ hbase_lt (div_nonneg hH0 hden_pos.le) hd_ne

/-- **Half-modulus torus density lower bound**: whenever `1 ≤ d` and `d ≤ H`, the wrap-around-free
sub-box `{0, ..., H - 1} ^ d` inside `(ℤ / (2 * H + 1)ℤ) ^ d` has relative density at least
`(1 / 2) * (1 / 2) ^ d`, losing at most a constant factor of `1 / 2` from the odd modulus
`2 * H + 1`. -/
theorem half_torus_ratio_pow_ge {d H : ℕ} (hd : 1 ≤ d) (hH : d ≤ H) :
    ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ d ≤ ((H : ℝ) / (2 * H + 1 : ℝ)) ^ d := by
  have hH1 : 1 ≤ H := le_trans hd hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have h2H_pos : (0 : ℝ) < 2 * (H : ℝ) := by linarith
  have h2H1_pos : (0 : ℝ) < 2 * (H : ℝ) + 1 := by linarith
  have hratio_eq : (2 * (H : ℝ) + 1) / (2 * (H : ℝ)) = 1 + 1 / (2 * (H : ℝ)) := by
    field_simp [hH_pos.ne']
  have h1_le_exp : 1 + 1 / (2 * (H : ℝ)) ≤ Real.exp (1 / (2 * (H : ℝ))) := by
    linarith [Real.add_one_le_exp (1 / (2 * (H : ℝ)))]
  have hbase_nonneg : 0 ≤ 1 + 1 / (2 * (H : ℝ)) := by
    positivity
  have hpow_le_exp :
      ((2 * (H : ℝ) + 1) / (2 * (H : ℝ))) ^ d ≤ Real.exp ((d : ℝ) / (2 * (H : ℝ))) := by
    rw [hratio_eq]
    calc
      (1 + 1 / (2 * (H : ℝ))) ^ d
        ≤ (Real.exp (1 / (2 * (H : ℝ)))) ^ d := pow_le_pow_left₀ hbase_nonneg h1_le_exp d
      _ = Real.exp ((d : ℝ) * (1 / (2 * (H : ℝ)))) := (Real.exp_nat_mul _ d).symm
      _ = Real.exp ((d : ℝ) / (2 * (H : ℝ))) := by ring_nf
  have hd_div_le : (d : ℝ) / (2 * (H : ℝ)) ≤ (1 : ℝ) / 2 := by
    rw [div_le_div_iff₀ h2H_pos zero_lt_two]
    have hdH_real : (d : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    linarith
  have hexp_le_two : Real.exp ((d : ℝ) / (2 * (H : ℝ))) ≤ 2 := by
    calc
      Real.exp ((d : ℝ) / (2 * (H : ℝ)))
        ≤ Real.exp ((1 : ℝ) / 2) := Real.exp_le_exp.mpr hd_div_le
      _ ≤ 2 := exp_half_lt_two.le
  have hquot_pow_le_two : ((2 * (H : ℝ) + 1) / (2 * (H : ℝ))) ^ d ≤ 2 :=
    le_trans hpow_le_exp hexp_le_two
  have h2H_pow_pos : (0 : ℝ) < (2 * (H : ℝ)) ^ d := pow_pos h2H_pos d
  have hnum_le : (2 * (H : ℝ) + 1) ^ d ≤ 2 * (2 * (H : ℝ)) ^ d := by
    rw [div_pow, div_le_iff₀ h2H_pow_pos] at hquot_pow_le_two
    exact hquot_pow_le_two
  have h2_pow_pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos zero_lt_two d
  have h2H1_pow_pos : (0 : ℝ) < (2 * (H : ℝ) + 1) ^ d := pow_pos h2H1_pos d
  have hlhs_eq : ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ d = 1 / (2 * (2 : ℝ) ^ d) := by
    rw [one_div_pow]
    field_simp [h2_pow_pos.ne']
  rw [hlhs_eq, div_pow, div_le_div_iff₀ (mul_pos zero_lt_two h2_pow_pos) h2H1_pow_pos]
  calc
    1 * (2 * (H : ℝ) + 1) ^ d = (2 * (H : ℝ) + 1) ^ d := one_mul _
    _ ≤ 2 * (2 * (H : ℝ)) ^ d := hnum_le
    _ = (H : ℝ) ^ d * (2 * (2 : ℝ) ^ d) := by
      rw [mul_pow]
      ring

/-- **AM–GM optimality of the Elkin–Behrend exponent**: for every integer `N ≥ 1` and every
positive dimension `d ≥ 1`, the combined torus-and-shell exponent `d * log 2 + 2 * log N / d`
is at least `2 * √(2 * log 2) * √(log N)`, showing no integer dimension can improve the leading
subexponential constant `2 * √(2 * log 2)`. -/
theorem dim_balance_am_gm_lower {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) :
    2 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log (N : ℝ)) ≤
      (d : ℝ) * Real.log 2 + 2 * Real.log (N : ℝ) / (d : ℝ) := by
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast hd
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg h1
  set a := Real.sqrt ((d : ℝ) * Real.log 2)
  set b := Real.sqrt (2 * Real.log (N : ℝ) / (d : ℝ))
  have ha_sq : a ^ 2 = (d : ℝ) * Real.log 2 :=
    Real.sq_sqrt (mul_nonneg hd_pos.le log_two_nonneg')
  have hb_sq : b ^ 2 = 2 * Real.log (N : ℝ) / (d : ℝ) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hlogN_nonneg) hd_pos.le)
  have hab : a * b = Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log (N : ℝ)) := by
    calc
      a * b = Real.sqrt (((d : ℝ) * Real.log 2) * (2 * Real.log (N : ℝ) / (d : ℝ))) :=
        (Real.sqrt_mul (mul_nonneg hd_pos.le log_two_nonneg') _).symm
      _ = Real.sqrt ((2 * Real.log 2) * Real.log (N : ℝ)) := by
        congr 1
        field_simp [hd_pos.ne']
      _ = Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log (N : ℝ)) :=
        Real.sqrt_mul (mul_nonneg zero_le_two log_two_nonneg') _
  have hsq_nonneg : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  nlinarith

/-- **Exact completing-the-square identity for the dimension-balance exponent**: for every
`N ≥ 1`, writing `d = elkinDim N` and `x = √(2 * log N / log 2)`, the exponent
`d * log 2 + 2 * log N / d` decomposes into the optimal value `2 * √(2 * log 2) * √(log N)` plus
the exact quadratic rounding residual `log 2 * ((d - x) ^ 2 / d)`. -/
theorem dim_balance_exponent_eq {N : ℕ} (hN : 1 ≤ N) :
    (elkinDim N : ℝ) * Real.log 2 + 2 * Real.log (N : ℝ) / (elkinDim N : ℝ) =
      2 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log (N : ℝ)) +
        Real.log 2 *
          (((elkinDim N : ℝ) - Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2)) ^ 2 /
            (elkinDim N : ℝ)) := by
  set d := (elkinDim N : ℝ)
  set x := Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2)
  have hd_pos : 0 < d := cast_elkinDim_pos N
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg h1
  have hx_sq : Real.log 2 * x ^ 2 = 2 * Real.log (N : ℝ) := by
    have hdiv_nonneg : 0 ≤ 2 * Real.log (N : ℝ) / Real.log 2 :=
      div_nonneg (mul_nonneg zero_le_two hlogN_nonneg) log_two_nonneg'
    rw [Real.sq_sqrt hdiv_nonneg]
    exact mul_div_cancel₀ _ log_two_pos'.ne'
  have hlin : 2 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log (N : ℝ)) =
      2 * Real.log 2 * x := by
    have hbridge : Real.log 2 * x = Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log (N : ℝ)) :=
      log_two_mul_sqrt_div_eq N
    linarith
  rw [hlin, ← hx_sq]
  field_simp [hd_pos.ne']
  ring

/-- **Sharp integer-rounding exponent bound**: for every `N ≥ 4`, rounding the real optimum
`x = √(2 * log N / log 2)` up to the integer dimension `d = elkinDim N = ⌈x⌉₊` increases the
combined exponent `d * log 2 + 2 * log N / d` above `2 * √(2 * log 2) * √(log N)` by at most
`Real.log 2 / 2`. -/
theorem dim_balance_exponent_le {N : ℕ} (hN : 4 ≤ N) :
    (elkinDim N : ℝ) * Real.log 2 + 2 * Real.log (N : ℝ) / (elkinDim N : ℝ) ≤
      2 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log (N : ℝ)) + Real.log 2 / 2 := by
  rw [dim_balance_exponent_eq (by omega : 1 ≤ N)]
  have hd_ge_two_raw : (2 : ℝ) ≤ (elkinDim N : ℝ) := by exact_mod_cast two_le_elkinDim N
  set d := (elkinDim N : ℝ)
  set x := Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2)
  have hd_ge_two : 2 ≤ d := hd_ge_two_raw
  have hd_pos : 0 < d := by linarith
  have hx_le_d : x ≤ d := sqrt_two_mul_log_div_log_two_le_elkinDim N
  have hd_lt : d < x + 1 := elkinDim_lt_sqrt_add_one hN
  have hdiff_nonneg : 0 ≤ d - x := by linarith
  have hdiff_le_one : d - x ≤ 1 := by linarith
  have hsq_le_one : (d - x) ^ 2 ≤ 1 := by
    nlinarith
  have hquot_le_half : (d - x) ^ 2 / d ≤ (1 : ℝ) / 2 := by
    rw [div_le_div_iff₀ hd_pos zero_lt_two]
    linarith
  have hmul_le : Real.log 2 * ((d - x) ^ 2 / d) ≤ Real.log 2 / 2 := by
    have hlog2_pos : 0 < Real.log 2 := log_two_pos'
    nlinarith
  linarith

/-- **Core multiplicative dimension-balance lower bound**: for every `N ≥ 4`,
`(1 / 2) * elkinExpFactor N ≤ (1 / 2) ^ (elkinDim N) * N ^ (-2 / elkinDim N)`. -/
theorem half_pow_mul_rpow_ge_half_mul_elkinExpFactor {N : ℕ} (hN : 4 ≤ N) :
    ((1 : ℝ) / 2) * elkinExpFactor N ≤
      ((1 : ℝ) / 2) ^ (elkinDim N) * (N : ℝ) ^ (-(2 : ℝ) / (elkinDim N : ℝ)) := by
  set d := elkinDim N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hhalf_eq : ((1 : ℝ) / 2) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
  have hpow_eq : ((1 : ℝ) / 2) ^ d = Real.exp (-(d : ℝ) * Real.log 2) := by
    rw [hhalf_eq, ← Real.exp_nat_mul]
    ring_nf
  have hrpow_eq :
      (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) = Real.exp (-(2 * Real.log (N : ℝ) / (d : ℝ))) := by
    rw [Real.rpow_def_of_pos hN_pos]
    congr 1
    ring
  rw [hpow_eq, hrpow_eq, hhalf_eq, elkinExpFactor_def, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hexp_le := dim_balance_exponent_le hN
  have hlog2_pos : 0 < Real.log 2 := log_two_pos'
  linarith

/-! ### 7. Master first-moment balance inequality and small-`N` singleton regime -/

/-- **Parameterized master first-moment balance inequality**: for any nonnegative shell-density
constant `α ≥ 0`, width constant `c ≥ 0`, integer `N ≥ 4`, and half-modulus `H ≥ elkinDim N`, the
torus-averaged spherical-shell first moment dominates
`((α * c) / 4) * N * elkinPolyFactor N * elkinExpFactor N`. -/
theorem elkin_master_first_moment_of_ge {α c : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c)
    {N H : ℕ} (hN : 4 ≤ N) (hH : elkinDim N ≤ H) :
    ((α * c) / 4) * (N : ℝ) * elkinPolyFactor N * elkinExpFactor N ≤
      α * (N : ℝ) *
        (elkinWidthRatioOf c N / Real.sqrt (elkinDim N : ℝ)) *
          ((H : ℝ) / (2 * H + 1 : ℝ)) ^ (elkinDim N) := by
  set d := elkinDim N
  have hd1 : 1 ≤ d := one_le_elkinDim N
  have hN1 : 1 ≤ N := by omega
  have hpoly_le : elkinPolyFactor N ≤ Real.sqrt (d : ℝ) :=
    elkinPolyFactor_le_sqrt_elkinDim hN1
  have htorus_ge :
      ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ d ≤ ((H : ℝ) / (2 * H + 1 : ℝ)) ^ d :=
    half_torus_ratio_pow_ge hd1 hH
  have hexp_ge :
      ((1 : ℝ) / 2) * elkinExpFactor N ≤
        ((1 : ℝ) / 2) ^ d * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) :=
    half_pow_mul_rpow_ge_half_mul_elkinExpFactor hN
  rw [elkinWidthRatioOf_div_sqrt_eq c N]
  have hstep1 :
      elkinPolyFactor N * (((1 : ℝ) / 2) * elkinExpFactor N) ≤
        Real.sqrt (d : ℝ) * (((1 : ℝ) / 2) ^ d * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ))) :=
    mul_le_mul hpoly_le hexp_ge (mul_nonneg (by norm_num) (elkinExpFactor_pos N).le)
      (Real.sqrt_nonneg _)
  have hpref_nonneg : 0 ≤ α * c * (1 / 2 : ℝ) * (N : ℝ) := by positivity
  have hleft_nonneg :
      0 ≤ α * (N : ℝ) * (c * Real.sqrt (d : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ))) := by
    positivity
  calc
    ((α * c) / 4) * (N : ℝ) * elkinPolyFactor N * elkinExpFactor N
      = (α * c * (1 / 2 : ℝ) * (N : ℝ)) *
          (elkinPolyFactor N * (((1 : ℝ) / 2) * elkinExpFactor N)) := by ring
    _ ≤ (α * c * (1 / 2 : ℝ) * (N : ℝ)) *
          (Real.sqrt (d : ℝ) * (((1 : ℝ) / 2) ^ d * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)))) :=
        mul_le_mul_of_nonneg_left hstep1 hpref_nonneg
    _ = α * (N : ℝ) *
          (c * Real.sqrt (d : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ))) *
            (((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ d) := by ring
    _ ≤ α * (N : ℝ) *
          (c * Real.sqrt (d : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ))) *
            ((H : ℝ) / (2 * H + 1 : ℝ)) ^ d :=
        mul_le_mul_of_nonneg_left htorus_ge hleft_nonneg

/-- Base-`2` companion form of `elkin_master_first_moment_of_ge`. -/
theorem elkin_master_first_moment_baseTwo_of_ge {α c : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c)
    {N H : ℕ} (hN : 4 ≤ N) (hH : elkinDim N ≤ H) :
    ((α * c) / 4) * (N : ℝ) * elkinPolyFactor N * elkinBaseTwoFactor N ≤
      α * (N : ℝ) *
        (elkinWidthRatioOf c N / Real.sqrt (elkinDim N : ℝ)) *
          ((H : ℝ) / (2 * H + 1 : ℝ)) ^ (elkinDim N) := by
  rw [← elkinExpFactor_eq_elkinBaseTwoFactor N]
  exact elkin_master_first_moment_of_ge hα hc hN hH

/-- **Master first-moment balance inequality for Elkin's thin spherical annulus** (instantiated at
`α = 3 / 32`, `c = 1 / 400`, and `elkinConst = 1 / 50000`): for every `N ≥ 4` and every
half-modulus `H ≥ elkinDim N`, the torus-averaged spherical-shell first moment dominates
`elkinConst * N * elkinPolyFactor N * elkinExpFactor N`. -/
theorem elkin_master_first_moment_ge {N H : ℕ} (hN : 4 ≤ N) (hH : elkinDim N ≤ H) :
    elkinConst * (N : ℝ) * elkinPolyFactor N * elkinExpFactor N ≤
      ((3 : ℝ) / 32) * (N : ℝ) *
        (elkinWidthRatio N / Real.sqrt (elkinDim N : ℝ)) *
          ((H : ℝ) / (2 * H + 1 : ℝ)) ^ (elkinDim N) := by
  rw [elkinWidthRatio_eq_elkinWidthRatioOf]
  have hmain := elkin_master_first_moment_of_ge (α := (3 : ℝ) / 32) (c := (1 : ℝ) / 400)
    (by norm_num) (by norm_num) hN hH
  have hcoeff : elkinConst ≤ (((3 : ℝ) / 32) * (1 / 400)) / 4 := by
    have h := elkinConst_le_first_moment_coeff
    linarith
  have hprod_nonneg : 0 ≤ (N : ℝ) * elkinPolyFactor N * elkinExpFactor N :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (elkinPolyFactor_nonneg N))
      (elkinExpFactor_pos N).le
  calc
    elkinConst * (N : ℝ) * elkinPolyFactor N * elkinExpFactor N
      = elkinConst * ((N : ℝ) * elkinPolyFactor N * elkinExpFactor N) := by ring
    _ ≤ ((((3 : ℝ) / 32) * (1 / 400)) / 4) *
          ((N : ℝ) * elkinPolyFactor N * elkinExpFactor N) :=
        mul_le_mul_of_nonneg_right hcoeff hprod_nonneg
    _ = ((((3 : ℝ) / 32) * (1 / 400)) / 4) * (N : ℝ) *
          elkinPolyFactor N * elkinExpFactor N := by ring
    _ ≤ ((3 : ℝ) / 32) * (N : ℝ) *
          (elkinWidthRatioOf (1 / 400) N / Real.sqrt (elkinDim N : ℝ)) *
            ((H : ℝ) / (2 * H + 1 : ℝ)) ^ (elkinDim N) := hmain

/-- Base-`2` companion form of `elkin_master_first_moment_ge` expressed directly with
`elkinBaseTwoFactor N = 2 ^ (-2 * √(2 * log₂ N))`. -/
theorem elkin_master_first_moment_baseTwo_ge {N H : ℕ} (hN : 4 ≤ N) (hH : elkinDim N ≤ H) :
    elkinConst * (N : ℝ) * elkinPolyFactor N * elkinBaseTwoFactor N ≤
      ((3 : ℝ) / 32) * (N : ℝ) *
        (elkinWidthRatio N / Real.sqrt (elkinDim N : ℝ)) *
          ((H : ℝ) / (2 * H + 1 : ℝ)) ^ (elkinDim N) := by
  rw [← elkinExpFactor_eq_elkinBaseTwoFactor N]
  exact elkin_master_first_moment_ge hN hH

/-- Strict positivity of the full Elkin lower-bound expression
`elkinConst * N * elkinPolyFactor N * elkinExpFactor N` for every `N ≥ 2`. -/
theorem elkin_bound_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < elkinConst * (N : ℝ) * elkinPolyFactor N * elkinExpFactor N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  exact mul_pos (mul_pos (mul_pos elkinConst_pos hN_pos) (elkinPolyFactor_pos hN))
    (elkinExpFactor_pos N)

/-- **Small-`N` singleton regime (`N = 2, 3`)**: for `2 ≤ N ≤ 3`, the quantitative Elkin lower
bound satisfies `elkinConst * N * elkinPolyFactor N * elkinExpFactor N ≤ 1`, so a singleton
progression-free subset `{1} ⊆ {1, ..., N}` already achieves the required cardinality. -/
theorem elkin_bound_le_one_of_le_three {N : ℕ} (hN2 : 2 ≤ N) (hN3 : N ≤ 3) :
    elkinConst * (N : ℝ) * elkinPolyFactor N * elkinExpFactor N ≤ 1 := by
  have hN1 : 1 ≤ N := by omega
  have hN_le : (N : ℝ) ≤ 3 := by exact_mod_cast hN3
  have hdim_eq : elkinDim N = 2 := by
    have hcases : N = 2 ∨ N = 3 := by omega
    rcases hcases with rfl | rfl
    · exact elkinDim_two
    · exact elkinDim_three
  have hpoly_le : elkinPolyFactor N ≤ 2 := by
    calc
      elkinPolyFactor N ≤ Real.sqrt (elkinDim N : ℝ) := elkinPolyFactor_le_sqrt_elkinDim hN1
      _ = Real.sqrt 2 := by rw [hdim_eq, Nat.cast_ofNat]
      _ ≤ Real.sqrt ((2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq zero_le_two
  have hexp_le : elkinExpFactor N ≤ 1 := elkinExpFactor_le_one N
  have hpoly_nonneg : 0 ≤ elkinPolyFactor N := elkinPolyFactor_nonneg N
  have hexp_nonneg : 0 ≤ elkinExpFactor N := (elkinExpFactor_pos N).le
  have hN_nonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hprod_le : ((N : ℝ) * elkinPolyFactor N) * elkinExpFactor N ≤ 6 := by
    have hp1 : (N : ℝ) * elkinPolyFactor N ≤ 6 := by nlinarith
    nlinarith
  rw [elkinConst_def]
  linarith

/-- Base-`2` companion form of `elkin_bound_le_one_of_le_three`. -/
theorem elkin_baseTwo_bound_le_one_of_le_three {N : ℕ} (hN2 : 2 ≤ N) (hN3 : N ≤ 3) :
    elkinConst * (N : ℝ) * elkinPolyFactor N * elkinBaseTwoFactor N ≤ 1 := by
  rw [← elkinExpFactor_eq_elkinBaseTwoFactor N]
  exact elkin_bound_le_one_of_le_three hN2 hN3

end Additive.ConvexShell.ElkinDimensionBalance

end
