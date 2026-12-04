module

public import PaperLib.Probability.Distributions.SizeBias
public import PaperLib.Probability.SteinMethod.ChenStein.Basic
public import PaperLib.Probability.SteinMethod.ExchangeablePair.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Discrete Wasserstein Chen–Stein Bounds and Size-Bias `W₁` Poisson Approximation

Barbour–Holst–Janson discrete Wasserstein regularity for the canonical Chen–Stein solution
`ProbabilityTheory.poissonSteinSol` and quantitative `1`-Wasserstein Poisson approximation via
discrete size-bias couplings on `ℕ` and `ℝ`.

## Main declarations

* `ProbabilityTheory.poissonMeasure_real_singleton_le_one_div_sqrt_two_mul`: sharp elementary
  Poisson point-mass bound `Po(r).real {j} ≤ 1 / √(2 * r)` for `r ≠ 0`.
* `ProbabilityTheory.abs_integral_add_one_sub_poissonMeasure_le`: Poisson unit-shift expectation
  bound `|∫ n, (d (b + 1 + n) - d (b + n)) ∂Po(r)| ≤ M * √2 / √r` via unimodality at `⌊r⌋₊`.
* `ProbabilityTheory.abs_le_abs_zero_add_mul_of_fwdDiff_le`,
  `ProbabilityTheory.integrable_shift_poissonMeasure_of_fwdDiff_le`,
  `ProbabilityTheory.integrable_poissonMeasure_of_fwdDiff_le`,
  `ProbabilityTheory.poissonSteinSol_succ_eq_neg_intervalIntegral`,
  `ProbabilityTheory.abs_poissonSteinSol_le_of_fwdDiff_le`: linear growth, Poisson integrability,
  the `M/M/∞` binomial–Poisson integral representation of `poissonSteinSol`, and the uniform `M`
  bound.
* `ProbabilityTheory.abs_poissonSteinSol_succ_sub_le_of_fwdDiff_le`,
  `ProbabilityTheory.abs_poissonSteinSol_succ_sub_le_four_sqrt_two_div`,
  `ProbabilityTheory.abs_poissonSteinSol_succ_sub_le_three_div_sqrt`,
  `ProbabilityTheory.abs_poissonSteinSol_sub_le_three_div_sqrt`: Barbour–Holst–Janson forward-
  difference and positive-support discrete Lipschitz bounds (`1 ≤ m`) for `poissonSteinSol`.
* `ProbabilityTheory.IsDiscreteSizeBiasCoupling.map_eq_natSizeBias`,
  `ProbabilityTheory.isDiscreteSizeBiasCoupling_of_map_eq_natSizeBias`,
  `ProbabilityTheory.ae_one_le_of_map_eq_natSizeBias`,
  `ProbabilityTheory.IsDiscreteSizeBiasCoupling.ae_one_le`,
  `wassersteinEDist_one_poissonMeasure_le_of_isDiscreteSizeBiasCoupling`,
  `toReal_wassersteinEDist_one_poissonMeasure_le_of_isDiscreteSizeBiasCoupling`,
  `wassersteinEDist_one_map_natCast_poissonMeasure_le_of_isDiscreteSizeBiasCoupling`,
  `toReal_wassersteinEDist_one_map_natCast_poissonMeasure_le`,
  `wassersteinEDist_one_poissonMeasure_le_of_map_eq_natSizeBias`,
  `toReal_wassersteinEDist_one_poissonMeasure_le_of_map_eq_natSizeBias`,
  `wassersteinEDist_one_map_natCast_poissonMeasure_le_of_map_eq_natSizeBias`,
  `toReal_wassersteinEDist_one_map_natCast_poissonMeasure_le_of_map_eq_natSizeBias`:
  size-bias coupling `W₁` Poisson approximation bounds on `Measure ℕ` and `Measure ℝ`.
* `ProbabilityTheory.abs_poissonSteinSol_16_natCast_one_sub_zero`,
  `ProbabilityTheory.wassersteinEDist_one_poissonMeasure_self_via_sizeBias`,
  `ProbabilityTheory.toReal_wassersteinEDist_one_binomial_poissonMeasure_le`: `m = 0` sharpness
  witness, Poisson fixed-point tightness witness, and Binomial `W₁` Poisson approximation bound.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Poisson Mode Bound, Unimodality Shift Estimate, and `M/M/∞` Representation -/

private lemma log_one_add_div_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log ((1 + x) / (1 - x)) ≤ 2 * x + 2 * x ^ 3 / (3 * (1 - x ^ 2)) := by
  let f : ℝ → ℝ := fun t ↦ 2 * t + 2 * t ^ 3 / (3 * (1 - t ^ 2)) - Real.log ((1 + t) / (1 - t))
  have hf_deriv : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivAt f (4 * t ^ 4 / (3 * (1 - t ^ 2) ^ 2)) t := by
    intro t ht
    have h1pt : 1 + t ≠ 0 := by linarith [ht.1]
    have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hlog : HasDerivAt (fun u ↦ Real.log ((1 + u) / (1 - u))) (2 / (1 - t ^ 2)) t := by
      have hd_div : HasDerivAt (fun u ↦ (1 + u) / (1 - u))
          ((1 * (1 - t) - (1 + t) * -1) / (1 - t) ^ 2) t :=
        (((hasDerivAt_id' t).const_add 1).div ((hasDerivAt_id' t).const_sub 1)
          h1mt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      refine (hd_div.log (div_ne_zero h1pt h1mt)).congr_deriv ?_
      field_simp; ring
    have hd_lin : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    have hd_num2 : HasDerivAt (fun u : ℝ ↦ 2 * u ^ 3) (6 * t ^ 2) t :=
      ((hasDerivAt_pow 3 t).const_mul (2 : ℝ)).congr_deriv (by ring)
    have hd_den2 : HasDerivAt (fun u : ℝ ↦ 3 * (1 - u ^ 2)) (-6 * t) t :=
      (((hasDerivAt_pow 2 t).const_sub 1).const_mul (3 : ℝ)).congr_deriv (by ring)
    refine ((hd_lin.add (hd_num2.div hd_den2 (by positivity : 3 * (1 - t ^ 2) ≠ 0))).sub
      hlog).congr_deriv ?_
    field_simp; ring
  have hmono : MonotoneOn f (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht ↦ (hf_deriv t ⟨ht.1, ht.2.trans_lt hx1⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ let ht' := interior_subset ht
        (hf_deriv t ⟨ht'.1, ht'.2.trans_lt hx1⟩).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht' := interior_subset ht
    rw [(hf_deriv t ⟨ht'.1, ht'.2.trans_lt hx1⟩).deriv]; positivity
  have h0x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  simp only [f, mul_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero, sub_zero,
    div_one, Real.log_one] at h0x
  linarith

private noncomputable def poissonModeCoeff (j : ℕ) : ℝ :=
  2 * ((j : ℝ) + 1 / 2) ^ (2 * j + 1) * Real.exp (-((2 * j + 1 : ℕ) : ℝ)) / ((j ! : ℝ) ^ 2)

private lemma poissonModeCoeff_antitone (j : ℕ) :
    poissonModeCoeff (j + 1) ≤ poissonModeCoeff j := by
  have ha_pos (k : ℕ) : 0 < poissonModeCoeff k := by dsimp only [poissonModeCoeff]; positivity
  let s : ℝ := (j : ℝ) + 1
  let x : ℝ := 1 / (2 * s)
  have hs1 : 1 ≤ s := by dsimp only [s]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hx0 : 0 < x := by dsimp only [x]; positivity
  have hx_half : x ≤ 1 / 2 := by
    dsimp only [x]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h1mx : 0 < 1 - x := by linarith
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hratio : poissonModeCoeff (j + 1) / poissonModeCoeff j =
      (1 - x ^ 2) * ((1 + x) / (1 - x)) ^ (2 * (j + 1)) * Real.exp (-2) := by
    let c₀ : ℝ := (j : ℝ) + 1 / 2
    let c₁ : ℝ := ((j + 1 : ℕ) : ℝ) + 1 / 2
    have hc₀ : 0 < c₀ := by positivity
    have hc₁ : 0 < c₁ := by positivity
    have hs_pos : 0 < s := by linarith
    have hs1x : s * (1 + x) = c₁ := by dsimp only [s, x, c₁]; push_cast; field_simp
    have hs1mx : s * (1 - x) = c₀ := by dsimp only [s, x, c₀]; field_simp; ring
    have h1mx2_eq : 1 - x ^ 2 = c₁ * c₀ / s ^ 2 := by rw [← hs1x, ← hs1mx]; field_simp; ring
    have hfrac_eq : (1 + x) / (1 - x) = c₁ / c₀ := by rw [← hs1x, ← hs1mx]; field_simp
    have hexp_eq : Real.exp (-((2 * (j + 1) + 1 : ℕ) : ℝ)) =
        Real.exp (-((2 * j + 1 : ℕ) : ℝ)) * Real.exp (-2) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    dsimp only [poissonModeCoeff]
    change 2 * c₁ ^ (2 * (j + 1) + 1) * Real.exp (-((2 * (j + 1) + 1 : ℕ) : ℝ)) /
        (((j + 1)! : ℝ) ^ 2) /
        (2 * c₀ ^ (2 * j + 1) * Real.exp (-((2 * j + 1 : ℕ) : ℝ)) / ((j ! : ℝ) ^ 2)) = _
    rw [h1mx2_eq, hfrac_eq, hexp_eq, Nat.factorial_succ, Nat.cast_mul,
      show ((j + 1 : ℕ) : ℝ) = s by push_cast; rfl,
      show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega, show 2 * (j + 1) = 2 * j + 2 by omega,
      pow_succ c₁ (2 * j + 2), div_pow,
      show c₀ ^ (2 * j + 2) = c₀ ^ (2 * j + 1) * c₀ from pow_succ _ _]
    have hjf : (j ! : ℝ) ≠ 0 := by positivity
    field_simp
  have hlog_le : Real.log (poissonModeCoeff (j + 1) / poissonModeCoeff j) ≤ 0 := by
    have hpos_frac : 0 < (1 + x) / (1 - x) := div_pos (by linarith) h1mx
    rw [hratio, Real.log_mul (mul_ne_zero h1mx2.ne' (pow_ne_zero _ hpos_frac.ne'))
        (Real.exp_pos _).ne',
      Real.log_mul h1mx2.ne' (pow_ne_zero _ hpos_frac.ne'), Real.log_pow, Real.log_exp]
    have hlog1 : Real.log (1 - x ^ 2) ≤ -x ^ 2 :=
      (Real.log_le_sub_one_of_pos h1mx2).trans_eq (by ring)
    have hlog2 := log_one_add_div_one_sub_le hx0.le (by linarith)
    have h2j2 : ((2 * (j + 1) : ℕ) : ℝ) = 1 / x := by dsimp only [x, s]; push_cast; field_simp
    have hmul2 : ((2 * (j + 1) : ℕ) : ℝ) * Real.log ((1 + x) / (1 - x)) ≤
        2 + 2 * x ^ 2 / (3 * (1 - x ^ 2)) := by
      rw [h2j2]
      calc (1 / x) * Real.log ((1 + x) / (1 - x))
        _ ≤ (1 / x) * (2 * x + 2 * x ^ 3 / (3 * (1 - x ^ 2))) :=
            mul_le_mul_of_nonneg_left hlog2 (by positivity)
        _ = 2 + 2 * x ^ 2 / (3 * (1 - x ^ 2)) := by field_simp
    have hquad : 2 * x ^ 2 / (3 * (1 - x ^ 2)) ≤ x ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [show x ^ 2 ≤ 1 / 4 by nlinarith]
    linarith
  exact (div_le_one (ha_pos j)).mp (by
    rw [← Real.exp_log (div_pos (ha_pos (j + 1)) (ha_pos j))]
    exact Real.exp_le_one_iff.mpr hlog_le)

private lemma poissonModeCoeff_le_one (j : ℕ) : poissonModeCoeff j ≤ 1 := by
  induction j with
  | zero =>
    simp only [poissonModeCoeff, Nat.cast_zero, zero_add, mul_zero, Nat.factorial_zero,
      Nat.cast_one, one_pow, div_one, pow_one]
    linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
  | succ j ih => exact (poissonModeCoeff_antitone j).trans ih

/-- Sharp elementary Poisson point-mass bound: for every positive rate `r ≠ 0` and count `j : ℕ`,
`(poissonMeasure r).real {j} ≤ 1 / Real.sqrt (2 * (r : ℝ))`. -/
theorem poissonMeasure_real_singleton_le_one_div_sqrt_two_mul {r : ℝ≥0} (hr : r ≠ 0) (j : ℕ) :
    (poissonMeasure r).real {j} ≤ 1 / Real.sqrt (2 * (r : ℝ)) := by
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hsq_pos : 0 < Real.sqrt (2 * (r : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  rw [poissonMeasure_real_singleton]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
    ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  let c : ℝ := (j : ℝ) + 1 / 2
  have hc_pos : 0 < c := by positivity
  have hpow : ((r : ℝ) / c) ^ (2 * j + 1) ≤ Real.exp (2 * (r : ℝ) - ((2 * j + 1 : ℕ) : ℝ)) := by
    calc ((r : ℝ) / c) ^ (2 * j + 1)
      _ ≤ (Real.exp ((r : ℝ) / c - 1)) ^ (2 * j + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((r : ℝ) / c - 1)]) _
      _ = Real.exp (((2 * j + 1 : ℕ) : ℝ) * ((r : ℝ) / c - 1)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (2 * (r : ℝ) - ((2 * j + 1 : ℕ) : ℝ)) := by
          congr 1; dsimp only [c]; push_cast; field_simp
  have hmax : (r : ℝ) ^ (2 * j + 1) * Real.exp (-2 * (r : ℝ)) ≤
      c ^ (2 * j + 1) * Real.exp (-((2 * j + 1 : ℕ) : ℝ)) := by
    rw [div_pow, div_le_iff₀ (pow_pos hc_pos _)] at hpow
    calc (r : ℝ) ^ (2 * j + 1) * Real.exp (-2 * (r : ℝ))
      _ ≤ (Real.exp (2 * (r : ℝ) - ((2 * j + 1 : ℕ) : ℝ)) * c ^ (2 * j + 1)) *
            Real.exp (-2 * (r : ℝ)) := mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = c ^ (2 * j + 1) * Real.exp (-((2 * j + 1 : ℕ) : ℝ)) := by
          rw [mul_assoc, mul_comm (c ^ _), ← mul_assoc, ← Real.exp_add]; ring_nf
  have hcoeff : 2 * c ^ (2 * j + 1) * Real.exp (-((2 * j + 1 : ℕ) : ℝ)) ≤ (j ! : ℝ) ^ 2 := by
    simpa [poissonModeCoeff, c] using (div_le_one (by positivity : (0 : ℝ) < (j ! : ℝ) ^ 2)).mp
      (poissonModeCoeff_le_one j)
  calc (Real.exp ((2 : ℕ) * -(r : ℝ)) * (r : ℝ) ^ (j * 2)) * (2 * (r : ℝ))
    _ = 2 * ((r : ℝ) ^ (2 * j + 1) * Real.exp (-2 * (r : ℝ))) := by
        rw [show (2 : ℕ) * -(r : ℝ) = -2 * (r : ℝ) by push_cast; ring,
          show j * 2 = 2 * j by omega, mul_assoc, pow_succ']
        ring
    _ ≤ 2 * (c ^ (2 * j + 1) * Real.exp (-((2 * j + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hmax zero_le_two
    _ ≤ (j ! : ℝ) ^ 2 := by linarith

private lemma poisson_pmf_summable (r : ℝ≥0) :
    Summable (fun n : ℕ ↦ (poissonMeasure r).real {n}) := by
  simpa [poissonMeasure_real_singleton] using (hasSum_one_poissonMeasure r).summable

private lemma poisson_pmf_sum_abs_diff (r : ℝ≥0) :
    (poissonMeasure r).real {0} +
        ∑' n : ℕ, |(poissonMeasure r).real {n} - (poissonMeasure r).real {n + 1}| =
      2 * (poissonMeasure r).real {⌊(r : ℝ)⌋₊} := by
  let P : ℕ → ℝ := fun n ↦ (poissonMeasure r).real {n}
  have hsP : Summable P := poisson_pmf_summable r
  have hsP1 : Summable (fun n ↦ P (n + 1)) := (summable_nat_add_iff 1).mpr hsP
  have hs_abs : Summable (fun n ↦ |P n - P (n + 1)|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun n ↦ (abs_sub (P n) (P (n + 1))).trans_eq
        (by rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]))
      (hsP.add hsP1)
  let k₀ : ℕ := ⌊(r : ℝ)⌋₊
  have hdiff_eq (n : ℕ) : P n - P (n + 1) =
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / ((n + 1)! : ℝ) * (((n + 1 : ℕ) : ℝ) - (r : ℝ)) := by
    dsimp only [P]
    rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, Nat.factorial_succ,
      Nat.cast_mul, pow_succ]
    have hnf : (n ! : ℝ) ≠ 0 := by positivity
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  have hle_k0 (n : ℕ) (hn : n < k₀) : |P n - P (n + 1)| = P (n + 1) - P n := by
    have hnr : ((n + 1 : ℕ) : ℝ) ≤ (r : ℝ) :=
      (by exact_mod_cast hn : ((n + 1 : ℕ) : ℝ) ≤ (k₀ : ℝ)).trans (Nat.floor_le r.coe_nonneg)
    have hnp : P n - P (n + 1) ≤ 0 := by
      rw [hdiff_eq]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hnr)
    rw [abs_of_nonpos hnp]; ring
  have hge_k0 (n : ℕ) (hn : k₀ ≤ n) : |P n - P (n + 1)| = P n - P (n + 1) := by
    have hrn : (r : ℝ) < ((n + 1 : ℕ) : ℝ) :=
      (Nat.lt_floor_add_one (r : ℝ)).trans_le (by exact_mod_cast (by omega : k₀ + 1 ≤ n + 1))
    exact abs_of_nonneg (by rw [hdiff_eq]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hrn.le))
  have hsplit := hs_abs.sum_add_tsum_nat_add k₀
  have hfin : ∑ n ∈ Finset.range k₀, |P n - P (n + 1)| = P k₀ - P 0 :=
    (Finset.sum_congr rfl fun n hn ↦ hle_k0 n (Finset.mem_range.mp hn)).trans
      (Finset.sum_range_sub P k₀)
  have htail : ∑' m : ℕ, |P (m + k₀) - P (m + k₀ + 1)| = P k₀ := by
    have hs_shift : Summable (fun m : ℕ ↦ P (m + k₀)) := (summable_nat_add_iff k₀).mpr hsP
    have hs_shift1 : Summable (fun m : ℕ ↦ P (m + k₀ + 1)) := by
      convert (summable_nat_add_iff (k₀ + 1)).mpr hsP using 1
    rw [tsum_congr (fun m ↦ hge_k0 (m + k₀) (by omega)), hs_shift.tsum_sub hs_shift1]
    have h1 := hs_shift.sum_add_tsum_nat_add 1
    simp only [Finset.range_one, Finset.sum_singleton, zero_add] at h1
    rw [tsum_congr (fun i ↦ show P (i + 1 + k₀) = P (i + k₀ + 1) by rw [add_right_comm])] at h1
    linarith
  change P 0 + ∑' n : ℕ, |P n - P (n + 1)| = 2 * P k₀
  linarith

private lemma integrable_poisson_of_bounded {r : ℝ≥0} {f : ℕ → ℝ} {M : ℝ}
    (hf : ∀ n, |f n| ≤ M) : Integrable f (poissonMeasure r) :=
  Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun n ↦ by simpa only [Real.norm_eq_abs] using hf n)

/-- Poisson unit-shift expectation bound: for `r ≠ 0`, `0 ≤ M`, `b : ℕ`, and `d : ℕ → ℝ` with
`∀ m, |d m| ≤ M`, `|∫ n, (d (b + 1 + n) - d (b + n)) ∂poissonMeasure r| ≤ M * √2 / √r`. -/
theorem abs_integral_add_one_sub_poissonMeasure_le {b : ℕ} {r : ℝ≥0} (hr : r ≠ 0)
    {d : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hd : ∀ m, |d m| ≤ M) :
    |∫ n, (d (b + 1 + n) - d (b + n)) ∂poissonMeasure r| ≤ M * Real.sqrt 2 / Real.sqrt (r : ℝ) := by
  let P : ℕ → ℝ := fun n ↦ (poissonMeasure r).real {n}
  have hsP : Summable P := poisson_pmf_summable r
  have hint1 : Integrable (fun n ↦ d (b + 1 + n)) (poissonMeasure r) :=
    integrable_poisson_of_bounded fun n ↦ hd _
  have hint0 : Integrable (fun n ↦ d (b + n)) (poissonMeasure r) :=
    integrable_poisson_of_bounded fun n ↦ hd _
  have hs_d (k : ℕ) : Summable (fun n ↦ P n * d (k + n)) :=
    Summable.of_norm_bounded (hsP.mul_right M) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hd _) measureReal_nonneg
  have hsplit0 := (hs_d b).sum_add_tsum_nat_add 1
  simp only [Finset.range_one, Finset.sum_singleton, add_zero] at hsplit0
  have hs_d0_shift : Summable (fun n ↦ P (n + 1) * d (b + 1 + n)) := by
    convert (summable_nat_add_iff 1).mpr (hs_d b) using 1
    ext n; rw [show b + (n + 1) = b + 1 + n by omega]
  have hrew (k : ℕ) : ∑' n, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ)) • d (k + n) =
      ∑' n, P n * d (k + n) :=
    tsum_congr fun n ↦ by dsimp only [P]; rw [poissonMeasure_real_singleton, smul_eq_mul]
  have hshift_eq : ∑' i : ℕ, P (i + 1) * d (b + (i + 1)) =
      ∑' n : ℕ, P (n + 1) * d (b + 1 + n) :=
    tsum_congr fun n ↦ by rw [show b + (n + 1) = b + 1 + n by omega]
  have hint_eq : ∫ n, (d (b + 1 + n) - d (b + n)) ∂poissonMeasure r =
      -(P 0 * d b) + ∑' n : ℕ, (P n - P (n + 1)) * d (b + 1 + n) := by
    rw [integral_sub hint1 hint0, integral_poissonMeasure' hint1, integral_poissonMeasure' hint0,
      hrew (b + 1), hrew b, ← hsplit0, hshift_eq,
      show (fun n ↦ (P n - P (n + 1)) * d (b + 1 + n)) =
        fun n ↦ P n * d (b + 1 + n) - P (n + 1) * d (b + 1 + n) from funext fun n ↦ by ring,
      (hs_d (b + 1)).tsum_sub hs_d0_shift]
    ring
  have hs_abs : Summable (fun n : ℕ ↦ |P n - P (n + 1)|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun n ↦ (abs_sub (P n) (P (n + 1))).trans_eq
        (by rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]))
      (hsP.add ((summable_nat_add_iff 1).mpr hsP))
  have hs_abs_prod : Summable (fun n ↦ |(P n - P (n + 1)) * d (b + 1 + n)|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun n ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd _) (abs_nonneg _))
      (hs_abs.mul_right M)
  have hs_norm : Summable (fun n ↦ ‖(P n - P (n + 1)) * d (b + 1 + n)‖) := by
    simpa only [Real.norm_eq_abs] using hs_abs_prod
  have htsum_bound : |∑' n : ℕ, (P n - P (n + 1)) * d (b + 1 + n)| ≤
      M * ∑' n : ℕ, |P n - P (n + 1)| := by
    calc |∑' n : ℕ, (P n - P (n + 1)) * d (b + 1 + n)|
      _ ≤ ∑' n : ℕ, |(P n - P (n + 1)) * d (b + 1 + n)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' n : ℕ, |P n - P (n + 1)| * M := hs_abs_prod.tsum_le_tsum
          (fun n ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd _) (abs_nonneg _))
          (hs_abs.mul_right M)
      _ = M * ∑' n : ℕ, |P n - P (n + 1)| := by rw [tsum_mul_right, mul_comm]
  have hp0_bound : |-(P 0 * d b)| ≤ M * P 0 := by
    rw [abs_neg, abs_mul, abs_of_nonneg measureReal_nonneg, mul_comm]
    exact mul_le_mul_of_nonneg_right (hd b) measureReal_nonneg
  have hsqrt : 2 * (1 / Real.sqrt (2 * (r : ℝ))) = Real.sqrt 2 / Real.sqrt (r : ℝ) := by
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
    have hr_sq : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    rw [Real.sqrt_mul zero_le_two]; field_simp; rw [Real.sq_sqrt zero_le_two]
  calc |∫ n, (d (b + 1 + n) - d (b + n)) ∂poissonMeasure r|
    _ ≤ |-(P 0 * d b)| + |∑' n : ℕ, (P n - P (n + 1)) * d (b + 1 + n)| := by
        rw [hint_eq]; exact abs_add_le _ _
    _ ≤ M * (P 0 + ∑' n : ℕ, |P n - P (n + 1)|) := by linarith
    _ = M * (2 * (poissonMeasure r).real {⌊(r : ℝ)⌋₊}) := by rw [poisson_pmf_sum_abs_diff r]
    _ ≤ M * (2 * (1 / Real.sqrt (2 * (r : ℝ)))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (poissonMeasure_real_singleton_le_one_div_sqrt_two_mul hr ⌊(r : ℝ)⌋₊) zero_le_two) hM
    _ = M * Real.sqrt 2 / Real.sqrt (r : ℝ) := by rw [hsqrt]; ring

/-- Forward-difference bound `|h (j + 1) - h j| ≤ M` implies linear growth
`|h j| ≤ |h 0| + M * j`. -/
theorem abs_le_abs_zero_add_mul_of_fwdDiff_le {h : ℕ → ℝ} {M : ℝ}
    (hh : ∀ j, |h (j + 1) - h j| ≤ M) (j : ℕ) : |h j| ≤ |h 0| + M * (j : ℝ) := by
  have hdiff := abs_sub_le_mul_abs_sub_of_fwdDiff_le hh j 0
  simp only [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)] at hdiff
  linarith [abs_sub_abs_le_abs_sub (h j) (h 0)]

/-- Shifted Poisson integrability under a uniform forward-difference bound `|h (j + 1) - h j| ≤ M`.
-/
theorem integrable_shift_poissonMeasure_of_fwdDiff_le (r : ℝ≥0) {h : ℕ → ℝ} {M : ℝ}
    (hh : ∀ j, |h (j + 1) - h j| ≤ M) (b : ℕ) :
    Integrable (fun n ↦ h (b + n)) (poissonMeasure r) := by
  have h1 : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
  refine ((integrable_const (|h 0| + M * (b : ℝ))).add (h1.const_mul M)).mono'
    Measurable.of_discrete.aestronglyMeasurable (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
  calc |h (b + n)| ≤ |h 0| + M * ((b + n : ℕ) : ℝ) := abs_le_abs_zero_add_mul_of_fwdDiff_le hh _
    _ = |h 0| + M * (b : ℝ) + M * (n : ℝ) := by push_cast; ring

/-- Poisson integrability under a uniform forward-difference bound `|h (j + 1) - h j| ≤ M`. -/
theorem integrable_poissonMeasure_of_fwdDiff_le (r : ℝ≥0) {h : ℕ → ℝ} {M : ℝ}
    (hh : ∀ j, |h (j + 1) - h j| ≤ M) : Integrable h (poissonMeasure r) := by
  simpa using integrable_shift_poissonMeasure_of_fwdDiff_le r hh 0

private noncomputable def poissonSeries (f : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑' n : ℕ, (f n / (n ! : ℝ)) * u ^ n

private noncomputable def poissonExpect (f : ℕ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (-u) * poissonSeries f u

private lemma summable_linear_exp_series (A B R : ℝ) :
    Summable (fun n : ℕ ↦ (A + B * ((n + 1 : ℕ) : ℝ)) * R ^ n / (n ! : ℝ)) := by
  have hexp : Summable (fun n : ℕ ↦ R ^ n / (n ! : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp R).summable
  have hshift : Summable (fun n : ℕ ↦ ((n : ℝ) * R ^ n / (n ! : ℝ))) := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) * R ^ (n + 1) / ((n + 1)! : ℝ))) =
        fun n ↦ R * (R ^ n / (n ! : ℝ)) := by
      ext n; rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have : (n ! : ℝ) ≠ 0 := by positivity
      field_simp
    rw [heq]; exact hexp.mul_left R
  rw [show (fun n : ℕ ↦ (A + B * ((n + 1 : ℕ) : ℝ)) * R ^ n / (n ! : ℝ)) =
      fun n ↦ (A + B) * (R ^ n / (n ! : ℝ)) + B * ((n : ℝ) * R ^ n / (n ! : ℝ)) from
    funext fun n ↦ by push_cast; ring]
  exact (hexp.mul_left (A + B)).add (hshift.mul_left B)

private lemma hasDerivAt_poissonSeries_of_linear_bound {f : ℕ → ℝ} {A B : ℝ}
    (hf : ∀ n, |f n| ≤ A + B * (n : ℝ)) (u : ℝ) :
    Summable (fun n ↦ (f n / (n ! : ℝ)) * u ^ n) ∧
      HasDerivAt (poissonSeries f) (poissonSeries (fun n ↦ f (n + 1)) u) u := by
  let R : ℝ := |u| + 1
  have hR : 0 < R := by positivity
  let g : ℕ → ℝ → ℝ := fun n x ↦ (f n / (n ! : ℝ)) * x ^ n
  let g' : ℕ → ℝ → ℝ := fun n x ↦ match n with
    | 0 => 0
    | m + 1 => (f (m + 1) / (m ! : ℝ)) * x ^ m
  let bound : ℕ → ℝ := fun n ↦ match n with
    | 0 => 0
    | m + 1 => (A + B * ((m + 1 : ℕ) : ℝ)) * R ^ m / (m ! : ℝ)
  have hbound : Summable bound := by
    rw [← summable_nat_add_iff 1]
    simpa [bound] using summable_linear_exp_series A B R
  have hderiv : ∀ n x, x ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g n) (g' n x) x := by
    intro n x _
    cases n with
    | zero => simp only [g, g', pow_zero, mul_one]; exact hasDerivAt_const x _
    | succ m =>
      dsimp only [g, g']
      refine ((hasDerivAt_pow (m + 1) x).const_mul (f (m + 1) / ((m + 1)! : ℝ))).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hmf : (m ! : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
  have hnorm : ∀ n x, x ∈ Metric.ball (0 : ℝ) R → ‖g' n x‖ ≤ bound n := by
    intro n x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    cases n with
    | zero => simp [g', bound]
    | succ m =>
      dsimp only [g', bound]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (m ! : ℝ)), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (hf (m + 1)) (pow_le_pow_left₀ (abs_nonneg x) hx.le m) (by positivity)
          ((abs_nonneg (f (m + 1))).trans (hf (m + 1)))) (by positivity)
  have hg0 : Summable (fun n ↦ g n 0) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [g, zero_pow (by simpa using hn)]
  have hu_mem : u ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; dsimp only [R]; linarith
  have hs_u := summable_of_summable_hasDerivAt_of_isPreconnected hbound Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hderiv hnorm (Metric.mem_ball_self hR) hg0 hu_mem
  have hd_u := hasDerivAt_tsum_of_isPreconnected hbound Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hderiv hnorm (Metric.mem_ball_self hR) hg0 hu_mem
  have htsum_eq : ∑' n : ℕ, g' n u = poissonSeries (fun n ↦ f (n + 1)) u := by
    have hs_g' : Summable (fun n ↦ g' n u) := .of_norm_bounded hbound fun n ↦ hnorm n u hu_mem
    have hs_split := hs_g'.sum_add_tsum_nat_add 1
    simp only [Finset.range_one, Finset.sum_singleton, g', zero_add] at hs_split
    rw [← hs_split]
    rfl
  exact ⟨hs_u, htsum_eq ▸ hd_u⟩

private lemma hasDerivAt_poissonExpect_of_linear_bound {f : ℕ → ℝ} {A B : ℝ}
    (hf : ∀ n, |f n| ≤ A + B * (n : ℝ)) (u : ℝ) :
    HasDerivAt (poissonExpect f) (poissonExpect (fun n ↦ f (n + 1) - f n) u) u := by
  have hf1 : ∀ n, |f (n + 1)| ≤ (A + B) + B * (n : ℝ) := fun n ↦
    (hf (n + 1)).trans_eq (by push_cast; ring)
  obtain ⟨hs0, hd0⟩ := hasDerivAt_poissonSeries_of_linear_bound hf u
  obtain ⟨hs1, _⟩ := hasDerivAt_poissonSeries_of_linear_bound hf1 u
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u :=
    (((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id' u).neg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  refine (hexp.mul hd0).congr_deriv ?_
  have heq : -Real.exp (-u) * poissonSeries f u +
      Real.exp (-u) * poissonSeries (fun n ↦ f (n + 1)) u =
      Real.exp (-u) * (poissonSeries (fun n ↦ f (n + 1)) u - poissonSeries f u) := by ring
  rw [heq]
  dsimp only [poissonExpect, poissonSeries]
  rw [← hs1.tsum_sub hs0]
  congr 1; exact tsum_congr fun n ↦ by ring

private lemma continuous_poissonExpect_comp {f : ℕ → ℝ} {A B : ℝ}
    (hf : ∀ n, |f n| ≤ A + B * (n : ℝ)) (r : ℝ≥0) :
    Continuous fun θ : ℝ ↦ poissonExpect f ((r : ℝ) * (1 - θ)) := by
  refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
  have hinner : HasDerivAt (fun x : ℝ ↦ (r : ℝ) * (1 - x)) (-(r : ℝ)) θ :=
    (((hasDerivAt_id' θ).const_sub 1).const_mul (r : ℝ)).congr_deriv (by ring)
  exact ((hasDerivAt_poissonExpect_of_linear_bound hf ((r : ℝ) * (1 - θ))).comp θ
    hinner).continuousAt

private lemma poissonExpect_eq_integral_poissonMeasure {f : ℕ → ℝ} {A B : ℝ}
    (hf : ∀ n, |f n| ≤ A + B * (n : ℝ)) (r' : ℝ≥0) :
    poissonExpect f (r' : ℝ) = ∫ n, f n ∂poissonMeasure r' := by
  have h1 : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r') := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r' zero_le_one
  have hint : Integrable f (poissonMeasure r') :=
    ((integrable_const A).add (h1.const_mul B)).mono'
      Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun n ↦ by simpa [Real.norm_eq_abs] using hf n)
  rw [integral_poissonMeasure' hint]
  dsimp only [poissonExpect, poissonSeries]
  rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [smul_eq_mul]; ring

private lemma poissonExpect_zero (f : ℕ → ℝ) : poissonExpect f 0 = f 0 := by
  dsimp only [poissonExpect, poissonSeries]
  rw [neg_zero, Real.exp_zero, one_mul, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

private lemma poissonExpect_add_sub {f : ℕ → ℝ} {A B : ℝ}
    (hf : ∀ n, |f n| ≤ A + B * (n : ℝ)) (u : ℝ) :
    poissonExpect (fun n ↦ f (n + 1)) u - poissonExpect f u =
      poissonExpect (fun n ↦ f (n + 1) - f n) u := by
  have hf1 : ∀ n, |f (n + 1)| ≤ (A + B) + B * (n : ℝ) := fun n ↦
    (hf (n + 1)).trans_eq (by push_cast; ring)
  obtain ⟨hs0, _⟩ := hasDerivAt_poissonSeries_of_linear_bound hf u
  obtain ⟨hs1, _⟩ := hasDerivAt_poissonSeries_of_linear_bound hf1 u
  dsimp only [poissonExpect, poissonSeries]
  rw [← mul_sub, ← hs1.tsum_sub hs0]
  congr 1; exact tsum_congr fun n ↦ by ring

private lemma sum_binomial_deriv_identity {α : ℕ → ℝ} (k : ℕ) (θ : ℝ) :
    ∑ b ∈ Finset.range (k + 2), ((k + 1).choose b : ℝ) *
        ((b : ℝ) * θ ^ (b - 1) * (1 - θ) ^ (k + 1 - b) -
          ((k + 1 - b : ℕ) : ℝ) * θ ^ b * (1 - θ) ^ (k + 1 - b - 1)) * α b =
      ((k + 1 : ℕ) : ℝ) * ∑ b ∈ Finset.range (k + 1),
        (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) * (α (b + 1) - α b) := by
  have hs1 : ∑ b ∈ Finset.range (k + 2), ((k + 1).choose b : ℝ) *
      ((b : ℝ) * θ ^ (b - 1) * (1 - θ) ^ (k + 1 - b)) * α b =
      ((k + 1 : ℕ) : ℝ) * ∑ b ∈ Finset.range (k + 1),
        (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) * α (b + 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hch : (((k + 1).choose (b + 1) : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) =
        ((k + 1 : ℕ) : ℝ) * ((k.choose b : ℕ) : ℝ) := by
      exact_mod_cast (by linarith [Nat.add_one_mul_choose_eq k b] :
        (k + 1).choose (b + 1) * (b + 1) = (k + 1) * k.choose b)
    rw [Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub]
    calc (((k + 1).choose (b + 1) : ℕ) : ℝ) * (((b + 1 : ℕ) : ℝ) * θ ^ b * (1 - θ) ^ (k - b)) *
          α (b + 1)
      _ = ((((k + 1).choose (b + 1) : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ)) * θ ^ b * (1 - θ) ^ (k - b) *
          α (b + 1) := by ring
      _ = ((k + 1 : ℕ) : ℝ) * ((k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) * α (b + 1)) := by
          rw [hch]; ring
  have hs2 : ∑ b ∈ Finset.range (k + 2), ((k + 1).choose b : ℝ) *
      (((k + 1 - b : ℕ) : ℝ) * θ ^ b * (1 - θ) ^ (k + 1 - b - 1)) * α b =
      ((k + 1 : ℕ) : ℝ) * ∑ b ∈ Finset.range (k + 1),
        (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) * α b := by
    rw [Finset.sum_range_succ _ (k + 1), Nat.sub_self]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbk : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hch_nat : (k + 1).choose b * (k + 1 - b) = (k + 1) * k.choose b := by
      have h1 := Nat.add_one_mul_choose_eq k (k - b)
      have hsymm : (k + 1).choose (k - b + 1) = (k + 1).choose b := by
        rw [← Nat.choose_symm (by omega : b ≤ k + 1)]; congr 1; omega
      rw [Nat.choose_symm hbk, hsymm, show k - b + 1 = k + 1 - b by omega] at h1
      linarith
    have hch : (((k + 1).choose b : ℕ) : ℝ) * ((k + 1 - b : ℕ) : ℝ) =
        ((k + 1 : ℕ) : ℝ) * ((k.choose b : ℕ) : ℝ) := by exact_mod_cast hch_nat
    rw [show k + 1 - b - 1 = k - b by omega]
    calc (((k + 1).choose b : ℕ) : ℝ) * (((k + 1 - b : ℕ) : ℝ) * θ ^ b * (1 - θ) ^ (k - b)) * α b
      _ = ((((k + 1).choose b : ℕ) : ℝ) * ((k + 1 - b : ℕ) : ℝ)) * θ ^ b * (1 - θ) ^ (k - b) * α b
          := by ring
      _ = ((k + 1 : ℕ) : ℝ) * ((k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) * α b) := by
          rw [hch]; ring
  rw [show ∑ b ∈ Finset.range (k + 2), ((k + 1).choose b : ℝ) *
      ((b : ℝ) * θ ^ (b - 1) * (1 - θ) ^ (k + 1 - b) -
        ((k + 1 - b : ℕ) : ℝ) * θ ^ b * (1 - θ) ^ (k + 1 - b - 1)) * α b =
      (∑ b ∈ Finset.range (k + 2), ((k + 1).choose b : ℝ) *
        ((b : ℝ) * θ ^ (b - 1) * (1 - θ) ^ (k + 1 - b)) * α b) -
      (∑ b ∈ Finset.range (k + 2), ((k + 1).choose b : ℝ) *
        (((k + 1 - b : ℕ) : ℝ) * θ ^ b * (1 - θ) ^ (k + 1 - b - 1)) * α b) by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ ↦ by ring,
    hs1, hs2, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma poissonSteinOp_unique_of_zero {r : ℝ≥0} (hr : r ≠ 0) {g₁ g₂ : ℕ → ℝ}
    (h0 : g₁ 0 = g₂ 0) (hop : ∀ k, poissonSteinOp r g₁ k = poissonSteinOp r g₂ k) (n : ℕ) :
    g₁ n = g₂ n := by
  have hr0 : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hr
  induction n with
  | zero => exact h0
  | succ k ih =>
    have hk := hop k
    simp only [poissonSteinOp_apply, ih] at hk
    exact mul_left_cancel₀ hr0 (by linarith)

private lemma continuous_sum_range {n : ℕ} {f : ℕ → ℝ → ℝ} (hf : ∀ b, Continuous (f b)) :
    Continuous fun θ ↦ ∑ b ∈ Finset.range n, f b θ := by
  induction n with
  | zero => simpa using continuous_const
  | succ n ih =>
    convert ih.add (hf n) using 1
    ext θ; simp [Finset.sum_range_succ]

private lemma intervalIntegrable_mmInf_integrand {r : ℝ≥0} {h : ℕ → ℝ} {M : ℝ}
    (hh : ∀ j, |h (j + 1) - h j| ≤ M) (m : ℕ) :
    IntervalIntegrable (fun θ : ℝ ↦
      ∑ b ∈ Finset.range (m + 1), (m.choose b : ℝ) * θ ^ b * (1 - θ) ^ (m - b) *
        ∫ n, (h (b + 1 + n) - h (b + n)) ∂poissonMeasure (Real.toNNReal ((r : ℝ) * (1 - θ))))
      volume 0 1 := by
  have hd_lin (b n : ℕ) : |h (b + 1 + n) - h (b + n)| ≤ M + 0 * (n : ℝ) := by
    simpa only [zero_mul, add_zero, show b + 1 + n = b + n + 1 by omega] using hh (b + n)
  have hcont : Continuous fun θ : ℝ ↦ ∑ b ∈ Finset.range (m + 1),
      (m.choose b : ℝ) * θ ^ b * (1 - θ) ^ (m - b) *
        poissonExpect (fun n ↦ h (b + 1 + n) - h (b + n)) ((r : ℝ) * (1 - θ)) :=
    continuous_sum_range fun b ↦
      (((continuous_const.mul (continuous_pow b)).mul
        ((continuous_const.sub continuous_id).pow (m - b))).mul
        (continuous_poissonExpect_comp (hd_lin b) r))
  refine (hcont.intervalIntegrable 0 1).congr fun θ hθ ↦ ?_
  rw [Set.uIoc_of_le zero_le_one] at hθ
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  have hnn : 0 ≤ (r : ℝ) * (1 - θ) := mul_nonneg r.coe_nonneg (sub_nonneg.mpr hθ.2)
  simpa [Real.coe_toNNReal _ hnn] using
    poissonExpect_eq_integral_poissonMeasure (hd_lin b) (Real.toNNReal ((r : ℝ) * (1 - θ)))

/-- `M/M/∞` integral representation of `poissonSteinSol r h (k + 1)` (`r ≠ 0`) under a uniform
forward-difference bound `|h (j + 1) - h j| ≤ M`. -/
theorem poissonSteinSol_succ_eq_neg_intervalIntegral {r : ℝ≥0} (hr : r ≠ 0) {h : ℕ → ℝ}
    {M : ℝ} (hh : ∀ j, |h (j + 1) - h j| ≤ M) (k : ℕ) :
    poissonSteinSol r h (k + 1) =
      -∫ θ in (0 : ℝ)..1,
        ∑ b ∈ Finset.range (k + 1), (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) *
          ∫ n, (h (b + 1 + n) - h (b + n))
            ∂poissonMeasure (Real.toNNReal ((r : ℝ) * (1 - θ))) := by
  have hlin (b n : ℕ) : |h (b + n)| ≤ (|h 0| + M * (b : ℝ)) + M * (n : ℝ) := by
    calc |h (b + n)| ≤ |h 0| + M * ((b + n : ℕ) : ℝ) :=
          abs_le_abs_zero_add_mul_of_fwdDiff_le hh (b + n)
      _ = (|h 0| + M * (b : ℝ)) + M * (n : ℝ) := by push_cast; ring
  have hd_lin (b n : ℕ) : |h (b + 1 + n) - h (b + n)| ≤ M + 0 * (n : ℝ) := by
    simpa only [zero_mul, add_zero, show b + 1 + n = b + n + 1 by omega] using hh (b + n)
  let P : ℕ → ℝ → ℝ := fun b θ ↦ poissonExpect (fun n ↦ h (b + n)) ((r : ℝ) * (1 - θ))
  let D : ℕ → ℝ → ℝ := fun b θ ↦
    poissonExpect (fun n ↦ h (b + 1 + n) - h (b + n)) ((r : ℝ) * (1 - θ))
  let Φ : ℕ → ℝ → ℝ := fun m θ ↦
    ∑ b ∈ Finset.range (m + 1), (m.choose b : ℝ) * θ ^ b * (1 - θ) ^ (m - b) * P b θ
  let Ψ : ℕ → ℝ → ℝ := fun m θ ↦
    ∑ b ∈ Finset.range (m + 1), (m.choose b : ℝ) * θ ^ b * (1 - θ) ^ (m - b) * D b θ
  have hP_deriv (b : ℕ) (θ : ℝ) : HasDerivAt (P b) (-(r : ℝ) * D b θ) θ := by
    have hinner : HasDerivAt (fun x : ℝ ↦ (r : ℝ) * (1 - x)) (-(r : ℝ)) θ :=
      (((hasDerivAt_id' θ).const_sub 1).const_mul (r : ℝ)).congr_deriv (by ring)
    refine ((hasDerivAt_poissonExpect_of_linear_bound (hlin b) ((r : ℝ) * (1 - θ))).comp θ
      hinner).congr_deriv ?_
    dsimp only [D]
    rw [show (fun n ↦ h (b + (n + 1)) - h (b + n)) = fun n ↦ h (b + 1 + n) - h (b + n) from
      funext fun n ↦ by rw [show b + (n + 1) = b + 1 + n by omega], mul_comm]
  have hΨ_cont (m : ℕ) : Continuous (Ψ m) := continuous_sum_range fun b ↦
    (((continuous_const.mul (continuous_pow b)).mul
      ((continuous_const.sub continuous_id).pow (m - b))).mul
      (continuous_poissonExpect_comp (hd_lin b) r))
  have hΦ0_deriv (θ : ℝ) : HasDerivAt (Φ 0) (-(r : ℝ) * Ψ 0 θ) θ := by
    simpa [Φ, Ψ] using hP_deriv 0 θ
  have hΦ_succ_deriv (m : ℕ) (θ : ℝ) :
      HasDerivAt (Φ (m + 1)) (((m + 1 : ℕ) : ℝ) * Ψ m θ - (r : ℝ) * Ψ (m + 1) θ) θ := by
    have hterm (b : ℕ) : HasDerivAt (fun x : ℝ ↦ ((m + 1).choose b : ℝ) * x ^ b *
        (1 - x) ^ (m + 1 - b) * P b x)
        (((m + 1).choose b : ℝ) * ((b : ℝ) * θ ^ (b - 1) * (1 - θ) ^ (m + 1 - b) -
          ((m + 1 - b : ℕ) : ℝ) * θ ^ b * (1 - θ) ^ (m + 1 - b - 1)) * P b θ +
          ((m + 1).choose b : ℝ) * θ ^ b * (1 - θ) ^ (m + 1 - b) * (-(r : ℝ) * D b θ)) θ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ ((m + 1).choose b : ℝ) * x ^ b)
          (((m + 1).choose b : ℝ) * ((b : ℝ) * θ ^ (b - 1))) θ :=
        (hasDerivAt_pow b θ).const_mul _
      have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (m + 1 - b))
          (-(((m + 1 - b : ℕ) : ℝ) * (1 - θ) ^ (m + 1 - b - 1))) θ :=
        ((hasDerivAt_pow (m + 1 - b) (1 - θ)).comp θ ((hasDerivAt_id' θ).const_sub 1)).congr_deriv
          (by ring)
      have h12 : HasDerivAt (fun x : ℝ ↦ (((m + 1).choose b : ℝ) * x ^ b) * (1 - x) ^ (m + 1 - b))
          (((m + 1).choose b : ℝ) * ((b : ℝ) * θ ^ (b - 1) * (1 - θ) ^ (m + 1 - b) -
            ((m + 1 - b : ℕ) : ℝ) * θ ^ b * (1 - θ) ^ (m + 1 - b - 1))) θ :=
        (h1.mul h2).congr_deriv (by ring)
      exact ((h12.mul (hP_deriv b θ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    refine (HasDerivAt.fun_sum fun b (_ : b ∈ Finset.range (m + 2)) ↦ hterm b).congr_deriv ?_
    rw [Finset.sum_add_distrib]
    have hP_diff (b : ℕ) : P (b + 1) θ - P b θ = D b θ := by
      dsimp only [P, D]
      simpa [add_assoc, add_comm 1, add_left_comm] using
        poissonExpect_add_sub (hlin b) ((r : ℝ) * (1 - θ))
    have h1 := sum_binomial_deriv_identity (α := fun b ↦ P b θ) m θ
    simp_rw [hP_diff] at h1
    have h2 : ∑ b ∈ Finset.range (m + 2),
        ((m + 1).choose b : ℝ) * θ ^ b * (1 - θ) ^ (m + 1 - b) * (-(r : ℝ) * D b θ) =
        -(r : ℝ) * Ψ (m + 1) θ := by
      dsimp only [Ψ]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    change _ + _ = ((m + 1 : ℕ) : ℝ) * Ψ m θ - (r : ℝ) * Ψ (m + 1) θ
    rw [h1, h2]; dsimp only [Ψ]; ring
  let F : ℕ → ℝ := fun m ↦ ∫ θ in (0 : ℝ)..1, Ψ m θ
  have hΦ_one (m : ℕ) : Φ m 1 = h m := by
    dsimp only [Φ]
    rw [Finset.sum_eq_single m]
    · simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one, sub_self, Nat.sub_self, pow_zero]
      simpa [P] using poissonExpect_zero (fun n ↦ h (m + n))
    · intro b hb hbm
      have hlt : b < m := by have := Finset.mem_range.mp hb; omega
      simp [sub_self, zero_pow (by omega : m - b ≠ 0)]
    · intro hm; exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_self m)))
  have hΦ_zero (m : ℕ) : Φ m 0 = ∫ n, h n ∂poissonMeasure r := by
    dsimp only [Φ]
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, sub_zero, Nat.sub_zero,
        one_pow]
      simpa [P] using poissonExpect_eq_integral_poissonMeasure (hlin 0) r
    · intro b _ hb0; simp [zero_pow hb0]
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos m)))
  have hF0 : Φ 0 1 - Φ 0 0 = -(r : ℝ) * F 0 := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hΦ0_deriv θ)
        (((hΨ_cont 0).const_mul (-(r : ℝ))).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul]
  have hF_succ (m : ℕ) : Φ (m + 1) 1 - Φ (m + 1) 0 =
      ((m + 1 : ℕ) : ℝ) * F m - (r : ℝ) * F (m + 1) := by
    have hm1 : IntervalIntegrable (fun θ ↦ ((m + 1 : ℕ) : ℝ) * Ψ m θ) volume 0 1 :=
      ((hΨ_cont m).const_mul ((m + 1 : ℕ) : ℝ)).intervalIntegrable 0 1
    have hm2 : IntervalIntegrable (fun θ ↦ (r : ℝ) * Ψ (m + 1) θ) volume 0 1 :=
      ((hΨ_cont (m + 1)).const_mul (r : ℝ)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ _ ↦ hΦ_succ_deriv m θ) (hm1.sub hm2),
      intervalIntegral.integral_sub hm1 hm2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  let g : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | m + 1 => -F m
  have hg_op (m : ℕ) : poissonSteinOp r g m = h m - ∫ n, h n ∂poissonMeasure r := by
    cases m with
    | zero =>
      simp only [poissonSteinOp_apply, Nat.cast_zero, zero_mul, sub_zero, g]
      linarith [hF0, hΦ_one 0, hΦ_zero 0]
    | succ m =>
      simp only [poissonSteinOp_apply, g]
      linarith [hF_succ m, hΦ_one (m + 1), hΦ_zero (m + 1)]
  have hsol_eq : poissonSteinSol r h (k + 1) = g (k + 1) := by
    refine poissonSteinOp_unique_of_zero hr (poissonSteinSol_zero r h) (fun m ↦ ?_) (k + 1)
    rw [poissonSteinOp_poissonSteinSol r (integrable_poissonMeasure_of_fwdDiff_le r hh) m, hg_op m]
  rw [hsol_eq]
  dsimp only [g, F, Ψ]
  congr 1
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le zero_le_one] at hθ
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1; dsimp only [D]
  have hnn : 0 ≤ (r : ℝ) * (1 - θ) := mul_nonneg r.coe_nonneg (sub_nonneg.mpr hθ.2)
  simpa [Real.coe_toNNReal _ hnn] using
    poissonExpect_eq_integral_poissonMeasure (hd_lin b) (Real.toNNReal ((r : ℝ) * (1 - θ)))

private lemma abs_integral_fwdDiff_le {h : ℕ → ℝ} {M : ℝ} (hh : ∀ j, |h (j + 1) - h j| ≤ M)
    (b : ℕ) (r' : ℝ≥0) : |∫ n, (h (b + 1 + n) - h (b + n)) ∂poissonMeasure r'| ≤ M := by
  have hint := integrable_poisson_of_bounded (r := r') (f := fun n ↦ h (b + 1 + n) - h (b + n))
    fun n ↦ by simpa [show b + 1 + n = b + n + 1 by omega] using hh (b + n)
  calc |∫ n, (h (b + 1 + n) - h (b + n)) ∂poissonMeasure r'|
    _ ≤ ∫ n, |h (b + 1 + n) - h (b + n)| ∂poissonMeasure r' := abs_integral_le_integral_abs
    _ ≤ ∫ _n : ℕ, M ∂poissonMeasure r' := integral_mono hint.abs (integrable_const M) fun n ↦ by
        simpa [show b + 1 + n = b + n + 1 by omega] using hh (b + n)
    _ = M := by simp [probReal_univ]

private lemma sum_binomial_weight_eq_one (k : ℕ) (θ : ℝ) :
    ∑ b ∈ Finset.range (k + 1), (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) = 1 := by
  calc ∑ b ∈ Finset.range (k + 1), (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b)
    _ = ∑ b ∈ Finset.range (k + 1), θ ^ b * (1 - θ) ^ (k - b) * (k.choose b : ℝ) :=
        Finset.sum_congr rfl fun b _ ↦ by ring
    _ = (θ + (1 - θ)) ^ k := (add_pow θ (1 - θ) k).symm
    _ = 1 := by simp

private lemma abs_binomial_weighted_sum_le {k : ℕ} {θ B : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {v : ℕ → ℝ} (hv : ∀ b, |v b| ≤ B) :
    |∑ b ∈ Finset.range (k + 1), (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) * v b| ≤ B := by
  have hwt_nn (b : ℕ) : 0 ≤ (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hθ0 _))
      (pow_nonneg (sub_nonneg.mpr hθ1) _)
  calc |∑ b ∈ Finset.range (k + 1), (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) * v b|
    _ ≤ ∑ b ∈ Finset.range (k + 1), |(k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) * v b| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ Finset.range (k + 1), (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) * B := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hwt_nn b)]; exact mul_le_mul_of_nonneg_left (hv b) (hwt_nn b)
    _ = (∑ b ∈ Finset.range (k + 1), (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b)) * B := by
        rw [← Finset.sum_mul]
    _ = B := by rw [sum_binomial_weight_eq_one, one_mul]

/-- Uniform bound `|poissonSteinSol r h k| ≤ M` (`r ≠ 0`, `0 ≤ M`) whenever
`∀ j, |h (j + 1) - h j| ≤ M`. -/
theorem abs_poissonSteinSol_le_of_fwdDiff_le {r : ℝ≥0} (hr : r ≠ 0) {h : ℕ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hh : ∀ j, |h (j + 1) - h j| ≤ M) (k : ℕ) :
    |poissonSteinSol r h k| ≤ M := by
  cases k with
  | zero => simpa using hM
  | succ k =>
    rw [poissonSteinSol_succ_eq_neg_intervalIntegral hr hh k, abs_neg]
    calc |∫ θ in (0 : ℝ)..1, _|
      _ ≤ ∫ θ in (0 : ℝ)..1, |_| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _θ in (0 : ℝ)..1, M := intervalIntegral.integral_mono_on zero_le_one
          (intervalIntegrable_mmInf_integrand hh k).abs intervalIntegrable_const fun θ hθ ↦
          abs_binomial_weighted_sum_le hθ.1 hθ.2 fun b ↦ abs_integral_fwdDiff_le hh b _
      _ = M := by simp

/-! ### 2. Barbour–Holst–Janson Lemma 1.1.5 Discrete Wasserstein Chen–Stein Bounds -/

private lemma sum_binomial_coupling_diff {J : ℕ → ℝ → ℝ} (k : ℕ) (θ : ℝ) :
    (∑ b ∈ Finset.range (k + 2), ((k + 1).choose b : ℝ) * θ ^ b * (1 - θ) ^ (k + 1 - b) * J b θ) -
      (∑ b ∈ Finset.range (k + 1), (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) * J b θ) =
      θ * ∑ b ∈ Finset.range (k + 1),
        (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) * (J (b + 1) θ - J b θ) := by
  have hsplit1 : ∑ b ∈ Finset.range (k + 2),
      ((k + 1).choose b : ℝ) * θ ^ b * (1 - θ) ^ (k + 1 - b) * J b θ =
      (1 - θ) ^ (k + 1) * J 0 θ + ∑ b ∈ Finset.range (k + 1),
        ((k.choose b + k.choose (b + 1) : ℕ) : ℝ) * θ ^ (b + 1) * (1 - θ) ^ (k - b) *
          J (b + 1) θ := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero]
    rw [add_comm]; congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub]
  have hpart_a : ∑ b ∈ Finset.range (k + 1),
      (k.choose b : ℝ) * θ ^ (b + 1) * (1 - θ) ^ (k - b) * J (b + 1) θ =
      θ * ∑ b ∈ Finset.range (k + 1),
        (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) * J (b + 1) θ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by rw [pow_succ]; ring
  have hpart_b : (1 - θ) ^ (k + 1) * J 0 θ + ∑ b ∈ Finset.range (k + 1),
      (k.choose (b + 1) : ℝ) * θ ^ (b + 1) * (1 - θ) ^ (k - b) * J (b + 1) θ =
      (1 - θ) * ∑ b ∈ Finset.range (k + 1),
        (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) * J b θ := by
    rw [Finset.sum_range_succ _ k, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hlhs : (1 - θ) ^ (k + 1) * J 0 θ + ∑ b ∈ Finset.range k,
        (k.choose (b + 1) : ℝ) * θ ^ (b + 1) * (1 - θ) ^ (k - b) * J (b + 1) θ =
        ∑ b ∈ Finset.range (k + 1),
          (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k + 1 - b) * J b θ := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero]
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hbk : b < k := Finset.mem_range.mp hb
      rw [show k + 1 - (b + 1) = k - b by omega]
    rw [hlhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbk : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [show k + 1 - b = (k - b) + 1 by omega, pow_succ]; ring
  have hsum_add : ∑ b ∈ Finset.range (k + 1), ((k.choose b + k.choose (b + 1) : ℕ) : ℝ) *
        θ ^ (b + 1) * (1 - θ) ^ (k - b) * J (b + 1) θ =
      (∑ b ∈ Finset.range (k + 1),
        (k.choose b : ℝ) * θ ^ (b + 1) * (1 - θ) ^ (k - b) * J (b + 1) θ) +
      (∑ b ∈ Finset.range (k + 1),
        (k.choose (b + 1) : ℝ) * θ ^ (b + 1) * (1 - θ) ^ (k - b) * J (b + 1) θ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ ↦ by push_cast; ring
  have hcomb : ∑ b ∈ Finset.range (k + 2),
      ((k + 1).choose b : ℝ) * θ ^ b * (1 - θ) ^ (k + 1 - b) * J b θ =
      θ * (∑ b ∈ Finset.range (k + 1),
        (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) * J (b + 1) θ) +
      (1 - θ) * (∑ b ∈ Finset.range (k + 1),
        (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) * J b θ) := by
    rw [hsplit1, hsum_add, ← add_assoc, add_right_comm ((1 - θ) ^ (k + 1) * J 0 θ),
      ← hpart_a, add_comm, ← hpart_b, add_comm]
  rw [hcomb, show ∀ A B : ℝ, θ * A + (1 - θ) * B - B = θ * (A - B) from fun _ _ ↦ by ring,
    ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma poissonSteinSol_succ_succ_sub_succ_eq_aux {r : ℝ≥0} (hr : r ≠ 0) {h : ℕ → ℝ}
    {M : ℝ} (hh : ∀ j, |h (j + 1) - h j| ≤ M) (k : ℕ) :
    (poissonSteinSol r h (k + 2) - poissonSteinSol r h (k + 1) =
      -∫ θ in (0 : ℝ)..1, θ * ∑ b ∈ Finset.range (k + 1),
        (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) *
          (∫ n, (h (b + 2 + n) - h (b + 1 + n))
              ∂poissonMeasure (Real.toNNReal ((r : ℝ) * (1 - θ))) -
            ∫ n, (h (b + 1 + n) - h (b + n))
              ∂poissonMeasure (Real.toNNReal ((r : ℝ) * (1 - θ))))) ∧
      IntervalIntegrable (fun θ : ℝ ↦ θ * ∑ b ∈ Finset.range (k + 1),
        (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) *
          (∫ n, (h (b + 2 + n) - h (b + 1 + n))
              ∂poissonMeasure (Real.toNNReal ((r : ℝ) * (1 - θ))) -
            ∫ n, (h (b + 1 + n) - h (b + n))
              ∂poissonMeasure (Real.toNNReal ((r : ℝ) * (1 - θ))))) volume 0 1 := by
  let J : ℕ → ℝ → ℝ := fun b θ ↦
    ∫ n, (h (b + 1 + n) - h (b + n)) ∂poissonMeasure (Real.toNNReal ((r : ℝ) * (1 - θ)))
  have hJ_rew (b : ℕ) (θ : ℝ) : J (b + 1) θ =
      ∫ n, (h (b + 2 + n) - h (b + 1 + n))
        ∂poissonMeasure (Real.toNNReal ((r : ℝ) * (1 - θ))) := by dsimp only [J]
  have hi2 := intervalIntegrable_mmInf_integrand (r := r) hh (k + 1)
  have hi1 := intervalIntegrable_mmInf_integrand (r := r) hh k
  have hc_eq (θ : ℝ) :
      (∑ b ∈ Finset.range (k + 1 + 1),
          ((k + 1).choose b : ℝ) * θ ^ b * (1 - θ) ^ (k + 1 - b) * J b θ) -
        (∑ b ∈ Finset.range (k + 1),
          (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) * J b θ) =
        θ * ∑ b ∈ Finset.range (k + 1), (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) *
          (∫ n, (h (b + 2 + n) - h (b + 1 + n))
              ∂poissonMeasure (Real.toNNReal ((r : ℝ) * (1 - θ))) -
            J b θ) := by
    simpa only [hJ_rew] using sum_binomial_coupling_diff (J := J) k θ
  have hi_diff : IntervalIntegrable (fun θ : ℝ ↦ θ * ∑ b ∈ Finset.range (k + 1),
      (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) *
        (∫ n, (h (b + 2 + n) - h (b + 1 + n))
            ∂poissonMeasure (Real.toNNReal ((r : ℝ) * (1 - θ))) -
          ∫ n, (h (b + 1 + n) - h (b + n))
            ∂poissonMeasure (Real.toNNReal ((r : ℝ) * (1 - θ))))) volume 0 1 :=
    (hi2.sub hi1).congr fun θ _ ↦ hc_eq θ
  refine ⟨?_, hi_diff⟩
  rw [poissonSteinSol_succ_eq_neg_intervalIntegral hr hh (k + 1),
    poissonSteinSol_succ_eq_neg_intervalIntegral hr hh k]
  have hneg_sub : ∀ a b : ℝ, (-a) - (-b) = -(a - b) := fun a b ↦ by ring
  rw [hneg_sub, ← intervalIntegral.integral_sub hi2 hi1]
  congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ hc_eq θ

private lemma intervalIntegral_div_sqrt_one_sub :
    IntervalIntegrable (fun θ : ℝ ↦ θ / Real.sqrt (1 - θ)) volume 0 1 ∧
      ∫ θ in (0 : ℝ)..1, θ / Real.sqrt (1 - θ) = 4 / 3 := by
  have hrew : ∀ u : ℝ, 0 ≤ u → (1 - u) / Real.sqrt u = u ^ (-1 / 2 : ℝ) - u ^ (1 / 2 : ℝ) := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp [Real.zero_rpow (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
    · rw [Real.sqrt_eq_rpow, sub_div, one_div, ← Real.rpow_neg hu_pos.le, neg_div]
      congr 1
      have hsq : u = u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hu_pos]; norm_num
      have hp : u ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu_pos _).ne'
      nth_rw 1 [hsq]; exact mul_div_cancel_right₀ _ hp
  have hi_neg : IntervalIntegrable (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)
  have hi_pos : IntervalIntegrable (fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < 1 / 2)
  have hi_u : IntervalIntegrable (fun u : ℝ ↦ (1 - u) / Real.sqrt u) volume 0 1 :=
    (hi_neg.sub hi_pos).congr fun u hu ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hu; exact (hrew u hu.1.le).symm
  have hi_θ : IntervalIntegrable (fun θ : ℝ ↦ θ / Real.sqrt (1 - θ)) volume 0 1 := by
    simpa only [sub_zero, sub_self, sub_sub_cancel] using (hi_u.comp_sub_left 1).symm
  have hint_u : ∫ u in (0 : ℝ)..1, (1 - u) / Real.sqrt u = 4 / 3 := by
    calc ∫ u in (0 : ℝ)..1, (1 - u) / Real.sqrt u
      _ = ∫ u in (0 : ℝ)..1, (u ^ (-1 / 2 : ℝ) - u ^ (1 / 2 : ℝ)) :=
          intervalIntegral.integral_congr fun u hu ↦ by
            rw [Set.uIcc_of_le zero_le_one] at hu; exact hrew u hu.1
      _ = (∫ u in (0 : ℝ)..1, u ^ (-1 / 2 : ℝ)) - ∫ u in (0 : ℝ)..1, u ^ (1 / 2 : ℝ) :=
          intervalIntegral.integral_sub hi_neg hi_pos
      _ = ((1 : ℝ) ^ (-1 / 2 + 1 : ℝ) - (0 : ℝ) ^ (-1 / 2 + 1 : ℝ)) / (-1 / 2 + 1) -
          ((1 : ℝ) ^ (1 / 2 + 1 : ℝ) - (0 : ℝ) ^ (1 / 2 + 1 : ℝ)) / (1 / 2 + 1) := by
          rw [integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num))]
      _ = 4 / 3 := by
          rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), Real.one_rpow,
            Real.one_rpow]
          norm_num
  have hcomp := intervalIntegral.integral_comp_sub_left (f := fun u : ℝ ↦ (1 - u) / Real.sqrt u)
    (a := 0) (b := 1) 1
  simp only [sub_sub_cancel, sub_zero, sub_self] at hcomp
  exact ⟨hi_θ, hcomp.trans hint_u⟩

/-- Barbour–Holst–Janson first forward-difference bound for `1 ≤ m`:
`|poissonSteinSol r h (m + 1) - poissonSteinSol r h m| ≤ M` (`r ≠ 0`,
`∀ j, |h (j + 1) - h j| ≤ M`). -/
theorem abs_poissonSteinSol_succ_sub_le_of_fwdDiff_le {r : ℝ≥0} (hr : r ≠ 0) {h : ℕ → ℝ}
    {M : ℝ} (hh : ∀ j, |h (j + 1) - h j| ≤ M) {m : ℕ} (hm : 1 ≤ m) :
    |poissonSteinSol r h (m + 1) - poissonSteinSol r h m| ≤ M := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨heq, hi_diff⟩ := poissonSteinSol_succ_succ_sub_succ_eq_aux hr hh k
  rw [heq, abs_neg]
  have hpt : ∀ θ ∈ Icc (0 : ℝ) 1,
      |θ * ∑ b ∈ Finset.range (k + 1), (k.choose b : ℝ) * θ ^ b * (1 - θ) ^ (k - b) *
          (∫ n, (h (b + 2 + n) - h (b + 1 + n))
              ∂poissonMeasure (Real.toNNReal ((r : ℝ) * (1 - θ))) -
            ∫ n, (h (b + 1 + n) - h (b + n))
              ∂poissonMeasure (Real.toNNReal ((r : ℝ) * (1 - θ))))| ≤ θ * (2 * M) := by
    intro θ hθ
    rw [abs_mul, abs_of_nonneg hθ.1]
    refine mul_le_mul_of_nonneg_left (abs_binomial_weighted_sum_le hθ.1 hθ.2 fun b ↦ ?_) hθ.1
    have h1 := abs_integral_fwdDiff_le hh (b + 1) (Real.toNNReal ((r : ℝ) * (1 - θ)))
    have h0 := abs_integral_fwdDiff_le hh b (Real.toNNReal ((r : ℝ) * (1 - θ)))
    simp only [show ∀ n, b + 1 + 1 + n = b + 2 + n from fun n ↦ by omega] at h1
    exact (abs_sub _ _).trans (by linarith)
  calc |∫ θ in (0 : ℝ)..1, _|
    _ ≤ ∫ θ in (0 : ℝ)..1, |_| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ θ in (0 : ℝ)..1, θ * (2 * M) := intervalIntegral.integral_mono_on zero_le_one
        hi_diff.abs ((continuous_id.mul continuous_const :
          Continuous fun θ : ℝ ↦ θ * (2 * M)).intervalIntegrable 0 1) hpt
    _ = M := by rw [intervalIntegral.integral_mul_const, integral_id]; ring

/-- Barbour–Holst–Janson sharp square-root forward-difference bound for `1 ≤ m`:
`|poissonSteinSol r h (m + 1) - poissonSteinSol r h m| ≤ (4 * √2 / (3 * √r)) * M`
(`r ≠ 0`, `0 ≤ M`, `∀ j, |h (j + 1) - h j| ≤ M`). -/
theorem abs_poissonSteinSol_succ_sub_le_four_sqrt_two_div {r : ℝ≥0} (hr : r ≠ 0) {h : ℕ → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hh : ∀ j, |h (j + 1) - h j| ≤ M) {m : ℕ} (hm : 1 ≤ m) :
    |poissonSteinSol r h (m + 1) - poissonSteinSol r h m| ≤
      (4 * Real.sqrt 2 / (3 * Real.sqrt (r : ℝ))) * M := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨heq, hi_diff⟩ := poissonSteinSol_succ_succ_sub_succ_eq_aux hr hh k
  rw [heq, abs_neg]
  let d : ℕ → ℝ := fun j ↦ h (j + 1) - h j
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hpt_ae : (fun θ : ℝ ↦ |θ * ∑ b ∈ Finset.range (k + 1), (k.choose b : ℝ) * θ ^ b *
      (1 - θ) ^ (k - b) * (∫ n, (h (b + 2 + n) - h (b + 1 + n))
          ∂poissonMeasure (Real.toNNReal ((r : ℝ) * (1 - θ))) -
        ∫ n, (h (b + 1 + n) - h (b + n))
          ∂poissonMeasure (Real.toNNReal ((r : ℝ) * (1 - θ))))|) ≤ᵐ[volume.restrict (Ioc 0 1)]
      fun θ : ℝ ↦ (M * Real.sqrt 2 / Real.sqrt (r : ℝ)) * (θ / Real.sqrt (1 - θ)) := by
    change ∀ᵐ θ ∂volume.restrict (Ioc 0 1), _
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_iff.mpr (by simp : volume ({1}ᶜ : Set ℝ)ᶜ = 0)] with θ hθ_ne1 hθ
    have hθ_lt1 : θ < 1 := lt_of_le_of_ne hθ.2 hθ_ne1
    have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
    let r' : ℝ≥0 := Real.toNNReal ((r : ℝ) * (1 - θ))
    have hr'_coe : (r' : ℝ) = (r : ℝ) * (1 - θ) := Real.coe_toNNReal _ (by positivity)
    have hr'_ne : r' ≠ 0 := NNReal.coe_ne_zero.mp (by rw [hr'_coe]; positivity)
    rw [abs_mul, abs_of_nonneg hθ.1.le]
    refine (mul_le_mul_of_nonneg_left (abs_binomial_weighted_sum_le
      (B := (M * Real.sqrt 2 / Real.sqrt (r : ℝ)) / Real.sqrt (1 - θ)) hθ.1.le hθ.2 fun b ↦ ?_)
      hθ.1.le).trans_eq (by ring)
    · have hi1 := integrable_poisson_of_bounded (r := r')
        (f := fun n ↦ h (b + 2 + n) - h (b + 1 + n))
        fun n ↦ by simpa [show b + 2 + n = b + 1 + n + 1 by omega] using hh (b + 1 + n)
      have hi0 := integrable_poisson_of_bounded (r := r') (f := fun n ↦ h (b + 1 + n) - h (b + n))
        fun n ↦ by simpa [show b + 1 + n = b + n + 1 by omega] using hh (b + n)
      rw [← integral_sub hi1 hi0,
        show (fun n ↦ (h (b + 2 + n) - h (b + 1 + n)) - (h (b + 1 + n) - h (b + n))) =
          fun n ↦ d (b + 1 + n) - d (b + n) from funext fun n ↦ by
            dsimp only [d]; rw [show b + 1 + n + 1 = b + 2 + n by omega,
              show b + n + 1 = b + 1 + n by omega]]
      refine (abs_integral_add_one_sub_poissonMeasure_le hr'_ne hM hh).trans_eq ?_
      rw [hr'_coe, Real.sqrt_mul hr_pos.le]; ring
  obtain ⟨hi_inv, hint_inv⟩ := intervalIntegral_div_sqrt_one_sub
  calc |∫ θ in (0 : ℝ)..1, _|
    _ ≤ ∫ θ in (0 : ℝ)..1, |_| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ = ∫ θ in Ioc (0 : ℝ) 1, |_| := intervalIntegral.integral_of_le zero_le_one
    _ ≤ ∫ θ in Ioc (0 : ℝ) 1, (M * Real.sqrt 2 / Real.sqrt (r : ℝ)) * (θ / Real.sqrt (1 - θ)) :=
        integral_mono_ae hi_diff.abs.1 (hi_inv.const_mul (M * Real.sqrt 2 / Real.sqrt (r : ℝ))).1
          hpt_ae
    _ = ∫ θ in (0 : ℝ)..1, (M * Real.sqrt 2 / Real.sqrt (r : ℝ)) * (θ / Real.sqrt (1 - θ)) :=
        (intervalIntegral.integral_of_le zero_le_one).symm
    _ = (4 * Real.sqrt 2 / (3 * Real.sqrt (r : ℝ))) * M := by
        rw [intervalIntegral.integral_const_mul, hint_inv]; ring

/-- Barbour–Holst–Janson forward-difference bound for `1 ≤ m`:
`|poissonSteinSol r h (m + 1) - poissonSteinSol r h m| ≤ (3 / Real.sqrt (r : ℝ)) * M`
(`r ≠ 0`, `0 ≤ M`, `∀ j, |h (j + 1) - h j| ≤ M`). -/
theorem abs_poissonSteinSol_succ_sub_le_three_div_sqrt {r : ℝ≥0} (hr : r ≠ 0) {h : ℕ → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hh : ∀ j, |h (j + 1) - h j| ≤ M) {m : ℕ} (hm : 1 ≤ m) :
    |poissonSteinSol r h (m + 1) - poissonSteinSol r h m| ≤ (3 / Real.sqrt (r : ℝ)) * M := by
  have h42 := abs_poissonSteinSol_succ_sub_le_four_sqrt_two_div hr hM hh hm
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hconst : 4 * Real.sqrt 2 / (3 * Real.sqrt (r : ℝ)) ≤ 3 / Real.sqrt (r : ℝ) := by
    calc 4 * Real.sqrt 2 / (3 * Real.sqrt (r : ℝ))
      _ = (4 * Real.sqrt 2 / 3) / Real.sqrt (r : ℝ) := by ring
      _ ≤ 3 / Real.sqrt (r : ℝ) := div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  exact h42.trans (mul_le_mul_of_nonneg_right hconst hM)

private lemma abs_sub_add_le_of_fwdDiff_le_ge_one {g : ℕ → ℝ} {C : ℝ}
    (hC : ∀ m, 1 ≤ m → |g (m + 1) - g m| ≤ C) {b : ℕ} (hb : 1 ≤ b) (d : ℕ) :
    |g (b + d) - g b| ≤ C * (d : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc |g (b + (d + 1)) - g b|
      _ = |(g (b + d + 1) - g (b + d)) + (g (b + d) - g b)| := by rw [← add_assoc]; ring_nf
      _ ≤ |g (b + d + 1) - g (b + d)| + |g (b + d) - g b| := abs_add_le _ _
      _ ≤ C + C * (d : ℝ) := add_le_add (hC (b + d) (by omega)) ih
      _ = C * ((d + 1 : ℕ) : ℝ) := by push_cast; ring

/-- Barbour–Holst–Janson positive-support discrete Lipschitz bound (`1 ≤ a`, `1 ≤ b`):
`|poissonSteinSol r h a - poissonSteinSol r h b| ≤ (3 / √r) * M * |(a : ℝ) - (b : ℝ)|`
whenever `r ≠ 0`, `0 ≤ M`, and `∀ j, |h (j + 1) - h j| ≤ M`. -/
theorem abs_poissonSteinSol_sub_le_three_div_sqrt {r : ℝ≥0} (hr : r ≠ 0) {h : ℕ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hh : ∀ j, |h (j + 1) - h j| ≤ M) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |poissonSteinSol r h a - poissonSteinSol r h b| ≤
      (3 / Real.sqrt (r : ℝ)) * M * |(a : ℝ) - (b : ℝ)| := by
  have hstep : ∀ m, 1 ≤ m → |poissonSteinSol r h (m + 1) - poissonSteinSol r h m| ≤
      (3 / Real.sqrt (r : ℝ)) * M := fun m hm ↦
    abs_poissonSteinSol_succ_sub_le_three_div_sqrt hr hM hh hm
  rcases le_total b a with hba | hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    have hd : |((b + d : ℕ) : ℝ) - (b : ℝ)| = (d : ℝ) := by
      push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg d)]
    simpa [hd] using abs_sub_add_le_of_fwdDiff_le_ge_one hstep hb d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [abs_sub_comm (poissonSteinSol r h a), abs_sub_comm (a : ℝ)]
    have hd : |((a + d : ℕ) : ℝ) - (a : ℝ)| = (d : ℝ) := by
      push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg d)]
    simpa [hd] using abs_sub_add_le_of_fwdDiff_le_ge_one hstep ha d

/-! ### 3. Discrete Size-Bias Coupling `W₁` Poisson Approximation Bounds and Benchmarks -/

/-- Under a probability measure `P`, any discrete size-bias coupling `Ws` of `W : Ω → ℕ` has law
`P.map Ws = natSizeBias (P.map W)`. -/
theorem IsDiscreteSizeBiasCoupling.map_eq_natSizeBias {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W Ws : Ω → ℕ}
    (h : IsDiscreteSizeBiasCoupling P W Ws) : P.map Ws = natSizeBias (P.map W) := by
  rcases isDiscreteSizeBiasCoupling_iff.mp h with ⟨hW, hWs, hW_int, hW_pos, hid⟩
  have hmap_int : Integrable (fun k : ℕ ↦ (k : ℝ)) (P.map W) :=
    (integrable_map_measure measurable_from_nat.aestronglyMeasurable hW.aemeasurable).mpr hW_int
  have hmap_mean : ∫ k : ℕ, (k : ℝ) ∂(P.map W) = ∫ ω, (W ω : ℝ) ∂P :=
    integral_map hW.aemeasurable measurable_from_nat.aestronglyMeasurable
  have hcast_eq : (fun k : ℕ ↦ (k : ℝ≥0∞)) = fun k : ℕ ↦ ENNReal.ofReal (k : ℝ) := by ext k; simp
  have hlint_eq : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂(P.map W) = ENNReal.ofReal (∫ ω, (W ω : ℝ) ∂P) := by
    rw [hcast_eq, ← ofReal_integral_eq_lintegral_ofReal hmap_int
      (Filter.Eventually.of_forall fun k ↦ Nat.cast_nonneg k), hmap_mean]
  have hprob_sb : IsProbabilityMeasure (natSizeBias (P.map W)) := isProbabilityMeasure_natSizeBias
    (hlint_eq ▸ ENNReal.ofReal_pos.mpr hW_pos) (hlint_eq ▸ ENNReal.ofReal_ne_top)
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  let g : ℕ → ℝ := ({k} : Set ℕ).indicator (fun _ ↦ (1 : ℝ))
  have hg_bdd : ∃ B, ∀ j, |g j| ≤ B := ⟨1, fun j ↦ by
    dsimp only [g]; by_cases hj : j = k <;> simp [hj]⟩
  have h_lhs : (P.map Ws).real {k} = ∫ ω, g (Ws ω) ∂P := by
    rw [← integral_map hWs.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      integral_indicator_const _ (measurableSet_singleton k), smul_eq_mul, mul_one]
  have h_rhs : (natSizeBias (P.map W)).real {k} =
      (∫ ω, (W ω : ℝ) ∂P)⁻¹ * ∫ ω, (W ω : ℝ) * g (W ω) ∂P := by
    have hmul_int : ∫ m : ℕ, (m : ℝ) * g m ∂(P.map W) = ∫ ω, (W ω : ℝ) * g (W ω) ∂P :=
      integral_map hW.aemeasurable
        (measurable_from_nat.mul Measurable.of_discrete).aestronglyMeasurable
    have h_ind : (natSizeBias (P.map W)).real {k} = ∫ m : ℕ, g m ∂natSizeBias (P.map W) := by
      rw [integral_indicator_const _ (measurableSet_singleton k), smul_eq_mul, mul_one]
    rw [h_ind, integral_natSizeBias_of_integrable hmap_int g, hmap_mean, hmul_int]
  rw [h_lhs, h_rhs, hid g hg_bdd, ← mul_assoc, inv_mul_cancel₀ hW_pos.ne', one_mul]

/-- Any pair `(W, Ws)` of `ℕ`-valued random variables on a probability space `(Ω, P)` with
`W ∈ L¹(P)` and `P.map Ws = natSizeBias (P.map W)` forms a discrete size-bias coupling. -/
theorem isDiscreteSizeBiasCoupling_of_map_eq_natSizeBias {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W Ws : Ω → ℕ} (hW : Measurable W)
    (hWs : Measurable Ws) (hW_int : Integrable (fun ω ↦ (W ω : ℝ)) P)
    (hWs_bias : P.map Ws = natSizeBias (P.map W)) :
    IsDiscreteSizeBiasCoupling P W Ws := by
  have hmap_int : Integrable (fun k : ℕ ↦ (k : ℝ)) (P.map W) :=
    (integrable_map_measure measurable_from_nat.aestronglyMeasurable hW.aemeasurable).mpr hW_int
  have hmap_mean : ∫ k : ℕ, (k : ℝ) ∂(P.map W) = ∫ ω, (W ω : ℝ) ∂P :=
    integral_map hW.aemeasurable measurable_from_nat.aestronglyMeasurable
  have hmean_pos : 0 < ∫ ω, (W ω : ℝ) ∂P := by
    refine lt_of_le_of_ne (integral_nonneg fun ω ↦ Nat.cast_nonneg (W ω)) fun h0 ↦ ?_
    have hlint0 : ∫⁻ k : ℕ, ((k : ℝ≥0) : ℝ≥0∞) ∂(P.map W) = 0 := by
      have hcast : (fun k : ℕ ↦ ((k : ℝ≥0) : ℝ≥0∞)) = fun k : ℕ ↦ ENNReal.ofReal (k : ℝ) := by
        ext k; simp
      rw [hcast, ← ofReal_integral_eq_lintegral_ofReal hmap_int
          (Filter.Eventually.of_forall fun k ↦ Nat.cast_nonneg k),
        hmap_mean, ← h0, ENNReal.ofReal_zero]
    have hzero : natSizeBias (P.map W) = 0 := by
      rw [natSizeBias_def]; exact Measure.weighted_eq_zero_of_lintegral_eq_zero hlint0
    have huniv := congrArg (fun ν : Measure ℕ ↦ ν Set.univ) (hWs_bias.trans hzero)
    rw [Measure.map_apply hWs MeasurableSet.univ, Set.preimage_univ, measure_univ,
      FunLike.coe_zero, Pi.zero_apply] at huniv
    exact one_ne_zero huniv
  refine isDiscreteSizeBiasCoupling_iff.mpr ⟨hW, hWs, hW_int, hmean_pos, fun g _ ↦ ?_⟩
  have h_eq1 : ∫ ω, g (Ws ω) ∂P = ∫ k, g k ∂natSizeBias (P.map W) := by
    rw [← hWs_bias, integral_map hWs.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  have h_eq2 : ∫ k : ℕ, (k : ℝ) * g k ∂(P.map W) = ∫ ω, (W ω : ℝ) * g (W ω) ∂P :=
    integral_map hW.aemeasurable
      (measurable_from_nat.mul Measurable.of_discrete).aestronglyMeasurable
  rw [h_eq1, integral_natSizeBias_of_integrable hmap_int g, hmap_mean, h_eq2, ← mul_assoc,
    mul_inv_cancel₀ hmean_pos.ne', one_mul]

/-- Any random variable `Ws : Ω → ℕ` whose law is a count size-biased measure `natSizeBias μ`
satisfies `1 ≤ Ws ω` `P`-almost surely. -/
theorem ae_one_le_of_map_eq_natSizeBias {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ws : Ω → ℕ} (hWs : Measurable Ws) {μ : Measure ℕ} (hWs_bias : P.map Ws = natSizeBias μ) :
    ∀ᵐ ω ∂P, 1 ≤ Ws ω := by
  have h0 : P (Ws ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply hWs (measurableSet_singleton 0), hWs_bias, natSizeBias_singleton_zero]
  have hne : ∀ᵐ ω ∂P, Ws ω ≠ 0 := by
    rw [ae_iff]; simpa [Classical.not_not, Set.preimage, Set.mem_singleton_iff] using h0
  exact hne.mono fun ω hω ↦ Nat.one_le_iff_ne_zero.mpr hω

/-- Any discrete size-bias coupling `Ws` of `W` satisfies `1 ≤ Ws ω` `P`-almost surely. -/
theorem IsDiscreteSizeBiasCoupling.ae_one_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W Ws : Ω → ℕ} (h : IsDiscreteSizeBiasCoupling P W Ws) :
    ∀ᵐ ω ∂P, 1 ≤ Ws ω :=
  ae_one_le_of_map_eq_natSizeBias (isDiscreteSizeBiasCoupling_iff.mp h).2.1 h.map_eq_natSizeBias

private lemma hasFiniteMoment_one_of_integrable_natCast {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) : TauCeti.HasFiniteMoment 1 μ := by
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℕ))
    measurable_edist_right.aestronglyMeasurable]
  refine (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable hμ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun k ↦ ?_)).2 (memLp_one_iff_integrable.mpr hμ)
  rw [edist_comm, edist_dist, Nat.dist_eq, Nat.cast_zero, sub_zero,
    abs_of_nonneg (Nat.cast_nonneg k), Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (Nat.cast_nonneg k), eNorm_eq_self]

private lemma wassersteinEDist_one_map_natCast (μ ν : Measure ℕ) :
    TauCeti.wassersteinEDist 1 (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ)) =
      TauCeti.wassersteinEDist 1 μ ν :=
  TauCeti.wassersteinEDist_map_eq MeasurableEmbedding.natCast
    (isometry_iff_dist_eq.mpr fun m n ↦ Nat.dist_cast_real m n) μ ν

/-- **Discrete Size-Bias Coupling `W₁` Bound for Poisson Approximation (`Measure ℕ`)**:
if `Ws` is a discrete size-bias coupling of `W : Ω → ℕ` on a probability space `(Ω, P)` with
`Ws` integrable in `L¹(P)` and rate `r := Real.toNNReal (∫ ω, (W ω : ℝ) ∂P)`, then
`W₁(P.map W, Po(r)) ≤ ENNReal.ofReal (3 * √r * ∫ ω, |(W ω : ℝ) + 1 - (Ws ω : ℝ)| ∂P)`. -/
theorem wassersteinEDist_one_poissonMeasure_le_of_isDiscreteSizeBiasCoupling {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W Ws : Ω → ℕ}
    (h : IsDiscreteSizeBiasCoupling P W Ws)
    (hWs_int : Integrable (fun ω ↦ (Ws ω : ℝ)) P) :
    let r : ℝ≥0 := Real.toNNReal (∫ ω, (W ω : ℝ) ∂P)
    TauCeti.wassersteinEDist 1 (P.map W) (poissonMeasure r) ≤
      ENNReal.ofReal (3 * Real.sqrt (r : ℝ) * ∫ ω, |(W ω : ℝ) + 1 - (Ws ω : ℝ)| ∂P) := by
  intro r
  have hae_ge1 : ∀ᵐ ω ∂P, 1 ≤ Ws ω := h.ae_one_le
  rcases isDiscreteSizeBiasCoupling_iff.mp h with ⟨hW, hWs, hW_int, hW_pos, hid⟩
  have hr_coe : (r : ℝ) = ∫ ω, (W ω : ℝ) ∂P := Real.coe_toNNReal _ hW_pos.le
  have hr_pos : 0 < (r : ℝ) := hr_coe ▸ hW_pos
  have hr_ne : r ≠ 0 := NNReal.coe_ne_zero.mp hr_pos.ne'
  have hprob_W : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW MeasurableSet.univ]; simp⟩
  have hint_map : Integrable (fun k : ℕ ↦ (k : ℝ)) (P.map W) :=
    (integrable_map_measure measurable_from_nat.aestronglyMeasurable hW.aemeasurable).mpr hW_int
  have hint_po : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
  have hmom_W := hasFiniteMoment_one_of_integrable_natCast hint_map
  have hdiff_abs_int : Integrable (fun ω ↦ |(W ω : ℝ) + 1 - (Ws ω : ℝ)|) P :=
    ((hW_int.add (integrable_const 1)).sub hWs_int).abs
  rw [TauCeti.wassersteinEDist_one_eq_iSup hmom_W
    (hasFiniteMoment_one_of_integrable_natCast hint_po)]
  refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ?_
  have hfwd : ∀ j : ℕ, |f (j + 1) - f j| ≤ 1 := fun j ↦ by
    have hdist := hf.dist_le_mul (j + 1) j
    rw [Real.dist_eq, Nat.dist_eq, NNReal.coe_one, one_mul] at hdist
    push_cast at hdist
    simpa [add_sub_cancel_left, abs_one] using hdist
  let g : ℕ → ℝ := poissonSteinSol r f
  have hg_bdd : ∀ k : ℕ, |g k| ≤ 1 := abs_poissonSteinSol_le_of_fwdDiff_le hr_ne zero_le_one hfwd
  have hlip (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :=
    abs_poissonSteinSol_sub_le_three_div_sqrt hr_ne zero_le_one hfwd ha hb
  have hf_int_po : Integrable f (poissonMeasure r) :=
    integrable_poissonMeasure_of_fwdDiff_le r hfwd
  have hgW1_int : Integrable (fun ω ↦ g (W ω + 1)) P :=
    Integrable.of_bound (Measurable.of_discrete.comp (hW.add_const 1)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bdd _)
  have hgWs_int : Integrable (fun ω ↦ g (Ws ω)) P :=
    Integrable.of_bound (Measurable.of_discrete.comp hWs).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bdd _)
  have hg_map1 : Integrable (fun k : ℕ ↦ (r : ℝ) * g (k + 1)) (P.map W) :=
    (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun k ↦ by rw [Real.norm_eq_abs]; exact hg_bdd _)).const_mul _
  have hg_map2 : Integrable (fun k : ℕ ↦ (k : ℝ) * g k) (P.map W) :=
    hint_map.mono' (measurable_from_nat.mul Measurable.of_discrete).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg k) (hg_bdd k))
  have hexp_eq : ∫ k, f k ∂(P.map W) - ∫ k, f k ∂poissonMeasure r =
      (r : ℝ) * ∫ ω, (g (W ω + 1) - g (Ws ω)) ∂P := by
    calc ∫ k, f k ∂(P.map W) - ∫ k, f k ∂poissonMeasure r
      _ = ∫ k, (f k - ∫ m, f m ∂poissonMeasure r) ∂(P.map W) := by
          rw [integral_sub (hmom_W.integrable_of_lipschitzWith hf) (integrable_const _),
            integral_const, probReal_univ, one_smul]
      _ = ∫ k, poissonSteinOp r g k ∂(P.map W) := integral_congr_ae
          (Filter.Eventually.of_forall fun k ↦ (poissonSteinOp_poissonSteinSol r hf_int_po k).symm)
      _ = (∫ k, (r : ℝ) * g (k + 1) ∂(P.map W)) - ∫ k, (k : ℝ) * g k ∂(P.map W) := by
          simp_rw [poissonSteinOp_apply]; exact integral_sub hg_map1 hg_map2
      _ = (r : ℝ) * ∫ ω, g (W ω + 1) ∂P - ∫ ω, (W ω : ℝ) * g (W ω) ∂P := by
          rw [integral_map hW.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
            integral_map (f := fun k : ℕ ↦ (k : ℝ) * g k) hW.aemeasurable
              (measurable_from_nat.mul Measurable.of_discrete).aestronglyMeasurable,
            integral_const_mul]
      _ = (r : ℝ) * ∫ ω, (g (W ω + 1) - g (Ws ω)) ∂P := by
          rw [hid g ⟨1, hg_bdd⟩, ← hr_coe, ← mul_sub, ← integral_sub hgW1_int hgWs_int]
  have hsqrt_eq : (r : ℝ) * (3 / Real.sqrt (r : ℝ)) = 3 * Real.sqrt (r : ℝ) := by
    have hsq_ne : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    calc (r : ℝ) * (3 / Real.sqrt (r : ℝ))
      _ = (Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ)) * (3 / Real.sqrt (r : ℝ)) := by
          rw [Real.mul_self_sqrt hr_pos.le]
      _ = 3 * Real.sqrt (r : ℝ) := by field_simp
  calc ∫ k, f k ∂(P.map W) - ∫ k, f k ∂poissonMeasure r
    _ ≤ |∫ k, f k ∂(P.map W) - ∫ k, f k ∂poissonMeasure r| := le_abs_self _
    _ = (r : ℝ) * |∫ ω, (g (W ω + 1) - g (Ws ω)) ∂P| := by
        rw [hexp_eq, abs_mul, abs_of_pos hr_pos]
    _ ≤ (r : ℝ) * ∫ ω, |g (W ω + 1) - g (Ws ω)| ∂P :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hr_pos.le
    _ ≤ (r : ℝ) * ∫ ω, ((3 / Real.sqrt (r : ℝ)) * 1 * |(W ω : ℝ) + 1 - (Ws ω : ℝ)|) ∂P := by
        refine mul_le_mul_of_nonneg_left (integral_mono_ae (hgW1_int.sub hgWs_int).abs
          (hdiff_abs_int.const_mul _) ?_) hr_pos.le
        filter_upwards [hae_ge1] with ω hω
        simpa only [Nat.cast_add, Nat.cast_one] using hlip (W ω + 1) (Ws ω) (by omega) hω
    _ = 3 * Real.sqrt (r : ℝ) * ∫ ω, |(W ω : ℝ) + 1 - (Ws ω : ℝ)| ∂P := by
        simp_rw [mul_one]; rw [integral_const_mul, ← mul_assoc, hsqrt_eq]

/-- Real-valued `W₁` bound on `Measure ℕ` under a discrete size-bias coupling. -/
theorem toReal_wassersteinEDist_one_poissonMeasure_le_of_isDiscreteSizeBiasCoupling {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W Ws : Ω → ℕ}
    (h : IsDiscreteSizeBiasCoupling P W Ws) (hWs_int : Integrable (fun ω ↦ (Ws ω : ℝ)) P) :
    let r : ℝ≥0 := Real.toNNReal (∫ ω, (W ω : ℝ) ∂P)
    (TauCeti.wassersteinEDist 1 (P.map W) (poissonMeasure r)).toReal ≤
      3 * Real.sqrt (r : ℝ) * ∫ ω, |(W ω : ℝ) + 1 - (Ws ω : ℝ)| ∂P :=
  ENNReal.toReal_le_of_le_ofReal (by positivity)
    (wassersteinEDist_one_poissonMeasure_le_of_isDiscreteSizeBiasCoupling h hWs_int)

/-- **Discrete Size-Bias Coupling `W₁` Bound for Poisson Approximation (`Measure ℝ`)**:
for a discrete size-bias coupling `(W, Ws)` on `(Ω, P)` with `Ws ∈ L¹(P)` and
`r := Real.toNNReal (∫ ω, (W ω : ℝ) ∂P)`,
`W₁(P.map (W · : ℝ), (Po(r)).map Nat.cast) ≤`
`ENNReal.ofReal (3 * √r * ∫ ω, |(W ω : ℝ) + 1 - (Ws ω : ℝ)| ∂P)`. -/
theorem wassersteinEDist_one_map_natCast_poissonMeasure_le_of_isDiscreteSizeBiasCoupling
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W Ws : Ω → ℕ}
    (h : IsDiscreteSizeBiasCoupling P W Ws) (hWs_int : Integrable (fun ω ↦ (Ws ω : ℝ)) P) :
    let r : ℝ≥0 := Real.toNNReal (∫ ω, (W ω : ℝ) ∂P)
    TauCeti.wassersteinEDist 1 (P.map fun ω ↦ (W ω : ℝ)) ((poissonMeasure r).map Nat.cast) ≤
      ENNReal.ofReal (3 * Real.sqrt (r : ℝ) * ∫ ω, |(W ω : ℝ) + 1 - (Ws ω : ℝ)| ∂P) := by
  intro r
  have hW : Measurable W := (isDiscreteSizeBiasCoupling_iff.mp h).1
  rw [show (P.map fun ω ↦ (W ω : ℝ)) = (P.map W).map (Nat.cast : ℕ → ℝ) from
      (Measure.map_map measurable_from_nat hW).symm,
    wassersteinEDist_one_map_natCast]
  exact wassersteinEDist_one_poissonMeasure_le_of_isDiscreteSizeBiasCoupling h hWs_int

/-- Real-valued `W₁` bound on `Measure ℝ` via `Nat.cast` under a discrete size-bias coupling. -/
theorem toReal_wassersteinEDist_one_map_natCast_poissonMeasure_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W Ws : Ω → ℕ}
    (h : IsDiscreteSizeBiasCoupling P W Ws) (hWs_int : Integrable (fun ω ↦ (Ws ω : ℝ)) P) :
    let r : ℝ≥0 := Real.toNNReal (∫ ω, (W ω : ℝ) ∂P)
    (TauCeti.wassersteinEDist 1 (P.map fun ω ↦ (W ω : ℝ)) ((poissonMeasure r).map Nat.cast)).toReal
      ≤ 3 * Real.sqrt (r : ℝ) * ∫ ω, |(W ω : ℝ) + 1 - (Ws ω : ℝ)| ∂P :=
  ENNReal.toReal_le_of_le_ofReal (by positivity)
    (wassersteinEDist_one_map_natCast_poissonMeasure_le_of_isDiscreteSizeBiasCoupling h hWs_int)

/-- `W₁` Poisson approximation bound on `Measure ℕ` directly from
`P.map Ws = natSizeBias (P.map W)`. -/
theorem wassersteinEDist_one_poissonMeasure_le_of_map_eq_natSizeBias {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W Ws : Ω → ℕ} (hW : Measurable W)
    (hWs : Measurable Ws) (hW_int : Integrable (fun ω ↦ (W ω : ℝ)) P)
    (hWs_int : Integrable (fun ω ↦ (Ws ω : ℝ)) P)
    (hWs_bias : P.map Ws = natSizeBias (P.map W)) :
    let r : ℝ≥0 := Real.toNNReal (∫ ω, (W ω : ℝ) ∂P)
    TauCeti.wassersteinEDist 1 (P.map W) (poissonMeasure r) ≤
      ENNReal.ofReal (3 * Real.sqrt (r : ℝ) * ∫ ω, |(W ω : ℝ) + 1 - (Ws ω : ℝ)| ∂P) :=
  wassersteinEDist_one_poissonMeasure_le_of_isDiscreteSizeBiasCoupling
    (isDiscreteSizeBiasCoupling_of_map_eq_natSizeBias hW hWs hW_int hWs_bias) hWs_int

/-- Real-valued `W₁` Poisson approximation bound on `Measure ℕ` directly from
`P.map Ws = natSizeBias (P.map W)`. -/
theorem toReal_wassersteinEDist_one_poissonMeasure_le_of_map_eq_natSizeBias {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W Ws : Ω → ℕ}
    (hW : Measurable W) (hWs : Measurable Ws) (hW_int : Integrable (fun ω ↦ (W ω : ℝ)) P)
    (hWs_int : Integrable (fun ω ↦ (Ws ω : ℝ)) P)
    (hWs_bias : P.map Ws = natSizeBias (P.map W)) :
    let r : ℝ≥0 := Real.toNNReal (∫ ω, (W ω : ℝ) ∂P)
    (TauCeti.wassersteinEDist 1 (P.map W) (poissonMeasure r)).toReal ≤
      3 * Real.sqrt (r : ℝ) * ∫ ω, |(W ω : ℝ) + 1 - (Ws ω : ℝ)| ∂P :=
  toReal_wassersteinEDist_one_poissonMeasure_le_of_isDiscreteSizeBiasCoupling
    (isDiscreteSizeBiasCoupling_of_map_eq_natSizeBias hW hWs hW_int hWs_bias) hWs_int

/-- `W₁` Poisson approximation bound on `Measure ℝ` via `Nat.cast` directly from
`P.map Ws = natSizeBias (P.map W)`. -/
theorem wassersteinEDist_one_map_natCast_poissonMeasure_le_of_map_eq_natSizeBias {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W Ws : Ω → ℕ}
    (hW : Measurable W) (hWs : Measurable Ws) (hW_int : Integrable (fun ω ↦ (W ω : ℝ)) P)
    (hWs_int : Integrable (fun ω ↦ (Ws ω : ℝ)) P)
    (hWs_bias : P.map Ws = natSizeBias (P.map W)) :
    let r : ℝ≥0 := Real.toNNReal (∫ ω, (W ω : ℝ) ∂P)
    TauCeti.wassersteinEDist 1 (P.map fun ω ↦ (W ω : ℝ)) ((poissonMeasure r).map Nat.cast) ≤
      ENNReal.ofReal (3 * Real.sqrt (r : ℝ) * ∫ ω, |(W ω : ℝ) + 1 - (Ws ω : ℝ)| ∂P) :=
  wassersteinEDist_one_map_natCast_poissonMeasure_le_of_isDiscreteSizeBiasCoupling
    (isDiscreteSizeBiasCoupling_of_map_eq_natSizeBias hW hWs hW_int hWs_bias) hWs_int

/-- Real-valued `W₁` Poisson approximation bound on `Measure ℝ` via `Nat.cast` directly from
`P.map Ws = natSizeBias (P.map W)`. -/
theorem toReal_wassersteinEDist_one_map_natCast_poissonMeasure_le_of_map_eq_natSizeBias
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W Ws : Ω → ℕ}
    (hW : Measurable W) (hWs : Measurable Ws) (hW_int : Integrable (fun ω ↦ (W ω : ℝ)) P)
    (hWs_int : Integrable (fun ω ↦ (Ws ω : ℝ)) P)
    (hWs_bias : P.map Ws = natSizeBias (P.map W)) :
    let r : ℝ≥0 := Real.toNNReal (∫ ω, (W ω : ℝ) ∂P)
    (TauCeti.wassersteinEDist 1 (P.map fun ω ↦ (W ω : ℝ)) ((poissonMeasure r).map Nat.cast)).toReal
      ≤ 3 * Real.sqrt (r : ℝ) * ∫ ω, |(W ω : ℝ) + 1 - (Ws ω : ℝ)| ∂P :=
  toReal_wassersteinEDist_one_map_natCast_poissonMeasure_le
    (isDiscreteSizeBiasCoupling_of_map_eq_natSizeBias hW hWs hW_int hWs_bias) hWs_int

/-- Sharpness witness for `1 ≤ m` in `abs_poissonSteinSol_succ_sub_le_three_div_sqrt`: for
`h j = (j : ℝ)` (`1`-Lipschitz) at rate `r = 16`, the `m = 0` difference has magnitude
`|poissonSteinSol 16 h 1 - poissonSteinSol 16 h 0| = 1 > 3 / √16 = 3 / 4`. -/
theorem abs_poissonSteinSol_16_natCast_one_sub_zero :
    |poissonSteinSol 16 (fun j ↦ (j : ℝ)) 1 - poissonSteinSol 16 (fun j ↦ (j : ℝ)) 0| = 1 ∧
      3 / Real.sqrt (16 : ℝ) <
        |poissonSteinSol 16 (fun j ↦ (j : ℝ)) 1 - poissonSteinSol 16 (fun j ↦ (j : ℝ)) 0| := by
  have h0 : poissonSteinSol 16 (fun j ↦ (j : ℝ)) 0 = 0 := poissonSteinSol_zero 16 _
  have h1 : poissonSteinSol 16 (fun j ↦ (j : ℝ)) 1 = -1 := by
    rw [poissonSteinSol_succ_of_ne_zero (by norm_num : (16 : ℝ≥0) ≠ 0),
      TauCeti.Probability.integral_natCast_poissonMeasure 16]
    norm_num
  have hsq : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h0, h1, hsq]; norm_num

/-- Poisson fixed-point benchmark: applying the discrete size-bias `W₁` bound to the canonical
shift coupling `(id, Nat.succ)` under `poissonMeasure r` (`r ≠ 0`) recovers the exact `0`
Wasserstein distance. -/
theorem wassersteinEDist_one_poissonMeasure_self_via_sizeBias {r : ℝ≥0} (hr : r ≠ 0) :
    let P : Measure ℕ := poissonMeasure r
    (TauCeti.wassersteinEDist 1 (P.map id) (poissonMeasure r)).toReal = 0 := by
  intro P
  have hcoup := isDiscreteSizeBiasCoupling_poissonMeasure_add_one hr
  have hWs_int : Integrable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) P := by
    have hk : Integrable (fun k : ℕ ↦ (k : ℝ)) P := by
      simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
    simpa [Nat.cast_add, Nat.cast_one] using hk.add (integrable_const (1 : ℝ))
  have hbound := toReal_wassersteinEDist_one_poissonMeasure_le_of_isDiscreteSizeBiasCoupling
    hcoup hWs_int
  dsimp only at hbound
  have hmean : Real.toNNReal (∫ k : ℕ, ((id k : ℕ) : ℝ) ∂P) = r := by
    dsimp only [id, P]
    rw [TauCeti.Probability.integral_natCast_poissonMeasure r, Real.toNNReal_coe]
  have hzero : ∫ k : ℕ, |((id k : ℕ) : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)| ∂P = 0 := by simp [id]
  rw [hmean, hzero, mul_zero] at hbound
  exact le_antisymm hbound ENNReal.toReal_nonneg

private lemma integral_natCast_binomial (k : ℕ) (p : unitInterval) :
    ∫ n : ℕ, (n : ℝ) ∂binomial k p = (k : ℝ) * (p : ℝ) := by
  have hlaw : HasLaw (id : ℝ → ℝ) Bin(ℝ, k, p) Bin(ℝ, k, p) := HasLaw.id
  have hmean := integral_of_hasLaw_binomial hlaw
  rw [integral_map Measurable.of_discrete.aemeasurable measurable_id.aestronglyMeasurable] at hmean
  simpa [mul_comm] using hmean

/-- Concrete Binomial `W₁` Poisson approximation benchmark: for every `n : ℕ` and
`p : unitInterval`,
`(TauCeti.wassersteinEDist 1 (binomial n p) (poissonMeasure (n * toNNReal p))).toReal ≤`
`3 * √(n * p) * p`. -/
theorem toReal_wassersteinEDist_one_binomial_poissonMeasure_le (n : ℕ) (p : unitInterval) :
    (TauCeti.wassersteinEDist 1 (binomial n p)
      (poissonMeasure ((n : ℝ≥0) * unitInterval.toNNReal p))).toReal ≤
      3 * Real.sqrt ((n : ℝ) * (p : ℝ)) * (p : ℝ) := by
  cases n with
  | zero =>
    simp [binomial_zero, TauCeti.Probability.poissonMeasure_zero, TauCeti.wassersteinEDist_self]
  | succ m =>
    by_cases hp : p = 0
    · subst hp
      have hbin0 : binomial (m + 1) 0 = Measure.dirac 0 := by
        refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
        cases k <;> simp [binomial_real_singleton]
      simp [hbin0, TauCeti.Probability.poissonMeasure_zero, TauCeti.wassersteinEDist_self]
    · let P : Measure (ℕ × ℕ) := (binomial m p).prod (binomial 1 p)
      let W : ℕ × ℕ → ℕ := fun x ↦ x.1 + x.2
      let Ws : ℕ × ℕ → ℕ := fun x ↦ x.1 + 1
      have hW_meas : Measurable W := Measurable.of_discrete
      have hWs_meas : Measurable Ws := Measurable.of_discrete
      have hW_map : P.map W = binomial (m + 1) p := by
        change (binomial m p ∗ binomial 1 p) = binomial (m + 1) p
        exact TauCeti.Probability.binomial_conv_binomial m 1 p
      have hWs_map : P.map Ws = natSizeBias (P.map W) := by
        rw [hW_map, natSizeBias_binomial_succ m hp]
        change ((binomial m p).prod (binomial 1 p)).map (fun x : ℕ × ℕ ↦ Nat.succ x.1) =
          (binomial m p).map Nat.succ
        rw [show (fun x : ℕ × ℕ ↦ Nat.succ x.1) = Nat.succ ∘ Prod.fst from rfl,
          ← Measure.map_map Measurable.of_discrete measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul]
      have hW_int : Integrable (fun x ↦ (W x : ℝ)) P := by
        rw [show (fun x ↦ (W x : ℝ)) = (Nat.cast : ℕ → ℝ) ∘ W from rfl,
          ← integrable_map_measure measurable_from_nat.aestronglyMeasurable hW_meas.aemeasurable,
          hW_map]
        exact integrable_binomial _
      have hWs_int : Integrable (fun x ↦ (Ws x : ℝ)) P := by
        rw [show (fun x ↦ (Ws x : ℝ)) = (Nat.cast : ℕ → ℝ) ∘ Ws from rfl,
          ← integrable_map_measure measurable_from_nat.aestronglyMeasurable hWs_meas.aemeasurable,
          hWs_map, hW_map, natSizeBias_binomial_succ m hp,
          integrable_map_measure measurable_from_nat.aestronglyMeasurable
            Measurable.of_discrete.aemeasurable]
        exact integrable_binomial _
      have hbound := toReal_wassersteinEDist_one_poissonMeasure_le_of_map_eq_natSizeBias
        hW_meas hWs_meas hW_int hWs_int hWs_map
      dsimp only at hbound
      have hW_mean : ∫ x, (W x : ℝ) ∂P = ((m + 1 : ℕ) : ℝ) * (p : ℝ) := by
        rw [← integral_map (f := (Nat.cast : ℕ → ℝ)) hW_meas.aemeasurable
          measurable_from_nat.aestronglyMeasurable, hW_map]
        exact integral_natCast_binomial (m + 1) p
      have hrate : Real.toNNReal (∫ x, (W x : ℝ) ∂P) =
          (((m + 1 : ℕ) : ℝ≥0) * unitInterval.toNNReal p) := by
        rw [hW_mean]; ext
        rw [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) p.2.1)]
        simp [unitInterval.coe_toNNReal]
      have hdiff_int : ∫ x, |(W x : ℝ) + 1 - (Ws x : ℝ)| ∂P = (p : ℝ) := by
        have hrew : (fun x : ℕ × ℕ ↦ |(W x : ℝ) + 1 - (Ws x : ℝ)|) =
            (fun x : ℕ × ℕ ↦ (x.2 : ℝ)) := by
          ext x; dsimp only [W, Ws]; push_cast
          rw [show (x.1 : ℝ) + (x.2 : ℝ) + 1 - ((x.1 : ℝ) + 1) = (x.2 : ℝ) by ring,
            abs_of_nonneg (Nat.cast_nonneg _)]
        rw [hrew, ← integral_map (f := (Nat.cast : ℕ → ℝ)) measurable_snd.aemeasurable
          measurable_from_nat.aestronglyMeasurable, Measure.map_snd_prod, measure_univ, one_smul]
        simpa using integral_natCast_binomial 1 p
      rw [hW_map, hrate, hdiff_int] at hbound; simpa using hbound

end ProbabilityTheory
