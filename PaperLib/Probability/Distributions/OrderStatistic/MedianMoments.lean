/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.Distributions.Stable.PDF

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Data.Fin.Tuple.OrderStatistic
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Stable.Cdf
import TauCeti.Probability.Distributions.Stable.Moments
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.Distributions.Stable.SecondMoment
import TauCeti.Probability.Distributions.Stable.Support

/-!
# Sample Median Loss Minimality, Density, and Symmetric Stable Moments

Deterministic and distributional properties of `ProbabilityTheory.centralSampleMedian` at odd
sample sizes `n = 2 * r + 1`, culminating in Maritz–Jarrett moment identities and uniform
`O(1 / n)` second-moment bounds under standard symmetric `α`-stable laws (`α ∈ Set.Ioc 1 2`).

1. **Quantitative `ℓ₁`-loss minimality**: `centralSampleMedian x` uniquely minimizes
   `m ↦ (2 * r + 1)⁻¹ * ∑ i, |m - x i|` with margin `(2 * r + 1)⁻¹ * |m - centralSampleMedian x|`.
2. **Binomial concentration, distribution function, and Maritz–Jarrett density**: cylinder
   partitioning yields binomial tail bounds, the incomplete-binomial cumulative distribution
   function, and—for continuous nonnegative Lebesgue density `p`—the exact median density and
   Maritz–Jarrett expectation formulas.
3. **Symmetry and standard symmetric `α`-stable moments**: for `α ∈ Set.Ioc 1 2` and `1 ≤ r`,
   the sample median of independent `stableMeasure α 0 1 0` draws lies in `L²`, has mean zero,
   satisfies the Maritz–Jarrett second-moment identity, and obeys a uniform `K / (2 * r + 1)`
   variance bound, whereas at `n = 1` `L²` holds for `α = 2` and fails for `α ∈ Set.Ioo 1 2`.

## References

* P. J. Bickel, *Some contributions to the theory of order statistics*, Proc. Fifth Berkeley Symp.
  Math. Statist. Probab., Vol. 1, 575–591, 1967.
* J. S. Maritz and R. G. Jarrett, *A note on estimating the variance of the sample median*, J.
  Amer. Statist. Assoc. **73** (1978), 194–196.
* J. P. Nolan, *Univariate Stable Distributions: Models for Heavy Tailed Data*, Springer, 2020.

## Main declarations

* `ProbabilityTheory.l1SampleLoss_centralSampleMedian_add_le`,
  `ProbabilityTheory.isMinOn_l1SampleLoss_iff_eq_centralSampleMedian`,
  `ProbabilityTheory.setOf_isMinOn_l1SampleLoss_odd`: odd-sample `ℓ₁` minimality and uniqueness.
* `ProbabilityTheory.centralSampleMedianWeight`: combinatorial weight `(2 * r + 1)! / (r! * r!)`.
* `ProbabilityTheory.measureReal_gt_centralSampleMedian_le`,
  `ProbabilityTheory.measureReal_lt_abs_centralSampleMedian_le`: binomial tail inequalities.
* `ProbabilityTheory.cdf_map_centralSampleMedian_odd`,
  `ProbabilityTheory.map_centralSampleMedian_eq_withDensity`,
  `ProbabilityTheory.integrable_comp_centralSampleMedian_iff`,
  `ProbabilityTheory.integral_comp_centralSampleMedian_eq`,
  `ProbabilityTheory.integral_comp_centralSampleMedian_eq_volume`: distribution, density, and
  Maritz–Jarrett expectation identities.
* `ProbabilityTheory.integral_centralSampleMedian_eq_zero_of_map_neg`: zero mean under symmetry.
* `ProbabilityTheory.stableSampleMedianVar`,
  `ProbabilityTheory.map_centralSampleMedian_stableMeasure_eq_withDensity`,
  `ProbabilityTheory.memLp_two_centralSampleMedian_stableMeasure`,
  `ProbabilityTheory.integrable_centralSampleMedian_stableMeasure`,
  `ProbabilityTheory.integral_centralSampleMedian_stableMeasure_eq_zero`,
  `ProbabilityTheory.integral_sq_centralSampleMedian_stableMeasure_eq`,
  `ProbabilityTheory.variance_centralSampleMedian_stableMeasure_eq`,
  `ProbabilityTheory.stableSampleMedianVar_eq_maritzJarrett`,
  `ProbabilityTheory.exists_stableSampleMedianVar_le_div`: `α`-stable sample median moments.
* `ProbabilityTheory.memLp_two_centralSampleMedian_fin_one_stableMeasure_two`,
  `ProbabilityTheory.not_memLp_two_centralSampleMedian_fin_one_stableMeasure`: `n = 1` sharpness.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Odd-sample empirical `ℓ₁`-loss minimality -/

section L1Minimality

private lemma sum_abs_sub_sorted_split {r : ℕ} (y : Fin (2 * r + 1) → ℝ) (c : ℝ) :
    ∑ k : Fin (2 * r + 1), |c - y k| = |c - y ⟨r, by omega⟩| +
      ∑ k : Fin r, (|c - y ⟨k.1, by omega⟩| + |c - y ⟨r + 1 + k.1, by omega⟩|) := by
  let g : ℕ → ℝ := fun k ↦ if hk : k < 2 * r + 1 then |c - y ⟨k, hk⟩| else 0
  have hfin : ∑ k : Fin (2 * r + 1), |c - y k| = ∑ k ∈ Finset.range (2 * r + 1), g k := by
    rw [← Fin.sum_univ_eq_sum_range g (2 * r + 1)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [g, k.isLt, ↓reduceDIte, Fin.eta]
  rw [hfin, congrArg Finset.range (by omega : 2 * r + 1 = (r + 1) + r), Finset.sum_range_add,
    Finset.sum_range_succ]
  have hr : g r = |c - y ⟨r, by omega⟩| := by
    have hr_lt : r < 2 * r + 1 := by omega
    simp only [g, hr_lt, ↓reduceDIte]
  have hsum : ∑ k ∈ Finset.range r, g k + ∑ k ∈ Finset.range r, g (r + 1 + k) =
      ∑ k : Fin r, (|c - y ⟨k.1, by omega⟩| + |c - y ⟨r + 1 + k.1, by omega⟩|) := by
    rw [← Fin.sum_univ_eq_sum_range g r,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ g (r + 1 + k)) r, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : k.1 < 2 * r + 1 := by omega
    have hk2 : r + 1 + k.1 < 2 * r + 1 := by omega
    simp only [g, hk1, hk2, ↓reduceDIte]
  linarith

private lemma abs_centralSampleMedian_sub_add_sum_le {r : ℕ} (x : Fin (2 * r + 1) → ℝ) (m : ℝ) :
    |m - centralSampleMedian x| + ∑ i : Fin (2 * r + 1), |centralSampleMedian x - x i| ≤
      ∑ i : Fin (2 * r + 1), |m - x i| := by
  let y : Fin (2 * r + 1) → ℝ := x ∘ Tuple.sort x
  have hy : Monotone y := Tuple.monotone_sort x
  have hmed : centralSampleMedian x = y ⟨r, by omega⟩ := by
    rw [centralSampleMedian_two_mul_add_one r x, TauCeti.orderStatistic_def]; rfl
  have hperm : ∀ c : ℝ, ∑ i : Fin (2 * r + 1), |c - x i| = ∑ k : Fin (2 * r + 1), |c - y k| :=
    fun c ↦ (Equiv.Perm.sum_comp (Tuple.sort x) Finset.univ (fun i ↦ |c - x i|) (by simp)).symm
  rw [hperm (centralSampleMedian x), hperm m, hmed, sum_abs_sub_sorted_split y (y ⟨r, by omega⟩),
    sum_abs_sub_sorted_split y m, sub_self, abs_zero, zero_add]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
  have h1 := abs_of_nonneg (sub_nonneg.mpr (hy (Fin.mk_le_mk.mpr k.isLt.le) :
    y ⟨k.1, by omega⟩ ≤ y ⟨r, by omega⟩))
  have h2 : |y ⟨r, by omega⟩ - y ⟨r + 1 + k.1, by omega⟩| =
      y ⟨r + 1 + k.1, by omega⟩ - y ⟨r, by omega⟩ := by
    rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr (hy (Fin.mk_le_mk.mpr (by omega))))
  have h3 : m - y ⟨k.1, by omega⟩ ≤ |m - y ⟨k.1, by omega⟩| := le_abs_self _
  have h4 : y ⟨r + 1 + k.1, by omega⟩ - m ≤ |m - y ⟨r + 1 + k.1, by omega⟩| := by
    rw [abs_sub_comm]; exact le_abs_self _
  linarith

/-- Quantitative `ℓ₁` minimality of the odd-sample median: shifting from `centralSampleMedian x`
to `m` increases empirical `ℓ₁` loss by at least `(2 * r + 1)⁻¹ * |m - centralSampleMedian x|`. -/
theorem l1SampleLoss_centralSampleMedian_add_le {r : ℕ} (x : Fin (2 * r + 1) → ℝ) (m : ℝ) :
    (((2 * r + 1 : ℕ) : ℝ)⁻¹ * |m - centralSampleMedian x|) +
        (((2 * r + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 * r + 1), |centralSampleMedian x - x i|) ≤
      ((2 * r + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 * r + 1), |m - x i| := by
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_centralSampleMedian_sub_add_sum_le x m) (by positivity)

/-- For odd sample size `2 * r + 1`, `m` minimizes `m' ↦ (2 * r + 1)⁻¹ * ∑ i, |m' - x i|` on
`Set.univ` if and only if `m = centralSampleMedian x`. -/
theorem isMinOn_l1SampleLoss_iff_eq_centralSampleMedian {r : ℕ} (x : Fin (2 * r + 1) → ℝ)
    (m : ℝ) :
    IsMinOn (fun m' : ℝ ↦ (((2 * r + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 * r + 1), |m' - x i|))
      Set.univ m ↔ m = centralSampleMedian x := by
  constructor
  · intro hmin
    have hle : ((2 * r + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 * r + 1), |m - x i| ≤
        ((2 * r + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 * r + 1), |centralSampleMedian x - x i| :=
      hmin (Set.mem_univ (centralSampleMedian x))
    have hquant := l1SampleLoss_centralSampleMedian_add_le x m
    have hpos : (0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hnonpos : ((2 * r + 1 : ℕ) : ℝ)⁻¹ * |m - centralSampleMedian x| ≤ 0 := by linarith
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right hnonpos hpos))
  · rintro rfl m' _
    change ((2 * r + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 * r + 1), |centralSampleMedian x - x i| ≤
      ((2 * r + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 * r + 1), |m' - x i|
    have hquant := l1SampleLoss_centralSampleMedian_add_le x m'
    have hnn : 0 ≤ ((2 * r + 1 : ℕ) : ℝ)⁻¹ * |m' - centralSampleMedian x| := by positivity
    linarith

/-- For odd sample size `2 * r + 1`, the set of global minimizers of the normalized empirical `ℓ₁`
loss equals `{centralSampleMedian x}`. -/
theorem setOf_isMinOn_l1SampleLoss_odd (r : ℕ) (x : Fin (2 * r + 1) → ℝ) :
    {m : ℝ | IsMinOn
      (fun m' : ℝ ↦ (((2 * r + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 * r + 1), |m' - x i|))
      Set.univ m} = {centralSampleMedian x} := by
  ext m
  exact ⟨fun h ↦
      Set.mem_singleton_iff.mpr ((isMinOn_l1SampleLoss_iff_eq_centralSampleMedian x m).mp h),
    fun h ↦
      (isMinOn_l1SampleLoss_iff_eq_centralSampleMedian x m).mpr (Set.mem_singleton_iff.mp h)⟩

end L1Minimality

/-! ### Combinatorial Maritz–Jarrett weight and incomplete binomial polynomial -/

section CombinatorialWeight

/-- Combinatorial order-statistic normalizing weight `(2 * r + 1)! / (r! * r!)`. -/
noncomputable def centralSampleMedianWeight (r : ℕ) : ℝ :=
  (Nat.factorial (2 * r + 1) : ℝ) / ((Nat.factorial r : ℝ) * (Nat.factorial r : ℝ))

/-- Unfolding identity for `ProbabilityTheory.centralSampleMedianWeight`. -/
theorem centralSampleMedianWeight_def (r : ℕ) :
    centralSampleMedianWeight r =
      (Nat.factorial (2 * r + 1) : ℝ) / ((Nat.factorial r : ℝ) * (Nat.factorial r : ℝ)) := by rfl

@[simp]
theorem centralSampleMedianWeight_zero : centralSampleMedianWeight 0 = 1 := by
  norm_num [centralSampleMedianWeight_def]

/-- Binomial representation `centralSampleMedianWeight r = (2 * r + 1) * Nat.choose (2 * r) r`. -/
theorem centralSampleMedianWeight_eq_mul_choose (r : ℕ) :
    centralSampleMedianWeight r = ((2 * r + 1 : ℕ) : ℝ) * (Nat.choose (2 * r) r : ℝ) := by
  rw [centralSampleMedianWeight_def]
  have hrf_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  rw [div_eq_iff (mul_ne_zero hrf_pos.ne' hrf_pos.ne')]
  have hchoose_nat : Nat.choose (2 * r) r * Nat.factorial r * Nat.factorial r =
      Nat.factorial (2 * r) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * r) (k := r) (by omega)
    rwa [show 2 * r - r = r by omega] at h
  have hnat : Nat.factorial (2 * r + 1) =
      (2 * r + 1) * Nat.choose (2 * r) r * (Nat.factorial r * Nat.factorial r) := by
    rw [Nat.factorial_succ (2 * r), ← hchoose_nat]; ring
  exact_mod_cast hnat

/-- Strict positivity of `ProbabilityTheory.centralSampleMedianWeight`. -/
theorem centralSampleMedianWeight_pos (r : ℕ) : 0 < centralSampleMedianWeight r := by
  rw [centralSampleMedianWeight_def]
  have hden : (0 : ℝ) < (Nat.factorial r : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (mul_pos hden hden)

private def medianBetaPoly (r : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (r + 1) (2 * r + 1),
    (Nat.choose (2 * r + 1) j : ℝ) * u ^ j * (1 - u) ^ (2 * r + 1 - j)

private lemma medianBetaPoly_zero (r : ℕ) : medianBetaPoly r 0 = 0 :=
  Finset.sum_eq_zero fun j hj ↦ by
    simp [zero_pow (by have := (Finset.mem_Icc.mp hj).1; omega : j ≠ 0)]

private lemma medianBetaPoly_one (r : ℕ) : medianBetaPoly r 1 = 1 := by
  have hmem : 2 * r + 1 ∈ Finset.Icc (r + 1) (2 * r + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  rw [medianBetaPoly, Finset.sum_eq_single (2 * r + 1)]
  · simp
  · intro j hj hj_ne
    have hlt : j < 2 * r + 1 := lt_of_le_of_ne (Finset.mem_Icc.mp hj).2 hj_ne
    simp [zero_pow (by omega : 2 * r + 1 - j ≠ 0)]
  · exact fun hnot ↦ absurd hmem hnot

private lemma choose_succ_mul_sub_eq (n k : ℕ) (hk : k < n) :
    Nat.choose (n + 1) (k + 1) * (n - k) = (n + 1) * Nat.choose n (k + 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := n + 1) (k := k + 1) (by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (n := n) (k := k + 1) (by omega)
  have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
  rw [show n + 1 - (k + 1) = n - k by omega] at h1
  refine Nat.mul_right_cancel
    (Nat.mul_pos (Nat.factorial_pos (k + 1)) (Nat.factorial_pos (n - (k + 1)))) ?_
  calc
    Nat.choose (n + 1) (k + 1) * (n - k) * (Nat.factorial (k + 1) * Nat.factorial (n - (k + 1)))
      = Nat.choose (n + 1) (k + 1) * Nat.factorial (k + 1) *
          ((n - (k + 1) + 1) * Nat.factorial (n - (k + 1))) := by rw [← hsub2]; ring
    _ = Nat.choose (n + 1) (k + 1) * Nat.factorial (k + 1) * Nat.factorial (n - k) := by
          rw [hsub2, Nat.factorial_succ (n - (k + 1))]
    _ = (n + 1) * Nat.factorial n := by rw [h1, Nat.factorial_succ n]
    _ = (n + 1) * Nat.choose n (k + 1) *
          (Nat.factorial (k + 1) * Nat.factorial (n - (k + 1))) := by rw [← h2]; ring

private lemma hasDerivAt_medianBetaTerm (r k : ℕ) (hk : k ≤ 2 * r) (u : ℝ) :
    let a : ℕ → ℝ := fun m ↦
      ((2 * r + 1 : ℕ) : ℝ) * (Nat.choose (2 * r) m : ℝ) * u ^ m * (1 - u) ^ (2 * r - m)
    HasDerivAt
      (fun t ↦ (Nat.choose (2 * r + 1) (k + 1) : ℝ) * t ^ (k + 1) * (1 - t) ^ (2 * r - k))
      (a k - a (k + 1)) u := by
  intro a
  have hleft : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * u ^ k) u := by
    simpa using (hasDerivAt_pow (k + 1) u)
  have hc1 : ((Nat.choose (2 * r + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) =
      ((2 * r + 1 : ℕ) : ℝ) * (Nat.choose (2 * r) k : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (2 * r) k).symm
  rcases hk.eq_or_lt with rfl | hk_lt
  · have hsub0 : 2 * r - 2 * r = 0 := by omega
    have ha_succ : a (2 * r + 1) = 0 := by simp [a]
    simp only [hsub0, pow_zero, mul_one, ha_succ, sub_zero]
    exact (hleft.const_mul (Nat.choose (2 * r + 1) (2 * r + 1) : ℝ)).congr_deriv (by simp [a])
  · have hright : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (2 * r - k))
        (-(((2 * r - k : ℕ) : ℝ) * (1 - u) ^ (2 * r - 1 - k))) u :=
      (((hasDerivAt_id' u).const_sub (1 : ℝ)).fun_pow (2 * r - k)).congr_deriv
        (by rw [show 2 * r - k - 1 = 2 * r - 1 - k by omega]; ring)
    have hc2 : ((Nat.choose (2 * r + 1) (k + 1) : ℝ) * ((2 * r - k : ℕ) : ℝ)) =
        ((2 * r + 1 : ℕ) : ℝ) * (Nat.choose (2 * r) (k + 1) : ℝ) := by
      exact_mod_cast choose_succ_mul_sub_eq (2 * r) k hk_lt
    refine ((hleft.const_mul (Nat.choose (2 * r + 1) (k + 1) : ℝ)).fun_mul hright).congr_deriv ?_
    dsimp [a]; rw [show 2 * r - (k + 1) = 2 * r - 1 - k by omega]
    calc
      ((Nat.choose (2 * r + 1) (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * u ^ k)) *
          (1 - u) ^ (2 * r - k) +
        ((Nat.choose (2 * r + 1) (k + 1) : ℝ) * u ^ (k + 1)) *
          (-(((2 * r - k : ℕ) : ℝ) * (1 - u) ^ (2 * r - 1 - k)))
        = ((Nat.choose (2 * r + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
            u ^ k * (1 - u) ^ (2 * r - k) -
          ((Nat.choose (2 * r + 1) (k + 1) : ℝ) * ((2 * r - k : ℕ) : ℝ)) *
            u ^ (k + 1) * (1 - u) ^ (2 * r - 1 - k) := by ring
      _ = ((2 * r + 1 : ℕ) : ℝ) * (Nat.choose (2 * r) k : ℝ) * u ^ k * (1 - u) ^ (2 * r - k) -
          ((2 * r + 1 : ℕ) : ℝ) * (Nat.choose (2 * r) (k + 1) : ℝ) *
            u ^ (k + 1) * (1 - u) ^ (2 * r - 1 - k) := by rw [hc1, hc2]

private lemma hasDerivAt_medianBetaPoly (r : ℕ) (u : ℝ) :
    HasDerivAt (medianBetaPoly r) (centralSampleMedianWeight r * (u * (1 - u)) ^ r) u := by
  let a : ℕ → ℝ := fun m ↦
    ((2 * r + 1 : ℕ) : ℝ) * (Nat.choose (2 * r) m : ℝ) * u ^ m * (1 - u) ^ (2 * r - m)
  have hreindex : medianBetaPoly r = fun t ↦ ∑ i ∈ Finset.range (r + 1),
      (Nat.choose (2 * r + 1) (r + i + 1) : ℝ) *
        t ^ (r + i + 1) * (1 - t) ^ (2 * r - (r + i)) := by
    ext t; rw [medianBetaPoly]
    refine Finset.sum_bij (fun j _ ↦ j - (r + 1)) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro i hi; rw [Finset.mem_range] at hi
      exact ⟨r + i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj
      rw [show r + (j - (r + 1)) + 1 = j by omega,
        show 2 * r - (r + (j - (r + 1))) = 2 * r + 1 - j by omega]
  rw [hreindex]
  refine (HasDerivAt.fun_sum (u := Finset.range (r + 1)) fun i hi ↦
    hasDerivAt_medianBetaTerm r (r + i)
      (by have := Finset.mem_range.mp hi; omega) u).congr_deriv ?_
  have htel : ∑ i ∈ Finset.range (r + 1), (a (r + i) - a (r + i + 1)) =
      a r - a (r + (r + 1)) := by
    simpa [Nat.add_assoc] using Finset.sum_range_sub' (fun i ↦ a (r + i)) (r + 1)
  have htop : a (r + (r + 1)) = 0 := by
    simp [a, Nat.choose_eq_zero_of_lt (by omega : 2 * r < r + (r + 1))]
  rw [htel, htop, sub_zero]; dsimp [a]
  rw [show 2 * r - r = r by omega, centralSampleMedianWeight_eq_mul_choose, mul_pow]; ring

private lemma continuous_medianBetaPoly (r : ℕ) : Continuous (medianBetaPoly r) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_medianBetaPoly r u).continuousAt

end CombinatorialWeight

/-! ### Binomial tail bounds, CDF, density, and Maritz–Jarrett moment identity -/

section TailAndDensity

private lemma measureReal_pi_exact_subset {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {E : Set ℝ} (hE : MeasurableSet E) (S : Finset (Fin n)) :
    (Measure.pi fun _ : Fin n ↦ μ).real (Set.univ.pi fun i : Fin n ↦ if i ∈ S then E else Eᶜ) =
      (μ.real E) ^ S.card * (1 - μ.real E) ^ (n - S.card) := by
  classical
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have hterm : ∀ i : Fin n,
      (μ (if i ∈ S then E else Eᶜ)).toReal = if i ∈ S then μ.real E else 1 - μ.real E := by
    intro i; split_ifs
    · rfl
    · change μ.real Eᶜ = 1 - μ.real E; simp [measureReal_compl hE]
  simp_rw [hterm, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_const]
  have h := Finset.card_compl S; rw [Fintype.card_fin] at h
  have hcompl : (Finset.univ.filter fun i : Fin n ↦ i ∉ S).card = n - S.card := by
    simpa [Finset.compl_eq_univ_sdiff, Finset.sdiff_eq_filter] using h
  rw [hcompl]

private lemma measureReal_pi_card_filter_ge {r : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {q : ℝ → Prop} [DecidablePred q] (hq : MeasurableSet {z : ℝ | q z}) :
    (Measure.pi fun _ : Fin (2 * r + 1) ↦ μ).real
        {x : Fin (2 * r + 1) → ℝ |
          r + 1 ≤ (Finset.univ.filter fun i : Fin (2 * r + 1) ↦ q (x i)).card} =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (2 * r + 1)))).filter (fun S ↦ r + 1 ≤ S.card),
        (μ.real {z : ℝ | q z}) ^ S.card * (1 - μ.real {z : ℝ | q z}) ^ (2 * r + 1 - S.card) := by
  classical
  let E : Set ℝ := {z : ℝ | q z}
  let 𝓕 : Finset (Finset (Fin (2 * r + 1))) :=
    (Finset.univ : Finset (Finset (Fin (2 * r + 1)))).filter fun S ↦ r + 1 ≤ S.card
  let C : Finset (Fin (2 * r + 1)) → Set (Fin (2 * r + 1) → ℝ) :=
    fun S ↦ Set.univ.pi fun i ↦ if i ∈ S then E else Eᶜ
  have hset : {x : Fin (2 * r + 1) → ℝ |
        r + 1 ≤ (Finset.univ.filter fun i : Fin (2 * r + 1) ↦ q (x i)).card} = ⋃ S ∈ 𝓕, C S := by
    ext x; simp only [Set.mem_ofPred, Set.mem_iUnion, exists_prop]; constructor
    · intro hx
      let Sx := Finset.univ.filter fun i : Fin (2 * r + 1) ↦ q (x i)
      refine ⟨Sx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, fun i _ ↦ ?_⟩
      by_cases hi : q (x i)
      · simpa [E, show i ∈ Sx from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩] using hi
      · simpa [E, show i ∉ Sx from fun h ↦ hi (Finset.mem_filter.mp h).2] using hi
    · rintro ⟨S, hS, hxC⟩
      have hS_eq : (Finset.univ.filter fun i : Fin (2 * r + 1) ↦ q (x i)) = S := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hi := hxC i (Set.mem_univ i)
        by_cases hmem : i ∈ S
        · simpa [E, hmem] using hi
        · simp only [E, hmem, ↓reduceIte, Set.mem_compl_iff, Set.mem_ofPred] at hi
          exact ⟨fun h ↦ absurd h hi, fun h ↦ absurd h hmem⟩
      rw [hS_eq]; exact (Finset.mem_filter.mp hS).2
  have hdisj : PairwiseDisjoint (↑𝓕 : Set (Finset (Fin (2 * r + 1)))) C := by
    intro S₁ _ S₂ _ hne; refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_; ext i
    have h₁ := hx₁ i (Set.mem_univ i); have h₂ := hx₂ i (Set.mem_univ i)
    by_cases hi₁ : i ∈ S₁ <;> by_cases hi₂ : i ∈ S₂
    · simp [hi₁, hi₂]
    · simp only [hi₁, hi₂, ↓reduceIte, Set.mem_compl_iff] at h₁ h₂; exact absurd h₁ h₂
    · simp only [hi₁, hi₂, ↓reduceIte, Set.mem_compl_iff] at h₁ h₂; exact absurd h₂ h₁
    · simp [hi₁, hi₂]
  have hmeas : ∀ S ∈ 𝓕, MeasurableSet (C S) := fun S _ ↦ MeasurableSet.univ_pi fun i ↦ by
    split_ifs; exacts [hq, hq.compl]
  rw [hset, measureReal_biUnion_finset hdisj hmeas]
  exact Finset.sum_congr rfl fun S _ ↦ measureReal_pi_exact_subset hq S

private lemma card_finset_card_ge_half_odd (r : ℕ) :
    ((Finset.univ : Finset (Finset (Fin (2 * r + 1)))).filter
      (fun S ↦ r + 1 ≤ S.card)).card = 4 ^ r := by
  let U : Finset (Finset (Fin (2 * r + 1))) := Finset.univ
  have hpart := Finset.card_filter_add_card_filter_not (s := U)
    (p := fun S : Finset (Fin (2 * r + 1)) ↦ r + 1 ≤ S.card)
  have hU_card : U.card = 2 * 4 ^ r := by
    change Fintype.card (Finset (Fin (2 * r + 1))) = 2 * 4 ^ r
    rw [Fintype.card_finset, Fintype.card_fin, pow_succ', pow_mul]; norm_num
  have hbij : (U.filter fun S ↦ r + 1 ≤ S.card).card =
      (U.filter fun S ↦ ¬ r + 1 ≤ S.card).card := by
    refine Finset.card_bij (fun S _ ↦ Sᶜ) ?_ ?_ ?_
    · intro S hS
      have hcard := (Finset.mem_filter.mp hS).2
      have hc := Finset.card_compl S; rw [Fintype.card_fin] at hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · intro S₁ _ S₂ _ heq; simpa using congrArg compl heq
    · intro T hT
      have hcard := (Finset.mem_filter.mp hT).2
      have hc := Finset.card_compl T; rw [Fintype.card_fin] at hc
      have hle : T.card ≤ 2 * r + 1 := by simpa [Fintype.card_fin] using T.card_le_univ
      exact ⟨Tᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, compl_compl T⟩
  refine Nat.mul_left_cancel zero_lt_two ?_
  calc
    2 * (U.filter fun S ↦ r + 1 ≤ S.card).card
      = (U.filter fun S ↦ r + 1 ≤ S.card).card +
          (U.filter fun S ↦ ¬ r + 1 ≤ S.card).card := by rw [Nat.two_mul, ← hbij]
    _ = 2 * 4 ^ r := hpart.trans hU_card

private lemma gt_centralSampleMedian_iff_card_gt {r : ℕ} (y : Fin (2 * r + 1) → ℝ) (t : ℝ) :
    t < centralSampleMedian y ↔
      r + 1 ≤ (Finset.univ.filter fun i : Fin (2 * r + 1) ↦ t < y i).card := by
  rw [centralSampleMedian_two_mul_add_one r y, ← not_le, TauCeti.orderStatistic_le_iff]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * r + 1)))) (p := fun i ↦ y i ≤ t)
  have hnot : (Finset.univ.filter fun i : Fin (2 * r + 1) ↦ ¬ y i ≤ t) =
      Finset.univ.filter fun i : Fin (2 * r + 1) ↦ t < y i := by ext i; simp [not_le]
  rw [hnot, Finset.card_fin] at hpart; simp only; omega

/-- **Binomial upper-tail inequality for the odd-sample median.** If `X : Fin (2 * r + 1) → Ω → ℝ`
consists of mutually independent random variables with common law `μ` under a probability measure
`P`, and `u := μ.real (Set.Ioi t) ≤ 1 / 2`, then
`P.real {ω | t < centralSampleMedian (fun i ↦ X i ω)} ≤ u * (4 * u * (1 - u)) ^ r`. -/
theorem measureReal_gt_centralSampleMedian_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {X : Fin (2 * r + 1) → Ω → ℝ}
    {μ : Measure ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) {t : ℝ}
    (hu : μ.real (Set.Ioi t) ≤ 1 / 2) :
    P.real {ω | t < centralSampleMedian (fun i ↦ X i ω)} ≤
      μ.real (Set.Ioi t) * (4 * μ.real (Set.Ioi t) * (1 - μ.real (Set.Ioi t))) ^ r := by
  let _ : IsProbabilityMeasure μ := (hlaw 0).isProbabilityMeasure_iff.mp inferInstance
  refine ((hindep.hasLaw_pi hlaw).measureReal_eq
    (measurableSet_Ioi.preimage measurable_centralSampleMedian)).le.trans ?_
  have hevt_eq : {y : Fin (2 * r + 1) → ℝ | centralSampleMedian y ∈ Set.Ioi t} =
      {y : Fin (2 * r + 1) → ℝ |
        r + 1 ≤ (Finset.univ.filter fun i : Fin (2 * r + 1) ↦ t < y i).card} := by
    ext y; exact gt_centralSampleMedian_iff_card_gt y t
  rw [hevt_eq, measureReal_pi_card_filter_ge (q := fun z ↦ t < z) measurableSet_Ioi]
  set u : ℝ := μ.real (Set.Ioi t)
  have hu0 : 0 ≤ u := measureReal_nonneg
  have hu1 : u ≤ 1 - u := by linarith
  have hterm_le : ∀ S ∈ (Finset.univ : Finset (Finset (Fin (2 * r + 1)))).filter
      (fun S ↦ r + 1 ≤ S.card),
      u ^ S.card * (1 - u) ^ (2 * r + 1 - S.card) ≤ u * (u * (1 - u)) ^ r := by
    intro S hS
    have hge : r + 1 ≤ S.card := (Finset.mem_filter.mp hS).2
    have hle : S.card ≤ 2 * r + 1 := by simpa [Fintype.card_fin] using S.card_le_univ
    let d : ℕ := S.card - (r + 1)
    calc
      u ^ S.card * (1 - u) ^ (2 * r + 1 - S.card)
        = u ^ (r + 1) * (u ^ d * (1 - u) ^ (r - d)) := by
            rw [show 2 * r + 1 - S.card = r - d by omega,
              show S.card = r + 1 + d by omega, pow_add]; ring
      _ ≤ u ^ (r + 1) * ((1 - u) ^ d * (1 - u) ^ (r - d)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0 hu1 d)
              (pow_nonneg (by linarith) (r - d))) (pow_nonneg hu0 (r + 1))
      _ = u * (u * (1 - u)) ^ r := by
          rw [← pow_add, ← show r = d + (r - d) by omega, pow_succ', mul_pow]; ring
  calc
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin (2 * r + 1)))).filter (fun S ↦ r + 1 ≤ S.card),
        u ^ S.card * (1 - u) ^ (2 * r + 1 - S.card)
      ≤ ∑ _S ∈ (Finset.univ : Finset (Finset (Fin (2 * r + 1)))).filter
          (fun S ↦ r + 1 ≤ S.card), u * (u * (1 - u)) ^ r := Finset.sum_le_sum hterm_le
    _ = ((4 ^ r : ℕ) : ℝ) * (u * (u * (1 - u)) ^ r) := by
        rw [Finset.sum_const, card_finset_card_ge_half_odd, nsmul_eq_mul]
    _ = u * (4 * u * (1 - u)) ^ r := by
        push_cast; rw [mul_comm ((4 : ℝ) ^ r), mul_assoc, ← mul_pow]; ring

/-- **Two-sided binomial tail inequality for the odd-sample median.** When both
`u₊ := μ.real (Set.Ioi t) ≤ 1 / 2` and `u₋ := μ.real (Set.Iio (-t)) ≤ 1 / 2`, the absolute median
tail is bounded by `u₊ * (4 * u₊ * (1 - u₊)) ^ r + u₋ * (4 * u₋ * (1 - u₋)) ^ r`. -/
theorem measureReal_lt_abs_centralSampleMedian_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {X : Fin (2 * r + 1) → Ω → ℝ}
    {μ : Measure ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) {t : ℝ}
    (hu_pos : μ.real (Set.Ioi t) ≤ 1 / 2) (hu_neg : μ.real (Set.Iio (-t)) ≤ 1 / 2) :
    P.real {ω | t < |centralSampleMedian (fun i ↦ X i ω)|} ≤
      μ.real (Set.Ioi t) * (4 * μ.real (Set.Ioi t) * (1 - μ.real (Set.Ioi t))) ^ r +
        μ.real (Set.Iio (-t)) *
          (4 * μ.real (Set.Iio (-t)) * (1 - μ.real (Set.Iio (-t)))) ^ r := by
  have hindep_neg : iIndepFun (fun i ω ↦ -X i ω) P :=
    hindep.comp (fun _ (y : ℝ) ↦ -y) (fun _ ↦ measurable_neg)
  have hlaw_neg : ∀ i, HasLaw (fun ω ↦ -X i ω) (μ.map fun y ↦ -y) P :=
    fun i ↦ (hasLaw_map measurable_neg.aemeasurable).fun_comp (hlaw i)
  have hmap_Ioi : (μ.map fun y : ℝ ↦ -y).real (Set.Ioi t) = μ.real (Set.Iio (-t)) := by
    rw [map_measureReal_apply measurable_neg measurableSet_Ioi,
      show (fun y : ℝ ↦ -y) ⁻¹' Set.Ioi t = Set.Iio (-t) by ext y; simp]
  have hbd_pos := measureReal_gt_centralSampleMedian_le hindep hlaw hu_pos
  have hbd_neg := measureReal_gt_centralSampleMedian_le hindep_neg hlaw_neg (by rwa [hmap_Ioi])
  rw [hmap_Ioi] at hbd_neg
  have hunion : {ω | t < |centralSampleMedian (fun i ↦ X i ω)|} =
      {ω | t < centralSampleMedian (fun i ↦ X i ω)} ∪
        {ω | t < centralSampleMedian (fun i ↦ -X i ω)} := by
    ext ω
    have hneg : centralSampleMedian (fun i ↦ -X i ω) =
        -centralSampleMedian (fun i ↦ X i ω) := centralSampleMedian_neg (fun i ↦ X i ω)
    simp only [Set.mem_ofPred, Set.mem_union, lt_abs, hneg]
  rw [hunion]; exact (measureReal_union_le _ _).trans (add_le_add hbd_pos hbd_neg)

/-- **Exact cumulative distribution function of the odd-sample median.** For any Borel probability
measure `μ` on `ℝ` and any `r : ℕ`, the cumulative distribution function of the pushforward of
`Measure.pi (fun _ : Fin (2 * r + 1) ↦ μ)` under `centralSampleMedian` equals
`∑ j ∈ Finset.Icc (r + 1) (2 * r + 1), C(2r + 1, j) * F(t) ^ j * (1 - F(t)) ^ (2r + 1 - j)`. -/
theorem cdf_map_centralSampleMedian_odd (r : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    cdf ((Measure.pi fun _ : Fin (2 * r + 1) ↦ μ).map centralSampleMedian) t =
      ∑ j ∈ Finset.Icc (r + 1) (2 * r + 1),
        (Nat.choose (2 * r + 1) j : ℝ) * (cdf μ t) ^ j * (1 - cdf μ t) ^ (2 * r + 1 - j) := by
  classical
  rw [Measure.cdf_map _ _ measurable_centralSampleMedian.aemeasurable]
  have hpre : centralSampleMedian ⁻¹' Set.Iic t =
      {x : Fin (2 * r + 1) → ℝ |
        r + 1 ≤ (Finset.univ.filter fun i : Fin (2 * r + 1) ↦ x i ≤ t).card} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred,
      centralSampleMedian_two_mul_add_one r x, TauCeti.orderStatistic_le_iff]; omega
  rw [hpre, measureReal_pi_card_filter_ge (q := fun z ↦ z ≤ t) measurableSet_Iic]
  change ∑ S ∈ (Finset.univ : Finset (Finset (Fin (2 * r + 1)))).filter (fun S ↦ r + 1 ≤ S.card),
      (μ.real (Set.Iic t)) ^ S.card * (1 - μ.real (Set.Iic t)) ^ (2 * r + 1 - S.card) = _
  rw [← cdf_eq_real]
  let 𝓕 : Finset (Finset (Fin (2 * r + 1))) :=
    (Finset.univ : Finset (Finset (Fin (2 * r + 1)))).filter fun S ↦ r + 1 ≤ S.card
  have hmaps : ∀ S ∈ 𝓕, S.card ∈ Finset.Icc (r + 1) (2 * r + 1) := fun S hS ↦
    Finset.mem_Icc.mpr
      ⟨(Finset.mem_filter.mp hS).2, by simpa [Fintype.card_fin] using S.card_le_univ⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_mem := Finset.mem_Icc.mp hj
  have hfiber : 𝓕.filter (fun S ↦ S.card = j) =
      (Finset.univ : Finset (Fin (2 * r + 1))).powersetCard j := by
    ext S
    simp only [𝓕, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
  have hcongr : ∑ S ∈ 𝓕.filter (fun S ↦ S.card = j),
        (cdf μ t) ^ S.card * (1 - cdf μ t) ^ (2 * r + 1 - S.card) =
      ∑ _S ∈ (Finset.univ : Finset (Fin (2 * r + 1))).powersetCard j,
        (cdf μ t) ^ j * (1 - cdf μ t) ^ (2 * r + 1 - j) := by
    rw [hfiber]; exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul,
    mul_assoc]

private lemma continuous_cdf_of_continuous_density {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hp_cont : Continuous p) (hp_nonneg : ∀ x, 0 ≤ p x) : Continuous (cdf μ) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    (TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ hp_cont.measurable.aemeasurable
      (ae_of_all volume hp_nonneg) hp_cont.continuousAt).continuousAt

/-- **Exact Lebesgue density of the odd-sample median.** If `μ` is a probability measure on `ℝ`
with continuous nonnegative Lebesgue density `p`, then the pushforward of
`Measure.pi (fun _ : Fin (2 * r + 1) ↦ μ)` under `centralSampleMedian` has Lebesgue density
`x ↦ centralSampleMedianWeight r * (cdf μ x * (1 - cdf μ x)) ^ r * p x`. -/
theorem map_centralSampleMedian_eq_withDensity (r : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hp_cont : Continuous p) (hp_nonneg : ∀ x, 0 ≤ p x) :
    (Measure.pi fun _ : Fin (2 * r + 1) ↦ μ).map centralSampleMedian =
      volume.withDensity fun x ↦
        ENNReal.ofReal (centralSampleMedianWeight r * (cdf μ x * (1 - cdf μ x)) ^ r * p x) := by
  let q : ℝ → ℝ := fun x ↦ centralSampleMedianWeight r * (cdf μ x * (1 - cdf μ x)) ^ r * p x
  have hp_meas : AEMeasurable p volume := hp_cont.measurable.aemeasurable
  have hp_ae : 0 ≤ᵐ[volume] p := ae_of_all volume hp_nonneg
  have hp_int : Integrable p volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hμ hp_meas hp_ae
  have hcdf_deriv : ∀ x : ℝ, HasDerivAt (cdf μ) (p x) x :=
    fun x ↦ TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ hp_meas hp_ae
      hp_cont.continuousAt
  have hcdf_cont : Continuous (cdf μ) := continuous_cdf_of_continuous_density hμ hp_cont hp_nonneg
  have hq_cont : Continuous q := by fun_prop
  have hprod_in_unit : ∀ x : ℝ, 0 ≤ cdf μ x * (1 - cdf μ x) ∧ cdf μ x * (1 - cdf μ x) ≤ 1 := by
    intro x; have h0 := cdf_nonneg μ x; have h1 := cdf_le_one μ x
    exact ⟨mul_nonneg h0 (sub_nonneg.mpr h1), by nlinarith⟩
  have hq_nonneg : ∀ x : ℝ, 0 ≤ q x := fun x ↦
    mul_nonneg
      (mul_nonneg (centralSampleMedianWeight_pos r).le (pow_nonneg (hprod_in_unit x).1 r))
      (hp_nonneg x)
  have hq_le : ∀ x : ℝ, q x ≤ centralSampleMedianWeight r * p x := fun x ↦ by
    have hpow_le := pow_le_one₀ (hprod_in_unit x).1 (hprod_in_unit x).2 (n := r)
    calc
      q x ≤ centralSampleMedianWeight r * 1 * p x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_le (centralSampleMedianWeight_pos r).le) (hp_nonneg x)
      _ = centralSampleMedianWeight r * p x := by ring
  have hq_int : Integrable q volume :=
    (hp_int.const_mul (centralSampleMedianWeight r)).mono' hq_cont.aestronglyMeasurable
      (ae_of_all volume fun x ↦ by rw [Real.norm_of_nonneg (hq_nonneg x)]; exact hq_le x)
  have hF_deriv : ∀ x : ℝ, HasDerivAt (medianBetaPoly r ∘ cdf μ) (q x) x :=
    fun x ↦ (hasDerivAt_medianBetaPoly r (cdf μ x)).comp x (hcdf_deriv x)
  have hbot : Tendsto (medianBetaPoly r ∘ cdf μ) atBot (𝓝 0) := by
    simpa [medianBetaPoly_zero r] using
      (continuous_medianBetaPoly r).continuousAt.tendsto.comp (tendsto_cdf_atBot μ)
  have htop : Tendsto (medianBetaPoly r ∘ cdf μ) atTop (𝓝 1) := by
    simpa [medianBetaPoly_one r] using
      (continuous_medianBetaPoly r).continuousAt.tendsto.comp (tendsto_cdf_atTop μ)
  have hq_int_one : ∫ x, q x = 1 := by
    simpa using integral_of_hasDerivAt_of_tendsto hF_deriv hq_int hbot htop
  let ν₂ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (q x)
  have hν₂_univ : ν₂ Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all volume hq_nonneg), hq_int_one,
      ENNReal.ofReal_one]
  let _ : IsProbabilityMeasure ν₂ := ⟨hν₂_univ⟩
  let _ : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin (2 * r + 1) ↦ μ).map centralSampleMedian) :=
    (Measure.isProbabilityMeasure_map_iff measurable_centralSampleMedian.aemeasurable).mpr
      inferInstance
  apply Measure.eq_of_cdf; ext a; rw [cdf_map_centralSampleMedian_odd r μ a]
  change medianBetaPoly r (cdf μ a) = cdf ν₂ a
  have hcdf_ν₂ : cdf ν₂ a = ∫ x in Set.Iic a, q x := by
    rw [cdf_eq_real]; exact TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_restrict_of_ae (ae_of_all volume hq_nonneg)) measurableSet_Iic
      hq_int.aemeasurable.restrict
  rw [hcdf_ν₂, integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ ↦ hF_deriv x) hq_int.integrableOn
    hbot, Function.comp_apply, sub_zero]

private lemma map_centralSampleMedian_eq_mu_withDensity (r : ℕ) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {p : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hp_cont : Continuous p) (hp_nonneg : ∀ x, 0 ≤ p x) :
    (Measure.pi fun _ : Fin (2 * r + 1) ↦ μ).map centralSampleMedian =
      μ.withDensity fun x ↦
        ENNReal.ofReal (centralSampleMedianWeight r * (cdf μ x * (1 - cdf μ x)) ^ r) := by
  rw [map_centralSampleMedian_eq_withDensity r hμ hp_cont hp_nonneg]
  have hcdf_cont : Continuous (cdf μ) := continuous_cdf_of_continuous_density hμ hp_cont hp_nonneg
  have hmul : (fun x ↦ ENNReal.ofReal
        (centralSampleMedianWeight r * (cdf μ x * (1 - cdf μ x)) ^ r * p x)) =
      (fun x ↦ ENNReal.ofReal (p x)) * fun x ↦
        ENNReal.ofReal (centralSampleMedianWeight r * (cdf μ x * (1 - cdf μ x)) ^ r) := by
    ext x; simp only [Pi.mul_apply]
    rw [mul_comm (centralSampleMedianWeight r * (cdf μ x * (1 - cdf μ x)) ^ r) (p x),
      ENNReal.ofReal_mul (hp_nonneg x)]
  rw [hmul, withDensity_mul volume (by fun_prop) (by fun_prop), ← hμ]

/-- **Maritz–Jarrett integrability equivalence.** Under independent identically distributed draws
from `μ` with continuous nonnegative Lebesgue density `p` and `μ`-a.e. strongly measurable `g`,
`ω ↦ g (centralSampleMedian (fun i ↦ X i ω))` is `P`-integrable if and only if
`x ↦ g x * (cdf μ x * (1 - cdf μ x)) ^ r` is `μ`-integrable. -/
theorem integrable_comp_centralSampleMedian_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {X : Fin (2 * r + 1) → Ω → ℝ}
    {μ : Measure ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {p : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hp_cont : Continuous p) (hp_nonneg : ∀ x, 0 ≤ p x) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g μ) :
    Integrable (fun ω ↦ g (centralSampleMedian (fun i ↦ X i ω))) P ↔
      Integrable (fun x ↦ g x * (cdf μ x * (1 - cdf μ x)) ^ r) μ := by
  let _ : IsProbabilityMeasure μ := (hlaw 0).isProbabilityMeasure_iff.mp inferInstance
  have hM : HasLaw (fun ω ↦ centralSampleMedian (fun i ↦ X i ω))
      ((Measure.pi fun _ : Fin (2 * r + 1) ↦ μ).map centralSampleMedian) P :=
    (hasLaw_map measurable_centralSampleMedian.aemeasurable).fun_comp (hindep.hasLaw_pi hlaw)
  have hdens := map_centralSampleMedian_eq_mu_withDensity r hμ hp_cont hp_nonneg
  have hcdf_cont : Continuous (cdf μ) := continuous_cdf_of_continuous_density hμ hp_cont hp_nonneg
  let w : ℝ → ℝ := fun x ↦ centralSampleMedianWeight r * (cdf μ x * (1 - cdf μ x)) ^ r
  have hw_meas : AEMeasurable w μ := (by fun_prop : Measurable w).aemeasurable
  have hw_nn : 0 ≤ᵐ[μ] w := ae_of_all μ fun x ↦
    mul_nonneg (centralSampleMedianWeight_pos r).le
      (pow_nonneg (mul_nonneg (cdf_nonneg μ x) (sub_nonneg.mpr (cdf_le_one μ x))) r)
  have hg_meas_map : AEStronglyMeasurable g
      (P.map fun ω ↦ centralSampleMedian (fun i ↦ X i ω)) := by
    rw [hM.map_eq, hdens]; exact hg_meas.mono_ac (withDensity_absolutelyContinuous μ _)
  change Integrable (g ∘ fun ω ↦ centralSampleMedian (fun i ↦ X i ω)) P ↔ _
  rw [← integrable_map_measure hg_meas_map hM.aemeasurable, hM.map_eq, hdens,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hw_meas hw_nn]
  have hfun : (fun x : ℝ ↦ w x • g x) =
      fun x : ℝ ↦ centralSampleMedianWeight r * (g x * (cdf μ x * (1 - cdf μ x)) ^ r) := by
    ext x; dsimp [w]; ring
  rw [hfun, integrable_const_mul_iff
    (IsUnit.mk0 (centralSampleMedianWeight r) (centralSampleMedianWeight_pos r).ne')]

/-- **Maritz–Jarrett moment identity (`μ`-integral form).** For independent identically
distributed draws from `μ` with continuous nonnegative Lebesgue density `p` and `μ`-a.e. strongly
measurable `g : ℝ → ℝ` with `g (centralSampleMedian X)` `P`-integrable, the expectation equals
`centralSampleMedianWeight r * ∫ x, g x * (cdf μ x * (1 - cdf μ x)) ^ r ∂μ`. -/
theorem integral_comp_centralSampleMedian_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {X : Fin (2 * r + 1) → Ω → ℝ}
    {μ : Measure ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {p : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hp_cont : Continuous p) (hp_nonneg : ∀ x, 0 ≤ p x) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g μ)
    (hg_int : Integrable (fun ω ↦ g (centralSampleMedian (fun i ↦ X i ω))) P) :
    ∫ ω, g (centralSampleMedian (fun i ↦ X i ω)) ∂P =
      centralSampleMedianWeight r * ∫ x, g x * (cdf μ x * (1 - cdf μ x)) ^ r ∂μ := by
  let _ : IsProbabilityMeasure μ := (hlaw 0).isProbabilityMeasure_iff.mp inferInstance
  have hM : HasLaw (fun ω ↦ centralSampleMedian (fun i ↦ X i ω))
      ((Measure.pi fun _ : Fin (2 * r + 1) ↦ μ).map centralSampleMedian) P :=
    (hasLaw_map measurable_centralSampleMedian.aemeasurable).fun_comp (hindep.hasLaw_pi hlaw)
  have hdens := map_centralSampleMedian_eq_mu_withDensity r hμ hp_cont hp_nonneg
  have hcdf_cont : Continuous (cdf μ) := continuous_cdf_of_continuous_density hμ hp_cont hp_nonneg
  let w : ℝ → ℝ := fun x ↦ centralSampleMedianWeight r * (cdf μ x * (1 - cdf μ x)) ^ r
  have hw_meas : AEMeasurable w μ := (by fun_prop : Measurable w).aemeasurable
  have hw_nn : 0 ≤ᵐ[μ] w := ae_of_all μ fun x ↦
    mul_nonneg (centralSampleMedianWeight_pos r).le
      (pow_nonneg (mul_nonneg (cdf_nonneg μ x) (sub_nonneg.mpr (cdf_le_one μ x))) r)
  have hg_meas_map : AEStronglyMeasurable g
      (P.map fun ω ↦ centralSampleMedian (fun i ↦ X i ω)) := by
    rw [hM.map_eq, hdens]; exact hg_meas.mono_ac (withDensity_absolutelyContinuous μ _)
  have hg_map_int : Integrable g
      ((Measure.pi fun _ : Fin (2 * r + 1) ↦ μ).map centralSampleMedian) :=
    hM.map_eq ▸ (integrable_map_measure hg_meas_map hM.aemeasurable).mpr hg_int
  calc
    ∫ ω, g (centralSampleMedian (fun i ↦ X i ω)) ∂P
      = ∫ x, g x ∂((Measure.pi fun _ : Fin (2 * r + 1) ↦ μ).map centralSampleMedian) :=
        hM.integral_comp hg_map_int.aestronglyMeasurable
    _ = ∫ x, w x • g x ∂μ := by
        rw [hdens, TauCeti.Probability.integral_withDensity_ofReal hw_meas hw_nn]
    _ = ∫ x, centralSampleMedianWeight r * (g x * (cdf μ x * (1 - cdf μ x)) ^ r) ∂μ :=
        integral_congr_ae (ae_of_all μ fun x ↦ by dsimp [w]; ring)
    _ = centralSampleMedianWeight r * ∫ x, g x * (cdf μ x * (1 - cdf μ x)) ^ r ∂μ :=
        integral_const_mul _ _

/-- **Maritz–Jarrett moment identity (Lebesgue density form).** For independent identically
distributed draws from `μ` with continuous nonnegative Lebesgue density `p` and Lebesgue-a.e.
strongly measurable `g : ℝ → ℝ` with `g (centralSampleMedian X)` `P`-integrable, the expectation
equals `centralSampleMedianWeight r * ∫ x, g x * (cdf μ x * (1 - cdf μ x)) ^ r * p x`. -/
theorem integral_comp_centralSampleMedian_eq_volume {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {X : Fin (2 * r + 1) → Ω → ℝ}
    {μ : Measure ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {p : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hp_cont : Continuous p) (hp_nonneg : ∀ x, 0 ≤ p x) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun ω ↦ g (centralSampleMedian (fun i ↦ X i ω))) P) :
    ∫ ω, g (centralSampleMedian (fun i ↦ X i ω)) ∂P =
      centralSampleMedianWeight r * ∫ x, g x * (cdf μ x * (1 - cdf μ x)) ^ r * p x := by
  have hg_mu : AEStronglyMeasurable g μ := by
    rw [hμ]; exact hg_meas.mono_ac (withDensity_absolutelyContinuous volume _)
  rw [integral_comp_centralSampleMedian_eq hindep hlaw hμ hp_cont hp_nonneg hg_mu hg_int]; congr 1
  have hd := TauCeti.Probability.integral_withDensity_ofReal hp_cont.measurable.aemeasurable
    (ae_of_all volume hp_nonneg) (fun x ↦ g x * (cdf μ x * (1 - cdf μ x)) ^ r)
  rw [← hμ] at hd; rw [hd]
  exact integral_congr_ae (ae_of_all volume fun x ↦ by dsimp; ring)

end TailAndDensity

/-! ### Symmetry and standard symmetric `α`-stable sample median moments -/

section SymmetricStableMoments

/-- If `X : Fin K → Ω → ℝ` (`[NeZero K]`) consists of mutually independent random variables whose
common law `μ` is negation-invariant (`μ.map (fun x ↦ -x) = μ`), and `centralSampleMedian X` is
`P`-integrable, then its expectation vanishes. -/
theorem integral_centralSampleMedian_eq_zero_of_map_neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ} [NeZero K] {X : Fin K → Ω → ℝ} {μ : Measure ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i : Fin K, HasLaw (X i) μ P)
    (hsym : μ.map (fun x ↦ -x) = μ)
    (hint : Integrable (fun ω ↦ centralSampleMedian (fun i ↦ X i ω)) P) :
    ∫ ω, centralSampleMedian (fun i ↦ X i ω) ∂P = 0 := by
  let M : Ω → ℝ := fun ω ↦ centralSampleMedian (fun i ↦ X i ω)
  have hindep_neg : iIndepFun (fun i ω ↦ -X i ω) P :=
    hindep.comp (fun _ (y : ℝ) ↦ -y) (fun _ ↦ measurable_neg)
  have hlaw_neg : ∀ i : Fin K, HasLaw (fun ω ↦ -X i ω) μ P := fun i ↦ by
    have h := (hasLaw_map measurable_neg.aemeasurable).fun_comp (hlaw i); rwa [hsym] at h
  have hM : HasLaw M ((Measure.pi fun _ : Fin K ↦ μ).map centralSampleMedian) P :=
    (hasLaw_map measurable_centralSampleMedian.aemeasurable).fun_comp (hindep.hasLaw_pi hlaw)
  have hM_neg_raw : HasLaw (fun ω ↦ centralSampleMedian (fun i ↦ -X i ω))
      ((Measure.pi fun _ : Fin K ↦ μ).map centralSampleMedian) P :=
    (hasLaw_map measurable_centralSampleMedian.aemeasurable).fun_comp
      (hindep_neg.hasLaw_pi hlaw_neg)
  have hM_neg : HasLaw (fun ω ↦ -M ω)
      ((Measure.pi fun _ : Fin K ↦ μ).map centralSampleMedian) P :=
    (funext fun ω ↦ centralSampleMedian_neg (fun i ↦ X i ω)) ▸ hM_neg_raw
  have heq_int : ∫ ω, (-M ω) ∂P = ∫ ω, M ω ∂P := by rw [hM_neg.integral_eq, hM.integral_eq]
  have hadd := integral_add hint hint.neg
  simp only [Pi.neg_apply, add_neg_cancel, integral_zero] at hadd
  change 0 = ∫ ω, M ω ∂P + ∫ ω, -M ω ∂P at hadd; linarith

/-- Second moment (and variance for `α ∈ Set.Ioc 1 2`, `n = 2 * r + 1 ≥ 3`) of the central sample
median of `n` independent standard symmetric `α`-stable random variables, equal to `0` at `n = 0`.
-/
noncomputable def stableSampleMedianVar (α : ℝ) (n : ℕ) : ℝ :=
  if h : 0 < n then
    have : NeZero n := ⟨Nat.ne_of_gt h⟩
    ∫ x : Fin n → ℝ, (centralSampleMedian x) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.stableMeasure α 0 1 0)
  else 0

/-- Unfolding identity for `ProbabilityTheory.stableSampleMedianVar`. -/
theorem stableSampleMedianVar_def (α : ℝ) (n : ℕ) :
    stableSampleMedianVar α n =
      if h : 0 < n then
        have : NeZero n := ⟨Nat.ne_of_gt h⟩
        ∫ x : Fin n → ℝ, (centralSampleMedian x) ^ 2
          ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.stableMeasure α 0 1 0)
      else 0 := by rfl

@[simp]
theorem stableSampleMedianVar_zero (α : ℝ) : stableSampleMedianVar α 0 = 0 := by
  simp [stableSampleMedianVar_def]

/-- Evaluation of `ProbabilityTheory.stableSampleMedianVar` for `0 < n`. -/
theorem stableSampleMedianVar_of_pos (α : ℝ) {n : ℕ} (hn : 0 < n) :
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    stableSampleMedianVar α n = ∫ x : Fin n → ℝ, (centralSampleMedian x) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.stableMeasure α 0 1 0) := by
  simp [stableSampleMedianVar_def, hn]

/-- Evaluation of `ProbabilityTheory.stableSampleMedianVar` under `[NeZero n]`. -/
theorem stableSampleMedianVar_eq_integral (α : ℝ) (n : ℕ) [NeZero n] :
    stableSampleMedianVar α n = ∫ x : Fin n → ℝ, (centralSampleMedian x) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.stableMeasure α 0 1 0) := by
  simp [stableSampleMedianVar_def, NeZero.pos n]

/-- Nonnegativity of `ProbabilityTheory.stableSampleMedianVar`. -/
theorem stableSampleMedianVar_nonneg (α : ℝ) (n : ℕ) : 0 ≤ stableSampleMedianVar α n := by
  rw [stableSampleMedianVar_def]; split_ifs
  · exact integral_nonneg fun _ ↦ sq_nonneg _
  · exact le_rfl

/-- Exact Lebesgue density of the `(2 * r + 1)`-point central sample median under any
positive-scale univariate stable law `TauCeti.Probability.stableMeasure α β s m`
(`α ∈ Set.Ioc 0 2`, `|β| ≤ 1`, `0 < s`). -/
theorem map_centralSampleMedian_stableMeasure_eq_withDensity (r : ℕ) {α β : ℝ}
    (hα : α ∈ Set.Ioc 0 2) (hβ : |β| ≤ 1) {s : ℝ≥0} (hs : 0 < s) (m : ℝ) :
    (Measure.pi fun _ : Fin (2 * r + 1) ↦ TauCeti.Probability.stableMeasure α β s m).map
        centralSampleMedian =
      volume.withDensity fun x ↦
        ENNReal.ofReal
          (centralSampleMedianWeight r *
            (cdf (TauCeti.Probability.stableMeasure α β s m) x *
              (1 - cdf (TauCeti.Probability.stableMeasure α β s m) x)) ^ r *
            TauCeti.Probability.stablePDFReal α β s m x) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.stableMeasure α β s m) :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα hβ s m
  exact map_centralSampleMedian_eq_withDensity r
    (TauCeti.Probability.stableMeasure_eq_withDensity_ofReal α β hs m)
    (TauCeti.Probability.continuous_stablePDFReal α β s m)
    (TauCeti.Probability.stablePDFReal_nonneg α β s m)

private lemma stableMeasure_symm_zero_one (α : ℝ) :
    (TauCeti.Probability.stableMeasure α 0 1 0).map (fun x : ℝ ↦ -x) =
      TauCeti.Probability.stableMeasure α 0 1 0 := by
  simp [TauCeti.Probability.stableMeasure_map_neg]

private lemma stableMeasure_real_Iio_neg_eq_Ioi (α : ℝ) (t : ℝ) :
    (TauCeti.Probability.stableMeasure α 0 1 0).real (Set.Iio (-t)) =
      (TauCeti.Probability.stableMeasure α 0 1 0).real (Set.Ioi t) := by
  conv_lhs => rw [← stableMeasure_symm_zero_one α]
  rw [map_measureReal_apply measurable_neg measurableSet_Iio,
    show (fun x : ℝ ↦ -x) ⁻¹' Set.Iio (-t) = Set.Ioi t by ext x; simp]

private lemma isProb_stable_std {α : ℝ} (hα : α ∈ Set.Ioc 0 2) :
    IsProbabilityMeasure (TauCeti.Probability.stableMeasure α 0 1 0) :=
  TauCeti.Probability.isProbabilityMeasure_stableMeasure hα (by norm_num) 1 0

private lemma stableMeasure_real_Ioi_le_half {α : ℝ} (hα : α ∈ Set.Ioc 0 2) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.stableMeasure α 0 1 0).real (Set.Ioi t) ≤ 1 / 2 := by
  let μ := TauCeti.Probability.stableMeasure α 0 1 0
  let _ := isProb_stable_std hα
  have hdisj : Disjoint (Set.Ioi t) (Set.Iio (-t)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Set.mem_Ioi, Set.mem_Iio] at hx1 hx2; linarith
  have hsum : μ.real (Set.Ioi t) + μ.real (Set.Iio (-t)) ≤ 1 := by
    rw [← measureReal_union hdisj measurableSet_Iio]; exact measureReal_le_one
  have heq : μ.real (Set.Iio (-t)) = μ.real (Set.Ioi t) := stableMeasure_real_Iio_neg_eq_Ioi α t
  linarith

private lemma stable_abs_median_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc 0 2) {r : ℕ}
    {X : Fin (2 * r + 1) → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i : Fin (2 * r + 1), HasLaw (X i) (TauCeti.Probability.stableMeasure α 0 1 0) P)
    {t : ℝ} (ht : 0 ≤ t) :
    let u := (TauCeti.Probability.stableMeasure α 0 1 0).real (Set.Ioi t)
    P.real {ω | t < |centralSampleMedian (fun i ↦ X i ω)|} ≤ 2 * u * (4 * u * (1 - u)) ^ r := by
  intro u
  have hu_half : u ≤ 1 / 2 := stableMeasure_real_Ioi_le_half hα ht
  have hu_neg : (TauCeti.Probability.stableMeasure α 0 1 0).real (Set.Iio (-t)) ≤ 1 / 2 := by
    rw [stableMeasure_real_Iio_neg_eq_Ioi]; exact hu_half
  have htail := measureReal_lt_abs_centralSampleMedian_le hindep hlaw hu_half hu_neg
  rw [stableMeasure_real_Iio_neg_eq_Ioi] at htail; dsimp [u]; linarith

private lemma cdf_stableMeasure_zero_eq_half {α : ℝ} (hα : α ∈ Set.Ioc 0 2) :
    cdf (TauCeti.Probability.stableMeasure α 0 1 0) 0 = 1 / 2 := by
  let μ := TauCeti.Probability.stableMeasure α 0 1 0
  let _ := isProb_stable_std hα
  have hsing : μ.real {0} = 0 := by
    rw [measureReal_def, TauCeti.Probability.stableMeasure_singleton (zero_lt_one' ℝ≥0) 0,
      ENNReal.toReal_zero]
  have hIic : μ.real (Set.Iic 0) = μ.real (Set.Iio 0) := by
    rw [← Set.Iio_union_right,
      measureReal_union (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton 0),
      hsing, add_zero]
  have hcompl : μ.real (Set.Iic 0) + μ.real (Set.Ioi 0) = 1 := by
    rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic]; simp
  have hsym := stableMeasure_real_Iio_neg_eq_Ioi α 0; simp only [neg_zero] at hsym
  change μ.real (Set.Iio 0) = μ.real (Set.Ioi 0) at hsym; rw [cdf_eq_real]; linarith

private lemma markov_stableMeasure_Ioi {α q : ℝ} (hα : α ∈ Set.Ioc 0 2) (hq_pos : 0 < q)
    (hq_lt : q < α) {t : ℝ} (ht : 0 < t) :
    (TauCeti.Probability.stableMeasure α 0 1 0).real (Set.Ioi t) ≤
      (∫ x : ℝ, |x| ^ q ∂(TauCeti.Probability.stableMeasure α 0 1 0)) / t ^ q := by
  let μ := TauCeti.Probability.stableMeasure α 0 1 0
  let _ := isProb_stable_std hα
  have hint : Integrable (fun x : ℝ ↦ |x| ^ q) μ :=
    (TauCeti.Probability.integrable_abs_rpow_stableMeasure_iff hα (by norm_num) hq_pos).mpr
      (Or.inr (Or.inr hq_lt))
  rw [le_div_iff₀ (Real.rpow_pos_of_pos ht q), mul_comm]
  calc
    t ^ q * μ.real (Set.Ioi t) = ∫ _x in Set.Ioi t, t ^ q ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in Set.Ioi t, |x| ^ q ∂μ :=
      setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _)) hint.integrableOn
        measurableSet_Ioi fun x hx ↦
          Real.rpow_le_rpow ht.le (le_trans hx.le (le_abs_self x)) hq_pos.le
    _ ≤ ∫ x : ℝ, |x| ^ q ∂μ :=
      setIntegral_le_integral hint (ae_of_all μ fun x ↦ Real.rpow_nonneg (abs_nonneg x) q)

private lemma div_rpow_sq_mul_self_eq (Cq α t : ℝ) (ht : 0 < t) :
    (Cq / t ^ ((1 + α) / 2)) ^ 2 * t = Cq ^ 2 * t ^ (-α) := by
  let q : ℝ := (1 + α) / 2
  have h1 : (Cq / t ^ q) ^ 2 = Cq ^ 2 * t ^ (-(2 * q)) := by
    rw [div_pow, ← Real.rpow_natCast (t ^ q) 2, ← Real.rpow_mul ht.le, div_eq_mul_inv,
      ← Real.rpow_neg ht.le]; push_cast; ring_nf
  have h2 : t ^ (-(2 * q)) * t = t ^ (-α) := by
    rw [← Real.rpow_add_one ht.ne']; congr 1; dsimp [q]; ring
  rw [h1, mul_assoc, h2]

private lemma lintegral_ofReal_sq_eq_layerCake {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : Ω → ℝ} (hM : AEMeasurable M P) :
    ∫⁻ ω, ENNReal.ofReal (M ω ^ 2) ∂P = ENNReal.ofReal 2 *
      ((∫⁻ t in Set.Ioo (0 : ℝ) 1, P {ω | t < |M ω|} * ENNReal.ofReal t) +
        (∫⁻ t in Set.Ioi (1 : ℝ), P {ω | t < |M ω|} * ENNReal.ofReal t)) := by
  have hY : AEMeasurable (fun ω ↦ |M ω|) P := continuous_abs.measurable.comp_aemeasurable hM
  have hlayer := TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul P
    (u := fun ω ↦ ENNReal.ofReal |M ω|) hY.ennreal_ofReal zero_lt_two
  have hlhs : (∫⁻ ω, (ENNReal.ofReal |M ω|) ^ (2 : ℝ) ∂P) = ∫⁻ ω, ENNReal.ofReal (M ω ^ 2) ∂P :=
    lintegral_congr fun ω ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (M ω)) zero_le_two, Real.rpow_two, sq_abs]
  have hrhs : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      P {ω | ENNReal.ofReal t < ENNReal.ofReal |M ω|} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) =
        P {ω | t < |M ω|} * ENNReal.ofReal t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hevt : {ω | ENNReal.ofReal t < ENNReal.ofReal |M ω|} = {ω | t < |M ω|} := by
      ext ω; exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt ht)
    norm_num [hevt, Real.rpow_one]
  rw [hlhs, lintegral_congr_ae hrhs] at hlayer; rw [hlayer]; congr 1
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl), restrict_Ioo_eq_restrict_Ioc]

private lemma pow_pred_le_inv_one_sub_mul {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {r : ℕ}
    (hr : 1 ≤ r) : γ ^ (r - 1) ≤ 1 / ((1 - γ) * (r : ℝ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [le_div_iff₀ (mul_pos h1γ (Nat.cast_pos.mpr (by omega)))]
  have hsum_le : (r : ℝ) * γ ^ (r - 1) ≤ ∑ k ∈ Finset.range r, γ ^ k := by
    calc
      (r : ℝ) * γ ^ (r - 1) = ∑ _k ∈ Finset.range r, γ ^ (r - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range r, γ ^ k := Finset.sum_le_sum fun k hk ↦
        pow_le_pow_of_le_one hγ0 hγ1.le (by have := Finset.mem_range.mp hk; omega)
  have hgeom : (1 - γ) * ∑ k ∈ Finset.range r, γ ^ k = 1 - γ ^ r := by
    have h := geom_sum_mul_neg γ r; linarith
  calc
    γ ^ (r - 1) * ((1 - γ) * (r : ℝ)) = (1 - γ) * ((r : ℝ) * γ ^ (r - 1)) := by ring
    _ ≤ (1 - γ) * ∑ k ∈ Finset.range r, γ ^ k := mul_le_mul_of_nonneg_left hsum_le h1γ.le
    _ ≤ 1 := by linarith [pow_nonneg hγ0 r]

private lemma lintegral_two_mul_exp_neg_sq_Ioo_one {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * t * Real.exp (-a * t ^ 2)) ≤
      ENNReal.ofReal (1 / a) := by
  let F : ℝ → ℝ := fun t ↦ -(Real.exp (-a * t ^ 2) / a)
  let f : ℝ → ℝ := fun t ↦ 2 * t * Real.exp (-a * t ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivAt F (f t) t := fun t ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    refine (((hp.const_mul (-a)).exp.div_const a).neg).congr_deriv ?_
    dsimp [f]; field_simp [ha.ne']
  have hf_cont : Continuous f := by fun_prop
  have hf_nn : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f t := fun t ht ↦
    mul_nonneg (mul_nonneg zero_le_two ht.1.le) (Real.exp_pos _).le
  have hint : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume :=
    (hf_cont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all volume hf_nn)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hf_cont.intervalIntegrable 0 1)]
  refine ENNReal.ofReal_le_ofReal ?_; dsimp [F]
  have hexp_pos : 0 ≤ Real.exp (-a) / a := div_nonneg (Real.exp_pos _).le ha.le
  simp only [one_pow, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero, mul_one]; linarith

private lemma exists_lintegral_sq_centralSampleMedian_pi_le {α : ℝ} (hα : α ∈ Set.Ioc 1 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℕ, 1 ≤ r →
      ∫⁻ x : Fin (2 * r + 1) → ℝ, ENNReal.ofReal ((centralSampleMedian x) ^ 2)
          ∂(Measure.pi fun _ : Fin (2 * r + 1) ↦ TauCeti.Probability.stableMeasure α 0 1 0) ≤
        ENNReal.ofReal (K / ((2 * r + 1 : ℕ) : ℝ)) := by
  have hα0 : α ∈ Set.Ioc 0 2 := ⟨zero_lt_one.trans hα.1, hα.2⟩
  let μ := TauCeti.Probability.stableMeasure α 0 1 0
  let _ := isProb_stable_std hα0
  let p : ℝ → ℝ := TauCeti.Probability.stablePDFReal α 0 1 0
  have hp_cont : Continuous p := TauCeti.Probability.continuous_stablePDFReal α 0 1 0
  have hp_pos : ∀ x : ℝ, 0 < p x := TauCeti.Probability.stablePDFReal_pos_of_one_le
    ⟨hα.1.le, hα.2⟩ (by norm_num) (zero_lt_one' ℝ≥0) 0
  obtain ⟨x₀, _, hx₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr zero_le_one) hp_cont.continuousOn
  let c₀ : ℝ := p x₀
  have hc₀_pos : 0 < c₀ := hp_pos x₀
  have hμ_dens := TauCeti.Probability.stableMeasure_eq_withDensity_ofReal α 0 (zero_lt_one' ℝ≥0) 0
  have hu_upper_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      4 * μ.real (Set.Ioi t) * (1 - μ.real (Set.Ioi t)) ≤ 1 - 4 * c₀ ^ 2 * t ^ 2 := by
    intro t ht
    have hcdf_diff : cdf μ t - cdf μ 0 = ∫ y in (0 : ℝ)..t, p y :=
      TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hμ_dens
        hp_cont.measurable.aemeasurable (ae_of_all volume fun y ↦ (hp_pos y).le) 0 t
    have hint_ge : c₀ * t ≤ ∫ y in (0 : ℝ)..t, p y := by
      rw [← show ∫ _y in (0 : ℝ)..t, c₀ = c₀ * t by
        simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
      exact intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const
        (hp_cont.intervalIntegrable 0 t) fun y hy ↦ hx₀_min ⟨hy.1, hy.2.trans ht.2⟩
    have hcdf0 : cdf μ 0 = 1 / 2 := cdf_stableMeasure_zero_eq_half hα0
    have hu_eq : μ.real (Set.Ioi t) = 1 - cdf μ t := Measure.measureReal_Ioi_eq_one_sub_cdf μ t
    have hsq : (2 * c₀ * t) ^ 2 ≤ (1 - 2 * μ.real (Set.Ioi t)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two hc₀_pos.le) ht.1) (by linarith) 2
    nlinarith
  let γ : ℝ := 4 * μ.real (Set.Ioi 1) * (1 - μ.real (Set.Ioi 1))
  have hγ0 : 0 ≤ γ :=
    mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg) (sub_nonneg.mpr measureReal_le_one)
  have hγ1 : γ < 1 := by
    have h := hu_upper_Icc 1 ⟨zero_le_one, le_rfl⟩
    have hc_sq : 0 < 4 * c₀ ^ 2 := by positivity
    dsimp [γ]; nlinarith
  let q : ℝ := (1 + α) / 2
  have hq_pos : 0 < q := by dsimp [q]; linarith [hα.1]
  have hq_lt : q < α := by dsimp [q]; linarith [hα.1]
  let Cq : ℝ := ∫ x : ℝ, |x| ^ q ∂μ
  let K₀ : ℝ := 1 / (4 * c₀ ^ 2) + 16 * Cq ^ 2 / ((α - 1) * (1 - γ))
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα.1
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hK₀_pos : 0 < K₀ :=
    add_pos_of_pos_of_nonneg (by positivity) (div_nonneg (by positivity) (by positivity))
  refine ⟨3 * K₀, by positivity, fun r hr ↦ ?_⟩
  let P := Measure.pi fun _ : Fin (2 * r + 1) ↦ μ
  have hindep : iIndepFun (fun (i : Fin (2 * r + 1)) (x : Fin (2 * r + 1) → ℝ) ↦ x i) P :=
    iIndepFun_pi (μ := fun _ : Fin (2 * r + 1) ↦ μ) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ i : Fin (2 * r + 1), HasLaw (fun x : Fin (2 * r + 1) → ℝ ↦ x i) μ P :=
    fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ : Fin (2 * r + 1) ↦ μ) i).hasLaw
  have hmeas_f : Measurable (fun t : ℝ ↦
      P {x | t < |centralSampleMedian x|} * ENNReal.ofReal t) :=
    (Antitone.measurable fun _ _ hle ↦ measure_mono fun _ hx ↦ lt_of_le_of_lt hle hx).mul
      (by fun_prop)
  have hlayer : ∫⁻ x : Fin (2 * r + 1) → ℝ, ENNReal.ofReal ((centralSampleMedian x) ^ 2) ∂P =
      (∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal 2 * (P {x | t < |centralSampleMedian x|} * ENNReal.ofReal t)) +
        (∫⁻ t in Set.Ioi (1 : ℝ),
          ENNReal.ofReal 2 * (P {x | t < |centralSampleMedian x|} * ENNReal.ofReal t)) := by
    rw [lintegral_ofReal_sq_eq_layerCake P measurable_centralSampleMedian.aemeasurable, mul_add,
      lintegral_const_mul _ hmeas_f, lintegral_const_mul _ hmeas_f]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let a : ℝ := 4 * c₀ ^ 2 * (r : ℝ)
  have hleft_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ENNReal.ofReal 2 * (P {x | t < |centralSampleMedian x|} * ENNReal.ofReal t) ≤
        ENNReal.ofReal (2 * t * Real.exp (-a * t ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hu_half : μ.real (Set.Ioi t) ≤ 1 / 2 := stableMeasure_real_Ioi_le_half hα0 ht.1.le
    have htail := stable_abs_median_tail_le hα0 hindep hlaw ht.1.le
    set u : ℝ := μ.real (Set.Ioi t)
    have hfac_nn : 0 ≤ 4 * u * (1 - u) :=
      mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg)
        (sub_nonneg.mpr measureReal_le_one)
    have hfac_exp : 4 * u * (1 - u) ≤ Real.exp (-(4 * c₀ ^ 2 * t ^ 2)) := by
      linarith [hu_upper_Icc t ⟨ht.1.le, ht.2.le⟩, Real.add_one_le_exp (-(4 * c₀ ^ 2 * t ^ 2))]
    have hpow_exp : (4 * u * (1 - u)) ^ r ≤ Real.exp (-a * t ^ 2) := by
      calc
        (4 * u * (1 - u)) ^ r ≤ (Real.exp (-(4 * c₀ ^ 2 * t ^ 2))) ^ r :=
          pow_le_pow_left₀ hfac_nn hfac_exp r
        _ = Real.exp (-a * t ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; dsimp [a]; ring
    have htail_exp : P.real {x | t < |centralSampleMedian x|} ≤ Real.exp (-a * t ^ 2) := by
      calc
        P.real {x | t < |centralSampleMedian x|} ≤ (2 * u) * (4 * u * (1 - u)) ^ r := htail
        _ ≤ 1 * (4 * u * (1 - u)) ^ r :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hfac_nn r)
        _ ≤ Real.exp (-a * t ^ 2) := by simpa using hpow_exp
    rw [show P {x | t < |centralSampleMedian x|} =
          ENNReal.ofReal (P.real {x | t < |centralSampleMedian x|}) by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)],
      ← ENNReal.ofReal_mul measureReal_nonneg, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (by
      calc
        2 * (P.real {x | t < |centralSampleMedian x|} * t)
          = 2 * t * P.real {x | t < |centralSampleMedian x|} := by ring
        _ ≤ 2 * t * Real.exp (-a * t ^ 2) :=
          mul_le_mul_of_nonneg_left htail_exp (mul_nonneg zero_le_two ht.1.le))
  have hleft_bd : ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal 2 * (P {x | t < |centralSampleMedian x|} * ENNReal.ofReal t) ≤
      ENNReal.ofReal (1 / (4 * c₀ ^ 2 * (r : ℝ))) :=
    (lintegral_mono_ae hleft_ae).trans (lintegral_two_mul_exp_neg_sq_Ioo_one (by positivity))
  let D : ℝ := 16 * Cq ^ 2 * γ ^ (r - 1)
  have hD_nn : 0 ≤ D := by positivity
  have hright_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ENNReal.ofReal 2 * (P {x | t < |centralSampleMedian x|} * ENNReal.ofReal t) ≤
        ENNReal.ofReal D * ENNReal.ofReal (t ^ (-α)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have htail := stable_abs_median_tail_le hα0 hindep hlaw ht_pos.le
    set u : ℝ := μ.real (Set.Ioi t)
    set u₁ : ℝ := μ.real (Set.Ioi 1)
    have hu0 : 0 ≤ u := measureReal_nonneg
    have hu1_half : u₁ ≤ 1 / 2 := stableMeasure_real_Ioi_le_half hα0 zero_le_one
    have hu_le_u1 : u ≤ u₁ :=
      measureReal_mono (Set.Ioi_subset_Ioi (le_of_lt ht)) (measure_ne_top μ _)
    have hfac_le_γ : 4 * u * (1 - u) ≤ γ := by
      dsimp [γ]; change 4 * u * (1 - u) ≤ 4 * u₁ * (1 - u₁)
      have hdiff : 4 * u₁ * (1 - u₁) - 4 * u * (1 - u) = 4 * (u₁ - u) * (1 - u - u₁) := by ring
      nlinarith
    have hfac_nn : 0 ≤ 4 * u * (1 - u) :=
      mul_nonneg (mul_nonneg (by positivity) hu0) (sub_nonneg.mpr measureReal_le_one)
    have hu_markov : u ≤ Cq / t ^ q := markov_stableMeasure_Ioi hα0 hq_pos hq_lt ht_pos
    have hstep1 : P.real {x | t < |centralSampleMedian x|} ≤
        8 * (Cq / t ^ q) ^ 2 * γ ^ (r - 1) := by
      calc
        P.real {x | t < |centralSampleMedian x|}
          ≤ 2 * u * (4 * u * (1 - u)) ^ (1 + (r - 1)) := by
              rw [← show r = 1 + (r - 1) by omega]; exact htail
        _ = 2 * u * (4 * u * (1 - u)) * (4 * u * (1 - u)) ^ (r - 1) := by
            rw [pow_add, pow_one]; ring
        _ ≤ 2 * u * (4 * u) * γ ^ (r - 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
              (pow_le_pow_left₀ hfac_nn hfac_le_γ (r - 1))
              (pow_nonneg hfac_nn (r - 1)) (by positivity)
        _ = 8 * u ^ 2 * γ ^ (r - 1) := by ring
        _ ≤ 8 * (Cq / t ^ q) ^ 2 * γ ^ (r - 1) := by gcongr
    have htail_bd : 2 * (P.real {x | t < |centralSampleMedian x|} * t) ≤ D * t ^ (-α) := by
      calc
        2 * (P.real {x | t < |centralSampleMedian x|} * t)
          ≤ 2 * ((8 * (Cq / t ^ q) ^ 2 * γ ^ (r - 1)) * t) := by gcongr
        _ = 16 * γ ^ (r - 1) * ((Cq / t ^ q) ^ 2 * t) := by ring
        _ = D * t ^ (-α) := by rw [div_rpow_sq_mul_self_eq Cq α t ht_pos]; dsimp [D]; ring
    rw [show P {x | t < |centralSampleMedian x|} =
          ENNReal.ofReal (P.real {x | t < |centralSampleMedian x|}) by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)],
      ← ENNReal.ofReal_mul measureReal_nonneg, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul hD_nn]
    exact ENNReal.ofReal_le_ofReal htail_bd
  have hright_bd : ∫⁻ t in Set.Ioi (1 : ℝ),
        ENNReal.ofReal 2 * (P {x | t < |centralSampleMedian x|} * ENNReal.ofReal t) ≤
      ENNReal.ofReal (D / (α - 1)) := by
    have hIoi :=
      TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (s := -α) (by linarith [hα.1]) zero_lt_one
    have hval : -(1 : ℝ) ^ (-α + 1) / (-α + 1) = 1 / (α - 1) := by
      rw [Real.one_rpow]; field_simp [show -α + 1 ≠ 0 by linarith, hα1_pos.ne']; ring
    calc
      ∫⁻ t in Set.Ioi (1 : ℝ),
          ENNReal.ofReal 2 * (P {x | t < |centralSampleMedian x|} * ENNReal.ofReal t)
        ≤ ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal D * ENNReal.ofReal (t ^ (-α)) :=
          lintegral_mono_ae hright_ae
      _ = ENNReal.ofReal D * ENNReal.ofReal (1 / (α - 1)) := by
          rw [lintegral_const_mul _ (by fun_prop), hIoi, hval]
      _ = ENNReal.ofReal (D / (α - 1)) := by rw [← ENNReal.ofReal_mul hD_nn, mul_one_div]
  have hD_le : D / (α - 1) ≤ 16 * Cq ^ 2 / ((α - 1) * (1 - γ)) / (r : ℝ) := by
    dsimp [D]
    calc
      16 * Cq ^ 2 * γ ^ (r - 1) / (α - 1) = (16 * Cq ^ 2 / (α - 1)) * γ ^ (r - 1) := by ring
      _ ≤ (16 * Cq ^ 2 / (α - 1)) * (1 / ((1 - γ) * (r : ℝ))) :=
          mul_le_mul_of_nonneg_left (pow_pred_le_inv_one_sub_mul hγ0 hγ1 hr)
            (div_nonneg (by positivity) hα1_pos.le)
      _ = 16 * Cq ^ 2 / ((α - 1) * (1 - γ)) / (r : ℝ) := by
          field_simp [hα1_pos.ne', h1γ_pos.ne', hr_pos.ne']
  have h2r1_pos : (0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2r1_le : ((2 * r + 1 : ℕ) : ℝ) ≤ 3 * (r : ℝ) := by
    exact_mod_cast (by omega : 2 * r + 1 ≤ 3 * r)
  have hinv_r : 1 / (r : ℝ) ≤ 3 / ((2 * r + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hr_pos h2r1_pos]; linarith
  have h1_eq : 1 / (4 * c₀ ^ 2 * (r : ℝ)) = 1 / (4 * c₀ ^ 2) / (r : ℝ) :=
    (div_div 1 (4 * c₀ ^ 2) (r : ℝ)).symm
  have hreal_bd : 1 / (4 * c₀ ^ 2 * (r : ℝ)) + D / (α - 1) ≤
      (3 * K₀) / ((2 * r + 1 : ℕ) : ℝ) := by
    calc
      1 / (4 * c₀ ^ 2 * (r : ℝ)) + D / (α - 1)
        ≤ 1 / (4 * c₀ ^ 2) / (r : ℝ) + 16 * Cq ^ 2 / ((α - 1) * (1 - γ)) / (r : ℝ) := by
          linarith [hD_le, h1_eq]
      _ = K₀ * (1 / (r : ℝ)) := by dsimp [K₀]; ring
      _ ≤ K₀ * (3 / ((2 * r + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hinv_r hK₀_pos.le
      _ = (3 * K₀) / ((2 * r + 1 : ℕ) : ℝ) := by ring
  rw [hlayer]
  exact (add_le_add hleft_bd hright_bd).trans
    (by rw [← ENNReal.ofReal_add (by positivity) (div_nonneg hD_nn hα1_pos.le)]
        exact ENNReal.ofReal_le_ofReal hreal_bd)

private lemma memLp_two_centralSampleMedian_pi {α : ℝ} (hα : α ∈ Set.Ioc 1 2) {r : ℕ}
    (hr : 1 ≤ r) :
    MemLp centralSampleMedian 2
      (Measure.pi fun _ : Fin (2 * r + 1) ↦ TauCeti.Probability.stableMeasure α 0 1 0) := by
  obtain ⟨K, _, hbd⟩ := exists_lintegral_sq_centralSampleMedian_pi_le hα
  rw [memLp_two_iff_integrable_sq measurable_centralSampleMedian.aestronglyMeasurable]
  refine ⟨(measurable_centralSampleMedian.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact (hbd r hr).trans_lt ENNReal.ofReal_lt_top

/-- **Square-integrability (`L²` membership) of the standard symmetric `α`-stable sample median.**
For `α ∈ Set.Ioc 1 2` and `1 ≤ r` (`n = 2 * r + 1 ≥ 3`), the central sample median of `2 * r + 1`
mutually independent `TauCeti.Probability.stableMeasure α 0 1 0` random variables belongs to
`MemLp · 2 P`. -/
theorem memLp_two_centralSampleMedian_stableMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα : α ∈ Set.Ioc 1 2) {r : ℕ}
    (hr : 1 ≤ r) {X : Fin (2 * r + 1) → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i : Fin (2 * r + 1), HasLaw (X i) (TauCeti.Probability.stableMeasure α 0 1 0) P) :
    MemLp (fun ω ↦ centralSampleMedian (fun i ↦ X i ω)) 2 P :=
  (hindep.hasLaw_pi hlaw).memLp_comp (memLp_two_centralSampleMedian_pi hα hr)

private lemma centralSampleMedian_fin_one_fun (y : Fin 1 → ℝ) :
    centralSampleMedian y = y 0 := by
  have heq : y = ![y 0] := by ext i; fin_cases i; rfl
  conv_lhs => rw [heq]; exact centralSampleMedian_fin_one (y 0)

/-- **`L¹` integrability of the standard symmetric `α`-stable sample median.** For every
`α ∈ Set.Ioc 1 2` and every `r : ℕ` (including `r = 0`), the central sample median of `2 * r + 1`
mutually independent `TauCeti.Probability.stableMeasure α 0 1 0` draws is `P`-integrable. -/
theorem integrable_centralSampleMedian_stableMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc 1 2) {r : ℕ}
    {X : Fin (2 * r + 1) → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i : Fin (2 * r + 1), HasLaw (X i) (TauCeti.Probability.stableMeasure α 0 1 0) P) :
    Integrable (fun ω ↦ centralSampleMedian (fun i ↦ X i ω)) P := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hα0 : α ∈ Set.Ioc 0 2 := ⟨zero_lt_one.trans hα.1, hα.2⟩
    have hint_abs : Integrable (fun x : ℝ ↦ |x| ^ (1 : ℝ))
        (TauCeti.Probability.stableMeasure α 0 1 0) :=
      (TauCeti.Probability.integrable_abs_rpow_stableMeasure_iff hα0 (by norm_num)
        zero_lt_one).mpr (Or.inr (Or.inr hα.1))
    have hint_norm : Integrable (fun x : ℝ ↦ ‖(id : ℝ → ℝ) x‖)
        (TauCeti.Probability.stableMeasure α 0 1 0) := by
      simpa [Real.rpow_one, Real.norm_eq_abs] using hint_abs
    have hX0 : Integrable (X 0) P :=
      (hlaw 0).integrable ((integrable_norm_iff aestronglyMeasurable_id).mp hint_norm)
    rwa [funext fun ω ↦ centralSampleMedian_fin_one_fun (fun i ↦ X i ω)]
  · exact (memLp_two_centralSampleMedian_stableMeasure hα hr_pos hindep hlaw).integrable
      one_le_two

/-- **Zero expectation of the standard symmetric `α`-stable sample median.** For `α ∈ Set.Ioc 1 2`
and any `r : ℕ`, the central sample median of `2 * r + 1` mutually independent
`TauCeti.Probability.stableMeasure α 0 1 0` random variables has expectation `0`. -/
theorem integral_centralSampleMedian_stableMeasure_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc 1 2) {r : ℕ}
    {X : Fin (2 * r + 1) → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i : Fin (2 * r + 1), HasLaw (X i) (TauCeti.Probability.stableMeasure α 0 1 0) P) :
    ∫ ω, centralSampleMedian (fun i ↦ X i ω) ∂P = 0 :=
  integral_centralSampleMedian_eq_zero_of_map_neg hindep hlaw
    (stableMeasure_symm_zero_one α) (integrable_centralSampleMedian_stableMeasure hα hindep hlaw)

/-- Pushforward invariance of the squared sample median under independent
`TauCeti.Probability.stableMeasure α 0 1 0` observations (`α ∈ Set.Ioc 1 2`, `1 ≤ r`). -/
theorem integral_sq_centralSampleMedian_stableMeasure_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα : α ∈ Set.Ioc 1 2) {r : ℕ}
    (hr : 1 ≤ r) {X : Fin (2 * r + 1) → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i : Fin (2 * r + 1), HasLaw (X i) (TauCeti.Probability.stableMeasure α 0 1 0) P) :
    ∫ ω, (centralSampleMedian (fun i ↦ X i ω)) ^ 2 ∂P =
      stableSampleMedianVar α (2 * r + 1) := by
  have hα0 : α ∈ Set.Ioc 0 2 := ⟨zero_lt_one.trans hα.1, hα.2⟩
  let _ := isProb_stable_std hα0
  rw [stableSampleMedianVar_eq_integral α (2 * r + 1)]
  exact (hindep.hasLaw_pi hlaw).integral_comp
    (memLp_two_centralSampleMedian_pi hα hr).integrable_sq.aestronglyMeasurable

/-- **Variance of the standard symmetric `α`-stable sample median.** For `α ∈ Set.Ioc 1 2` and
`1 ≤ r`, the variance `Var[centralSampleMedian X; P]` coincides with
`stableSampleMedianVar α (2 * r + 1)`. -/
theorem variance_centralSampleMedian_stableMeasure_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc 1 2) {r : ℕ}
    (hr : 1 ≤ r) {X : Fin (2 * r + 1) → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i : Fin (2 * r + 1), HasLaw (X i) (TauCeti.Probability.stableMeasure α 0 1 0) P) :
    Var[fun ω ↦ centralSampleMedian (fun i ↦ X i ω); P] =
      stableSampleMedianVar α (2 * r + 1) := by
  rw [variance_eq_sub (memLp_two_centralSampleMedian_stableMeasure hα hr hindep hlaw),
    integral_centralSampleMedian_stableMeasure_eq_zero hα hindep hlaw]
  simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  exact integral_sq_centralSampleMedian_stableMeasure_eq hα hr hindep hlaw

/-- **Maritz–Jarrett second-moment formula for the standard symmetric `α`-stable sample median.**
For `α ∈ Set.Ioc 1 2` and `1 ≤ r`, `stableSampleMedianVar α (2 * r + 1)` equals
`centralSampleMedianWeight r * ∫ x, x ^ 2 * (F(x) * (1 - F(x))) ^ r ∂(stableMeasure α 0 1 0)`. -/
theorem stableSampleMedianVar_eq_maritzJarrett {α : ℝ} (hα : α ∈ Set.Ioc 1 2) {r : ℕ}
    (hr : 1 ≤ r) :
    stableSampleMedianVar α (2 * r + 1) =
      centralSampleMedianWeight r *
        ∫ x, x ^ 2 *
          (cdf (TauCeti.Probability.stableMeasure α 0 1 0) x *
            (1 - cdf (TauCeti.Probability.stableMeasure α 0 1 0) x)) ^ r
          ∂(TauCeti.Probability.stableMeasure α 0 1 0) := by
  have hα0 : α ∈ Set.Ioc 0 2 := ⟨zero_lt_one.trans hα.1, hα.2⟩
  let μ := TauCeti.Probability.stableMeasure α 0 1 0
  let _ := isProb_stable_std hα0
  let P := Measure.pi fun _ : Fin (2 * r + 1) ↦ μ
  have hindep : iIndepFun (fun (i : Fin (2 * r + 1)) (x : Fin (2 * r + 1) → ℝ) ↦ x i) P :=
    iIndepFun_pi (μ := fun _ : Fin (2 * r + 1) ↦ μ) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ i : Fin (2 * r + 1), HasLaw (fun x : Fin (2 * r + 1) → ℝ ↦ x i) μ P :=
    fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ : Fin (2 * r + 1) ↦ μ) i).hasLaw
  rw [stableSampleMedianVar_eq_integral α (2 * r + 1)]
  exact integral_comp_centralSampleMedian_eq hindep hlaw
    (TauCeti.Probability.stableMeasure_eq_withDensity_ofReal α 0 (zero_lt_one' ℝ≥0) 0)
    (TauCeti.Probability.continuous_stablePDFReal α 0 1 0)
    (TauCeti.Probability.stablePDFReal_nonneg α 0 1 0)
    (continuous_pow 2).aestronglyMeasurable
    (memLp_two_centralSampleMedian_pi hα hr).integrable_sq

/-- **Uniform `O(1 / (2 * r + 1))` second-moment bound for the standard symmetric `α`-stable
sample median.** For every `α ∈ Set.Ioc 1 2`, there exists a constant `0 < K` such that
`stableSampleMedianVar α (2 * r + 1) ≤ K / (2 * r + 1)` for all `1 ≤ r`. -/
theorem exists_stableSampleMedianVar_le_div {α : ℝ} (hα : α ∈ Set.Ioc 1 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℕ, 1 ≤ r →
      stableSampleMedianVar α (2 * r + 1) ≤ K / ((2 * r + 1 : ℕ) : ℝ) := by
  obtain ⟨K, hK_pos, hbd⟩ := exists_lintegral_sq_centralSampleMedian_pi_le hα
  refine ⟨K, hK_pos, fun r hr ↦ ?_⟩
  have h2r1_pos : (0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine (ENNReal.ofReal_le_ofReal_iff (div_nonneg hK_pos.le h2r1_pos.le)).mp ?_
  rw [stableSampleMedianVar_eq_integral α (2 * r + 1),
    ofReal_integral_eq_lintegral_ofReal (memLp_two_centralSampleMedian_pi hα hr).integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact hbd r hr

/-- **Singleton Gaussian base case (`n = 1`, `α = 2`).** For `α = 2`, even a singleton sample
`X : Fin 1 → Ω → ℝ` with law `TauCeti.Probability.stableMeasure 2 0 1 0` has square-integrable
central sample median `MemLp (centralSampleMedian X) 2 P`. -/
theorem memLp_two_centralSampleMedian_fin_one_stableMeasure_two {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Fin 1 → Ω → ℝ}
    (hlaw : ∀ i : Fin 1, HasLaw (X i) (TauCeti.Probability.stableMeasure 2 0 1 0) P) :
    MemLp (fun ω ↦ centralSampleMedian (fun i ↦ X i ω)) 2 P := by
  have hid : MemLp (id : ℝ → ℝ) 2 (TauCeti.Probability.stableMeasure 2 0 1 0) :=
    (TauCeti.Probability.memLp_two_id_stableMeasure_iff ⟨by norm_num, le_rfl⟩
      (by norm_num)).mpr (Or.inr rfl)
  have hX0 : MemLp (X 0) 2 P := (hlaw 0).memLp hid
  rwa [funext fun ω ↦ centralSampleMedian_fin_one_fun (fun i ↦ X i ω)]

/-- **Sharpness of `1 ≤ r` (`n ≥ 3`) for heavy-tailed symmetric stable laws (`α ∈ Set.Ioo 1 2`).**
At `n = 1` (`r = 0`), if `X : Fin 1 → Ω → ℝ` has marginal law
`TauCeti.Probability.stableMeasure α 0 1 0` with `α ∈ Set.Ioo 1 2`, then
`centralSampleMedian X` does not belong to `MemLp · 2 P`. -/
theorem not_memLp_two_centralSampleMedian_fin_one_stableMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {α : ℝ} (hα : α ∈ Set.Ioo 1 2) {X : Fin 1 → Ω → ℝ}
    (hlaw : ∀ i : Fin 1, HasLaw (X i) (TauCeti.Probability.stableMeasure α 0 1 0) P) :
    ¬ MemLp (fun ω ↦ centralSampleMedian (fun i ↦ X i ω)) 2 P := by
  intro hmem
  rw [funext fun ω ↦ centralSampleMedian_fin_one_fun (fun i ↦ X i ω)] at hmem
  have hmap : MemLp (id : ℝ → ℝ) 2 (P.map (X 0)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hlaw 0).aemeasurable).mpr hmem
  rw [(hlaw 0).map_eq] at hmap
  have hα0 : α ∈ Set.Ioc 0 2 := ⟨zero_lt_one.trans hα.1, hα.2.le⟩
  rcases (TauCeti.Probability.memLp_two_id_stableMeasure_iff hα0 (by norm_num)).mp hmap with
    hs0 | hα2
  · exact one_ne_zero hs0
  · exact hα.2.ne hα2

end SymmetricStableMoments

end ProbabilityTheory
