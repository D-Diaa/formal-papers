module

public import PaperLib.Probability.Combinatorics.InfiniteUrn.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Poisson.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Combinatorics.InfiniteUrn.PoissonizedCLT
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Poisson Central Moments, Derivative Asymptotics, and Monotone De-Poissonization

This module develops central `L²`, `L¹`, and fourth central moment estimates for the Poisson
distribution, proves the derivative-to-standard-deviation asymptotics for `poissonUrnMean`, and
establishes a general monotone `L¹` de-Poissonization theorem converting a Poissonized central
limit theorem into a fixed-horizon discrete-time central limit theorem.

## Main declarations

* `PaperLib.ProbabilityTheory.integrable_sub_natCast_pow_two_poissonMeasure`,
  `PaperLib.ProbabilityTheory.integral_sub_natCast_pow_two_poissonMeasure`,
  `PaperLib.ProbabilityTheory.integral_abs_sub_natCast_le_sqrt_poissonMeasure`,
  `PaperLib.ProbabilityTheory.integral_sub_natCast_pow_four_poissonMeasure`: central `L²`, `L¹`, and
  fourth central moment estimates for `poissonMeasure r`.
* `PaperLib.ProbabilityTheory.abs_poissonUrnMean_sub_le_deriv`,
  `PaperLib.ProbabilityTheory.tendsto_sqrt_mul_deriv_poissonUrnMean_div`,
  `PaperLib.ProbabilityTheory.tendsto_sqrt_mul_deriv_poissonUrnMean_shift_div`: derivative increment
  and `√n · μ'(n - n^(2/3)) / σ(n) → 0` asymptotics.
* `PaperLib.ProbabilityTheory.tendstoInDistribution_of_poissonized_monotone`: general monotone `L¹`
  de-Poissonization theorem.

## Formalization notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Elementary Bounds and Poisson Central Moments -/

section PoissonCentralMoments

private lemma mul_exp_neg_two_mul_le (x : ℝ) :
    x * Real.exp (-2 * x) ≤ Real.exp (-x) * (1 - Real.exp (-x)) := by
  have h1 : (x + 1) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos _).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  rw [show x * Real.exp (-2 * x) = Real.exp (-x) * (x * Real.exp (-x)) by
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

private lemma rpow_half_sub_two_thirds_ge {n : ℕ} (hn : 8 ≤ n) :
    (n : ℝ) / 2 ≤ (n : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h13 : 2 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hp := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hn : (2 : ℝ) ^ (3 : ℝ) ≤ n) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [← Real.rpow_mul (by positivity)] at hp; norm_num at hp; exact hp
  have hfac : (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  nlinarith [Real.rpow_nonneg hn_pos.le (2 / 3 : ℝ)]

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦
    ⟨(max b 0) ^ 2, fun _ hx ↦ (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)⟩

private lemma tendsto_rpow_one_div_atTop {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (k : ℝ))) atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt ((max M 0) ^ k)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h2 := Real.rpow_le_rpow (by positivity) (le_trans hN.le (Nat.cast_le.mpr hn))
      (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rw [← Real.rpow_natCast (max M 0) k, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one] at h2
    exact (le_max_left M 0).trans h2

/-- Integrability of `((k : ℝ) - (r : ℝ)) ^ 2` under `poissonMeasure r`. -/
lemma integrable_sub_natCast_pow_two_poissonMeasure (r : ℝ≥0) :
    Integrable (fun k : ℕ ↦ ((k : ℝ) - (r : ℝ)) ^ 2) (poissonMeasure r) := by
  have h2 :=
    TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (by norm_num : (0 : ℝ) ≤ 2)
  have h1 := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
  rw [show (fun k : ℕ ↦ ((k : ℝ) - (r : ℝ)) ^ 2) = fun k : ℕ ↦
      (k : ℝ) ^ (2 : ℝ) - 2 * (r : ℝ) * (k : ℝ) ^ (1 : ℝ) + (r : ℝ) ^ 2 from funext fun k ↦ by
    simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
  exact (h2.sub (h1.const_mul _)).add (integrable_const _)

/-- Second central moment of `poissonMeasure r`:
`∫ k : ℕ, ((k : ℝ) - (r : ℝ)) ^ 2 ∂(poissonMeasure r) = r`. -/
lemma integral_sub_natCast_pow_two_poissonMeasure (r : ℝ≥0) :
    ∫ k : ℕ, ((k : ℝ) - (r : ℝ)) ^ 2 ∂(poissonMeasure r) = (r : ℝ) := by
  rw [show (fun k : ℕ ↦ ((k : ℝ) - (r : ℝ)) ^ 2) = fun k : ℕ ↦
      ((k : ℝ) - ∫ k' : ℕ, (k' : ℝ) ∂(poissonMeasure r)) ^ 2 from funext fun k ↦ by
    rw [TauCeti.Probability.integral_natCast_poissonMeasure],
    ← variance_eq_integral (measurable_of_countable _).aemeasurable,
    TauCeti.Probability.variance_natCast_poissonMeasure]

/-- First central absolute moment bound for `poissonMeasure r`:
`∫ k : ℕ, |(k : ℝ) - (r : ℝ)| ∂(poissonMeasure r) ≤ √(r : ℝ)`. -/
lemma integral_abs_sub_natCast_le_sqrt_poissonMeasure (r : ℝ≥0) :
    ∫ k : ℕ, |(k : ℝ) - (r : ℝ)| ∂(poissonMeasure r) ≤ √(r : ℝ) := by
  have hmem : MemLp (fun k : ℕ ↦ |(k : ℝ) - (r : ℝ)|) 2 (poissonMeasure r) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr <| by
      simpa only [sq_abs] using integrable_sub_natCast_pow_two_poissonMeasure r
  exact (integral_le_sqrt_integral_sq hmem).trans_eq <| by
    simp_rw [sq_abs, integral_sub_natCast_pow_two_poissonMeasure]

private lemma hasSum_sub_natCast_pow_four_poissonMeasure (r : ℝ≥0) :
    HasSum (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) *
      ((k : ℝ) - (r : ℝ)) ^ 4) (3 * (r : ℝ) ^ 2 + (r : ℝ)) := by
  have hdesc2 : ∀ k : ℕ, ((k.descFactorial 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := fun k ↦ by
    rcases k with _ | _ | k <;> simp [Nat.descFactorial_succ]; ring
  have hdesc3 : ∀ k : ℕ,
      ((k.descFactorial 3 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := fun k ↦ by
    rcases k with _ | _ | _ | k <;> simp [Nat.descFactorial_succ]; ring
  have hdesc4 : ∀ k : ℕ, ((k.descFactorial 4 : ℕ) : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := fun k ↦ by
    rcases k with _ | _ | _ | _ | k <;> simp [Nat.descFactorial_succ]; ring
  have hpoly : ∀ k : ℕ, ((k : ℝ) - (r : ℝ)) ^ 4 =
      ((k.descFactorial 4 : ℕ) : ℝ) + (6 - 4 * (r : ℝ)) * ((k.descFactorial 3 : ℕ) : ℝ) +
      (7 - 12 * (r : ℝ) + 6 * (r : ℝ) ^ 2) * ((k.descFactorial 2 : ℕ) : ℝ) +
      (1 - 4 * (r : ℝ) + 6 * (r : ℝ) ^ 2 - 4 * (r : ℝ) ^ 3) * ((k.descFactorial 1 : ℕ) : ℝ) +
      (r : ℝ) ^ 4 * ((k.descFactorial 0 : ℕ) : ℝ) := fun k ↦ by
    simp only [Nat.descFactorial_zero, Nat.descFactorial_one, Nat.cast_one]
    rw [hdesc2, hdesc3, hdesc4]; ring
  have hcomb := ((((TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 4).add
      ((TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 3).mul_left
        (6 - 4 * (r : ℝ)))).add
      ((TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 2).mul_left
        (7 - 12 * (r : ℝ) + 6 * (r : ℝ) ^ 2))).add
      ((TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 1).mul_left
        (1 - 4 * (r : ℝ) + 6 * (r : ℝ) ^ 2 - 4 * (r : ℝ) ^ 3))).add
      ((TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 0).mul_left ((r : ℝ) ^ 4))
  convert hcomb using 1
  · ext k; rw [hpoly k]; ring
  · ring

/-- Integrability of `((k : ℝ) - (r : ℝ)) ^ 4` under `poissonMeasure r`. -/
lemma integrable_sub_natCast_pow_four_poissonMeasure (r : ℝ≥0) :
    Integrable (fun k : ℕ ↦ ((k : ℝ) - (r : ℝ)) ^ 4) (poissonMeasure r) :=
  integrable_poissonMeasure_iff.mpr <| by
    simpa only [Real.norm_of_nonneg (Even.pow_nonneg (by decide : Even 4) _),
      Real.norm_of_nonneg (Real.exp_pos _).le, div_eq_mul_inv] using
      (hasSum_sub_natCast_pow_four_poissonMeasure r).summable

/-- Exact fourth central moment of a Poisson random variable:
`∫ k : ℕ, ((k : ℝ) - (r : ℝ)) ^ 4 ∂(poissonMeasure r) = 3 * (r : ℝ) ^ 2 + (r : ℝ)`. -/
theorem integral_sub_natCast_pow_four_poissonMeasure (r : ℝ≥0) :
    ∫ k : ℕ, ((k : ℝ) - (r : ℝ)) ^ 4 ∂(poissonMeasure r) = 3 * (r : ℝ) ^ 2 + (r : ℝ) :=
  (hasSum_integral_poissonMeasure (integrable_sub_natCast_pow_four_poissonMeasure r)).unique
    (hasSum_sub_natCast_pow_four_poissonMeasure r)

end PoissonCentralMoments

/-! ### Derivative Asymptotics and General Monotone `L¹` De-Poissonization -/

section MonotoneDePoissonization

private lemma summable_mul_exp_neg {ι : Type*} {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r)
    {s : ℝ} (hs : 0 ≤ s) :
    Summable fun i ↦ r i * Real.exp (-r i * s) :=
  Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hr₀ i) (Real.exp_pos _).le)
    (fun i ↦ mul_le_of_le_one_right (hr₀ i) (Real.exp_le_one_iff.mpr (by nlinarith [hr₀ i]))) hr

/-- Mean increment bound in terms of the right-tail derivative: for `0 ≤ s ≤ u, v`,
`|poissonUrnMean r u - poissonUrnMean r v| ≤ (∑' i, r i * Real.exp (-r i * s)) * |u - v|`. -/
lemma abs_poissonUrnMean_sub_le_deriv {ι : Type*} {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r)
    {s u v : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hsv : s ≤ v) :
    |poissonUrnMean r u - poissonUrnMean r v| ≤
      (∑' i, r i * Real.exp (-r i * s)) * |u - v| := by
  have hdiff : poissonUrnMean r u - poissonUrnMean r v =
      ∑' i, ((1 - Real.exp (-r i * u)) - (1 - Real.exp (-r i * v))) :=
    ((summable_one_sub_exp_neg_mul hr₀ hr (hs.trans hsu)).hasSum.sub
      (summable_one_sub_exp_neg_mul hr₀ hr (hs.trans hsv)).hasSum).tsum_eq.symm
  have hterm : ∀ i, |(1 - Real.exp (-r i * u)) - (1 - Real.exp (-r i * v))| ≤
      (r i * Real.exp (-r i * s)) * |u - v| := fun i ↦ by
    have hpair : ∀ a b : ℝ, s ≤ a → a ≤ b →
        |(1 - Real.exp (-r i * a)) - (1 - Real.exp (-r i * b))| ≤
          (r i * Real.exp (-r i * s)) * |a - b| := fun a b hsa hab ↦ by
      have hfac : (1 - Real.exp (-r i * a)) - (1 - Real.exp (-r i * b)) =
          -(Real.exp (-r i * a) * (1 - Real.exp (-(r i * (b - a))))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
      have hnn := one_sub_exp_neg_nonneg (mul_nonneg (hr₀ i) (sub_nonneg.mpr hab))
      rw [hfac, abs_neg, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
      have hexp_s : Real.exp (-r i * a) ≤ Real.exp (-r i * s) :=
        Real.exp_le_exp.mpr (by nlinarith [hr₀ i])
      have h_exp_le : 1 - Real.exp (-(r i * (b - a))) ≤ r i * (b - a) := by
        linarith [Real.add_one_le_exp (-(r i * (b - a)))]
      have h1 := mul_le_mul hexp_s h_exp_le hnn (Real.exp_pos _).le
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]; nlinarith
    rcases le_total u v with huv | hvu
    · exact hpair u v hsu huv
    · rw [abs_sub_comm (1 - Real.exp (-r i * u)) _, abs_sub_comm u v]; exact hpair v u hsv hvu
  have hsum_abs := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm
    ((summable_mul_exp_neg hr₀ hr hs).mul_right |u - v|)
  have hnorm : |poissonUrnMean r u - poissonUrnMean r v| ≤
      ∑' i, |(1 - Real.exp (-r i * u)) - (1 - Real.exp (-r i * v))| := by
    rw [hdiff]
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (f := fun i ↦ (1 - Real.exp (-r i * u)) - (1 - Real.exp (-r i * v)))
      (by simpa only [Real.norm_eq_abs] using hsum_abs)
  refine hnorm.trans ?_
  rw [← tsum_mul_right]
  exact hsum_abs.tsum_le_tsum hterm ((summable_mul_exp_neg hr₀ hr hs).mul_right |u - v|)

/-- **Step 1 asymptotic**: whenever `poissonUrnVariance r t → ∞`,
`√t * (∑' i, r i * exp (-r i * t)) / √(poissonUrnVariance r t) → 0` as `t → ∞`. -/
theorem tendsto_sqrt_mul_deriv_poissonUrnMean_div {ι : Type*} {r : ι → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r) (hvar : Tendsto (poissonUrnVariance r) atTop atTop) :
    Tendsto (fun t : ℝ ↦ √t * (∑' i, r i * Real.exp (-r i * t)) / √(poissonUrnVariance r t))
      atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨F, hF⟩ := (hr.hasSum.eventually (lt_mem_nhds (by linarith [sq_pos_of_pos hε] :
    ∑' i, r i - ε ^ 2 / 4 < ∑' i, r i))).exists
  let r_tail : ι → ℝ := fun i ↦ if i ∈ F then 0 else r i
  have hr_tail_nn : ∀ i, 0 ≤ r_tail i := fun i ↦ by
    dsimp [r_tail]; split_ifs <;> [exact le_rfl; exact hr₀ i]
  have hr_tail_sum : Summable r_tail := Summable.of_nonneg_of_le hr_tail_nn
    (fun i ↦ by dsimp [r_tail]; split_ifs <;> [exact hr₀ i; exact le_rfl]) hr
  have hr_tail_lt : ∑' i, r_tail i < ε ^ 2 / 4 := by
    have hsub : (∑' i, r i) - ∑' i, r_tail i = ∑' i, if i ∈ F then r i else 0 := by
      rw [← hr.tsum_sub hr_tail_sum]; exact tsum_congr fun i ↦ by dsimp [r_tail]; split_ifs <;> ring
    have hfin : (∑' i, if i ∈ F then r i else 0) = ∑ i ∈ F, r i := by
      rw [tsum_eq_sum (s := F) fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
    linarith
  have hF_tendsto : Tendsto (fun t : ℝ ↦ √t * ∑ i ∈ F, r i * Real.exp (-r i * t)) atTop (𝓝 0) := by
    have hterm : ∀ i ∈ F, Tendsto (fun t : ℝ ↦ √t * (r i * Real.exp (-r i * t))) atTop (𝓝 0) :=
      fun i _ ↦ by
        rcases eq_or_lt_of_le (hr₀ i) with hi0 | hipos
        · simp [← hi0]
        · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_sqrt_atTop)
            (eventually_ge_atTop (0 : ℝ) |>.mono fun _ _ ↦ by positivity)
            (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
          have hexp : Real.exp (-r i * t) ≤ 1 / (r i * t) := by
            rw [show -r i * t = -(r i * t) by ring, Real.exp_neg, one_div]
            exact inv_anti₀ (mul_pos hipos ht) (by linarith [Real.add_one_le_exp (r i * t)])
          calc √t * (r i * Real.exp (-r i * t))
              ≤ √t * (r i * (1 / (r i * t))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hipos.le)
                  (Real.sqrt_nonneg t)
            _ = 1 / √t := by
                have hrt : √t ^ 2 = t := Real.sq_sqrt ht.le
                field_simp [hipos.ne', (Real.sqrt_pos.mpr ht).ne']; linarith
    simpa [Finset.mul_sum] using tendsto_finsetSum F hterm
  have hF_div : Tendsto (fun t : ℝ ↦ (√t * ∑ i ∈ F, r i * Real.exp (-r i * t)) /
      √(poissonUrnVariance r t)) atTop (𝓝 0) := by
    simpa using hF_tendsto.div_atTop (tendsto_sqrt_atTop.comp hvar)
  filter_upwards [eventually_ge_atTop (0 : ℝ), hvar.eventually (eventually_gt_atTop (0 : ℝ)),
    (Metric.tendsto_nhds.mp hF_div) (ε / 2) (half_pos hε)] with t ht0 hvt hFt
  have hsum_tail_exp : Summable fun i ↦ r_tail i * Real.exp (-r i * t) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hr_tail_nn i) (Real.exp_pos _).le)
      (fun i ↦ mul_le_mul_of_nonneg_right
        (by dsimp [r_tail]; split_ifs <;> [exact hr₀ i; exact le_rfl]) (Real.exp_pos _).le)
      (summable_mul_exp_neg hr₀ hr ht0)
  have htail_le :
      √t * (∑' i, r_tail i * Real.exp (-r i * t)) ≤ (ε / 2) * √(poissonUrnVariance r t) := by
    let a : ι → ℝ := fun i ↦ √(r_tail i)
    let b : ι → ℝ := fun i ↦ √(r i * t) * Real.exp (-r i * t)
    rw [← tsum_mul_left]
    refine (hsum_tail_exp.mul_left √t).tsum_le_of_sum_le fun s ↦ ?_
    have hprod_eq : ∑ i ∈ s, √t * (r_tail i * Real.exp (-r i * t)) = ∑ i ∈ s, a i * b i :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases h : i ∈ F <;> simp only [a, b, r_tail, h, ↓reduceIte]
        · simp
        · rw [Real.sqrt_mul (hr₀ i)]
          ring_nf
          rw [Real.sq_sqrt (hr₀ i)]; ring
    have hsq_le : (∑ i ∈ s, √t * (r_tail i * Real.exp (-r i * t))) ^ 2 ≤
        ((ε / 2) * √(poissonUrnVariance r t)) ^ 2 := by
      rw [hprod_eq]
      refine (Finset.sum_mul_sq_le_sq_mul_sq s a b).trans ?_
      have h1 : ∑ i ∈ s, a i ^ 2 ≤ ∑' i, r_tail i := by
        simp_rw [a, Real.sq_sqrt (hr_tail_nn _)]
        exact hr_tail_sum.sum_le_tsum s fun i _ ↦ hr_tail_nn i
      have h2 : ∑ i ∈ s, b i ^ 2 ≤ poissonUrnVariance r t := by
        refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
          ((summable_exp_neg_mul_one_sub_exp_neg_mul hr₀ hr ht0).sum_le_tsum s fun i _ ↦ by
            rw [neg_mul]; exact mul_nonneg (Real.exp_pos _).le
              (one_sub_exp_neg_nonneg (mul_nonneg (hr₀ i) ht0)))
        dsimp [b]; rw [mul_pow, Real.sq_sqrt (mul_nonneg (hr₀ i) ht0), ← Real.exp_nat_mul]
        rw [show ((2 : ℕ) : ℝ) * (-r i * t) = -2 * (r i * t) by push_cast; ring]
        simpa only [neg_mul] using mul_exp_neg_two_mul_le (r i * t)
      calc (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2)
          ≤ (∑' i, r_tail i) * poissonUrnVariance r t :=
            mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg hr_tail_nn)
        _ ≤ (ε ^ 2 / 4) * poissonUrnVariance r t := mul_le_mul_of_nonneg_right hr_tail_lt.le hvt.le
        _ = ((ε / 2) * √(poissonUrnVariance r t)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hvt.le]; ring
    have hle := Real.le_sqrt_of_sq_le hsq_le
    rwa [Real.sqrt_sq (mul_nonneg (half_pos hε).le (Real.sqrt_nonneg _))] at hle
  have hsplit_deriv : ∑' i, r i * Real.exp (-r i * t) =
      (∑ i ∈ F, r i * Real.exp (-r i * t)) + ∑' i, r_tail i * Real.exp (-r i * t) := by
    have hsub := (summable_mul_exp_neg hr₀ hr ht0).tsum_sub hsum_tail_exp
    have heq : (fun i ↦ r i * Real.exp (-r i * t) - r_tail i * Real.exp (-r i * t)) =
        fun i ↦ if i ∈ F then r i * Real.exp (-r i * t) else 0 :=
      funext fun i ↦ by dsimp [r_tail]; split_ifs <;> ring
    have hfin : (∑' i, if i ∈ F then r i * Real.exp (-r i * t) else 0) =
        ∑ i ∈ F, r i * Real.exp (-r i * t) := by
      rw [tsum_eq_sum (s := F) fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
    rw [heq, hfin] at hsub; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (tsum_nonneg fun i ↦ mul_nonneg (hr₀ i) (Real.exp_pos _).le)) (Real.sqrt_nonneg _))]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr₀ i) (Real.exp_pos _).le))
    (Real.sqrt_nonneg _))] at hFt
  rw [hsplit_deriv, mul_add, add_div]
  linarith [(div_le_iff₀ (Real.sqrt_pos.mpr hvt)).mpr htail_le]

/-- Shift-stability at `n - n^(2/3)`: whenever `poissonUrnVariance r n → ∞`,
`√n * (∑' i, r i * exp (-r i * (n - n^(2/3)))) / √(poissonUrnVariance r n) → 0`. -/
theorem tendsto_sqrt_mul_deriv_poissonUrnMean_shift_div {ι : Type*} {r : ι → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r)
    (hvar : Tendsto (fun n : ℕ ↦ poissonUrnVariance r n) atTop atTop) :
    Tendsto (fun n : ℕ ↦
        √(n : ℝ) * (∑' i, r i * Real.exp (-r i * ((n : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ)))) /
          √(poissonUrnVariance r n))
      atTop (𝓝 0) := by
  have hstep1 := (tendsto_sqrt_mul_deriv_poissonUrnMean_div hr₀ hr
    ((tendsto_poissonUrnVariance_nat_iff hr₀ hr).mp hvar)).comp tendsto_natCast_atTop_atTop
  have htail_exp : Tendsto (fun n : ℕ ↦ √(n : ℝ) * Real.exp (-((n : ℝ) ^ (1 / 3 : ℝ) / 2)))
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ (8 : ℝ) / (n : ℝ) ^ (1 / ((6 : ℕ) : ℝ))) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (8 : ℝ))).div_atTop (tendsto_rpow_one_div_atTop (by decide : 0 < 6))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (eventually_atTop.mpr ⟨1, fun _ _ ↦ by positivity⟩) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hx0 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) / 2 := by positivity
    have hsum3 := Real.sum_le_exp_of_nonneg hx0 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_succ, Nat.factorial_zero, Nat.cast_succ, Nat.cast_zero,
      pow_zero, pow_one, div_one] at hsum3
    norm_num at hsum3
    have hexp_inv : Real.exp (-((n : ℝ) ^ (1 / 3 : ℝ) / 2)) ≤ 8 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [Real.exp_neg]
      refine (inv_anti₀ (by positivity) (by nlinarith :
        ((n : ℝ) ^ (1 / 3 : ℝ) / 2) ^ 2 / 2 ≤ Real.exp ((n : ℝ) ^ (1 / 3 : ℝ) / 2))).trans_eq ?_
      ring
    calc √(n : ℝ) * Real.exp (-((n : ℝ) ^ (1 / 3 : ℝ) / 2))
        ≤ √(n : ℝ) * (8 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_inv (Real.sqrt_nonneg _)
      _ = 8 / (n : ℝ) ^ (1 / ((6 : ℕ) : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 2,
            ← Real.rpow_mul hn_pos.le, show (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 by norm_num,
            show (n : ℝ) ^ (1 / 2 : ℝ) =
              (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) ^ (1 / ((6 : ℕ) : ℝ)) by
              rw [← Real.rpow_sub hn_pos]; congr 1; norm_num]
          have hp1 : (n : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          have hp2 : (n : ℝ) ^ (1 / ((6 : ℕ) : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          field_simp [hp1, hp2]
  have hsqrt_var : Tendsto (fun n : ℕ ↦ √(poissonUrnVariance r n)) atTop atTop :=
    tendsto_sqrt_atTop.comp hvar
  have htot_lim : Tendsto (fun n : ℕ ↦
      Real.exp 1 * (√(n : ℝ) * (∑' i, r i * Real.exp (-r i * n)) / √(poissonUrnVariance r n)) +
      (√(n : ℝ) * Real.exp (-((n : ℝ) ^ (1 / 3 : ℝ) / 2)) * ∑' i, r i) /
        √(poissonUrnVariance r n)) atTop (𝓝 0) := by
    simpa using (hstep1.const_mul (Real.exp 1)).add
      ((htail_exp.mul_const (∑' i, r i)).div_atTop hsqrt_var)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htot_lim
    (eventually_atTop.mpr ⟨0, fun n _ ↦ div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (tsum_nonneg fun i ↦ mul_nonneg (hr₀ i) (Real.exp_pos _).le)) (Real.sqrt_nonneg _)⟩) ?_
  filter_upwards [eventually_ge_atTop 8, hvar.eventually (eventually_gt_atTop 0)] with n hn _
  have hn_pos : (0 : ℝ) < n := by positivity
  have hshift_ge := rpow_half_sub_two_thirds_ge hn
  let f1 : ι → ℝ := fun i ↦
    if r i ≤ (n : ℝ) ^ (-(2 / 3 : ℝ)) then r i * Real.exp (-r i * ((n : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ)))
    else 0
  let f2 : ι → ℝ := fun i ↦
    if (n : ℝ) ^ (-(2 / 3 : ℝ)) < r i then r i * Real.exp (-r i * ((n : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ)))
    else 0
  have hf_sum : ∀ Q_pred : ι → Prop, ∀ [DecidablePred Q_pred], Summable fun i ↦
      if Q_pred i then r i * Real.exp (-r i * ((n : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ))) else 0 :=
    fun Q_pred _ ↦ Summable.of_nonneg_of_le
      (fun i ↦ by
        by_cases h : Q_pred i
        · simp only [h, ↓reduceIte]; exact mul_nonneg (hr₀ i) (Real.exp_pos _).le
        · simp only [h, ↓reduceIte, le_rfl])
      (fun i ↦ by
        by_cases h : Q_pred i
        · simp only [h, ↓reduceIte]
          exact mul_le_of_le_one_right (hr₀ i) (Real.exp_le_one_iff.mpr (by nlinarith [hr₀ i]))
        · simp only [h, ↓reduceIte, hr₀ i]) hr
  have hf1_sum : Summable f1 := hf_sum _
  have hf2_sum : Summable f2 := hf_sum _
  have hsplit_f : ∑' i, r i * Real.exp (-r i * ((n : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ))) =
      (∑' i, f1 i) + ∑' i, f2 i := by
    rw [← hf1_sum.tsum_add hf2_sum]
    exact tsum_congr fun i ↦ by
      dsimp [f1, f2]; rcases le_or_gt (r i) ((n : ℝ) ^ (-(2 / 3 : ℝ))) with h | h
      · simp [h, not_lt_of_ge h]
      · simp [h, not_le_of_gt h]
  have hf1_le : ∑' i, f1 i ≤ Real.exp 1 * ∑' i, r i * Real.exp (-r i * n) := by
    rw [← tsum_mul_left]
    refine hf1_sum.tsum_le_tsum (fun i ↦ ?_) ((summable_mul_exp_neg hr₀ hr hn_pos.le).mul_left _)
    dsimp [f1]; split_ifs with hle
    · have hprod1 : r i * (n : ℝ) ^ (2 / 3 : ℝ) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hn_pos.le (2 / 3 : ℝ))
        rwa [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero] at this
      have hexp : Real.exp (-r i * ((n : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ))) ≤
          Real.exp 1 * Real.exp (-r i * n) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      nlinarith [hr₀ i]
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hr₀ i) (Real.exp_pos _).le)
  have hf2_le : ∑' i, f2 i ≤ Real.exp (-((n : ℝ) ^ (1 / 3 : ℝ) / 2)) * ∑' i, r i := by
    rw [← tsum_mul_left]
    refine hf2_sum.tsum_le_tsum (fun i ↦ ?_) (hr.mul_left _)
    dsimp [f2]; split_ifs with hgt
    · have h1 : (n : ℝ) ^ (-(2 / 3 : ℝ)) * ((n : ℝ) / 2) = (n : ℝ) ^ (1 / 3 : ℝ) / 2 := by
        rw [mul_div_assoc']; nth_rw 2 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; congr 2; norm_num
      have hmul : (n : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ r i * ((n : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ)) := by
        rw [← h1]
        exact (mul_le_mul_of_nonneg_right hgt.le (by positivity)).trans
          (mul_le_mul_of_nonneg_left hshift_ge (hr₀ i))
      rw [mul_comm (Real.exp (-((n : ℝ) ^ (1 / 3 : ℝ) / 2))) (r i)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (hr₀ i)
    · exact mul_nonneg (Real.exp_pos _).le (hr₀ i)
  rw [hsplit_f]
  have hnum : √(n : ℝ) * ((∑' i, f1 i) + ∑' i, f2 i) ≤
      Real.exp 1 * (√(n : ℝ) * ∑' i, r i * Real.exp (-r i * n)) +
      √(n : ℝ) * Real.exp (-((n : ℝ) ^ (1 / 3 : ℝ) / 2)) * ∑' i, r i := by
    have hsum_le := add_le_add (mul_le_mul_of_nonneg_left hf1_le (Real.sqrt_nonneg (n : ℝ)))
      (mul_le_mul_of_nonneg_left hf2_le (Real.sqrt_nonneg (n : ℝ)))
    nlinarith
  refine (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- **General Monotone `L¹` De-Poissonization Theorem**: if a measurable process `W : ℕ → Ω → ℝ`
starts at `0` almost surely, is pathwise monotone, has `C`-Lipschitz increments, has expectation
within `B` of `poissonUrnMean r k`, `poissonUrnVariance r n → ∞`, and satisfies the Poissonized
central limit theorem on `P.prod (poissonMeasure (n : ℝ≥0))`, then `W n` satisfies the
central limit theorem under `P` centered by both `poissonUrnMean r n` and `∫ ω, W n ω ∂P`. -/
theorem tendstoInDistribution_of_poissonized_monotone {ι Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r)
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ k, Measurable (W k))
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hW0 : W 0 =ᵐ[P] 0)
    (hW_mono : ∀ᵐ ω ∂P, Monotone (fun k ↦ W k ω))
    (hW_lip : ∀ k n : ℕ, ∀ᵐ ω ∂P, |W k ω - W n ω| ≤ C * |(k : ℝ) - (n : ℝ)|)
    (hW_mean : ∀ k : ℕ, |(∫ ω, W k ω ∂P) - poissonUrnMean r k| ≤ B)
    (hvar : Tendsto (fun n : ℕ ↦ poissonUrnVariance r n) atTop atTop)
    {Z : Ω' → ℝ}
    (h_pois : TendstoInDistribution
      (fun (n : ℕ) (p : Ω × ℕ) ↦
        (W p.2 p.1 - poissonUrnMean r n) / √(poissonUrnVariance r n))
      atTop Z (fun n ↦ P.prod (poissonMeasure (n : ℝ≥0))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (W n ω - poissonUrnMean r n) / √(poissonUrnVariance r n))
      atTop Z (fun _ ↦ P) P' ∧
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (W n ω - ∫ ω', W n ω' ∂P) / √(poissonUrnVariance r n))
      atTop Z (fun _ ↦ P) P' := by
  let Q : ℕ → Measure (Ω × ℕ) := fun n ↦ P.prod (poissonMeasure (n : ℝ≥0))
  have hW_int : ∀ k : ℕ, Integrable (W k) P := fun k ↦
    Integrable.of_bound (hW_meas k).aestronglyMeasurable (C * (k : ℝ)) <| by
      filter_upwards [hW0, hW_lip k 0] with ω h0 hlip
      simp only [h0, Pi.zero_apply, sub_zero, Nat.cast_zero,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] at hlip
      simpa only [Real.norm_eq_abs] using hlip
  have hW_diff_int : ∀ k n : ℕ, Integrable (fun ω ↦ |W k ω - W n ω|) P := fun k n ↦
    ((hW_int k).sub (hW_int n)).abs
  have hL1_lip : ∀ k n : ℕ, ∫ ω, |W k ω - W n ω| ∂P ≤ C * |(k : ℝ) - (n : ℝ)| := fun k n ↦
    (integral_mono_ae (hW_diff_int k n) (integrable_const _) (hW_lip k n)).trans_eq
      (by simp [integral_const, probReal_univ])
  have hL1_mean : ∀ k n : ℕ,
      ∫ ω, |W k ω - W n ω| ∂P ≤ |poissonUrnMean r k - poissonUrnMean r n| + 2 * B := fun k n ↦ by
    have heq : ∫ ω, |W k ω - W n ω| ∂P = |(∫ ω, W k ω ∂P) - (∫ ω, W n ω ∂P)| := by
      rcases le_total k n with hkn | hnk
      · rw [integral_congr_ae (hW_mono.mono fun ω h ↦ by
            rw [abs_of_nonpos (sub_nonpos.mpr (h hkn)), neg_sub]),
          integral_sub (hW_int n) (hW_int k), abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (integral_mono_ae (hW_int k) (hW_int n)
            (hW_mono.mono fun _ h ↦ h hkn)))]
      · rw [integral_congr_ae (hW_mono.mono fun ω h ↦ abs_of_nonneg (sub_nonneg.mpr (h hnk))),
          integral_sub (hW_int k) (hW_int n),
          abs_of_nonneg (sub_nonneg.mpr (integral_mono_ae (hW_int n) (hW_int k)
            (hW_mono.mono fun _ h ↦ h hnk)))]
    rw [heq]
    have htri : |(∫ ω, W k ω ∂P) - (∫ ω, W n ω ∂P)| ≤
        |(∫ ω, W k ω ∂P) - poissonUrnMean r k| +
        (|poissonUrnMean r k - poissonUrnMean r n| +
          |poissonUrnMean r n - ∫ ω, W n ω ∂P|) := by
      calc |(∫ ω, W k ω ∂P) - (∫ ω, W n ω ∂P)|
          = |((∫ ω, W k ω ∂P) - poissonUrnMean r k) +
              ((poissonUrnMean r k - poissonUrnMean r n) +
              (poissonUrnMean r n - ∫ ω, W n ω ∂P))| := by ring_nf
        _ ≤ |(∫ ω, W k ω ∂P) - poissonUrnMean r k| +
            |(poissonUrnMean r k - poissonUrnMean r n) +
              (poissonUrnMean r n - ∫ ω, W n ω ∂P)| := abs_add_le _ _
        _ ≤ _ := add_le_add le_rfl (abs_add_le _ _)
    linarith [hW_mean k, abs_sub_comm (poissonUrnMean r n) (∫ ω, W n ω ∂P) ▸ hW_mean n]
  have hshift_div := tendsto_sqrt_mul_deriv_poissonUrnMean_shift_div hr₀ hr hvar
  have hsqrt_var : Tendsto (fun n : ℕ ↦ √(poissonUrnVariance r n)) atTop atTop :=
    tendsto_sqrt_atTop.comp hvar
  have hQ_dist : TendstoInDistribution
      (fun (n : ℕ) (p : Ω × ℕ) ↦ (W n p.1 - poissonUrnMean r n) / √(poissonUrnVariance r n))
      atTop Z Q P' := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge h_pois
      (fun n ↦ (((hW_meas n).comp measurable_fst).sub_const _).div_const _ |>.aemeasurable)
      fun ε hε ↦ ?_
    have h_upper_lim : Tendsto (fun n : ℕ ↦
        (√(n : ℝ) * (∑' i, r i * Real.exp (-r i * ((n : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ)))) +
          2 * B + 4 * C) / (ε * √(poissonUrnVariance r n))) atTop (𝓝 0) := by
      rw [show (fun n : ℕ ↦ (√(n : ℝ) * (∑' i, r i * Real.exp (-r i * ((n : ℝ) -
            (n : ℝ) ^ (2 / 3 : ℝ)))) + 2 * B + 4 * C) / (ε * √(poissonUrnVariance r n))) =
          fun n : ℕ ↦ ε⁻¹ * (√(n : ℝ) * (∑' i, r i * Real.exp (-r i * ((n : ℝ) -
            (n : ℝ) ^ (2 / 3 : ℝ)))) / √(poissonUrnVariance r n)) +
            (2 * B + 4 * C) / (ε * √(poissonUrnVariance r n)) from funext fun _ ↦ by ring]
      simpa using (hshift_div.const_mul ε⁻¹).add
        (tendsto_const_nhds.div_atTop (hsqrt_var.const_mul_atTop hε))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_lim
      (.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 8, hvar.eventually (eventually_gt_atTop 0)] with n hn hvn
    have hsqrt_pos : 0 < √(poissonUrnVariance r n) := Real.sqrt_pos.mpr hvn
    have hW_prod_meas : Measurable (fun p : Ω × ℕ ↦ |W p.2 p.1 - W n p.1|) := by
      have h1 : Measurable (fun p : Ω × ℕ ↦ W p.2 p.1) := fun U hU ↦ by
        have heq : (fun p : Ω × ℕ ↦ W p.2 p.1) ⁻¹' U = ⋃ k : ℕ, (W k ⁻¹' U) ×ˢ {k} := by
          ext p; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
          exact ⟨fun h ↦ ⟨p.2, h, rfl⟩, fun ⟨_, hk, hpk⟩ ↦ hpk ▸ hk⟩
        rw [heq]
        exact MeasurableSet.iUnion fun k ↦ ((hW_meas k) hU).prod (measurableSet_singleton k)
      exact continuous_abs.measurable.comp (h1.sub ((hW_meas n).comp measurable_fst))
    have h_int_prod : Integrable (fun p : Ω × ℕ ↦ |W p.2 p.1 - W n p.1|) (Q n) := by
      rw [integrable_prod_iff' hW_prod_meas.aestronglyMeasurable]
      refine ⟨.of_forall fun k ↦ hW_diff_int k n, ?_⟩
      have hdom : Integrable (fun k : ℕ ↦ C * ((k : ℝ) + (n : ℝ))) (poissonMeasure (n : ℝ≥0)) :=
        ((TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (n : ℝ≥0) zero_le_one).congr
          (.of_forall fun k ↦ by simp)).add (integrable_const _) |>.const_mul C
      refine hdom.mono' (measurable_of_countable _).aestronglyMeasurable (.of_forall fun k ↦ ?_)
      simp only [Real.norm_eq_abs, abs_abs,
        abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
      exact (hL1_lip k n).trans (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
        rw [abs_of_nonneg (Nat.cast_nonneg k), abs_of_nonneg (Nat.cast_nonneg n)])) hC)
    have hset_eq :
        {p : Ω × ℕ | ε ≤ dist ((W n p.1 - poissonUrnMean r n) / √(poissonUrnVariance r n))
          ((W p.2 p.1 - poissonUrnMean r n) / √(poissonUrnVariance r n))} =
        {p : Ω × ℕ | ε * √(poissonUrnVariance r n) ≤ |W p.2 p.1 - W n p.1|} := by
      ext p; simp only [Set.mem_ofPred_eq, Real.dist_eq]
      rw [show (W n p.1 - poissonUrnMean r n) / √(poissonUrnVariance r n) -
          (W p.2 p.1 - poissonUrnMean r n) / √(poissonUrnVariance r n) =
          -(W p.2 p.1 - W n p.1) / √(poissonUrnVariance r n) by ring,
        abs_div, abs_neg, abs_of_pos hsqrt_pos, le_div_iff₀ hsqrt_pos]
    rw [hset_eq]
    have hmarkov_div : (Q n).real {p : Ω × ℕ | ε * √(poissonUrnVariance r n) ≤
          |W p.2 p.1 - W n p.1|} ≤
        (∫ p : Ω × ℕ, |W p.2 p.1 - W n p.1| ∂(Q n)) / (ε * √(poissonUrnVariance r n)) :=
      (le_div_iff₀ (mul_pos hε hsqrt_pos)).mpr (by
        simpa [mul_comm] using mul_meas_ge_le_integral_of_nonneg
          (.of_forall fun _ ↦ abs_nonneg _) h_int_prod (ε * √(poissonUrnVariance r n)))
    refine hmarkov_div.trans (div_le_div_of_nonneg_right ?_ (mul_pos hε hsqrt_pos).le)
    rw [integral_prod_symm _ h_int_prod]
    have hn_pos : (0 : ℝ) < n := by positivity
    have hs_ge := rpow_half_sub_two_thirds_ge hn
    let deriv_s : ℝ := ∑' i, r i * Real.exp (-r i * ((n : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ)))
    have h_inner_le : ∀ k : ℕ, ∫ ω, |W k ω - W n ω| ∂P ≤
        deriv_s * |(k : ℝ) - (n : ℝ)| + 2 * B + C * ((k : ℝ) - (n : ℝ)) ^ 4 / (n : ℝ) ^ 2 := by
      intro k
      rcases le_or_gt |(k : ℝ) - (n : ℝ)| ((n : ℝ) ^ (2 / 3 : ℝ)) with hle | hgt
      · exact ((hL1_mean k n).trans (add_le_add (abs_poissonUrnMean_sub_le_deriv hr₀ hr
          (by linarith) (by linarith [(abs_le.mp hle).1])
          (sub_le_self _ (Real.rpow_nonneg hn_pos.le _))) le_rfl)).trans
          (le_add_of_nonneg_right (by positivity))
      · have hpow3 : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (n : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hn_pos.le]
          norm_num
        have h1 : |(k : ℝ) - (n : ℝ)| ≤ ((k : ℝ) - (n : ℝ)) ^ 4 / (n : ℝ) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hn_pos)]
          calc |(k : ℝ) - (n : ℝ)| * (n : ℝ) ^ 2
              ≤ |(k : ℝ) - (n : ℝ)| * |(k : ℝ) - (n : ℝ)| ^ 3 :=
                mul_le_mul_of_nonneg_left (hpow3 ▸ pow_lt_pow_left₀ hgt
                  (Real.rpow_nonneg hn_pos.le _) (by norm_num)).le (abs_nonneg _)
            _ = ((k : ℝ) - (n : ℝ)) ^ 4 := by
                rw [← pow_succ', show 3 + 1 = 2 * 2 by rfl, pow_mul, sq_abs]; ring
        have hlip_kn := (hL1_lip k n).trans (mul_le_mul_of_nonneg_left h1 hC)
        rw [← mul_div_assoc] at hlip_kn
        have hderiv_nn : 0 ≤ deriv_s := tsum_nonneg fun i ↦ mul_nonneg (hr₀ i) (Real.exp_pos _).le
        nlinarith [abs_nonneg ((k : ℝ) - (n : ℝ))]
    have h_abs_int : Integrable (fun k : ℕ ↦ |(k : ℝ) - (n : ℝ)|) (poissonMeasure (n : ℝ≥0)) :=
      ((TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (n : ℝ≥0) zero_le_one).congr
        (.of_forall fun k ↦ by simp)).sub (integrable_const _) |>.abs
    have h_pow4_int :
        Integrable (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ)) ^ 4) (poissonMeasure (n : ℝ≥0)) := by
      simpa only [NNReal.coe_natCast] using integrable_sub_natCast_pow_four_poissonMeasure (n : ℝ≥0)
    have h_lin_int : Integrable (fun k : ℕ ↦ deriv_s * |(k : ℝ) - (n : ℝ)| + 2 * B)
        (poissonMeasure (n : ℝ≥0)) :=
      ((h_abs_int.const_mul deriv_s).add (integrable_const (2 * B))).congr (.of_forall fun _ ↦ rfl)
    have h_quad_int : Integrable (fun k : ℕ ↦ C / (n : ℝ) ^ 2 * ((k : ℝ) - (n : ℝ)) ^ 4)
        (poissonMeasure (n : ℝ≥0)) := h_pow4_int.const_mul (C / (n : ℝ) ^ 2)
    have h_inner_le' : ∀ k : ℕ, ∫ ω, |W k ω - W n ω| ∂P ≤
        deriv_s * |(k : ℝ) - (n : ℝ)| + 2 * B + C / (n : ℝ) ^ 2 * ((k : ℝ) - (n : ℝ)) ^ 4 :=
      fun k ↦ (h_inner_le k).trans_eq (by ring)
    have h_int_mono := integral_mono (h_int_prod.integral_prod_right)
      (h_lin_int.add h_quad_int) h_inner_le'
    simp only [Pi.add_apply] at h_int_mono
    rw [integral_add h_lin_int h_quad_int,
      integral_add (h_abs_int.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ,
      smul_eq_mul, one_mul] at h_int_mono
    rw [integral_const_mul (C / (n : ℝ) ^ 2) (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ)) ^ 4)] at h_int_mono
    have h_abs_le : ∫ k : ℕ, |(k : ℝ) - (n : ℝ)| ∂(poissonMeasure (n : ℝ≥0)) ≤ √(n : ℝ) := by
      simpa only [NNReal.coe_natCast] using
        integral_abs_sub_natCast_le_sqrt_poissonMeasure (n : ℝ≥0)
    have h_pow4_val : C / (n : ℝ) ^ 2 *
        ∫ k : ℕ, ((k : ℝ) - (n : ℝ)) ^ 4 ∂(poissonMeasure (n : ℝ≥0)) ≤ 4 * C := by
      rw [show (n : ℝ) = ((n : ℝ≥0) : ℝ) by rfl,
        integral_sub_natCast_pow_four_poissonMeasure (n : ℝ≥0), div_mul_eq_mul_div]
      simp only [NNReal.coe_natCast]
      rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (by omega : 0 < n)
      exact (mul_le_mul_of_nonneg_left
        (by nlinarith : 3 * (n : ℝ) ^ 2 + (n : ℝ) ≤ 4 * (n : ℝ) ^ 2) hC).trans_eq (by ring)
    have hderiv_nn : 0 ≤ deriv_s := tsum_nonneg fun i ↦ mul_nonneg (hr₀ i) (Real.exp_pos _).le
    nlinarith
  have h_mean_clt : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (W n ω - poissonUrnMean r n) / √(poissonUrnVariance r n))
      atTop Z (fun _ ↦ P) P' := by
    refine ⟨fun n ↦ (((hW_meas n).sub_const _).div_const _).aemeasurable,
      h_pois.aemeasurable_limit, ?_⟩
    have hmap_eq : ∀ n : ℕ,
        P.map (fun ω ↦ (W n ω - poissonUrnMean r n) / √(poissonUrnVariance r n)) =
        (Q n).map (fun p : Ω × ℕ ↦ (W n p.1 - poissonUrnMean r n) /
          √(poissonUrnVariance r n)) := fun n ↦ by
      rw [← (measurePreserving_fst (μ := P) (ν := poissonMeasure (n : ℝ≥0))).map_eq,
        Measure.map_map (((hW_meas n).sub_const _).div_const _) measurable_fst]; rfl
    simpa only [hmap_eq] using hQ_dist.tendsto
  refine ⟨h_mean_clt, tendstoInDistribution_of_tendsto_measure_dist_ge h_mean_clt
    (fun n ↦ (((hW_meas n).sub_const _).div_const _).aemeasurable) fun ε hε ↦
    tendsto_const_nhds.congr' ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp (tendsto_const_nhds.div_atTop hsqrt_var :
      Tendsto (fun n : ℕ ↦ B / √(poissonUrnVariance r n)) atTop (𝓝 0))) ε hε,
    hvar.eventually (eventually_gt_atTop 0)] with n hBn hvn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hB (Real.sqrt_nonneg _))] at hBn
  have hset : {ω : Ω | ε ≤ dist ((W n ω - ∫ ω', W n ω' ∂P) / √(poissonUrnVariance r n))
      ((W n ω - poissonUrnMean r n) / √(poissonUrnVariance r n))} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω ↦ not_le_of_gt hBn ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω
    rw [show (W n ω - ∫ ω', W n ω' ∂P) / √(poissonUrnVariance r n) -
        (W n ω - poissonUrnMean r n) / √(poissonUrnVariance r n) =
        -((∫ ω', W n ω' ∂P - poissonUrnMean r n) / √(poissonUrnVariance r n)) by ring,
      abs_neg, abs_div, abs_of_pos (Real.sqrt_pos.mpr hvn)] at hω
    exact hω.trans (div_le_div_of_nonneg_right (hW_mean n) (Real.sqrt_nonneg _))
  rw [hset, measureReal_empty]

end MonotoneDePoissonization

end PaperLib.ProbabilityTheory
