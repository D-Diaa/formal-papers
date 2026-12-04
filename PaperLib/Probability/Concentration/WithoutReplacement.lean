module

public import CslibFrontier.Probability.BinaryKL
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
import CslibFrontier.Probability.HoeffdingStep
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Hypergeometric.Sampling

/-!
# Concentration Inequalities for Sampling Without Replacement

This module proves three classical concentration inequalities for finite-population sampling
without replacement under standard Lean axioms:

* **Serfling's deviation inequality (1974)** for the average of a sample of size `s` drawn without
  replacement from a bounded population `x : Fin m → ℝ`;
* **Hoeffding's hypergeometric MGF dominance (1963)** and **Hypergeometric Hoeffding bound**;
* **Chvátal's relative-entropy hypergeometric Chernoff bounds (1979)** on
  `TauCeti.Probability.hypergeometricMeasure` using `Cslib.Probability.binaryKL`.

## Main definitions

* `PaperLib.Probability.Concentration.injFin`: the finset of injective maps `Fin s → Fin m`
  representing ordered samples of size `s` drawn without replacement from `Fin m`.
* `PaperLib.Probability.Concentration.hypergeometricMGF`: the moment generating function of
  `TauCeti.Probability.hypergeometricMeasure`.

## Main results

* `PaperLib.Probability.Concentration.serfling_upper_tail_le` and
  `PaperLib.Probability.Concentration.serfling_two_sided_tail_le`: Serfling's (1974) upper-tail
  and two-sided deviation bounds for sampling without replacement.
* `PaperLib.Probability.Concentration.hypergeometricMGF_le_binomial`: Hoeffding's (1963)
  exponential moment bound comparing `hypergeometricMeasure` to the binomial MGF.
* `PaperLib.Probability.Concentration.hypergeometric_upper_tail_le_exp_binaryKL` and
  `PaperLib.Probability.Concentration.hypergeometric_lower_tail_le_exp_binaryKL`: Chvátal's
  (1979) relative-entropy hypergeometric tail bounds.
* `PaperLib.Probability.Concentration.hypergeometric_two_sided_tail_le`: the two-sided
  hypergeometric Hoeffding inequality.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
  American Statistical Association **58**(301) (1963), 13–30,
  `doi:10.1080/01621459.1963.10500830`.
* R. J. Serfling, *Probability inequalities for the sum in sampling without replacement*,
  The Annals of Statistics **2**(1) (1974), 39–48, `doi:10.1214/aos/1176342611`.
* V. Chvátal, *The tail of the hypergeometric distribution*, Discrete Mathematics **25**(3)
  (1979), 285–287, `doi:10.1016/0012-365X(79)90084-0`.
-/

public section

namespace PaperLib.Probability.Concentration

open MeasureTheory Finset
open scoped BigOperators ENNReal

/-! ### Part 1: Hypergeometric MGF dominance, Chvátal's bounds, and Hoeffding's bound -/

/-- Moment generating function of the hypergeometric law `hypergeometricMeasure N K n` at `t`. -/
noncomputable def hypergeometricMGF (N K n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (TauCeti.Probability.hypergeometricWeight N K n k).toReal * Real.exp (t * (k : ℝ))

/-- The Bochner integral of `k ↦ exp (t * k)` under `hypergeometricMeasure` equals
`hypergeometricMGF`. -/
theorem integral_exp_hypergeometricMeasure {N K n : ℕ} (hK : K ≤ N) (t : ℝ) :
    ∫ k, Real.exp (t * (k : ℝ)) ∂(TauCeti.Probability.hypergeometricMeasure N K n) =
      hypergeometricMGF N K n t := by
  rw [TauCeti.Probability.integral_hypergeometricMeasure _ hK]
  rfl

private theorem hypergeometricWeight_toReal_eq {N K n k : ℕ} (hkn : k ≤ n) :
    (TauCeti.Probability.hypergeometricWeight N K n k).toReal =
      (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ) := by
  rw [TauCeti.Probability.hypergeometricWeight_of_le hkn]
  rw [ENNReal.toReal_div, ENNReal.toReal_mul]
  simp

private theorem sum_hypergeometricWeight_toReal {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) :
    ∑ k ∈ Finset.range (n + 1),
      (TauCeti.Probability.hypergeometricWeight N K n k).toReal = 1 := by
  have hsum := TauCeti.Probability.sum_hypergeometricWeight hK hn
  have hne : ∀ k ∈ Finset.range (n + 1),
      TauCeti.Probability.hypergeometricWeight N K n k ≠ ∞ := fun k _ =>
    TauCeti.Probability.hypergeometricWeight_ne_top N K n k hn
  have hto := ENNReal.toReal_sum hne
  rw [hsum, ENNReal.toReal_one] at hto
  exact hto.symm

private theorem hypergeometricWeight_toReal_nonneg (N K n k : ℕ) :
    0 ≤ (TauCeti.Probability.hypergeometricWeight N K n k).toReal :=
  ENNReal.toReal_nonneg

private theorem sum_hypergeometricWeight_mul_nat {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) :
    ∑ k ∈ Finset.range (n + 1),
      (TauCeti.Probability.hypergeometricWeight N K n k).toReal * (k : ℝ) =
        (n : ℝ) * (K : ℝ) / (N : ℝ) := by
  have h := TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure hK hn
  rw [TauCeti.Probability.integral_map_cast_hypergeometricMeasure _ hK] at h
  simpa only [smul_eq_mul] using h

private theorem choose_mul_sub_eq (a b : ℕ) :
    (a.choose b : ℝ) * ((a - b : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) * (a.choose (b + 1) : ℝ) := by
  have hnat : a.choose b * (a - b) = (b + 1) * a.choose (b + 1) := by
    have := Nat.choose_succ_right_eq a b
    linarith
  exact_mod_cast hnat

private theorem choose_mul_sub_eq_of_gt (a b : ℕ) (hba : a < b) :
    (a.choose b : ℝ) * ((a : ℝ) - (b : ℝ)) = ((b + 1 : ℕ) : ℝ) * (a.choose (b + 1) : ℝ) := by
  rw [Nat.choose_eq_zero_of_lt hba, Nat.choose_eq_zero_of_lt (by omega)]
  simp

private theorem hypergeometricMGF_succ {N K n : ℕ} (hK : K ≤ N) (hn : n < N) (t : ℝ) :
    hypergeometricMGF N K (n + 1) t =
      hypergeometricMGF N K n t +
        ((Real.exp t - 1) / ((N - n : ℕ) : ℝ)) *
          ∑ k ∈ Finset.range (n + 1),
            (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
              ((K : ℝ) - (k : ℝ)) * Real.exp (t * (k : ℝ)) := by
  have hNn_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
  have hN_choose_succ_pos : (0 : ℝ) < (N.choose (n + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.succ_le_of_lt hn)
  have hN_step : (N.choose n : ℝ) * ((N - n : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (N.choose (n + 1) : ℝ) :=
    choose_mul_sub_eq N n
  -- Shift the `exp t` sum by `k ↦ k + 1`.
  have hshift :
      ∑ k ∈ Finset.range (n + 1),
        (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
          ((K : ℝ) - (k : ℝ)) * Real.exp (t * (k : ℝ)) * Real.exp t =
      ∑ k ∈ Finset.range (n + 2),
        (if k = 0 then (0 : ℝ) else
          (TauCeti.Probability.hypergeometricWeight N K n (k - 1)).toReal *
            ((K : ℝ) - ((k - 1 : ℕ) : ℝ)) * Real.exp (t * (k : ℝ))) := by
    symm
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero]
    symm
    refine Finset.sum_congr rfl fun k _ => ?_
    have hneq : k + 1 ≠ 0 := by omega
    simp only [hneq, ↓reduceIte, Nat.add_sub_cancel]
    have hexp : Real.exp (t * (k : ℝ)) * Real.exp t = Real.exp (t * ((k + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [mul_assoc, hexp]
  have hrhs :
      hypergeometricMGF N K n t +
        ((Real.exp t - 1) / ((N - n : ℕ) : ℝ)) *
          ∑ k ∈ Finset.range (n + 1),
            (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
              ((K : ℝ) - (k : ℝ)) * Real.exp (t * (k : ℝ)) =
      ∑ k ∈ Finset.range (n + 2),
        ((if k ≤ n then (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
            (1 - ((K : ℝ) - (k : ℝ)) / ((N - n : ℕ) : ℝ)) else 0) +
          (if k = 0 then 0 else
            (TauCeti.Probability.hypergeometricWeight N K n (k - 1)).toReal *
              ((K : ℝ) - ((k - 1 : ℕ) : ℝ)) / ((N - n : ℕ) : ℝ))) *
          Real.exp (t * (k : ℝ)) := by
    have hsplit :
        ((Real.exp t - 1) / ((N - n : ℕ) : ℝ)) *
          ∑ k ∈ Finset.range (n + 1),
            (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
              ((K : ℝ) - (k : ℝ)) * Real.exp (t * (k : ℝ)) =
        (∑ k ∈ Finset.range (n + 1),
          (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
            ((K : ℝ) - (k : ℝ)) * Real.exp (t * (k : ℝ)) * Real.exp t) / ((N - n : ℕ) : ℝ) -
        (∑ k ∈ Finset.range (n + 1),
          (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
            ((K : ℝ) - (k : ℝ)) * Real.exp (t * (k : ℝ))) / ((N - n : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, sub_mul, sub_div]
      congr 1
      · congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      · congr 1
        rw [one_mul]
    rw [hsplit, hshift]
    rw [hypergeometricMGF]
    have hnot : ¬ (n + 1 ≤ n) := by omega
    have hpad1 :
        ∑ k ∈ Finset.range (n + 1),
          (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
            Real.exp (t * (k : ℝ)) =
        ∑ k ∈ Finset.range (n + 2),
          if k ≤ n then
            (TauCeti.Probability.hypergeometricWeight N K n k).toReal * Real.exp (t * (k : ℝ))
          else 0 := by
      symm
      rw [Finset.sum_range_succ]
      simp only [hnot, ↓reduceIte, add_zero]
      symm
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [hkn]
    have hpad2 :
        ∑ k ∈ Finset.range (n + 1),
          (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
            ((K : ℝ) - (k : ℝ)) * Real.exp (t * (k : ℝ)) =
        ∑ k ∈ Finset.range (n + 2),
          if k ≤ n then
            (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
              ((K : ℝ) - (k : ℝ)) * Real.exp (t * (k : ℝ))
          else 0 := by
      symm
      rw [Finset.sum_range_succ]
      simp only [hnot, ↓reduceIte, add_zero]
      symm
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [hkn]
    rw [hpad1, hpad2, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hkn : k ≤ n <;> by_cases hk0 : k = 0 <;> simp [hkn, hk0] <;> ring
  rw [hrhs, hypergeometricMGF]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn1 : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  congr 1
  rw [hypergeometricWeight_toReal_eq hkn1]
  have hterm1 :
      (if k ≤ n then
        (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
          (1 - ((K : ℝ) - (k : ℝ)) / ((N - n : ℕ) : ℝ))
      else 0) =
      (K.choose k : ℝ) * ((N - K).choose (n + 1 - k) : ℝ) *
        (((n + 1 - k : ℕ) : ℝ)) / ((N.choose n : ℝ) * ((N - n : ℕ) : ℝ)) := by
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte, hypergeometricWeight_toReal_eq hkn]
      have h1 : 1 - ((K : ℝ) - (k : ℝ)) / ((N - n : ℕ) : ℝ) =
          (((N - K : ℕ) : ℝ) - ((n - k : ℕ) : ℝ)) / ((N - n : ℕ) : ℝ) := by
        have hle1 : n ≤ N := le_of_lt hn
        have hNn_ne : (N : ℝ) - (n : ℝ) ≠ 0 := by
          rw [← Nat.cast_sub hle1]; exact hNn_pos.ne'
        rw [Nat.cast_sub hle1, Nat.cast_sub hK, Nat.cast_sub hkn]
        field_simp [hNn_ne]
        ring
      rw [h1]
      have hch : ((N - K).choose (n - k) : ℝ) * (((N - K : ℕ) : ℝ) - ((n - k : ℕ) : ℝ)) =
          (((n + 1 - k : ℕ) : ℝ)) * ((N - K).choose (n + 1 - k) : ℝ) := by
        have hsub : n + 1 - k = (n - k) + 1 := by omega
        rw [hsub]
        by_cases hle : n - k ≤ N - K
        · have hcast : (((N - K : ℕ) : ℝ) - ((n - k : ℕ) : ℝ)) =
              (((N - K) - (n - k) : ℕ) : ℝ) := (Nat.cast_sub hle).symm
          rw [hcast]
          simpa only [mul_comm] using (choose_mul_sub_eq (N - K) (n - k))
        · have hgt : N - K < n - k := Nat.lt_of_not_ge hle
          simpa only [mul_comm] using (choose_mul_sub_eq_of_gt (N - K) (n - k) hgt)
      calc
        (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ) *
            ((((N - K : ℕ) : ℝ) - ((n - k : ℕ) : ℝ)) / ((N - n : ℕ) : ℝ))
            = (K.choose k : ℝ) *
                (((N - K).choose (n - k) : ℝ) * (((N - K : ℕ) : ℝ) - ((n - k : ℕ) : ℝ))) /
                ((N.choose n : ℝ) * ((N - n : ℕ) : ℝ)) := by ring
        _ = (K.choose k : ℝ) * (((n + 1 - k : ℕ) : ℝ) * ((N - K).choose (n + 1 - k) : ℝ)) /
              ((N.choose n : ℝ) * ((N - n : ℕ) : ℝ)) := by rw [hch]
        _ = (K.choose k : ℝ) * ((N - K).choose (n + 1 - k) : ℝ) * (((n + 1 - k : ℕ) : ℝ)) /
              ((N.choose n : ℝ) * ((N - n : ℕ) : ℝ)) := by ring
    · have hk_eq : k = n + 1 := by omega
      subst hk_eq
      simp
  have hterm2 :
      (if k = 0 then (0 : ℝ) else
        (TauCeti.Probability.hypergeometricWeight N K n (k - 1)).toReal *
          ((K : ℝ) - ((k - 1 : ℕ) : ℝ)) / ((N - n : ℕ) : ℝ)) =
      (K.choose k : ℝ) * ((N - K).choose (n + 1 - k) : ℝ) * (k : ℝ) /
        ((N.choose n : ℝ) * ((N - n : ℕ) : ℝ)) := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [hk0, ↓reduceIte, hypergeometricWeight_toReal_eq (by omega : k - 1 ≤ n)]
      have hsub : n - (k - 1) = n + 1 - k := by omega
      rw [hsub]
      have hch : (K.choose (k - 1) : ℝ) * ((K : ℝ) - ((k - 1 : ℕ) : ℝ)) =
          (k : ℝ) * (K.choose k : ℝ) := by
        have hsucc : (k - 1) + 1 = k := by omega
        by_cases hle : k - 1 ≤ K
        · have hcast : ((K : ℝ) - ((k - 1 : ℕ) : ℝ)) = ((K - (k - 1) : ℕ) : ℝ) :=
            (Nat.cast_sub hle).symm
          rw [hcast]
          have := choose_mul_sub_eq K (k - 1)
          rwa [hsucc] at this
        · have hgt : K < k - 1 := Nat.lt_of_not_ge hle
          have := choose_mul_sub_eq_of_gt K (k - 1) hgt
          rwa [hsucc] at this
      calc
        (K.choose (k - 1) : ℝ) * ((N - K).choose (n + 1 - k) : ℝ) / (N.choose n : ℝ) *
            ((K : ℝ) - ((k - 1 : ℕ) : ℝ)) / ((N - n : ℕ) : ℝ)
            = ((K.choose (k - 1) : ℝ) * ((K : ℝ) - ((k - 1 : ℕ) : ℝ))) *
                ((N - K).choose (n + 1 - k) : ℝ) /
                ((N.choose n : ℝ) * ((N - n : ℕ) : ℝ)) := by ring
        _ = ((k : ℝ) * (K.choose k : ℝ)) * ((N - K).choose (n + 1 - k) : ℝ) /
              ((N.choose n : ℝ) * ((N - n : ℕ) : ℝ)) := by rw [hch]
        _ = (K.choose k : ℝ) * ((N - K).choose (n + 1 - k) : ℝ) * (k : ℝ) /
              ((N.choose n : ℝ) * ((N - n : ℕ) : ℝ)) := by ring
  rw [hterm1, hterm2, ← add_div]
  have hsum_coeff : (((n + 1 - k : ℕ) : ℝ)) + (k : ℝ) = ((n + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkn1]
    ring
  symm
  calc
    ((K.choose k : ℝ) * ((N - K).choose (n + 1 - k) : ℝ) * (((n + 1 - k : ℕ) : ℝ)) +
        (K.choose k : ℝ) * ((N - K).choose (n + 1 - k) : ℝ) * (k : ℝ)) /
        ((N.choose n : ℝ) * ((N - n : ℕ) : ℝ))
        = (K.choose k : ℝ) * ((N - K).choose (n + 1 - k) : ℝ) * (((n + 1 : ℕ) : ℝ)) /
            (((n + 1 : ℕ) : ℝ) * (N.choose (n + 1) : ℝ)) := by
          rw [hN_step, ← mul_add, hsum_coeff]
    _ = (K.choose k : ℝ) * ((N - K).choose (n + 1 - k) : ℝ) / (N.choose (n + 1) : ℝ) := by
          have hn1_ne : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
          field_simp [hn1_ne, hN_choose_succ_pos.ne']

private theorem chebyshev_sum_exp {s : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1) (t : ℝ) :
    0 ≤ (Real.exp t - 1) *
      ((∑ k ∈ s, w k * (k : ℝ) * Real.exp (t * (k : ℝ))) -
        (∑ k ∈ s, w k * (k : ℝ)) * (∑ k ∈ s, w k * Real.exp (t * (k : ℝ)))) := by
  have hpair :
      2 * ((∑ k ∈ s, w k * (k : ℝ) * Real.exp (t * (k : ℝ))) -
        (∑ k ∈ s, w k * (k : ℝ)) * (∑ k ∈ s, w k * Real.exp (t * (k : ℝ)))) =
      ∑ j ∈ s, ∑ k ∈ s, w j * w k * ((j : ℝ) - (k : ℝ)) *
        (Real.exp (t * (j : ℝ)) - Real.exp (t * (k : ℝ))) := by
    have h1 :
        ∑ j ∈ s, ∑ k ∈ s, w j * w k * ((j : ℝ) - (k : ℝ)) *
          (Real.exp (t * (j : ℝ)) - Real.exp (t * (k : ℝ))) =
        (∑ j ∈ s, w j * (j : ℝ) * Real.exp (t * (j : ℝ))) * (∑ k ∈ s, w k) -
        (∑ j ∈ s, w j * (j : ℝ)) * (∑ k ∈ s, w k * Real.exp (t * (k : ℝ))) -
        (∑ j ∈ s, w j * Real.exp (t * (j : ℝ))) * (∑ k ∈ s, w k * (k : ℝ)) +
        (∑ j ∈ s, w j) * (∑ k ∈ s, w k * (k : ℝ) * Real.exp (t * (k : ℝ))) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h1, hsum]
    ring
  have hnonneg :
      0 ≤ ∑ j ∈ s, ∑ k ∈ s,
        (Real.exp t - 1) *
          (w j * w k * ((j : ℝ) - (k : ℝ)) *
            (Real.exp (t * (j : ℝ)) - Real.exp (t * (k : ℝ)))) := by
    refine Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun k hk => ?_
    have hwjk : 0 ≤ w j * w k := mul_nonneg (hw j hj) (hw k hk)
    have hsign : 0 ≤ (Real.exp t - 1) *
        (((j : ℝ) - (k : ℝ)) * (Real.exp (t * (j : ℝ)) - Real.exp (t * (k : ℝ)))) := by
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · have he : Real.exp t - 1 ≤ 0 := by linarith [Real.exp_lt_one_iff.mpr ht]
        have hmon :
            ((j : ℝ) - (k : ℝ)) * (Real.exp (t * (j : ℝ)) - Real.exp (t * (k : ℝ))) ≤ 0 := by
          rcases le_total (j : ℝ) (k : ℝ) with hjk | hkj
          · have : Real.exp (t * (k : ℝ)) ≤ Real.exp (t * (j : ℝ)) :=
              Real.exp_le_exp.mpr (by nlinarith)
            nlinarith
          · have : Real.exp (t * (j : ℝ)) ≤ Real.exp (t * (k : ℝ)) :=
              Real.exp_le_exp.mpr (by nlinarith)
            nlinarith
        exact mul_nonneg_of_nonpos_of_nonpos he hmon
      · simp
      · have he : 0 ≤ Real.exp t - 1 := by linarith [Real.one_lt_exp_iff.mpr ht]
        have hmon :
            0 ≤ ((j : ℝ) - (k : ℝ)) * (Real.exp (t * (j : ℝ)) - Real.exp (t * (k : ℝ))) := by
          rcases le_total (j : ℝ) (k : ℝ) with hjk | hkj
          · have : Real.exp (t * (j : ℝ)) ≤ Real.exp (t * (k : ℝ)) :=
              Real.exp_le_exp.mpr (by nlinarith)
            nlinarith
          · have : Real.exp (t * (k : ℝ)) ≤ Real.exp (t * (j : ℝ)) :=
              Real.exp_le_exp.mpr (by nlinarith)
            nlinarith
        exact mul_nonneg he hmon
    calc
      0 ≤ (Real.exp t - 1) *
            (((j : ℝ) - (k : ℝ)) * (Real.exp (t * (j : ℝ)) - Real.exp (t * (k : ℝ)))) *
            (w j * w k) := mul_nonneg hsign hwjk
      _ = (Real.exp t - 1) *
            (w j * w k * ((j : ℝ) - (k : ℝ)) *
              (Real.exp (t * (j : ℝ)) - Real.exp (t * (k : ℝ)))) := by ring
  simp_rw [← Finset.mul_sum] at hnonneg
  rw [← hpair] at hnonneg
  linarith

/-- **Hoeffding's (1963) hypergeometric MGF dominance**: for all `t : ℝ`, the MGF of
`hypergeometricMeasure N K n` is bounded above by the MGF of `Binomial(n, K / N)`. -/
theorem hypergeometricMGF_le_binomial {N K n : ℕ} (hN : 0 < N) (hK : K ≤ N) (hn : n ≤ N) (t : ℝ) :
    hypergeometricMGF N K n t ≤
      (1 - (K : ℝ) / (N : ℝ) + ((K : ℝ) / (N : ℝ)) * Real.exp t) ^ n := by
  induction n with
  | zero =>
    simp [hypergeometricMGF, TauCeti.Probability.hypergeometricWeight_of_le]
  | succ n ih =>
    have hlt : n < N := Nat.lt_of_succ_le hn
    have hNn_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hcheb := chebyshev_sum_exp
      (s := Finset.range (n + 1))
      (w := fun k => (TauCeti.Probability.hypergeometricWeight N K n k).toReal)
      (fun k _ => hypergeometricWeight_toReal_nonneg N K n k)
      (sum_hypergeometricWeight_toReal hK (le_of_lt hlt)) t
    have hmean := sum_hypergeometricWeight_mul_nat hK (le_of_lt hlt)
    have hstep_sum :
        (Real.exp t - 1) *
          (∑ k ∈ Finset.range (n + 1),
            (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
              ((K : ℝ) - (k : ℝ)) * Real.exp (t * (k : ℝ))) ≤
        (Real.exp t - 1) *
          ((((N - n : ℕ) : ℝ) * (K : ℝ) / (N : ℝ)) * hypergeometricMGF N K n t) := by
      have heq1 :
          ∑ k ∈ Finset.range (n + 1),
            (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
              ((K : ℝ) - (k : ℝ)) * Real.exp (t * (k : ℝ)) =
          (K : ℝ) * hypergeometricMGF N K n t -
            ∑ k ∈ Finset.range (n + 1),
              (TauCeti.Probability.hypergeometricWeight N K n k).toReal * (k : ℝ) *
                Real.exp (t * (k : ℝ)) := by
        rw [hypergeometricMGF, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      have heq2 :
          ((N - n : ℕ) : ℝ) * (K : ℝ) / (N : ℝ) = (K : ℝ) - (n : ℝ) * (K : ℝ) / (N : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hlt)]
        field_simp [hN_pos.ne']
      rw [heq1, heq2, ← hmean]
      have hcheb' :
          (Real.exp t - 1) *
            ((∑ k ∈ Finset.range (n + 1),
              (TauCeti.Probability.hypergeometricWeight N K n k).toReal * (k : ℝ)) *
              hypergeometricMGF N K n t) ≤
          (Real.exp t - 1) *
            (∑ k ∈ Finset.range (n + 1),
              (TauCeti.Probability.hypergeometricWeight N K n k).toReal * (k : ℝ) *
                Real.exp (t * (k : ℝ))) := by
        rw [hypergeometricMGF]
        linarith
      linarith
    have hmgf_succ :
        hypergeometricMGF N K (n + 1) t ≤
          (1 - (K : ℝ) / (N : ℝ) + ((K : ℝ) / (N : ℝ)) * Real.exp t) *
            hypergeometricMGF N K n t := by
      rw [hypergeometricMGF_succ hK hlt t]
      have hdiv := div_le_div_of_nonneg_right hstep_sum hNn_pos.le
      have hlhs :
          ((Real.exp t - 1) / ((N - n : ℕ) : ℝ)) *
            (∑ k ∈ Finset.range (n + 1),
              (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
                ((K : ℝ) - (k : ℝ)) * Real.exp (t * (k : ℝ))) =
          ((Real.exp t - 1) *
            (∑ k ∈ Finset.range (n + 1),
              (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
                ((K : ℝ) - (k : ℝ)) * Real.exp (t * (k : ℝ)))) / ((N - n : ℕ) : ℝ) := by
        ring
      have hrhs :
          ((Real.exp t - 1) *
            ((((N - n : ℕ) : ℝ) * (K : ℝ) / (N : ℝ)) * hypergeometricMGF N K n t)) /
            ((N - n : ℕ) : ℝ) =
          ((K : ℝ) / (N : ℝ)) * (Real.exp t - 1) * hypergeometricMGF N K n t := by
        field_simp [hNn_pos.ne', hN_pos.ne']
      rw [hlhs]
      linarith [hdiv.trans_eq hrhs]
    have hbase_nonneg : 0 ≤ 1 - (K : ℝ) / (N : ℝ) + ((K : ℝ) / (N : ℝ)) * Real.exp t := by
      have hp1 : (K : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hK)
      have hp0 : 0 ≤ (K : ℝ) / (N : ℝ) := by positivity
      have hexp : 0 ≤ Real.exp t := (Real.exp_pos t).le
      nlinarith
    calc
      hypergeometricMGF N K (n + 1) t
          ≤ (1 - (K : ℝ) / (N : ℝ) + ((K : ℝ) / (N : ℝ)) * Real.exp t) *
              hypergeometricMGF N K n t := hmgf_succ
      _ ≤ (1 - (K : ℝ) / (N : ℝ) + ((K : ℝ) / (N : ℝ)) * Real.exp t) *
            (1 - (K : ℝ) / (N : ℝ) + ((K : ℝ) / (N : ℝ)) * Real.exp t) ^ n :=
          mul_le_mul_of_nonneg_left (ih (le_of_lt hlt)) hbase_nonneg
      _ = (1 - (K : ℝ) / (N : ℝ) + ((K : ℝ) / (N : ℝ)) * Real.exp t) ^ (n + 1) := by
          rw [pow_succ']

private theorem hypergeometric_real_set_le_sum {N K n : ℕ} (hK : K ≤ N)
    (S : Set ℕ) [DecidablePred (· ∈ S)] :
    (TauCeti.Probability.hypergeometricMeasure N K n).real S =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => k ∈ S),
        (TauCeti.Probability.hypergeometricWeight N K n k).toReal := by
  have hind := MeasureTheory.integral_indicator_one
    (μ := TauCeti.Probability.hypergeometricMeasure N K n) (s := S) MeasurableSet.of_discrete
  rw [← hind, TauCeti.Probability.integral_hypergeometricMeasure _ hK, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ S <;> simp [hk]

private theorem hypergeometric_markov_upper {N K n : ℕ} (hK : K ≤ N)
    {a t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.hypergeometricMeasure N K n).real {k | a * (n : ℝ) ≤ (k : ℝ)} ≤
      Real.exp (-t * a * (n : ℝ)) * hypergeometricMGF N K n t := by
  classical
  rw [hypergeometric_real_set_le_sum hK, hypergeometricMGF]
  have h1 :
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => a * (n : ℝ) ≤ (k : ℝ)),
        (TauCeti.Probability.hypergeometricWeight N K n k).toReal ≤
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => a * (n : ℝ) ≤ (k : ℝ)),
        (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
          Real.exp (t * ((k : ℝ) - a * (n : ℝ))) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hge : a * (n : ℝ) ≤ (k : ℝ) := (Finset.mem_filter.mp hk).2
    have hexp : 1 ≤ Real.exp (t * ((k : ℝ) - a * (n : ℝ))) :=
      Real.one_le_exp (mul_nonneg ht (by linarith))
    nlinarith [hypergeometricWeight_toReal_nonneg N K n k]
  have h2 :
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => a * (n : ℝ) ≤ (k : ℝ)),
        (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
          Real.exp (t * ((k : ℝ) - a * (n : ℝ))) ≤
      ∑ k ∈ Finset.range (n + 1),
        (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
          Real.exp (t * ((k : ℝ) - a * (n : ℝ))) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
      mul_nonneg (hypergeometricWeight_toReal_nonneg N K n k) (Real.exp_pos _).le
  have h3 :
      ∑ k ∈ Finset.range (n + 1),
        (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
          Real.exp (t * ((k : ℝ) - a * (n : ℝ))) =
      Real.exp (-t * a * (n : ℝ)) *
        ∑ k ∈ Finset.range (n + 1),
          (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
            Real.exp (t * (k : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : Real.exp (t * ((k : ℝ) - a * (n : ℝ))) =
        Real.exp (-t * a * (n : ℝ)) * Real.exp (t * (k : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  exact (h1.trans h2).trans_eq h3

private theorem hypergeometric_markov_lower {N K n : ℕ} (hK : K ≤ N)
    {a t : ℝ} (ht : t ≤ 0) :
    (TauCeti.Probability.hypergeometricMeasure N K n).real {k | (k : ℝ) ≤ a * (n : ℝ)} ≤
      Real.exp (-t * a * (n : ℝ)) * hypergeometricMGF N K n t := by
  classical
  rw [hypergeometric_real_set_le_sum hK, hypergeometricMGF]
  have h1 :
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ a * (n : ℝ)),
        (TauCeti.Probability.hypergeometricWeight N K n k).toReal ≤
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ a * (n : ℝ)),
        (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
          Real.exp (t * ((k : ℝ) - a * (n : ℝ))) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hle : (k : ℝ) ≤ a * (n : ℝ) := (Finset.mem_filter.mp hk).2
    have hexp : 1 ≤ Real.exp (t * ((k : ℝ) - a * (n : ℝ))) :=
      Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos ht (by linarith))
    nlinarith [hypergeometricWeight_toReal_nonneg N K n k]
  have h2 :
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ a * (n : ℝ)),
        (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
          Real.exp (t * ((k : ℝ) - a * (n : ℝ))) ≤
      ∑ k ∈ Finset.range (n + 1),
        (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
          Real.exp (t * ((k : ℝ) - a * (n : ℝ))) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
      mul_nonneg (hypergeometricWeight_toReal_nonneg N K n k) (Real.exp_pos _).le
  have h3 :
      ∑ k ∈ Finset.range (n + 1),
        (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
          Real.exp (t * ((k : ℝ) - a * (n : ℝ))) =
      Real.exp (-t * a * (n : ℝ)) *
        ∑ k ∈ Finset.range (n + 1),
          (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
            Real.exp (t * (k : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : Real.exp (t * ((k : ℝ) - a * (n : ℝ))) =
        Real.exp (-t * a * (n : ℝ)) * Real.exp (t * (k : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  exact (h1.trans h2).trans_eq h3

private theorem binomial_mgf_opt_eq_exp_neg_binaryKL {p a : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    let t := Real.log (a * (1 - p) / (p * (1 - a)))
    Real.exp (-t * a * (n : ℝ)) * (1 - p + p * Real.exp t) ^ n =
      Real.exp (-(n : ℝ) * Cslib.Probability.binaryKL a p) := by
  intro t
  have h1p : 0 < 1 - p := by linarith
  have h1a : 0 < 1 - a := by linarith
  have harg : 0 < a * (1 - p) / (p * (1 - a)) := by positivity
  have het : Real.exp t = a * (1 - p) / (p * (1 - a)) := Real.exp_log harg
  have hbase : 1 - p + p * Real.exp t = (1 - p) / (1 - a) := by
    rw [het]
    field_simp [hp0.ne', h1a.ne']
    ring
  have hbase_pos : 0 < (1 - p) / (1 - a) := by positivity
  rw [hbase, ← Real.exp_log hbase_pos, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  rw [Cslib.Probability.binaryKL_eq_mul_log hp0 hp1]
  have hlog_t : t = Real.log (a / p) - Real.log ((1 - a) / (1 - p)) := by
    change Real.log (a * (1 - p) / (p * (1 - a))) = _
    rw [show a * (1 - p) / (p * (1 - a)) = (a / p) / ((1 - a) / (1 - p)) by
      field_simp [hp0.ne', h1p.ne', h1a.ne']]
    exact Real.log_div (by positivity) (by positivity)
  have hlog_inv : Real.log ((1 - p) / (1 - a)) = -Real.log ((1 - a) / (1 - p)) := by
    rw [← Real.log_inv, inv_div]
  rw [hlog_t, hlog_inv]
  ring

/-- **Chvátal's (1979) upper-tail hypergeometric Chernoff bound**: for `H ~ Hypergeo(m, K, s)` with
marked fraction `p = K / m` and `0 < ε < 1 - p`,
`P[H ≥ (p + ε) s] ≤ exp (-s * D(p + ε ‖ p))`. -/
theorem hypergeometric_upper_tail_le_exp_binaryKL {m K s : ℕ}
    (hm : 0 < m) (hK : K ≤ m) (hs : s ≤ m) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 - (K : ℝ) / (m : ℝ)) :
    let p : ℝ := (K : ℝ) / (m : ℝ)
    (TauCeti.Probability.hypergeometricMeasure m K s).real {k | (p + ε) * (s : ℝ) ≤ (k : ℝ)} ≤
      Real.exp (-(s : ℝ) * Cslib.Probability.binaryKL (p + ε) p) := by
  intro p
  by_cases hK0 : K = 0
  · subst hK0
    classical
    have hp : p = 0 := by simp [p]
    rw [hp, zero_add]
    by_cases hs0 : s = 0
    · subst hs0; simp [TauCeti.Probability.hypergeometricMeasure_zero_sample]
    · have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs0
      rw [hypergeometric_real_set_le_sum (Nat.zero_le m)]
      refine le_of_eq_of_le (Finset.sum_eq_zero fun k hk => ?_) (Real.exp_pos _).le
      have hk_ge : ε * (s : ℝ) ≤ (k : ℝ) := (Finset.mem_filter.mp hk).2
      have hk_pos : 0 < k := by
        have : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (mul_pos hε0 hs_pos) hk_ge
        exact_mod_cast this
      have hw0 : TauCeti.Probability.hypergeometricWeight m 0 s k = 0 := by
        by_contra hne
        have := (TauCeti.Probability.hypergeometricWeight_ne_zero_iff m 0 s k).mp hne
        omega
      simp [hw0]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hp0 : 0 < p := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hK0) hm_pos
    have hp1 : p < 1 := by linarith
    have ha0 : 0 < p + ε := by linarith
    have ha1 : p + ε < 1 := by linarith
    set t := Real.log ((p + ε) * (1 - p) / (p * (1 - (p + ε))))
    have ht_pos : 0 ≤ t := by
      apply Real.log_nonneg
      rw [one_le_div (by positivity)]
      nlinarith
    calc
      (TauCeti.Probability.hypergeometricMeasure m K s).real
          {k | (p + ε) * (s : ℝ) ≤ (k : ℝ)}
          ≤ Real.exp (-t * (p + ε) * (s : ℝ)) * hypergeometricMGF m K s t :=
            hypergeometric_markov_upper hK ht_pos
      _ ≤ Real.exp (-t * (p + ε) * (s : ℝ)) * (1 - p + p * Real.exp t) ^ s :=
            mul_le_mul_of_nonneg_left (hypergeometricMGF_le_binomial hm hK hs t) (Real.exp_pos _).le
      _ = Real.exp (-(s : ℝ) * Cslib.Probability.binaryKL (p + ε) p) :=
            binomial_mgf_opt_eq_exp_neg_binaryKL hp0 hp1 ha0 ha1 s

/-- **Chvátal's (1979) lower-tail hypergeometric Chernoff bound**: for `H ~ Hypergeo(m, K, s)` with
marked fraction `p = K / m` and `0 < ε < p`,
`P[H ≤ (p - ε) s] ≤ exp (-s * D(p - ε ‖ p))`. -/
theorem hypergeometric_lower_tail_le_exp_binaryKL {m K s : ℕ}
    (hm : 0 < m) (hK : K ≤ m) (hs : s ≤ m) {ε : ℝ}
    (hε0 : 0 < ε) (hεp : ε < (K : ℝ) / (m : ℝ)) :
    let p : ℝ := (K : ℝ) / (m : ℝ)
    (TauCeti.Probability.hypergeometricMeasure m K s).real {k | (k : ℝ) ≤ (p - ε) * (s : ℝ)} ≤
      Real.exp (-(s : ℝ) * Cslib.Probability.binaryKL (p - ε) p) := by
  intro p
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hp0 : 0 < p := by linarith
  by_cases hKm : K = m
  · subst hKm
    classical
    have hp : p = 1 := by simp [p, hm_pos.ne']
    rw [hp]
    by_cases hs0 : s = 0
    · subst hs0; simp [TauCeti.Probability.hypergeometricMeasure_zero_sample]
    · have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs0
      rw [hypergeometric_real_set_le_sum le_rfl]
      refine le_of_eq_of_le (Finset.sum_eq_zero fun k hk => ?_) (Real.exp_pos _).le
      have hk_le : (k : ℝ) ≤ (1 - ε) * (s : ℝ) := (Finset.mem_filter.mp hk).2
      have hk_lt : k < s := by
        have : (k : ℝ) < (s : ℝ) := by nlinarith
        exact_mod_cast this
      have hw0 : TauCeti.Probability.hypergeometricWeight K K s k = 0 := by
        by_contra hne
        have := (TauCeti.Probability.hypergeometricWeight_ne_zero_iff K K s k).mp hne
        omega
      simp [hw0]
  · have hp1 : p < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast lt_of_le_of_ne hK hKm)
    have ha0 : 0 < p - ε := by linarith
    have ha1 : p - ε < 1 := by linarith
    set t := Real.log ((p - ε) * (1 - p) / (p * (1 - (p - ε))))
    have ht_nonpos : t ≤ 0 := by
      apply Real.log_nonpos (by positivity)
      rw [div_le_one (by positivity)]
      nlinarith
    calc
      (TauCeti.Probability.hypergeometricMeasure m K s).real
          {k | (k : ℝ) ≤ (p - ε) * (s : ℝ)}
          ≤ Real.exp (-t * (p - ε) * (s : ℝ)) * hypergeometricMGF m K s t :=
            hypergeometric_markov_lower hK ht_nonpos
      _ ≤ Real.exp (-t * (p - ε) * (s : ℝ)) * (1 - p + p * Real.exp t) ^ s :=
            mul_le_mul_of_nonneg_left (hypergeometricMGF_le_binomial hm hK hs t) (Real.exp_pos _).le
      _ = Real.exp (-(s : ℝ) * Cslib.Probability.binaryKL (p - ε) p) :=
            binomial_mgf_opt_eq_exp_neg_binaryKL hp0 hp1 ha0 ha1 s

private theorem bernoulli_mgf_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    1 - p + p * Real.exp t ≤ Real.exp (t * p + t ^ 2 / 8) := by
  have h1p : 0 ≤ 1 - p := by linarith
  let q : PMF Bool := PMF.ofFintype
    (fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
    (by simp [← ENNReal.ofReal_add hp0 h1p])
  let g : Bool → ℝ := fun b => if b then 1 else 0
  have hmean : ∑ b : Bool, (q b).toReal * g b = p := by
    simp [q, g, ENNReal.toReal_ofReal hp0]
  have hhoeff := Cslib.Probability.PMF.sum_mul_exp_sub_mean_le q g (a := 0) (b := 1)
    (fun b _ => by cases b <;> simp [g]) t
  rw [hmean, Fintype.sum_bool] at hhoeff
  simp only [q, g, PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal h1p, sub_zero, one_pow, mul_one] at hhoeff
  have hlhs :
      p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (t * (0 - p)) =
        (1 - p + p * Real.exp t) * Real.exp (-t * p) := by
    have h1 : Real.exp (t * (1 - p)) = Real.exp t * Real.exp (-t * p) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (t * (0 - p)) = Real.exp (-t * p) := by congr 1; ring
    rw [h1, h2]
    ring
  rw [hlhs] at hhoeff
  have hmul := mul_le_mul_of_nonneg_right hhoeff (Real.exp_pos (t * p)).le
  have hcancel : Real.exp (-t * p) * Real.exp (t * p) = 1 := by
    rw [← Real.exp_add]; simp
  calc
    1 - p + p * Real.exp t
        = (1 - p + p * Real.exp t) * (Real.exp (-t * p) * Real.exp (t * p)) := by
            rw [hcancel, mul_one]
    _ = (1 - p + p * Real.exp t) * Real.exp (-t * p) * Real.exp (t * p) := by ring
    _ ≤ Real.exp (t ^ 2 / 8) * Real.exp (t * p) := hmul
    _ = Real.exp (t * p + t ^ 2 / 8) := by rw [← Real.exp_add]; congr 1; ring

/-- **Hypergeometric Hoeffding inequality (Hoeffding 1963; Chvátal 1979)**: for
`H ~ Hypergeo(m, K, s)` with mean `s * (K / m)` and any `ε > 0`,
`P[|H - E[H]| ≥ ε * s] ≤ 2 * exp (-2 * ε² * s)`. -/
theorem hypergeometric_two_sided_tail_le {m K s : ℕ}
    (hm : 0 < m) (hK : K ≤ m) (hs : s ≤ m) {ε : ℝ} (hε : 0 < ε) :
    let p : ℝ := (K : ℝ) / (m : ℝ)
    (TauCeti.Probability.hypergeometricMeasure m K s).real {k | ε * (s : ℝ) ≤ |(k : ℝ) - s * p|} ≤
      2 * Real.exp (-2 * ε ^ 2 * (s : ℝ)) := by
  intro p
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hK)
  have hbase_nonneg : ∀ t : ℝ, 0 ≤ 1 - p + p * Real.exp t := fun t => by
    have hexp : 0 ≤ Real.exp t := (Real.exp_pos t).le
    nlinarith
  have hsub :
      {k : ℕ | ε * (s : ℝ) ≤ |(k : ℝ) - s * p|} ⊆
        {k : ℕ | (p + ε) * (s : ℝ) ≤ (k : ℝ)} ∪ {k : ℕ | (k : ℝ) ≤ (p - ε) * (s : ℝ)} := by
    intro k hk
    change ε * (s : ℝ) ≤ |(k : ℝ) - s * p| at hk
    change (p + ε) * (s : ℝ) ≤ (k : ℝ) ∨ (k : ℝ) ≤ (p - ε) * (s : ℝ)
    rcases le_abs.mp hk with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hunion :
      (TauCeti.Probability.hypergeometricMeasure m K s).real
          {k | ε * (s : ℝ) ≤ |(k : ℝ) - s * p|} ≤
        (TauCeti.Probability.hypergeometricMeasure m K s).real
          {k | (p + ε) * (s : ℝ) ≤ (k : ℝ)} +
        (TauCeti.Probability.hypergeometricMeasure m K s).real
          {k | (k : ℝ) ≤ (p - ε) * (s : ℝ)} := by
    have _inst := TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hK hs
    calc
      (TauCeti.Probability.hypergeometricMeasure m K s).real
          {k | ε * (s : ℝ) ≤ |(k : ℝ) - s * p|}
          ≤ (TauCeti.Probability.hypergeometricMeasure m K s).real
              ({k | (p + ε) * (s : ℝ) ≤ (k : ℝ)} ∪ {k | (k : ℝ) ≤ (p - ε) * (s : ℝ)}) :=
            measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
  have hupper :
      (TauCeti.Probability.hypergeometricMeasure m K s).real
        {k | (p + ε) * (s : ℝ) ≤ (k : ℝ)} ≤ Real.exp (-2 * ε ^ 2 * (s : ℝ)) := by
    set t : ℝ := 4 * ε
    have ht : 0 ≤ t := by positivity
    calc
      (TauCeti.Probability.hypergeometricMeasure m K s).real
          {k | (p + ε) * (s : ℝ) ≤ (k : ℝ)}
          ≤ Real.exp (-t * (p + ε) * (s : ℝ)) * hypergeometricMGF m K s t :=
            hypergeometric_markov_upper hK ht
      _ ≤ Real.exp (-t * (p + ε) * (s : ℝ)) * (1 - p + p * Real.exp t) ^ s :=
            mul_le_mul_of_nonneg_left (hypergeometricMGF_le_binomial hm hK hs t) (Real.exp_pos _).le
      _ ≤ Real.exp (-t * (p + ε) * (s : ℝ)) * (Real.exp (t * p + t ^ 2 / 8)) ^ s :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (hbase_nonneg t) (bernoulli_mgf_le hp0 hp1 t) s)
              (Real.exp_pos _).le
      _ = Real.exp (-2 * ε ^ 2 * (s : ℝ)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1
            simp only [t]
            ring
  have hlower :
      (TauCeti.Probability.hypergeometricMeasure m K s).real
        {k | (k : ℝ) ≤ (p - ε) * (s : ℝ)} ≤ Real.exp (-2 * ε ^ 2 * (s : ℝ)) := by
    set t : ℝ := -4 * ε
    have ht : t ≤ 0 := by linarith
    calc
      (TauCeti.Probability.hypergeometricMeasure m K s).real
          {k | (k : ℝ) ≤ (p - ε) * (s : ℝ)}
          ≤ Real.exp (-t * (p - ε) * (s : ℝ)) * hypergeometricMGF m K s t :=
            hypergeometric_markov_lower hK ht
      _ ≤ Real.exp (-t * (p - ε) * (s : ℝ)) * (1 - p + p * Real.exp t) ^ s :=
            mul_le_mul_of_nonneg_left (hypergeometricMGF_le_binomial hm hK hs t) (Real.exp_pos _).le
      _ ≤ Real.exp (-t * (p - ε) * (s : ℝ)) * (Real.exp (t * p + t ^ 2 / 8)) ^ s :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (hbase_nonneg t) (bernoulli_mgf_le hp0 hp1 t) s)
              (Real.exp_pos _).le
      _ = Real.exp (-2 * ε ^ 2 * (s : ℝ)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1
            simp only [t]
            ring
  linarith

/-! ### Part 2: Serfling's (1974) deviation inequality for sampling without replacement -/

/-- The finite set of all injective maps `Fin s → Fin m`, representing ordered samples of size `s`
drawn without replacement from a finite population of size `m`. -/
def injFin (s m : ℕ) : Finset (Fin s → Fin m) :=
  Finset.univ.filter Function.Injective

private theorem card_injFin (s m : ℕ) : (injFin s m).card = m.descFactorial s := by
  classical
  have h1 : (injFin s m).card = Fintype.card (Fin s ↪ Fin m) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun f hf => ⟨f, (Finset.mem_filter.mp hf).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun f₁ _ f₂ _ h => congrArg DFunLike.coe h)
      (fun e _ => ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩, rfl⟩)
  rw [h1, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

private theorem sum_injFin_succ {s m : ℕ} (G : (Fin (s + 1) → Fin m) → ℝ) :
    ∑ f ∈ injFin (s + 1) m, G f =
      ∑ f ∈ injFin s m,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => ∀ i : Fin s, f i ≠ j),
          G (Fin.snoc f j) := by
  classical
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun f _ => ⟨fun i => f i.castSucc, f (Fin.last s)⟩)
    (fun f hf => ?_)
    (fun f₁ _ f₂ _ h => ?_)
    (fun ⟨f, j⟩ h => ?_)
    (fun f _ => ?_)
  · have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    · intro i₁ i₂ heq
      exact Fin.castSucc_inj.mp (hinj heq)
    · intro i heq
      exact (Fin.castSucc_lt_last i).ne (hinj heq)
  · have h1 : (fun i : Fin s => f₁ i.castSucc) = (fun i : Fin s => f₂ i.castSucc) :=
      congrArg Sigma.fst h
    have h2 : f₁ (Fin.last s) = f₂ (Fin.last s) := by
      have := congrArg Sigma.snd h
      simpa using this
    funext i
    refine Fin.lastCases h2 (fun j => congrFun h1 j) i
  · have hmem := Finset.mem_sigma.mp h
    have hf : Function.Injective f := (Finset.mem_filter.mp hmem.1).2
    have hj : ∀ i : Fin s, f i ≠ j := (Finset.mem_filter.mp hmem.2).2
    refine ⟨Fin.snoc f j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro i₁ i₂ heq
      revert heq
      refine Fin.lastCases ?_ (fun a => ?_) i₁
      · refine Fin.lastCases (fun _ => rfl) (fun b h => ?_) i₂
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
        exact False.elim (hj b h.symm)
      · refine Fin.lastCases (fun h => ?_) (fun b h => ?_) i₂
        · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
          exact False.elim (hj a h)
        · simp only [Fin.snoc_castSucc] at h
          exact congrArg Fin.castSucc (hf h)
    · simp only [Sigma.mk.inj_iff, heq_eq_eq]
      refine ⟨?_, by simp⟩
      funext i
      simp
  · congr 1
    funext i
    refine Fin.lastCases (by simp) (fun j => by simp) i

private theorem card_remaining_injFin {s m : ℕ} {f : Fin s → Fin m} (hf : f ∈ injFin s m) :
    (Finset.univ.filter (fun j : Fin m => ∀ i : Fin s, f i ≠ j)).card = m - s := by
  classical
  have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
  have hcompl :
      Finset.univ.filter (fun j : Fin m => ∀ i : Fin s, f i ≠ j) =
        (Finset.univ.image f)ᶜ := by
    ext j
    simp [Finset.mem_compl, Finset.mem_image]
  rw [hcompl, Finset.card_compl, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

private theorem sum_remaining_eq {s m : ℕ} (X : Fin m → ℝ) {f : Fin s → Fin m}
    (hf : f ∈ injFin s m) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => ∀ i : Fin s, f i ≠ j), X j =
      (∑ i : Fin m, X i) - ∑ i : Fin s, X (f i) := by
  classical
  have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
  have hcompl :
      Finset.univ.filter (fun j : Fin m => ∀ i : Fin s, f i ≠ j) =
        (Finset.univ.image f)ᶜ := by
    ext j
    simp [Finset.mem_compl, Finset.mem_image]
  rw [hcompl]
  have hadd := Finset.sum_add_sum_compl (Finset.univ.image f) X
  rw [Finset.sum_image (fun a _ b _ h => hinj h)] at hadd
  linarith

private theorem serfling_variance_sum_le {s m : ℕ} (hs1 : 1 ≤ s) (hsm : s < m) :
    ∑ k ∈ Finset.range s, (((m - s : ℕ) : ℝ) / ((m - (k + 1) : ℕ) : ℝ)) ^ 2 ≤
      (s : ℝ) * ((m - s + 1 : ℕ) : ℝ) / (m : ℝ) := by
  set r := m - s
  have hr : 1 ≤ r := Nat.sub_pos_of_lt hsm
  have hm_eq : m = r + s := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  -- Reindex `k ∈ range s` as `j = m - (k + 1) ∈ Ico r m`.
  have hreindex :
      ∑ k ∈ Finset.range s, (((m - s : ℕ) : ℝ) / ((m - (k + 1) : ℕ) : ℝ)) ^ 2 =
        (r : ℝ) ^ 2 * ∑ j ∈ Finset.Ico r m, (1 / (j : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => m - (k + 1))
      (fun k hk => Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hk; omega,
        by have := Finset.mem_range.mp hk; omega⟩)
      (fun k₁ hk₁ k₂ hk₂ h => by
        have h1 := Finset.mem_range.mp hk₁
        have h2 := Finset.mem_range.mp hk₂
        omega)
      (fun j hj => ⟨m - 1 - j, Finset.mem_range.mpr (by
        have := Finset.mem_Ico.mp hj; omega),
        by have := Finset.mem_Ico.mp hj; omega⟩)
      (fun k _ => by ring)
  rw [hreindex]
  -- Split `j = r` and telescope `j ∈ Ico (r + 1) m` via `1/j² ≤ 1/(j - 1/2) - 1/(j + 1/2)`.
  have hsplit :
      ∑ j ∈ Finset.Ico r m, (1 / (j : ℝ) ^ 2) =
        1 / (r : ℝ) ^ 2 + ∑ j ∈ Finset.Ico (r + 1) m, (1 / (j : ℝ) ^ 2) :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega : r < m) (fun j => 1 / (j : ℝ) ^ 2)
  have htelescope :
      ∑ j ∈ Finset.Ico (r + 1) m, (1 / (j : ℝ) ^ 2) ≤
        1 / ((r : ℝ) + 1 / 2) - 1 / ((m : ℝ) - 1 / 2) := by
    have hstep :
        ∑ j ∈ Finset.Ico (r + 1) m, (1 / (j : ℝ) ^ 2) ≤
          ∑ j ∈ Finset.Ico (r + 1) m,
            (1 / ((j : ℝ) - 1 / 2) - 1 / ((j : ℝ) + 1 / 2)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_ge : (1 : ℝ) ≤ (j : ℝ) := by
        have := (Finset.mem_Ico.mp hj).1
        exact_mod_cast (by omega : 1 ≤ j)
      have hj1 : (0 : ℝ) < (j : ℝ) - 1 / 2 := by linarith
      have hj2 : (0 : ℝ) < (j : ℝ) + 1 / 2 := by linarith
      have hdiff : 1 / ((j : ℝ) - 1 / 2) - 1 / ((j : ℝ) + 1 / 2) =
          1 / ((j : ℝ) ^ 2 - 1 / 4) := by
        have hne : (j : ℝ) ^ 2 - 1 / 4 ≠ 0 := by nlinarith
        rw [div_sub_div _ _ hj1.ne' hj2.ne', div_eq_div_iff (mul_ne_zero hj1.ne' hj2.ne') hne]
        ring
      rw [hdiff]
      exact one_div_le_one_div_of_le (by nlinarith) (by linarith)
    have htel :
        ∑ j ∈ Finset.Ico (r + 1) m,
          (1 / ((j : ℝ) - 1 / 2) - 1 / ((j : ℝ) + 1 / 2)) =
          1 / ((r : ℝ) + 1 / 2) - 1 / ((m : ℝ) - 1 / 2) := by
      have hle : r + 1 ≤ m := by omega
      have hform : ∀ n : ℕ, r + 1 ≤ n →
          ∑ j ∈ Finset.Ico (r + 1) n,
            (1 / ((j : ℝ) - 1 / 2) - 1 / ((j : ℝ) + 1 / 2)) =
            1 / ((r : ℝ) + 1 / 2) - 1 / ((n : ℝ) - 1 / 2) := by
        intro n
        induction n with
        | zero => intro h; omega
        | succ n ih =>
          intro h
          rcases eq_or_lt_of_le h with h_eq | h_lt
          · have hn : n = r := by omega
            subst hn
            simp only [Finset.Ico_self, Finset.sum_empty, Nat.cast_add, Nat.cast_one]
            ring
          · rw [Finset.sum_Ico_succ_top (by omega : r + 1 ≤ n), ih (by omega)]
            push_cast
            ring
      exact hform m hle
    exact hstep.trans_eq htel
  have halg :
      (r : ℝ) ^ 2 * (1 / (r : ℝ) ^ 2 + (1 / ((r : ℝ) + 1 / 2) - 1 / ((m : ℝ) - 1 / 2))) ≤
        (s : ℝ) * ((m - s + 1 : ℕ) : ℝ) / (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have h1 : (r : ℝ) + 1 / 2 > 0 := by linarith
    have h2 : (m : ℝ) - 1 / 2 > 0 := by linarith
    have hcast_m : (m : ℝ) = (r : ℝ) + (s : ℝ) := by exact_mod_cast hm_eq
    have hcast_r1 : ((m - s + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by
      have : m - s + 1 = r + 1 := rfl
      exact_mod_cast this
    rw [hcast_r1]
    have hr2 : (r : ℝ) ^ 2 ≠ 0 := by positivity
    have h2r1_pos : (0 : ℝ) < 2 * (r : ℝ) + 1 := by linarith
    have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
    have hlhs_eq :
        (r : ℝ) ^ 2 * (1 / (r : ℝ) ^ 2 + (1 / ((r : ℝ) + 1 / 2) - 1 / ((m : ℝ) - 1 / 2))) =
        ((2 * (r : ℝ) + 1) * (2 * (m : ℝ) - 1) + 4 * (r : ℝ) ^ 2 * ((s : ℝ) - 1)) /
          ((2 * (r : ℝ) + 1) * (2 * (m : ℝ) - 1)) := by
      have h1_two : 1 / ((r : ℝ) + 1 / 2) = 2 / (2 * (r : ℝ) + 1) := by
        rw [div_eq_div_iff h1.ne' h2r1_pos.ne']; ring
      have h2_two : 1 / ((m : ℝ) - 1 / 2) = 2 / (2 * (m : ℝ) - 1) := by
        rw [div_eq_div_iff h2.ne' h2m1_pos.ne']; ring
      have hsub_frac :
          2 / (2 * (r : ℝ) + 1) - 2 / (2 * (m : ℝ) - 1) =
            4 * ((s : ℝ) - 1) / ((2 * (r : ℝ) + 1) * (2 * (m : ℝ) - 1)) := by
        rw [div_sub_div _ _ h2r1_pos.ne' h2m1_pos.ne', hcast_m]
        congr 1
        ring
      rw [h1_two, h2_two, hsub_frac, mul_add, mul_one_div_cancel hr2, ← mul_div_assoc]
      rw [one_add_div (mul_ne_zero h2r1_pos.ne' h2m1_pos.ne')]
      congr 1
      ring
    rw [hlhs_eq, div_le_div_iff₀ (mul_pos h2r1_pos h2m1_pos) hm_pos]
    have hpoly :
        (s : ℝ) * ((r : ℝ) + 1) * ((2 * (r : ℝ) + 1) * (2 * (m : ℝ) - 1)) -
          ((2 * (r : ℝ) + 1) * (2 * (m : ℝ) - 1) + 4 * (r : ℝ) ^ 2 * ((s : ℝ) - 1)) * (m : ℝ) =
        (r : ℝ) * ((s : ℝ) - 1) * (2 * (s : ℝ) - 1) := by
      rw [hcast_m]
      ring
    have hnum_nonneg : 0 ≤ (r : ℝ) * ((s : ℝ) - 1) * (2 * (s : ℝ) - 1) := by
      have hs1' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      have hs_sub : 0 ≤ (s : ℝ) - 1 := by linarith
      have hs2 : 0 ≤ 2 * (s : ℝ) - 1 := by linarith
      positivity
    linarith
  calc
    (r : ℝ) ^ 2 * ∑ j ∈ Finset.Ico r m, (1 / (j : ℝ) ^ 2)
        = (r : ℝ) ^ 2 * (1 / (r : ℝ) ^ 2 + ∑ j ∈ Finset.Ico (r + 1) m, (1 / (j : ℝ) ^ 2)) := by
          rw [hsplit]
    _ ≤ (r : ℝ) ^ 2 * (1 / (r : ℝ) ^ 2 + (1 / ((r : ℝ) + 1 / 2) - 1 / ((m : ℝ) - 1 / 2))) := by
          gcongr
    _ ≤ (s : ℝ) * ((m - s + 1 : ℕ) : ℝ) / (m : ℝ) := halg

private theorem serfling_mgf_step {m s : ℕ} (hsm : s < m) {a b : ℝ}
    (X : Fin m → ℝ) (hX : ∀ i, X i ∈ Set.Icc a b) (t : ℝ) :
    ∀ k : ℕ, k ≤ s →
      (1 / (m.descFactorial k : ℝ)) *
        ∑ f ∈ injFin k m,
          Real.exp (t * (((m - s : ℕ) : ℝ) / ((m - k : ℕ) : ℝ)) *
            ((∑ i : Fin k, X (f i)) - (k : ℝ) * ((∑ i : Fin m, X i) / (m : ℝ)))) ≤
      Real.exp (t ^ 2 * (b - a) ^ 2 / 8 *
        ∑ j ∈ Finset.range k, (((m - s : ℕ) : ℝ) / ((m - (j + 1) : ℕ) : ℝ)) ^ 2) := by
  classical
  set μ : ℝ := (∑ i : Fin m, X i) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.descFactorial_zero, Nat.cast_one, div_one, Finset.univ_eq_empty,
      Finset.sum_empty, Nat.cast_zero, zero_mul, sub_self, mul_zero, Real.exp_zero,
      Finset.range_zero, Finset.sum_empty]
    have hcard : (injFin 0 m).card = 1 := by simp [card_injFin]
    rw [Finset.sum_const, hcard, one_smul]
    norm_num
  | succ k ih =>
    intro hks
    have hkm : k < m := by omega
    have hmk_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkm
    have hmk1_pos : (0 : ℝ) < ((m - (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (by omega : k + 1 < m)
    have hdesc_pos : (0 : ℝ) < (m.descFactorial k : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (le_of_lt hkm)
    have hdesc_succ : (m.descFactorial (k + 1) : ℝ) =
        (m.descFactorial k : ℝ) * ((m - k : ℕ) : ℝ) := by
      rw [mul_comm]
      exact_mod_cast Nat.descFactorial_succ m k
    rw [sum_injFin_succ, hdesc_succ]
    -- Bound the inner average via Hoeffding's lemma (`sum_mul_exp_sub_mean_le`).
    have hinner :
        ∀ f ∈ injFin k m,
          (1 / ((m - k : ℕ) : ℝ)) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => ∀ i : Fin k, f i ≠ j),
              Real.exp (t * (((m - s : ℕ) : ℝ) / ((m - (k + 1) : ℕ) : ℝ)) *
                ((∑ i : Fin (k + 1), X (Fin.snoc (α := fun _ => Fin m) f j i)) -
                  (k + 1 : ℕ) * μ)) ≤
          Real.exp (t * (((m - s : ℕ) : ℝ) / ((m - k : ℕ) : ℝ)) *
              ((∑ i : Fin k, X (f i)) - (k : ℝ) * μ)) *
            Real.exp ((t * (((m - s : ℕ) : ℝ) / ((m - (k + 1) : ℕ) : ℝ))) ^ 2 *
              (b - a) ^ 2 / 8) := by
      intro f hf
      set rem := Finset.univ.filter (fun j : Fin m => ∀ i : Fin k, f i ≠ j)
      have hrem_card : rem.card = m - k := card_remaining_injFin hf
      have hrem_ne : rem.Nonempty := Finset.card_pos.mp (by rw [hrem_card]; omega)
      set q : PMF (Fin m) := PMF.ofFintype
        (fun j : Fin m => if j ∈ rem then ((m - k : ℕ) : ℝ≥0∞)⁻¹ else 0)
        (by
          rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun j : Fin m => j ∈ rem) = rem := by
            ext j; simp
          rw [hfilt, Finset.sum_const, hrem_card, nsmul_eq_mul,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)])
      set c : ℝ := t * (((m - s : ℕ) : ℝ) / ((m - (k + 1) : ℕ) : ℝ))
      set μ_rem : ℝ := ((∑ i : Fin m, X i) - ∑ i : Fin k, X (f i)) / ((m - k : ℕ) : ℝ)
      have hq_mean : ∑ j : Fin m, (q j).toReal * X j = μ_rem := by
        have hsum_q :
            ∑ j : Fin m, (q j).toReal * X j =
              (∑ j ∈ rem, X j) / ((m - k : ℕ) : ℝ) := by
          simp only [q, PMF.ofFintype_apply]
          rw [Finset.sum_div]
          have h1 : ∀ j : Fin m,
              (if j ∈ rem then ((m - k : ℕ) : ℝ≥0∞)⁻¹ else 0).toReal * X j =
                if j ∈ rem then X j / ((m - k : ℕ) : ℝ) else 0 := fun j => by
            by_cases hj : j ∈ rem
            · simp only [hj, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]
              ring
            · simp [hj]
          simp_rw [h1, ← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun j : Fin m => j ∈ rem) = rem := by ext j; simp
          rw [hfilt]
        rw [hsum_q, sum_remaining_eq X hf]
      have hhoeff := Cslib.Probability.PMF.sum_mul_exp_sub_mean_le q X
        (fun j _ => hX j) c
      rw [hq_mean] at hhoeff
      have hq_lhs :
          ∑ j : Fin m, (q j).toReal * Real.exp (c * (X j - μ_rem)) =
            (1 / ((m - k : ℕ) : ℝ)) * ∑ j ∈ rem, Real.exp (c * (X j - μ_rem)) := by
        simp only [q, PMF.ofFintype_apply]
        rw [Finset.mul_sum]
        have h1 : ∀ j : Fin m,
            (if j ∈ rem then ((m - k : ℕ) : ℝ≥0∞)⁻¹ else 0).toReal *
                Real.exp (c * (X j - μ_rem)) =
              if j ∈ rem then (1 / ((m - k : ℕ) : ℝ)) * Real.exp (c * (X j - μ_rem)) else 0 :=
          fun j => by
            by_cases hj : j ∈ rem
            · simp only [hj, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]
              ring
            · simp [hj]
        simp_rw [h1, ← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun j : Fin m => j ∈ rem) = rem := by ext j; simp
        rw [hfilt]
      rw [hq_lhs] at hhoeff
      have hexp_eq :
          ∀ j ∈ rem,
            Real.exp (c * ((∑ i : Fin (k + 1), X (Fin.snoc (α := fun _ => Fin m) f j i)) -
                (k + 1 : ℕ) * μ)) =
              Real.exp (t * (((m - s : ℕ) : ℝ) / ((m - k : ℕ) : ℝ)) *
                  ((∑ i : Fin k, X (f i)) - (k : ℝ) * μ)) *
                Real.exp (c * (X j - μ_rem)) := by
        intro j _
        rw [← Real.exp_add]
        congr 1
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, μ, μ_rem, c]
        have hcast1 : ((m - (k + 1) : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : k + 1 ≤ m), Nat.cast_sub (le_of_lt hkm)]
          push_cast; ring
        have hcast2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast2]
        have hkey :
            (((m - s : ℕ) : ℝ) / ((m - (k + 1) : ℕ) : ℝ)) *
              ((∑ i : Fin k, X (f i)) + X j - ((k : ℝ) + 1) * ((∑ i : Fin m, X i) / (m : ℝ))) =
            (((m - s : ℕ) : ℝ) / ((m - k : ℕ) : ℝ)) *
              ((∑ i : Fin k, X (f i)) - (k : ℝ) * ((∑ i : Fin m, X i) / (m : ℝ))) +
            (((m - s : ℕ) : ℝ) / ((m - (k + 1) : ℕ) : ℝ)) *
              (X j - ((∑ i : Fin m, X i) - ∑ i : Fin k, X (f i)) / ((m - k : ℕ) : ℝ)) := by
          field_simp [hm_pos.ne', hmk_pos.ne', hmk1_pos.ne']
          have hmk_nat : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hkm)
          have hmk1_nat : ((m - (k + 1) : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) - 1 := by
            rw [hcast1, hmk_nat]
          rw [hmk_nat, hmk1_nat]
          ring
        calc
          t * (((m - s : ℕ) : ℝ) / ((m - (k + 1) : ℕ) : ℝ)) *
              ((∑ i : Fin k, X (f i)) + X j - ((k : ℝ) + 1) * ((∑ i : Fin m, X i) / (m : ℝ)))
              = t * ((((m - s : ℕ) : ℝ) / ((m - (k + 1) : ℕ) : ℝ)) *
                  ((∑ i : Fin k, X (f i)) + X j -
                    ((k : ℝ) + 1) * ((∑ i : Fin m, X i) / (m : ℝ)))) := by ring
          _ = t * ((((m - s : ℕ) : ℝ) / ((m - k : ℕ) : ℝ)) *
                  ((∑ i : Fin k, X (f i)) - (k : ℝ) * ((∑ i : Fin m, X i) / (m : ℝ))) +
                (((m - s : ℕ) : ℝ) / ((m - (k + 1) : ℕ) : ℝ)) *
                  (X j - ((∑ i : Fin m, X i) - ∑ i : Fin k, X (f i)) / ((m - k : ℕ) : ℝ))) := by
                rw [hkey]
          _ = _ := by ring
      calc
        (1 / ((m - k : ℕ) : ℝ)) * ∑ j ∈ rem,
            Real.exp (c * ((∑ i : Fin (k + 1), X (Fin.snoc (α := fun _ => Fin m) f j i)) -
              (k + 1 : ℕ) * μ))
            = Real.exp (t * (((m - s : ℕ) : ℝ) / ((m - k : ℕ) : ℝ)) *
                ((∑ i : Fin k, X (f i)) - (k : ℝ) * μ)) *
              ((1 / ((m - k : ℕ) : ℝ)) * ∑ j ∈ rem, Real.exp (c * (X j - μ_rem))) := by
              rw [Finset.sum_congr rfl hexp_eq, ← Finset.mul_sum]; ring
        _ ≤ Real.exp (t * (((m - s : ℕ) : ℝ) / ((m - k : ℕ) : ℝ)) *
              ((∑ i : Fin k, X (f i)) - (k : ℝ) * μ)) *
            Real.exp (c ^ 2 * (b - a) ^ 2 / 8) :=
            mul_le_mul_of_nonneg_left hhoeff (Real.exp_pos _).le
    have hfactor :
        1 / ((m.descFactorial k : ℝ) * ((m - k : ℕ) : ℝ)) *
          ∑ f ∈ injFin k m,
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => ∀ i : Fin k, f i ≠ j),
              Real.exp (t * (((m - s : ℕ) : ℝ) / ((m - (k + 1) : ℕ) : ℝ)) *
                ((∑ i : Fin (k + 1), X (Fin.snoc (α := fun _ => Fin m) f j i)) -
                  (k + 1 : ℕ) * μ)) ≤
        Real.exp ((t * (((m - s : ℕ) : ℝ) / ((m - (k + 1) : ℕ) : ℝ))) ^ 2 * (b - a) ^ 2 / 8) *
          ((1 / (m.descFactorial k : ℝ)) *
            ∑ f ∈ injFin k m,
              Real.exp (t * (((m - s : ℕ) : ℝ) / ((m - k : ℕ) : ℝ)) *
                ((∑ i : Fin k, X (f i)) - (k : ℝ) * μ))) := by
      have hrew :
          1 / ((m.descFactorial k : ℝ) * ((m - k : ℕ) : ℝ)) *
            ∑ f ∈ injFin k m,
              ∑ j ∈ Finset.univ.filter (fun j : Fin m => ∀ i : Fin k, f i ≠ j),
                Real.exp (t * (((m - s : ℕ) : ℝ) / ((m - (k + 1) : ℕ) : ℝ)) *
                  ((∑ i : Fin (k + 1), X (Fin.snoc (α := fun _ => Fin m) f j i)) -
                    (k + 1 : ℕ) * μ)) =
          (1 / (m.descFactorial k : ℝ)) *
            ∑ f ∈ injFin k m,
              (1 / ((m - k : ℕ) : ℝ)) *
                ∑ j ∈ Finset.univ.filter (fun j : Fin m => ∀ i : Fin k, f i ≠ j),
                  Real.exp (t * (((m - s : ℕ) : ℝ) / ((m - (k + 1) : ℕ) : ℝ)) *
                    ((∑ i : Fin (k + 1), X (Fin.snoc (α := fun _ => Fin m) f j i)) -
                      (k + 1 : ℕ) * μ)) := by
        rw [← Finset.mul_sum]; ring
      rw [hrew]
      have hsum_le :
          ∑ f ∈ injFin k m,
            (1 / ((m - k : ℕ) : ℝ)) *
              ∑ j ∈ Finset.univ.filter (fun j : Fin m => ∀ i : Fin k, f i ≠ j),
                Real.exp (t * (((m - s : ℕ) : ℝ) / ((m - (k + 1) : ℕ) : ℝ)) *
                  ((∑ i : Fin (k + 1), X (Fin.snoc (α := fun _ => Fin m) f j i)) -
                    (k + 1 : ℕ) * μ)) ≤
          ∑ f ∈ injFin k m,
            Real.exp (t * (((m - s : ℕ) : ℝ) / ((m - k : ℕ) : ℝ)) *
                ((∑ i : Fin k, X (f i)) - (k : ℝ) * μ)) *
              Real.exp ((t * (((m - s : ℕ) : ℝ) / ((m - (k + 1) : ℕ) : ℝ))) ^ 2 *
                (b - a) ^ 2 / 8) :=
        Finset.sum_le_sum hinner
      rw [← Finset.sum_mul] at hsum_le
      calc
        (1 / (m.descFactorial k : ℝ)) * _ ≤
            (1 / (m.descFactorial k : ℝ)) * _ :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = _ := by ring
    calc
      1 / ((m.descFactorial k : ℝ) * ((m - k : ℕ) : ℝ)) * _ ≤
          Real.exp ((t * (((m - s : ℕ) : ℝ) / ((m - (k + 1) : ℕ) : ℝ))) ^ 2 * (b - a) ^ 2 / 8) *
            ((1 / (m.descFactorial k : ℝ)) *
              ∑ f ∈ injFin k m,
                Real.exp (t * (((m - s : ℕ) : ℝ) / ((m - k : ℕ) : ℝ)) *
                  ((∑ i : Fin k, X (f i)) - (k : ℝ) * μ))) := hfactor
      _ ≤ Real.exp ((t * (((m - s : ℕ) : ℝ) / ((m - (k + 1) : ℕ) : ℝ))) ^ 2 * (b - a) ^ 2 / 8) *
            Real.exp (t ^ 2 * (b - a) ^ 2 / 8 *
              ∑ j ∈ Finset.range k, (((m - s : ℕ) : ℝ) / ((m - (j + 1) : ℕ) : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 * (b - a) ^ 2 / 8 *
            ∑ j ∈ Finset.range (k + 1), (((m - s : ℕ) : ℝ) / ((m - (j + 1) : ℕ) : ℝ)) ^ 2) := by
          rw [← Real.exp_add, Finset.sum_range_succ]
          congr 1
          ring

/-- **Serfling's (1974) MGF bound** for sampling `s` elements without replacement from a finite
population `X : Fin m → ℝ` bounded in `[a, b]`:
`E[exp (t * (S_s - s * μ))] ≤ exp (t² * (b - a)² * s * (m - s + 1) / (8 * m))`. -/
theorem serfling_mgf_le {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m) {a b : ℝ}
    (X : Fin m → ℝ) (hX : ∀ i, X i ∈ Set.Icc a b) (t : ℝ) :
    (1 / (m.descFactorial s : ℝ)) *
      ∑ f ∈ injFin s m,
        Real.exp (t * ((∑ i : Fin s, X (f i)) - (s : ℝ) * ((∑ i : Fin m, X i) / (m : ℝ)))) ≤
      Real.exp (t ^ 2 * (b - a) ^ 2 / 8 * ((s : ℝ) * ((m - s + 1 : ℕ) : ℝ) / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rcases eq_or_lt_of_le hsm with rfl | hlt
  · have hsum_eq : ∀ f ∈ injFin s s,
        (∑ i : Fin s, X (f i)) - (s : ℝ) * ((∑ i : Fin s, X i) / (s : ℝ)) = 0 := by
      intro f hf
      have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
      have hbij : Function.Bijective f := (Finite.injective_iff_bijective).mp hinj
      have heq : ∑ i : Fin s, X (f i) = ∑ i : Fin s, X i :=
        Fintype.sum_bijective f hbij _ _ (fun _ => rfl)
      rw [heq]
      field_simp [hm_pos.ne']
      ring
    have hlhs :
        (1 / (s.descFactorial s : ℝ)) *
          ∑ f ∈ injFin s s,
            Real.exp (t * ((∑ i : Fin s, X (f i)) -
              (s : ℝ) * ((∑ i : Fin s, X i) / (s : ℝ)))) = 1 := by
      have hcard : (injFin s s).card = s.descFactorial s := card_injFin s s
      have hpos : (0 : ℝ) < (s.descFactorial s : ℝ) := by
        exact_mod_cast Nat.descFactorial_pos.mpr le_rfl
      rw [Finset.sum_congr rfl fun f hf => by rw [hsum_eq f hf, mul_zero, Real.exp_zero],
        Finset.sum_const, hcard, nsmul_eq_mul, mul_one, one_div_mul_cancel hpos.ne']
    rw [hlhs]
    exact Real.one_le_exp (by positivity)
  · have hstep := serfling_mgf_step hlt X hX t s le_rfl
    have hcoeff : (((m - s : ℕ) : ℝ) / ((m - s : ℕ) : ℝ)) = 1 :=
      div_self (by exact_mod_cast (Nat.sub_pos_of_lt hlt).ne')
    simp only [hcoeff, mul_one] at hstep
    have hvar := serfling_variance_sum_le hs1 hlt
    have hba_nonneg : 0 ≤ t ^ 2 * (b - a) ^ 2 / 8 := by positivity
    exact hstep.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvar hba_nonneg))

/-- **Serfling's (1974) upper-tail deviation inequality** for sampling without replacement:
for `X : Fin m → ℝ` in `[0, 1]`, `1 ≤ s ≤ m`, and `ε > 0`, the fraction of `s`-element ordered
samples whose average `X̄` exceeds `μ + ε` is at most `exp (-2 * ε² * s * m / (m - s + 1))`. -/
theorem serfling_upper_tail_le {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m)
    (X : Fin m → ℝ) (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ((injFin s m).filter (fun f =>
        ε ≤ (∑ i : Fin s, X (f i)) / (s : ℝ) - (∑ i : Fin m, X i) / (m : ℝ))).card /
      (m.descFactorial s : ℝ) ≤
      Real.exp (-2 * ε ^ 2 * (s : ℝ) * (m : ℝ) / ((m - s + 1 : ℕ) : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have hms1_pos : (0 : ℝ) < ((m - s + 1 : ℕ) : ℝ) := by positivity
  have hdesc_pos : (0 : ℝ) < (m.descFactorial s : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hsm
  set μ : ℝ := (∑ i : Fin m, X i) / (m : ℝ)
  set t : ℝ := 4 * ε * (m : ℝ) / ((m - s + 1 : ℕ) : ℝ)
  have ht_nonneg : 0 ≤ t := by positivity
  have hmarkov :
      ((injFin s m).filter (fun f => ε ≤ (∑ i : Fin s, X (f i)) / (s : ℝ) - μ)).card /
        (m.descFactorial s : ℝ) ≤
      Real.exp (-t * ε * (s : ℝ)) *
        ((1 / (m.descFactorial s : ℝ)) *
          ∑ f ∈ injFin s m, Real.exp (t * ((∑ i : Fin s, X (f i)) - (s : ℝ) * μ))) := by
    have h1 :
        (((injFin s m).filter (fun f => ε ≤ (∑ i : Fin s, X (f i)) / (s : ℝ) - μ)).card : ℝ) ≤
        ∑ f ∈ (injFin s m).filter (fun f => ε ≤ (∑ i : Fin s, X (f i)) / (s : ℝ) - μ),
          Real.exp (t * (((∑ i : Fin s, X (f i)) - (s : ℝ) * μ) - ε * (s : ℝ))) := by
      calc
        (((injFin s m).filter (fun f => ε ≤ (∑ i : Fin s, X (f i)) / (s : ℝ) - μ)).card : ℝ)
            = ∑ _f ∈ (injFin s m).filter (fun f => ε ≤ (∑ i : Fin s, X (f i)) / (s : ℝ) - μ),
                (1 : ℝ) := by simp
        _ ≤ _ := by
          refine Finset.sum_le_sum fun f hf => ?_
          have hge : ε ≤ (∑ i : Fin s, X (f i)) / (s : ℝ) - μ := (Finset.mem_filter.mp hf).2
          have hge' : ε * (s : ℝ) ≤ (∑ i : Fin s, X (f i)) - (s : ℝ) * μ := by
            have := mul_le_mul_of_nonneg_right hge hs_pos.le
            rw [sub_mul, div_mul_cancel₀ _ hs_pos.ne'] at this
            linarith
          exact Real.one_le_exp (mul_nonneg ht_nonneg (by linarith))
    have h2 :
        ∑ f ∈ (injFin s m).filter (fun f => ε ≤ (∑ i : Fin s, X (f i)) / (s : ℝ) - μ),
          Real.exp (t * (((∑ i : Fin s, X (f i)) - (s : ℝ) * μ) - ε * (s : ℝ))) ≤
        ∑ f ∈ injFin s m,
          Real.exp (t * (((∑ i : Fin s, X (f i)) - (s : ℝ) * μ) - ε * (s : ℝ))) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        (Real.exp_pos _).le
    have h3 :
        ∑ f ∈ injFin s m,
          Real.exp (t * (((∑ i : Fin s, X (f i)) - (s : ℝ) * μ) - ε * (s : ℝ))) =
        Real.exp (-t * ε * (s : ℝ)) *
          ∑ f ∈ injFin s m, Real.exp (t * ((∑ i : Fin s, X (f i)) - (s : ℝ) * μ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Real.exp_add]; congr 1; ring
    have h13 := (h1.trans h2).trans_eq h3
    have hdiv := div_le_div_of_nonneg_right h13 hdesc_pos.le
    calc
      ((injFin s m).filter (fun f => ε ≤ (∑ i : Fin s, X (f i)) / (s : ℝ) - μ)).card /
          (m.descFactorial s : ℝ)
          ≤ (Real.exp (-t * ε * (s : ℝ)) *
              ∑ f ∈ injFin s m, Real.exp (t * ((∑ i : Fin s, X (f i)) - (s : ℝ) * μ))) /
              (m.descFactorial s : ℝ) := hdiv
      _ = Real.exp (-t * ε * (s : ℝ)) *
            ((1 / (m.descFactorial s : ℝ)) *
              ∑ f ∈ injFin s m, Real.exp (t * ((∑ i : Fin s, X (f i)) - (s : ℝ) * μ))) := by
            ring
  calc
    ((injFin s m).filter (fun f => ε ≤ (∑ i : Fin s, X (f i)) / (s : ℝ) - μ)).card /
        (m.descFactorial s : ℝ)
        ≤ Real.exp (-t * ε * (s : ℝ)) *
            Real.exp (t ^ 2 * ((1 : ℝ) - 0) ^ 2 / 8 *
              ((s : ℝ) * ((m - s + 1 : ℕ) : ℝ) / (m : ℝ))) :=
          hmarkov.trans (mul_le_mul_of_nonneg_left
            (serfling_mgf_le hs1 hsm X hX t) (Real.exp_pos _).le)
    _ = Real.exp (-2 * ε ^ 2 * (s : ℝ) * (m : ℝ) / ((m - s + 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          simp only [t]
          field_simp [hm_pos.ne', hms1_pos.ne']
          ring

/-- **Serfling's (1974) two-sided deviation inequality** for sampling without replacement:
for `X : Fin m → ℝ` in `[0, 1]`, `1 ≤ s ≤ m`, and `ε ≥ 0`,
`P[|X̄ - E[X̄]| ≥ ε] ≤ 2 * exp (-2 * ε² * s * m / (m - s + 1))`. -/
theorem serfling_two_sided_tail_le {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m)
    (X : Fin m → ℝ) (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ((injFin s m).filter (fun f =>
        ε ≤ |(∑ i : Fin s, X (f i)) / (s : ℝ) - (∑ i : Fin m, X i) / (m : ℝ)|)).card /
      (m.descFactorial s : ℝ) ≤
      2 * Real.exp (-2 * ε ^ 2 * (s : ℝ) * (m : ℝ) / ((m - s + 1 : ℕ) : ℝ)) := by
  set μ : ℝ := (∑ i : Fin m, X i) / (m : ℝ)
  have hY : ∀ i : Fin m, 1 - X i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨by linarith [(hX i).2], by linarith [(hX i).1]⟩
  have hY_avg : ∀ f : Fin s → Fin m,
      (∑ i : Fin s, (1 - X (f i))) / (s : ℝ) - (∑ i : Fin m, (1 - X i)) / (m : ℝ) =
        -((∑ i : Fin s, X (f i)) / (s : ℝ) - μ) := by
    intro f
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < m).ne'
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, μ]
    field_simp [hs_ne, hm_ne]
    ring
  have hsub :
      (injFin s m).filter (fun f => ε ≤ |(∑ i : Fin s, X (f i)) / (s : ℝ) - μ|) ⊆
        (injFin s m).filter (fun f => ε ≤ (∑ i : Fin s, X (f i)) / (s : ℝ) - μ) ∪
        (injFin s m).filter (fun f =>
          ε ≤ (∑ i : Fin s, (1 - X (f i))) / (s : ℝ) - (∑ i : Fin m, (1 - X i)) / (m : ℝ)) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_union] at hf ⊢
    rw [hY_avg f]
    rcases le_abs.mp hf.2 with h1 | h2
    · left; exact ⟨hf.1, h1⟩
    · right; exact ⟨hf.1, h2⟩
  have hcard_le :
      (((injFin s m).filter (fun f => ε ≤ |(∑ i : Fin s, X (f i)) / (s : ℝ) - μ|)).card : ℝ) ≤
        (((injFin s m).filter (fun f => ε ≤ (∑ i : Fin s, X (f i)) / (s : ℝ) - μ)).card : ℝ) +
        (((injFin s m).filter (fun f =>
          ε ≤ (∑ i : Fin s, (1 - X (f i))) / (s : ℝ) -
            (∑ i : Fin m, (1 - X i)) / (m : ℝ))).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hdesc_pos : (0 : ℝ) < (m.descFactorial s : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hsm
  have hdiv := div_le_div_of_nonneg_right hcard_le hdesc_pos.le
  rw [add_div] at hdiv
  have h1 := serfling_upper_tail_le hs1 hsm X hX hε
  have h2 := serfling_upper_tail_le hs1 hsm (fun i => 1 - X i) hY hε
  linarith

private theorem hypergeometric_hoeffding_sanity :
    (TauCeti.Probability.hypergeometricMeasure 4 2 2).real
      {k | (0.5 : ℝ) * 2 ≤ |(k : ℝ) - 2 * ((2 : ℝ) / 4)|} ≤
        2 * Real.exp (-2 * (0.5 : ℝ) ^ 2 * 2) :=
  hypergeometric_two_sided_tail_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end PaperLib.Probability.Concentration
