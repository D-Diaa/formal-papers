module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Centered Finite-Difference Operators and Taylor Remainder Bounds

This module develops centered second-order finite-difference quotients on `ℝ`, exact convergent
power-series expansions of centered advection-diffusion combinations on balls of analyticity, and
quantitative compact-interval Taylor remainder bounds:

1. **Centered second finite-difference operator (`centeredSecondDiff`)**: definition and
   `@[simp, grind =]` algebraic, shift, and polynomial evaluation API (complementing
   `NumericalAnalysis.centeredFirstDiff` in `OneSidedDifference`).
2. **Analytic power-series expansion**: `hasSum_centeredAdvDiff_of_hasFPowerSeriesOnBall` and
   `tsum_centeredAdvDiff_of_hasFPowerSeriesOnBall`, expanding
   `ε⁻¹ * (a * ((f (s + ε) - f (s - ε)) / 2) + b * (f (s + ε) - 2 * f s + f (s - ε)))`
   into odd-order advective and even-order diffusive Taylor derivatives on `Metric.eball s R`.
3. **Finite-order Taylor remainder bounds on compact intervals**: explicit bounds
   `abs_sub_taylor_order_zero_le`, `abs_sub_taylor_order_one_le`, `abs_sub_taylor_order_two_le`,
   and `abs_centeredSecondDiff_sub_deriv2_le` under `ContDiff` regularity and
   `Set.Icc (s - r) (s + r)` derivative bounds, plus an explicit witness on `Real.exp`
   (`hasSum_centeredAdvDiff_exp`).

## Main declarations

* `NumericalAnalysis.centeredSecondDiff`, `NumericalAnalysis.centeredSecondDiff_def`.
* `NumericalAnalysis.hasSum_centeredAdvDiff_of_hasFPowerSeriesOnBall`,
  `NumericalAnalysis.tsum_centeredAdvDiff_of_hasFPowerSeriesOnBall`.
* `NumericalAnalysis.abs_sub_taylor_order_zero_le`,
  `NumericalAnalysis.abs_sub_taylor_order_one_le`,
  `NumericalAnalysis.abs_sub_taylor_order_two_le`,
  `NumericalAnalysis.abs_centeredSecondDiff_sub_deriv2_le`,
  `NumericalAnalysis.hasSum_centeredAdvDiff_exp`.
-/

public section

open scoped Nat

namespace NumericalAnalysis

noncomputable section

section CenteredDifferences

/-- Centered second finite-difference quotient `(f (s + ε) - 2 * f s + f (s - ε)) / ε ^ 2` of
`f : ℝ → ℝ` at `s` with step `ε`. -/
@[expose] def centeredSecondDiff (f : ℝ → ℝ) (ε s : ℝ) : ℝ :=
  (f (s + ε) - 2 * f s + f (s - ε)) / ε ^ 2

/-- Definitional expansion of `centeredSecondDiff`. -/
theorem centeredSecondDiff_def (f : ℝ → ℝ) (ε s : ℝ) :
    centeredSecondDiff f ε s = (f (s + ε) - 2 * f s + f (s - ε)) / ε ^ 2 := by rfl

/-- Evaluation of `centeredSecondDiff` at zero step. -/
@[simp, grind =] theorem centeredSecondDiff_zero (f : ℝ → ℝ) (s : ℝ) :
    centeredSecondDiff f 0 s = 0 := by simp [centeredSecondDiff_def]

/-- `centeredSecondDiff` annihilates constant functions. -/
theorem centeredSecondDiff_const (c ε s : ℝ) : centeredSecondDiff (fun _ ↦ c) ε s = 0 := by
  simp only [centeredSecondDiff_def]; ring

/-- `centeredSecondDiff` commutes with negation. -/
theorem centeredSecondDiff_neg (f : ℝ → ℝ) (ε s : ℝ) :
    centeredSecondDiff (fun x ↦ -f x) ε s = -centeredSecondDiff f ε s := by
  simp only [centeredSecondDiff_def]; ring

/-- `centeredSecondDiff` is additive in the function argument. -/
theorem centeredSecondDiff_add (f g : ℝ → ℝ) (ε s : ℝ) :
    centeredSecondDiff (fun x ↦ f x + g x) ε s =
      centeredSecondDiff f ε s + centeredSecondDiff g ε s := by
  simp only [centeredSecondDiff_def]; ring

/-- `centeredSecondDiff` preserves differences in the function argument. -/
theorem centeredSecondDiff_sub (f g : ℝ → ℝ) (ε s : ℝ) :
    centeredSecondDiff (fun x ↦ f x - g x) ε s =
      centeredSecondDiff f ε s - centeredSecondDiff g ε s := by
  simp only [centeredSecondDiff_def]; ring

/-- `centeredSecondDiff` commutes with scalar multiplication. -/
theorem centeredSecondDiff_const_mul (c : ℝ) (f : ℝ → ℝ) (ε s : ℝ) :
    centeredSecondDiff (fun x ↦ c * f x) ε s = c * centeredSecondDiff f ε s := by
  simp only [centeredSecondDiff_def]; ring

/-- `centeredSecondDiff` is invariant under negation of the step `ε`. -/
@[simp, grind =] theorem centeredSecondDiff_neg_step (f : ℝ → ℝ) (ε s : ℝ) :
    centeredSecondDiff f (-ε) s = centeredSecondDiff f ε s := by
  simp only [centeredSecondDiff_def, sub_neg_eq_add, ← sub_eq_add_neg]; ring

/-- Translation covariance of `centeredSecondDiff`. -/
theorem centeredSecondDiff_comp_add (f : ℝ → ℝ) (a ε s : ℝ) :
    centeredSecondDiff (fun x ↦ f (x + a)) ε s = centeredSecondDiff f ε (s + a) := by
  simp only [centeredSecondDiff_def]; ring_nf

/-- `centeredSecondDiff` annihilates the identity function. -/
@[simp, grind =] theorem centeredSecondDiff_id (ε s : ℝ) : centeredSecondDiff id ε s = 0 := by
  simp only [centeredSecondDiff_def, id_eq]; ring

/-- On the quadratic function `x ↦ x ^ 2`, `centeredSecondDiff` equals `2` whenever `ε ≠ 0`. -/
theorem centeredSecondDiff_sq (ε s : ℝ) (hε : ε ≠ 0) :
    centeredSecondDiff (fun x ↦ x ^ 2) ε s = 2 := by
  simp only [centeredSecondDiff_def]; field_simp; ring

private lemma fpowerSeries_apply_eq_div_factorial_mul_iteratedDeriv
    {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {s : ℝ} {R : ENNReal}
    (hf : HasFPowerSeriesOnBall f p s R) (n : ℕ) (x : ℝ) :
    p n (fun _ ↦ x) = x ^ n / (n ! : ℝ) * iteratedDeriv n f s := by
  have hsum : iteratedDeriv n f s = (n ! : ℝ) * p n (fun _ ↦ 1) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, hf.iteratedFDeriv_eq_sum_of_completeSpace]
    simp [Finset.sum_const, Fintype.card_perm, nsmul_eq_mul]
  have hsmul : p n (fun _ ↦ x) = x ^ n * p n (fun _ ↦ 1) := by
    simp [smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hsmul, hsum]; field_simp

/-- Convergent power-series expansion of the constant-coefficient centered advection-diffusion
operator on a ball of analyticity. For any `f : ℝ → ℝ` represented by `p` on the ball of radius
`R` around `s` and any nonzero step `ε` with `ENNReal.ofReal |ε| < R`, the rescaled combination
`ε⁻¹ * (a * ((f (s + ε) - f (s - ε)) / 2) + b * (f (s + ε) - 2 * f s + f (s - ε)))`
has the infinite Taylor series of odd-order advective and even-order diffusive derivatives at
`s`. -/
theorem hasSum_centeredAdvDiff_of_hasFPowerSeriesOnBall
    {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {s : ℝ} {R : ENNReal}
    (hf : HasFPowerSeriesOnBall f p s R) {ε : ℝ} (hε₀ : 0 < |ε|)
    (hεR : ENNReal.ofReal |ε| < R) (a b : ℝ) :
    HasSum (fun k : ℕ ↦
      a * (ε ^ (2 * k) / ((2 * k + 1)! : ℝ)) * iteratedDeriv (2 * k + 1) f s +
        2 * b * (ε ^ (2 * k + 1) / ((2 * k + 2)! : ℝ)) * iteratedDeriv (2 * k + 2) f s)
      (ε⁻¹ * (a * ((f (s + ε) - f (s - ε)) / 2) + b * (f (s + ε) - 2 * f s + f (s - ε)))) := by
  have hε_ne : ε ≠ 0 := abs_pos.mp hε₀
  have hε_mem : ε ∈ Metric.eball (0 : ℝ) R := by
    simpa [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs] using hεR
  have hneg_mem : -ε ∈ Metric.eball (0 : ℝ) R := by
    simpa [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_neg] using hεR
  obtain ⟨uPlus, huPlus⟩ : ∃ uPlus : ℕ → ℝ,
      uPlus = fun n ↦ ε ^ n / (n ! : ℝ) * iteratedDeriv n f s := ⟨_, rfl⟩
  obtain ⟨uMinus, huMinus⟩ : ∃ uMinus : ℕ → ℝ,
      uMinus = fun n ↦ (-ε) ^ n / (n ! : ℝ) * iteratedDeriv n f s := ⟨_, rfl⟩
  have hPlus : HasSum uPlus (f (s + ε)) := by
    rw [huPlus]; simpa only [fpowerSeries_apply_eq_div_factorial_mul_iteratedDeriv hf] using
      hf.hasSum hε_mem
  have hMinus : HasSum uMinus (f (s - ε)) := by
    rw [huMinus, sub_eq_add_neg]
    simpa only [fpowerSeries_apply_eq_div_factorial_mul_iteratedDeriv hf] using
      hf.hasSum hneg_mem
  have hSub := hPlus.sub hMinus
  have hAdd := hPlus.add hMinus
  have hinjEven : Function.Injective (fun k : ℕ ↦ 2 * k) := mul_right_injective₀ two_ne_zero
  have hinjOdd : Function.Injective (fun k : ℕ ↦ 2 * k + 1) :=
    (add_left_injective 1).comp hinjEven
  have heSub : Summable (fun k ↦ uPlus (2 * k) - uMinus (2 * k)) :=
    hSub.summable.comp_injective hinjEven
  have hoSub : Summable (fun k ↦ uPlus (2 * k + 1) - uMinus (2 * k + 1)) :=
    hSub.summable.comp_injective hinjOdd
  have heAdd : Summable (fun k ↦ uPlus (2 * k) + uMinus (2 * k)) :=
    hAdd.summable.comp_injective hinjEven
  have hoAdd : Summable (fun k ↦ uPlus (2 * k + 1) + uMinus (2 * k + 1)) :=
    hAdd.summable.comp_injective hinjOdd
  obtain ⟨oddTerm, hoddTerm⟩ : ∃ oddTerm : ℕ → ℝ,
      oddTerm = fun k ↦ ε ^ (2 * k) / ((2 * k + 1)! : ℝ) * iteratedDeriv (2 * k + 1) f s :=
    ⟨_, rfl⟩
  obtain ⟨evenTerm, hevenTerm⟩ : ∃ evenTerm : ℕ → ℝ,
      evenTerm = fun k ↦
        2 * (ε ^ (2 * k + 1) / ((2 * k + 2)! : ℝ)) * iteratedDeriv (2 * k + 2) f s :=
    ⟨_, rfl⟩
  have hOddEq : ∀ k : ℕ, uPlus (2 * k + 1) - uMinus (2 * k + 1) = (2 * ε) * oddTerm k := by
    intro k; rw [huPlus, huMinus, hoddTerm]; dsimp only
    simp [pow_succ, pow_mul]; ring
  have hOddSum : Summable oddTerm := by
    refine (hoSub.const_smul (2 * ε)⁻¹).congr fun k ↦ ?_
    rw [hOddEq k, smul_eq_mul, inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero hε_ne)]
  have hOddTsum : ∑' k, oddTerm k = (f (s + ε) - f (s - ε)) / (2 * ε) := by
    have hsplit := (tsum_even_add_odd (f := fun n ↦ uPlus n - uMinus n) heSub hoSub).symm
    rw [hSub.tsum_eq] at hsplit
    have hzero : ∀ k : ℕ, uPlus (2 * k) - uMinus (2 * k) = 0 := fun k ↦ by
      rw [huPlus, huMinus]; simp [pow_mul]
    simp only [hzero, tsum_zero, zero_add] at hsplit
    have hts : ∑' k, (uPlus (2 * k + 1) - uMinus (2 * k + 1)) = (2 * ε) * ∑' k, oddTerm k := by
      rw [← tsum_mul_left]; exact tsum_congr hOddEq
    rw [hts] at hsplit; field_simp; linarith
  have heAddShift : Summable (fun k ↦ uPlus (2 * (k + 1)) + uMinus (2 * (k + 1))) :=
    (summable_nat_add_iff 1).mpr heAdd
  have hEvenEq : ∀ k : ℕ, uPlus (2 * (k + 1)) + uMinus (2 * (k + 1)) = ε * evenTerm k := by
    intro k; rw [huPlus, huMinus, hevenTerm]; dsimp only
    rw [show 2 * (k + 1) = 2 * k + 2 by ring,
      show (-ε) ^ (2 * k + 2) = ε ^ (2 * k + 2) by
        rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, neg_sq, ← pow_mul]]
    ring
  have hEvenSum : Summable evenTerm := by
    refine (heAddShift.const_smul ε⁻¹).congr fun k ↦ ?_
    rw [hEvenEq k, smul_eq_mul, inv_mul_cancel_left₀ hε_ne]
  have hEvenTsum : ∑' k, evenTerm k = ε⁻¹ * (f (s + ε) - 2 * f s + f (s - ε)) := by
    have hsplit := (tsum_even_add_odd (f := fun n ↦ uPlus n + uMinus n) heAdd hoAdd).symm
    rw [hAdd.tsum_eq] at hsplit
    have hzeroOdd : ∀ k : ℕ, uPlus (2 * k + 1) + uMinus (2 * k + 1) = 0 := fun k ↦ by
      rw [huPlus, huMinus]; dsimp only; simp [pow_succ, pow_mul]; ring
    simp only [hzeroOdd, tsum_zero, add_zero] at hsplit
    rw [heAdd.tsum_eq_zero_add] at hsplit
    have hzero : uPlus (2 * 0) + uMinus (2 * 0) = 2 * f s := by
      rw [huPlus, huMinus]; simp; ring
    have hts :
        ∑' k, (uPlus (2 * (k + 1)) + uMinus (2 * (k + 1))) = ε * ∑' k, evenTerm k := by
      rw [← tsum_mul_left]; exact tsum_congr hEvenEq
    rw [hzero, hts] at hsplit; field_simp; linarith
  have hCombSum := (hOddSum.const_smul a).add (hEvenSum.const_smul b)
  have hCombEq :
      (fun k ↦ a * oddTerm k + b * evenTerm k) =
        fun k : ℕ ↦
          a * (ε ^ (2 * k) / ((2 * k + 1)! : ℝ)) * iteratedDeriv (2 * k + 1) f s +
            2 * b * (ε ^ (2 * k + 1) / ((2 * k + 2)! : ℝ)) * iteratedDeriv (2 * k + 2) f s := by
    ext k; rw [hoddTerm, hevenTerm]; ring
  have htsum_val :
      (∑' k : ℕ, (a * oddTerm k + b * evenTerm k)) =
        ε⁻¹ * (a * ((f (s + ε) - f (s - ε)) / 2) + b * (f (s + ε) - 2 * f s + f (s - ε))) := by
    have hadd := (hOddSum.const_smul a).tsum_add (hEvenSum.const_smul b)
    simp only [smul_eq_mul, tsum_mul_left, hOddTsum, hEvenTsum] at hadd
    rw [hadd]; field_simp
  rw [← hCombEq, ← htsum_val]
  exact hCombSum.hasSum

/-- Infinite-series equality form of `hasSum_centeredAdvDiff_of_hasFPowerSeriesOnBall`. -/
theorem tsum_centeredAdvDiff_of_hasFPowerSeriesOnBall
    {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {s : ℝ} {R : ENNReal}
    (hf : HasFPowerSeriesOnBall f p s R) {ε : ℝ} (hε₀ : 0 < |ε|)
    (hεR : ENNReal.ofReal |ε| < R) (a b : ℝ) :
    (∑' k : ℕ,
      (a * (ε ^ (2 * k) / ((2 * k + 1)! : ℝ)) * iteratedDeriv (2 * k + 1) f s +
        2 * b * (ε ^ (2 * k + 1) / ((2 * k + 2)! : ℝ)) * iteratedDeriv (2 * k + 2) f s)) =
      ε⁻¹ * (a * ((f (s + ε) - f (s - ε)) / 2) + b * (f (s + ε) - 2 * f s + f (s - ε))) :=
  (hasSum_centeredAdvDiff_of_hasFPowerSeriesOnBall hf hε₀ hεR a b).tsum_eq

/-- Analytic power-series witness on `Real.exp`: for any `s : ℝ`, nonzero step `ε`, and
coefficients `a b : ℝ`, the centered advection-diffusion operator on `Real.exp` equals the
convergent series `∑' k : ℕ, (a * (ε ^ (2 * k) / ((2 * k + 1)! : ℝ)) +`
`2 * b * (ε ^ (2 * k + 1) / ((2 * k + 2)! : ℝ))) * Real.exp s`. -/
theorem hasSum_centeredAdvDiff_exp (s : ℝ) {ε : ℝ} (hε₀ : 0 < |ε|) (a b : ℝ) :
    HasSum (fun k : ℕ ↦
      (a * (ε ^ (2 * k) / ((2 * k + 1)! : ℝ)) +
        2 * b * (ε ^ (2 * k + 1) / ((2 * k + 2)! : ℝ))) * Real.exp s)
      (ε⁻¹ * (a * ((Real.exp (s + ε) - Real.exp (s - ε)) / 2) +
        b * (Real.exp (s + ε) - 2 * Real.exp s + Real.exp (s - ε)))) := by
  have hpow : HasFPowerSeriesOnBall Real.exp (NormedSpace.expSeries ℝ ℝ) 0 ⊤ :=
    Real.exp_eq_exp_ℝ ▸ NormedSpace.exp_hasFPowerSeriesOnBall
  have h0 := hasSum_centeredAdvDiff_of_hasFPowerSeriesOnBall hpow hε₀ ENNReal.coe_lt_top a b
  have hderiv0 : ∀ m : ℕ, iteratedDeriv m Real.exp 0 = 1 := fun m ↦ by
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero]
  have h0' : HasSum (fun k : ℕ ↦ a * (ε ^ (2 * k) / ((2 * k + 1)! : ℝ)) +
      2 * b * (ε ^ (2 * k + 1) / ((2 * k + 2)! : ℝ)))
      (ε⁻¹ * (a * ((Real.exp ε - Real.exp (-ε)) / 2) +
        b * (Real.exp ε - 2 * 1 + Real.exp (-ε)))) := by simpa [hderiv0] using h0
  have hval : (ε⁻¹ * (a * ((Real.exp ε - Real.exp (-ε)) / 2) +
      b * (Real.exp ε - 2 * 1 + Real.exp (-ε)))) * Real.exp s =
      ε⁻¹ * (a * ((Real.exp (s + ε) - Real.exp (s - ε)) / 2) +
        b * (Real.exp (s + ε) - 2 * Real.exp s + Real.exp (s - ε))) := by
    rw [Real.exp_add, sub_eq_add_neg s ε, Real.exp_add]; ring
  exact hval ▸ h0'.mul_right (Real.exp s)

end CenteredDifferences

section TaylorRemainders

private lemma abs_sub_taylor_sum_le {n : ℕ} {f : ℝ → ℝ} {s r M h : ℝ}
    (hf : ContDiff ℝ (n + 1) f)
    (hM : ∀ y ∈ Set.Icc (s - r) (s + r), |deriv^[n + 1] f y| ≤ M)
    (hr : 0 ≤ r) (hh : |h| ≤ r) :
    |f (s + h) - ∑ k ∈ Finset.range (n + 1), (h ^ k / (k ! : ℝ)) * deriv^[k] f s| ≤
      M * |h| ^ (n + 1) / ((n + 1)! : ℝ) := by
  have hs_mem : s ∈ Set.Icc (s - r) (s + r) := ⟨by linarith, by linarith⟩
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hM s hs_mem)
  rcases eq_or_ne h 0 with rfl | hh_ne
  · simp [Finset.sum_range_succ']
  have hx_ne : s ≠ s + h := fun heq ↦ hh_ne (by linarith)
  have habs_le := abs_le.mp hh
  have huIcc_sub : Set.uIcc s (s + h) ⊆ Set.Icc (s - r) (s + r) := fun y hy ↦
    ⟨le_trans (le_min (by linarith) (by linarith)) hy.1,
      le_trans hy.2 (max_le (by linarith) (by linarith))⟩
  obtain ⟨x', hx'_uIoo, hx'_eq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv hx_ne hf.contDiffOn
  have hx'_mem : x' ∈ Set.Icc (s - r) (s + r) := huIcc_sub (Set.Ioo_subset_Icc_self hx'_uIoo)
  have htaylor :
      taylorWithinEval f n (Set.uIcc s (s + h)) s (s + h) =
        ∑ k ∈ Finset.range (n + 1), (h ^ k / (k ! : ℝ)) * deriv^[k] f s := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx_ne)
      (hf.of_le (by exact_mod_cast hk_le)).contDiffAt Set.left_mem_uIcc,
      iteratedDeriv_eq_iterate, smul_eq_mul]; ring
  rw [← htaylor, hx'_eq, add_sub_cancel_left, abs_div, abs_mul, abs_pow, Nat.abs_cast]
  have hfac_pos : (0 : ℝ) < ((n + 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
  have hM' : |iteratedDeriv (n + 1) f x'| ≤ M := by
    rw [iteratedDeriv_eq_iterate]; exact hM x' hx'_mem
  gcongr

/-- Zero-order Taylor increment bound on `Set.Icc (s - r) (s + r)`: if `ContDiff ℝ 1 f` and
`|deriv f y| ≤ M₁` on `Set.Icc (s - r) (s + r)` with `0 ≤ r` and `|h| ≤ r`, then
`|f (s + h) - f s| ≤ M₁ * |h|`. -/
theorem abs_sub_taylor_order_zero_le {f : ℝ → ℝ} {s r M₁ h : ℝ}
    (hf : ContDiff ℝ 1 f) (hM : ∀ y ∈ Set.Icc (s - r) (s + r), |deriv f y| ≤ M₁)
    (hr : 0 ≤ r) (hh : |h| ≤ r) : |f (s + h) - f s| ≤ M₁ * |h| := by
  simpa using abs_sub_taylor_sum_le (n := 0) hf hM hr hh

/-- First-order Taylor remainder bound on `Set.Icc (s - r) (s + r)`: if `ContDiff ℝ 2 f` and
`|deriv^[2] f y| ≤ M₂` on `Set.Icc (s - r) (s + r)` with `0 ≤ r` and `|h| ≤ r`, then
`|f (s + h) - (f s + h * deriv f s)| ≤ M₂ * h ^ 2 / 2`. -/
theorem abs_sub_taylor_order_one_le {f : ℝ → ℝ} {s r M₂ h : ℝ}
    (hf : ContDiff ℝ 2 f) (hM : ∀ y ∈ Set.Icc (s - r) (s + r), |deriv^[2] f y| ≤ M₂)
    (hr : 0 ≤ r) (hh : |h| ≤ r) : |f (s + h) - (f s + h * deriv f s)| ≤ M₂ * h ^ 2 / 2 := by
  have hrem := abs_sub_taylor_sum_le (n := 1) hf hM hr hh
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Function.iterate_zero, id_eq,
    one_mul, pow_one, Nat.factorial_one, Function.iterate_one, Nat.reduceAdd] at hrem
  rwa [(by norm_num : ((2 : ℕ)! : ℝ) = 2), sq_abs] at hrem

/-- Second-order Taylor remainder bound on `Set.Icc (s - r) (s + r)`: if `ContDiff ℝ 3 f` and
`|deriv^[3] f y| ≤ M₃` on `Set.Icc (s - r) (s + r)` with `0 ≤ r` and `|h| ≤ r`, then
`|f (s + h) - (f s + h * deriv f s + h ^ 2 / 2 * deriv^[2] f s)| ≤ M₃ * |h| ^ 3 / 6`. -/
theorem abs_sub_taylor_order_two_le {f : ℝ → ℝ} {s r M₃ h : ℝ}
    (hf : ContDiff ℝ 3 f) (hM : ∀ y ∈ Set.Icc (s - r) (s + r), |deriv^[3] f y| ≤ M₃)
    (hr : 0 ≤ r) (hh : |h| ≤ r) :
    |f (s + h) - (f s + h * deriv f s + h ^ 2 / 2 * deriv^[2] f s)| ≤ M₃ * |h| ^ 3 / 6 := by
  have hrem := abs_sub_taylor_sum_le (n := 2) hf hM hr hh
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Function.iterate_zero, id_eq,
    one_mul, pow_one, Nat.factorial_one, Function.iterate_one, Nat.reduceAdd] at hrem
  rwa [(by norm_num : ((2 : ℕ)! : ℝ) = 2), (by norm_num : ((3 : ℕ)! : ℝ) = 6)] at hrem

/-- Second-order accuracy of `centeredSecondDiff`: if `ContDiff ℝ 4 f` and `|deriv^[4] f y| ≤ M₄`
on `Set.Icc (s - r) (s + r)` with `0 < ε ≤ r`, then
`|centeredSecondDiff f ε s - deriv^[2] f s| ≤ M₄ * ε ^ 2 / 12`. -/
theorem abs_centeredSecondDiff_sub_deriv2_le {f : ℝ → ℝ} {s r M₄ ε : ℝ}
    (hf : ContDiff ℝ 4 f) (hM : ∀ y ∈ Set.Icc (s - r) (s + r), |deriv^[4] f y| ≤ M₄)
    (hε₀ : 0 < ε) (hεr : ε ≤ r) :
    |centeredSecondDiff f ε s - deriv^[2] f s| ≤ M₄ * ε ^ 2 / 12 := by
  have hr : 0 ≤ r := le_trans hε₀.le hεr
  have hpos := abs_sub_taylor_sum_le (n := 3) hf hM hr (by rwa [abs_of_pos hε₀])
  have hneg := abs_sub_taylor_sum_le (n := 3) hf hM hr (by rwa [abs_neg, abs_of_pos hε₀])
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Function.iterate_zero, id_eq,
    one_mul, pow_one, Nat.factorial_one, Function.iterate_one, Nat.reduceAdd] at hpos hneg
  rw [(by norm_num : ((2 : ℕ)! : ℝ) = 2), (by norm_num : ((3 : ℕ)! : ℝ) = 6),
    (by norm_num : ((4 : ℕ)! : ℝ) = 24)] at hpos hneg
  rw [abs_of_pos hε₀] at hpos; rw [abs_neg, abs_of_pos hε₀, ← sub_eq_add_neg] at hneg
  have hsum_eq : (f (s + ε) - 2 * f s + f (s - ε)) - ε ^ 2 * deriv^[2] f s =
      (f (s + ε) - (f s + ε * deriv f s + ε ^ 2 / 2 * deriv^[2] f s + ε ^ 3 / 6 * deriv^[3] f s)) +
        (f (s - ε) - (f s + (-ε) * deriv f s + (-ε) ^ 2 / 2 * deriv^[2] f s +
          (-ε) ^ 3 / 6 * deriv^[3] f s)) := by ring
  have hnum : |(f (s + ε) - 2 * f s + f (s - ε)) - ε ^ 2 * deriv^[2] f s| ≤ M₄ * ε ^ 4 / 12 := by
    rw [hsum_eq]; exact (abs_add_le _ _).trans (by linarith)
  have hquot : centeredSecondDiff f ε s - deriv^[2] f s =
      ((f (s + ε) - 2 * f s + f (s - ε)) - ε ^ 2 * deriv^[2] f s) / ε ^ 2 := by
    rw [centeredSecondDiff_def]; field_simp
  rw [hquot, abs_div, abs_of_pos (sq_pos_of_pos hε₀)]
  calc |(f (s + ε) - 2 * f s + f (s - ε)) - ε ^ 2 * deriv^[2] f s| / ε ^ 2
      ≤ (M₄ * ε ^ 4 / 12) / ε ^ 2 := div_le_div_of_nonneg_right hnum (sq_pos_of_pos hε₀).le
    _ = M₄ * ε ^ 2 / 12 := by field_simp

end TaylorRemainders

end

end NumericalAnalysis
