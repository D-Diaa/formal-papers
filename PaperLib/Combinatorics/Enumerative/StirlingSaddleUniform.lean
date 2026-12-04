module

public import PaperLib.Combinatorics.Enumerative.StirlingFourierInversion
public import PaperLib.Combinatorics.Enumerative.StirlingSaddlePoint
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling

import PaperLib.Probability.Distributions.MixedZTPoisson.Basic
import PaperLib.Probability.Distributions.ZTPoissonTail
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Uniform Saddle-Point Asymptotics for Stirling Numbers of the Second Kind

This module proves the uniform `O((n - k)⁻¹)` relative error bound
`Nat.exists_stirlingSecond_saddlePoint_relErr_le` for Temme's saddle-point approximation to
`Nat.stirlingSecond n k` across the entire nontrivial range `1 ≤ k < n`, and deduces the matching
uniform two-sided `Θ((n - k) ^ (-1 / 2))` bounds `Nat.exists_ztpSumAcceptProb_bounds` for the
zero-truncated Poisson sum acceptance probability `PaperLib.Combinatorics.ztpSumAcceptProb`.

## Main declarations

- `Nat.exists_stirlingSecond_saddlePoint_relErr_le`: uniform `O((n - k)⁻¹)` relative error
  bound for Temme's saddle-point approximation to `Nat.stirlingSecond n k` for all `1 ≤ k < n`.
- `Nat.exists_ztpSumAcceptProb_bounds`: uniform two-sided `Θ((n - k) ^ (-1 / 2))` bounds for
  `PaperLib.Combinatorics.ztpSumAcceptProb n k` for all `1 ≤ k < n`.

## References

- N. M. Temme (1993), *Asymptotic estimates of Stirling numbers*, Stud. Appl. Math. 89(3), 233–243.
- R. Chelluri, L. B. Richmond, and N. M. Temme (2000), *Asymptotic estimates for generalized
  Stirling numbers*, Analysis 20(1), 1–14.
- L. Moser and M. Wyman (1958), *Stirling numbers of the second kind*, Duke Math. J. 25, 29–43.
-/

public section

open Filter Finset MeasureTheory PaperLib.Combinatorics ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal

namespace Nat

/-! ### Private saddle-point comparison helpers and small-difference ratio bounds -/

private noncomputable def saddleVar (n k : ℕ) : ℝ :=
  2 * stirlingSecondSaddlePoint n k * (k : ℝ) * stirlingSecondH0 (stirlingSecondSaddlePoint n k)

private noncomputable def saddleApprox (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) / (k.factorial : ℝ) * (Real.exp (stirlingSecondSaddlePoint n k) - 1) ^ k /
    (2 * (stirlingSecondSaddlePoint n k) ^ n * Real.sqrt (Real.pi * stirlingSecondSaddlePoint n k *
      (k : ℝ) * stirlingSecondH0 (stirlingSecondSaddlePoint n k)))

private lemma saddleVar_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : 0 < saddleVar n k := by
  have hω := stirlingSecondSaddlePoint_pos hk hkn; have := stirlingSecondH0_pos hω
  have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  dsimp only [saddleVar]; positivity

private lemma saddleApprox_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : 0 < saddleApprox n k := by
  have hω := stirlingSecondSaddlePoint_pos hk hkn; have := stirlingSecondH0_pos hω
  have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have : 0 < Real.exp (stirlingSecondSaddlePoint n k) - 1 := by
    linarith [Real.add_one_lt_exp hω.ne']
  dsimp only [saddleApprox]; positivity

private lemma saddleVar_bounds {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ((n - k : ℕ) : ℝ) < saddleVar n k ∧ saddleVar n k ≤ 2 * ((n - k : ℕ) : ℝ) := by
  obtain ⟨hid, hlo, hhi⟩ := stirlingSecondSaddleVar_bounds hk hkn
  dsimp only [saddleVar]; rw [hid]; exact ⟨hlo, hhi⟩

private lemma saddleVar_eq_mul_ztpVar {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    saddleVar n k = (k : ℝ) * ProbabilityTheory.ztpVar (stirlingSecondSaddlePoint n k) := by
  set ω := stirlingSecondSaddlePoint n k; have hω := stirlingSecondSaddlePoint_pos hk hkn
  have hden : Real.exp ω - 1 ≠ 0 := by linarith [Real.add_one_lt_exp hω.ne']
  have hid := (stirlingSecondSaddleVar_bounds hk hkn).1
  have heq := stirlingSecondSaddlePoint_eq hk hkn
  dsimp only [saddleVar]; dsimp only [ω] at hden hid heq
  rw [hid, ProbabilityTheory.ztpVar_of_pos hω, ← heq, Real.exp_neg]
  field_simp [hden, (Real.exp_pos ω).ne']; ring

private lemma saddleApprox_eq (n k : ℕ) :
    saddleApprox n k = (n.factorial : ℝ) / (k.factorial : ℝ) *
      (Real.exp (stirlingSecondSaddlePoint n k) - 1) ^ k /
      ((stirlingSecondSaddlePoint n k) ^ n * Real.sqrt (2 * Real.pi * saddleVar n k)) := by
  have hsq : 2 * Real.sqrt (Real.pi * stirlingSecondSaddlePoint n k * (k : ℝ) *
      stirlingSecondH0 (stirlingSecondSaddlePoint n k)) =
      Real.sqrt (2 * Real.pi * saddleVar n k) := by
    conv_rhs =>
      rw [show 2 * Real.pi * saddleVar n k = 2 ^ 2 * (Real.pi * stirlingSecondSaddlePoint n k *
          (k : ℝ) * stirlingSecondH0 (stirlingSecondSaddlePoint n k)) by
        dsimp only [saddleVar]; ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  dsimp only [saddleApprox]; rw [← hsq]; ring_nf

private lemma stirlingSecond_div_saddleApprox_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (n.stirlingSecond k : ℝ) / saddleApprox n k =
      Real.sqrt (2 * Real.pi * saddleVar n k) * ztpSumAcceptProb n k := by
  have hω := stirlingSecondSaddlePoint_pos hk hkn
  have hden : 0 < Real.exp (stirlingSecondSaddlePoint n k) - 1 := by
    linarith [Real.add_one_lt_exp hω.ne']
  rw [ztpSumAcceptProb_eq_stirlingSecond hk hkn, saddleApprox_eq]
  have hsq_ne : Real.sqrt (2 * Real.pi * saddleVar n k) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (by positivity) (saddleVar_pos hk hkn))).ne'
  field_simp [hsq_ne, pow_ne_zero n hω.ne', pow_ne_zero k hden.ne',
    Nat.cast_ne_zero.mpr k.factorial_ne_zero, Nat.cast_ne_zero.mpr n.factorial_ne_zero]

private lemma stirlingSecond_pos_of_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < n.stirlingSecond k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rcases eq_or_lt_of_le hkn with h | h
      · injection h with h'; subst h'; rw [Nat.stirlingSecond_self]; omega
      · rw [Nat.stirlingSecond_succ_succ]
        exact Nat.add_pos_left (Nat.mul_pos (by omega) (ih (by omega) (by omega))) _

private lemma factorial_div_factorial_eq_descFactorial {n k : ℕ} (hkn : k ≤ n) :
    (n.factorial : ℝ) / (k.factorial : ℝ) = (n.descFactorial (n - k) : ℝ) := by
  have h := Nat.descFactorial_eq_div (Nat.sub_le n k); rw [Nat.sub_sub_self hkn] at h
  have hm : (n.descFactorial (n - k) : ℝ) * (k.factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast (by rw [h]; exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial hkn))
  rw [← hm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]

private lemma exists_smallDiff_saddleRatio_bounds (Δ₀ : ℕ) (hΔ₀ : 1 ≤ Δ₀) :
    ∃ (N₀ : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ n k : ℕ, 1 ≤ k → k < n → n - k < Δ₀ →
      N₀ ≤ n → c ≤ (n.stirlingSecond k : ℝ) / saddleApprox n k ∧
        (n.stirlingSecond k : ℝ) / saddleApprox n k ≤ C := by
  obtain ⟨C_sd, hC_sd_pos, h_sd⟩ := exists_stirlingSecond_smallDiff_relErr_le
  let N₀ := max (Δ₀ ^ 3 + 2 * Δ₀ + 1) (Nat.ceil ((2 * C_sd) ^ 3) + 1)
  let c := (1 / 2 : ℝ) * Real.exp (-(2 * (Δ₀ : ℝ))) * Real.sqrt (2 * Real.pi) /
    (2 ^ Δ₀ * (Δ₀.factorial : ℝ))
  let C := (3 / 2 : ℝ) * 2 ^ Δ₀ * (4 * (Δ₀ : ℝ)) ^ Δ₀ * Real.sqrt (4 * Real.pi * (Δ₀ : ℝ)) / 2
  refine ⟨N₀, c, C, by positivity, by positivity, fun n k hk hkn hΔ_lt hn_ge ↦ ?_⟩
  set Δ := n - k; have hΔ1 : 1 ≤ Δ := by omega
  have hΔ_ge1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
  have hΔ_real : (Δ : ℝ) < (Δ₀ : ℝ) := by exact_mod_cast hΔ_lt
  have hΔ₀1 : (1 : ℝ) ≤ (Δ₀ : ℝ) := by exact_mod_cast hΔ₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hΔ_le_rpow : (Δ : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have hr := Real.rpow_le_rpow (by positivity) (by
      exact_mod_cast (Nat.le_add_right _ (2 * Δ₀ + 1)).trans (le_trans (le_max_left _ _) hn_ge) :
        ((Δ₀ : ℝ) ^ 3) ≤ (n : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)] at hr; norm_num at hr; linarith
  have h_sd_err : C_sd * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 2 := by
    have hr := Real.rpow_le_rpow (by positivity) ((Nat.le_ceil _).trans (by
      exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn_ge)) :
        (2 * C_sd) ^ 3 ≤ (n : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hr; norm_num at hr
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hn_pos.le]
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hr) hC_sd_pos.le).trans_eq
      (by field_simp [hC_sd_pos.ne'])
  set M := (1 / 2 ^ Δ) * ((n : ℝ) ^ (2 * Δ) / (Δ.factorial : ℝ))
  have hM_pos : 0 < M := by positivity
  have h_sd_abs := abs_sub_le_iff.mp ((h_sd n k (by omega) hkn.le
    (by rw [Nat.cast_sub hkn.le] at hΔ_le_rpow; linarith)).trans h_sd_err)
  have hS_lo : (1 / 2 : ℝ) * M ≤ (n.stirlingSecond k : ℝ) := (le_div_iff₀ hM_pos).mp (by linarith)
  have hS_hi : (n.stirlingSecond k : ℝ) ≤ (3 / 2 : ℝ) * M := (div_le_iff₀ hM_pos).mp (by linarith)
  set ω := stirlingSecondSaddlePoint n k; have hω_pos := stirlingSecondSaddlePoint_pos hk hkn
  have hden_pos : 0 < Real.exp ω - 1 := by linarith [Real.add_one_lt_exp hω_pos.ne']
  have hω_bnds := stirlingSecondSaddlePoint_bounds hk hkn
  have hvar_bnds := saddleVar_bounds hk hkn
  have hdesc_pos : (0 : ℝ) < (n.descFactorial Δ : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : Δ ≤ n)
  have hM_ratio : M / saddleApprox n k = ((n : ℝ) ^ Δ / (n.descFactorial Δ : ℝ)) *
      (((n : ℝ) * ω) ^ Δ * (ω / (Real.exp ω - 1)) ^ k) *
      (Real.sqrt (2 * Real.pi * saddleVar n k) / (2 ^ Δ * (Δ.factorial : ℝ))) := by
    have hdesc := factorial_div_factorial_eq_descFactorial hkn.le
    change _ = (n.descFactorial Δ : ℝ) at hdesc; dsimp only [M]; rw [saddleApprox_eq, hdesc]
    dsimp only [ω]; rw [show (n : ℝ) ^ (2 * Δ) = (n : ℝ) ^ Δ * (n : ℝ) ^ Δ by
        rw [← pow_add, two_mul],
      show (stirlingSecondSaddlePoint n k) ^ n = (stirlingSecondSaddlePoint n k) ^ Δ *
        (stirlingSecondSaddlePoint n k) ^ k by rw [← pow_add]; congr 1; omega, mul_pow, div_pow]
    field_simp [Nat.cast_ne_zero.mpr Δ.factorial_ne_zero, hden_pos.ne', hω_pos.ne', hdesc_pos.ne']
  have hfac_lo : 1 ≤ (n : ℝ) ^ Δ / (n.descFactorial Δ : ℝ) :=
    (one_le_div hdesc_pos).mpr (by exact_mod_cast Nat.descFactorial_le_pow n Δ)
  have hfac_hi : (n : ℝ) ^ Δ / (n.descFactorial Δ : ℝ) ≤ 2 ^ Δ₀ := by
    have hprod_lo : ((n : ℝ) / 2) ^ Δ ≤ (n.descFactorial Δ : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
        show ((n : ℝ) / 2) ^ Δ = ∏ _j ∈ Finset.range Δ, ((n : ℝ) / 2) by
          rw [Finset.prod_const, Finset.card_range]]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
      have hj_lt := Finset.mem_range.mp hj; rw [Nat.cast_sub (by omega : j ≤ n)]
      linarith [show 2 * (j : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 2 * j ≤ n)]
    rw [div_le_iff₀ hdesc_pos]
    calc (n : ℝ) ^ Δ = 2 ^ Δ * ((n : ℝ) / 2) ^ Δ := by rw [← mul_pow]; ring_nf
      _ ≤ 2 ^ Δ₀ * (n.descFactorial Δ : ℝ) := mul_le_mul (pow_le_pow_right₀ (by norm_num) hΔ_lt.le)
          hprod_lo (by positivity) (by positivity)
  have hnω_lo : 1 ≤ ((n : ℝ) * ω) ^ Δ := one_le_pow₀ (le_trans hΔ_ge1
    (hω_bnds.2.2.1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hkn.le) hω_pos.le)))
  have hnω_hi : ((n : ℝ) * ω) ^ Δ ≤ (4 * (Δ₀ : ℝ)) ^ Δ₀ := by
    have hnω_le : (n : ℝ) * ω ≤ 4 * (Δ₀ : ℝ) := by
      have : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * k)
      nlinarith only [this, hω_pos, hω_bnds.2.2.2.1, hΔ_real]
    exact (pow_le_pow_left₀ (by positivity) hnω_le Δ).trans
      (pow_le_pow_right₀ (by linarith) hΔ_lt.le)
  have hexp_hi : (ω / (Real.exp ω - 1)) ^ k ≤ 1 := pow_le_one₀ (by positivity)
    ((div_le_one hden_pos).mpr (by linarith [Real.add_one_lt_exp hω_pos.ne']))
  have hexp_lo : Real.exp (-(2 * (Δ₀ : ℝ))) ≤ (ω / (Real.exp ω - 1)) ^ k := by
    have hm : Real.exp ω * Real.exp (-ω) = 1 := by rw [← Real.exp_add]; simp
    have h1 : Real.exp ω - 1 ≤ ω * Real.exp ω := by
      nlinarith only [Real.exp_pos ω, Real.add_one_le_exp (-ω), hm]
    have h2 : Real.exp (-ω) ≤ ω / (Real.exp ω - 1) := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos ω) hden_pos]; linarith
    refine (Real.exp_le_exp.mpr (show -(2 * (Δ₀ : ℝ)) ≤ -((k : ℝ) * ω) by
      linarith [hω_bnds.2.2.2.1])).trans ?_
    rw [show Real.exp (-((k : ℝ) * ω)) = (Real.exp (-ω)) ^ k by rw [← Real.exp_nat_mul]; ring_nf]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h2 k
  have hsqrt_lo : Real.sqrt (2 * Real.pi) / (2 ^ Δ₀ * (Δ₀.factorial : ℝ)) ≤
      Real.sqrt (2 * Real.pi * saddleVar n k) / (2 ^ Δ * (Δ.factorial : ℝ)) :=
    div_le_div₀ (by positivity) (Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left
      (hΔ_ge1.trans hvar_bnds.1.le) (by positivity)).trans_eq' (mul_one _))) (by positivity)
      (mul_le_mul (pow_le_pow_right₀ (by norm_num) hΔ_lt.le)
        (by exact_mod_cast Nat.factorial_le hΔ_lt.le) (by positivity) (by positivity))
  have hsqrt_hi : Real.sqrt (2 * Real.pi * saddleVar n k) / (2 ^ Δ * (Δ.factorial : ℝ)) ≤
      Real.sqrt (4 * Real.pi * (Δ₀ : ℝ)) / 2 := by
    have hden2 : (2 : ℝ) ≤ 2 ^ Δ * (Δ.factorial : ℝ) := by
      simpa using mul_le_mul (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hΔ1)
        (by exact_mod_cast Δ.factorial_pos : (1 : ℝ) ≤ (Δ.factorial : ℝ)) (by positivity)
        (by positivity)
    exact div_le_div₀ (by positivity) (Real.sqrt_le_sqrt (by
      have h2Δ : saddleVar n k ≤ 2 * (Δ₀ : ℝ) := by
        have := hvar_bnds.2; change saddleVar n k ≤ 2 * (Δ : ℝ) at this; linarith
      nlinarith only [Real.pi_pos, h2Δ])) (by norm_num) hden2
  have hsa_pos := saddleApprox_pos hk hkn
  have hM_lo : c * 2 ≤ M / saddleApprox n k := by
    rw [hM_ratio]; have hmid := mul_le_mul hnω_lo hexp_lo (by positivity) (by positivity)
    calc c * 2 = (1 * (1 * Real.exp (-(2 * (Δ₀ : ℝ))))) *
          (Real.sqrt (2 * Real.pi) / (2 ^ Δ₀ * (Δ₀.factorial : ℝ))) := by dsimp only [c]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul hfac_lo hmid (by positivity) (by positivity)) hsqrt_lo
            (by positivity) (by positivity)
  have hM_hi : M / saddleApprox n k ≤
      2 ^ Δ₀ * (4 * (Δ₀ : ℝ)) ^ Δ₀ * (Real.sqrt (4 * Real.pi * (Δ₀ : ℝ)) / 2) := by
    rw [hM_ratio]; have hmid := mul_le_mul hnω_hi hexp_hi (by positivity) (by positivity)
    exact (mul_le_mul (mul_le_mul hfac_hi hmid (by positivity) (by positivity)) hsqrt_hi
      (by positivity) (by positivity)).trans_eq (by ring)
  refine ⟨?_, ?_⟩
  · calc c = (1 / 2 : ℝ) * (c * 2) := by ring
      _ ≤ (1 / 2 : ℝ) * (M / saddleApprox n k) := by gcongr
      _ ≤ (n.stirlingSecond k : ℝ) / saddleApprox n k := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hS_lo hsa_pos.le
  · calc (n.stirlingSecond k : ℝ) / saddleApprox n k
        ≤ ((3 / 2 : ℝ) * M) / saddleApprox n k := div_le_div_of_nonneg_right hS_hi hsa_pos.le
      _ = (3 / 2 : ℝ) * (M / saddleApprox n k) := mul_div_assoc _ _ _
      _ ≤ (3 / 2 : ℝ) * (2 ^ Δ₀ * (4 * (Δ₀ : ℝ)) ^ Δ₀ *
            (Real.sqrt (4 * Real.pi * (Δ₀ : ℝ)) / 2)) :=
          mul_le_mul_of_nonneg_left hM_hi (by norm_num)
      _ = C := by dsimp only [C]; ring

/-! ### Gaussian moment and tail integral bounds -/

private lemma pow_two_mul_exp_neg_le (m : ℕ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    x ^ (2 * m) * Real.exp (-a * x ^ 2) ≤
      ((2 : ℝ) ^ m * (m.factorial : ℝ) / a ^ m) * Real.exp (-(a / 2) * x ^ 2) := by
  have hterm : (a * x ^ 2 / 2) ^ m / (m.factorial : ℝ) ≤ Real.exp (a * x ^ 2 / 2) :=
    (Finset.single_le_sum (fun j _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
      (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ a * x ^ 2 / 2) (m + 1))
  have hexp_eq : Real.exp (a * x ^ 2 / 2) * Real.exp (-a * x ^ 2) =
      Real.exp (-(a / 2) * x ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  calc x ^ (2 * m) * Real.exp (-a * x ^ 2)
      = ((a * x ^ 2 / 2) ^ m / (m.factorial : ℝ)) *
          (((2 : ℝ) ^ m * (m.factorial : ℝ) / a ^ m) * Real.exp (-a * x ^ 2)) := by
          rw [pow_mul, div_pow, mul_pow]
          field_simp [ha.ne', Nat.cast_ne_zero.mpr m.factorial_ne_zero]
    _ ≤ Real.exp (a * x ^ 2 / 2) *
          (((2 : ℝ) ^ m * (m.factorial : ℝ) / a ^ m) * Real.exp (-a * x ^ 2)) :=
          mul_le_mul_of_nonneg_right hterm (by positivity)
    _ = ((2 : ℝ) ^ m * (m.factorial : ℝ) / a ^ m) * Real.exp (-(a / 2) * x ^ 2) := by
          rw [← mul_assoc, mul_comm (Real.exp (a * x ^ 2 / 2)), mul_assoc, hexp_eq]

private lemma integral_pow_two_mul_exp_neg_le (m : ℕ) {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    ∫ x in (-δ)..δ, x ^ (2 * m) * Real.exp (-a * x ^ 2) ≤
      ((2 : ℝ) ^ m * (m.factorial : ℝ) / a ^ m) * Real.sqrt (2 * Real.pi / a) := by
  have hint_g : Integrable (fun x : ℝ ↦ ((2 : ℝ) ^ m * (m.factorial : ℝ) / a ^ m) *
      Real.exp (-(a / 2) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).const_mul _
  have hint_f : IntervalIntegrable (fun x : ℝ ↦ x ^ (2 * m) * Real.exp (-a * x ^ 2)) volume
      (-δ) δ := (by fun_prop : Continuous fun x : ℝ ↦ x ^ (2 * m) * Real.exp (-a * x ^ 2))
    |>.intervalIntegrable (-δ) δ
  calc ∫ x in (-δ)..δ, x ^ (2 * m) * Real.exp (-a * x ^ 2)
      ≤ ∫ x in (-δ)..δ, ((2 : ℝ) ^ m * (m.factorial : ℝ) / a ^ m) *
          Real.exp (-(a / 2) * x ^ 2) :=
        intervalIntegral.integral_mono_on (by linarith) hint_f hint_g.intervalIntegrable
          fun x _ ↦ pow_two_mul_exp_neg_le m ha x
    _ = ∫ x in Set.Ioc (-δ) δ, ((2 : ℝ) ^ m * (m.factorial : ℝ) / a ^ m) *
          Real.exp (-(a / 2) * x ^ 2) := intervalIntegral.integral_of_le (by linarith)
    _ ≤ ∫ x : ℝ, ((2 : ℝ) ^ m * (m.factorial : ℝ) / a ^ m) * Real.exp (-(a / 2) * x ^ 2) :=
        setIntegral_le_integral hint_g (ae_of_all _ fun _ ↦ by positivity)
    _ = ((2 : ℝ) ^ m * (m.factorial : ℝ) / a ^ m) * Real.sqrt (2 * Real.pi / a) := by
        rw [integral_const_mul, integral_gaussian (a / 2),
          show Real.pi / (a / 2) = 2 * Real.pi / a by ring]

private lemma integral_Icc_compl_exp_neg_mul_sq_le {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∫ x in (Set.Icc (-δ) δ)ᶜ, Real.exp (-a * x ^ 2) ≤
      (384 / (a ^ 4 * δ ^ 8)) * Real.sqrt (2 * Real.pi / a) := by
  have hint_g : Integrable (fun x : ℝ ↦ (384 / (a ^ 4 * δ ^ 8)) *
      Real.exp (-(a / 2) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).const_mul _
  have hpt : ∀ x ∈ (Set.Icc (-δ) δ)ᶜ,
      Real.exp (-a * x ^ 2) ≤ (384 / (a ^ 4 * δ ^ 8)) * Real.exp (-(a / 2) * x ^ 2) := by
    intro x hx; rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hx
    have hdx : δ ≤ |x| := by
      rcases hx with h | h <;>
        [rw [abs_of_neg (by linarith)]; rw [abs_of_nonneg (by linarith)]] <;> linarith
    have h8 : δ ^ 8 ≤ x ^ 8 := by
      have h := pow_le_pow_left₀ hδ.le hdx 8
      rwa [show |x| ^ 8 = x ^ 8 by
        rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, pow_mul, sq_abs]] at h
    have hpow := pow_two_mul_exp_neg_le 4 ha x
    rw [show (2 : ℕ) * 4 = 8 by rfl, show (2 : ℝ) ^ 4 * ((4 : ℕ).factorial : ℝ) = 384 by
      norm_num [Nat.factorial]] at hpow
    calc Real.exp (-a * x ^ 2) ≤ (x ^ 8 / δ ^ 8) * Real.exp (-a * x ^ 2) :=
          le_mul_of_one_le_left (Real.exp_pos _).le ((one_le_div (pow_pos hδ 8)).mpr h8)
      _ = (1 / δ ^ 8) * (x ^ 8 * Real.exp (-a * x ^ 2)) := by ring
      _ ≤ (1 / δ ^ 8) * ((384 / a ^ 4) * Real.exp (-(a / 2) * x ^ 2)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (384 / (a ^ 4 * δ ^ 8)) * Real.exp (-(a / 2) * x ^ 2) := by ring
  calc ∫ x in (Set.Icc (-δ) δ)ᶜ, Real.exp (-a * x ^ 2)
      ≤ ∫ x in (Set.Icc (-δ) δ)ᶜ, (384 / (a ^ 4 * δ ^ 8)) * Real.exp (-(a / 2) * x ^ 2) :=
        setIntegral_mono_on (integrable_exp_neg_mul_sq ha).integrableOn hint_g.integrableOn
          measurableSet_Icc.compl hpt
    _ ≤ ∫ x : ℝ, (384 / (a ^ 4 * δ ^ 8)) * Real.exp (-(a / 2) * x ^ 2) :=
        setIntegral_le_integral hint_g (ae_of_all _ fun _ ↦ by positivity)
    _ = (384 / (a ^ 4 * δ ^ 8)) * Real.sqrt (2 * Real.pi / a) := by
        rw [integral_const_mul, integral_gaussian (a / 2),
          show Real.pi / (a / 2) = 2 * Real.pi / a by ring]

/-! ### Uniform saddle-point asymptotic and acceptance-probability bounds -/

/-- **Uniform Saddle-Point Asymptotic for Stirling Numbers** (`O((n - k)⁻¹)` uniformly on
`1 ≤ k < n`). -/
theorem exists_stirlingSecond_saddlePoint_relErr_le :
    ∃ C > (0 : ℝ), ∀ n k : ℕ, 1 ≤ k → k < n →
      |(n.stirlingSecond k : ℝ) /
          ((n.factorial : ℝ) / (k.factorial : ℝ) *
            (Real.exp (stirlingSecondSaddlePoint n k) - 1) ^ k /
            (2 * (stirlingSecondSaddlePoint n k) ^ n *
              Real.sqrt (Real.pi * stirlingSecondSaddlePoint n k * (k : ℝ) *
                stirlingSecondH0 (stirlingSecondSaddlePoint n k)))) - 1| ≤
        C / ((n - k : ℕ) : ℝ) := by
  let Δ₀ : ℕ := 10 ^ 32
  obtain ⟨N₀, c_sd, C_sd, hc_sd, hC_sd, h_sd⟩ :=
    exists_smallDiff_saddleRatio_bounds Δ₀ (by norm_num)
  let g_fin : ℕ × ℕ → ℝ := fun p ↦
    if 1 ≤ p.2 ∧ p.2 < p.1 then
      |((p.1.stirlingSecond p.2 : ℝ) / saddleApprox p.1 p.2) - 1| * ((p.1 - p.2 : ℕ) : ℝ)
    else 0
  let S_fin := Finset.range (max N₀ 1) ×ˢ Finset.range (max N₀ 1)
  have hS_ne : S_fin.Nonempty := ⟨(0, 0), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩⟩
  let C_fin := S_fin.sup' hS_ne g_fin + 1
  have hC_fin_pos : 0 < C_fin :=
    lt_of_le_of_lt (Finset.le_sup'_of_le g_fin hS_ne.choose_spec (by
      dsimp only [g_fin]; split_ifs <;> positivity)) (by linarith)
  let C_small := max (|c_sd - 1|) (|C_sd - 1|) * (Δ₀ : ℝ) + 1
  let C_tail : ℝ := (384 * 4000000 ^ 4) * 2000 + 384 * 16 * 2
  obtain ⟨C_win, hC_win_pos, h_win⟩ := exists_ztpCharFun_saddlePoint_window_le
  let C_cent : ℝ := C_win * (1 + 64 + 768)
  let C := max (max C_fin C_small) (2 * (C_tail + C_cent) + 1)
  refine ⟨C, lt_of_lt_of_le hC_fin_pos (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun n k hk hkn ↦ ?_⟩
  change |(n.stirlingSecond k : ℝ) / saddleApprox n k - 1| ≤ C / ((n - k : ℕ) : ℝ)
  have hΔ_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  by_cases hΔ : n - k < Δ₀
  · by_cases hn : n < max N₀ 1
    · have hmem : (n, k) ∈ S_fin :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hn, Finset.mem_range.mpr (lt_trans hkn hn)⟩
      have hle := Finset.le_sup' g_fin hmem
      simp only [g_fin, hk, hkn, and_self, ↓reduceIte] at hle
      exact (le_div_iff₀ hΔ_pos).mpr (hle.trans (by
        have : S_fin.sup' hS_ne g_fin ≤ C_fin := by linarith
        exact this.trans (le_trans (le_max_left _ _) (le_max_left _ _))))
    · push Not at hn
      have hn' : N₀ ≤ n := (Nat.le_max_left N₀ 1).trans hn
      obtain ⟨_, _⟩ := h_sd n k hk hkn hΔ hn'
      have herr : |(n.stirlingSecond k : ℝ) / saddleApprox n k - 1| ≤
          max (|c_sd - 1|) (|C_sd - 1|) :=
        abs_le.mpr ⟨by linarith [neg_abs_le (c_sd - 1), le_max_left (|c_sd - 1|) (|C_sd - 1|)],
          by linarith [le_abs_self (C_sd - 1), le_max_right (|c_sd - 1|) (|C_sd - 1|)]⟩
      have hΔ_le : ((n - k : ℕ) : ℝ) ≤ (Δ₀ : ℝ) := by exact_mod_cast hΔ.le
      refine (le_div_iff₀ hΔ_pos).mpr ?_
      calc |(n.stirlingSecond k : ℝ) / saddleApprox n k - 1| * ((n - k : ℕ) : ℝ)
          ≤ max (|c_sd - 1|) (|C_sd - 1|) * (Δ₀ : ℝ) :=
            mul_le_mul herr hΔ_le hΔ_pos.le (by positivity)
        _ ≤ C_small := by dsimp only [C_small]; linarith
        _ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  · push Not at hΔ; have hΔr : (10 : ℝ) ^ 32 ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hΔ
    set σ2 := saddleVar n k; set ω := stirlingSecondSaddlePoint n k
    have hω_pos : 0 < ω := stirlingSecondSaddlePoint_pos hk hkn
    let r : ℝ≥0 := ProbabilityTheory.ztpMeanInv ((n : ℝ) / (k : ℝ))
    have hω_eq : ω = (r : ℝ) := stirlingSecondSaddlePoint_of_lt hk hkn
    have hr : r ≠ 0 := NNReal.coe_ne_zero.mp (hω_eq ▸ hω_pos.ne')
    have hσ2_lo : ((n - k : ℕ) : ℝ) < σ2 := (saddleVar_bounds hk hkn).1
    have hσ2_ge : (10 : ℝ) ^ 32 ≤ σ2 := hΔr.trans hσ2_lo.le
    have hσ2_pos : 0 < σ2 := by linarith
    have hσ2_eq : σ2 = (k : ℝ) * ProbabilityTheory.ztpVar ω := saddleVar_eq_mul_ztpVar hk hkn
    set t := σ2 ^ ((1 : ℝ) / 24); set δ := 1 / t ^ 9
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hσ2_pos _
    have hδ_pos : 0 < δ := by positivity
    have ht24 : t ^ 24 = σ2 := by
      dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hσ2_pos.le]; norm_num
    have hσ4δ8 : σ2 ^ 4 * δ ^ 8 = σ2 := by
      dsimp only [δ]; rw [← ht24, div_pow, one_pow, ← pow_mul, ← pow_mul]
      field_simp [ht_pos.ne']; ring
    have hδ_pi : δ < Real.pi := by
      have ht3_ge : (10 : ℝ) ^ 4 ≤ t ^ 3 := by
        have hp := Real.rpow_le_rpow (by positivity) hσ2_ge (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [show (10 : ℝ) ^ 32 = ((10 : ℝ) ^ 4) ^ 8 by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num),
          show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at hp
        have ht3 : t ^ 3 = σ2 ^ ((1 : ℝ) / 8) := by
          dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hσ2_pos.le]; norm_num
        linarith only [hp, ht3]
      have hδ1 : δ ≤ 1 / 10 ^ 12 := by
        dsimp only [δ]; rw [show t ^ 9 = (t ^ 3) ^ 3 by ring]
        exact one_div_le_one_div_of_le (by positivity)
          ((by norm_num : (10 : ℝ) ^ 12 = (10 ^ 4) ^ 3) ▸ pow_le_pow_left₀ (by positivity) ht3_ge 3)
      linarith [Real.pi_gt_three]
    let f : ℝ → ℝ := fun θ ↦
      (Complex.exp (-((n : ℂ) * θ * Complex.I)) * (ProbabilityTheory.ztpCharFun r θ) ^ k).re
    let g : ℝ → ℝ := fun θ ↦ Real.exp (-(σ2 / 2) * θ ^ 2)
    have hf_cont : Continuous f := by
      dsimp only [f]; refine Complex.continuous_re.comp ((Continuous.mul ?_ ?_))
      · fun_prop
      · refine Continuous.pow ?_ k
        have hce : Continuous (fun θ : ℝ ↦ ProbabilityTheory.ztpCharFun r θ) := by
          have : (fun θ : ℝ ↦ ProbabilityTheory.ztpCharFun r θ) = fun θ : ℝ ↦
              (Complex.exp ((ω : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - 1) /
                (Complex.exp (ω : ℂ) - 1) := by
            ext θ; rw [ProbabilityTheory.ztpCharFun_of_ne_zero hr θ, ← hω_eq]
          rw [this]; fun_prop
        exact hce
    have hg_int : Integrable g volume := integrable_exp_neg_mul_sq (by positivity : 0 < σ2 / 2)
    have hf_eq : (n.stirlingSecond k : ℝ) / saddleApprox n k =
        Real.sqrt (σ2 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f θ := by
      rw [stirlingSecond_div_saddleApprox_eq hk hkn, ztpSumAcceptProb_eq_fourier_integral hk hkn]
      have hsq : Real.sqrt (2 * Real.pi * σ2) * (1 / (2 * Real.pi)) =
          Real.sqrt (σ2 / (2 * Real.pi)) := by
        have hpi_sq : 2 * Real.pi = Real.sqrt (2 * Real.pi) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
        have hsq_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div hσ2_pos.le]
        conv_lhs => rhs; rw [hpi_sq]
        field_simp [hsq_pos.ne']
      have hint_eq : ∫ θ in (-Real.pi)..Real.pi, f θ = ∫ θ in (-Real.pi)..Real.pi,
          (Complex.exp (-((n : ℂ) * θ * Complex.I)) * ((Complex.exp ((ω : ℂ) *
            Complex.exp (θ * Complex.I)) - 1) / (Complex.exp (ω : ℂ) - 1)) ^ k).re := by
        congr 1; ext θ; dsimp only [f]
        rw [ProbabilityTheory.ztpCharFun_of_ne_zero hr θ, ← hω_eq]
      change Real.sqrt (2 * Real.pi * σ2) * _ = _
      rw [← mul_assoc, hsq, ← hint_eq]
    have hgauss_one : Real.sqrt (σ2 / (2 * Real.pi)) * ∫ θ : ℝ, g θ = 1 := by
      have hg_val : ∫ θ : ℝ, g θ = Real.sqrt (2 * Real.pi / σ2) := by
        dsimp only [g]; rw [integral_gaussian (σ2 / 2), show Real.pi / (σ2 / 2) =
          2 * Real.pi / σ2 by ring]
      rw [hg_val, ← Real.sqrt_mul (by positivity),
        show σ2 / (2 * Real.pi) * (2 * Real.pi / σ2) = 1 by
          field_simp [hσ2_pos.ne', Real.pi_pos.ne'], Real.sqrt_one]
    have hsub_int : (∫ θ in (-Real.pi)..Real.pi, f θ) - ∫ θ : ℝ, g θ =
        (∫ θ in (-δ)..δ, (f θ - g θ)) +
          ((∫ θ in Set.Ioc (-Real.pi) Real.pi \ Set.Icc (-δ) δ, f θ) -
            ∫ θ in (Set.Icc (-δ) δ)ᶜ, g θ) := by
      have hIcc_sub : Set.Icc (-δ) δ ⊆ Set.Ioc (-Real.pi) Real.pi := fun x hx ↦
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hf_ioc : IntegrableOn f (Set.Ioc (-Real.pi) Real.pi) :=
        hf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hdisj : Disjoint (Set.Icc (-δ) δ) (Set.Ioc (-Real.pi) Real.pi \ Set.Icc (-δ) δ) :=
        Set.disjoint_iff.mpr fun _ ⟨hx1, hx2⟩ ↦ hx2.2 hx1
      have hunion : Set.Icc (-δ) δ ∪ (Set.Ioc (-Real.pi) Real.pi \ Set.Icc (-δ) δ) =
          Set.Ioc (-Real.pi) Real.pi := by
        ext x; simp only [Set.mem_union, Set.mem_sdiff]
        constructor
        · rintro (hx | ⟨hx, _⟩)
          · exact hIcc_sub hx
          · exact hx
        · intro hx
          by_cases hx0 : x ∈ Set.Icc (-δ) δ
          · exact Or.inl hx0
          · exact Or.inr ⟨hx, hx0⟩
      have hf_split := MeasureTheory.setIntegral_union hdisj
        (measurableSet_Ioc.diff measurableSet_Icc)
        (hf_ioc.mono_set hIcc_sub) (hf_ioc.mono_set Set.sdiff_subset)
      rw [hunion] at hf_split
      have hg_split := MeasureTheory.integral_add_compl (measurableSet_Icc :
        MeasurableSet (Set.Icc (-δ) δ)) hg_int
      have hIcc_f : ∫ θ in Set.Icc (-δ) δ, f θ = ∫ θ in (-δ)..δ, f θ := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
          (by linarith)]
      have hIcc_g : ∫ θ in Set.Icc (-δ) δ, g θ = ∫ θ in (-δ)..δ, g θ := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
          (by linarith)]
      have h_fg : (∫ θ in (-δ)..δ, f θ) - ∫ θ in (-δ)..δ, g θ = ∫ θ in (-δ)..δ, (f θ - g θ) :=
        (intervalIntegral.integral_sub (hf_cont.intervalIntegrable (-δ) δ)
          (hg_int.intervalIntegrable)).symm
      rw [intervalIntegral.integral_of_le (by linarith : -Real.pi ≤ Real.pi), hf_split,
        ← hg_split, hIcc_f, hIcc_g]
      linarith
    have hcent_bd : |∫ θ in (-δ)..δ, (f θ - g θ)| ≤ C_cent / σ2 * Real.sqrt (2 * Real.pi / σ2) := by
      have hint_fg : IntervalIntegrable (fun θ ↦ f θ - g θ) volume (-δ) δ :=
        (hf_cont.intervalIntegrable (-δ) δ).sub hg_int.intervalIntegrable
      let M : ℝ → ℝ := fun θ ↦ C_win * Real.exp (-(σ2 / 2) * θ ^ 2) *
        (1 / σ2 + σ2 * θ ^ 4 + σ2 ^ 2 * θ ^ 6)
      have hM_int : IntervalIntegrable M volume (-δ) δ :=
        (by fun_prop : Continuous M).intervalIntegrable (-δ) δ
      have hδ_eq : δ = σ2 ^ (-(3 : ℝ) / 8) := by
        dsimp only [δ, t]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hσ2_pos.le, one_div, ← Real.rpow_neg hσ2_pos.le]
        norm_num
      have hpt : ∀ θ ∈ Set.Icc (-δ) δ, ‖f θ - g θ‖ ≤ M θ := fun θ hθ ↦ by
        rw [Real.norm_eq_abs]
        exact h_win hk hkn ((abs_le.mpr hθ).trans_eq hδ_eq)
      have h1 : |∫ θ in (-δ)..δ, (f θ - g θ)| ≤ ∫ θ in (-δ)..δ, M θ := by
        calc |∫ θ in (-δ)..δ, (f θ - g θ)|
            = ‖∫ θ in (-δ)..δ, (f θ - g θ)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ θ in (-δ)..δ, ‖f θ - g θ‖ := intervalIntegral.norm_integral_le_integral_norm
              (by linarith)
          _ ≤ ∫ θ in (-δ)..δ, M θ := intervalIntegral.integral_mono_on (by linarith)
              hint_fg.norm hM_int hpt
      have hM_eq : ∫ θ in (-δ)..δ, M θ =
          (C_win / σ2) * (∫ θ in (-δ)..δ, Real.exp (-(σ2 / 2) * θ ^ 2)) +
          (C_win * σ2) * (∫ θ in (-δ)..δ, θ ^ 4 * Real.exp (-(σ2 / 2) * θ ^ 2)) +
          (C_win * σ2 ^ 2) * (∫ θ in (-δ)..δ, θ ^ 6 * Real.exp (-(σ2 / 2) * θ ^ 2)) := by
        have hM_rw : M = fun θ ↦ (C_win / σ2) * Real.exp (-(σ2 / 2) * θ ^ 2) +
            (C_win * σ2) * (θ ^ 4 * Real.exp (-(σ2 / 2) * θ ^ 2)) +
            (C_win * σ2 ^ 2) * (θ ^ 6 * Real.exp (-(σ2 / 2) * θ ^ 2)) := by
          ext θ; dsimp only [M]; ring
        have hi0 : IntervalIntegrable (fun θ : ℝ ↦ (C_win / σ2) * Real.exp (-(σ2 / 2) * θ ^ 2))
            volume (-δ) δ := (hg_int.const_mul _).intervalIntegrable
        have hi4' : IntervalIntegrable
            (fun θ : ℝ ↦ (C_win * σ2) * (θ ^ 4 * Real.exp (-(σ2 / 2) * θ ^ 2)))
            volume (-δ) δ :=
          (by fun_prop : Continuous _).intervalIntegrable (-δ) δ
        have hi6' : IntervalIntegrable
            (fun θ : ℝ ↦ (C_win * σ2 ^ 2) * (θ ^ 6 * Real.exp (-(σ2 / 2) * θ ^ 2)))
            volume (-δ) δ :=
          (by fun_prop : Continuous _).intervalIntegrable (-δ) δ
        rw [hM_rw, intervalIntegral.integral_add (hi0.add hi4') hi6',
          intervalIntegral.integral_add hi0 hi4', intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hI0 : ∫ θ in (-δ)..δ, Real.exp (-(σ2 / 2) * θ ^ 2) ≤ Real.sqrt (2 * Real.pi / σ2) := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        calc ∫ θ in Set.Ioc (-δ) δ, Real.exp (-(σ2 / 2) * θ ^ 2)
            ≤ ∫ θ : ℝ, Real.exp (-(σ2 / 2) * θ ^ 2) :=
              setIntegral_le_integral hg_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
          _ = Real.sqrt (2 * Real.pi / σ2) := by
              rw [integral_gaussian (σ2 / 2), show Real.pi / (σ2 / 2) = 2 * Real.pi / σ2 by ring]
      have hI4 := integral_pow_two_mul_exp_neg_le 2 (by positivity : 0 < σ2 / 2) hδ_pos.le
      have hI6 := integral_pow_two_mul_exp_neg_le 3 (by positivity : 0 < σ2 / 2) hδ_pos.le
      have hsq2 : Real.sqrt (2 * Real.pi / (σ2 / 2)) ≤ 2 * Real.sqrt (2 * Real.pi / σ2) := by
        rw [show 2 * Real.pi / (σ2 / 2) = 2 * (2 * Real.pi / σ2) by ring,
          Real.sqrt_mul (by norm_num)]
        have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      have hI4' : ∫ θ in (-δ)..δ, θ ^ 4 * Real.exp (-(σ2 / 2) * θ ^ 2) ≤
          64 / σ2 ^ 2 * Real.sqrt (2 * Real.pi / σ2) := by
        rw [show (2 : ℕ) * 2 = 4 by rfl, show (2 : ℝ) ^ 2 * ((2 : ℕ).factorial : ℝ) /
          (σ2 / 2) ^ 2 = 32 / σ2 ^ 2 by norm_num [Nat.factorial]; ring] at hI4
        calc _ ≤ 32 / σ2 ^ 2 * Real.sqrt (2 * Real.pi / (σ2 / 2)) := hI4
          _ ≤ 32 / σ2 ^ 2 * (2 * Real.sqrt (2 * Real.pi / σ2)) :=
              mul_le_mul_of_nonneg_left hsq2 (by positivity)
          _ = 64 / σ2 ^ 2 * Real.sqrt (2 * Real.pi / σ2) := by ring
      have hI6' : ∫ θ in (-δ)..δ, θ ^ 6 * Real.exp (-(σ2 / 2) * θ ^ 2) ≤
          768 / σ2 ^ 3 * Real.sqrt (2 * Real.pi / σ2) := by
        rw [show (2 : ℕ) * 3 = 6 by rfl, show (2 : ℝ) ^ 3 * ((3 : ℕ).factorial : ℝ) /
          (σ2 / 2) ^ 3 = 384 / σ2 ^ 3 by norm_num [Nat.factorial]; ring] at hI6
        calc _ ≤ 384 / σ2 ^ 3 * Real.sqrt (2 * Real.pi / (σ2 / 2)) := hI6
          _ ≤ 384 / σ2 ^ 3 * (2 * Real.sqrt (2 * Real.pi / σ2)) :=
              mul_le_mul_of_nonneg_left hsq2 (by positivity)
          _ = 768 / σ2 ^ 3 * Real.sqrt (2 * Real.pi / σ2) := by ring
      rw [hM_eq] at h1
      calc |∫ θ in (-δ)..δ, (f θ - g θ)|
          ≤ (C_win / σ2) * (∫ θ in (-δ)..δ, Real.exp (-(σ2 / 2) * θ ^ 2)) +
              (C_win * σ2) * (∫ θ in (-δ)..δ, θ ^ 4 * Real.exp (-(σ2 / 2) * θ ^ 2)) +
              (C_win * σ2 ^ 2) * (∫ θ in (-δ)..δ, θ ^ 6 * Real.exp (-(σ2 / 2) * θ ^ 2)) := h1
        _ ≤ (C_win / σ2) * Real.sqrt (2 * Real.pi / σ2) +
              (C_win * σ2) * (64 / σ2 ^ 2 * Real.sqrt (2 * Real.pi / σ2)) +
              (C_win * σ2 ^ 2) * (768 / σ2 ^ 3 * Real.sqrt (2 * Real.pi / σ2)) := by
            gcongr
        _ = C_cent / σ2 * Real.sqrt (2 * Real.pi / σ2) := by
            dsimp only [C_cent]; field_simp [hσ2_pos.ne']
    have htail_f : |∫ θ in Set.Ioc (-Real.pi) Real.pi \ Set.Icc (-δ) δ, f θ| ≤
        (384 * 4000000 ^ 4 * 2000 / σ2) * Real.sqrt (2 * Real.pi / σ2) := by
      set a₀ := (1 / 4000000 : ℝ) * σ2
      have ha₀_pos : 0 < a₀ := by positivity
      have ha₀_int := integrable_exp_neg_mul_sq ha₀_pos
      have hpt : ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi \ Set.Icc (-δ) δ,
          ‖f θ‖ ≤ Real.exp (-a₀ * θ ^ 2) := fun θ hθ ↦ by
        have hθ_pi : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.1.le, hθ.1.2⟩
        have hcf := ProbabilityTheory.norm_ztpCharFun_le r hθ_pi
        rw [Real.norm_eq_abs]; dsimp only [f]
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, show -((n : ℂ) * (θ : ℂ) * Complex.I) =
            ((-(n * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow]
        calc ‖ProbabilityTheory.ztpCharFun r θ‖ ^ k
            ≤ (Real.exp (-(1 / 4000000 : ℝ) * ProbabilityTheory.ztpVar (r : ℝ) * θ ^ 2)) ^ k :=
              pow_le_pow_left₀ (norm_nonneg _) hcf k
          _ = Real.exp (-a₀ * θ ^ 2) := by
              rw [← Real.exp_nat_mul]; congr 1
              dsimp only [a₀]; rw [hσ2_eq, hω_eq]; ring
      have hsub_compl : Set.Ioc (-Real.pi) Real.pi \ Set.Icc (-δ) δ ⊆ (Set.Icc (-δ) δ)ᶜ :=
        fun _ hx ↦ hx.2
      have hI := integral_Icc_compl_exp_neg_mul_sq_le ha₀_pos hδ_pos
      have ha₀_4δ8 : a₀ ^ 4 * δ ^ 8 = σ2 / 4000000 ^ 4 := by
        dsimp only [a₀]; rw [mul_pow, mul_assoc, hσ4δ8]; ring
      have hsq_a₀ : Real.sqrt (2 * Real.pi / a₀) = 2000 * Real.sqrt (2 * Real.pi / σ2) := by
        dsimp only [a₀]; rw [show 2 * Real.pi / (1 / 4000000 * σ2) =
          4000000 * (2 * Real.pi / σ2) by ring, Real.sqrt_mul (by norm_num),
          show Real.sqrt 4000000 = 2000 by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2000)]; norm_num]
      rw [ha₀_4δ8, hsq_a₀,
        show (384 : ℝ) / (σ2 / 4000000 ^ 4) * (2000 * Real.sqrt (2 * Real.pi / σ2)) =
          (384 * 4000000 ^ 4 * 2000 / σ2) * Real.sqrt (2 * Real.pi / σ2) by ring] at hI
      calc |∫ θ in Set.Ioc (-Real.pi) Real.pi \ Set.Icc (-δ) δ, f θ|
          = ‖∫ θ in Set.Ioc (-Real.pi) Real.pi \ Set.Icc (-δ) δ, f θ‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ θ in Set.Ioc (-Real.pi) Real.pi \ Set.Icc (-δ) δ, Real.exp (-a₀ * θ ^ 2) :=
            MeasureTheory.norm_integral_le_of_norm_le ha₀_int.integrableOn
              (MeasureTheory.ae_restrict_of_forall_mem (measurableSet_Ioc.diff measurableSet_Icc)
                hpt)
        _ ≤ ∫ θ in (Set.Icc (-δ) δ)ᶜ, Real.exp (-a₀ * θ ^ 2) :=
            setIntegral_mono_set ha₀_int.integrableOn (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
              (Filter.Eventually.of_forall hsub_compl)
        _ ≤ (384 * 4000000 ^ 4 * 2000 / σ2) * Real.sqrt (2 * Real.pi / σ2) := hI
    have htail_g : |∫ θ in (Set.Icc (-δ) δ)ᶜ, g θ| ≤
        (384 * 16 * 2 / σ2) * Real.sqrt (2 * Real.pi / σ2) := by
      have hI := integral_Icc_compl_exp_neg_mul_sq_le (by positivity : 0 < σ2 / 2) hδ_pos
      have hpow : (σ2 / 2) ^ 4 * δ ^ 8 = σ2 / 16 := by
        rw [div_pow, div_mul_eq_mul_div, hσ4δ8]; norm_num
      have hsq2 : Real.sqrt (2 * Real.pi / (σ2 / 2)) ≤ 2 * Real.sqrt (2 * Real.pi / σ2) := by
        rw [show 2 * Real.pi / (σ2 / 2) = 2 * (2 * Real.pi / σ2) by ring,
          Real.sqrt_mul (by norm_num)]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
          (Real.sqrt_nonneg _)
      rw [hpow] at hI
      rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Icc.compl fun _ _ ↦ (Real.exp_pos _).le)]
      calc ∫ θ in (Set.Icc (-δ) δ)ᶜ, g θ
          ≤ (384 / (σ2 / 16)) * Real.sqrt (2 * Real.pi / (σ2 / 2)) := hI
        _ ≤ (384 / (σ2 / 16)) * (2 * Real.sqrt (2 * Real.pi / σ2)) :=
            mul_le_mul_of_nonneg_left hsq2 (by positivity)
        _ = (384 * 16 * 2 / σ2) * Real.sqrt (2 * Real.pi / σ2) := by ring
    have h_diff_eq : (n.stirlingSecond k : ℝ) / saddleApprox n k - 1 =
        Real.sqrt (σ2 / (2 * Real.pi)) *
          ((∫ θ in (-Real.pi)..Real.pi, f θ) - ∫ θ : ℝ, g θ) := by
      rw [hf_eq, ← hgauss_one, ← mul_sub]
    have hsq_prod : Real.sqrt (σ2 / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / σ2) = 1 := by
      rw [← Real.sqrt_mul (by positivity),
        show σ2 / (2 * Real.pi) * (2 * Real.pi / σ2) = 1 by
          field_simp [hσ2_pos.ne', Real.pi_pos.ne'], Real.sqrt_one]
    have h_tot_err : |(n.stirlingSecond k : ℝ) / saddleApprox n k - 1| ≤
        (C_tail + C_cent) / σ2 := by
      rw [h_diff_eq, hsub_int, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have htri : |(∫ θ in (-δ)..δ, (f θ - g θ)) +
            ((∫ θ in Set.Ioc (-Real.pi) Real.pi \ Set.Icc (-δ) δ, f θ) -
              ∫ θ in (Set.Icc (-δ) δ)ᶜ, g θ)| ≤
          |∫ θ in (-δ)..δ, (f θ - g θ)| +
            (|∫ θ in Set.Ioc (-Real.pi) Real.pi \ Set.Icc (-δ) δ, f θ| +
              |∫ θ in (Set.Icc (-δ) δ)ᶜ, g θ|) := by
        have h1 := abs_add_le (∫ θ in (-δ)..δ, (f θ - g θ))
          ((∫ θ in Set.Ioc (-Real.pi) Real.pi \ Set.Icc (-δ) δ, f θ) -
            ∫ θ in (Set.Icc (-δ) δ)ᶜ, g θ)
        have h2 := abs_sub (∫ θ in Set.Ioc (-Real.pi) Real.pi \ Set.Icc (-δ) δ, f θ)
          (∫ θ in (Set.Icc (-δ) δ)ᶜ, g θ)
        linarith only [h1, h2]
      have htail_sum : |∫ θ in Set.Ioc (-Real.pi) Real.pi \ Set.Icc (-δ) δ, f θ| +
            |∫ θ in (Set.Icc (-δ) δ)ᶜ, g θ| ≤
          ((384 * 4000000 ^ 4 * 2000 + 384 * 16 * 2) / σ2) * Real.sqrt (2 * Real.pi / σ2) := by
        have hrw :
            (384 * 4000000 ^ 4 * 2000 / σ2) * Real.sqrt (2 * Real.pi / σ2) +
              (384 * 16 * 2 / σ2) * Real.sqrt (2 * Real.pi / σ2) =
            ((384 * 4000000 ^ 4 * 2000 + 384 * 16 * 2) / σ2) * Real.sqrt (2 * Real.pi / σ2) := by
          ring
        linarith only [htail_f, htail_g, hrw]
      have hsum_all : |(∫ θ in (-δ)..δ, (f θ - g θ)) +
            ((∫ θ in Set.Ioc (-Real.pi) Real.pi \ Set.Icc (-δ) δ, f θ) -
              ∫ θ in (Set.Icc (-δ) δ)ᶜ, g θ)| ≤
          ((C_tail + C_cent) / σ2) * Real.sqrt (2 * Real.pi / σ2) := by
        have htail_eq : (384 * 4000000 ^ 4) * 2000 + 384 * 16 * 2 = C_tail := rfl
        rw [htail_eq] at htail_sum
        calc |(∫ θ in (-δ)..δ, (f θ - g θ)) +
              ((∫ θ in Set.Ioc (-Real.pi) Real.pi \ Set.Icc (-δ) δ, f θ) -
                ∫ θ in (Set.Icc (-δ) δ)ᶜ, g θ)|
            ≤ |∫ θ in (-δ)..δ, (f θ - g θ)| +
                (|∫ θ in Set.Ioc (-Real.pi) Real.pi \ Set.Icc (-δ) δ, f θ| +
                  |∫ θ in (Set.Icc (-δ) δ)ᶜ, g θ|) := htri
          _ ≤ C_cent / σ2 * Real.sqrt (2 * Real.pi / σ2) +
                (C_tail / σ2) * Real.sqrt (2 * Real.pi / σ2) := by
              linarith only [hcent_bd, htail_sum]
          _ = ((C_tail + C_cent) / σ2) * Real.sqrt (2 * Real.pi / σ2) := by ring
      calc Real.sqrt (σ2 / (2 * Real.pi)) *
            |(∫ θ in (-δ)..δ, (f θ - g θ)) +
              ((∫ θ in Set.Ioc (-Real.pi) Real.pi \ Set.Icc (-δ) δ, f θ) -
                ∫ θ in (Set.Icc (-δ) δ)ᶜ, g θ)|
          ≤ Real.sqrt (σ2 / (2 * Real.pi)) *
            (((C_tail + C_cent) / σ2) * Real.sqrt (2 * Real.pi / σ2)) :=
            mul_le_mul_of_nonneg_left hsum_all (Real.sqrt_nonneg _)
        _ = ((C_tail + C_cent) / σ2) *
            (Real.sqrt (σ2 / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / σ2)) := by ring
        _ = (C_tail + C_cent) / σ2 := by rw [hsq_prod, mul_one]
    have hσ_div : (C_tail + C_cent) / σ2 ≤ C / ((n - k : ℕ) : ℝ) := by
      have hC_nn : 0 ≤ C_tail + C_cent := by dsimp only [C_tail, C_cent]; positivity
      calc (C_tail + C_cent) / σ2 ≤ (C_tail + C_cent) / ((n - k : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left hC_nn hΔ_pos hσ2_lo.le
        _ ≤ C / ((n - k : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right
              (le_trans (by linarith only [hC_nn]) (le_max_right _ _)) hΔ_pos.le
    exact h_tot_err.trans hσ_div

/-- **Uniform Two-Sided Bounds for `ztpSumAcceptProb`** (`c / √(n - k) ≤ a(n, k) ≤ C / √(n - k)`
for all `1 ≤ k < n`). -/
theorem exists_ztpSumAcceptProb_bounds :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n k : ℕ, 1 ≤ k → k < n →
      c / Real.sqrt ((n - k : ℕ) : ℝ) ≤ ztpSumAcceptProb n k ∧
        ztpSumAcceptProb n k ≤ C / Real.sqrt ((n - k : ℕ) : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_stirlingSecond_saddlePoint_relErr_le
  let Δ₁ : ℕ := Nat.ceil (2 * C₀) + 1
  obtain ⟨N₁, c_sd, _, hc_sd, _, h_sd⟩ :=
    exists_smallDiff_saddleRatio_bounds Δ₁ (by omega)
  let g_fin : ℕ × ℕ → ℝ := fun p ↦
    if 1 ≤ p.2 ∧ p.2 < p.1 then ztpSumAcceptProb p.1 p.2 * Real.sqrt ((p.1 - p.2 : ℕ) : ℝ)
    else 1
  let S_fin := Finset.range (max N₁ 1) ×ˢ Finset.range (max N₁ 1)
  have hS_ne : S_fin.Nonempty := ⟨(0, 0), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩⟩
  let c_fin := S_fin.inf' hS_ne g_fin
  have hc_fin_pos : 0 < c_fin := (Finset.lt_inf'_iff hS_ne).mpr fun p _ ↦ by
    dsimp only [g_fin]; split_ifs with hp
    · have hsq_pos : 0 < Real.sqrt ((p.1 - p.2 : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < p.1 - p.2))
      have ha_pos : 0 < ztpSumAcceptProb p.1 p.2 := by
        rw [ztpSumAcceptProb_eq_stirlingSecond hp.1 hp.2]
        have hω := stirlingSecondSaddlePoint_pos hp.1 hp.2
        have hden : 0 < Real.exp (stirlingSecondSaddlePoint p.1 p.2) - 1 := by
          linarith [Real.add_one_lt_exp hω.ne']
        have hS : (0 : ℝ) < (p.1.stirlingSecond p.2 : ℝ) := by
          exact_mod_cast stirlingSecond_pos_of_le hp.1 hp.2.le
        positivity
      exact mul_pos ha_pos hsq_pos
    · norm_num
  let c := min (min (1 / (2 * Real.sqrt (4 * Real.pi))) (c_sd / Real.sqrt (4 * Real.pi))) c_fin
  let C := max c ((1 + C₀) / Real.sqrt (2 * Real.pi))
  refine ⟨c, C, lt_min (lt_min (by positivity) (by positivity)) hc_fin_pos, le_max_left _ _,
    fun n k hk hkn ↦ ?_⟩
  have hΔ_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have hsq_Δ : 0 < Real.sqrt ((n - k : ℕ) : ℝ) := Real.sqrt_pos.mpr hΔ_pos
  have hvar := saddleVar_bounds hk hkn
  have hσ_pos := saddleVar_pos hk hkn
  have hrel := hC₀ n k hk hkn
  change |(n.stirlingSecond k : ℝ) / saddleApprox n k - 1| ≤ C₀ / ((n - k : ℕ) : ℝ) at hrel
  have ha_eq : ztpSumAcceptProb n k =
      ((n.stirlingSecond k : ℝ) / saddleApprox n k) / Real.sqrt (2 * Real.pi * saddleVar n k) := by
    rw [stirlingSecond_div_saddleApprox_eq hk hkn, mul_div_cancel_left₀ _
      (Real.sqrt_pos.mpr (mul_pos (by positivity) hσ_pos)).ne']
  have hsq_lo : Real.sqrt (2 * Real.pi) * Real.sqrt ((n - k : ℕ) : ℝ) ≤
      Real.sqrt (2 * Real.pi * saddleVar n k) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvar.1.le (by positivity))
  have hsq_hi : Real.sqrt (2 * Real.pi * saddleVar n k) ≤
      Real.sqrt (4 * Real.pi) * Real.sqrt ((n - k : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, hvar.2])
  have hsq_den_pos : 0 < Real.sqrt (2 * Real.pi * saddleVar n k) :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) hσ_pos)
  refine ⟨?_, ?_⟩
  · by_cases hΔ_ge : Δ₁ ≤ n - k
    · have h12 : (1 / 2 : ℝ) ≤ (n.stirlingSecond k : ℝ) / saddleApprox n k := by
        have h1 : C₀ / ((n - k : ℕ) : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hΔ_pos]
          have hceil : 2 * C₀ ≤ ((n - k : ℕ) : ℝ) := (Nat.le_ceil _).trans
            (by exact_mod_cast (by omega : Nat.ceil (2 * C₀) ≤ n - k))
          linarith
        linarith [(abs_sub_le_iff.mp hrel).2]
      have hc1 : c ≤ 1 / (2 * Real.sqrt (4 * Real.pi)) :=
        (min_le_left _ _).trans (min_le_left _ _)
      calc c / Real.sqrt ((n - k : ℕ) : ℝ)
          ≤ (1 / (2 * Real.sqrt (4 * Real.pi))) / Real.sqrt ((n - k : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hc1 hsq_Δ.le
        _ = (1 / 2 : ℝ) / (Real.sqrt (4 * Real.pi) * Real.sqrt ((n - k : ℕ) : ℝ)) := by ring
        _ ≤ ((n.stirlingSecond k : ℝ) / saddleApprox n k) /
              Real.sqrt (2 * Real.pi * saddleVar n k) :=
            div_le_div₀ (by positivity) h12 hsq_den_pos hsq_hi
        _ = ztpSumAcceptProb n k := ha_eq.symm
    · push Not at hΔ_ge
      by_cases hn : max N₁ 1 ≤ n
      · have hn' : N₁ ≤ n := (Nat.le_max_left N₁ 1).trans hn
        have hlo := (h_sd n k hk hkn hΔ_ge hn').1
        have hc2 : c ≤ c_sd / Real.sqrt (4 * Real.pi) :=
          (min_le_left _ _).trans (min_le_right _ _)
        calc c / Real.sqrt ((n - k : ℕ) : ℝ)
            ≤ (c_sd / Real.sqrt (4 * Real.pi)) / Real.sqrt ((n - k : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hc2 hsq_Δ.le
          _ = c_sd / (Real.sqrt (4 * Real.pi) * Real.sqrt ((n - k : ℕ) : ℝ)) := by ring
          _ ≤ ((n.stirlingSecond k : ℝ) / saddleApprox n k) /
                Real.sqrt (2 * Real.pi * saddleVar n k) :=
              div_le_div₀ (div_nonneg (Nat.cast_nonneg _) (saddleApprox_pos hk hkn).le)
                hlo hsq_den_pos hsq_hi
          _ = ztpSumAcceptProb n k := ha_eq.symm
      · push Not at hn
        have hmem : (n, k) ∈ S_fin := Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
        have hinf := Finset.inf'_le g_fin hmem
        simp only [g_fin, hk, hkn, and_self, ↓reduceIte] at hinf
        exact (div_le_iff₀ hsq_Δ).mpr ((min_le_right _ _).trans hinf)
  · have hratio_hi : (n.stirlingSecond k : ℝ) / saddleApprox n k ≤ 1 + C₀ := by
      have h1 : C₀ / ((n - k : ℕ) : ℝ) ≤ C₀ :=
        _root_.div_le_self hC₀_pos.le (by exact_mod_cast (by omega : 1 ≤ n - k) :
          (1 : ℝ) ≤ ((n - k : ℕ) : ℝ))
      linarith [(abs_sub_le_iff.mp hrel).1]
    rw [ha_eq]
    calc ((n.stirlingSecond k : ℝ) / saddleApprox n k) / Real.sqrt (2 * Real.pi * saddleVar n k)
        ≤ (1 + C₀) / (Real.sqrt (2 * Real.pi) * Real.sqrt ((n - k : ℕ) : ℝ)) :=
          div_le_div₀ (by positivity) hratio_hi (by positivity) hsq_lo
      _ = ((1 + C₀) / Real.sqrt (2 * Real.pi)) / Real.sqrt ((n - k : ℕ) : ℝ) := by ring
      _ ≤ C / Real.sqrt ((n - k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (le_max_right _ _) hsq_Δ.le

end Nat
