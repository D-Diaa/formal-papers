module

public import PaperLib.Combinatorics.Words.MultivariateGrowth
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Directional Growth of the Binary Free Monoid and Shannon Entropy

Following Jean-François Quint's cone growth indicatrice construction (2002) and Rostislav
Grigorchuk and Jean-François Quint, *Directional counting for regular languages* (preprint, 2023),
this module establishes the exact multivariate directional growth indicatrice, real-analyticity
and smoothness on both the positive orthant and the open probability simplex, and two-sided
irrational-direction bounded-neighborhood asymptotics for the full binary language
`(⊤ : Language (Fin 2))`:

1. **Binary Shannon entropy on the open probability simplex**:
   `Language.binaryEntropySimplex` on `Set.Ioo (0 : ℝ) 1`, together with real-analyticity
   (`Language.analyticOnNhd_binaryEntropySimplex`,
   `Language.analyticOnNhd_exp_binaryEntropySimplex`) and `ContDiffOn ℝ n` smoothness
   (`Language.contDiffOn_binaryEntropySimplex`, `Language.contDiffOn_exp_binaryEntropySimplex`).
2. **Exact directional growth indicatrice of the binary free monoid**:
   `Language.langGrowthIndicatrice_top_fin2` and `Language.langGrowthIndicatrice_top_fin2_simplex`
   identifying `ψ_⊤(r₀, r₁) = (r₀ + r₁) log (r₀ + r₁) - r₀ log r₀ - r₁ log r₁` on
   `posOrthant (Fin 2)` and `ψ_⊤(p, 1 - p) = binaryEntropySimplex p` for `p ∈ Set.Ioo 0 1`.
3. **Analytic directional growth exponent and irrational-direction neighborhood asymptotics**:
   `Language.hasAnalyticGrowthExponent_top_fin2`,
   `Language.analyticOnNhd_langGrowthExponent_top_fin2_simplex`,
   `Language.contDiffOn_langGrowthExponent_top_fin2_simplex`, and
   `Language.hasIrrationalNeighborhoodAsymptotic_top_fin2`, proved via non-asymptotic Stirling
   bounds and Gaussian-quadratic large-deviation estimates.

## Main declarations

* `Language.binaryEntropySimplex`, `Language.binaryEntropySimplex_def`,
  `Language.analyticOnNhd_binaryEntropySimplex`, `Language.contDiffOn_binaryEntropySimplex`,
  `Language.analyticOnNhd_exp_binaryEntropySimplex`,
  `Language.contDiffOn_exp_binaryEntropySimplex`:
  binary Shannon entropy and its real-analyticity and smoothness on `Set.Ioo 0 1`.
* `Language.langGrowthIndicatrice_top_fin2`, `Language.langGrowthIndicatrice_top_fin2_simplex`:
  closed-form Shannon-entropy evaluation of the directional growth indicatrice of
  `(⊤ : Language (Fin 2))`.
* `Language.hasAnalyticGrowthExponent_top_fin2`,
  `Language.analyticOnNhd_langGrowthExponent_top_fin2_simplex`,
  `Language.contDiffOn_langGrowthExponent_top_fin2_simplex`,
  `Language.hasIrrationalNeighborhoodAsymptotic_top_fin2`:
  real-analytic directional growth exponent and irrational-direction bounded-neighborhood
  asymptotics for `(⊤ : Language (Fin 2))`.
-/

namespace Language

open Filter MeasureTheory Topology
open scoped ENNReal NNReal Pointwise

/-! ### 1. Binary Shannon Entropy and Analyticity on the Open Simplex -/

section BinaryEntropy

/-- Binary Shannon entropy `-p * log p - (1 - p) * log (1 - p)` on `(0, 1)`. -/
@[expose] public noncomputable def binaryEntropySimplex (p : ℝ) : ℝ :=
  -p * Real.log p - (1 - p) * Real.log (1 - p)

public theorem binaryEntropySimplex_def (p : ℝ) :
    binaryEntropySimplex p = -p * Real.log p - (1 - p) * Real.log (1 - p) := rfl

private lemma binaryEntropySimplex_nonneg {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ binaryEntropySimplex p := by
  rw [binaryEntropySimplex_def]
  have h1 : Real.log p ≤ 0 := Real.log_nonpos hp.1.le hp.2.le
  have h2 : Real.log (1 - p) ≤ 0 := Real.log_nonpos (sub_nonneg.mpr hp.2.le) (by linarith [hp.1])
  nlinarith [hp.1, hp.2]

/-- The binary Shannon entropy `binaryEntropySimplex` is real-analytic on `Set.Ioo 0 1`. -/
public theorem analyticOnNhd_binaryEntropySimplex :
    AnalyticOnNhd ℝ binaryEntropySimplex (Set.Ioo 0 1) := by
  have hid : AnalyticOnNhd ℝ (fun p : ℝ ↦ p) (Set.Ioo 0 1) :=
    (ContinuousLinearMap.id ℝ ℝ).analyticOnNhd _
  have h1sub : AnalyticOnNhd ℝ (fun p : ℝ ↦ 1 - p) (Set.Ioo 0 1) :=
    analyticOnNhd_const.sub hid
  have hlog1 : AnalyticOnNhd ℝ (fun p : ℝ ↦ Real.log p) (Set.Ioo 0 1) :=
    analyticOnNhd_log.comp hid fun _ hp ↦ hp.1
  have hlog2 : AnalyticOnNhd ℝ (fun p : ℝ ↦ Real.log (1 - p)) (Set.Ioo 0 1) :=
    analyticOnNhd_log.comp h1sub fun _ hp ↦ sub_pos.mpr hp.2
  exact (hid.neg.mul hlog1).sub (h1sub.mul hlog2)

/-- The binary Shannon entropy `binaryEntropySimplex` is `ContDiffOn ℝ n` on `Set.Ioo 0 1` for
every smoothness order `n : WithTop ℕ∞`. -/
public theorem contDiffOn_binaryEntropySimplex (n : WithTop ℕ∞) :
    ContDiffOn ℝ n binaryEntropySimplex (Set.Ioo 0 1) :=
  analyticOnNhd_binaryEntropySimplex.contDiffOn_of_completeSpace

/-- The exponential of binary Shannon entropy `p ↦ exp (binaryEntropySimplex p)` is real-analytic
on `Set.Ioo 0 1`. -/
public theorem analyticOnNhd_exp_binaryEntropySimplex :
    AnalyticOnNhd ℝ (fun p ↦ Real.exp (binaryEntropySimplex p)) (Set.Ioo 0 1) :=
  analyticOnNhd_binaryEntropySimplex.rexp

/-- The exponential of binary Shannon entropy is `ContDiffOn ℝ n` on `Set.Ioo 0 1` for every
smoothness order `n : WithTop ℕ∞`. -/
public theorem contDiffOn_exp_binaryEntropySimplex (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun p ↦ Real.exp (binaryEntropySimplex p)) (Set.Ioo 0 1) :=
  analyticOnNhd_exp_binaryEntropySimplex.contDiffOn_of_completeSpace

end BinaryEntropy

/-! ### 2. Non-Asymptotic Stirling Bounds and Binomial Entropy Estimates -/

section StirlingBinomial

private lemma choose_mul_pow_le_one (a b : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y = 1) :
    (Nat.choose (a + b) a : ℝ) * x ^ a * y ^ b ≤ 1 := by
  have hsum := add_pow x y (a + b)
  rw [hxy, one_pow] at hsum
  have hle : (Nat.choose (a + b) a : ℝ) * x ^ a * y ^ (a + b - a) ≤
      ∑ m ∈ Finset.range (a + b + 1), x ^ m * y ^ (a + b - m) * (Nat.choose (a + b) m : ℝ) := by
    refine (Finset.single_le_sum (f := fun m ↦ x ^ m * y ^ (a + b - m) * (Nat.choose (a + b) m : ℝ))
      (fun m _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right a b)))).trans_eq' ?_
    ring
  rw [Nat.add_sub_cancel_left] at hle
  linarith

private lemma log_choose_le_entropy (a b : ℕ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 1) :
    Real.log (Nat.choose (a + b) a : ℝ) ≤ -(a : ℝ) * Real.log x - (b : ℝ) * Real.log y := by
  have hch_pos : (0 : ℝ) < (Nat.choose (a + b) a : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right a b))
  have hle := choose_mul_pow_le_one a b hx.le hy.le hxy
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_one, Real.log_mul (by positivity) (by positivity),
    Real.log_mul hch_pos.ne' (by positivity), Real.log_pow, Real.log_pow] at hlog
  linarith

private lemma binary_homog_entropy_eq (r₀ r₁ : ℝ) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) :
    (r₀ + r₁) * binaryEntropySimplex (r₀ / (r₀ + r₁)) =
      (r₀ + r₁) * Real.log (r₀ + r₁) - r₀ * Real.log r₀ - r₁ * Real.log r₁ := by
  have hs : 0 < r₀ + r₁ := add_pos hr₀ hr₁
  have h1sub : 1 - r₀ / (r₀ + r₁) = r₁ / (r₀ + r₁) := by
    field_simp [hs.ne']
    ring
  rw [binaryEntropySimplex_def, h1sub, Real.log_div hr₀.ne' hs.ne', Real.log_div hr₁.ne' hs.ne']
  field_simp [hs.ne']
  ring

private lemma stirling_choose_bounds {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    (√Real.pi / (Real.exp 1 / √2) ^ 2) *
        √(((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ))) *
        p ^ (-(a : ℤ)) * q ^ (-(b : ℤ)) *
        Real.exp (-(((a : ℝ) + (b : ℝ)) *
          ((((a : ℝ) / ((a : ℝ) + (b : ℝ))) - p) ^ 2 / p +
            (((b : ℝ) / ((a : ℝ) + (b : ℝ))) - q) ^ 2 / q))) ≤
      (Nat.choose (a + b) a : ℝ) ∧
    (Nat.choose (a + b) a : ℝ) ≤
      ((Real.exp 1 / √2) / Real.pi) *
        √(((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ))) *
        p ^ (-(a : ℤ)) * q ^ (-(b : ℤ)) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hab_pos : (0 : ℝ) < (a : ℝ) + (b : ℝ) := add_pos ha_pos hb_pos
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hst_fact : ∀ n : ℕ, 1 ≤ n →
      (Nat.factorial n : ℝ) =
        Stirling.stirlingSeq n * √(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hden_ne : √(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
    rw [Stirling.stirlingSeq, mul_assoc, div_mul_cancel₀ _ hden_ne]
  have hst_lo : ∀ n : ℕ, 1 ≤ n → √Real.pi ≤ Stirling.stirlingSeq n := fun n hn ↦
    Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hst_hi : ∀ n : ℕ, 1 ≤ n → Stirling.stirlingSeq n ≤ Real.exp 1 / √2 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simpa [Stirling.stirlingSeq_one] using Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  have hchoose_eq : (Nat.choose (a + b) a : ℝ) =
      (Nat.factorial (a + b) : ℝ) / ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial a b
    rw [← Nat.choose_symm_add] at h
    have hcast : (Nat.choose (a + b) a : ℝ) * (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) =
        (Nat.factorial (a + b) : ℝ) := by
      exact_mod_cast h
    exact eq_div_of_mul_eq (by positivity) (by rw [← mul_assoc]; exact hcast)
  have hst_ratio_lo : √Real.pi / (Real.exp 1 / √2) ^ 2 ≤
      Stirling.stirlingSeq (a + b) / (Stirling.stirlingSeq a * Stirling.stirlingSeq b) := by
    refine div_le_div₀ (le_trans (Real.sqrt_pos.mpr Real.pi_pos).le (hst_lo (a + b) (by omega)))
      (hst_lo (a + b) (by omega))
      (mul_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos) (hst_lo a ha))
        (lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos) (hst_lo b hb))) ?_
    rw [sq]
    exact mul_le_mul (hst_hi a ha) (hst_hi b hb)
      (le_trans (Real.sqrt_pos.mpr Real.pi_pos).le (hst_lo b hb)) (by positivity)
  have hst_ratio_hi :
      Stirling.stirlingSeq (a + b) / (Stirling.stirlingSeq a * Stirling.stirlingSeq b) ≤
        (Real.exp 1 / √2) / Real.pi := by
    have hpi_eq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    rw [← hpi_eq]
    refine div_le_div₀ (by positivity) (hst_hi (a + b) (by omega))
      (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr Real.pi_pos))
      (mul_le_mul (hst_lo a ha) (hst_lo b hb) (Real.sqrt_pos.mpr Real.pi_pos).le
        (le_trans (Real.sqrt_pos.mpr Real.pi_pos).le (hst_lo a ha)))
  have hsqrt_eq : √(2 * ((a + b : ℕ) : ℝ)) / (√(2 * (a : ℝ)) * √(2 * (b : ℝ))) =
      √(((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ))) := by
    push_cast
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)]
    have hnum : √(2 * ((a : ℝ) + (b : ℝ))) = √2 * √((a : ℝ) + (b : ℝ)) :=
      Real.sqrt_mul zero_le_two _
    have hden : √(2 * (a : ℝ) * (2 * (b : ℝ))) = √2 * √(2 * (a : ℝ) * (b : ℝ)) := by
      rw [show 2 * (a : ℝ) * (2 * (b : ℝ)) = 2 * (2 * (a : ℝ) * (b : ℝ)) by ring,
        Real.sqrt_mul zero_le_two]
    rw [hnum, hden, mul_div_mul_left _ _ (Real.sqrt_pos.mpr zero_lt_two).ne']
  have hexp_pow : (((a + b : ℕ) : ℝ) / Real.exp 1) ^ (a + b) /
      (((a : ℝ) / Real.exp 1) ^ a * ((b : ℝ) / Real.exp 1) ^ b) =
      (((a : ℝ) + (b : ℝ)) ^ (a + b)) / ((a : ℝ) ^ a * (b : ℝ) ^ b) := by
    push_cast
    rw [div_pow, div_pow, div_pow, pow_add (Real.exp 1) a b]
    field_simp [hexp_pos.ne', ha_pos.ne', hb_pos.ne']
  have hdecomp : (Nat.choose (a + b) a : ℝ) =
      (Stirling.stirlingSeq (a + b) / (Stirling.stirlingSeq a * Stirling.stirlingSeq b)) *
        √(((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ))) *
        (((a : ℝ) + (b : ℝ)) ^ (a + b) / ((a : ℝ) ^ a * (b : ℝ) ^ b)) := by
    rw [hchoose_eq, hst_fact (a + b) (by omega), hst_fact a ha, hst_fact b hb, ← hsqrt_eq,
      ← hexp_pow]
    ring
  let p' : ℝ := (a : ℝ) / ((a : ℝ) + (b : ℝ))
  let q' : ℝ := (b : ℝ) / ((a : ℝ) + (b : ℝ))
  have hp'_pos : 0 < p' := div_pos ha_pos hab_pos
  have hq'_pos : 0 < q' := div_pos hb_pos hab_pos
  have hp'q' : p' + q' = 1 := by
    dsimp only [p', q']
    rw [← add_div, div_self hab_pos.ne']
  have hpow_id : ((a : ℝ) + (b : ℝ)) ^ (a + b) / ((a : ℝ) ^ a * (b : ℝ) ^ b) =
      p ^ (-(a : ℤ)) * q ^ (-(b : ℤ)) *
        Real.exp (-(((a : ℝ) + (b : ℝ)) *
          (p' * Real.log (p' / p) + q' * Real.log (q' / q)))) := by
    have hlog_eq : -(((a : ℝ) + (b : ℝ)) *
        (p' * Real.log (p' / p) + q' * Real.log (q' / q))) =
        (a : ℝ) * Real.log (p / p') + (b : ℝ) * Real.log (q / q') := by
      have ha_eq : ((a : ℝ) + (b : ℝ)) * p' = (a : ℝ) := mul_div_cancel₀ _ hab_pos.ne'
      have hb_eq : ((a : ℝ) + (b : ℝ)) * q' = (b : ℝ) := mul_div_cancel₀ _ hab_pos.ne'
      have hinv1 : Real.log (p' / p) = -Real.log (p / p') := by rw [← Real.log_inv, inv_div]
      have hinv2 : Real.log (q' / q) = -Real.log (q / q') := by rw [← Real.log_inv, inv_div]
      rw [mul_add, ← mul_assoc, ha_eq, ← mul_assoc, hb_eq, hinv1, hinv2]
      ring
    rw [hlog_eq, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (div_pos hp hp'_pos), Real.exp_log (div_pos hq hq'_pos),
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    dsimp only [p', q']
    have hp_div : p / ((a : ℝ) / ((a : ℝ) + (b : ℝ))) = p * ((a : ℝ) + (b : ℝ)) / (a : ℝ) :=
      div_div_eq_mul_div p _ _
    have hq_div : q / ((b : ℝ) / ((a : ℝ) + (b : ℝ))) = q * ((a : ℝ) + (b : ℝ)) / (b : ℝ) :=
      div_div_eq_mul_div q _ _
    rw [hp_div, hq_div, div_pow, div_pow, mul_pow, mul_pow, pow_add]
    field_simp [hp.ne', hq.ne', ha_pos.ne', hb_pos.ne']
  have hkl_nonneg : 0 ≤ p' * Real.log (p' / p) + q' * Real.log (q' / q) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hp hp'_pos)
    have h2 := Real.log_le_sub_one_of_pos (div_pos hq hq'_pos)
    have hinv1 : Real.log (p' / p) = -Real.log (p / p') := by rw [← Real.log_inv, inv_div]
    have hinv2 : Real.log (q' / q) = -Real.log (q / q') := by rw [← Real.log_inv, inv_div]
    rw [hinv1, hinv2]
    have hm1 := mul_le_mul_of_nonneg_left h1 hp'_pos.le
    have hm2 := mul_le_mul_of_nonneg_left h2 hq'_pos.le
    have hc1 : p' * (p / p' - 1) = p - p' := by field_simp [hp'_pos.ne']
    have hc2 : q' * (q / q' - 1) = q - q' := by field_simp [hq'_pos.ne']
    linarith
  have hkl_upper : p' * Real.log (p' / p) + q' * Real.log (q' / q) ≤
      (p' - p) ^ 2 / p + (q' - q) ^ 2 / q := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hp'_pos hp)
    have h2 := Real.log_le_sub_one_of_pos (div_pos hq'_pos hq)
    have hm1 := mul_le_mul_of_nonneg_left h1 hp'_pos.le
    have hm2 := mul_le_mul_of_nonneg_left h2 hq'_pos.le
    have hid1 : p' * (p' / p - 1) = (p' - p) ^ 2 / p + (p' - p) := by
      field_simp [hp.ne']
      ring
    have hid2 : q' * (q' / q - 1) = (q' - q) ^ 2 / q + (q' - q) := by
      field_simp [hq.ne']
      ring
    have hid : p' * (p' / p - 1) + q' * (q' / q - 1) =
        (p' - p) ^ 2 / p + (q' - q) ^ 2 / q := by
      linarith [hid1, hid2, hpq, hp'q']
    linarith
  have hst_nn : 0 ≤ Stirling.stirlingSeq (a + b) /
      (Stirling.stirlingSeq a * Stirling.stirlingSeq b) :=
    le_trans (by positivity) hst_ratio_lo
  refine ⟨?_, ?_⟩
  · rw [hdecomp, hpow_id]
    have hexp_ge : Real.exp (-(((a : ℝ) + (b : ℝ)) *
        ((p' - p) ^ 2 / p + (q' - q) ^ 2 / q))) ≤
        Real.exp (-(((a : ℝ) + (b : ℝ)) *
          (p' * Real.log (p' / p) + q' * Real.log (q' / q)))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hkl_upper hab_pos.le))
    calc
      (√Real.pi / (Real.exp 1 / √2) ^ 2) *
          √(((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ))) *
          p ^ (-(a : ℤ)) * q ^ (-(b : ℤ)) *
          Real.exp (-(((a : ℝ) + (b : ℝ)) *
            ((p' - p) ^ 2 / p + (q' - q) ^ 2 / q)))
          ≤ (Stirling.stirlingSeq (a + b) / (Stirling.stirlingSeq a * Stirling.stirlingSeq b)) *
              √(((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ))) *
              p ^ (-(a : ℤ)) * q ^ (-(b : ℤ)) *
              Real.exp (-(((a : ℝ) + (b : ℝ)) *
                ((p' - p) ^ 2 / p + (q' - q) ^ 2 / q))) := by
            gcongr
      _ = (Stirling.stirlingSeq (a + b) / (Stirling.stirlingSeq a * Stirling.stirlingSeq b)) *
            √(((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ))) *
            (p ^ (-(a : ℤ)) * q ^ (-(b : ℤ))) *
            Real.exp (-(((a : ℝ) + (b : ℝ)) *
              ((p' - p) ^ 2 / p + (q' - q) ^ 2 / q))) := by ring
      _ ≤ (Stirling.stirlingSeq (a + b) / (Stirling.stirlingSeq a * Stirling.stirlingSeq b)) *
            √(((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ))) *
            (p ^ (-(a : ℤ)) * q ^ (-(b : ℤ)) *
              Real.exp (-(((a : ℝ) + (b : ℝ)) *
                (p' * Real.log (p' / p) + q' * Real.log (q' / q))))) := by
            rw [mul_assoc (Stirling.stirlingSeq (a + b) /
              (Stirling.stirlingSeq a * Stirling.stirlingSeq b) *
              √(((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ))))]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_ge
                (mul_nonneg (zpow_nonneg hp.le _) (zpow_nonneg hq.le _)))
              (mul_nonneg hst_nn (Real.sqrt_nonneg _))
  · rw [hdecomp, hpow_id]
    have hexp_le : Real.exp (-(((a : ℝ) + (b : ℝ)) *
        (p' * Real.log (p' / p) + q' * Real.log (q' / q)))) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg hab_pos.le hkl_nonneg))
    have hpow_le : p ^ (-(a : ℤ)) * q ^ (-(b : ℤ)) *
        Real.exp (-(((a : ℝ) + (b : ℝ)) *
          (p' * Real.log (p' / p) + q' * Real.log (q' / q)))) ≤
        p ^ (-(a : ℤ)) * q ^ (-(b : ℤ)) :=
      mul_le_of_le_one_right (mul_nonneg (zpow_nonneg hp.le _) (zpow_nonneg hq.le _)) hexp_le
    calc
      (Stirling.stirlingSeq (a + b) / (Stirling.stirlingSeq a * Stirling.stirlingSeq b)) *
          √(((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ))) *
          (p ^ (-(a : ℤ)) * q ^ (-(b : ℤ)) *
            Real.exp (-(((a : ℝ) + (b : ℝ)) *
              (p' * Real.log (p' / p) + q' * Real.log (q' / q)))))
          ≤ (Stirling.stirlingSeq (a + b) / (Stirling.stirlingSeq a * Stirling.stirlingSeq b)) *
              √(((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ))) *
              (p ^ (-(a : ℤ)) * q ^ (-(b : ℤ))) :=
            mul_le_mul_of_nonneg_left hpow_le
              (mul_nonneg hst_nn (Real.sqrt_nonneg _))
      _ ≤ ((Real.exp 1 / √2) / Real.pi) *
            √(((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ))) *
            (p ^ (-(a : ℤ)) * q ^ (-(b : ℤ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hst_ratio_hi (Real.sqrt_nonneg _))
            (mul_nonneg (zpow_nonneg hp.le _) (zpow_nonneg hq.le _))
      _ = ((Real.exp 1 / √2) / Real.pi) *
            √(((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ))) *
            p ^ (-(a : ℤ)) * q ^ (-(b : ℤ)) := by ring

private lemma choose_lower_bound_entropy {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (√Real.pi / (Real.exp 1 / √2) ^ 2) * (√(n : ℝ))⁻¹ *
        Real.exp ((n : ℝ) * binaryEntropySimplex ((k : ℝ) / (n : ℝ))) ≤
      (Nat.choose n k : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let p : ℝ := (k : ℝ) / (n : ℝ)
  let q : ℝ := ((n - k : ℕ) : ℝ) / (n : ℝ)
  have hp_pos : 0 < p := div_pos hk_pos hn_pos
  have hq_pos : 0 < q := div_pos hnk_pos hn_pos
  have hpq : p + q = 1 := by
    dsimp only [p, q]
    rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le (by omega), div_self hn_pos.ne']
  have hst := (stirling_choose_bounds hk1 (by omega : 1 ≤ n - k) hp_pos hq_pos hpq).1
  have hnk_sum : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le (by omega : k ≤ n)
  rw [Nat.add_sub_of_le (by omega : k ≤ n), hnk_sum] at hst
  have hzero : (((k : ℝ) / (n : ℝ) - p) ^ 2 / p +
      (((n - k : ℕ) : ℝ) / (n : ℝ) - q) ^ 2 / q) = 0 := by
    simp [p, q]
  rw [hzero, mul_zero, neg_zero, Real.exp_zero, mul_one] at hst
  have hsqrt_le : (√(n : ℝ))⁻¹ ≤ √((n : ℝ) / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) := by
    rw [← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    rw [inv_eq_one_div, div_le_div_iff₀ hn_pos (by positivity)]
    have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
    rw [hnk_cast]
    nlinarith [sq_nonneg ((k : ℝ) - ((n : ℝ) - (k : ℝ)))]
  have hexp_eq : p ^ (-(k : ℤ)) * q ^ (-((n - k : ℕ) : ℤ)) =
      Real.exp ((n : ℝ) * binaryEntropySimplex ((k : ℝ) / (n : ℝ))) := by
    have h1sub : 1 - (k : ℝ) / (n : ℝ) = q := by
      dsimp only [q]
      rw [Nat.cast_sub (by omega)]
      field_simp [hn_pos.ne']
    rw [binaryEntropySimplex_def, h1sub, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos,
      Real.rpow_def_of_pos hq_pos, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    dsimp only [p, q]
    field_simp [hn_pos.ne']
    ring
  have hconst_pos : 0 < √Real.pi / (Real.exp 1 / √2) ^ 2 := by positivity
  calc
    (√Real.pi / (Real.exp 1 / √2) ^ 2) * (√(n : ℝ))⁻¹ *
        Real.exp ((n : ℝ) * binaryEntropySimplex ((k : ℝ) / (n : ℝ)))
        ≤ (√Real.pi / (Real.exp 1 / √2) ^ 2) *
            √((n : ℝ) / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) *
            (p ^ (-(k : ℤ)) * q ^ (-((n - k : ℕ) : ℤ))) := by
          rw [hexp_eq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqrt_le hconst_pos.le) (Real.exp_pos _).le
    _ = (√Real.pi / (Real.exp 1 / √2) ^ 2) *
          √((n : ℝ) / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) *
          p ^ (-(k : ℤ)) * q ^ (-((n - k : ℕ) : ℤ)) := by ring
    _ ≤ (Nat.choose n k : ℝ) := hst

end StirlingBinomial

/-! ### 3. Binary Free-Monoid Directional Indicatrice, Analyticity, and Asymptotics -/

section BinaryFreeMonoidWitnesses

private lemma limsup_le_coe_of_eventually_le_tendsto {u : ℝ → EReal} {g : ℝ → ℝ} {c : ℝ}
    (hgu : ∀ᶠ R in atTop, u R ≤ (g R : EReal)) (hg : Tendsto g atTop (𝓝 c)) :
    Filter.limsup u atTop ≤ (c : EReal) := by
  rw [Filter.limsup_le_iff]
  intro y hy
  induction y using EReal.rec with
  | bot => exact absurd hy not_lt_bot
  | top =>
    filter_upwards [hgu] with R hRu
    exact hRu.trans_lt (EReal.coe_lt_top (g R))
  | coe r =>
    have hcr : c < r := EReal.coe_lt_coe_iff.mp hy
    filter_upwards [hgu, (tendsto_order.mp hg).2 r hcr] with R hRu hgr
    exact hRu.trans_lt (EReal.coe_lt_coe_iff.mpr hgr)

private lemma coe_le_limsup_of_eventually_le_tendsto {u : ℝ → EReal} {g : ℝ → ℝ} {c : ℝ}
    (hgu : ∀ᶠ R in atTop, (g R : EReal) ≤ u R) (hg : Tendsto g atTop (𝓝 c)) :
    (c : EReal) ≤ Filter.limsup u atTop := by
  rw [Filter.le_limsup_iff]
  intro y hy
  induction y using EReal.rec with
  | bot =>
    refine hgu.frequently.mono fun R hRu ↦ ?_
    exact (EReal.bot_lt_coe (g R)).trans_le hRu
  | top => exact absurd hy not_top_lt
  | coe r =>
    have hrc : r < c := EReal.coe_lt_coe_iff.mp hy
    refine ((tendsto_order.mp hg).1 r hrc).and hgu |>.frequently.mono ?_
    rintro R ⟨hgr, hRu⟩
    exact (EReal.coe_lt_coe_iff.mpr hgr).trans_le hRu

private lemma ereal_le_coe_of_forall_pos {z : EReal} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → z ≤ ((c + ε : ℝ) : EReal)) : z ≤ (c : EReal) := by
  by_contra hlt
  rw [not_le] at hlt
  induction z using EReal.rec with
  | bot => exact not_lt_bot hlt
  | coe r =>
    rw [EReal.coe_lt_coe_iff] at hlt
    have h1 := EReal.coe_le_coe_iff.mp (h ((r - c) / 2) (by linarith))
    linarith
  | top => exact not_top_lt (lt_of_le_of_lt (h 1 zero_lt_one) (EReal.coe_lt_top _))

private lemma tendsto_inv_mul_log_natCast_add_const (c : ℝ) :
    Tendsto (fun R : ℝ ↦ R⁻¹ * Real.log (R + c)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
    simpa [Real.rpow_neg_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hshift : Tendsto (fun R : ℝ ↦ R + c) atTop atTop :=
    tendsto_atTop_add_const_right atTop c tendsto_id
  have hratio : Tendsto (fun R : ℝ ↦ (R + c) / R) atTop (𝓝 1) := by
    have hinv : Tendsto (fun R : ℝ ↦ c * R⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0))
    refine (by simpa using tendsto_const_nhds.add hinv :
      Tendsto (fun R : ℝ ↦ (1 : ℝ) + c * R⁻¹) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    field_simp [hR.ne']
  have hprod := (hlog.comp hshift).mul hratio
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with R hR
  have hR_pos : 0 < R := lt_of_le_of_lt (le_max_left _ _) hR
  have hRc_pos : 0 < R + c := by linarith [le_max_right (0 : ℝ) (-c)]
  simp only [Function.comp_apply]
  field_simp [hR_pos.ne', hRc_pos.ne']

private lemma tendsto_choose_upper_bound (M : ℝ) :
    Tendsto (fun R : ℝ ↦ R⁻¹ * Real.log ((R + 3) ^ 2 * Real.exp ((R + 1) * M)))
      atTop (𝓝 M) := by
  have h1 : Tendsto (fun R : ℝ ↦ 2 * (R⁻¹ * Real.log (R + 3))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_mul_log_natCast_add_const 3)
  have h2 : Tendsto (fun R : ℝ ↦ (1 + R⁻¹) * M) atTop (𝓝 M) := by
    have h1inv : Tendsto (fun R : ℝ ↦ (1 : ℝ) + R⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0))
    simpa using h1inv.mul (tendsto_const_nhds (x := M))
  have hsum := h1.add h2
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hR3 : 0 < R + 3 := by linarith
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp]
  push_cast
  field_simp [hR.ne']

private lemma tendsto_choose_lower_bound {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun R : ℝ ↦
      R⁻¹ * Real.log (√Real.pi / (Real.exp 1 / √2) ^ 2) -
        (1 / 2 : ℝ) * (R⁻¹ * Real.log (Nat.ceil R : ℝ)) +
        ((Nat.ceil R : ℝ) / R) *
          binaryEntropySimplex ((Nat.floor ((Nat.ceil R : ℝ) * p) : ℝ) / (Nat.ceil R : ℝ)))
      atTop (𝓝 (binaryEntropySimplex p)) := by
  have hinv_zero : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hceil_atTop : Tendsto (fun R : ℝ ↦ (Nat.ceil R : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun R ↦ Nat.le_ceil R) tendsto_id
  have hconst_zero : Tendsto (fun R : ℝ ↦ R⁻¹ * Real.log (√Real.pi / (Real.exp 1 / √2) ^ 2))
      atTop (𝓝 0) := by
    simpa using hinv_zero.mul tendsto_const_nhds
  have hlog_zero : Tendsto (fun R : ℝ ↦ (1 / 2 : ℝ) * (R⁻¹ * Real.log (Nat.ceil R : ℝ)))
      atTop (𝓝 0) := by
    suffices h : Tendsto (fun R : ℝ ↦ R⁻¹ * Real.log (Nat.ceil R : ℝ)) atTop (𝓝 0) by
      simpa using tendsto_const_nhds.mul h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_mul_log_natCast_add_const 2) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hR_pos : 0 < R := by linarith
      have hceil_ge : (1 : ℝ) ≤ (Nat.ceil R : ℝ) :=
        Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hR_pos).ne')
      exact mul_nonneg (inv_nonneg.mpr hR_pos.le) (Real.log_nonneg hceil_ge)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hR_pos : 0 < R := by linarith
      have hceil_pos : (0 : ℝ) < (Nat.ceil R : ℝ) := by positivity
      refine mul_le_mul_of_nonneg_left (Real.log_le_log hceil_pos ?_)
        (inv_nonneg.mpr hR_pos.le)
      linarith [Nat.ceil_lt_add_one hR_pos.le]
  have hratio : Tendsto (fun R : ℝ ↦ (Nat.ceil R : ℝ) / R) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hinv_zero :
        Tendsto (fun R : ℝ ↦ (1 : ℝ) + R⁻¹) atTop (𝓝 1)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact (one_le_div hR).mpr (Nat.le_ceil R)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [div_le_iff₀ hR, add_mul, one_mul, inv_mul_cancel₀ hR.ne']
      exact (Nat.ceil_lt_add_one hR.le).le
  have hk_div : Tendsto
      (fun R : ℝ ↦ (Nat.floor ((Nat.ceil R : ℝ) * p) : ℝ) / (Nat.ceil R : ℝ))
      atTop (𝓝 p) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub (hinv_zero.comp hceil_atTop) :
        Tendsto (fun R : ℝ ↦ p - (Nat.ceil R : ℝ)⁻¹) atTop (𝓝 p))
      tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hN : (0 : ℝ) < (Nat.ceil R : ℝ) := by positivity
      have hNp : 0 ≤ (Nat.ceil R : ℝ) * p := mul_nonneg hN.le hp.1.le
      rw [sub_le_iff_le_add, inv_eq_one_div, ← add_div, le_div_iff₀ hN]
      linarith [Nat.sub_one_lt_floor ((Nat.ceil R : ℝ) * p)]
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hN : (0 : ℝ) < (Nat.ceil R : ℝ) := by positivity
      have hNp : 0 ≤ (Nat.ceil R : ℝ) * p := mul_nonneg hN.le hp.1.le
      rw [div_le_iff₀ hN]
      exact (Nat.floor_le hNp).trans (mul_comm _ _).le
  have hcont_at : ContinuousAt binaryEntropySimplex p :=
    analyticOnNhd_binaryEntropySimplex.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hp)
  have hent : Tendsto
      (fun R : ℝ ↦ binaryEntropySimplex ((Nat.floor ((Nat.ceil R : ℝ) * p) : ℝ) /
        (Nat.ceil R : ℝ)))
      atTop (𝓝 (binaryEntropySimplex p)) :=
    hcont_at.tendsto.comp hk_div
  simpa using (hconst_zero.sub hlog_zero).add (hratio.mul hent)

/-- For the full binary language `⊤ : Language (Fin 2)`, the directional growth indicatrice on
`posOrthant (Fin 2)` equals `(r 0 + r 1) * log (r 0 + r 1) - r 0 * log (r 0) - r 1 * log (r 1)`. -/
public theorem langGrowthIndicatrice_top_fin2 {r : Fin 2 → ℝ} (hr : r ∈ posOrthant (Fin 2)) :
    langGrowthIndicatrice (⊤ : Language (Fin 2)) r =
      (((r 0 + r 1) * Real.log (r 0 + r 1) -
        r 0 * Real.log (r 0) - r 1 * Real.log (r 1) : ℝ) : EReal) := by
  classical
  have hr₀ : 0 < r 0 := hr 0
  have hr₁ : 0 < r 1 := hr 1
  have hr_ne : r ≠ 0 := fun h0 ↦ by simp [h0] at hr₀
  have hs_pos : 0 < r 0 + r 1 := add_pos hr₀ hr₁
  have hnorm_r : vecL1Norm r = r 0 + r 1 := by
    rw [vecL1Norm_def, Fin.sum_univ_two, abs_of_pos hr₀, abs_of_pos hr₁]
  let p : ℝ := r 0 / (r 0 + r 1)
  have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hr₀ hs_pos, (div_lt_one hs_pos).mpr (by linarith)⟩
  let H : ℝ := (r 0 + r 1) * Real.log (r 0 + r 1) - r 0 * Real.log (r 0) - r 1 * Real.log (r 1)
  have hH_eq : H = (r 0 + r 1) * binaryEntropySimplex p :=
    (binary_homog_entropy_eq (r 0) (r 1) hr₀ hr₁).symm
  rw [langGrowthIndicatrice_def, mvGrowthIndicatrice_of_ne_zero _ hr_ne, hnorm_r]
  suffices hsInf :
      sInf {mvConeGrowthRate (mvCoeffReal (⊤ : Language (Fin 2))) C |
        (C : Set (Fin 2 → ℝ)) (_ : IsOpenCone C) (_ : r ∈ C)} =
      ((binaryEntropySimplex p : ℝ) : EReal) by
    rw [hsInf, ← EReal.coe_mul, ← hH_eq]
  refine le_antisymm ?_ (le_sInf ?_)
  · refine ereal_le_coe_of_forall_pos fun ε hε ↦ ?_
    have hcont_at : ContinuousAt binaryEntropySimplex p :=
      analyticOnNhd_binaryEntropySimplex.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hp_mem)
    rcases Metric.continuousAt_iff.mp hcont_at ε hε with ⟨δ, hδ_pos, hδ_ball⟩
    let δ' : ℝ := min δ (min p (1 - p))
    have hδ'_pos : 0 < δ' := lt_min hδ_pos (lt_min hp_mem.1 (sub_pos.mpr hp_mem.2))
    let C : Set (Fin 2 → ℝ) :=
      {x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1 ∧ |x 0 / (x 0 + x 1) - p| < δ'}
    have hC_open : IsOpen C := by
      have hopen_pos : IsOpen ({y : Fin 2 → ℝ | 0 < y 0} ∩ {y : Fin 2 → ℝ | 0 < y 1}) :=
        IsOpen.inter (isOpen_lt continuous_const (continuous_apply 0))
          (isOpen_lt continuous_const (continuous_apply 1))
      have hcont_on : ContinuousOn (fun y : Fin 2 → ℝ ↦ |y 0 / (y 0 + y 1) - p|)
          ({y : Fin 2 → ℝ | 0 < y 0} ∩ {y : Fin 2 → ℝ | 0 < y 1}) := by
        refine ContinuousOn.abs (ContinuousOn.sub ?_ continuousOn_const)
        exact ContinuousOn.div (continuous_apply 0).continuousOn
          ((continuous_apply 0).continuousOn.add (continuous_apply 1).continuousOn)
          fun y hy ↦ (add_pos hy.1 hy.2).ne'
      have hpre := hcont_on.isOpen_inter_preimage hopen_pos (isOpen_Iio (a := δ'))
      have heq : ({y : Fin 2 → ℝ | 0 < y 0} ∩ {y : Fin 2 → ℝ | 0 < y 1}) ∩
          (fun y : Fin 2 → ℝ ↦ |y 0 / (y 0 + y 1) - p|) ⁻¹' Set.Iio δ' = C := by
        ext x
        simp [C, and_assoc]
      rwa [heq] at hpre
    have hC_cone : IsOpenCone C := by
      refine ⟨hC_open, fun x hx t ht ↦ ⟨mul_pos ht hx.1, mul_pos ht hx.2.1, ?_⟩⟩
      have hdiv : (t * x 0) / (t * x 0 + t * x 1) = x 0 / (x 0 + x 1) := by
        rw [← mul_add, mul_div_mul_left _ _ ht.ne']
      simpa [hdiv] using hx.2.2
    have hrC : r ∈ C := ⟨hr₀, hr₁, by simp [p, hδ'_pos]⟩
    have hmemC : mvConeGrowthRate (mvCoeffReal (⊤ : Language (Fin 2))) C ∈
        {mvConeGrowthRate (mvCoeffReal (⊤ : Language (Fin 2))) C |
          (C : Set (Fin 2 → ℝ)) (_ : IsOpenCone C) (_ : r ∈ C)} :=
      ⟨C, hC_cone, hrC, rfl⟩
    refine (sInf_le hmemC).trans ?_
    rw [mvConeGrowthRate_def]
    let M : ℝ := binaryEntropySimplex p + ε
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (binaryEntropySimplex_nonneg hp_mem) hε
    refine limsup_le_coe_of_eventually_le_tendsto ?_ (tendsto_choose_upper_bound M)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR_pos : 0 < R := by linarith
    have hmeas_le : mvSeriesMeasure (mvCoeffReal (⊤ : Language (Fin 2))) (coneAnnulusSet C R) ≤
        ENNReal.ofReal ((R + 3) ^ 2 * Real.exp ((R + 1) * M)) := by
      rw [mvSeriesMeasure_apply _ (measurableSet_coneAnnulusSet hC_open R)]
      let B : ℕ := Nat.ceil (R + 1) + 1
      let finS : Finset (Fin 2 → ℕ) := Fintype.piFinset fun _ : Fin 2 ↦ Finset.range B
      have htsum : (∑' m : Fin 2 → ℕ, if (fun i ↦ (m i : ℝ)) ∈ coneAnnulusSet C R then
          ENNReal.ofReal (mvCoeffReal (⊤ : Language (Fin 2)) m) else 0) =
          ∑ m ∈ finS, if (fun i ↦ (m i : ℝ)) ∈ coneAnnulusSet C R then
            ENNReal.ofReal (mvCoeffReal (⊤ : Language (Fin 2)) m) else 0 := by
        refine tsum_eq_sum fun m hm ↦ ?_
        split_ifs with hmem
        · exfalso
          apply hm
          rw [Fintype.mem_piFinset]
          intro i
          rw [Finset.mem_range]
          have hle := hmem.2.2
          have hsingle : (m i : ℝ) ≤ vecL1Norm (fun j : Fin 2 ↦ (m j : ℝ)) := by
            rw [vecL1Norm_def]
            simpa using Finset.single_le_sum (f := fun j : Fin 2 ↦ |(m j : ℝ)|)
              (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
          exact Nat.lt_succ_of_le (Nat.cast_le.mp (hsingle.trans (hle.trans (Nat.le_ceil _))))
        · rfl
      rw [htsum]
      have hterm_le : ∀ m ∈ finS,
          (if (fun i ↦ (m i : ℝ)) ∈ coneAnnulusSet C R then
            ENNReal.ofReal (mvCoeffReal (⊤ : Language (Fin 2)) m) else 0) ≤
            ENNReal.ofReal (Real.exp ((R + 1) * M)) := fun m _ ↦ by
        split_ifs with hmem
        · refine ENNReal.ofReal_le_ofReal ?_
          rw [mvCoeffReal_def, mvCoeff_top_fin2]
          have hm0_pos : 1 ≤ m 0 := Nat.cast_pos.mp hmem.1.1
          have hm1_pos : 1 ≤ m 1 := Nat.cast_pos.mp hmem.1.2.1
          have hsum_pos : (0 : ℝ) < (m 0 : ℝ) + (m 1 : ℝ) := by positivity
          let t : ℝ := (m 0 : ℝ) / ((m 0 : ℝ) + (m 1 : ℝ))
          have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨div_pos (Nat.cast_pos.mpr hm0_pos) hsum_pos,
              (div_lt_one hsum_pos).mpr (by linarith [show (0 : ℝ) < m 1 by positivity])⟩
          have ht_dist : |t - p| < δ := (hmem.1.2.2).trans_le (min_le_left _ _)
          have hent_le : binaryEntropySimplex t ≤ M := by
            have := (abs_lt.mp (hδ_ball (by simpa [Real.dist_eq] using ht_dist))).2
            linarith
          have h1sub : 1 - t = (m 1 : ℝ) / ((m 0 : ℝ) + (m 1 : ℝ)) := by
            dsimp only [t]
            field_simp [hsum_pos.ne']
            ring
          have hlog_le := log_choose_le_entropy (m 0) (m 1) ht_mem.1
            (sub_pos.mpr ht_mem.2) (add_sub_cancel t 1)
          have hlog_eq : -((m 0 : ℝ) * Real.log t) - (m 1 : ℝ) * Real.log (1 - t) =
              ((m 0 : ℝ) + (m 1 : ℝ)) * binaryEntropySimplex t := by
            have ht_mul : ((m 0 : ℝ) + (m 1 : ℝ)) * t = (m 0 : ℝ) :=
              mul_div_cancel₀ _ hsum_pos.ne'
            have h1t_mul : ((m 0 : ℝ) + (m 1 : ℝ)) * (1 - t) = (m 1 : ℝ) := by
              rw [h1sub]
              exact mul_div_cancel₀ _ hsum_pos.ne'
            rw [binaryEntropySimplex_def]
            calc
              -((m 0 : ℝ) * Real.log t) - (m 1 : ℝ) * Real.log (1 - t)
                  = -((((m 0 : ℝ) + (m 1 : ℝ)) * t) * Real.log t) -
                      (((m 0 : ℝ) + (m 1 : ℝ)) * (1 - t)) * Real.log (1 - t) := by
                    rw [ht_mul, h1t_mul]
              _ = ((m 0 : ℝ) + (m 1 : ℝ)) * (-t * Real.log t - (1 - t) * Real.log (1 - t)) := by
                    ring
          have hnorm_m : vecL1Norm (fun i : Fin 2 ↦ (m i : ℝ)) = (m 0 : ℝ) + (m 1 : ℝ) := by
            rw [vecL1Norm_def, Fin.sum_univ_two, abs_of_nonneg (Nat.cast_nonneg _),
              abs_of_nonneg (Nat.cast_nonneg _)]
          have hsum_le_R1 : (m 0 : ℝ) + (m 1 : ℝ) ≤ R + 1 := hnorm_m ▸ hmem.2.2
          have hlog_bound : Real.log (Nat.choose (m 0 + m 1) (m 0) : ℝ) ≤ (R + 1) * M := by
            calc
              Real.log (Nat.choose (m 0 + m 1) (m 0) : ℝ)
                  ≤ -(m 0 : ℝ) * Real.log t - (m 1 : ℝ) * Real.log (1 - t) := hlog_le
              _ = ((m 0 : ℝ) + (m 1 : ℝ)) * binaryEntropySimplex t := by linarith [hlog_eq]
              _ ≤ ((m 0 : ℝ) + (m 1 : ℝ)) * M :=
                  mul_le_mul_of_nonneg_left hent_le hsum_pos.le
              _ ≤ (R + 1) * M := mul_le_mul_of_nonneg_right hsum_le_R1 hM_pos.le
          exact (Real.exp_log (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).symm.trans_le
            (Real.exp_le_exp.mpr hlog_bound)
        · exact zero_le
      refine (Finset.sum_le_card_nsmul finS _ _ hterm_le).trans ?_
      rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hcard : finS.card = B ^ 2 := by
        simp [finS, Fintype.card_piFinset]
      rw [hcard]
      push_cast
      have hB_le : (B : ℝ) ≤ R + 3 := by
        dsimp only [B]
        push_cast
        linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ R + 1)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le 2
    have hlog := ENNReal.log_monotone hmeas_le
    rw [ENNReal.log_ofReal_of_pos (by positivity)] at hlog
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr (inv_nonneg.mpr hR_pos.le))
  · rintro _ ⟨C, hC, hrC, rfl⟩
    rw [mvConeGrowthRate_def]
    let u : Fin 2 → ℝ := (r 0 + r 1)⁻¹ • r
    have huC : u ∈ C := hC.2 r hrC (r 0 + r 1)⁻¹ (inv_pos.mpr hs_pos)
    rcases Metric.isOpen_iff.mp hC.1 u huC with ⟨η, hη_pos, hη_ball⟩
    let minpq : ℝ := min p (1 - p)
    have hminpq : 0 < minpq := lt_min hp_mem.1 (sub_pos.mpr hp_mem.2)
    refine coe_le_limsup_of_eventually_le_tendsto ?_ (tendsto_choose_lower_bound hp_mem)
    filter_upwards [eventually_ge_atTop (max 2 (max (2 / η + 1) (2 / minpq + 1)))] with R hR
    have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
    have hR_eta : 2 / η + 1 ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
    have hR_pq : 2 / minpq + 1 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
    have hR_pos : 0 < R := by linarith
    let N : ℕ := Nat.ceil R
    have hN_ge_R : R ≤ (N : ℝ) := Nat.le_ceil R
    have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le hR_pos hN_ge_R
    have hN2 : 2 ≤ N := Nat.cast_le.mp (hR2.trans hN_ge_R)
    let k : ℕ := Nat.floor ((N : ℝ) * p)
    have hNp_ge : 2 ≤ (N : ℝ) * p := by
      have hp_ge : minpq ≤ p := min_le_left _ _
      have h2 := (div_lt_iff₀ hminpq).mp (by linarith : 2 / minpq < (N : ℝ))
      nlinarith
    have hNq_ge : 2 ≤ (N : ℝ) * (1 - p) := by
      have hq_ge : minpq ≤ 1 - p := min_le_right _ _
      have h2 := (div_lt_iff₀ hminpq).mp (by linarith : 2 / minpq < (N : ℝ))
      nlinarith
    have hk1 : 1 ≤ k := Nat.floor_pos.mpr (by linarith)
    have hk_le_Np : (k : ℝ) ≤ (N : ℝ) * p := Nat.floor_le (by positivity)
    have hNp_lt_k1 : (N : ℝ) * p < (k : ℝ) + 1 := Nat.lt_floor_add_one ((N : ℝ) * p)
    have hkn : k ≤ N - 1 := by
      have hcast : (k : ℝ) < ((N - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        linarith
      exact le_of_lt (Nat.cast_lt.mp hcast)
    let m : Fin 2 → ℕ := ![k, N - k]
    have hu0 : u 0 = p := by simp [u, p, div_eq_inv_mul]
    have hu1 : u 1 = 1 - p := by
      simp only [u, Pi.smul_apply, smul_eq_mul, p]
      field_simp [hs_pos.ne']
      ring
    have hm_scaled_ball : ((N : ℝ)⁻¹ • fun i : Fin 2 ↦ (m i : ℝ)) ∈ Metric.ball u η := by
      rw [Metric.mem_ball, dist_pi_lt_iff hη_pos]
      intro i
      have h1_lt : ((N : ℝ)⁻¹) < η := by
        rw [inv_lt_comm₀ hN_pos hη_pos]
        have h2_eta : 2 * η⁻¹ + 1 ≤ R := by simpa [div_eq_mul_inv] using hR_eta
        have hinv_pos : 0 < η⁻¹ := inv_pos.mpr hη_pos
        linarith
      fin_cases i
      · simp only [Pi.smul_apply, smul_eq_mul, Real.dist_eq]
        refine (abs_sub_le_iff.mpr ⟨?_, ?_⟩).trans_lt h1_lt
        · rw [sub_le_iff_le_add, ← div_eq_inv_mul, div_le_iff₀ hN_pos, add_mul,
            inv_mul_cancel₀ hN_pos.ne']
          change (k : ℝ) ≤ 1 + u 0 * (N : ℝ)
          rw [hu0]
          linarith
        · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', ← div_eq_inv_mul, le_div_iff₀ hN_pos,
            sub_mul, inv_mul_cancel₀ hN_pos.ne']
          change u 0 * (N : ℝ) - 1 ≤ (k : ℝ)
          rw [hu0]
          linarith
      · simp only [Pi.smul_apply, smul_eq_mul, Real.dist_eq]
        refine (abs_sub_le_iff.mpr ⟨?_, ?_⟩).trans_lt h1_lt
        · rw [sub_le_iff_le_add, ← div_eq_inv_mul, div_le_iff₀ hN_pos, add_mul,
            inv_mul_cancel₀ hN_pos.ne']
          change ((N - k : ℕ) : ℝ) ≤ 1 + u 1 * (N : ℝ)
          rw [hu1, Nat.cast_sub (by omega : k ≤ N)]
          linarith
        · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', ← div_eq_inv_mul, le_div_iff₀ hN_pos,
            sub_mul, inv_mul_cancel₀ hN_pos.ne']
          change u 1 * (N : ℝ) - 1 ≤ ((N - k : ℕ) : ℝ)
          rw [hu1, Nat.cast_sub (by omega : k ≤ N)]
          linarith
    have hm_cone : (fun i : Fin 2 ↦ (m i : ℝ)) ∈ C := by
      have heq : (fun i : Fin 2 ↦ (m i : ℝ)) =
          (N : ℝ) • ((N : ℝ)⁻¹ • fun i : Fin 2 ↦ (m i : ℝ)) := by
        rw [smul_smul, mul_inv_cancel₀ hN_pos.ne', one_smul]
      rw [heq]
      exact hC.2 _ (hη_ball hm_scaled_ball) (N : ℝ) hN_pos
    have hm_norm : vecL1Norm (fun i : Fin 2 ↦ (m i : ℝ)) = (N : ℝ) := by
      rw [vecL1Norm_def, Fin.sum_univ_two, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (Nat.cast_nonneg _)]
      simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
    have hm_ann : (fun i : Fin 2 ↦ (m i : ℝ)) ∈ coneAnnulusSet C R :=
      ⟨hm_cone, hm_norm ▸ hN_ge_R, hm_norm ▸ (Nat.ceil_lt_add_one hR_pos.le).le⟩
    have hmeas_ge : ENNReal.ofReal (Nat.choose N k : ℝ) ≤
        mvSeriesMeasure (mvCoeffReal (⊤ : Language (Fin 2))) (coneAnnulusSet C R) := by
      rw [mvSeriesMeasure_apply _ (measurableSet_coneAnnulusSet hC.1 R)]
      refine le_trans ?_ (le_tsum (fun m' : Fin 2 → ℕ ↦
        if (fun i ↦ (m' i : ℝ)) ∈ coneAnnulusSet C R then
          ENNReal.ofReal (mvCoeffReal (⊤ : Language (Fin 2)) m') else 0) m)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hm_ann h, mvCoeffReal_def, mvCoeff_top_fin2]
      simp [m, Nat.add_sub_of_le (by omega : k ≤ N)]
    have hch_pos : (0 : ℝ) < (Nat.choose N k : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hlog := ENNReal.log_monotone hmeas_ge
    rw [ENNReal.log_ofReal_of_pos hch_pos] at hlog
    have hbound := choose_lower_bound_entropy hk1 hkn
    have hlog_choose := Real.log_le_log (by positivity) hbound
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_mul (by positivity) (inv_ne_zero (Real.sqrt_pos.mpr hN_pos).ne'),
      Real.log_inv, Real.sqrt_eq_rpow (N : ℝ), Real.log_rpow hN_pos, Real.log_exp] at hlog_choose
    have hreal_le : R⁻¹ * Real.log (√Real.pi / (Real.exp 1 / √2) ^ 2) -
        (1 / 2 : ℝ) * (R⁻¹ * Real.log (N : ℝ)) +
        ((N : ℝ) / R) * binaryEntropySimplex ((k : ℝ) / (N : ℝ)) ≤
        R⁻¹ * Real.log (Nat.choose N k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_choose (inv_nonneg.mpr hR_pos.le)
      calc
        R⁻¹ * Real.log (√Real.pi / (Real.exp 1 / √2) ^ 2) -
            (1 / 2 : ℝ) * (R⁻¹ * Real.log (N : ℝ)) +
            ((N : ℝ) / R) * binaryEntropySimplex ((k : ℝ) / (N : ℝ))
            = R⁻¹ * (Real.log (√Real.pi / (Real.exp 1 / √2) ^ 2) +
                -((1 / 2 : ℝ) * Real.log (N : ℝ)) +
                (N : ℝ) * binaryEntropySimplex ((k : ℝ) / (N : ℝ))) := by ring
        _ ≤ R⁻¹ * Real.log (Nat.choose N k : ℝ) := hmul
    exact (EReal.coe_le_coe_iff.mpr hreal_le).trans
      ((EReal.coe_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr (inv_nonneg.mpr hR_pos.le))))

/-- On the open probability simplex slice `![p, 1 - p]` (`p ∈ Set.Ioo 0 1`), the directional
growth indicatrice of `⊤ : Language (Fin 2)` equals `binaryEntropySimplex p`. -/
theorem langGrowthIndicatrice_top_fin2_simplex {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    langGrowthIndicatrice (⊤ : Language (Fin 2)) ![p, 1 - p] =
      (binaryEntropySimplex p : EReal) := by
  have hr : (![p, 1 - p] : Fin 2 → ℝ) ∈ posOrthant (Fin 2) := fun i ↦ by
    fin_cases i
    · simpa using hp.1
    · simpa using sub_pos.mpr hp.2
  rw [langGrowthIndicatrice_top_fin2 hr]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    add_sub_cancel, Real.log_one, mul_zero, zero_sub, binaryEntropySimplex_def]
  congr 1
  ring

/-- Witness under standard Lean axioms: the binary free monoid `⊤ : Language (Fin 2)` has a
real-analytic directional growth exponent on `posOrthant (Fin 2)`. -/
theorem hasAnalyticGrowthExponent_top_fin2 :
    (⊤ : Language (Fin 2)).HasAnalyticGrowthExponent := by
  have hnonneg : ∀ r ∈ posOrthant (Fin 2), 0 ≤ langGrowthIndicatrice (⊤ : Language (Fin 2)) r := by
    intro r hr
    rw [langGrowthIndicatrice_top_fin2 hr, ← binary_homog_entropy_eq (r 0) (r 1) (hr 0) (hr 1)]
    exact EReal.coe_nonneg.mpr (mul_nonneg (add_pos (hr 0) (hr 1)).le
      (binaryEntropySimplex_nonneg ⟨div_pos (hr 0) (add_pos (hr 0) (hr 1)),
        (div_lt_one (add_pos (hr 0) (hr 1))).mpr (by linarith [hr 1])⟩))
  rw [hasAnalyticGrowthExponent_iff_on_posOrthant hnonneg]
  let g : (Fin 2 → ℝ) → ℝ := fun r ↦
    Real.exp ((r 0 + r 1) * Real.log (r 0 + r 1) - r 0 * Real.log (r 0) - r 1 * Real.log (r 1))
  refine ⟨g, ?_, fun r hr ↦ ⟨Real.exp_pos _, ?_⟩⟩
  · have hp0 : AnalyticOnNhd ℝ (fun r : Fin 2 → ℝ ↦ r 0) (posOrthant (Fin 2)) :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).analyticOnNhd _
    have hp1 : AnalyticOnNhd ℝ (fun r : Fin 2 → ℝ ↦ r 1) (posOrthant (Fin 2)) :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).analyticOnNhd _
    have hsum : AnalyticOnNhd ℝ (fun r : Fin 2 → ℝ ↦ r 0 + r 1) (posOrthant (Fin 2)) :=
      hp0.add hp1
    have hlog_sum : AnalyticOnNhd ℝ (fun r : Fin 2 → ℝ ↦ Real.log (r 0 + r 1))
        (posOrthant (Fin 2)) :=
      analyticOnNhd_log.comp hsum fun r hr ↦ add_pos (hr 0) (hr 1)
    have hlog0 : AnalyticOnNhd ℝ (fun r : Fin 2 → ℝ ↦ Real.log (r 0)) (posOrthant (Fin 2)) :=
      analyticOnNhd_log.comp hp0 fun r hr ↦ hr 0
    have hlog1 : AnalyticOnNhd ℝ (fun r : Fin 2 → ℝ ↦ Real.log (r 1)) (posOrthant (Fin 2)) :=
      analyticOnNhd_log.comp hp1 fun r hr ↦ hr 1
    exact ((hsum.mul hlog_sum).sub (hp0.mul hlog0)).sub (hp1.mul hlog1) |>.rexp
  · rw [mvGrowthExponent_def, ← langGrowthIndicatrice_def,
      langGrowthIndicatrice_top_fin2 hr, EReal.exp_coe]

/-- On the open probability simplex slice `p ∈ Set.Ioo 0 1`, the real-valued directional growth
exponent `p ↦ (langGrowthExponent (⊤ : Language (Fin 2)) ![p, 1 - p]).toReal` is real-analytic. -/
theorem analyticOnNhd_langGrowthExponent_top_fin2_simplex :
    AnalyticOnNhd ℝ
      (fun p : ℝ ↦ (langGrowthExponent (⊤ : Language (Fin 2)) ![p, 1 - p]).toReal)
      (Set.Ioo 0 1) := by
  refine analyticOnNhd_exp_binaryEntropySimplex.congr isOpen_Ioo fun p hp ↦ ?_
  rw [langGrowthExponent_def, mvGrowthExponent_def, ← langGrowthIndicatrice_def,
    langGrowthIndicatrice_top_fin2_simplex hp, EReal.exp_coe,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- On the open probability simplex slice `p ∈ Set.Ioo 0 1`, the real-valued directional growth
exponent `p ↦ (langGrowthExponent (⊤ : Language (Fin 2)) ![p, 1 - p]).toReal` is `ContDiffOn ℝ n`
for every smoothness order `n : WithTop ℕ∞`. -/
theorem contDiffOn_langGrowthExponent_top_fin2_simplex (n : WithTop ℕ∞) :
    ContDiffOn ℝ n
      (fun p : ℝ ↦ (langGrowthExponent (⊤ : Language (Fin 2)) ![p, 1 - p]).toReal)
      (Set.Ioo 0 1) :=
  analyticOnNhd_langGrowthExponent_top_fin2_simplex.contDiffOn_of_completeSpace

/-- Witness under standard Lean axioms: the binary free monoid `⊤ : Language (Fin 2)` satisfies
the irrational-direction bounded-neighborhood asymptotic. -/
theorem hasIrrationalNeighborhoodAsymptotic_top_fin2 :
    (⊤ : Language (Fin 2)).HasIrrationalNeighborhoodAsymptotic := by
  have hnonneg : ∀ r ∈ posOrthant (Fin 2), 0 ≤ langGrowthIndicatrice (⊤ : Language (Fin 2)) r := by
    intro r hr
    rw [langGrowthIndicatrice_top_fin2 hr, ← binary_homog_entropy_eq (r 0) (r 1) (hr 0) (hr 1)]
    exact EReal.coe_nonneg.mpr (mul_nonneg (add_pos (hr 0) (hr 1)).le
      (binaryEntropySimplex_nonneg ⟨div_pos (hr 0) (add_pos (hr 0) (hr 1)),
        (div_lt_one (add_pos (hr 0) (hr 1))).mpr (by linarith [hr 1])⟩))
  rw [hasIrrationalNeighborhoodAsymptotic_iff, hasDirectionalNeighborhoodAsymptotic_iff,
    nonnegIndicatriceDomain_eq_posOrthant hnonneg]
  intro r hr _
  have hr₀ : 0 < r 0 := hr 0
  have hr₁ : 0 < r 1 := hr 1
  have hs_pos : 0 < r 0 + r 1 := add_pos hr₀ hr₁
  let p : ℝ := r 0 / (r 0 + r 1)
  let q : ℝ := r 1 / (r 0 + r 1)
  have hp_pos : 0 < p := div_pos hr₀ hs_pos
  have hq_pos : 0 < q := div_pos hr₁ hs_pos
  have hp_lt1 : p < 1 := (div_lt_one hs_pos).mpr (by linarith)
  have hq_lt1 : q < 1 := (div_lt_one hs_pos).mpr (by linarith)
  have hpq : p + q = 1 := by
    dsimp only [p, q]
    rw [← add_div, div_self hs_pos.ne']
  let y : ℝ := (r 0 + r 1) * Real.log (r 0 + r 1) - r 0 * Real.log (r 0) - r 1 * Real.log (r 1)
  refine ⟨y, langGrowthIndicatrice_top_fin2 hr, 2, zero_lt_two, fun δ hδ2 ↦ ?_⟩
  have hexp_ny : ∀ n : ℕ, Real.exp ((n : ℝ) * y) =
      p ^ (-(n : ℝ) * r 0) * q ^ (-(n : ℝ) * r 1) := fun n ↦ by
    have hlog_p : Real.log p = Real.log (r 0) - Real.log (r 0 + r 1) :=
      Real.log_div hr₀.ne' hs_pos.ne'
    have hlog_q : Real.log q = Real.log (r 1) - Real.log (r 0 + r 1) :=
      Real.log_div hr₁.ne' hs_pos.ne'
    rw [Real.rpow_def_of_pos hp_pos, Real.rpow_def_of_pos hq_pos, ← Real.exp_add]
    congr 1
    rw [hlog_p, hlog_q]
    dsimp only [y]
    ring
  have hexp_dim : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ ((1 - (Fintype.card (Fin 2) : ℝ)) / 2) = (√(n : ℝ))⁻¹ := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hpow : (1 - (Fintype.card (Fin 2) : ℝ)) / 2 = -(1 / 2 : ℝ) := by
      rw [Fintype.card_fin]
      norm_num
    rw [hpow, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
  let K_lo : ℝ := (√Real.pi / (Real.exp 1 / √2) ^ 2) *
    √((r 0 + r 1) / (4 * r 0 * r 1)) * min 1 p * min 1 q * Real.exp (-1)
  have hK_lo_pos : 0 < K_lo := by
    have : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
    have : 0 < √((r 0 + r 1) / (4 * r 0 * r 1)) := Real.sqrt_pos.mpr (by positivity)
    have : 0 < min 1 p := lt_min zero_lt_one hp_pos
    have : 0 < min 1 q := lt_min zero_lt_one hq_pos
    positivity
  let K_hi : ℝ := ((2 * Nat.ceil δ + 3) ^ 2 : ℝ) * ((Real.exp 1 / √2) / Real.pi) *
    √((r 0 + r 1) / (r 0 * r 1)) * (p⁻¹) ^ (Nat.ceil δ) * (q⁻¹) ^ (Nat.ceil δ)
  have hK_hi_pos : 0 < K_hi := by
    have : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
    have : 0 < √((r 0 + r 1) / (r 0 * r 1)) := Real.sqrt_pos.mpr (by positivity)
    positivity
  refine ⟨K_lo, K_hi, hK_lo_pos, hK_hi_pos, ?_⟩
  let N₀ : ℕ := Nat.ceil ((2 * δ + 4) / min (r 0) (r 1) +
    9 * (r 0 + r 1) * (1 / p + 1 / q) / (min (r 0) (r 1)) ^ 2) + 2
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hminr_pos : 0 < min (r 0) (r 1) := lt_min hr₀ hr₁
  have hn_minr : (2 * δ + 4) / min (r 0) (r 1) ≤ (n : ℝ) := by
    have h1 : (2 * δ + 4) / min (r 0) (r 1) ≤ (N₀ : ℝ) := by
      dsimp only [N₀]
      push_cast
      have hterm_nn : 0 ≤ 9 * (r 0 + r 1) * (1 / p + 1 / q) / (min (r 0) (r 1)) ^ 2 := by
        positivity
      linarith [Nat.le_ceil ((2 * δ + 4) / min (r 0) (r 1) +
        9 * (r 0 + r 1) * (1 / p + 1 / q) / (min (r 0) (r 1)) ^ 2)]
    exact h1.trans (Nat.cast_le.mpr hn)
  have hnr0_ge : 2 * δ + 4 ≤ (n : ℝ) * r 0 := by
    have := (div_le_iff₀ hminr_pos).mp hn_minr
    nlinarith [min_le_left (r 0) (r 1)]
  have hnr1_ge : 2 * δ + 4 ≤ (n : ℝ) * r 1 := by
    have := (div_le_iff₀ hminr_pos).mp hn_minr
    nlinarith [min_le_right (r 0) (r 1)]
  refine ⟨?_, ?_⟩
  · let a : ℕ := Nat.floor ((n : ℝ) * r 0)
    let b : ℕ := Nat.floor ((n : ℝ) * r 1)
    have ha1 : 1 ≤ a := Nat.floor_pos.mpr (by linarith)
    have hb1 : 1 ≤ b := Nat.floor_pos.mpr (by linarith)
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
    have hab_pos : (0 : ℝ) < (a : ℝ) + (b : ℝ) := add_pos ha_pos hb_pos
    have ha_le : (a : ℝ) ≤ (n : ℝ) * r 0 := Nat.floor_le (by positivity)
    have hb_le : (b : ℝ) ≤ (n : ℝ) * r 1 := Nat.floor_le (by positivity)
    have ha_gt : (n : ℝ) * r 0 - 1 < (a : ℝ) := Nat.sub_one_lt_floor _
    have hb_gt : (n : ℝ) * r 1 - 1 < (b : ℝ) := Nat.sub_one_lt_floor _
    let m : Fin 2 → ℕ := ![a, b]
    have hm_mem : m ∈ neighborhoodFinset r n δ := by
      rw [mem_neighborhoodFinset_iff, vecL1Norm_def, Fin.sum_univ_two]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, m, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have habs0 : |(a : ℝ) - (n : ℝ) * r 0| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have habs1 : |(b : ℝ) - (n : ℝ) * r 1| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      linarith
    have hm_le_sum : mvCoeffReal (⊤ : Language (Fin 2)) m ≤
        neighborhoodCoeffSum (mvCoeffReal (⊤ : Language (Fin 2))) r n δ :=
      Finset.single_le_sum (fun m' _ ↦ mvCoeffReal_nonneg _ m') hm_mem
    have hst := (stirling_choose_bounds ha1 hb1 hp_pos hq_pos hpq).1
    have hcoeff_m : mvCoeffReal (⊤ : Language (Fin 2)) m = (Nat.choose (a + b) a : ℝ) := by
      rw [mvCoeffReal_def, mvCoeff_top_fin2]
      simp [m]
    have hab_ge_half : (n : ℝ) * (r 0 + r 1) / 2 ≤ (a : ℝ) + (b : ℝ) := by
      linarith [show (2 : ℝ) ≤ (n : ℝ) * (r 0 + r 1) / 2 by linarith]
    have hsqrt_ge : √((r 0 + r 1) / (4 * r 0 * r 1)) * (√(n : ℝ))⁻¹ ≤
        √(((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ))) := by
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hfrac : (r 0 + r 1) / (4 * r 0 * r 1) * (n : ℝ)⁻¹ =
          (r 0 + r 1) / (4 * r 0 * r 1 * (n : ℝ)) := by ring
      rw [hfrac, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        (r 0 + r 1) * (2 * (a : ℝ) * (b : ℝ))
            ≤ (r 0 + r 1) * (2 * ((n : ℝ) * r 0) * ((n : ℝ) * r 1)) := by gcongr
        _ = ((n : ℝ) * (r 0 + r 1) / 2) * (4 * r 0 * r 1 * (n : ℝ)) := by ring
        _ ≤ ((a : ℝ) + (b : ℝ)) * (4 * r 0 * r 1 * (n : ℝ)) := by gcongr
    have hpow_ge : Real.exp ((n : ℝ) * y) * min 1 p * min 1 q ≤
        p ^ (-(a : ℤ)) * q ^ (-(b : ℤ)) := by
      rw [hexp_ny n]
      have hpa : p ^ (-(n : ℝ) * r 0) * min 1 p ≤ p ^ (-(a : ℤ)) := by
        have hdiff_nn : 0 ≤ (n : ℝ) * r 0 - (a : ℝ) := sub_nonneg.mpr ha_le
        have hdiff_le : (n : ℝ) * r 0 - (a : ℝ) ≤ 1 := by linarith
        have hmin_le : min 1 p ≤ p ^ ((n : ℝ) * r 0 - (a : ℝ)) := by
          rw [min_eq_right hp_lt1.le]
          simpa using Real.rpow_le_rpow_of_exponent_ge hp_pos hp_lt1.le hdiff_le
        calc
          p ^ (-(n : ℝ) * r 0) * min 1 p
              ≤ p ^ (-(n : ℝ) * r 0) * p ^ ((n : ℝ) * r 0 - (a : ℝ)) :=
                mul_le_mul_of_nonneg_left hmin_le (Real.rpow_nonneg hp_pos.le _)
          _ = p ^ ((-(n : ℝ) * r 0) + ((n : ℝ) * r 0 - (a : ℝ))) :=
                (Real.rpow_add hp_pos _ _).symm
          _ = p ^ (-(a : ℤ)) := by
                rw [← Real.rpow_intCast]
                congr 1
                push_cast
                ring
      have hqb : q ^ (-(n : ℝ) * r 1) * min 1 q ≤ q ^ (-(b : ℤ)) := by
        have hdiff_nn : 0 ≤ (n : ℝ) * r 1 - (b : ℝ) := sub_nonneg.mpr hb_le
        have hdiff_le : (n : ℝ) * r 1 - (b : ℝ) ≤ 1 := by linarith
        have hmin_le : min 1 q ≤ q ^ ((n : ℝ) * r 1 - (b : ℝ)) := by
          rw [min_eq_right hq_lt1.le]
          simpa using Real.rpow_le_rpow_of_exponent_ge hq_pos hq_lt1.le hdiff_le
        calc
          q ^ (-(n : ℝ) * r 1) * min 1 q
              ≤ q ^ (-(n : ℝ) * r 1) * q ^ ((n : ℝ) * r 1 - (b : ℝ)) :=
                mul_le_mul_of_nonneg_left hmin_le (Real.rpow_nonneg hq_pos.le _)
          _ = q ^ ((-(n : ℝ) * r 1) + ((n : ℝ) * r 1 - (b : ℝ))) :=
                (Real.rpow_add hq_pos _ _).symm
          _ = q ^ (-(b : ℤ)) := by
                rw [← Real.rpow_intCast]
                congr 1
                push_cast
                ring
      calc
        p ^ (-(n : ℝ) * r 0) * q ^ (-(n : ℝ) * r 1) * min 1 p * min 1 q
            = (p ^ (-(n : ℝ) * r 0) * min 1 p) * (q ^ (-(n : ℝ) * r 1) * min 1 q) := by ring
        _ ≤ p ^ (-(a : ℤ)) * q ^ (-(b : ℤ)) :=
            mul_le_mul hpa hqb (mul_nonneg (Real.rpow_nonneg hq_pos.le _)
              (le_min zero_le_one hq_pos.le)) (zpow_nonneg hp_pos.le _)
    have hkl_le_one : ((a : ℝ) + (b : ℝ)) *
        ((((a : ℝ) / ((a : ℝ) + (b : ℝ))) - p) ^ 2 / p +
          (((b : ℝ) / ((a : ℝ) + (b : ℝ))) - q) ^ 2 / q) ≤ 1 := by
      have hab_ge_nmin : (n : ℝ) * min (r 0) (r 1) ≤ (a : ℝ) + (b : ℝ) := by
        have h1 : (n : ℝ) * min (r 0) (r 1) ≤ (n : ℝ) * r 0 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hn_pos.le
        linarith [show (1 : ℝ) ≤ (b : ℝ) by exact_mod_cast hb1]
      have hdiff_p : |((a : ℝ) / ((a : ℝ) + (b : ℝ))) - p| ≤
          3 / ((n : ℝ) * min (r 0) (r 1)) := by
        have hid : ((a : ℝ) / ((a : ℝ) + (b : ℝ))) - p =
            ((a : ℝ) - (n : ℝ) * r 0 - p * (((a : ℝ) + (b : ℝ)) - (n : ℝ) * (r 0 + r 1))) /
              ((a : ℝ) + (b : ℝ)) := by
          dsimp only [p]
          field_simp [hab_pos.ne', hs_pos.ne']
          ring
        rw [hid, abs_div, abs_of_pos hab_pos]
        have hnum : |(a : ℝ) - (n : ℝ) * r 0 - p * (((a : ℝ) + (b : ℝ)) - (n : ℝ) * (r 0 + r 1))| ≤
            3 := by
          have h1 : |(a : ℝ) - (n : ℝ) * r 0| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          have h2 : |((a : ℝ) + (b : ℝ)) - (n : ℝ) * (r 0 + r 1)| ≤ 2 :=
            abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          calc
            |(a : ℝ) - (n : ℝ) * r 0 - p * (((a : ℝ) + (b : ℝ)) - (n : ℝ) * (r 0 + r 1))|
                ≤ |(a : ℝ) - (n : ℝ) * r 0| + |p * (((a : ℝ) + (b : ℝ)) - (n : ℝ) * (r 0 + r 1))| :=
                  abs_sub _ _
            _ = |(a : ℝ) - (n : ℝ) * r 0| + p * |((a : ℝ) + (b : ℝ)) - (n : ℝ) * (r 0 + r 1)| := by
                  rw [abs_mul, abs_of_pos hp_pos]
            _ ≤ 1 + 1 * 2 := by nlinarith [abs_nonneg (((a : ℝ) + (b : ℝ)) - (n : ℝ) * (r 0 + r 1))]
            _ = 3 := by norm_num
        exact (div_le_div_of_nonneg_right hnum hab_pos.le).trans
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) hab_ge_nmin)
      have hq_sub : ((b : ℝ) / ((a : ℝ) + (b : ℝ))) - q =
          -(((a : ℝ) / ((a : ℝ) + (b : ℝ))) - p) := by
        have hsum1 : (a : ℝ) / ((a : ℝ) + (b : ℝ)) + (b : ℝ) / ((a : ℝ) + (b : ℝ)) = 1 := by
          rw [← add_div, div_self hab_pos.ne']
        linarith [hpq]
      have hsq_p : (((a : ℝ) / ((a : ℝ) + (b : ℝ))) - p) ^ 2 ≤
          9 / ((n : ℝ) * min (r 0) (r 1)) ^ 2 := by
        have hpow := pow_le_pow_left₀ (abs_nonneg _) hdiff_p 2
        rw [sq_abs, div_pow] at hpow
        linarith [show (3 : ℝ) ^ 2 = 9 by norm_num]
      have hquad : (((a : ℝ) / ((a : ℝ) + (b : ℝ))) - p) ^ 2 / p +
          (((b : ℝ) / ((a : ℝ) + (b : ℝ))) - q) ^ 2 / q ≤
          9 * (1 / p + 1 / q) / ((n : ℝ) * min (r 0) (r 1)) ^ 2 := by
        rw [hq_sub, neg_sq]
        have heq : (((a : ℝ) / ((a : ℝ) + (b : ℝ))) - p) ^ 2 / p +
            (((a : ℝ) / ((a : ℝ) + (b : ℝ))) - p) ^ 2 / q =
            (((a : ℝ) / ((a : ℝ) + (b : ℝ))) - p) ^ 2 * (1 / p + 1 / q) := by ring
        rw [heq]
        calc
          (((a : ℝ) / ((a : ℝ) + (b : ℝ))) - p) ^ 2 * (1 / p + 1 / q)
              ≤ (9 / ((n : ℝ) * min (r 0) (r 1)) ^ 2) * (1 / p + 1 / q) :=
                mul_le_mul_of_nonneg_right hsq_p (by positivity)
          _ = 9 * (1 / p + 1 / q) / ((n : ℝ) * min (r 0) (r 1)) ^ 2 := by ring
      have hn_quad : 9 * (r 0 + r 1) * (1 / p + 1 / q) / (min (r 0) (r 1)) ^ 2 ≤ (n : ℝ) := by
        have h1 : 9 * (r 0 + r 1) * (1 / p + 1 / q) / (min (r 0) (r 1)) ^ 2 ≤ (N₀ : ℝ) := by
          dsimp only [N₀]
          push_cast
          have hterm_nn : 0 ≤ (2 * δ + 4) / min (r 0) (r 1) := by positivity
          linarith [Nat.le_ceil ((2 * δ + 4) / min (r 0) (r 1) +
            9 * (r 0 + r 1) * (1 / p + 1 / q) / (min (r 0) (r 1)) ^ 2)]
        exact h1.trans (Nat.cast_le.mpr hn)
      calc
        ((a : ℝ) + (b : ℝ)) *
            ((((a : ℝ) / ((a : ℝ) + (b : ℝ))) - p) ^ 2 / p +
              (((b : ℝ) / ((a : ℝ) + (b : ℝ))) - q) ^ 2 / q)
            ≤ ((n : ℝ) * (r 0 + r 1)) * (9 * (1 / p + 1 / q) / ((n : ℝ) * min (r 0) (r 1)) ^ 2) :=
              mul_le_mul (by linarith) hquad (by positivity) (by positivity)
        _ = (9 * (r 0 + r 1) * (1 / p + 1 / q) / (min (r 0) (r 1)) ^ 2) / (n : ℝ) := by
              rw [mul_pow]
              field_simp [hn_pos.ne', hminr_pos.ne']
        _ ≤ 1 := (div_le_one hn_pos).mpr hn_quad
    have hexp_kl : Real.exp (-1) ≤
        Real.exp (-(((a : ℝ) + (b : ℝ)) *
          ((((a : ℝ) / ((a : ℝ) + (b : ℝ))) - p) ^ 2 / p +
            (((b : ℝ) / ((a : ℝ) + (b : ℝ))) - q) ^ 2 / q))) :=
      Real.exp_le_exp.mpr (neg_le_neg hkl_le_one)
    rw [hexp_dim n hn1]
    have hlow_prod : K_lo * Real.exp ((n : ℝ) * y) * (√(n : ℝ))⁻¹ ≤
        (Nat.choose (a + b) a : ℝ) := by
      have hc0 : 0 ≤ √Real.pi / (Real.exp 1 / √2) ^ 2 := by positivity
      have h1 : (√Real.pi / (Real.exp 1 / √2) ^ 2) *
          (√((r 0 + r 1) / (4 * r 0 * r 1)) * (√(n : ℝ))⁻¹) *
          (Real.exp ((n : ℝ) * y) * min 1 p * min 1 q) * Real.exp (-1) ≤
          (√Real.pi / (Real.exp 1 / √2) ^ 2) *
            √(((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ))) *
            (p ^ (-(a : ℤ)) * q ^ (-(b : ℤ))) *
            Real.exp (-(((a : ℝ) + (b : ℝ)) *
              ((((a : ℝ) / ((a : ℝ) + (b : ℝ))) - p) ^ 2 / p +
                (((b : ℝ) / ((a : ℝ) + (b : ℝ))) - q) ^ 2 / q))) := by
        gcongr
      calc
        K_lo * Real.exp ((n : ℝ) * y) * (√(n : ℝ))⁻¹
            = (√Real.pi / (Real.exp 1 / √2) ^ 2) *
                (√((r 0 + r 1) / (4 * r 0 * r 1)) * (√(n : ℝ))⁻¹) *
                (Real.exp ((n : ℝ) * y) * min 1 p * min 1 q) * Real.exp (-1) := by
              dsimp only [K_lo]
              ring
        _ ≤ (√Real.pi / (Real.exp 1 / √2) ^ 2) *
              √(((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ))) *
              p ^ (-(a : ℤ)) * q ^ (-(b : ℤ)) *
              Real.exp (-(((a : ℝ) + (b : ℝ)) *
                ((((a : ℝ) / ((a : ℝ) + (b : ℝ))) - p) ^ 2 / p +
                  (((b : ℝ) / ((a : ℝ) + (b : ℝ))) - q) ^ 2 / q))) := by
              linarith [show (√Real.pi / (Real.exp 1 / √2) ^ 2) *
                  √(((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ))) *
                  (p ^ (-(a : ℤ)) * q ^ (-(b : ℤ))) *
                  Real.exp (-(((a : ℝ) + (b : ℝ)) *
                    ((((a : ℝ) / ((a : ℝ) + (b : ℝ))) - p) ^ 2 / p +
                      (((b : ℝ) / ((a : ℝ) + (b : ℝ))) - q) ^ 2 / q))) =
                (√Real.pi / (Real.exp 1 / √2) ^ 2) *
                  √(((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ))) *
                  p ^ (-(a : ℤ)) * q ^ (-(b : ℤ)) *
                  Real.exp (-(((a : ℝ) + (b : ℝ)) *
                    ((((a : ℝ) / ((a : ℝ) + (b : ℝ))) - p) ^ 2 / p +
                      (((b : ℝ) / ((a : ℝ) + (b : ℝ))) - q) ^ 2 / q))) by ring]
        _ ≤ (Nat.choose (a + b) a : ℝ) := hst
    exact hlow_prod.trans (hcoeff_m ▸ hm_le_sum)
  · rw [hexp_dim n hn1, neighborhoodCoeffSum_def]
    have hterm_le : ∀ m ∈ neighborhoodFinset r n δ,
        mvCoeffReal (⊤ : Language (Fin 2)) m ≤
          ((Real.exp 1 / √2) / Real.pi) * √((r 0 + r 1) / (r 0 * r 1)) *
            (p⁻¹) ^ (Nat.ceil δ) * (q⁻¹) ^ (Nat.ceil δ) *
            Real.exp ((n : ℝ) * y) * (√(n : ℝ))⁻¹ := by
      intro m hm
      rw [mem_neighborhoodFinset_iff, vecL1Norm_def, Fin.sum_univ_two] at hm
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hm
      have habs0 : |(m 0 : ℝ) - (n : ℝ) * r 0| ≤ δ := by
        linarith [abs_nonneg ((m 1 : ℝ) - (n : ℝ) * r 1)]
      have habs1 : |(m 1 : ℝ) - (n : ℝ) * r 1| ≤ δ := by
        linarith [abs_nonneg ((m 0 : ℝ) - (n : ℝ) * r 0)]
      rcases abs_sub_le_iff.mp habs0 with ⟨h0_hi, h0_lo⟩
      rcases abs_sub_le_iff.mp habs1 with ⟨h1_hi, h1_lo⟩
      have hm0_ge_half : (n : ℝ) * r 0 / 2 ≤ (m 0 : ℝ) := by linarith
      have hm1_ge_half : (n : ℝ) * r 1 / 2 ≤ (m 1 : ℝ) := by linarith
      have hm0_pos : (0 : ℝ) < (m 0 : ℝ) := by linarith
      have hm1_pos : (0 : ℝ) < (m 1 : ℝ) := by linarith
      have hm0_1 : 1 ≤ m 0 := Nat.cast_pos.mp hm0_pos
      have hm1_1 : 1 ≤ m 1 := Nat.cast_pos.mp hm1_pos
      have hst := (stirling_choose_bounds hm0_1 hm1_1 hp_pos hq_pos hpq).2
      have hsqrt_le : √(((m 0 : ℝ) + (m 1 : ℝ)) / (2 * (m 0 : ℝ) * (m 1 : ℝ))) ≤
          √((r 0 + r 1) / (r 0 * r 1)) * (√(n : ℝ))⁻¹ := by
        rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        have hsplit : ((m 0 : ℝ) + (m 1 : ℝ)) / (2 * (m 0 : ℝ) * (m 1 : ℝ)) =
            1 / (2 * (m 1 : ℝ)) + 1 / (2 * (m 0 : ℝ)) := by
          field_simp [hm0_pos.ne', hm1_pos.ne']
        have hrhs : ((r 0 + r 1) / (r 0 * r 1)) * (n : ℝ)⁻¹ =
            1 / ((n : ℝ) * r 1) + 1 / ((n : ℝ) * r 0) := by
          field_simp [hr₀.ne', hr₁.ne', hn_pos.ne']
        rw [hsplit, hrhs]
        exact add_le_add
          (one_div_le_one_div_of_le (by positivity) (by linarith))
          (one_div_le_one_div_of_le (by positivity) (by linarith))
      have hceil_δ : δ ≤ (Nat.ceil δ : ℝ) := Nat.le_ceil δ
      have hpow_le : p ^ (-(m 0 : ℤ)) * q ^ (-(m 1 : ℤ)) ≤
          Real.exp ((n : ℝ) * y) * (p⁻¹) ^ (Nat.ceil δ) * (q⁻¹) ^ (Nat.ceil δ) := by
        rw [hexp_ny n]
        have hpa : p ^ (-(m 0 : ℤ)) ≤ p ^ (-(n : ℝ) * r 0) * (p⁻¹) ^ (Nat.ceil δ) := by
          rw [← Real.rpow_intCast, ← Real.rpow_natCast, Real.inv_rpow hp_pos.le,
            ← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos]
          refine Real.rpow_le_rpow_of_exponent_ge hp_pos hp_lt1.le ?_
          push_cast
          linarith
        have hqb : q ^ (-(m 1 : ℤ)) ≤ q ^ (-(n : ℝ) * r 1) * (q⁻¹) ^ (Nat.ceil δ) := by
          rw [← Real.rpow_intCast, ← Real.rpow_natCast, Real.inv_rpow hq_pos.le,
            ← Real.rpow_neg hq_pos.le, ← Real.rpow_add hq_pos]
          refine Real.rpow_le_rpow_of_exponent_ge hq_pos hq_lt1.le ?_
          push_cast
          linarith
        calc
          p ^ (-(m 0 : ℤ)) * q ^ (-(m 1 : ℤ))
              ≤ (p ^ (-(n : ℝ) * r 0) * (p⁻¹) ^ (Nat.ceil δ)) *
                  (q ^ (-(n : ℝ) * r 1) * (q⁻¹) ^ (Nat.ceil δ)) :=
                mul_le_mul hpa hqb (zpow_nonneg hq_pos.le _) (by positivity)
          _ = p ^ (-(n : ℝ) * r 0) * q ^ (-(n : ℝ) * r 1) *
                (p⁻¹) ^ (Nat.ceil δ) * (q⁻¹) ^ (Nat.ceil δ) := by ring
      rw [mvCoeffReal_def, mvCoeff_top_fin2]
      have hst_c : 0 ≤ (Real.exp 1 / √2) / Real.pi := by positivity
      calc
        (Nat.choose (m 0 + m 1) (m 0) : ℝ)
            ≤ ((Real.exp 1 / √2) / Real.pi) *
                √(((m 0 : ℝ) + (m 1 : ℝ)) / (2 * (m 0 : ℝ) * (m 1 : ℝ))) *
                (p ^ (-(m 0 : ℤ)) * q ^ (-(m 1 : ℤ))) := by
              linarith [show ((Real.exp 1 / √2) / Real.pi) *
                  √(((m 0 : ℝ) + (m 1 : ℝ)) / (2 * (m 0 : ℝ) * (m 1 : ℝ))) *
                  (p ^ (-(m 0 : ℤ)) * q ^ (-(m 1 : ℤ))) =
                ((Real.exp 1 / √2) / Real.pi) *
                  √(((m 0 : ℝ) + (m 1 : ℝ)) / (2 * (m 0 : ℝ) * (m 1 : ℝ))) *
                  p ^ (-(m 0 : ℤ)) * q ^ (-(m 1 : ℤ)) by ring]
        _ ≤ ((Real.exp 1 / √2) / Real.pi) *
              (√((r 0 + r 1) / (r 0 * r 1)) * (√(n : ℝ))⁻¹) *
              (Real.exp ((n : ℝ) * y) * (p⁻¹) ^ (Nat.ceil δ) * (q⁻¹) ^ (Nat.ceil δ)) := by
              gcongr
        _ = ((Real.exp 1 / √2) / Real.pi) * √((r 0 + r 1) / (r 0 * r 1)) *
              (p⁻¹) ^ (Nat.ceil δ) * (q⁻¹) ^ (Nat.ceil δ) *
              Real.exp ((n : ℝ) * y) * (√(n : ℝ))⁻¹ := by ring
    refine (Finset.sum_le_card_nsmul _ _ _ hterm_le).trans ?_
    rw [nsmul_eq_mul]
    have hcard : ((neighborhoodFinset r n δ).card : ℝ) ≤ ((2 * Nat.ceil δ + 3) ^ 2 : ℝ) := by
      have hc := card_neighborhoodFinset_le r n δ
      rw [Fintype.card_fin] at hc
      exact_mod_cast hc
    calc
      ((neighborhoodFinset r n δ).card : ℝ) *
          (((Real.exp 1 / √2) / Real.pi) * √((r 0 + r 1) / (r 0 * r 1)) *
            (p⁻¹) ^ (Nat.ceil δ) * (q⁻¹) ^ (Nat.ceil δ) *
            Real.exp ((n : ℝ) * y) * (√(n : ℝ))⁻¹)
          ≤ ((2 * Nat.ceil δ + 3) ^ 2 : ℝ) *
              (((Real.exp 1 / √2) / Real.pi) * √((r 0 + r 1) / (r 0 * r 1)) *
                (p⁻¹) ^ (Nat.ceil δ) * (q⁻¹) ^ (Nat.ceil δ) *
                Real.exp ((n : ℝ) * y) * (√(n : ℝ))⁻¹) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = K_hi * Real.exp ((n : ℝ) * y) * (√(n : ℝ))⁻¹ := by
            dsimp only [K_hi]
            ring

end BinaryFreeMonoidWitnesses

end Language
