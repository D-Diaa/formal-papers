module

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf

/-!
# Beta Order Probabilities and Polynomial Tails of the Regularized Incomplete Beta Function

This module establishes the finite binomial tail identity for the regularized incomplete Beta
function at integer shape parameters (Abramowitz and Stegun, 26.5.7) and the exact order
probability `P(X₂ ≤ X₁)` for independent Beta-distributed random variables `X₁ ~ Beta(d₁ + 1,
n₁ - d₁ + 1)` and `X₂ ~ Beta(d₂ + 1, n₂ - d₂ + 1)` with nonnegative integer offsets `0 ≤ d₁ ≤ n₁`
and `0 ≤ d₂ ≤ n₂`, proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.one_sub_regularizedIncompleteBeta_nat`: expresses
  `1 - I_t(d + 1, n - d + 1)` for `0 ≤ d ≤ n` and `t ∈ [0, 1]` as the binomial tail polynomial
  `∑ i ∈ Finset.range (d + 1), (Nat.choose (n + 1) i : ℝ) * t ^ i * (1 - t) ^ (n + 1 - i)`.
- `ProbabilityTheory.betaMeasure_prod_le_real`: evaluates the product-measure probability
  `((betaMeasure (d₁ + 1) (n₁ - d₁ + 1)).prod (betaMeasure (d₂ + 1) (n₂ - d₂ + 1))).real
  {p : ℝ × ℝ | p.2 ≤ p.1}` as the exact Beta-binomial sum
  `((Nat.choose (n₁ + n₂ + 2) (n₁ + 1) : ℝ))⁻¹ * ∑ i ∈ Finset.range (d₁ + 1),
  (Nat.choose (d₂ + i) d₂ : ℝ) * (Nat.choose (n₁ + n₂ + 1 - d₂ - i) (n₂ - d₂) : ℝ)`.
-/

public section

noncomputable section

open MeasureTheory Set

namespace ProbabilityTheory

private lemma gamma_choose_term_nat {d n : ℕ} (hd : d + 1 ≤ n) :
    Real.Gamma (((d : ℝ) + 1) + (((n - (d + 1) : ℕ) : ℝ) + 1) + 1) /
        (Real.Gamma (((d : ℝ) + 1) + 1) * Real.Gamma ((((n - (d + 1) : ℕ) : ℝ) + 1) + 1)) =
      (Nat.choose (n + 1) (d + 1) : ℝ) := by
  have h1 :
      ((d : ℝ) + 1) + (((n - (d + 1) : ℕ) : ℝ) + 1) + 1 = ((n + 1 : ℕ) : ℝ) + 1 := by
    have hnat : d + 1 + (n - (d + 1) + 1) + 1 = n + 1 + 1 := by omega
    exact_mod_cast hnat
  have h2 : ((d : ℝ) + 1) + 1 = ((d + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have h3 : (((n - (d + 1) : ℕ) : ℝ) + 1) + 1 = ((n + 1 - (d + 1) : ℕ) : ℝ) + 1 := by
    have hnat : n - (d + 1) + 1 + 1 = n + 1 - (d + 1) + 1 := by omega
    exact_mod_cast hnat
  rw [h1, h2, h3, Real.Gamma_nat_eq_factorial (n + 1), Real.Gamma_nat_eq_factorial (d + 1),
    Real.Gamma_nat_eq_factorial (n + 1 - (d + 1))]
  have hle : d + 1 ≤ n + 1 := Nat.le_succ_of_le hd
  have hdiv : (d + 1).factorial * (n + 1 - (d + 1)).factorial ∣ (n + 1).factorial :=
    Nat.factorial_mul_factorial_dvd_factorial hle
  rw [Nat.choose_eq_factorial_div_factorial hle, Nat.cast_div hdiv (by positivity)]
  push_cast
  ring

/-- Polynomial binomial-tail representation of the upper tail of the regularized incomplete Beta
function at positive integer shape parameters: for `0 ≤ d ≤ n` and `t ∈ [0, 1]`,
`1 - I_t(d + 1, n - d + 1) = ∑ i ∈ Finset.range (d + 1), Nat.choose (n + 1) i * t ^ i *
(1 - t) ^ (n + 1 - i)`. -/
theorem one_sub_regularizedIncompleteBeta_nat (d n : ℕ) (hd : d ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 - TauCeti.regularizedIncompleteBeta ((d : ℝ) + 1) ((n - d : ℕ) + 1) t =
      ∑ i ∈ Finset.range (d + 1), (Nat.choose (n + 1) i : ℝ) * t ^ i * (1 - t) ^ (n + 1 - i) := by
  induction d with
  | zero =>
    have hb : (0 : ℝ) < ((n - 0 : ℕ) : ℝ) + 1 := by positivity
    rw [Nat.cast_zero, zero_add, TauCeti.regularizedIncompleteBeta_one_left hb ht.1 ht.2,
      sub_sub_cancel, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      mul_one, one_mul, Nat.sub_zero, Nat.sub_zero, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  | succ d ih =>
    have hd_le : d ≤ n := Nat.le_of_succ_le hd
    have ha : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < ((n - (d + 1) : ℕ) : ℝ) + 1 := by positivity
    have hb_succ :
        (((n - (d + 1) : ℕ) : ℝ) + 1) + 1 = ((n - d : ℕ) : ℝ) + 1 := by
      have hnat : n - (d + 1) + 1 + 1 = n - d + 1 := by omega
      exact_mod_cast hnat
    have ha_succ : ((d : ℝ) + 1) + 1 = ((d + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hstep :=
      TauCeti.regularizedIncompleteBeta_add_one_right_sub_add_one_left ha.le hb ht.1 ht.2
    rw [Finset.sum_range_succ, ← ih hd_le]
    have hcoeff := gamma_choose_term_nat hd
    have hpow_t : t ^ ((d : ℝ) + 1) = t ^ (d + 1) := by
      rw [← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    have hpow_1t : (1 - t) ^ (((n - (d + 1) : ℕ) : ℝ) + 1) = (1 - t) ^ (n + 1 - (d + 1)) := by
      rw [← Real.rpow_natCast]
      congr 1
      have hnat : n - (d + 1) + 1 = n + 1 - (d + 1) := by omega
      exact_mod_cast hnat
    rw [hcoeff, hpow_t, hpow_1t, hb_succ, ha_succ] at hstep
    linear_combination hstep

private lemma measureReal_Ici_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    (betaMeasure a b).real (Set.Ici t) = 1 - TauCeti.regularizedIncompleteBeta a b t := by
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have hsingle : (betaMeasure a b) {t} = 0 := by
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
      withDensity_apply _ (measurableSet_singleton t),
      Measure.restrict_zero_set Real.volume_singleton, lintegral_zero_measure]
  have hunion : Set.Ici t = {t} ∪ Set.Ioi t := by
    ext x
    simp [le_iff_eq_or_lt]
  have hdisj : Disjoint ({t} : Set ℝ) (Set.Ioi t) := by
    simp
  have hreal :
      (betaMeasure a b).real (Set.Ici t) = (betaMeasure a b).real (Set.Ioi t) := by
    rw [hunion, measureReal_union hdisj measurableSet_Ioi]
    simp [Measure.real, hsingle]
  rw [hreal, TauCeti.Probability.measureReal_Ioi_betaMeasure ha hb t]

private lemma betaMeasure_prod_le_real_eq_integral {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    ((betaMeasure a₁ b₁).prod (betaMeasure a₂ b₂)).real {p : ℝ × ℝ | p.2 ≤ p.1} =
      (beta a₂ b₂)⁻¹ *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t ^ (a₂ - 1) * (1 - t) ^ (b₂ - 1)) *
            (1 - TauCeti.regularizedIncompleteBeta a₁ b₁ t) := by
  have : IsProbabilityMeasure (betaMeasure a₁ b₁) := isProbabilityMeasureBeta ha₁ hb₁
  have : IsProbabilityMeasure (betaMeasure a₂ b₂) := isProbabilityMeasureBeta ha₂ hb₂
  let s : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hs : MeasurableSet s := (isClosed_le continuous_snd continuous_fst).measurableSet
  have hprod :
      ((betaMeasure a₁ b₁).prod (betaMeasure a₂ b₂)) s =
        ∫⁻ t, ENNReal.ofReal (1 - TauCeti.regularizedIncompleteBeta a₁ b₁ t)
          ∂(betaMeasure a₂ b₂) := by
    rw [Measure.prod_apply_symm hs]
    refine lintegral_congr fun t ↦ ?_
    have hpre : (fun x ↦ (x, t)) ⁻¹' s = Set.Ici t := rfl
    rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top (betaMeasure a₁ b₁) (Set.Ici t))]
    change ENNReal.ofReal ((betaMeasure a₁ b₁).real (Set.Ici t)) = _
    rw [measureReal_Ici_betaMeasure ha₁ hb₁ t]
  have hcont : Continuous fun t : ℝ ↦ 1 - TauCeti.regularizedIncompleteBeta a₁ b₁ t :=
    continuous_const.sub (TauCeti.continuous_regularizedIncompleteBeta ha₁.ne' b₁)
  have hnonneg :
      ∀ᵐ t ∂(betaMeasure a₂ b₂), 0 ≤ 1 - TauCeti.regularizedIncompleteBeta a₁ b₁ t :=
    Filter.Eventually.of_forall fun t ↦
      sub_nonneg.mpr (TauCeti.regularizedIncompleteBeta_le_one a₁ b₁ t)
  have hint :
      ∫ t, (1 - TauCeti.regularizedIncompleteBeta a₁ b₁ t) ∂(betaMeasure a₂ b₂) =
        ((betaMeasure a₁ b₁).prod (betaMeasure a₂ b₂)).real s := by
    rw [integral_eq_lintegral_of_nonneg_ae hnonneg hcont.aestronglyMeasurable, ← hprod]
    rfl
  rw [← hint, TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha₂ hb₂]
  simp [one_div, smul_eq_mul]

private lemma beta_choose_ratio_nat {d₁ n₁ d₂ n₂ i : ℕ}
    (hd₁ : d₁ ≤ n₁) (hd₂ : d₂ ≤ n₂) (hi : i ≤ d₁) :
    (beta ((d₂ : ℝ) + 1) (((n₂ - d₂ : ℕ) : ℝ) + 1))⁻¹ *
        ((Nat.choose (n₁ + 1) i : ℝ) *
          beta (((d₂ + i : ℕ) : ℝ) + 1) (((n₁ + n₂ + 1 - d₂ - i : ℕ) : ℝ) + 1)) =
      ((Nat.choose (n₁ + n₂ + 2) (n₁ + 1) : ℝ))⁻¹ *
        ((Nat.choose (d₂ + i) d₂ : ℝ) * (Nat.choose (n₁ + n₂ + 1 - d₂ - i) (n₂ - d₂) : ℝ)) := by
  have hb₁ :
      beta ((d₂ : ℝ) + 1) (((n₂ - d₂ : ℕ) : ℝ) + 1) =
        (d₂.factorial : ℝ) * ((n₂ - d₂).factorial : ℝ) / ((n₂ + 1).factorial : ℝ) := by
    rw [beta]
    have hsum : ((d₂ : ℝ) + 1) + (((n₂ - d₂ : ℕ) : ℝ) + 1) = ((n₂ + 1 : ℕ) : ℝ) + 1 := by
      have hnat : d₂ + 1 + (n₂ - d₂ + 1) = n₂ + 1 + 1 := by omega
      exact_mod_cast hnat
    rw [hsum, Real.Gamma_nat_eq_factorial d₂, Real.Gamma_nat_eq_factorial (n₂ - d₂),
      Real.Gamma_nat_eq_factorial (n₂ + 1)]
  have hb₂ :
      beta (((d₂ + i : ℕ) : ℝ) + 1) (((n₁ + n₂ + 1 - d₂ - i : ℕ) : ℝ) + 1) =
        ((d₂ + i).factorial : ℝ) * ((n₁ + n₂ + 1 - d₂ - i).factorial : ℝ) /
          ((n₁ + n₂ + 2).factorial : ℝ) := by
    rw [beta]
    have hsum :
        (((d₂ + i : ℕ) : ℝ) + 1) + (((n₁ + n₂ + 1 - d₂ - i : ℕ) : ℝ) + 1) =
          ((n₁ + n₂ + 2 : ℕ) : ℝ) + 1 := by
      have hnat : d₂ + i + 1 + (n₁ + n₂ + 1 - d₂ - i + 1) = n₁ + n₂ + 2 + 1 := by omega
      exact_mod_cast hnat
    rw [hsum, Real.Gamma_nat_eq_factorial (d₂ + i),
      Real.Gamma_nat_eq_factorial (n₁ + n₂ + 1 - d₂ - i),
      Real.Gamma_nat_eq_factorial (n₁ + n₂ + 2)]
  have hc₁ :
      (Nat.choose (n₁ + 1) i : ℝ) =
        ((n₁ + 1).factorial : ℝ) / ((i.factorial : ℝ) * ((n₁ + 1 - i).factorial : ℝ)) := by
    have hle : i ≤ n₁ + 1 := by omega
    have hdvd : i.factorial * (n₁ + 1 - i).factorial ∣ (n₁ + 1).factorial :=
      Nat.factorial_mul_factorial_dvd_factorial hle
    rw [Nat.choose_eq_factorial_div_factorial hle, Nat.cast_div hdvd (by positivity), Nat.cast_mul]
  have hc₂ :
      (Nat.choose (n₁ + n₂ + 2) (n₁ + 1) : ℝ) =
        ((n₁ + n₂ + 2).factorial : ℝ) /
          (((n₁ + 1).factorial : ℝ) * ((n₂ + 1).factorial : ℝ)) := by
    have hle : n₁ + 1 ≤ n₁ + n₂ + 2 := by omega
    have heq : n₁ + n₂ + 2 - (n₁ + 1) = n₂ + 1 := by omega
    have hdvd : (n₁ + 1).factorial * (n₂ + 1).factorial ∣ (n₁ + n₂ + 2).factorial := by
      simpa [heq] using Nat.factorial_mul_factorial_dvd_factorial hle
    rw [Nat.choose_eq_factorial_div_factorial hle, heq, Nat.cast_div hdvd (by positivity),
      Nat.cast_mul]
  have hc₃ :
      (Nat.choose (d₂ + i) d₂ : ℝ) =
        ((d₂ + i).factorial : ℝ) / ((d₂.factorial : ℝ) * (i.factorial : ℝ)) := by
    have hle : d₂ ≤ d₂ + i := Nat.le_add_right d₂ i
    have heq : d₂ + i - d₂ = i := Nat.add_sub_cancel_left d₂ i
    have hdvd : d₂.factorial * i.factorial ∣ (d₂ + i).factorial := by
      simpa [heq] using Nat.factorial_mul_factorial_dvd_factorial hle
    rw [Nat.choose_eq_factorial_div_factorial hle, heq, Nat.cast_div hdvd (by positivity),
      Nat.cast_mul]
  have hc₄ :
      (Nat.choose (n₁ + n₂ + 1 - d₂ - i) (n₂ - d₂) : ℝ) =
        ((n₁ + n₂ + 1 - d₂ - i).factorial : ℝ) /
          (((n₂ - d₂).factorial : ℝ) * ((n₁ + 1 - i).factorial : ℝ)) := by
    have hle : n₂ - d₂ ≤ n₁ + n₂ + 1 - d₂ - i := by omega
    have heq : n₁ + n₂ + 1 - d₂ - i - (n₂ - d₂) = n₁ + 1 - i := by omega
    have hdvd :
        (n₂ - d₂).factorial * (n₁ + 1 - i).factorial ∣ (n₁ + n₂ + 1 - d₂ - i).factorial := by
      simpa [heq] using Nat.factorial_mul_factorial_dvd_factorial hle
    rw [Nat.choose_eq_factorial_div_factorial hle, heq, Nat.cast_div hdvd (by positivity),
      Nat.cast_mul]
  rw [hb₁, hb₂, hc₁, hc₂, hc₃, hc₄]
  have hf1 : (d₂.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((n₂ - d₂).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((n₂ + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf4 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf5 : ((n₁ + 1 - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf6 : ((n₁ + n₂ + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf7 : ((n₁ + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hf1, hf2, hf3, hf4, hf5, hf6, hf7]

private lemma integrableOn_Ioo_pow_mul_one_sub_pow (a b : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ a * (1 - t) ^ b) (Set.Ioo (0 : ℝ) 1) := by
  have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have h := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
  simp only [add_sub_cancel_right, Real.rpow_natCast]

private lemma integral_Ioo_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ a * (1 - t) ^ b =
      beta ((a : ℝ) + 1) ((b : ℝ) + 1) := by
  have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← TauCeti.integral_rpow_mul_one_sub_rpow ha hb]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [add_sub_cancel_right, Real.rpow_natCast]

private lemma integrableOn_finset_sum_Ioo {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioo (0 : ℝ) 1)) :
    IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) (Set.Ioo (0 : ℝ) 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_Ioo {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioo (0 : ℝ) 1)) :
    ∫ t in Set.Ioo (0 : ℝ) 1, ∑ i ∈ s, f i t =
      ∑ i ∈ s, ∫ t in Set.Ioo (0 : ℝ) 1, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa : IntegrableOn (f a) (Set.Ioo (0 : ℝ) 1) := hf a (Finset.mem_insert_self a s)
    have hf' : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioo (0 : ℝ) 1) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add hfa (integrableOn_finset_sum_Ioo s f hf'), ih hf']

/-- Exact probability `P(X₂ ≤ X₁)` for independent Beta random variables
`X₁ ~ Beta(d₁ + 1, n₁ - d₁ + 1)` and `X₂ ~ Beta(d₂ + 1, n₂ - d₂ + 1)` with integer parameters
`0 ≤ d₁ ≤ n₁` and `0 ≤ d₂ ≤ n₂`. -/
theorem betaMeasure_prod_le_real (d₁ n₁ d₂ n₂ : ℕ) (hd₁ : d₁ ≤ n₁) (hd₂ : d₂ ≤ n₂) :
    ((betaMeasure ((d₁ : ℝ) + 1) ((n₁ - d₁ : ℕ) + 1)).prod
        (betaMeasure ((d₂ : ℝ) + 1) ((n₂ - d₂ : ℕ) + 1))).real {p : ℝ × ℝ | p.2 ≤ p.1} =
      ((Nat.choose (n₁ + n₂ + 2) (n₁ + 1) : ℝ))⁻¹ *
        ∑ i ∈ Finset.range (d₁ + 1),
          (Nat.choose (d₂ + i) d₂ : ℝ) * (Nat.choose (n₁ + n₂ + 1 - d₂ - i) (n₂ - d₂) : ℝ) := by
  have ha₁ : (0 : ℝ) < (d₁ : ℝ) + 1 := by positivity
  have hb₁ : (0 : ℝ) < ((n₁ - d₁ : ℕ) : ℝ) + 1 := by positivity
  have ha₂ : (0 : ℝ) < (d₂ : ℝ) + 1 := by positivity
  have hb₂ : (0 : ℝ) < ((n₂ - d₂ : ℕ) : ℝ) + 1 := by positivity
  rw [betaMeasure_prod_le_real_eq_integral ha₁ hb₁ ha₂ hb₂]
  have hcongr :
      ∫ t in Set.Ioo (0 : ℝ) 1,
          (t ^ (((d₂ : ℝ) + 1) - 1) * (1 - t) ^ ((((n₂ - d₂ : ℕ) : ℝ) + 1) - 1)) *
            (1 - TauCeti.regularizedIncompleteBeta ((d₁ : ℝ) + 1) (((n₁ - d₁ : ℕ) : ℝ) + 1) t) =
        ∫ t in Set.Ioo (0 : ℝ) 1,
          ∑ i ∈ Finset.range (d₁ + 1),
            (Nat.choose (n₁ + 1) i : ℝ) * (t ^ (d₂ + i) * (1 - t) ^ (n₁ + n₂ + 1 - d₂ - i)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [one_sub_regularizedIncompleteBeta_nat d₁ n₁ hd₁ (Ioo_subset_Icc_self ht)]
    simp only [add_sub_cancel_right, Real.rpow_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hexp : n₂ - d₂ + (n₁ + 1 - i) = n₁ + n₂ + 1 - d₂ - i := by omega
    calc
      t ^ d₂ * (1 - t) ^ (n₂ - d₂) *
          ((Nat.choose (n₁ + 1) i : ℝ) * t ^ i * (1 - t) ^ (n₁ + 1 - i)) =
        (Nat.choose (n₁ + 1) i : ℝ) * ((t ^ d₂ * t ^ i) * ((1 - t) ^ (n₂ - d₂) *
          (1 - t) ^ (n₁ + 1 - i))) := by ring
      _ = (Nat.choose (n₁ + 1) i : ℝ) * (t ^ (d₂ + i) * (1 - t) ^ (n₁ + n₂ + 1 - d₂ - i)) := by
        rw [← pow_add, ← pow_add, hexp]
  rw [hcongr,
    integral_finset_sum_Ioo _ _ fun i _ ↦ (integrableOn_Ioo_pow_mul_one_sub_pow _ _).const_mul _,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [integral_const_mul, integral_Ioo_pow_mul_one_sub_pow,
    beta_choose_ratio_nat hd₁ hd₂ hi_le]

end ProbabilityTheory
