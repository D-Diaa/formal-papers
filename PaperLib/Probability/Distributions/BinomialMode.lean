module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw

/-!
# Unimodality, Mode, and Anti-Concentration of Binomial Distributions

This module establishes elementary unimodality and quantitative point-mass anti-concentration
bounds for the discrete binomial distribution `ProbabilityTheory.binomial` (`Bin(n, q)` on `ℕ`):

- **PMF ratio and unimodality**: adjacent-term recurrence
  `((k : ℝ) + 1) * (1 - (q : ℝ)) * Bin(n, q).real {k + 1} =`
  `((n : ℝ) - k) * (q : ℝ) * Bin(n, q).real {k}`
  derived directly from `binomial_real_singleton` and `Nat.choose_succ_right_eq`, monotonicity up
  to `((n : ℝ) + 1) * (q : ℝ)`, antitonicity from the canonical mode
  `⌊((n : ℝ) + 1) * (q : ℝ)⌋₊`, and global mode dominance across `ℕ`.
- **Uniform point-mass anti-concentration**: for `1 ≤ n` and `0 < (q : ℝ) < 1`, every singleton
  mass satisfies `Bin(n, q).real {k} ≤ 4 / Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))`, proved
  via an elementary neighborhood lower bound around the mode using Bernoulli's inequality without
  Stirling's formula, yielding corresponding finite-set bounds and `HasLaw` transfers.
- **Witnesses and sharpness**: global `1 / ((n : ℝ) + 1)` lower bound at the mode, symmetric
  `Θ(1 / √n)` matching lower bound at `q = 1 / 2`, rare-event `q = 1 / (2 * n)` witness showing
  `n * q * (1 - q) → ∞` is required, and concrete `Bin(2, 1 / 2)` and `Bin(4, 1 / 2)` witnesses.

## Main declarations

- `ProbabilityTheory.mul_binomial_real_singleton_succ`,
  `ProbabilityTheory.binomial_real_singleton_succ_eq_div`,
  `ProbabilityTheory.binomial_real_singleton_succ_ge_of_le`: adjacent-term recurrence and lower
  ratio bound for `Bin(n, q)`.
- `ProbabilityTheory.binomial_real_singleton_le_succ`,
  `ProbabilityTheory.binomial_real_singleton_succ_le`,
  `ProbabilityTheory.binomial_real_singleton_mono_of_le`,
  `ProbabilityTheory.binomial_real_singleton_anti_of_ge`,
  `ProbabilityTheory.binomial_real_singleton_le_mode`: unimodality and mode optimality at
  `⌊((n : ℝ) + 1) * (q : ℝ)⌋₊`.
- `ProbabilityTheory.binomial_real_singleton_le_div_sqrt`,
  `ProbabilityTheory.binomial_real_mem_finset_le_card_mul_div_sqrt`,
  `ProbabilityTheory.measureReal_eq_le_div_sqrt_of_hasLaw_binomial`,
  `ProbabilityTheory.measureReal_mem_finset_le_card_mul_div_sqrt_of_hasLaw_binomial`: uniform
  `O(1 / √(n * q * (1 - q)))` point-mass and finite-set anti-concentration bounds.
- `ProbabilityTheory.binomial_real_singleton_mode_ge_inv_succ`,
  `ProbabilityTheory.inv_eight_mul_sqrt_le_binomial_real_singleton_mode`,
  `ProbabilityTheory.inv_four_mul_sqrt_le_binomial_real_singleton_half_mode`,
  `ProbabilityTheory.binomial_real_singleton_zero_inv_two_mul_ge_half`,
  `ProbabilityTheory.binomial_real_singleton_two_half_one`,
  `ProbabilityTheory.binomial_real_singleton_four_half_two`: sharpness lower bounds and concrete
  witnesses.
-/

public section

open MeasureTheory Set
open scoped ProbabilityTheory unitInterval

namespace ProbabilityTheory

section Unimodality

/-- Adjacent-term PMF recurrence for `Bin(n, q)`: for `k < n` and `q ∈ [0, 1]`,
`((k : ℝ) + 1) * (1 - q) * Bin(n, q).real {k + 1} = (n - k) * q * Bin(n, q).real {k}`. -/
theorem mul_binomial_real_singleton_succ {n k : ℕ} (hk : k < n) (q : unitInterval) :
    ((k : ℝ) + 1) * (1 - (q : ℝ)) * Bin(n, q).real {k + 1} =
      ((n : ℝ) - (k : ℝ)) * (q : ℝ) * Bin(n, q).real {k} := by
  rw [binomial_real_singleton, binomial_real_singleton]
  have hchoose : (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
      (n.choose k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
    have hnat : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
      Nat.choose_succ_right_eq n k
    have hcast : ((n.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((n.choose k * (n - k) : ℕ) : ℝ) :=
      congrArg (Nat.cast : ℕ → ℝ) hnat
    push_cast [Nat.cast_sub hk.le] at hcast
    exact hcast
  have hpow : (1 - (q : ℝ)) ^ (n - k) = (1 - (q : ℝ)) ^ (n - (k + 1)) * (1 - (q : ℝ)) := by
    rw [← pow_succ]
    congr 1
    omega
  rw [pow_succ, hpow]
  linear_combination (q : ℝ) ^ (k + 1) * (1 - (q : ℝ)) ^ (n - (k + 1)) * (1 - (q : ℝ)) * hchoose

/-- Adjacent-term PMF ratio formula for `Bin(n, q)` when `k < n` and `(q : ℝ) < 1`. -/
theorem binomial_real_singleton_succ_eq_div {n k : ℕ} (hk : k < n) {q : unitInterval}
    (hq1 : (q : ℝ) < 1) :
    Bin(n, q).real {k + 1} =
      (((n : ℝ) - (k : ℝ)) * (q : ℝ)) / (((k : ℝ) + 1) * (1 - (q : ℝ))) * Bin(n, q).real {k} := by
  have hden : 0 < ((k : ℝ) + 1) * (1 - (q : ℝ)) :=
    mul_pos (by positivity) (sub_pos.mpr hq1)
  have hrec := mul_binomial_real_singleton_succ hk q
  field_simp [hden.ne']
  linarith [hrec]

/-- Lower ratio criterion for adjacent singleton masses of `Bin(n, q)`: if `k < n`, `(q : ℝ) < 1`,
and `c * (((k : ℝ) + 1) * (1 - (q : ℝ))) ≤ ((n : ℝ) - k) * (q : ℝ)`, then
`c * Bin(n, q).real {k} ≤ Bin(n, q).real {k + 1}`. -/
theorem binomial_real_singleton_succ_ge_of_le {n k : ℕ} (hk : k < n) {q : unitInterval}
    (hq1 : (q : ℝ) < 1) {c : ℝ}
    (hc : c * (((k : ℝ) + 1) * (1 - (q : ℝ))) ≤ ((n : ℝ) - (k : ℝ)) * (q : ℝ)) :
    c * Bin(n, q).real {k} ≤ Bin(n, q).real {k + 1} := by
  rw [binomial_real_singleton_succ_eq_div hk hq1]
  have hden : 0 < ((k : ℝ) + 1) * (1 - (q : ℝ)) :=
    mul_pos (by positivity) (sub_pos.mpr hq1)
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hden).mpr hc) measureReal_nonneg

/-- Single-step monotonicity on the left of the mode: if `k < n` and
`(k : ℝ) + 1 ≤ ((n : ℝ) + 1) * (q : ℝ)`, then `Bin(n, q).real {k} ≤ Bin(n, q).real {k + 1}`. -/
theorem binomial_real_singleton_le_succ {n k : ℕ} (hk : k < n) {q : unitInterval}
    (hle : (k : ℝ) + 1 ≤ ((n : ℝ) + 1) * (q : ℝ)) :
    Bin(n, q).real {k} ≤ Bin(n, q).real {k + 1} := by
  rcases eq_or_lt_of_le q.2.2 with hq1 | hq1
  · have hsub : n - k ≠ 0 := by omega
    rw [binomial_real_singleton n k q, hq1, sub_self, zero_pow hsub]
    simp [measureReal_nonneg]
  · have hc : 1 * (((k : ℝ) + 1) * (1 - (q : ℝ))) ≤ ((n : ℝ) - (k : ℝ)) * (q : ℝ) := by
      linarith
    simpa only [one_mul] using binomial_real_singleton_succ_ge_of_le hk hq1 hc

/-- Single-step antitonicity on the right of the mode: if `((n : ℝ) + 1) * (q : ℝ) ≤ (k : ℝ) + 1`,
then `Bin(n, q).real {k + 1} ≤ Bin(n, q).real {k}` for all `n, k : ℕ` and `q ∈ [0, 1]`. -/
theorem binomial_real_singleton_succ_le {n k : ℕ} {q : unitInterval}
    (hle : ((n : ℝ) + 1) * (q : ℝ) ≤ (k : ℝ) + 1) :
    Bin(n, q).real {k + 1} ≤ Bin(n, q).real {k} := by
  rcases le_or_gt n k with hnk | hkn
  · rw [binomial_real_singleton n (k + 1) q, Nat.choose_eq_zero_of_lt (by omega)]
    simp [measureReal_nonneg]
  · have hknr : (k : ℝ) + 1 < (n : ℝ) + 1 := by
      exact_mod_cast Nat.succ_lt_succ hkn
    have hq1 : (q : ℝ) < 1 := by
      nlinarith
    have hden : 0 < ((k : ℝ) + 1) * (1 - (q : ℝ)) :=
      mul_pos (by positivity) (sub_pos.mpr hq1)
    have hrec := mul_binomial_real_singleton_succ hkn q
    have hmul : ((k : ℝ) + 1) * (1 - (q : ℝ)) * Bin(n, q).real {k + 1} ≤
        ((k : ℝ) + 1) * (1 - (q : ℝ)) * Bin(n, q).real {k} := by
      rw [hrec]
      refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      linarith
    exact le_of_mul_le_mul_left hmul hden

/-- Monotonicity of `Bin(n, q)` singleton masses to the left of `((n : ℝ) + 1) * (q : ℝ)` when
`(q : ℝ) < 1`. -/
theorem binomial_real_singleton_mono_of_le {n k₁ k₂ : ℕ} {q : unitInterval} (hq1 : (q : ℝ) < 1)
    (hk : k₁ ≤ k₂) (hle : (k₂ : ℝ) ≤ ((n : ℝ) + 1) * (q : ℝ)) :
    Bin(n, q).real {k₁} ≤ Bin(n, q).real {k₂} := by
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih =>
      have hm_lt : m < n := by
        have h1 : ((m + 1 : ℕ) : ℝ) < (n : ℝ) + 1 := by
          have hnq : ((n : ℝ) + 1) * (q : ℝ) < (n : ℝ) + 1 :=
            mul_lt_of_lt_one_right (by positivity) hq1
          linarith
        have h2 : m + 1 < n + 1 := by exact_mod_cast h1
        omega
      have hm_le_step : (m : ℝ) + 1 ≤ ((n : ℝ) + 1) * (q : ℝ) := by
        have hcast : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
        linarith
      exact (ih (by linarith)).trans (binomial_real_singleton_le_succ hm_lt hm_le_step)

/-- Antitonicity of `Bin(n, q)` singleton masses to the right of `⌊((n : ℝ) + 1) * (q : ℝ)⌋₊`. -/
theorem binomial_real_singleton_anti_of_ge {n k₁ k₂ : ℕ} {q : unitInterval}
    (hm : ⌊((n : ℝ) + 1) * (q : ℝ)⌋₊ ≤ k₁) (hk : k₁ ≤ k₂) :
    Bin(n, q).real {k₂} ≤ Bin(n, q).real {k₁} := by
  induction hk with
  | refl => exact le_rfl
  | @step m hkm ih =>
      have hfloor : ((n : ℝ) + 1) * (q : ℝ) < (⌊((n : ℝ) + 1) * (q : ℝ)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hm_cast : (⌊((n : ℝ) + 1) * (q : ℝ)⌋₊ : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast hm.trans hkm
      have hle : ((n : ℝ) + 1) * (q : ℝ) ≤ (m : ℝ) + 1 := by linarith
      exact (binomial_real_singleton_succ_le hle).trans ih

/-- Global mode optimality of `⌊((n : ℝ) + 1) * (q : ℝ)⌋₊` for `Bin(n, q)` whenever
`(q : ℝ) < 1` (covering `n = 0` and `q = 0` as well as `0 < q < 1`). -/
theorem binomial_real_singleton_le_mode (n : ℕ) {q : unitInterval} (hq1 : (q : ℝ) < 1) (k : ℕ) :
    Bin(n, q).real {k} ≤ Bin(n, q).real {⌊((n : ℝ) + 1) * (q : ℝ)⌋₊} := by
  set m : ℕ := ⌊((n : ℝ) + 1) * (q : ℝ)⌋₊
  rcases le_or_gt k m with hkm | hmk
  · have hm_le : (m : ℝ) ≤ ((n : ℝ) + 1) * (q : ℝ) :=
      Nat.floor_le (mul_nonneg (by positivity) q.2.1)
    exact binomial_real_singleton_mono_of_le hq1 hkm hm_le
  · exact binomial_real_singleton_anti_of_ge le_rfl hmk.le

end Unimodality

section AntiConcentration

private lemma binomial_real_singleton_ge_mul_of_le {n m s : ℕ} {q : unitInterval}
    (hq1 : (q : ℝ) < 1) (hms : m + s ≤ n) (hm : ⌊((n : ℝ) + 1) * (q : ℝ)⌋₊ = m)
    {sd : ℝ} (hsd2_pos : 0 < sd ^ 2)
    (hsd2_le : sd ^ 2 ≤ ((m : ℝ) + 1) * (1 - (q : ℝ)))
    (hs_nonneg : 0 ≤ 1 - (s : ℝ) / sd ^ 2) :
    ∀ j : ℕ, j ≤ s →
      (1 - (s : ℝ) / sd ^ 2) ^ j * Bin(n, q).real {m} ≤ Bin(n, q).real {m + j} := by
  intro j
  induction j with
  | zero =>
      intro _
      simp
  | succ j ih =>
      intro hj
      have hj_le : j ≤ s := Nat.le_of_succ_le hj
      have hr_lt : m + j < n := by omega
      have hr_step :
          (1 - (s : ℝ) / sd ^ 2) * Bin(n, q).real {m + j} ≤
            Bin(n, q).real {m + j + 1} := by
        refine binomial_real_singleton_succ_ge_of_le hr_lt hq1 ?_
        have hm_le : (m : ℝ) ≤ ((n : ℝ) + 1) * (q : ℝ) := by
          rw [← hm]
          exact Nat.floor_le (mul_nonneg (by positivity) q.2.1)
        have hdiff :
            (((m + j : ℕ) : ℝ) + 1) * (1 - (q : ℝ)) - ((n : ℝ) - ((m + j : ℕ) : ℝ)) * (q : ℝ) ≤
              (s : ℝ) := by
          have hj1 : (j : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hj
          push_cast
          linarith
        have hr_ge : sd ^ 2 ≤ (((m + j : ℕ) : ℝ) + 1) * (1 - (q : ℝ)) := by
          have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
          have hmj : (m : ℝ) + 1 ≤ ((m + j : ℕ) : ℝ) + 1 := by
            push_cast
            linarith [Nat.cast_nonneg (α := ℝ) j]
          nlinarith
        have hmul_s :
            (s : ℝ) ≤ ((s : ℝ) / sd ^ 2) * ((((m + j : ℕ) : ℝ) + 1) * (1 - (q : ℝ))) := by
          have hdiv_nn : 0 ≤ (s : ℝ) / sd ^ 2 := div_nonneg (Nat.cast_nonneg s) hsd2_pos.le
          calc (s : ℝ) = ((s : ℝ) / sd ^ 2) * sd ^ 2 := (div_mul_cancel₀ _ hsd2_pos.ne').symm
            _ ≤ ((s : ℝ) / sd ^ 2) * ((((m + j : ℕ) : ℝ) + 1) * (1 - (q : ℝ))) :=
              mul_le_mul_of_nonneg_left hr_ge hdiv_nn
        linarith
      calc (1 - (s : ℝ) / sd ^ 2) ^ (j + 1) * Bin(n, q).real {m}
          = (1 - (s : ℝ) / sd ^ 2) * ((1 - (s : ℝ) / sd ^ 2) ^ j * Bin(n, q).real {m}) := by
            ring
        _ ≤ (1 - (s : ℝ) / sd ^ 2) * Bin(n, q).real {m + j} :=
            mul_le_mul_of_nonneg_left (ih hj_le) hs_nonneg
        _ ≤ Bin(n, q).real {m + j + 1} := hr_step

/-- Uniform point-mass anti-concentration bound for `Bin(n, q)`: for all `n ≥ 1`, `q ∈ (0, 1)`,
and `k : ℕ`,
`Bin(n, q).real {k} ≤ 4 / Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))`. -/
theorem binomial_real_singleton_le_div_sqrt {n : ℕ} (hn : 1 ≤ n) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (k : ℕ) :
    Bin(n, q).real {k} ≤ 4 / Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
  set v : ℝ := (n : ℝ) * (q : ℝ) * (1 - (q : ℝ))
  set sd : ℝ := Real.sqrt v
  have hv_pos : 0 < v := mul_pos (mul_pos (Nat.cast_pos.mpr hn) hq0) (sub_pos.mpr hq1)
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hv_pos
  have hsd_sq : sd ^ 2 = v := Real.sq_sqrt hv_pos.le
  by_cases hsd4 : sd < 4
  · have hle1 : Bin(n, q).real {k} ≤ 1 := by
      calc Bin(n, q).real {k} ≤ Bin(n, q).real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp [measureReal_def]
    exact hle1.trans ((one_lt_div hsd_pos).mpr hsd4).le
  · push Not at hsd4
    set m : ℕ := ⌊((n : ℝ) + 1) * (q : ℝ)⌋₊
    set s : ℕ := ⌊sd / 2⌋₊
    have h1q_pos : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
    have hv_le_nq1 : v ≤ (n : ℝ) * (1 - (q : ℝ)) := by
      have hnq_le : (n : ℝ) * (q : ℝ) ≤ (n : ℝ) :=
        mul_le_of_le_one_right (Nat.cast_nonneg n) q.2.2
      exact mul_le_mul_of_nonneg_right hnq_le h1q_pos.le
    have h16_le_nq1 : 16 ≤ (n : ℝ) * (1 - (q : ℝ)) := by
      have h16_le_v : 16 ≤ v := by nlinarith [hsd_sq, hsd4]
      linarith
    have hsd_div2_le : sd / 2 ≤ (n : ℝ) * (1 - (q : ℝ)) / 8 := by
      have h4sd : 4 * sd ≤ sd ^ 2 := by nlinarith [hsd4]
      linarith [hsd_sq, hv_le_nq1]
    have hm_le : (m : ℝ) ≤ ((n : ℝ) + 1) * (q : ℝ) :=
      Nat.floor_le (mul_nonneg (by positivity) q.2.1)
    have hs_le : (s : ℝ) ≤ sd / 2 := Nat.floor_le (by positivity)
    have hsd_lt_s1 : sd / 2 < (s : ℝ) + 1 := Nat.lt_floor_add_one _
    have hms_lt : (m : ℝ) + (s : ℝ) < (n : ℝ) := by
      have hq_lt : (q : ℝ) < 1 := hq1
      linarith
    have hms_nat : m + s ≤ n := by
      have hlt : m + s < n := by exact_mod_cast hms_lt
      exact hlt.le
    have hsd2_pos : 0 < sd ^ 2 := sq_pos_of_pos hsd_pos
    have hsd2_le_m1 : sd ^ 2 ≤ ((m : ℝ) + 1) * (1 - (q : ℝ)) := by
      have hm_lt : ((n : ℝ) + 1) * (q : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hv_lt : v < ((n : ℝ) + 1) * (q : ℝ) * (1 - (q : ℝ)) := by
        nlinarith [hq0, h1q_pos]
      nlinarith [hsd_sq, hv_lt, hm_lt, h1q_pos]
    have hs_sq_le : (s : ℝ) ^ 2 ≤ sd ^ 2 / 4 := by
      nlinarith [hs_le, Nat.cast_nonneg (α := ℝ) s]
    have hs_div_le : (s : ℝ) / sd ^ 2 ≤ 1 / 4 := by
      have h1 : (s : ℝ) ≤ sd ^ 2 / 4 := by nlinarith [hsd4, hs_le]
      exact (div_le_iff₀ hsd2_pos).mpr (by linarith)
    have hs_nonneg : 0 ≤ 1 - (s : ℝ) / sd ^ 2 := by linarith
    have hstep :=
      binomial_real_singleton_ge_mul_of_le hq1 hms_nat rfl hsd2_pos hsd2_le_m1 hs_nonneg
    have hlower_each : ∀ j ∈ Finset.range (s + 1),
        (3 / 4 : ℝ) * Bin(n, q).real {m} ≤ Bin(n, q).real {m + j} := by
      intro j hj
      have hj_le : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hbern : 1 + (j : ℝ) * (-((s : ℝ) / sd ^ 2)) ≤ (1 - (s : ℝ) / sd ^ 2) ^ j := by
        have ha : (-2 : ℝ) ≤ -((s : ℝ) / sd ^ 2) := by linarith [hs_div_le]
        simpa [sub_eq_add_neg] using one_add_mul_le_pow ha j
      have hj_le_s : (j : ℝ) ≤ (s : ℝ) := by exact_mod_cast hj_le
      have h34_le_bern : (3 / 4 : ℝ) ≤ (1 - (s : ℝ) / sd ^ 2) ^ j := by
        have hjs_le : (j : ℝ) * ((s : ℝ) / sd ^ 2) ≤ (s : ℝ) ^ 2 / sd ^ 2 := by
          have h1 : (j : ℝ) * ((s : ℝ) / sd ^ 2) ≤ (s : ℝ) * ((s : ℝ) / sd ^ 2) :=
            mul_le_mul_of_nonneg_right hj_le_s (div_nonneg (Nat.cast_nonneg s) hsd2_pos.le)
          have h2 : (s : ℝ) * ((s : ℝ) / sd ^ 2) = (s : ℝ) ^ 2 / sd ^ 2 := by ring
          linarith
        have hssq_le : (s : ℝ) ^ 2 / sd ^ 2 ≤ 1 / 4 := (div_le_iff₀ hsd2_pos).mpr (by linarith)
        linarith
      calc (3 / 4 : ℝ) * Bin(n, q).real {m}
          ≤ (1 - (s : ℝ) / sd ^ 2) ^ j * Bin(n, q).real {m} :=
            mul_le_mul_of_nonneg_right h34_le_bern measureReal_nonneg
        _ ≤ Bin(n, q).real {m + j} := hstep j hj_le
    have hsum_ge : ((s : ℝ) + 1) * ((3 / 4 : ℝ) * Bin(n, q).real {m}) ≤
        ∑ j ∈ Finset.range (s + 1), Bin(n, q).real {m + j} := by
      have hconst : ∑ _ ∈ Finset.range (s + 1), (3 / 4 : ℝ) * Bin(n, q).real {m} =
          ((s : ℝ) + 1) * ((3 / 4 : ℝ) * Bin(n, q).real {m}) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [← hconst]
      exact Finset.sum_le_sum hlower_each
    have hsum_le : ∑ j ∈ Finset.range (s + 1), Bin(n, q).real {m + j} ≤ 1 := by
      let S : Finset ℕ := (Finset.range (s + 1)).image (fun j ↦ m + j)
      have hinj : ∀ a ∈ Finset.range (s + 1), ∀ b ∈ Finset.range (s + 1), m + a = m + b → a = b :=
        fun _ _ _ _ h ↦ by omega
      rw [← Finset.sum_image (f := fun k ↦ Bin(n, q).real {k}) hinj,
        sum_measureReal_singleton S]
      calc Bin(n, q).real (S : Set ℕ) ≤ Bin(n, q).real Set.univ :=
            measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp [measureReal_def]
    have hmode_le : Bin(n, q).real {m} ≤ 4 / sd := by
      have hprod : (3 / 8 : ℝ) * sd * Bin(n, q).real {m} ≤ 1 := by
        have h1 : (sd / 2) * ((3 / 4 : ℝ) * Bin(n, q).real {m}) ≤
            ((s : ℝ) + 1) * ((3 / 4 : ℝ) * Bin(n, q).real {m}) :=
          mul_le_mul_of_nonneg_right hsd_lt_s1.le (mul_nonneg (by norm_num) measureReal_nonneg)
        linarith
      have hle_83 : Bin(n, q).real {m} ≤ (8 / 3 : ℝ) / sd := by
        rw [le_div_iff₀ hsd_pos]
        linarith
      have h83_le_4 : (8 / 3 : ℝ) / sd ≤ 4 / sd :=
        div_le_div_of_nonneg_right (by norm_num) hsd_pos.le
      exact hle_83.trans h83_le_4
    exact (binomial_real_singleton_le_mode n hq1 k).trans hmode_le

/-- Uniform finite-set anti-concentration bound for `Bin(n, q)`: for all `n ≥ 1`, `q ∈ (0, 1)`,
and `S : Finset ℕ`, `Bin(n, q).real (S : Set ℕ)` is at most
`(S.card : ℝ) * (4 / Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))))`. -/
theorem binomial_real_mem_finset_le_card_mul_div_sqrt {n : ℕ} (hn : 1 ≤ n) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (S : Finset ℕ) :
    Bin(n, q).real (S : Set ℕ) ≤
      (S.card : ℝ) * (4 / Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) := by
  rw [← sum_measureReal_singleton S]
  calc ∑ k ∈ S, Bin(n, q).real {k}
      ≤ ∑ _ ∈ S, (4 / Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) :=
        Finset.sum_le_sum fun k _ ↦ binomial_real_singleton_le_div_sqrt hn hq0 hq1 k
    _ = (S.card : ℝ) * (4 / Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Point-mass anti-concentration bound for any `ℕ`-valued random variable `X` with law
`Bin(n, q)` under `P`: `P.real {ω | X ω = k}` is at most
`4 / Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))`. -/
theorem measureReal_eq_le_div_sqrt_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} (hn : 1 ≤ n) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hX : HasLaw X Bin(n, q) P) (k : ℕ) :
    P.real {ω | X ω = k} ≤ 4 / Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
  have hlaw : P.real {ω | X ω = k} = Bin(n, q).real {k} := by
    simpa using hX.measureReal_eq (p := (· = k)) .of_discrete
  rw [hlaw]
  exact binomial_real_singleton_le_div_sqrt hn hq0 hq1 k

/-- Finite-set anti-concentration bound for any `ℕ`-valued random variable `X` with law
`Bin(n, q)` under `P`:
`P.real {ω | X ω ∈ S} ≤ (S.card : ℝ) * (4 / Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))))`. -/
theorem measureReal_mem_finset_le_card_mul_div_sqrt_of_hasLaw_binomial {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} (hn : 1 ≤ n) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hX : HasLaw X Bin(n, q) P) (S : Finset ℕ) :
    P.real {ω | X ω ∈ S} ≤
      (S.card : ℝ) * (4 / Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) := by
  have hlaw : P.real {ω | X ω ∈ S} = Bin(n, q).real (S : Set ℕ) := by
    simpa using hX.measureReal_eq (p := (· ∈ S)) .of_discrete
  rw [hlaw]
  exact binomial_real_mem_finset_le_card_mul_div_sqrt hn hq0 hq1 S

end AntiConcentration

section SharpnessAndWitnesses

private lemma sum_range_binomial_real_singleton (n : ℕ) (q : unitInterval) :
    ∑ k ∈ Finset.range (n + 1), Bin(n, q).real {k} = 1 := by
  calc ∑ k ∈ Finset.range (n + 1), Bin(n, q).real {k}
      = ∑ k ∈ Finset.range (n + 1),
          (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (n - k) * (n.choose k : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [binomial_real_singleton]
        ring
    _ = ((q : ℝ) + (1 - (q : ℝ))) ^ n := (add_pow (q : ℝ) (1 - (q : ℝ)) n).symm
    _ = 1 := by ring

private lemma sum_range_mul_binomial_real_singleton (n : ℕ) (q : unitInterval) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * Bin(n, q).real {k} = (n : ℝ) * (q : ℝ) := by
  cases n with
  | zero => simp
  | succ m =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      calc ∑ k ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℝ) * Bin(m + 1, q).real {k + 1}
          = (q : ℝ) * ∑ k ∈ Finset.range (m + 1),
              ((k + 1 : ℕ) : ℝ) * (((m + 1).choose (k + 1) : ℝ) * (q : ℝ) ^ k *
                (1 - (q : ℝ)) ^ (m - k)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [binomial_real_singleton, Nat.succ_sub_succ, pow_succ]
            ring
        _ = (q : ℝ) * ∑ k ∈ Finset.range (m + 1),
              ((m + 1 : ℕ) : ℝ) * ((m.choose k : ℝ) * (q : ℝ) ^ k *
                (1 - (q : ℝ)) ^ (m - k)) := by
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hchoose : (k + 1) * (m + 1).choose (k + 1) = (m + 1) * m.choose k := by
              rw [mul_comm, ← Nat.add_one_mul_choose_eq m k, mul_comm]
            have hcast : (((k + 1) * (m + 1).choose (k + 1) : ℕ) : ℝ) =
                (((m + 1) * m.choose k : ℕ) : ℝ) := congrArg (Nat.cast : ℕ → ℝ) hchoose
            push_cast at hcast ⊢
            linear_combination (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (m - k) * hcast
        _ = ((m + 1 : ℕ) : ℝ) * (q : ℝ) *
              ∑ k ∈ Finset.range (m + 1), Bin(m, q).real {k} := by
            rw [← Finset.mul_sum]
            have hcongr : ∑ k ∈ Finset.range (m + 1),
                (m.choose k : ℝ) * (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (m - k) =
                ∑ k ∈ Finset.range (m + 1), Bin(m, q).real {k} :=
              Finset.sum_congr rfl fun k _ ↦ (binomial_real_singleton m k q).symm
            rw [hcongr]
            ring
        _ = ((m + 1 : ℕ) : ℝ) * (q : ℝ) := by
            rw [sum_range_binomial_real_singleton, mul_one]

private lemma sum_range_mul_sub_one_binomial_real_singleton (n : ℕ) (q : unitInterval) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * Bin(n, q).real {k} =
      (n : ℝ) * ((n : ℝ) - 1) * (q : ℝ) ^ 2 := by
  rcases n with _ | _ | m
  · simp
  · simp [Finset.sum_range_succ]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) * Bin(m + 2, q).real {0} = 0 := by norm_num
    have h1 : ((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) * Bin(m + 2, q).real {0 + 1} = 0 := by
      norm_num
    rw [h0, h1, add_zero, add_zero]
    calc ∑ k ∈ Finset.range (m + 1),
            ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) *
              Bin(m + 1 + 1, q).real {k + 1 + 1}
        = (q : ℝ) ^ 2 * ∑ k ∈ Finset.range (m + 1),
            ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
              (((m + 2).choose (k + 2) : ℝ) * (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (m - k)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [binomial_real_singleton, show m + 1 + 1 - (k + 1 + 1) = m - k by omega,
            show k + 1 + 1 = k + 2 by rfl, show k + 2 = (k + 1) + 1 by rfl, pow_succ, pow_succ]
          push_cast
          ring
      _ = (q : ℝ) ^ 2 * ∑ k ∈ Finset.range (m + 1),
            ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
              ((m.choose k : ℝ) * (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (m - k)) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hc1 : (k + 2) * (m + 2).choose (k + 2) = (m + 2) * (m + 1).choose (k + 1) := by
            rw [mul_comm, ← Nat.add_one_mul_choose_eq (m + 1) (k + 1), mul_comm]
          have hc2 : (k + 1) * (m + 1).choose (k + 1) = (m + 1) * m.choose k := by
            rw [mul_comm, ← Nat.add_one_mul_choose_eq m k, mul_comm]
          have hchoose : (k + 2) * (k + 1) * (m + 2).choose (k + 2) =
              (m + 2) * (m + 1) * m.choose k := by
            calc (k + 2) * (k + 1) * (m + 2).choose (k + 2)
                = (k + 1) * ((k + 2) * (m + 2).choose (k + 2)) := by ring
              _ = (k + 1) * ((m + 2) * (m + 1).choose (k + 1)) := by rw [hc1]
              _ = (m + 2) * ((k + 1) * (m + 1).choose (k + 1)) := by ring
              _ = (m + 2) * ((m + 1) * m.choose k) := by rw [hc2]
              _ = (m + 2) * (m + 1) * m.choose k := by ring
          have hcast : (((k + 2) * (k + 1) * (m + 2).choose (k + 2) : ℕ) : ℝ) =
              (((m + 2) * (m + 1) * m.choose k : ℕ) : ℝ) :=
            congrArg (Nat.cast : ℕ → ℝ) hchoose
          push_cast at hcast ⊢
          linear_combination (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (m - k) * hcast
      _ = ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * (q : ℝ) ^ 2 *
            ∑ k ∈ Finset.range (m + 1), Bin(m, q).real {k} := by
          rw [← Finset.mul_sum]
          have hcongr : ∑ k ∈ Finset.range (m + 1),
              (m.choose k : ℝ) * (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (m - k) =
              ∑ k ∈ Finset.range (m + 1), Bin(m, q).real {k} :=
            Finset.sum_congr rfl fun k _ ↦ (binomial_real_singleton m k q).symm
          rw [hcongr]
          push_cast
          ring
      _ = ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * (q : ℝ) ^ 2 := by
          rw [sum_range_binomial_real_singleton, mul_one]

private lemma sum_range_sq_sub_mean_binomial_real_singleton (n : ℕ) (q : unitInterval) :
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 * Bin(n, q).real {k} =
      (n : ℝ) * (q : ℝ) * (1 - (q : ℝ)) := by
  have hdecomp :
      ∑ k ∈ Finset.range (n + 1), ((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 * Bin(n, q).real {k} =
        ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * Bin(n, q).real {k} +
          (1 - 2 * (n : ℝ) * (q : ℝ)) *
            ∑ k ∈ Finset.range (n + 1), (k : ℝ) * Bin(n, q).real {k} +
          ((n : ℝ) * (q : ℝ)) ^ 2 * ∑ k ∈ Finset.range (n + 1), Bin(n, q).real {k} := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hdecomp, sum_range_mul_sub_one_binomial_real_singleton,
    sum_range_mul_binomial_real_singleton, sum_range_binomial_real_singleton]
  ring

/-- Universal pigeonhole lower bound at the mode: for all `n : ℕ` and `(q : ℝ) < 1`,
`1 / ((n : ℝ) + 1) ≤ Bin(n, q).real {⌊((n : ℝ) + 1) * (q : ℝ)⌋₊}`. -/
theorem binomial_real_singleton_mode_ge_inv_succ (n : ℕ) {q : unitInterval} (hq1 : (q : ℝ) < 1) :
    1 / ((n : ℝ) + 1) ≤ Bin(n, q).real {⌊((n : ℝ) + 1) * (q : ℝ)⌋₊} := by
  have hsum : (1 : ℝ) ≤ ((n : ℝ) + 1) * Bin(n, q).real {⌊((n : ℝ) + 1) * (q : ℝ)⌋₊} := by
    calc (1 : ℝ) = ∑ k ∈ Finset.range (n + 1), Bin(n, q).real {k} :=
          (sum_range_binomial_real_singleton n q).symm
      _ ≤ ∑ _ ∈ Finset.range (n + 1), Bin(n, q).real {⌊((n : ℝ) + 1) * (q : ℝ)⌋₊} :=
          Finset.sum_le_sum fun k _ ↦ binomial_real_singleton_le_mode n hq1 k
      _ = ((n : ℝ) + 1) * Bin(n, q).real {⌊((n : ℝ) + 1) * (q : ℝ)⌋₊} := by
          simp [Finset.sum_const, nsmul_eq_mul]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- Sharpness lower bound at the mode via Chebyshev's inequality: whenever `1 ≤ n`,
`0 < (q : ℝ) < 1`, and `1 / 2 ≤ Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))`, one has
`1 / (8 * Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) ≤`
`Bin(n, q).real {⌊((n : ℝ) + 1) * (q : ℝ)⌋₊}`. -/
theorem inv_eight_mul_sqrt_le_binomial_real_singleton_mode {n : ℕ} (hn : 1 ≤ n)
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hsd : 1 / 2 ≤ Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) :
    1 / (8 * Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) ≤
      Bin(n, q).real {⌊((n : ℝ) + 1) * (q : ℝ)⌋₊} := by
  classical
  set v : ℝ := (n : ℝ) * (q : ℝ) * (1 - (q : ℝ))
  set sd : ℝ := Real.sqrt v
  have hv_pos : 0 < v := mul_pos (mul_pos (Nat.cast_pos.mpr hn) hq0) (sub_pos.mpr hq1)
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hv_pos
  have hsd_sq : sd ^ 2 = v := Real.sq_sqrt hv_pos.le
  let S : Finset ℕ := (Finset.range (n + 1)).filter (fun k ↦ |(k : ℝ) - (n : ℝ) * (q : ℝ)| ≤ 2 * sd)
  have htail : 4 * sd ^ 2 * ∑ k ∈ Finset.range (n + 1) \ S, Bin(n, q).real {k} ≤ sd ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range (n + 1) \ S, 4 * sd ^ 2 * Bin(n, q).real {k}
        ≤ ∑ k ∈ Finset.range (n + 1) \ S,
            ((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 * Bin(n, q).real {k} := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_mem := Finset.mem_sdiff.mp hk
          have hk_not : ¬ |(k : ℝ) - (n : ℝ) * (q : ℝ)| ≤ 2 * sd := by
            intro hle
            exact hk_mem.2 (Finset.mem_filter.mpr ⟨hk_mem.1, hle⟩)
          have hgt : 2 * sd < |(k : ℝ) - (n : ℝ) * (q : ℝ)| := lt_of_not_ge hk_not
          have hsq : 4 * sd ^ 2 ≤ ((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 := by
            have h : (2 * sd) ^ 2 ≤ |(k : ℝ) - (n : ℝ) * (q : ℝ)| ^ 2 := by nlinarith [hsd_pos]
            rw [sq_abs] at h
            linarith
          exact mul_le_mul_of_nonneg_right hsq measureReal_nonneg
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            ((k : ℝ) - (n : ℝ) * (q : ℝ)) ^ 2 * Bin(n, q).real {k} := by
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun k _ _ ↦ ?_
          exact mul_nonneg (sq_nonneg _) measureReal_nonneg
      _ = sd ^ 2 := by
          rw [sum_range_sq_sub_mean_binomial_real_singleton, hsd_sq]
  have htail_le : ∑ k ∈ Finset.range (n + 1) \ S, Bin(n, q).real {k} ≤ 1 / 4 := by
    have h4sd2 : 0 < 4 * sd ^ 2 := by positivity
    rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 4)]
    have hdiv : ∑ k ∈ Finset.range (n + 1) \ S, Bin(n, q).real {k} ≤ sd ^ 2 / (4 * sd ^ 2) :=
      (le_div_iff₀' h4sd2).mpr htail
    have hsimp : sd ^ 2 / (4 * sd ^ 2) = 1 / 4 := by
      field_simp [(sq_pos_of_pos hsd_pos).ne']
    linarith
  have hsplit : ∑ k ∈ S, Bin(n, q).real {k} +
      ∑ k ∈ Finset.range (n + 1) \ S, Bin(n, q).real {k} = 1 := by
    rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _),
      sum_range_binomial_real_singleton]
  have hS_ge : (3 / 4 : ℝ) ≤ ∑ k ∈ S, Bin(n, q).real {k} := by linarith
  have hS_le : ∑ k ∈ S, Bin(n, q).real {k} ≤
      (S.card : ℝ) * Bin(n, q).real {⌊((n : ℝ) + 1) * (q : ℝ)⌋₊} := by
    calc ∑ k ∈ S, Bin(n, q).real {k}
        ≤ ∑ _ ∈ S, Bin(n, q).real {⌊((n : ℝ) + 1) * (q : ℝ)⌋₊} :=
          Finset.sum_le_sum fun k _ ↦ binomial_real_singleton_le_mode n hq1 k
      _ = (S.card : ℝ) * Bin(n, q).real {⌊((n : ℝ) + 1) * (q : ℝ)⌋₊} := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hS_nonempty : S.Nonempty := by
    by_contra hS_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
    simp [hS_empty] at hS_ge
    linarith
  let a : ℕ := ⌈(n : ℝ) * (q : ℝ) - 2 * sd⌉₊
  let b : ℕ := ⌊(n : ℝ) * (q : ℝ) + 2 * sd⌋₊
  have hS_sub : S ⊆ Finset.Icc a b := by
    intro k hk
    have hfilt := (Finset.mem_filter.mp hk).2
    rw [abs_le] at hfilt
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact Nat.ceil_le.mpr (by linarith)
    · exact Nat.le_floor (by linarith)
  have hab : a ≤ b := by
    rcases hS_nonempty with ⟨k, hk⟩
    have hk_icc := Finset.mem_Icc.mp (hS_sub hk)
    exact hk_icc.1.trans hk_icc.2
  have hcard_le : (S.card : ℝ) ≤ 6 * sd := by
    have hcard_nat : S.card ≤ b + 1 - a := by
      simpa [Nat.card_Icc] using Finset.card_le_card hS_sub
    have hcard_cast : (S.card : ℝ) ≤ (b : ℝ) + 1 - (a : ℝ) := by
      have h1 : (S.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      have hle_sub : a ≤ b + 1 := hab.trans (Nat.le_succ b)
      rw [Nat.cast_sub hle_sub, Nat.cast_add, Nat.cast_one] at h1
      exact h1
    have hb_le : (b : ℝ) ≤ (n : ℝ) * (q : ℝ) + 2 * sd :=
      Nat.floor_le (by positivity)
    have ha_ge : (n : ℝ) * (q : ℝ) - 2 * sd ≤ (a : ℝ) :=
      Nat.le_ceil _
    linarith [hsd]
  have h34_le : (3 / 4 : ℝ) ≤ 6 * sd * Bin(n, q).real {⌊((n : ℝ) + 1) * (q : ℝ)⌋₊} := by
    have h1 : (S.card : ℝ) * Bin(n, q).real {⌊((n : ℝ) + 1) * (q : ℝ)⌋₊} ≤
        6 * sd * Bin(n, q).real {⌊((n : ℝ) + 1) * (q : ℝ)⌋₊} :=
      mul_le_mul_of_nonneg_right hcard_le measureReal_nonneg
    linarith
  rw [div_le_iff₀ (by positivity : 0 < 8 * sd)]
  linarith

/-- Symmetric `Θ(1 / √n)` matching lower bound at `q = 1 / 2` for all `n ≥ 1`. -/
theorem inv_four_mul_sqrt_le_binomial_real_singleton_half_mode {n : ℕ} (hn : 1 ≤ n) :
    1 / (4 * Real.sqrt (n : ℝ)) ≤
      Bin(n, (⟨1 / 2, by norm_num⟩ : unitInterval)).real {⌊((n : ℝ) + 1) * (1 / 2 : ℝ)⌋₊} := by
  let q : unitInterval := ⟨1 / 2, by norm_num⟩
  have hsd_eq : Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) = Real.sqrt (n : ℝ) / 2 := by
    have hval : (n : ℝ) * (q : ℝ) * (1 - (q : ℝ)) = (n : ℝ) * (1 / 4 : ℝ) := by
      simp [q]; ring
    rw [hval, Real.sqrt_mul (Nat.cast_nonneg n), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  have hsd_ge : 1 / 2 ≤ Real.sqrt ((n : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
    rw [hsd_eq]
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    linarith
  have hmain := inv_eight_mul_sqrt_le_binomial_real_singleton_mode hn
    (q := q) (by norm_num [q]) (by norm_num [q]) hsd_ge
  rw [hsd_eq] at hmain
  simpa [q, show 8 * (Real.sqrt (n : ℝ) / 2) = 4 * Real.sqrt (n : ℝ) by ring] using hmain

/-- Rare-event sharpness witness: for `n ≥ 1` and `q = 1 / (2 * n)`, `1 / 2 ≤ Bin(n, q).real {0}`,
showing that point-mass concentration cannot decay without `n * q * (1 - q) → ∞`. -/
theorem binomial_real_singleton_zero_inv_two_mul_ge_half {n : ℕ} (hn : 1 ≤ n)
    {q : unitInterval} (hq : (q : ℝ) = 1 / (2 * (n : ℝ))) :
    1 / 2 ≤ Bin(n, q).real {0} := by
  rw [binomial_real_zero, hq]
  have hbern := one_add_mul_le_pow (a := -(1 / (2 * (n : ℝ)))) (by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle : 1 / (2 * (n : ℝ)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith) n
  have hcalc : (1 : ℝ) + (n : ℝ) * (-(1 / (2 * (n : ℝ)))) = 1 / 2 := by
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]
    ring
  linarith [show (1 - 1 / (2 * (n : ℝ))) ^ n = (1 + -(1 / (2 * (n : ℝ)))) ^ n by ring]

/-- Concrete witness on `Bin(2, 1 / 2)`: `Bin(2, 1 / 2).real {1} = 1 / 2` and the upper bound
equals `4 * Real.sqrt 2`. -/
theorem binomial_real_singleton_two_half_one :
    Bin(2, (⟨1 / 2, by norm_num⟩ : unitInterval)).real {1} = 1 / 2 ∧
      4 / Real.sqrt ((2 : ℝ) * (1 / 2) * (1 - 1 / 2)) = 4 * Real.sqrt 2 ∧
      Bin(2, (⟨1 / 2, by norm_num⟩ : unitInterval)).real {1} ≤
        4 / Real.sqrt ((2 : ℝ) * (1 / 2) * (1 - 1 / 2)) := by
  have hval : Bin(2, (⟨1 / 2, by norm_num⟩ : unitInterval)).real {1} = 1 / 2 := by
    rw [binomial_real_singleton]
    norm_num
  have hbound : 4 / Real.sqrt ((2 : ℝ) * (1 / 2) * (1 - 1 / 2)) = 4 * Real.sqrt 2 := by
    have h1 : (2 : ℝ) * (1 / 2) * (1 - 1 / 2) = 1 / 2 := by norm_num
    rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_one]
    field_simp
  have hle : (1 / 2 : ℝ) ≤ 4 * Real.sqrt 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    linarith
  exact ⟨hval, hbound, by linarith⟩

/-- Concrete witness on `Bin(4, 1 / 2)`: `Bin(4, 1 / 2).real {2} = 3 / 8` (where `σ = 1`). -/
theorem binomial_real_singleton_four_half_two :
    Bin(4, (⟨1 / 2, by norm_num⟩ : unitInterval)).real {2} = 3 / 8 := by
  have hchoose : Nat.choose 4 2 = 6 := by decide
  rw [binomial_real_singleton, hchoose]
  norm_num

end SharpnessAndWitnesses

end ProbabilityTheory
