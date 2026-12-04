module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Point-Probability Anti-Concentration for Hypergeometric Distributions

This module establishes an elementary explicit upper bound on the maximum point probability of a
hypergeometric distribution `TauCeti.Probability.hypergeometricMeasure N M₁ M₂` in the balanced
parameter regime `N / 4 ≤ M₂ ≤ 3 * N / 4` and `√N ≤ M₁ ≤ N / 2`.

All results are proved under standard Lean axioms without Stirling's formula, using the exact
consecutive-weight recurrence, unimodality around the mode, and Bernoulli's inequality on a window
of width `Θ(√M₁)` around the mode.

## Main results

* `PaperLib.Probability.hypergeometricWeight_toReal_le_mode`: unimodality of the hypergeometric
  weights around `⌊(M₁ + 1)(M₂ + 1) / (N + 2)⌋`.
* `PaperLib.Probability.hypergeometricWeight_toReal_le_antiConcentration`: explicit `O(N ^ (-1/4))`
  upper bound (`40 / N ^ (1 / 4)`) on every point mass in the balanced regime.
* `PaperLib.Probability.hypergeometricMeasure_real_singleton_le`: the corresponding upper bound on
  `(TauCeti.Probability.hypergeometricMeasure N M₁ M₂).real {a}`.

## References

* N. L. Johnson, A. W. Kemp, and S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley,
  2005, Chapter 6.
* R. Raz, *Separation of Multilinear Circuit and Formula Size*, Theory of Computing 2(6):121–135,
  2006, doi:10.4086/toc.2006.v002a006.
-/

public section

open scoped ENNReal

namespace PaperLib.Probability

open TauCeti.Probability

/-- Exact natural-number recurrence for consecutive hypergeometric numerators:
`(k + 1) * (N - M₁ - (M₂ - (k + 1))) * choose M₁ (k + 1) * choose (N - M₁) (M₂ - (k + 1))`
equals `(M₁ - k) * (M₂ - k) * choose M₁ k * choose (N - M₁) (M₂ - k)` whenever `k < M₂` and
`M₂ - (k + 1) ≤ N - M₁`. -/
private theorem choose_mul_choose_recurrence {N M₁ M₂ k : ℕ}
    (hkM₂ : k < M₂) :
    (k + 1) * (N - M₁ - (M₂ - (k + 1))) * (M₁.choose (k + 1) * (N - M₁).choose (M₂ - (k + 1))) =
      (M₁ - k) * (M₂ - k) * (M₁.choose k * (N - M₁).choose (M₂ - k)) := by
  have h1 : (k + 1) * M₁.choose (k + 1) = (M₁ - k) * M₁.choose k := by
    have := Nat.choose_succ_right_eq M₁ k
    linarith
  have hsub : M₂ - k = (M₂ - (k + 1)) + 1 := by omega
  have h2 : (M₂ - k) * (N - M₁).choose (M₂ - k) =
      (N - M₁ - (M₂ - (k + 1))) * (N - M₁).choose (M₂ - (k + 1)) := by
    rw [hsub]
    have := Nat.choose_succ_right_eq (N - M₁) (M₂ - (k + 1))
    linarith
  have h2' : (N - M₁ - (M₂ - (k + 1))) * (N - M₁).choose (M₂ - (k + 1)) =
      (M₂ - k) * (N - M₁).choose (M₂ - k) := h2.symm
  calc (k + 1) * (N - M₁ - (M₂ - (k + 1))) *
        (M₁.choose (k + 1) * (N - M₁).choose (M₂ - (k + 1)))
      = ((k + 1) * M₁.choose (k + 1)) *
        ((N - M₁ - (M₂ - (k + 1))) * (N - M₁).choose (M₂ - (k + 1))) := by ring
    _ = ((M₁ - k) * M₁.choose k) * ((M₂ - k) * (N - M₁).choose (M₂ - k)) := by rw [h1, h2']
    _ = (M₁ - k) * (M₂ - k) * (M₁.choose k * (N - M₁).choose (M₂ - k)) := by ring

/-- Exact real recurrence for consecutive hypergeometric weights. -/
private theorem hypergeometricWeight_toReal_recurrence {N M₁ M₂ k : ℕ}
    (hM₂ : M₂ ≤ N) (hkM₂ : k < M₂) :
    ((k + 1 : ℕ) : ℝ) * ((N - M₁ - (M₂ - (k + 1)) : ℕ) : ℝ) *
        (hypergeometricWeight N M₁ M₂ (k + 1)).toReal =
      ((M₁ - k : ℕ) : ℝ) * ((M₂ - k : ℕ) : ℝ) *
        (hypergeometricWeight N M₁ M₂ k).toReal := by
  have hk1 : k + 1 ≤ M₂ := hkM₂
  have hk0 : k ≤ M₂ := le_of_lt hkM₂
  have hw (j : ℕ) (hj : j ≤ M₂) :
      (hypergeometricWeight N M₁ M₂ j).toReal =
        (M₁.choose j : ℝ) * ((N - M₁).choose (M₂ - j) : ℝ) / (N.choose M₂ : ℝ) := by
    rw [hypergeometricWeight_of_le hj, ENNReal.toReal_div, ENNReal.toReal_mul]
    norm_cast
  rw [hw (k + 1) hk1, hw k hk0]
  have hcast :
      (((k + 1) * (N - M₁ - (M₂ - (k + 1))) *
        (M₁.choose (k + 1) * (N - M₁).choose (M₂ - (k + 1))) : ℕ) : ℝ) =
      (((M₁ - k) * (M₂ - k) * (M₁.choose k * (N - M₁).choose (M₂ - k)) : ℕ) : ℝ) :=
    congrArg Nat.cast (choose_mul_choose_recurrence hkM₂)
  push_cast at hcast
  have hden : (N.choose M₂ : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hM₂
  field_simp [hden]
  push_cast
  linarith

/-- Comparison of consecutive hypergeometric weights: `w(k) ≤ w(k + 1)` when
`(k + 1) * (N + 2) ≤ (M₁ + 1) * (M₂ + 1)`. -/
private theorem hypergeometricWeight_toReal_le_succ {N M₁ M₂ k : ℕ}
    (hM₁ : M₁ ≤ N) (hM₂ : M₂ ≤ N)
    (hinc : (k + 1) * (N + 2) ≤ (M₁ + 1) * (M₂ + 1)) :
    (hypergeometricWeight N M₁ M₂ k).toReal ≤ (hypergeometricWeight N M₁ M₂ (k + 1)).toReal := by
  by_cases h0 : (hypergeometricWeight N M₁ M₂ k).toReal = 0
  · rw [h0]; exact ENNReal.toReal_nonneg
  have hne : hypergeometricWeight N M₁ M₂ k ≠ 0 := by
    intro h; exact h0 (by simp [h])
  obtain ⟨hkM₁, hkM₂, hksub⟩ := (hypergeometricWeight_ne_zero_iff N M₁ M₂ k).mp hne
  have hkM₂_lt : k < M₂ := by
    by_contra h
    have hEq : k = M₂ := by omega
    subst hEq
    nlinarith
  have hle : M₂ - (k + 1) ≤ N - M₁ := by omega
  have hrec := hypergeometricWeight_toReal_recurrence (M₁ := M₁) hM₂ hkM₂_lt
  have hpos_lhs : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * ((N - M₁ - (M₂ - (k + 1)) : ℕ) : ℝ) := by
    have h1 : 0 < N - M₁ - (M₂ - (k + 1)) := by omega
    positivity
  have hineq_nat : (k + 1) * (N - M₁ - (M₂ - (k + 1))) ≤ (M₁ - k) * (M₂ - k) := by
    have h1 : k + 1 ≤ M₂ := hkM₂_lt
    zify [hM₁, hkM₁, le_of_lt hkM₂_lt, hle, h1] at hinc ⊢
    nlinarith
  have hineq : ((k + 1 : ℕ) : ℝ) * ((N - M₁ - (M₂ - (k + 1)) : ℕ) : ℝ) ≤
      ((M₁ - k : ℕ) : ℝ) * ((M₂ - k : ℕ) : ℝ) := by exact_mod_cast hineq_nat
  have hw0 : 0 ≤ (hypergeometricWeight N M₁ M₂ k).toReal := ENNReal.toReal_nonneg
  nlinarith

/-- Comparison of consecutive hypergeometric weights: `w(k + 1) ≤ w(k)` when
`(M₁ + 1) * (M₂ + 1) ≤ (k + 1) * (N + 2)`. -/
private theorem hypergeometricWeight_toReal_succ_le {N M₁ M₂ k : ℕ}
    (hM₁ : M₁ ≤ N) (hM₂ : M₂ ≤ N)
    (hdec : (M₁ + 1) * (M₂ + 1) ≤ (k + 1) * (N + 2)) :
    (hypergeometricWeight N M₁ M₂ (k + 1)).toReal ≤ (hypergeometricWeight N M₁ M₂ k).toReal := by
  by_cases h0 : (hypergeometricWeight N M₁ M₂ (k + 1)).toReal = 0
  · rw [h0]; exact ENNReal.toReal_nonneg
  have hne : hypergeometricWeight N M₁ M₂ (k + 1) ≠ 0 := by
    intro h; exact h0 (by simp [h])
  obtain ⟨hk1M₁, hk1M₂, hk1sub⟩ := (hypergeometricWeight_ne_zero_iff N M₁ M₂ (k + 1)).mp hne
  have hkM₂_lt : k < M₂ := by omega
  have hrec := hypergeometricWeight_toReal_recurrence (M₁ := M₁) hM₂ hkM₂_lt
  have hineq_nat : (M₁ - k) * (M₂ - k) ≤ (k + 1) * (N - M₁ - (M₂ - (k + 1))) := by
    have h1 : k ≤ M₁ := by omega
    have h2 : k + 1 ≤ M₂ := hkM₂_lt
    zify [hM₁, h1, le_of_lt hkM₂_lt, hk1sub, h2] at hdec ⊢
    nlinarith
  have hineq : ((M₁ - k : ℕ) : ℝ) * ((M₂ - k : ℕ) : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * ((N - M₁ - (M₂ - (k + 1)) : ℕ) : ℝ) := by exact_mod_cast hineq_nat
  have hpos_rhs : (0 : ℝ) < ((M₁ - k : ℕ) : ℝ) * ((M₂ - k : ℕ) : ℝ) := by
    have h1 : 0 < M₁ - k := by omega
    have h2 : 0 < M₂ - k := by omega
    positivity
  have hw1 : 0 ≤ (hypergeometricWeight N M₁ M₂ (k + 1)).toReal := ENNReal.toReal_nonneg
  nlinarith

/-- **Unimodality of the hypergeometric distribution**: every point weight is bounded above by the
weight at the canonical mode `((M₁ + 1) * (M₂ + 1)) / (N + 2)`. -/
theorem hypergeometricWeight_toReal_le_mode {N M₁ M₂ : ℕ} (hM₁ : M₁ ≤ N) (hM₂ : M₂ ≤ N) (k : ℕ) :
    (hypergeometricWeight N M₁ M₂ k).toReal ≤
      (hypergeometricWeight N M₁ M₂ (((M₁ + 1) * (M₂ + 1)) / (N + 2))).toReal := by
  set astar := ((M₁ + 1) * (M₂ + 1)) / (N + 2)
  have hle_div : astar * (N + 2) ≤ (M₁ + 1) * (M₂ + 1) := Nat.div_mul_le_self _ _
  have hlt_div : (M₁ + 1) * (M₂ + 1) < (astar + 1) * (N + 2) := by
    have h := Nat.lt_div_mul_add (a := (M₁ + 1) * (M₂ + 1)) (b := N + 2) (by omega)
    calc (M₁ + 1) * (M₂ + 1) < astar * (N + 2) + (N + 2) := h
      _ = (astar + 1) * (N + 2) := by ring
  rcases le_total k astar with hka | hak
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hka
    clear hka
    have hgo : ∀ m : ℕ, k + m ≤ astar →
        (hypergeometricWeight N M₁ M₂ k).toReal ≤
          (hypergeometricWeight N M₁ M₂ (k + m)).toReal := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have h1 : (k + m + 1) * (N + 2) ≤ astar * (N + 2) :=
          Nat.mul_le_mul_right _ hm
        have hstep := hypergeometricWeight_toReal_le_succ hM₁ hM₂ (h1.trans hle_div)
        exact (ih (by omega)).trans hstep
    rw [hd]
    exact hgo d (by omega)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hak
    clear hak
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : (astar + 1) * (N + 2) ≤ (astar + d + 1) * (N + 2) := by
        apply Nat.mul_le_mul_right; omega
      have hstep := hypergeometricWeight_toReal_succ_le hM₁ hM₂ (le_of_lt (hlt_div.trans_le h1))
      exact hstep.trans ih

/-- Stepwise lower bound on the hypergeometric weights to the right of the mode. -/
private theorem hypergeometricWeight_right_window {N M₁ M₂ : ℕ}
    (hM₁ : M₁ ≤ N) (hM₂ : M₂ ≤ N) (hN : 64 ≤ N)
    (hM₂_lo : (N : ℝ) / 4 ≤ M₂) (hM₂_hi : (M₂ : ℝ) ≤ 3 * (N : ℝ) / 4)
    (hM₁_lo : 400 ≤ M₁) (hM₁_hi : (M₁ : ℝ) ≤ (N : ℝ) / 2) :
    let astar := ((M₁ + 1) * (M₂ + 1)) / (N + 2)
    ∀ t : ℕ, t ≤ Nat.sqrt M₁ / 20 →
      (1 - (45 : ℝ) * (t : ℝ) * ((t : ℝ) + 1) / (M₁ : ℝ)) *
          (hypergeometricWeight N M₁ M₂ astar).toReal ≤
        (hypergeometricWeight N M₁ M₂ (astar + t)).toReal ∧
      astar + t ≤ M₂ := by
  intro astar
  have hle_div : astar * (N + 2) ≤ (M₁ + 1) * (M₂ + 1) := Nat.div_mul_le_self _ _
  have hlt_div : (M₁ + 1) * (M₂ + 1) < (astar + 1) * (N + 2) := by
    have h := Nat.lt_div_mul_add (a := (M₁ + 1) * (M₂ + 1)) (b := N + 2) (by omega)
    calc (M₁ + 1) * (M₂ + 1) < astar * (N + 2) + (N + 2) := h
      _ = (astar + 1) * (N + 2) := by ring
  have hN_pos : (0 : ℝ) < N := by positivity
  have hM₁_pos : (0 : ℝ) < M₁ := by positivity
  have ha_lo : (M₁ : ℝ) / 5 ≤ (astar : ℝ) + 1 := by
    have h1 : ((M₁ : ℝ) + 1) * ((M₂ : ℝ) + 1) < ((astar : ℝ) + 1) * ((N : ℝ) + 2) := by
      exact_mod_cast hlt_div
    have h2 : (M₁ : ℝ) * ((N : ℝ) / 4) ≤ ((M₁ : ℝ) + 1) * ((M₂ : ℝ) + 1) := by
      nlinarith only [hM₂_lo, hM₁_pos, hN_pos]
    have h3 : (N : ℝ) + 2 ≤ 5 * ((N : ℝ) / 4) := by
      linarith [show (64 : ℝ) ≤ N by exact_mod_cast hN]
    nlinarith only [h1, h2, h3, hM₁_pos, hN_pos]
  have hrem_lo : (N : ℝ) / 9 ≤ (N : ℝ) - M₁ - M₂ + astar + 1 := by
    have h1 : ((M₁ : ℝ) + 1) * ((M₂ : ℝ) + 1) < ((astar : ℝ) + 1) * ((N : ℝ) + 2) := by
      exact_mod_cast hlt_div
    have hN64 : (64 : ℝ) ≤ N := by exact_mod_cast hN
    have h2 : (N : ℝ) / 2 * ((N : ℝ) / 4) ≤ ((N : ℝ) - M₁) * ((N : ℝ) - M₂) := by
      nlinarith only [hM₁_hi, hM₂_hi, hN_pos]
    have h3 : ((N : ℝ) - M₁) * ((N : ℝ) - M₂) <
        ((N : ℝ) - M₁ - M₂ + astar + 1) * ((N : ℝ) + 2) := by
      nlinarith only [h1, hM₁_hi, hM₂_hi, hN_pos]
    nlinarith only [h2, h3, hN64]
  have ha_le_M₁ : astar ≤ M₁ := by
    have : astar * (N + 2) < (M₁ + 1) * (N + 2) := by nlinarith only [hle_div, hM₂]
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right this)
  have ha_le_M₂ : astar ≤ M₂ := by
    have : astar * (N + 2) < (M₂ + 1) * (N + 2) := by nlinarith only [hle_div, hM₁]
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right this)
  have ha_rem_pos : M₂ ≤ N - M₁ + astar := by
    have h1 : (N : ℝ) / 9 ≤ (N : ℝ) - M₁ - M₂ + astar + 1 := hrem_lo
    have hN64 : (64 : ℝ) ≤ N := by exact_mod_cast hN
    have h4 : (M₁ : ℝ) + M₂ ≤ (N : ℝ) + astar := by linarith only [h1, hN64]
    have h5 : M₁ + M₂ ≤ N + astar := by exact_mod_cast h4
    omega
  intro t ht
  induction t with
  | zero =>
    simp [ha_le_M₂]
  | succ t ih =>
    obtain ⟨ih_w, ih_le⟩ := ih (by omega)
    have ht_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hsq : Nat.sqrt M₁ ^ 2 ≤ M₁ := by rw [sq]; exact Nat.sqrt_le M₁
    have ht_real : (t : ℝ) + 1 ≤ Real.sqrt M₁ / 20 := by
      have h1 : 20 * (t + 1) ≤ Nat.sqrt M₁ := by omega
      have h2 : (20 : ℝ) * ((t : ℝ) + 1) ≤ (Nat.sqrt M₁ : ℝ) := by exact_mod_cast h1
      have h3 : (Nat.sqrt M₁ : ℝ) ≤ Real.sqrt M₁ := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hsq)
      linarith only [h2, h3]
    have hM₁_sqrt : (20 : ℝ) ≤ Real.sqrt M₁ := by
      have : (20 : ℝ) ^ 2 ≤ (M₁ : ℝ) := by
        have : (400 : ℝ) ≤ M₁ := by exact_mod_cast hM₁_lo
        linarith only [this]
      exact (Real.le_sqrt (by positivity) (by positivity)).mpr this
    have hstep_gap : ((astar + t + 1 : ℕ) : ℝ) * ((N : ℝ) + 2) -
        ((M₁ : ℝ) + 1) * ((M₂ : ℝ) + 1) ≤ ((t : ℝ) + 1) * ((N : ℝ) + 2) := by
      have h1 : (astar : ℝ) * ((N : ℝ) + 2) ≤ ((M₁ : ℝ) + 1) * ((M₂ : ℝ) + 1) := by
        exact_mod_cast hle_div
      push_cast; linarith only [h1]
    have hfrac_small : (90 : ℝ) * ((t : ℝ) + 1) / (M₁ : ℝ) < 1 := by
      have h2 : (90 : ℝ) * ((t : ℝ) + 1) ≤ 90 * (Real.sqrt M₁ / 20) := by linarith only [ht_real]
      have h3 : (Real.sqrt M₁) * (Real.sqrt M₁) = (M₁ : ℝ) := Real.mul_self_sqrt (by positivity)
      rw [div_lt_one hM₁_pos]
      nlinarith only [h2, h3, hM₁_sqrt]
    have hN64 : (64 : ℝ) ≤ N := by exact_mod_cast hN
    have hN2 : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by linarith only [hN64]
    have ha_t_lo : (M₁ : ℝ) / 5 ≤ ((astar + t + 1 : ℕ) : ℝ) := by
      push_cast; linarith only [ha_lo, ht_nonneg]
    have hsub_ge : (N : ℝ) / 9 ≤ (N : ℝ) - M₁ - M₂ + (astar + t + 1) := by
      linarith only [hrem_lo, ht_nonneg]
    have hprod_lo : (M₁ : ℝ) * (N : ℝ) / 45 ≤
        ((astar + t + 1 : ℕ) : ℝ) * ((N : ℝ) - M₁ - M₂ + astar + t + 1) := by
      nlinarith only [ha_t_lo, hsub_ge, hM₁_pos, hN_pos]
    have htN_le : ((t : ℝ) + 1) * ((N : ℝ) + 2) ≤ ((t : ℝ) + 1) * (2 * (N : ℝ)) := by
      nlinarith only [hN2, ht_nonneg]
    have hkM₂_lt : astar + t < M₂ := by
      by_contra h
      have hEq : astar + t = M₂ := by omega
      have hM₂_sub : (M₂ : ℝ) - (astar + t) = 0 := by
        have hEqR : (astar + t : ℝ) = (M₂ : ℝ) := by exact_mod_cast hEq
        linarith only [hEqR]
      have hgap_eq : ((astar + t + 1 : ℕ) : ℝ) * ((N : ℝ) - M₁ - M₂ + astar + t + 1) -
          ((M₁ : ℝ) - (astar + t)) * ((M₂ : ℝ) - (astar + t)) =
          ((astar + t + 1 : ℕ) : ℝ) * ((N : ℝ) + 2) - ((M₁ : ℝ) + 1) * ((M₂ : ℝ) + 1) := by
        push_cast; ring
      have hzero : ((M₁ : ℝ) - (astar + t)) * ((M₂ : ℝ) - (astar + t)) = 0 := by
        rw [hM₂_sub, mul_zero]
      have hbad : (M₁ : ℝ) * (N : ℝ) / 45 ≤ ((t : ℝ) + 1) * (2 * (N : ℝ)) := by
        linarith only [hprod_lo, hgap_eq, hzero, hstep_gap, htN_le]
      have hbad2 : (M₁ : ℝ) ≤ 90 * ((t : ℝ) + 1) := by nlinarith only [hbad, hN_pos]
      rw [div_lt_one hM₁_pos] at hfrac_small
      linarith only [hbad2, hfrac_small]
    have hle_sub : M₂ - (astar + t + 1) ≤ N - M₁ := by omega
    have hnat_sub : ((N - M₁ - (M₂ - (astar + t + 1)) : ℕ) : ℝ) =
        (N : ℝ) - M₁ - M₂ + astar + t + 1 := by
      rw [Nat.cast_sub hle_sub, Nat.cast_sub hM₁, Nat.cast_sub hkM₂_lt]
      push_cast; ring
    have hdenom_lo : (M₁ : ℝ) * (N : ℝ) / 45 ≤
        ((astar + t + 1 : ℕ) : ℝ) * ((N - M₁ - (M₂ - (astar + t + 1)) : ℕ) : ℝ) := by
      rw [hnat_sub]; exact hprod_lo
    refine ⟨?_, hkM₂_lt⟩
    have hrec := hypergeometricWeight_toReal_recurrence (M₁ := M₁) hM₂ hkM₂_lt
    have hnum_le_den :
        ((astar + t + 1 : ℕ) : ℝ) * ((N - M₁ - (M₂ - (astar + t + 1)) : ℕ) : ℝ) -
          ((M₁ - (astar + t) : ℕ) : ℝ) * ((M₂ - (astar + t) : ℕ) : ℝ) ≤
        ((t : ℝ) + 1) * ((N : ℝ) + 2) := by
      have ha_t_le_M₁ : astar + t ≤ M₁ := by
        by_contra h
        have hM₁_lt : M₁ < astar + t := by omega
        have hgap_eq : ((astar + t + 1 : ℕ) : ℝ) * ((N : ℝ) - M₁ - M₂ + astar + t + 1) -
            ((M₁ : ℝ) - (astar + t)) * ((M₂ : ℝ) - (astar + t)) =
            ((astar + t + 1 : ℕ) : ℝ) * ((N : ℝ) + 2) - ((M₁ : ℝ) + 1) * ((M₂ : ℝ) + 1) := by
          push_cast; ring
        have hM₁_lt_R : (M₁ : ℝ) < (astar + t : ℕ) := by exact_mod_cast hM₁_lt
        have hM₂_gt_R : (astar + t : ℕ) < (M₂ : ℝ) := by exact_mod_cast hkM₂_lt
        have hneg : ((M₁ : ℝ) - (astar + t)) * ((M₂ : ℝ) - (astar + t)) ≤ 0 := by
          push_cast at hM₁_lt_R hM₂_gt_R; nlinarith only [hM₁_lt_R, hM₂_gt_R]
        have hbad : (M₁ : ℝ) * (N : ℝ) / 45 ≤ ((t : ℝ) + 1) * (2 * (N : ℝ)) := by
          linarith only [hprod_lo, hgap_eq, hneg, hstep_gap, htN_le]
        have hbad2 : (M₁ : ℝ) ≤ 90 * ((t : ℝ) + 1) := by nlinarith only [hbad, hN_pos]
        rw [div_lt_one hM₁_pos] at hfrac_small
        linarith only [hbad2, hfrac_small]
      rw [hnat_sub, Nat.cast_sub ha_t_le_M₁, Nat.cast_sub (le_of_lt hkM₂_lt)]
      have hgap_eq : ((astar + t + 1 : ℕ) : ℝ) * ((N : ℝ) - M₁ - M₂ + astar + t + 1) -
          ((M₁ : ℝ) - ((astar + t : ℕ) : ℝ)) * ((M₂ : ℝ) - ((astar + t : ℕ) : ℝ)) =
          ((astar + t + 1 : ℕ) : ℝ) * ((N : ℝ) + 2) - ((M₁ : ℝ) + 1) * ((M₂ : ℝ) + 1) := by
        push_cast; ring
      linarith only [hgap_eq, hstep_gap]
    have hden_pos :
        (0 : ℝ) < ((astar + t + 1 : ℕ) : ℝ) * ((N - M₁ - (M₂ - (astar + t + 1)) : ℕ) : ℝ) := by
      nlinarith only [hdenom_lo, hM₁_pos, hN_pos]
    have hratio :
        (1 - (90 : ℝ) * ((t : ℝ) + 1) / (M₁ : ℝ)) *
            (hypergeometricWeight N M₁ M₂ (astar + t)).toReal ≤
          (hypergeometricWeight N M₁ M₂ (astar + t + 1)).toReal := by
      have hw_nonneg : 0 ≤ (hypergeometricWeight N M₁ M₂ (astar + t)).toReal :=
        ENNReal.toReal_nonneg
      have h1 : ((t : ℝ) + 1) * ((N : ℝ) + 2) ≤
          (90 : ℝ) * ((t : ℝ) + 1) / (M₁ : ℝ) *
            (((astar + t + 1 : ℕ) : ℝ) * ((N - M₁ - (M₂ - (astar + t + 1)) : ℕ) : ℝ)) := by
        have h2 : (90 : ℝ) * ((t : ℝ) + 1) / (M₁ : ℝ) * ((M₁ : ℝ) * (N : ℝ) / 45) =
            2 * ((t : ℝ) + 1) * (N : ℝ) := by
          field_simp [ne_of_gt hM₁_pos]; ring
        have h3 : 0 ≤ (90 : ℝ) * ((t : ℝ) + 1) / (M₁ : ℝ) := by positivity
        nlinarith only [hdenom_lo, htN_le, h2, h3]
      have hC : (1 - (90 : ℝ) * ((t : ℝ) + 1) / (M₁ : ℝ)) *
          (((astar + t + 1 : ℕ) : ℝ) * ((N - M₁ - (M₂ - (astar + t + 1)) : ℕ) : ℝ)) ≤
          ((M₁ - (astar + t) : ℕ) : ℝ) * ((M₂ - (astar + t) : ℕ) : ℝ) := by
        linarith only [hnum_le_den, h1]
      have hDw : (1 - (90 : ℝ) * ((t : ℝ) + 1) / (M₁ : ℝ)) *
          (((astar + t + 1 : ℕ) : ℝ) * ((N - M₁ - (M₂ - (astar + t + 1)) : ℕ) : ℝ)) *
          (hypergeometricWeight N M₁ M₂ (astar + t)).toReal ≤
          (((astar + t + 1 : ℕ) : ℝ) * ((N - M₁ - (M₂ - (astar + t + 1)) : ℕ) : ℝ)) *
          (hypergeometricWeight N M₁ M₂ (astar + t + 1)).toReal := by
        rw [hrec]
        exact mul_le_mul_of_nonneg_right hC hw_nonneg
      nlinarith only [hDw, hden_pos]
    have hcoeff_nonneg : 0 ≤ 1 - (90 : ℝ) * ((t : ℝ) + 1) / (M₁ : ℝ) :=
      le_of_lt (sub_pos.mpr hfrac_small)
    have hcomb :
        1 - (45 : ℝ) * ((t : ℝ) + 1) * (((t : ℝ) + 1) + 1) / (M₁ : ℝ) ≤
          (1 - (90 : ℝ) * ((t : ℝ) + 1) / (M₁ : ℝ)) *
            (1 - (45 : ℝ) * (t : ℝ) * ((t : ℝ) + 1) / (M₁ : ℝ)) := by
      have hprod_nonneg : 0 ≤ ((90 : ℝ) * ((t : ℝ) + 1) / (M₁ : ℝ)) *
          ((45 : ℝ) * (t : ℝ) * ((t : ℝ) + 1) / (M₁ : ℝ)) := by positivity
      have halg : (1 - (90 : ℝ) * ((t : ℝ) + 1) / (M₁ : ℝ)) *
          (1 - (45 : ℝ) * (t : ℝ) * ((t : ℝ) + 1) / (M₁ : ℝ)) -
          (1 - (45 : ℝ) * ((t : ℝ) + 1) * (((t : ℝ) + 1) + 1) / (M₁ : ℝ)) =
          ((90 : ℝ) * ((t : ℝ) + 1) / (M₁ : ℝ)) *
          ((45 : ℝ) * (t : ℝ) * ((t : ℝ) + 1) / (M₁ : ℝ)) := by
        field_simp [ne_of_gt hM₁_pos]; ring
      linarith only [hprod_nonneg, halg]
    have hwstar_nonneg : 0 ≤ (hypergeometricWeight N M₁ M₂ astar).toReal := ENNReal.toReal_nonneg
    have hmul := mul_le_mul_of_nonneg_left ih_w hcoeff_nonneg
    have hmul2 := mul_le_mul_of_nonneg_right hcomb hwstar_nonneg
    rw [← Nat.add_assoc]
    rw [← mul_assoc] at hmul
    push_cast
    linarith only [hmul, hmul2, hratio]

/-- **Explicit point-probability anti-concentration for hypergeometric distributions**: when
`N / 4 ≤ M₂ ≤ 3 * N / 4` and `√N ≤ M₁ ≤ N / 2` with `1 ≤ N`, every point mass of
`TauCeti.Probability.hypergeometricWeight N M₁ M₂` is at most `40 / N ^ (1 / 4)`. -/
theorem hypergeometricWeight_toReal_le_antiConcentration {N M₁ M₂ : ℕ}
    (hN : 1 ≤ N) (hM₂_lo : (N : ℝ) / 4 ≤ M₂) (hM₂_hi : (M₂ : ℝ) ≤ 3 * (N : ℝ) / 4)
    (hM₁_lo : Real.sqrt N ≤ M₁) (hM₁_hi : (M₁ : ℝ) ≤ (N : ℝ) / 2) (a : ℕ) :
    (hypergeometricWeight N M₁ M₂ a).toReal ≤ 40 / (N : ℝ) ^ ((1 : ℝ) / 4) := by
  have hM₁ : M₁ ≤ N := by
    have : (M₁ : ℝ) ≤ N := by linarith [show (0 : ℝ) ≤ N by positivity]
    exact_mod_cast this
  have hM₂ : M₂ ≤ N := by
    have : (M₂ : ℝ) ≤ N := by linarith [show (0 : ℝ) ≤ N by positivity]
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < N := by positivity
  have hw_le_one : (hypergeometricWeight N M₁ M₂ a).toReal ≤ 1 := by
    have hsum := sum_hypergeometricWeight hM₁ hM₂
    by_cases ha : a ≤ M₂
    · have hle : hypergeometricWeight N M₁ M₂ a ≤
          ∑ k ∈ Finset.range (M₂ + 1), hypergeometricWeight N M₁ M₂ k :=
        Finset.single_le_sum (f := fun k => hypergeometricWeight N M₁ M₂ k)
          (fun _ _ => bot_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le ha))
      rw [hsum] at hle
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    · rw [hypergeometricWeight_of_not_le ha]; simp
  by_cases hM₁_small : M₁ < 400
  · have hM₁_lt : (M₁ : ℝ) < 400 := by exact_mod_cast hM₁_small
    have hsqrtN : Real.sqrt N < 400 := lt_of_le_of_lt hM₁_lo hM₁_lt
    have hN_lt : (N : ℝ) < 400 ^ 2 := by
      have := mul_self_lt_mul_self (Real.sqrt_nonneg N) hsqrtN
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at this
    have hN_rpow : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ 20 := by
      have h1 : (N : ℝ) ≤ (20 : ℝ) ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h20 : (400 : ℝ) ^ 2 = (20 : ℝ) ^ (4 : ℕ) := by norm_num
        linarith only [hN_lt, h20]
      calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ ((20 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) h1 (by positivity)
        _ = 20 := by rw [← Real.rpow_mul (by positivity)]; norm_num
    have h40 : 1 ≤ 40 / (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [one_le_div (Real.rpow_pos_of_pos hN_pos _)]
      linarith
    exact hw_le_one.trans h40
  · push Not at hM₁_small
    have hN64 : 64 ≤ N := by
      have : (400 : ℝ) ≤ (N : ℝ) / 2 := le_trans (by exact_mod_cast hM₁_small) hM₁_hi
      have : (64 : ℝ) ≤ N := by linarith
      exact_mod_cast this
    set astar := ((M₁ + 1) * (M₂ + 1)) / (N + 2)
    set L := Nat.sqrt M₁ / 20
    have hwin := hypergeometricWeight_right_window hM₁ hM₂ hN64 hM₂_lo hM₂_hi hM₁_small hM₁_hi
    have hhalf : ∀ t ∈ Finset.range (L + 1),
        (1 / 2 : ℝ) * (hypergeometricWeight N M₁ M₂ astar).toReal ≤
          (hypergeometricWeight N M₁ M₂ (astar + t)).toReal := by
      intro t ht
      have htL : t ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have h1 := (hwin t htL).1
      have hsq : Nat.sqrt M₁ ^ 2 ≤ M₁ := by rw [sq]; exact Nat.sqrt_le M₁
      have h20 : 20 * L ≤ Nat.sqrt M₁ := Nat.mul_div_le _ _
      have hL_ge : 1 ≤ L := by
        have hsq20 : 20 ≤ Nat.sqrt M₁ := Nat.le_sqrt.mpr (by omega)
        exact Nat.div_pos hsq20 (by omega)
      have ht_le : (t : ℝ) * ((t : ℝ) + 1) ≤ (M₁ : ℝ) / 90 := by
        have htL' : t ≤ L := htL
        have h1' : t * (t + 1) ≤ 2 * L * L := by
          have : t + 1 ≤ 2 * L := by omega
          nlinarith only [htL', this]
        have h2' : 400 * (L * L) ≤ M₁ := by
          calc 400 * (L * L) = (20 * L) ^ 2 := by ring
            _ ≤ Nat.sqrt M₁ ^ 2 := Nat.pow_le_pow_left h20 2
            _ ≤ M₁ := hsq
        have h3' : 90 * (t * (t + 1)) ≤ M₁ := by nlinarith only [h1', h2']
        have h3R : (90 : ℝ) * ((t : ℝ) * ((t : ℝ) + 1)) ≤ (M₁ : ℝ) := by exact_mod_cast h3'
        linarith only [h3R]
      have hM₁_pos : (0 : ℝ) < M₁ := by positivity
      have hcoeff : (1 / 2 : ℝ) ≤ 1 - (45 : ℝ) * (t : ℝ) * ((t : ℝ) + 1) / (M₁ : ℝ) := by
        have : (45 : ℝ) * (t : ℝ) * ((t : ℝ) + 1) / (M₁ : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hM₁_pos]; linarith only [ht_le]
        linarith only [this]
      have hwstar_nonneg : 0 ≤ (hypergeometricWeight N M₁ M₂ astar).toReal := ENNReal.toReal_nonneg
      nlinarith only [h1, hcoeff, hwstar_nonneg]
    have hsum_le_one :
        ∑ t ∈ Finset.range (L + 1), (hypergeometricWeight N M₁ M₂ (astar + t)).toReal ≤ 1 := by
      have hsub : (Finset.range (L + 1)).image (fun t => astar + t) ⊆ Finset.range (M₂ + 1) := by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        have htL := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hwin t htL).2)
      calc ∑ t ∈ Finset.range (L + 1), (hypergeometricWeight N M₁ M₂ (astar + t)).toReal
          = ∑ k ∈ (Finset.range (L + 1)).image (fun t => astar + t),
              (hypergeometricWeight N M₁ M₂ k).toReal :=
            (Finset.sum_image (f := fun k => (hypergeometricWeight N M₁ M₂ k).toReal)
              (fun _ _ _ _ h => Nat.add_left_cancel h)).symm
        _ ≤ ∑ k ∈ Finset.range (M₂ + 1), (hypergeometricWeight N M₁ M₂ k).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ENNReal.toReal_nonneg)
        _ = (∑ k ∈ Finset.range (M₂ + 1), hypergeometricWeight N M₁ M₂ k).toReal :=
            (ENNReal.toReal_sum fun k _ => hypergeometricWeight_ne_top N M₁ M₂ k hM₂).symm
        _ = 1 := by rw [sum_hypergeometricWeight hM₁ hM₂]; simp
    have hsum_ge :
        ((L + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (hypergeometricWeight N M₁ M₂ astar).toReal) ≤ 1 := by
      calc ((L + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (hypergeometricWeight N M₁ M₂ astar).toReal)
          = ∑ _t ∈ Finset.range (L + 1),
              (1 / 2 : ℝ) * (hypergeometricWeight N M₁ M₂ astar).toReal := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Finset.range (L + 1), (hypergeometricWeight N M₁ M₂ (astar + t)).toReal :=
            Finset.sum_le_sum hhalf
        _ ≤ 1 := hsum_le_one
    have hL1_lo : Real.sqrt M₁ / 20 ≤ ((L + 1 : ℕ) : ℝ) := by
      have hnat : Nat.sqrt M₁ < 20 * (L + 1) := by
        have h := Nat.lt_div_mul_add (a := Nat.sqrt M₁) (b := 20) (by omega)
        dsimp only [L]
        omega
      have hsq_gt : M₁ < (Nat.sqrt M₁ + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt M₁
      have h1 : Nat.sqrt M₁ + 1 ≤ 20 * (L + 1) := hnat
      have h2 : (M₁ : ℝ) < ((20 * (L + 1) : ℕ) : ℝ) ^ 2 := by
        have : M₁ < (20 * (L + 1)) ^ 2 := lt_of_lt_of_le hsq_gt (Nat.pow_le_pow_left h1 2)
        exact_mod_cast this
      have h3 : Real.sqrt M₁ ≤ ((20 * (L + 1) : ℕ) : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, le_of_lt h2⟩
      push_cast at h3 ⊢
      linarith only [h3]
    have hNrpow_le : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt M₁ := by
      have h1 : (N : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt N) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [h1]
      exact Real.sqrt_le_sqrt hM₁_lo
    have hmode_bound : (hypergeometricWeight N M₁ M₂ astar).toReal ≤
        40 / (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have hpos : 0 < (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hN_pos _
      rw [le_div_iff₀ hpos]
      have hwstar_nonneg : 0 ≤ (hypergeometricWeight N M₁ M₂ astar).toReal := ENNReal.toReal_nonneg
      nlinarith only [hsum_ge, hL1_lo, hNrpow_le, hwstar_nonneg]
    exact (hypergeometricWeight_toReal_le_mode hM₁ hM₂ a).trans hmode_bound

/-- **Hypergeometric measure singleton anti-concentration**: in the balanced parameter regime,
every singleton has measure at most `40 / N ^ (1 / 4)`. -/
theorem hypergeometricMeasure_real_singleton_le {N M₁ M₂ : ℕ}
    (hN : 1 ≤ N) (hM₂_lo : (N : ℝ) / 4 ≤ M₂) (hM₂_hi : (M₂ : ℝ) ≤ 3 * (N : ℝ) / 4)
    (hM₁_lo : Real.sqrt N ≤ M₁) (hM₁_hi : (M₁ : ℝ) ≤ (N : ℝ) / 2) (a : ℕ) :
    (hypergeometricMeasure N M₁ M₂).real {a} ≤ 40 / (N : ℝ) ^ ((1 : ℝ) / 4) := by
  have hM₁ : M₁ ≤ N := by
    have : (M₁ : ℝ) ≤ N := by linarith [show (0 : ℝ) ≤ N by positivity]
    exact_mod_cast this
  rw [MeasureTheory.measureReal_def, hypergeometricMeasure_singleton hM₁]
  exact hypergeometricWeight_toReal_le_antiConcentration hN hM₂_lo hM₂_hi hM₁_lo hM₁_hi a

end PaperLib.Probability
