module

public import PaperLib.Analysis.SpecialFunctions.GammaBinomial
public import PaperLib.Analysis.SpecialFunctions.Racah

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Generalized Binomial Boundary Series and Kummer's `${}_2F_1(-1)` Summation

This module develops boundary evaluations at `z = 1` for generalized real binomial series
(`Real.gammaChoose`) and proves Kummer's summation theorem for Gauss's ordinary hypergeometric
series `${}_2F_1(a, b; 1 + a - b; -1)` in both unconditional (`HasSum` / `tsum` /
`ordinaryHypergeometric` / `Hypergeometric.generalized`) and ordered partial-sum (`Tendsto`) forms:

1. **Generalized binomial (`Real.gammaChoose`) evaluations at unit argument**:
   rising-factorial formula `PaperLib.Real.gammaChoose_natCast_right_eq_pochhammer`, absolute
   summability and `HasSum` / `tsum` evaluations for `0 ≤ α` (`PaperLib.Real.hasSum_gammaChoose`,
   `PaperLib.Real.tsum_gammaChoose`) and `1 ≤ α` (`PaperLib.Real.hasSum_mul_succ_gammaChoose`,
   `PaperLib.Real.tsum_mul_succ_gammaChoose`), and ordered partial-sum convergence across the
   conditional strips `-1 < α` (`PaperLib.Real.tendsto_sum_range_gammaChoose`) and `0 ≤ α`
   (`PaperLib.Real.tendsto_sum_range_mul_succ_gammaChoose`).
2. **Kummer's `${}_2F_1(a, b; 1 + a - b; -1)` summation**:
   proved via contiguous `a → a + 2` and `b → b - 1` telescoping recurrences, yielding ordered
   partial-sum convergence across the full convergence half-plane `b < 1`
   (`PaperLib.Real.tendsto_sum_range_kummer_neg_one_legendre`,
   `PaperLib.Real.tendsto_sum_range_kummer_neg_one`) and unconditional `HasSum` / `tsum` /
   `ordinaryHypergeometric` / `Hypergeometric.generalized` evaluations on `b < 1 / 2`
   (`PaperLib.Real.hasSum_kummer_neg_one_legendre`, `PaperLib.Real.hasSum_kummer_neg_one`,
   `PaperLib.Real.tsum_kummer_neg_one`, `PaperLib.Real.ordinaryHypergeometric_kummer_neg_one`,
   `PaperLib.Hypergeometric.generalized_kummer_neg_one`).
3. **Concrete witness and boundary sharpness**:
   Leibniz's quarter-pi partial-sum limit `PaperLib.Real.tendsto_sum_range_leibniz_quarter_pi` at
   `(a, b) = (1, 1 / 2)` paired with non-summability
   `PaperLib.Real.not_summable_kummer_neg_one_half` demonstrating sharpness of `b < 1 / 2` for
   `HasSum`.

## Main declarations

* `PaperLib.Real.gammaChoose_natCast_right_eq_pochhammer`,
  `PaperLib.Real.summable_abs_gammaChoose`, `PaperLib.Real.tendsto_gammaChoose_atTop_zero`,
  `PaperLib.Real.hasSum_gammaChoose`, `PaperLib.Real.tsum_gammaChoose`,
  `PaperLib.Real.tendsto_sum_range_gammaChoose`, `PaperLib.Real.hasSum_mul_succ_gammaChoose`,
  `PaperLib.Real.tsum_mul_succ_gammaChoose`,
  `PaperLib.Real.tendsto_sum_range_mul_succ_gammaChoose`.
* `PaperLib.Real.summable_abs_kummer_neg_one`,
  `PaperLib.Real.tendsto_sum_range_kummer_neg_one_legendre`,
  `PaperLib.Real.tendsto_sum_range_kummer_neg_one`,
  `PaperLib.Real.hasSum_kummer_neg_one_legendre`, `PaperLib.Real.hasSum_kummer_neg_one`,
  `PaperLib.Real.tsum_kummer_neg_one`, `PaperLib.Real.ordinaryHypergeometric_kummer_neg_one`,
  `PaperLib.Hypergeometric.generalized_kummer_neg_one`.
* `PaperLib.Real.tendsto_sum_range_leibniz_quarter_pi`,
  `PaperLib.Real.not_summable_kummer_neg_one_half`.
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Asymptotics Nat Topology

section Helpers

private lemma ascPochhammer_eval_ne_zero {c : ℝ} (hc : ∀ k : ℕ, c + k ≠ 0) (n : ℕ) :
    (ascPochhammer ℝ n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩
  exact hc k (by linear_combination hkc)

private lemma ascPochhammer_mono (n : ℕ) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (ascPochhammer ℝ n).eval u ≤ (ascPochhammer ℝ n).eval v := by
  induction n with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j])
      ((ascPochhammer_pos j u hu).le.trans ih)

private lemma ascPochhammer_eval_eq_prod_range (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ n).eval a = ∏ j ∈ range n, (a + j) := by
  induction n with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

private lemma tendsto_prod_range_const {k : ℕ} {f : ℕ → ℕ → ℝ} {c : ℝ}
    (hf : ∀ j ∈ range k, Tendsto (fun m : ℕ ↦ f m j) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ ↦ ∏ j ∈ range k, f m j) atTop (𝓝 (c ^ k)) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have ih' := ih fun j hj ↦ hf j (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hj)))
    have hn := hf n (mem_range.mpr (Nat.lt_succ_self n))
    rw [pow_succ]
    exact (ih'.mul hn).congr fun m ↦ (prod_range_succ (f m) n).symm

private lemma div_Gamma_add_one_eq (z : ℝ) : z / Real.Gamma (z + 1) = 1 / Real.Gamma z := by
  by_cases hz : ∀ k : ℕ, z ≠ -(k : ℝ)
  · have hz0 : z ≠ 0 := by simpa using hz 0
    have hGz : Real.Gamma z ≠ 0 := Real.Gamma_ne_zero hz
    rw [Real.Gamma_add_one hz0]
    field_simp [hz0, hGz]
  · push Not at hz
    obtain ⟨k, rfl⟩ := hz
    cases k with
    | zero => simp
    | succ j =>
      rw [show -((j + 1 : ℕ) : ℝ) + 1 = -(j : ℝ) by push_cast; ring,
        Real.Gamma_neg_nat_eq_zero, Real.Gamma_neg_nat_eq_zero, div_zero, div_zero]

private lemma isEquivalent_pochhammer_two_div_two {α₁ α₂ β₁ β₂ : ℝ}
    (hα₁ : ∀ k : ℕ, α₁ ≠ -k) (hα₂ : ∀ k : ℕ, α₂ ≠ -k)
    (hβ₁ : ∀ k : ℕ, β₁ + k ≠ 0) (hβ₂ : ∀ k : ℕ, β₂ + k ≠ 0) :
    (fun n : ℕ ↦
      ((ascPochhammer ℝ n).eval α₁ * (ascPochhammer ℝ n).eval α₂) /
        ((ascPochhammer ℝ n).eval β₁ * (ascPochhammer ℝ n).eval β₂)) ~[atTop]
      fun n : ℕ ↦
        (Real.Gamma β₁ * Real.Gamma β₂ / (Real.Gamma α₁ * Real.Gamma α₂)) *
          (n : ℝ) ^ (α₁ + α₂ - (β₁ + β₂)) := by
  have hβ₁' : ∀ k : ℕ, β₁ ≠ -k := fun k hk ↦ hβ₁ k (by linear_combination hk)
  have hβ₂' : ∀ k : ℕ, β₂ ≠ -k := fun k hk ↦ hβ₂ k (by linear_combination hk)
  have hGα₁ := Real.Gamma_ne_zero hα₁
  have hGα₂ := Real.Gamma_ne_zero hα₂
  have hGβ₁ := Real.Gamma_ne_zero hβ₁'
  have hGβ₂ := Real.Gamma_ne_zero hβ₂'
  have hquot := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦
      Real.Gamma β₁ * Real.Gamma β₂ / (Real.Gamma α₁ * Real.Gamma α₂))).mul
    (((Real.isEquivalent_Gamma_natCast_add_one_add (α₁ - 1)).mul
      (Real.isEquivalent_Gamma_natCast_add_one_add (α₂ - 1))).div
      ((Real.isEquivalent_Gamma_natCast_add_one_add (β₁ - 1)).mul
        (Real.isEquivalent_Gamma_natCast_add_one_add (β₂ - 1))))
  refine (hquot.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hGβ₁n : Real.Gamma (β₁ + n) ≠ 0 := Real.Gamma_ne_zero fun k (hk : β₁ + n = -k) ↦
      hβ₁ (n + k) (by push_cast; linear_combination hk)
    have hGβ₂n : Real.Gamma (β₂ + n) ≠ 0 := Real.Gamma_ne_zero fun k (hk : β₂ + n = -k) ↦
      hβ₂ (n + k) (by push_cast; linear_combination hk)
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [show (n : ℝ) + 1 + (α₁ - 1) = α₁ + n by ring,
      show (n : ℝ) + 1 + (α₂ - 1) = α₂ + n by ring,
      show (n : ℝ) + 1 + (β₁ - 1) = β₁ + n by ring,
      show (n : ℝ) + 1 + (β₂ - 1) = β₂ + n by ring,
      ← Real.Gamma_add_nat_div_Gamma_eq α₁ hα₁, ← Real.Gamma_add_nat_div_Gamma_eq α₂ hα₂,
      ← Real.Gamma_add_nat_div_Gamma_eq β₁ hβ₁', ← Real.Gamma_add_nat_div_Gamma_eq β₂ hβ₂']
    field_simp [hGα₁, hGα₂, hGβ₁, hGβ₂, hGβ₁n, hGβ₂n]
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [Pi.mul_apply, Pi.div_apply]
    congr 1
    have hcancel :
        (n : ℝ) ^ (α₁ - 1) * (n ! : ℝ) * ((n : ℝ) ^ (α₂ - 1) * (n ! : ℝ)) /
          ((n : ℝ) ^ (β₁ - 1) * (n ! : ℝ) * ((n : ℝ) ^ (β₂ - 1) * (n ! : ℝ))) =
        (n : ℝ) ^ (α₁ - 1) * (n : ℝ) ^ (α₂ - 1) /
          ((n : ℝ) ^ (β₁ - 1) * (n : ℝ) ^ (β₂ - 1)) := by
      field_simp [hfac]
    rw [hcancel, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]
    congr 1; ring

private lemma eventually_zero_pochhammer_two {α₁ α₂ : ℝ}
    (h : (∃ k : ℕ, α₁ = -k) ∨ ∃ k : ℕ, α₂ = -k) :
    ∃ K : ℕ, ∀ n, K < n → (ascPochhammer ℝ n).eval α₁ * (ascPochhammer ℝ n).eval α₂ = 0 := by
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    refine ⟨k, fun n hkn ↦ ?_⟩ <;>
    (rw [ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) hkn]; ring)

private lemma summable_abs_pochhammer_two_div_two {α₁ α₂ β₁ β₂ : ℝ}
    (hβ₁ : ∀ k : ℕ, β₁ + k ≠ 0) (hβ₂ : ∀ k : ℕ, β₂ + k ≠ 0)
    (hexp : α₁ + α₂ + 1 < β₁ + β₂) :
    Summable (fun n : ℕ ↦
      |((ascPochhammer ℝ n).eval α₁ * (ascPochhammer ℝ n).eval α₂) /
        ((ascPochhammer ℝ n).eval β₁ * (ascPochhammer ℝ n).eval β₂)|) := by
  by_cases hα : (∃ k : ℕ, α₁ = -k) ∨ ∃ k : ℕ, α₂ = -k
  · obtain ⟨K, hK⟩ := eventually_zero_pochhammer_two hα
    refine summable_of_ne_finset_zero (s := range (K + 1)) fun n hn ↦ ?_
    rw [hK n (by rw [mem_range, not_lt] at hn; omega), zero_div, abs_zero]
  push Not at hα
  obtain ⟨hα₁, hα₂⟩ := hα
  let C := |Real.Gamma β₁ * Real.Gamma β₂ / (Real.Gamma α₁ * Real.Gamma α₂)|
  have hsum := (Real.summable_nat_rpow.mpr
    (by linarith : α₁ + α₂ - (β₁ + β₂) < -1)).mul_left C
  refine summable_of_isBigO_nat hsum
    ((isEquivalent_pochhammer_two_div_two hα₁ hα₂ hβ₁ hβ₂).isBigO.norm_left.trans
      (Asymptotics.isBigO_of_le atTop fun n ↦ ?_))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))]

private lemma tendsto_pochhammer_two_div_two_zero {α₁ α₂ β₁ β₂ : ℝ}
    (hβ₁ : ∀ k : ℕ, β₁ + k ≠ 0) (hβ₂ : ∀ k : ℕ, β₂ + k ≠ 0)
    (hexp : α₁ + α₂ < β₁ + β₂) :
    Tendsto (fun n : ℕ ↦
      ((ascPochhammer ℝ n).eval α₁ * (ascPochhammer ℝ n).eval α₂) /
        ((ascPochhammer ℝ n).eval β₁ * (ascPochhammer ℝ n).eval β₂)) atTop (𝓝 0) := by
  by_cases hα : (∃ k : ℕ, α₁ = -k) ∨ ∃ k : ℕ, α₂ = -k
  · obtain ⟨K, hK⟩ := eventually_zero_pochhammer_two hα
    refine tendsto_atTop_of_eventually_const (i₀ := K + 1) fun n hn ↦ ?_
    rw [hK n (by omega), zero_div]
  push Not at hα
  obtain ⟨hα₁, hα₂⟩ := hα
  have heq := isEquivalent_pochhammer_two_div_two hα₁ hα₂ hβ₁ hβ₂
  have hlim : Tendsto (fun n : ℕ ↦
      (Real.Gamma β₁ * Real.Gamma β₂ / (Real.Gamma α₁ * Real.Gamma α₂)) *
        (n : ℝ) ^ (α₁ + α₂ - (β₁ + β₂))) atTop (𝓝 0) := by
    have hr := ((tendsto_rpow_neg_atTop (by linarith : 0 < (β₁ + β₂) - (α₁ + α₂))).comp
      tendsto_natCast_atTop_atTop).const_mul
      (Real.Gamma β₁ * Real.Gamma β₂ / (Real.Gamma α₁ * Real.Gamma α₂))
    rw [mul_zero] at hr
    exact hr.congr fun n ↦ by dsimp only [Function.comp_apply]; congr 2; ring
  exact heq.symm.tendsto_nhds hlim

private lemma tendsto_ascPochhammer_mul_div_mul {α β γ δ : ℝ} (hsum : α + β = γ + δ)
    (hγ : ∀ k : ℕ, γ + k ≠ 0) (hδ : ∀ k : ℕ, δ + k ≠ 0) :
    Tendsto (fun m : ℕ ↦
      ((ascPochhammer ℝ m).eval α * (ascPochhammer ℝ m).eval β) /
        ((ascPochhammer ℝ m).eval γ * (ascPochhammer ℝ m).eval δ))
      atTop (𝓝 (Real.Gamma γ * Real.Gamma δ / (Real.Gamma α * Real.Gamma β))) := by
  by_cases hα : ∃ j : ℕ, α = -j
  · obtain ⟨j, rfl⟩ := hα
    rw [Real.Gamma_neg_nat_eq_zero, zero_mul, div_zero]
    exact tendsto_atTop_of_eventually_const (i₀ := j + 1) fun m hm ↦ by
      rw [ascPochhammer_eval_neg_natCast_of_lt (by omega), zero_mul, zero_div]
  by_cases hβ : ∃ j : ℕ, β = -j
  · obtain ⟨j, rfl⟩ := hβ
    rw [Real.Gamma_neg_nat_eq_zero, mul_zero, div_zero]
    exact tendsto_atTop_of_eventually_const (i₀ := j + 1) fun m hm ↦ by
      rw [ascPochhammer_eval_neg_natCast_of_lt (by omega), mul_zero, zero_div]
  push Not at hα hβ
  have heq := isEquivalent_pochhammer_two_div_two hα hβ hγ hδ
  have hconst : Tendsto (fun m : ℕ ↦
      (Real.Gamma γ * Real.Gamma δ / (Real.Gamma α * Real.Gamma β)) *
        (m : ℝ) ^ (α + β - (γ + δ)))
      atTop (𝓝 (Real.Gamma γ * Real.Gamma δ / (Real.Gamma α * Real.Gamma β))) := by
    simp only [show α + β - (γ + δ) = 0 by linarith, Real.rpow_zero, mul_one]
    exact tendsto_const_nhds
  exact heq.symm.tendsto_nhds hconst

end Helpers

namespace PaperLib.Real

open _root_.Real

/-! ### 1. Generalized Binomial (`gammaChoose`) Evaluations at Unit Argument -/

/-- Rising-factorial representation of `Real.gammaChoose α k` away from the negative-integer poles
`α ∈ {-1, -2, ...}`: `gammaChoose α k = (-1)^k * (-α)_k / k!`. -/
theorem gammaChoose_natCast_right_eq_pochhammer {α : ℝ} (hα : ∀ m : ℕ, α + 1 + m ≠ 0) (k : ℕ) :
    Real.gammaChoose α k = (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (-α) / (k ! : ℝ) := by
  induction k with
  | zero =>
    have hGα : Real.Gamma (α + 1) ≠ 0 :=
      Real.Gamma_ne_zero fun m hm ↦ hα m (by linear_combination hm)
    simp [Real.gammaChoose_zero_right hGα]
  | succ k ih =>
    by_cases hαk : α - k = 0
    · have hα_eq : α = (k : ℝ) := sub_eq_zero.mp hαk
      rw [hα_eq, Real.gammaChoose_natCast, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k),
        Nat.cast_zero, ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) (Nat.lt_succ_self k),
        mul_zero, zero_div]
    · have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk_fac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      rw [Nat.cast_succ, Real.gammaChoose_add_one_right hk1 hαk, ih, ascPochhammer_succ_eval,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp [hk1, hk_fac]
      ring

private lemma ringChoose_eq_gammaChoose {α : ℝ} (hα : ∀ m : ℕ, α + 1 + m ≠ 0) (k : ℕ) :
    Ring.choose α k = Real.gammaChoose α k := by
  rw [gammaChoose_natCast_right_eq_pochhammer hα k]
  induction k with
  | zero => simp
  | succ n ih =>
    have hchoose : ((n + 1 : ℕ) : ℝ) * Ring.choose α (n + 1) = Ring.choose α n * (α - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose α (Nat.le_add_right n 1)
    have hn_fac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), Nat.factorial_succ,
      Nat.cast_mul, ascPochhammer_succ_eval, pow_succ]
    have hprev : Ring.choose α n * (n ! : ℝ) = (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (-α) :=
      (eq_div_iff hn_fac).mp ih
    linear_combination (n ! : ℝ) * hchoose + (α - (n : ℝ)) * hprev

/-- For `0 ≤ α`, the generalized binomial coefficients `Real.gammaChoose α k` are absolutely
summable over `k : ℕ`. -/
theorem summable_abs_gammaChoose {α : ℝ} (hα : 0 ≤ α) :
    Summable (fun k : ℕ ↦ |Real.gammaChoose α k|) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : 0 < k := Nat.pos_of_ne_zero (Finset.notMem_singleton.mp hk)
    rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, Real.gammaChoose_natCast,
      Nat.choose_eq_zero_of_lt hk0, Nat.cast_zero, abs_zero]
  · have hpole : ∀ m : ℕ, α + 1 + m ≠ 0 := fun m ↦ by positivity
    have h1 : ∀ k : ℕ, (1 : ℝ) + k ≠ 0 := fun k ↦ by positivity
    refine (summable_abs_pochhammer_two_div_two (α₁ := -α) (α₂ := 1) h1 h1
      (by linarith)).congr fun k ↦ ?_
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [gammaChoose_natCast_right_eq_pochhammer hpole k, ascPochhammer_eval_one,
      show (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (-α) / (k ! : ℝ) =
        (-1 : ℝ) ^ k * ((ascPochhammer ℝ k).eval (-α) / (k ! : ℝ)) by ring,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    congr 1
    field_simp [hk_ne]

/-- For `-1 < α`, `Real.gammaChoose α k → 0` as `k → ∞`. -/
theorem tendsto_gammaChoose_atTop_zero {α : ℝ} (hα : -1 < α) :
    Tendsto (fun k : ℕ ↦ Real.gammaChoose α k) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hpole : ∀ m : ℕ, α + 1 + m ≠ 0 := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h1 : ∀ k : ℕ, (1 : ℝ) + k ≠ 0 := fun k ↦ by positivity
  have h0 := (tendsto_pochhammer_two_div_two_zero (α₁ := -α) (α₂ := 1) h1 h1 (by linarith)).norm
  rw [norm_zero] at h0
  refine h0.congr fun k ↦ ?_
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [Real.norm_eq_abs, Real.norm_eq_abs, gammaChoose_natCast_right_eq_pochhammer hpole k,
    ascPochhammer_eval_one,
    show (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (-α) / (k ! : ℝ) =
      (-1 : ℝ) ^ k * ((ascPochhammer ℝ k).eval (-α) / (k ! : ℝ)) by ring,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  congr 1
  field_simp [hk_ne]

/-- **Generalized binomial summation at `z = 1` (`HasSum` form)**: for `0 ≤ α`,
`HasSum (fun k : ℕ ↦ Real.gammaChoose α k) ((2 : ℝ) ^ α)`. -/
theorem hasSum_gammaChoose {α : ℝ} (hα : 0 ≤ α) :
    HasSum (fun k : ℕ ↦ Real.gammaChoose α k) ((2 : ℝ) ^ α) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · rw [Real.rpow_zero]
    refine (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun k ↦ ?_
    split_ifs with hk
    · subst hk
      rw [Nat.cast_zero, Real.gammaChoose_zero_right_of_lt (by norm_num : (-1 : ℝ) < 0)]
    · rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, Real.gammaChoose_natCast,
        Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk), Nat.cast_zero]
  · have hmaj := summable_abs_gammaChoose hα
    have hpole : ∀ m : ℕ, α + 1 + m ≠ 0 := fun m ↦ by positivity
    have hdom : Tendsto (fun x : ℝ ↦ ∑' k : ℕ, Real.gammaChoose α k * x ^ k) (𝓝[<] 1)
        (𝓝 (∑' k : ℕ, Real.gammaChoose α k)) := by
      refine tendsto_tsum_of_dominated_convergence hmaj (fun k ↦ ?_) ?_
      · have hpow : Tendsto (fun x : ℝ ↦ x ^ k) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ k)) :=
          (continuous_pow k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using hpow.const_mul (Real.gammaChoose α k)
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx k
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx.1]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)
    have hpow_lim : Tendsto (fun x : ℝ ↦ (1 + x) ^ α) (𝓝[<] 1) (𝓝 ((2 : ℝ) ^ α)) := by
      have hc : ContinuousAt (fun x : ℝ ↦ (1 + x) ^ α) 1 :=
        (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))
      simpa [one_add_one_eq_two] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hball : ∀ᶠ x : ℝ in 𝓝[<] 1,
        (∑' k : ℕ, Real.gammaChoose α k * x ^ k) = (1 + x) ^ α := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      have hx_eball : x ∈ Metric.eball (0 : ℝ) 1 := by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx.1]
        exact ENNReal.ofReal_lt_one.mpr hx.2
      have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum hx_eball
      rw [zero_add] at hs
      refine (hs.congr_fun fun k ↦ ?_).tsum_eq
      simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
        ringChoose_eq_gammaChoose hpole k]
    have htsum : (∑' k : ℕ, Real.gammaChoose α k) = (2 : ℝ) ^ α :=
      tendsto_nhds_unique hdom (hpow_lim.congr' (hball.mono fun _ h ↦ h.symm))
    exact htsum ▸ hmaj.of_abs.hasSum

/-- **Generalized binomial summation at `z = 1` (`tsum` form)**: for `0 ≤ α`,
`∑' k : ℕ, Real.gammaChoose α k = 2 ^ α`. -/
theorem tsum_gammaChoose {α : ℝ} (hα : 0 ≤ α) :
    (∑' k : ℕ, Real.gammaChoose α k) = (2 : ℝ) ^ α :=
  (hasSum_gammaChoose hα).tsum_eq

/-- **Ordered partial-sum evaluation of `Real.gammaChoose` across `-1 < α`**:
`∑ k ∈ range N, Real.gammaChoose α k → 2 ^ α` as `N → ∞`, including the conditionally convergent
strip `-1 < α < 0`. -/
theorem tendsto_sum_range_gammaChoose {α : ℝ} (hα : -1 < α) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, Real.gammaChoose α k) atTop (𝓝 ((2 : ℝ) ^ α)) := by
  rcases le_or_gt 0 α with hα0 | hα_neg
  · exact (hasSum_gammaChoose hα0).tendsto_sum_nat
  · have hα1_pos : 0 < α + 1 := by linarith
    have hrec : ∀ N : ℕ,
        2 * (∑ k ∈ range (N + 1), Real.gammaChoose α k) =
          (∑ k ∈ range (N + 1), Real.gammaChoose (α + 1) k) + Real.gammaChoose α N := by
      intro N
      induction N with
      | zero =>
        rw [sum_range_one, sum_range_one, Nat.cast_zero,
          Real.gammaChoose_zero_right_of_lt hα,
          Real.gammaChoose_zero_right_of_lt (by linarith : -1 < α + 1)]
        norm_num
      | succ n ih =>
        have hpascal : Real.gammaChoose (α + 1) ((n + 1 : ℕ) : ℝ) =
            Real.gammaChoose α n + Real.gammaChoose α ((n + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_succ]
          exact Real.gammaChoose_add_one_eq_add hα1_pos.ne' (by positivity)
            (by linarith [Nat.cast_nonneg (α := ℝ) n])
        rw [sum_range_succ _ (n + 1), sum_range_succ _ (n + 1), mul_add, ih, hpascal]
        ring
    have hshift : Tendsto (fun N : ℕ ↦ ∑ k ∈ range (N + 1), Real.gammaChoose α k) atTop
        (𝓝 ((2 : ℝ) ^ α)) := by
      have h1 := ((hasSum_gammaChoose hα1_pos.le).tendsto_sum_nat.comp
        (tendsto_add_atTop_nat 1)).add (tendsto_gammaChoose_atTop_zero hα)
      have h2 := h1.const_mul (1 / 2 : ℝ)
      have hval : (1 / 2 : ℝ) * ((2 : ℝ) ^ (α + 1) + 0) = (2 : ℝ) ^ α := by
        rw [add_zero, Real.rpow_add two_pos, Real.rpow_one]
        ring
      rw [hval] at h2
      exact h2.congr fun N ↦ by dsimp only [Function.comp_apply]; linarith [hrec N]
    exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- **Weighted generalized binomial summation (`HasSum` form)**: for `1 ≤ α`,
`HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * Real.gammaChoose α k) ((2 + α) * (2 : ℝ) ^ (α - 1))`. -/
theorem hasSum_mul_succ_gammaChoose {α : ℝ} (hα : 1 ≤ α) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * Real.gammaChoose α k)
      ((2 + α) * (2 : ℝ) ^ (α - 1)) := by
  have hα0 : 0 ≤ α := by linarith
  have hα_pos : 0 < α := by linarith
  have hα1 : 0 ≤ α - 1 := by linarith
  have hs1 := hasSum_gammaChoose hα0
  have hs2 : HasSum (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else α * Real.gammaChoose (α - 1) (k - 1))
      (α * (2 : ℝ) ^ (α - 1)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero]
    exact ((hasSum_gammaChoose hα1).mul_left α).congr_fun fun m ↦ by
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hval : (2 : ℝ) ^ α + α * (2 : ℝ) ^ (α - 1) = (2 + α) * (2 : ℝ) ^ (α - 1) := by
    rw [show (2 : ℝ) ^ α = (2 : ℝ) ^ ((α - 1) + 1) by congr 1; ring,
      Real.rpow_add two_pos, Real.rpow_one]
    ring
  rw [← hval]
  refine (hs1.add hs2).congr_fun fun k ↦ ?_
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.cast_succ, add_sub_cancel_right]
    have habs : ((m : ℝ) + 1) * Real.gammaChoose α ((m : ℝ) + 1) =
        α * Real.gammaChoose (α - 1) m := by
      have h := Real.gammaChoose_add_one_add_one (a := α - 1) (b := (m : ℝ))
        (by simpa using hα_pos.ne') (by positivity)
      rw [sub_add_cancel] at h
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [h]; field_simp [hm1]
    linear_combination habs

/-- **Weighted generalized binomial summation (`tsum` form)** for `1 ≤ α`. -/
theorem tsum_mul_succ_gammaChoose {α : ℝ} (hα : 1 ≤ α) :
    (∑' k : ℕ, ((k : ℝ) + 1) * Real.gammaChoose α k) = (2 + α) * (2 : ℝ) ^ (α - 1) :=
  (hasSum_mul_succ_gammaChoose hα).tsum_eq

/-- **Ordered partial-sum evaluation of `((k : ℝ) + 1) * Real.gammaChoose α k` for `0 ≤ α`**:
converges to `(2 + α) * 2 ^ (α - 1)`, including the conditionally convergent strip `0 < α < 1`. -/
theorem tendsto_sum_range_mul_succ_gammaChoose {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, ((k : ℝ) + 1) * Real.gammaChoose α k)
      atTop (𝓝 ((2 + α) * (2 : ℝ) ^ (α - 1))) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · have hval : (2 + (0 : ℝ)) * (2 : ℝ) ^ ((0 : ℝ) - 1) = 1 := by
      rw [add_zero, zero_sub, Real.rpow_neg_one]; norm_num
    rw [hval]
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN ↦ ?_
    rw [sum_eq_single 0]
    · simp only [Nat.cast_zero, zero_add, one_mul,
        Real.gammaChoose_zero_right_of_lt (by norm_num : (-1 : ℝ) < 0)]
    · intro k _ hk0
      rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, Real.gammaChoose_natCast,
        Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk0), Nat.cast_zero, mul_zero]
    · intro h0; exact False.elim (h0 (mem_range.mpr hN))
  · have hα1 : -1 < α - 1 := by linarith
    have hsplit : ∀ N : ℕ,
        ∑ k ∈ range (N + 1), ((k : ℝ) + 1) * Real.gammaChoose α k =
          (∑ k ∈ range (N + 1), Real.gammaChoose α k) +
            α * ∑ m ∈ range N, Real.gammaChoose (α - 1) m := by
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
        have habs : ((n : ℝ) + 1) * Real.gammaChoose α ((n + 1 : ℕ) : ℝ) =
            α * Real.gammaChoose (α - 1) n := by
          have h := Real.gammaChoose_add_one_add_one (a := α - 1) (b := (n : ℝ))
            (by simpa using hα_pos.ne') (by positivity)
          rw [sub_add_cancel, ← Nat.cast_succ] at h
          have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [h, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
          field_simp [hn1]
        rw [sum_range_succ _ (n + 1), ih, sum_range_succ (fun k ↦ Real.gammaChoose α ↑k) (n + 1),
          sum_range_succ (fun m ↦ Real.gammaChoose (α - 1) ↑m) n]
        push_cast at habs
        rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
        linear_combination habs
    have hshift : Tendsto (fun N : ℕ ↦ ∑ k ∈ range (N + 1), ((k : ℝ) + 1) * Real.gammaChoose α k)
        atTop (𝓝 ((2 + α) * (2 : ℝ) ^ (α - 1))) := by
      have hlim := ((tendsto_sum_range_gammaChoose (by linarith : -1 < α)).comp
        (tendsto_add_atTop_nat 1)).add
        ((tendsto_sum_range_gammaChoose hα1).const_mul α)
      have hval : (2 : ℝ) ^ α + α * (2 : ℝ) ^ (α - 1) = (2 + α) * (2 : ℝ) ^ (α - 1) := by
        rw [show (2 : ℝ) ^ α = (2 : ℝ) ^ ((α - 1) + 1) by congr 1; ring,
          Real.rpow_add two_pos, Real.rpow_one]
        ring
      rw [hval] at hlim
      exact hlim.congr fun N ↦ by dsimp only [Function.comp_apply]; exact (hsplit N).symm
    exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-! ### 2. Kummer's `${}_2F_1(a, b; 1 + a - b; -1)` Summation -/

/-- Absolute summability of Kummer's `${}_2F_1(a, b; 1 + a - b; -1)` series on the sharp
unconditional convergence half-plane `b < 1 / 2` away from lower-parameter poles. -/
theorem summable_abs_kummer_neg_one {a b : ℝ} (hb : b < 1 / 2)
    (hc : ∀ k : ℕ, 1 + a - b + k ≠ 0) :
    Summable (fun k : ℕ ↦
      |(-1 : ℝ) ^ k * ordinaryHypergeometricCoefficient a b (1 + a - b) k|) := by
  have h1 : ∀ k : ℕ, (1 : ℝ) + k ≠ 0 := fun k ↦ by positivity
  refine (summable_abs_pochhammer_two_div_two (α₁ := a) (α₂ := b) h1 hc
    (by linarith)).congr fun k ↦ ?_
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, abs_inv, abs_div]
  field_simp [hk_ne]

private lemma tsum_kummer_step_a_two {a b : ℝ} (hb : b < 0) (hc : ∀ k : ℕ, 1 + a - b + k ≠ 0) :
    ((1 + a - b) / 2) * ((2 + a - b) / 2) *
        (∑' k : ℕ, (-1 : ℝ) ^ k * ordinaryHypergeometricCoefficient a b (1 + a - b) k) =
      ((1 + a) / 2) * (1 + a / 2 - b) *
        (∑' k : ℕ,
          (-1 : ℝ) ^ k * ordinaryHypergeometricCoefficient (a + 2) b (1 + (a + 2) - b) k) := by
  have hc2 : ∀ k : ℕ, 1 + (a + 2) - b + k ≠ 0 := fun k ↦ by
    simpa [show 1 + (a + 2) - b + (k : ℝ) = 1 + a - b + ((k + 2 : ℕ) : ℝ) by push_cast; ring]
      using hc (k + 2)
  have hs0 := (summable_abs_kummer_neg_one (by linarith : b < 1 / 2) hc).of_abs
  have hs2 := (summable_abs_kummer_neg_one (a := a + 2) (by linarith : b < 1 / 2) hc2).of_abs
  let W : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | m + 1 =>
        (1 - b) * (1 + a - b) * (2 + a - b) * (-1 : ℝ) ^ m *
          (ascPochhammer ℝ m).eval (a + 1) * (ascPochhammer ℝ (m + 1)).eval b /
          ((m ! : ℝ) * (ascPochhammer ℝ (m + 2)).eval (1 + a - b))
  have hc0 : 1 + a - b ≠ 0 := by simpa using hc 0
  have hc1 : 2 + a - b ≠ 0 := by
    simpa [show 1 + a - b + (1 : ℝ) = 2 + a - b by ring] using hc 1
  have hpoch2 : (ascPochhammer ℝ 2).eval (1 + a - b) = (1 + a - b) * (2 + a - b) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]; ring
  have htele : ∀ k : ℕ, W (k + 1) - W k =
      (1 + a) * (2 + a - 2 * b) *
          ((-1 : ℝ) ^ k * ordinaryHypergeometricCoefficient (a + 2) b (1 + (a + 2) - b) k) -
        (1 + a - b) * (2 + a - b) *
          ((-1 : ℝ) ^ k * ordinaryHypergeometricCoefficient a b (1 + a - b) k) := fun k ↦ by
    cases k with
    | zero =>
      dsimp only [W]
      simp only [ordinaryHypergeometricCoefficient, pow_zero, one_mul, ascPochhammer_zero,
        eval_one, Nat.factorial_zero, Nat.cast_one, inv_one, sub_zero, zero_add, hpoch2]
      rw [show (ascPochhammer ℝ 1).eval b = b by simp]
      field_simp [hc0, hc1]
      ring
    | succ m =>
      have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hpoch_c3 : (ascPochhammer ℝ m).eval (3 + a - b) ≠ 0 :=
        ascPochhammer_eval_ne_zero (fun j ↦ by
          simpa [show 3 + a - b + (j : ℝ) = 1 + a - b + ((j + 2 : ℕ) : ℝ) by push_cast; ring]
            using hc (j + 2)) m
      have h2m : 2 + a - b + (m : ℝ) ≠ 0 := by
        simpa [show 2 + a - b + (m : ℝ) = 1 + a - b + ((m + 1 : ℕ) : ℝ) by push_cast; ring]
          using hc (m + 1)
      have h3m : 3 + a - b + (m : ℝ) ≠ 0 := by
        simpa [show 3 + a - b + (m : ℝ) = 1 + a - b + ((m + 2 : ℕ) : ℝ) by push_cast; ring]
          using hc (m + 2)
      have hc_m2 : (ascPochhammer ℝ (m + 2)).eval (1 + a - b) =
          (1 + a - b) * (2 + a - b) * (ascPochhammer ℝ m).eval (3 + a - b) := by
        rw [show m + 2 = 2 + m by omega, Hypergeometric.ascPochhammer_eval_add 2 m (1 + a - b),
          hpoch2, show 1 + a - b + ((2 : ℕ) : ℝ) = 3 + a - b by push_cast; ring]
      have hc_m1 : (ascPochhammer ℝ (m + 1)).eval (1 + a - b) =
          (1 + a - b) * (2 + a - b) * (ascPochhammer ℝ m).eval (3 + a - b) /
            (2 + a - b + (m : ℝ)) := by
        rw [eq_div_iff h2m]
        have hstep := ascPochhammer_succ_eval (m + 1) (1 + a - b)
        rw [hc_m2, Nat.cast_succ] at hstep
        linear_combination -hstep
      have hc_m3 : (ascPochhammer ℝ (m + 3)).eval (1 + a - b) =
          (1 + a - b) * (2 + a - b) * (ascPochhammer ℝ m).eval (3 + a - b) *
            (3 + a - b + (m : ℝ)) := by
        rw [show m + 3 = (m + 2) + 1 by omega, ascPochhammer_succ_eval, hc_m2]
        push_cast; ring
      have hc_shift : (ascPochhammer ℝ (m + 1)).eval (1 + (a + 2) - b) =
          (ascPochhammer ℝ m).eval (3 + a - b) * (3 + a - b + (m : ℝ)) := by
        rw [show 1 + (a + 2) - b = 3 + a - b by ring, ascPochhammer_succ_eval]
      have ha_prod : (1 + a) * (ascPochhammer ℝ (m + 1)).eval (a + 2) =
          (a + 1 + (m : ℝ)) * (a + 2 + (m : ℝ)) * (ascPochhammer ℝ m).eval (a + 1) := by
        have h := Hypergeometric.ascPochhammer_eval_succ_left (m + 1) (a + 1)
        rw [show (a + 1) + 1 = a + 2 by ring,
          ascPochhammer_succ_eval (m + 1) (a + 1), ascPochhammer_succ_eval m (a + 1)] at h
        push_cast at h
        linear_combination -h
      change W (m + 2) - W (m + 1) = _
      dsimp only [W, ordinaryHypergeometricCoefficient]
      have hterm_a2 :
          (1 + a) * (2 + a - 2 * b) *
              ((-1 : ℝ) ^ (m + 1) *
                ((((m + 1)! : ℝ)⁻¹ * (ascPochhammer ℝ (m + 1)).eval (a + 2) *
                  (ascPochhammer ℝ (m + 1)).eval b *
                  ((ascPochhammer ℝ (m + 1)).eval (1 + (a + 2) - b))⁻¹))) =
            (2 + a - 2 * b) * (-1 : ℝ) ^ (m + 1) * (((m + 1)! : ℝ)⁻¹ *
              ((1 + a) * (ascPochhammer ℝ (m + 1)).eval (a + 2)) *
              (ascPochhammer ℝ (m + 1)).eval b *
              ((ascPochhammer ℝ (m + 1)).eval (1 + (a + 2) - b))⁻¹) := by ring
      rw [hterm_a2, ha_prod, hc_shift, hc_m3, hc_m2, hc_m1,
        ascPochhammer_succ_eval m (a + 1), ascPochhammer_succ_eval (m + 1) b,
        Hypergeometric.ascPochhammer_eval_succ_left m a, Nat.factorial_succ m,
        pow_succ (-1 : ℝ) m]
      push_cast
      field_simp [hc0, hc1, hm_fac, hm1_ne, hpoch_c3, h2m, h3m]
      ring
  have hW_lim : Tendsto W atTop (𝓝 0) := by
    suffices hs : Tendsto (fun m : ℕ ↦ W (m + 1)) atTop (𝓝 0) from
      (tendsto_add_atTop_iff_nat 1).mp hs
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : ∀ k : ℕ, (1 : ℝ) + k ≠ 0 := fun k ↦ by positivity
    have hc3 : ∀ k : ℕ, (3 + a - b) + k ≠ 0 := fun k ↦ by
      simpa [show 3 + a - b + (k : ℝ) = 1 + a - b + ((k + 2 : ℕ) : ℝ) by push_cast; ring]
        using hc (k + 2)
    have h0 := ((tendsto_pochhammer_two_div_two_zero (α₁ := a + 1) (α₂ := b + 1)
      h1 hc3 (by linarith)).norm).const_mul |(1 - b) * b|
    rw [norm_zero, mul_zero] at h0
    refine h0.congr fun m ↦ ?_
    have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hc_m2 : (ascPochhammer ℝ (m + 2)).eval (1 + a - b) =
        (1 + a - b) * (2 + a - b) * (ascPochhammer ℝ m).eval (3 + a - b) := by
      rw [show m + 2 = 2 + m by omega, Hypergeometric.ascPochhammer_eval_add 2 m (1 + a - b),
        hpoch2, show 1 + a - b + ((2 : ℕ) : ℝ) = 3 + a - b by push_cast; ring]
    dsimp only [W]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hc_m2,
      Hypergeometric.ascPochhammer_eval_succ_left m b, ascPochhammer_eval_one]
    have hrew :
        (1 - b) * (1 + a - b) * (2 + a - b) * (-1 : ℝ) ^ m *
          (ascPochhammer ℝ m).eval (a + 1) * (b * (ascPochhammer ℝ m).eval (b + 1)) /
          ((m ! : ℝ) * ((1 + a - b) * (2 + a - b) * (ascPochhammer ℝ m).eval (3 + a - b))) =
        (-1 : ℝ) ^ m *
          ((1 - b) * b *
            ((ascPochhammer ℝ m).eval (a + 1) * (ascPochhammer ℝ m).eval (b + 1) /
              ((m ! : ℝ) * (ascPochhammer ℝ m).eval (3 + a - b)))) := by
      field_simp [hc0, hc1, hm_fac]
    rw [hrew, abs_mul ((-1 : ℝ) ^ m), abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_mul ((1 - b) * b)]
  have hdiff_sum := (hs2.hasSum.mul_left ((1 + a) * (2 + a - 2 * b))).sub
    (hs0.hasSum.mul_left ((1 + a - b) * (2 + a - b)))
  have hsum_zero : Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, (W (k + 1) - W k)) atTop (𝓝 0) := by
    have hsub : (fun N : ℕ ↦ ∑ k ∈ range N, (W (k + 1) - W k)) = W :=
      funext fun N ↦ by rw [sum_range_sub, show W 0 = 0 from rfl, sub_zero]
    rwa [hsub]
  have hdiff := tendsto_nhds_unique (hdiff_sum.congr_fun htele).tendsto_sum_nat hsum_zero
  linear_combination -hdiff / 4

private lemma hasSum_kummer_neg_one_legendre_of_neg {a b : ℝ} (hb : b < 0)
    (hc : ∀ k : ℕ, 1 + a - b + k ≠ 0) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * ordinaryHypergeometricCoefficient a b (1 + a - b) k)
      (√π * (2 : ℝ) ^ (-a) * Real.Gamma (1 + a - b) /
        (Real.Gamma ((1 + a) / 2) * Real.Gamma (1 + a / 2 - b))) := by
  have hs := (summable_abs_kummer_neg_one (by linarith : b < 1 / 2) hc).of_abs
  suffices htsum :
      (∑' k : ℕ, (-1 : ℝ) ^ k * ordinaryHypergeometricCoefficient a b (1 + a - b) k) =
        √π * (2 : ℝ) ^ (-a) * Real.Gamma (1 + a - b) /
          (Real.Gamma ((1 + a) / 2) * Real.Gamma (1 + a / 2 - b)) from
    htsum ▸ hs.hasSum
  let K : ℝ → ℝ := fun α ↦
    ∑' k : ℕ, (-1 : ℝ) ^ k * ordinaryHypergeometricCoefficient α b (1 + α - b) k
  have hc_half1 : ∀ k : ℕ, (1 + a - b) / 2 + k ≠ 0 := fun k h ↦
    hc (2 * k) (by push_cast; linarith)
  have hc_half2 : ∀ k : ℕ, (2 + a - b) / 2 + k ≠ 0 := fun k h ↦
    hc (2 * k + 1) (by push_cast; linarith)
  have hiter : ∀ m : ℕ, K a =
      (((ascPochhammer ℝ m).eval ((1 + a) / 2) * (ascPochhammer ℝ m).eval (1 + a / 2 - b)) /
        ((ascPochhammer ℝ m).eval ((1 + a - b) / 2) *
          (ascPochhammer ℝ m).eval ((2 + a - b) / 2))) * K (a + 2 * (m : ℝ)) := by
    intro m
    induction m with
    | zero => simp [K]
    | succ m ih =>
      have hcm : ∀ k : ℕ, 1 + (a + 2 * (m : ℝ)) - b + k ≠ 0 := fun k ↦ by
        simpa [show 1 + (a + 2 * (m : ℝ)) - b + (k : ℝ) =
          1 + a - b + ((2 * m + k : ℕ) : ℝ) by push_cast; ring] using hc (2 * m + k)
      have hstep := tsum_kummer_step_a_two hb hcm
      change ((1 + (a + 2 * (m : ℝ)) - b) / 2) * ((2 + (a + 2 * (m : ℝ)) - b) / 2) *
        K (a + 2 * (m : ℝ)) =
        ((1 + (a + 2 * (m : ℝ))) / 2) * (1 + (a + 2 * (m : ℝ)) / 2 - b) *
          K (a + 2 * (m : ℝ) + 2) at hstep
      have hd1 : (1 + a - b) / 2 + (m : ℝ) ≠ 0 := hc_half1 m
      have hd2 : (2 + a - b) / 2 + (m : ℝ) ≠ 0 := hc_half2 m
      have hp1 := ascPochhammer_eval_ne_zero hc_half1 m
      have hp2 := ascPochhammer_eval_ne_zero hc_half2 m
      have hstep_div : K (a + 2 * (m : ℝ)) =
          (((1 + a) / 2 + (m : ℝ)) * (1 + a / 2 - b + (m : ℝ))) /
            (((1 + a - b) / 2 + (m : ℝ)) * ((2 + a - b) / 2 + (m : ℝ))) *
            K (a + 2 * ((m + 1 : ℕ) : ℝ)) := by
        rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hd1 hd2),
          show a + 2 * ((m + 1 : ℕ) : ℝ) = a + 2 * (m : ℝ) + 2 by push_cast; ring]
        linear_combination hstep
      rw [ih, hstep_div, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
        ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      field_simp [hd1, hd2, hp1, hp2]
  have hK_lim : Tendsto (fun m : ℕ ↦ K (a + 2 * (m : ℝ))) atTop (𝓝 ((2 : ℝ) ^ (-b))) := by
    obtain ⟨M, hM⟩ := exists_nat_gt (-a / 2)
    suffices hshift : Tendsto (fun m : ℕ ↦ K (a + 2 * ((m + M : ℕ) : ℝ))) atTop
        (𝓝 ((2 : ℝ) ^ (-b))) from
      (tendsto_add_atTop_iff_nat M).mp hshift
    have hnb_pos : 0 < -b := by linarith
    have hmaj := summable_abs_gammaChoose hnb_pos.le
    have hpole_nb : ∀ n : ℕ, -b + 1 + n ≠ 0 := fun n ↦ by positivity
    have hdom : Tendsto
        (fun m : ℕ ↦ ∑' k : ℕ,
          (-1 : ℝ) ^ k *
            ordinaryHypergeometricCoefficient (a + 2 * ((m + M : ℕ) : ℝ)) b
              (1 + (a + 2 * ((m + M : ℕ) : ℝ)) - b) k)
        atTop (𝓝 (∑' k : ℕ, Real.gammaChoose (-b) k)) := by
      refine tendsto_tsum_of_dominated_convergence hmaj (fun k ↦ ?_)
        (Eventually.of_forall fun m k ↦ ?_)
      · have hratio_one : Tendsto (fun m : ℕ ↦
            (ascPochhammer ℝ k).eval (a + 2 * ((m + M : ℕ) : ℝ)) /
              (ascPochhammer ℝ k).eval (1 + (a + 2 * ((m + M : ℕ) : ℝ)) - b))
            atTop (𝓝 1) := by
          have hprod := tendsto_prod_range_const (k := k) (c := (1 : ℝ))
            (f := fun m j ↦
              (a + 2 * ((m + M : ℕ) : ℝ) + j) / (1 + (a + 2 * ((m + M : ℕ) : ℝ)) - b + j))
            fun j _ ↦ by
              have hlin : Tendsto (fun m : ℕ ↦ a + 2 * ((m + M : ℕ) : ℝ) + j) atTop atTop :=
                tendsto_atTop_add_const_right atTop (j : ℝ)
                  (tendsto_atTop_add_const_left atTop a
                    ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M)).const_mul_atTop
                      two_pos))
              have hinv : Tendsto (fun m : ℕ ↦ (1 - b) * (a + 2 * ((m + M : ℕ) : ℝ) + j)⁻¹)
                  atTop (𝓝 0) := by
                simpa using (tendsto_inv_atTop_zero.comp hlin).const_mul (1 - b)
              have hden : Tendsto (fun m : ℕ ↦ 1 + (1 - b) * (a + 2 * ((m + M : ℕ) : ℝ) + j)⁻¹)
                  atTop (𝓝 1) := by
                simpa using hinv.const_add 1
              have h1 := hden.inv₀ one_ne_zero
              rw [inv_one] at h1
              refine h1.congr fun m ↦ ?_
              have hpos : 0 < a + 2 * ((m + M : ℕ) : ℝ) + j := by
                push_cast; linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j]
              field_simp [hpos.ne']
              ring
          rw [one_pow] at hprod
          refine hprod.congr fun m ↦ ?_
          rw [ascPochhammer_eval_eq_prod_range, ascPochhammer_eval_eq_prod_range, prod_div_distrib]
        have hmul := hratio_one.const_mul (Real.gammaChoose (-b) k)
        rw [mul_one] at hmul
        refine hmul.congr fun m ↦ ?_
        have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        rw [gammaChoose_natCast_right_eq_pochhammer hpole_nb k, neg_neg,
          ordinaryHypergeometricCoefficient]
        field_simp [hk_ne]
      · have hu_pos : 0 < a + 2 * ((m + M : ℕ) : ℝ) := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
        have huv : a + 2 * ((m + M : ℕ) : ℝ) ≤ 1 + (a + 2 * ((m + M : ℕ) : ℝ)) - b := by linarith
        have hp_pos := ascPochhammer_pos k _ hu_pos
        have hp_le := ascPochhammer_mono k hu_pos huv
        have hdiv_le : (ascPochhammer ℝ k).eval (a + 2 * ((m + M : ℕ) : ℝ)) /
            (ascPochhammer ℝ k).eval (1 + (a + 2 * ((m + M : ℕ) : ℝ)) - b) ≤ 1 :=
          (div_le_one (hp_pos.trans_le hp_le)).mpr hp_le
        have hk_pos : (0 : ℝ) < k ! := Nat.cast_pos.mpr k.factorial_pos
        rw [Real.norm_eq_abs, gammaChoose_natCast_right_eq_pochhammer hpole_nb k, neg_neg]
        have heq : |(-1 : ℝ) ^ k *
            ordinaryHypergeometricCoefficient (a + 2 * ((m + M : ℕ) : ℝ)) b
              (1 + (a + 2 * ((m + M : ℕ) : ℝ)) - b) k| =
            |(-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval b / (k ! : ℝ)| *
              ((ascPochhammer ℝ k).eval (a + 2 * ((m + M : ℕ) : ℝ)) /
                (ascPochhammer ℝ k).eval (1 + (a + 2 * ((m + M : ℕ) : ℝ)) - b)) := by
          simp only [ordinaryHypergeometricCoefficient, abs_mul, abs_div, abs_inv, abs_pow,
            abs_neg, abs_one, one_pow, one_mul, abs_of_pos hk_pos, abs_of_pos hp_pos,
            abs_of_pos (hp_pos.trans_le hp_le)]
          field_simp [hk_pos.ne']
        rw [heq]
        exact mul_le_of_le_one_right (abs_nonneg _) hdiv_le
    rwa [tsum_gammaChoose hnb_pos.le] at hdom
  have hratio := tendsto_ascPochhammer_mul_div_mul
    (α := (1 + a) / 2) (β := 1 + a / 2 - b)
    (γ := (1 + a - b) / 2) (δ := (2 + a - b) / 2) (by ring) hc_half1 hc_half2
  have hprod := hratio.mul hK_lim
  have hdup : Real.Gamma ((1 + a - b) / 2) * Real.Gamma ((2 + a - b) / 2) =
      Real.Gamma (1 + a - b) * (2 : ℝ) ^ (b - a) * √π := by
    have h := Real.Gamma_mul_Gamma_add_half ((1 + a - b) / 2)
    rw [show (1 + a - b) / 2 + 1 / 2 = (2 + a - b) / 2 by ring,
      show 2 * ((1 + a - b) / 2) = 1 + a - b by ring,
      show 1 - (1 + a - b) = b - a by ring] at h
    exact h
  have hrhs_eq :
      (Real.Gamma ((1 + a - b) / 2) * Real.Gamma ((2 + a - b) / 2) /
        (Real.Gamma ((1 + a) / 2) * Real.Gamma (1 + a / 2 - b))) * (2 : ℝ) ^ (-b) =
      √π * (2 : ℝ) ^ (-a) * Real.Gamma (1 + a - b) /
        (Real.Gamma ((1 + a) / 2) * Real.Gamma (1 + a / 2 - b)) := by
    rw [hdup, div_mul_eq_mul_div, mul_assoc (Real.Gamma (1 + a - b) * (2 : ℝ) ^ (b - a))]
    congr 1
    calc
      Real.Gamma (1 + a - b) * (2 : ℝ) ^ (b - a) * (√π * (2 : ℝ) ^ (-b))
        = √π * ((2 : ℝ) ^ (b - a) * (2 : ℝ) ^ (-b)) * Real.Gamma (1 + a - b) := by ring
      _ = √π * (2 : ℝ) ^ (-a) * Real.Gamma (1 + a - b) := by
          rw [← Real.rpow_add two_pos, show b - a + -b = -a by ring]
  rw [hrhs_eq] at hprod
  exact tendsto_nhds_unique tendsto_const_nhds (hprod.congr fun m ↦ (hiter m).symm)

/-- **Kummer's `${}_2F_1(a, b; 1 + a - b; -1)` summation (ordered partial sums, Legendre form)**:
for all `a : ℝ` and `b < 1` with `∀ k : ℕ, 1 + a - b + k ≠ 0` (including the conditionally
convergent strip `1 / 2 ≤ b < 1`), the partial sums converge to
`√π * 2 ^ (-a) * Γ(1 + a - b) / (Γ((1 + a) / 2) * Γ(1 + a / 2 - b))`. -/
theorem tendsto_sum_range_kummer_neg_one_legendre {a b : ℝ} (hb : b < 1)
    (hc : ∀ k : ℕ, 1 + a - b + k ≠ 0) :
    Tendsto
      (fun N : ℕ ↦
        ∑ k ∈ range N, (-1 : ℝ) ^ k * ordinaryHypergeometricCoefficient a b (1 + a - b) k)
      atTop
      (𝓝 (√π * (2 : ℝ) ^ (-a) * Real.Gamma (1 + a - b) /
        (Real.Gamma ((1 + a) / 2) * Real.Gamma (1 + a / 2 - b)))) := by
  have hb1 : b - 1 < 0 := by linarith
  have hc0 : 1 + a - b ≠ 0 := by simpa using hc 0
  have hc_b1 : ∀ k : ℕ, 1 + a - (b - 1) + k ≠ 0 := fun k ↦ by
    simpa [show 1 + a - (b - 1) + (k : ℝ) = 1 + a - b + ((k + 1 : ℕ) : ℝ) by push_cast; ring]
      using hc (k + 1)
  let H : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | m + 1 =>
        (-1 : ℝ) ^ (m + 1) * (ascPochhammer ℝ (m + 1)).eval a * (ascPochhammer ℝ m).eval b /
          ((m ! : ℝ) * (ascPochhammer ℝ (m + 1)).eval (1 + a - b))
  have htele : ∀ k : ℕ,
      (1 + a - b) * ((-1 : ℝ) ^ k * ordinaryHypergeometricCoefficient a b (1 + a - b) k) -
        (1 + a / 2 - b) *
          ((-1 : ℝ) ^ k * ordinaryHypergeometricCoefficient a (b - 1) (1 + a - (b - 1)) k) =
        -(1 + a - b) / 2 * (H (k + 1) - H k) := fun k ↦ by
    cases k with
    | zero =>
      dsimp only [H]
      simp only [ordinaryHypergeometricCoefficient, pow_zero, one_mul, ascPochhammer_zero,
        eval_one, Nat.factorial_zero, Nat.cast_one, inv_one, sub_zero]
      rw [show (ascPochhammer ℝ 1).eval a = a by simp,
        show (ascPochhammer ℝ 1).eval (1 + a - b) = 1 + a - b by simp]
      field_simp [hc0]
      ring
    | succ m =>
      have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hpoch_c2 : (ascPochhammer ℝ m).eval (2 + a - b) ≠ 0 :=
        ascPochhammer_eval_ne_zero (fun j ↦ by
          simpa [show 2 + a - b + (j : ℝ) = 1 + a - b + ((j + 1 : ℕ) : ℝ) by push_cast; ring]
            using hc (j + 1)) m
      have hcm1 : 2 + a - b + (m : ℝ) ≠ 0 := by
        simpa [show 2 + a - b + (m : ℝ) = 1 + a - b + ((m + 1 : ℕ) : ℝ) by push_cast; ring]
          using hc (m + 1)
      have hc_m1 : (ascPochhammer ℝ (m + 1)).eval (1 + a - b) =
          (1 + a - b) * (ascPochhammer ℝ m).eval (2 + a - b) := by
        rw [Hypergeometric.ascPochhammer_eval_succ_left, show 1 + a - b + 1 = 2 + a - b by ring]
      have hc_m2 : (ascPochhammer ℝ (m + 2)).eval (1 + a - b) =
          (1 + a - b) * (ascPochhammer ℝ m).eval (2 + a - b) * (2 + a - b + (m : ℝ)) := by
        rw [show m + 2 = (m + 1) + 1 by omega, ascPochhammer_succ_eval, hc_m1]
        push_cast; ring
      have hc_b1_m1 : (ascPochhammer ℝ (m + 1)).eval (1 + a - (b - 1)) =
          (ascPochhammer ℝ m).eval (2 + a - b) * (2 + a - b + (m : ℝ)) := by
        rw [show 1 + a - (b - 1) = 2 + a - b by ring, ascPochhammer_succ_eval]
      have hb_m1 : (ascPochhammer ℝ (m + 1)).eval (b - 1) =
          (b - 1) * (ascPochhammer ℝ m).eval b := by
        simpa [sub_add_cancel] using Hypergeometric.ascPochhammer_eval_succ_left m (b - 1)
      change _ = -(1 + a - b) / 2 * (H (m + 2) - H (m + 1))
      dsimp only [H, ordinaryHypergeometricCoefficient]
      rw [hc_m1, hc_m2, hc_b1_m1, hb_m1, ascPochhammer_succ_eval m b,
        ascPochhammer_succ_eval (m + 1) a, Nat.factorial_succ m, pow_succ (-1 : ℝ) (m + 1)]
      push_cast
      field_simp [hc0, hm_fac, hm1_ne, hpoch_c2, hcm1]
      ring
  have hH_lim : Tendsto H atTop (𝓝 0) := by
    suffices hs : Tendsto (fun m : ℕ ↦ H (m + 1)) atTop (𝓝 0) from
      (tendsto_add_atTop_iff_nat 1).mp hs
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : ∀ k : ℕ, (1 : ℝ) + k ≠ 0 := fun k ↦ by positivity
    have hc2 : ∀ k : ℕ, (2 + a - b) + k ≠ 0 := fun k ↦ by
      simpa [show 2 + a - b + (k : ℝ) = 1 + a - b + ((k + 1 : ℕ) : ℝ) by push_cast; ring]
        using hc (k + 1)
    have h0 := ((tendsto_pochhammer_two_div_two_zero (α₁ := a + 1) (α₂ := b)
      h1 hc2 (by linarith)).norm).const_mul |a / (1 + a - b)|
    rw [norm_zero, mul_zero] at h0
    refine h0.congr fun m ↦ ?_
    have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    dsimp only [H]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      Hypergeometric.ascPochhammer_eval_succ_left m a,
      Hypergeometric.ascPochhammer_eval_succ_left m (1 + a - b),
      show 1 + a - b + 1 = 2 + a - b by ring, ascPochhammer_eval_one]
    have hrew :
        (-1 : ℝ) ^ (m + 1) * (a * (ascPochhammer ℝ m).eval (a + 1)) *
          (ascPochhammer ℝ m).eval b /
          ((m ! : ℝ) * ((1 + a - b) * (ascPochhammer ℝ m).eval (2 + a - b))) =
        (-1 : ℝ) ^ (m + 1) *
          (a / (1 + a - b) *
            ((ascPochhammer ℝ m).eval (a + 1) * (ascPochhammer ℝ m).eval b /
              ((m ! : ℝ) * (ascPochhammer ℝ m).eval (2 + a - b)))) := by
      field_simp [hc0, hm_fac]
    rw [hrew, abs_mul ((-1 : ℝ) ^ (m + 1)), abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_mul (a / (1 + a - b))]
  have hb1_sum := (hasSum_kummer_neg_one_legendre_of_neg hb1 hc_b1).tendsto_sum_nat
  have hcomb := ((hb1_sum.const_mul (1 + a / 2 - b)).sub
    (hH_lim.const_mul ((1 + a - b) / 2))).const_mul (1 + a - b)⁻¹
  have hval :
      (1 + a - b)⁻¹ *
        ((1 + a / 2 - b) *
            (√π * (2 : ℝ) ^ (-a) * Real.Gamma (1 + a - (b - 1)) /
              (Real.Gamma ((1 + a) / 2) * Real.Gamma (1 + a / 2 - (b - 1)))) -
          (1 + a - b) / 2 * 0) =
      √π * (2 : ℝ) ^ (-a) * Real.Gamma (1 + a - b) /
        (Real.Gamma ((1 + a) / 2) * Real.Gamma (1 + a / 2 - b)) := by
    rw [mul_zero, sub_zero, show 1 + a - (b - 1) = (1 + a - b) + 1 by ring,
      Real.Gamma_add_one hc0, show 1 + a / 2 - (b - 1) = (1 + a / 2 - b) + 1 by ring]
    have hdiv := div_Gamma_add_one_eq (1 + a / 2 - b)
    calc
      (1 + a - b)⁻¹ *
          ((1 + a / 2 - b) *
            (√π * (2 : ℝ) ^ (-a) * ((1 + a - b) * Real.Gamma (1 + a - b)) /
              (Real.Gamma ((1 + a) / 2) * Real.Gamma ((1 + a / 2 - b) + 1))))
        = ((1 + a - b)⁻¹ * (1 + a - b)) *
            (√π * (2 : ℝ) ^ (-a) * Real.Gamma (1 + a - b) / Real.Gamma ((1 + a) / 2)) *
            ((1 + a / 2 - b) / Real.Gamma ((1 + a / 2 - b) + 1)) := by ring
      _ = √π * (2 : ℝ) ^ (-a) * Real.Gamma (1 + a - b) /
            (Real.Gamma ((1 + a) / 2) * Real.Gamma (1 + a / 2 - b)) := by
          rw [inv_mul_cancel₀ hc0, one_mul, hdiv, div_mul_div_comm, mul_one]
  rw [hval] at hcomb
  refine hcomb.congr fun N ↦ ?_
  have hsum_tele :
      (1 + a - b) *
          (∑ k ∈ range N, (-1 : ℝ) ^ k * ordinaryHypergeometricCoefficient a b (1 + a - b) k) -
        (1 + a / 2 - b) *
          (∑ k ∈ range N,
            (-1 : ℝ) ^ k * ordinaryHypergeometricCoefficient a (b - 1) (1 + a - (b - 1)) k) =
        -(1 + a - b) / 2 * H N := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, sum_congr rfl fun k _ ↦ htele k, ← mul_sum,
      sum_range_sub, show H 0 = 0 from rfl, sub_zero]
  exact (inv_mul_eq_iff_eq_mul₀ hc0).mpr (by linear_combination -hsum_tele)

private lemma kummer_legendre_eq_gamma {a b : ℝ} (ha : ∀ k : ℕ, 1 + a + k ≠ 0) :
    √π * (2 : ℝ) ^ (-a) * Real.Gamma (1 + a - b) /
        (Real.Gamma ((1 + a) / 2) * Real.Gamma (1 + a / 2 - b)) =
      Real.Gamma (1 + a - b) * Real.Gamma (1 + a / 2) /
        (Real.Gamma (1 + a) * Real.Gamma (1 + a / 2 - b)) := by
  have ha_half1 : ∀ k : ℕ, (1 + a) / 2 ≠ -(k : ℝ) := fun k hk ↦
    ha (2 * k) (by push_cast; linarith)
  have ha_ne : ∀ k : ℕ, 1 + a ≠ -(k : ℝ) := fun k hk ↦ ha k (by linear_combination hk)
  have hG1 := Real.Gamma_ne_zero ha_half1
  have hGa := Real.Gamma_ne_zero ha_ne
  have hdup : Real.Gamma ((1 + a) / 2) * Real.Gamma (1 + a / 2) =
      Real.Gamma (1 + a) * (2 : ℝ) ^ (-a) * √π := by
    have h := Real.Gamma_mul_Gamma_add_half ((1 + a) / 2)
    rw [show (1 + a) / 2 + 1 / 2 = 1 + a / 2 by ring,
      show 2 * ((1 + a) / 2) = 1 + a by ring,
      show 1 - (1 + a) = -a by ring] at h
    exact h
  by_cases hGb : Real.Gamma (1 + a / 2 - b) = 0
  · simp [hGb]
  · rw [div_eq_div_iff (mul_ne_zero hG1 hGb) (mul_ne_zero hGa hGb)]
    linear_combination -Real.Gamma (1 + a - b) * Real.Gamma (1 + a / 2 - b) * hdup

/-- **Kummer's `${}_2F_1(a, b; 1 + a - b; -1)` summation (ordered partial sums, 4-Gamma form)**:
for `b < 1`, `∀ k : ℕ, 1 + a - b + k ≠ 0`, and `∀ k : ℕ, 1 + a + k ≠ 0`, the partial sums of
`(-1)^k * d_k(a, b, 1 + a - b)` converge to
`Γ(1 + a - b) * Γ(1 + a / 2) / (Γ(1 + a) * Γ(1 + a / 2 - b))`. -/
theorem tendsto_sum_range_kummer_neg_one {a b : ℝ} (hb : b < 1)
    (hc : ∀ k : ℕ, 1 + a - b + k ≠ 0) (ha : ∀ k : ℕ, 1 + a + k ≠ 0) :
    Tendsto
      (fun N : ℕ ↦
        ∑ k ∈ range N, (-1 : ℝ) ^ k * ordinaryHypergeometricCoefficient a b (1 + a - b) k)
      atTop
      (𝓝 (Real.Gamma (1 + a - b) * Real.Gamma (1 + a / 2) /
        (Real.Gamma (1 + a) * Real.Gamma (1 + a / 2 - b)))) :=
  kummer_legendre_eq_gamma ha ▸ tendsto_sum_range_kummer_neg_one_legendre hb hc

/-- **Kummer's `${}_2F_1(a, b; 1 + a - b; -1)` summation (`HasSum` form, Legendre form)**:
for `b < 1 / 2` and `∀ k : ℕ, 1 + a - b + k ≠ 0`. -/
theorem hasSum_kummer_neg_one_legendre {a b : ℝ} (hb : b < 1 / 2)
    (hc : ∀ k : ℕ, 1 + a - b + k ≠ 0) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * ordinaryHypergeometricCoefficient a b (1 + a - b) k)
      (√π * (2 : ℝ) ^ (-a) * Real.Gamma (1 + a - b) /
        (Real.Gamma ((1 + a) / 2) * Real.Gamma (1 + a / 2 - b))) := by
  have hs := (summable_abs_kummer_neg_one hb hc).of_abs
  have heq := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
    (tendsto_sum_range_kummer_neg_one_legendre (by linarith) hc)
  exact heq ▸ hs.hasSum

/-- **Kummer's `${}_2F_1(a, b; 1 + a - b; -1)` summation (`HasSum` form)**:
when `b < 1 / 2`, `∀ k : ℕ, 1 + a - b + k ≠ 0`, and `∀ k : ℕ, 1 + a + k ≠ 0`,
`HasSum (fun k ↦ (-1)^k * d_k(a, b, 1 + a - b))`
`(Γ(1 + a - b) * Γ(1 + a / 2) / (Γ(1 + a) * Γ(1 + a / 2 - b)))`. -/
theorem hasSum_kummer_neg_one {a b : ℝ} (hb : b < 1 / 2)
    (hc : ∀ k : ℕ, 1 + a - b + k ≠ 0) (ha : ∀ k : ℕ, 1 + a + k ≠ 0) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * ordinaryHypergeometricCoefficient a b (1 + a - b) k)
      (Real.Gamma (1 + a - b) * Real.Gamma (1 + a / 2) /
        (Real.Gamma (1 + a) * Real.Gamma (1 + a / 2 - b))) :=
  kummer_legendre_eq_gamma ha ▸ hasSum_kummer_neg_one_legendre hb hc

/-- **Kummer's `${}_2F_1(a, b; 1 + a - b; -1)` summation (`tsum` form)** for `b < 1 / 2`. -/
theorem tsum_kummer_neg_one {a b : ℝ} (hb : b < 1 / 2)
    (hc : ∀ k : ℕ, 1 + a - b + k ≠ 0) (ha : ∀ k : ℕ, 1 + a + k ≠ 0) :
    (∑' k : ℕ, (-1 : ℝ) ^ k * ordinaryHypergeometricCoefficient a b (1 + a - b) k) =
      Real.Gamma (1 + a - b) * Real.Gamma (1 + a / 2) /
        (Real.Gamma (1 + a) * Real.Gamma (1 + a / 2 - b)) :=
  (hasSum_kummer_neg_one hb hc ha).tsum_eq

/-- Evaluation of `ordinaryHypergeometric a b (1 + a - b) (-1)` for `b < 1 / 2`. -/
theorem ordinaryHypergeometric_kummer_neg_one {a b : ℝ} (hb : b < 1 / 2)
    (hc : ∀ k : ℕ, 1 + a - b + k ≠ 0) (ha : ∀ k : ℕ, 1 + a + k ≠ 0) :
    ordinaryHypergeometric a b (1 + a - b) (-1 : ℝ) =
      Real.Gamma (1 + a - b) * Real.Gamma (1 + a / 2) /
        (Real.Gamma (1 + a) * Real.Gamma (1 + a / 2 - b)) := by
  rw [ordinaryHypergeometric_eq_tsum, ← tsum_kummer_neg_one hb hc ha]
  exact tsum_congr fun k ↦ by simp [mul_comm]

/-! ### 3. Concrete Witness and Boundary Sharpness -/

private lemma ascPochhammer_half_div_three_halves (k : ℕ) :
    (ascPochhammer ℝ k).eval (1 / 2 : ℝ) / (ascPochhammer ℝ k).eval (3 / 2 : ℝ) =
      1 / (2 * (k : ℝ) + 1) := by
  have hden : (ascPochhammer ℝ k).eval (3 / 2 : ℝ) ≠ 0 :=
    ascPochhammer_eval_ne_zero (fun j ↦ by positivity) k
  have hk_odd : (2 : ℝ) * k + 1 ≠ 0 := by positivity
  have hrel := ascPochhammer_eval_succ k (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hrel
  field_simp [hden, hk_odd]
  linear_combination -2 * hrel

/-- **Leibniz's series via ordered Kummer summation at `(a, b) = (1, 1 / 2)`**:
`∑ k ∈ range N, (-1)^k / (2k + 1) → π / 4` as `N → ∞`. -/
theorem tendsto_sum_range_leibniz_quarter_pi :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) atTop
      (𝓝 (Real.pi / 4)) := by
  have hk := tendsto_sum_range_kummer_neg_one (a := 1) (b := 1 / 2) (by norm_num)
    (fun j ↦ by positivity) (fun j ↦ by positivity)
  have hG32 : Real.Gamma (3 / 2 : ℝ) = √π / 2 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hrhs :
      Real.Gamma (1 + 1 - (1 / 2 : ℝ)) * Real.Gamma (1 + (1 : ℝ) / 2) /
        (Real.Gamma (1 + 1) * Real.Gamma (1 + (1 : ℝ) / 2 - 1 / 2)) =
      Real.pi / 4 := by
    rw [show (1 : ℝ) + 1 - 1 / 2 = 3 / 2 by norm_num,
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
      show (1 : ℝ) + 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
      Nat.factorial_one, Nat.cast_one, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num,
      Real.Gamma_one, hG32]
    calc
      (√π / 2) * (√π / 2) / (1 * 1) = (√π * √π) / 4 := by ring
      _ = Real.pi / 4 := by rw [Real.mul_self_sqrt Real.pi_pos.le]
  rw [hrhs] at hk
  refine hk.congr fun N ↦ sum_congr rfl fun k _ ↦ ?_
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [show (1 : ℝ) + 1 - 1 / 2 = 3 / 2 by norm_num, ordinaryHypergeometricCoefficient,
    ascPochhammer_eval_one]
  have hr := ascPochhammer_half_div_three_halves k
  calc
    (-1 : ℝ) ^ k * ((k ! : ℝ)⁻¹ * (k ! : ℝ) * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) *
        ((ascPochhammer ℝ k).eval (3 / 2 : ℝ))⁻¹)
      = (-1 : ℝ) ^ k *
          ((ascPochhammer ℝ k).eval (1 / 2 : ℝ) / (ascPochhammer ℝ k).eval (3 / 2 : ℝ)) := by
        field_simp [hk_ne]
    _ = (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) := by rw [hr]; ring

/-- **Boundary sharpness of `b < 1 / 2` in `PaperLib.Real.hasSum_kummer_neg_one`**: at
`(a, b) = (1, 1 / 2)`, the Kummer series at `z = -1` is not unconditionally summable
(`¬ Summable`). -/
theorem not_summable_kummer_neg_one_half :
    ¬ Summable (fun k : ℕ ↦
      (-1 : ℝ) ^ k * ordinaryHypergeometricCoefficient 1 (1 / 2) (3 / 2) k) := by
  intro hs
  have hs_norm := hs.norm
  have hharm : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ)⁻¹)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hs_norm
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hr := ascPochhammer_half_div_three_halves k
    have hpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hval : ‖(-1 : ℝ) ^ k * ordinaryHypergeometricCoefficient 1 (1 / 2) (3 / 2) k‖ =
        1 / (2 * (k : ℝ) + 1) := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        ordinaryHypergeometricCoefficient, ascPochhammer_eval_one, inv_mul_cancel₀ hk_ne,
        one_mul, ← div_eq_mul_inv, hr, abs_of_pos (by positivity)]
    rw [hval, Nat.cast_succ, show (1 / 2 : ℝ) * ((k : ℝ) + 1)⁻¹ = (2 * ((k : ℝ) + 1))⁻¹ by
      rw [one_div, mul_inv], one_div]
    exact inv_anti₀ hpos (by linarith : 2 * (k : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1))
  have h1 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) := by
    simpa using hharm.mul_left (2 : ℝ)
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp h1)

end PaperLib.Real

namespace PaperLib.Hypergeometric

open _root_.Hypergeometric

/-- **Kummer's `${}_2F_1(a, b; 1 + a - b; -1)` summation** in `Hypergeometric.generalized` form
for `b < 1 / 2`, `∀ k : ℕ, 1 + a - b + k ≠ 0`, and `∀ k : ℕ, 1 + a + k ≠ 0`. -/
theorem generalized_kummer_neg_one {a b : ℝ} (hb : b < 1 / 2)
    (hc : ∀ k : ℕ, 1 + a - b + k ≠ 0) (ha : ∀ k : ℕ, 1 + a + k ≠ 0) :
    generalized ![a, b] ![1 + a - b] (-1 : ℝ) =
      Real.Gamma (1 + a - b) * Real.Gamma (1 + a / 2) /
        (Real.Gamma (1 + a) * Real.Gamma (1 + a / 2 - b)) := by
  rw [generalized_two_one_eq_ordinaryHypergeometric,
    PaperLib.Real.ordinaryHypergeometric_kummer_neg_one hb hc ha]

end PaperLib.Hypergeometric

end
