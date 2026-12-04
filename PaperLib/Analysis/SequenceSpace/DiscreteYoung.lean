/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Discrete Young Convolution Inequality and Dyadically Weighted Equivalence

This module develops discrete convolution on $\mathbb{Z}$-indexed sequences (`discreteConvENNReal`,
`finConvENNReal`, `discreteConvReal`, `finConvReal`), counting-measure $\ell^p$ exponent
monotonicity (`eLpNorm_le_of_le_count`), the bilinear and multilinear discrete Young inequalities
in `ℝ≥0∞` and `ℝ` (`eLpNorm_discreteConvENNReal_le`, `eLpNorm_finConvENNReal_le`,
`eLpNorm_discreteConvReal_le`, `eLpNorm_finConvReal_le`, `memℓp_finConvReal`), the full
necessity-and-sufficiency characterization for dyadically weighted multilinear convolution
(`weightedYoung_iff`, `weightedYoung_le_iff`, `weightedYoungReal_iff`), and sharpness on finite
interval indicators `indicatorRange` (`discrete_young_sharp_test`).

## Main declarations

* **Discrete convolution and dyadic weights**:
  `SequenceSpace.deltaENNReal`, `SequenceSpace.discreteConvENNReal`,
  `SequenceSpace.discreteConvENNReal_comm`, `SequenceSpace.discreteConvENNReal_assoc`,
  `SequenceSpace.dyadicWeight`, `SequenceSpace.dyadicWeight_mul_discreteConvENNReal`,
  `SequenceSpace.finConvENNReal`, `SequenceSpace.finConvENNReal_two`,
  `SequenceSpace.dyadicWeight_mul_finConvENNReal`, `SequenceSpace.deltaReal`,
  `SequenceSpace.discreteConvReal`, `SequenceSpace.enorm_discreteConvReal_le`,
  `SequenceSpace.finConvReal`, `SequenceSpace.enorm_finConvReal_le`.
* **Bilinear and multilinear discrete Young inequalities**:
  `SequenceSpace.eLpNorm_le_of_le_count`, `SequenceSpace.eLpNorm_discreteConvENNReal_le`,
  `SequenceSpace.eLpNorm_discreteConvReal_le`, `SequenceSpace.summable_mul_sub_of_eLpNorm_lt_top`,
  `SequenceSpace.memℓp_discreteConvReal`, `SequenceSpace.eLpNorm_finConvENNReal_le`,
  `SequenceSpace.eLpNorm_finConvReal_le`, `SequenceSpace.memℓp_finConvReal`.
* **Dyadically weighted Young characterization and sharpness**:
  `SequenceSpace.eLpNorm_dyadicWeight_finConvENNReal_le`, `SequenceSpace.weightedYoung_iff`,
  `SequenceSpace.weightedYoung_le_iff`, `SequenceSpace.weightedYoungReal_iff`,
  `SequenceSpace.indicatorRange`, `SequenceSpace.eLpNorm_indicatorRange`,
  `SequenceSpace.finConvENNReal_indicatorRange_eq_choose`,
  `SequenceSpace.discrete_young_sharp_test`,
  `SequenceSpace.inv_le_sum_inv_sub_of_finConvENNReal_bound`.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace SequenceSpace

private lemma summable_of_tsum_ofReal_ne_top {f : ℤ → ℝ} (hf : ∀ m, 0 ≤ f m)
    (h : (∑' m : ℤ, ENNReal.ofReal (f m)) ≠ ∞) : Summable f :=
  (NNReal.summable_coe.mpr ((ENNReal.tsum_coe_ne_top_iff_summable
    (f := fun m ↦ (f m).toNNReal)).mp h)).congr fun m ↦ Real.coe_toNNReal (f m) (hf m)

private lemma summable_of_tsum_ofReal_nat_ne_top {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (h : (∑' k : ℕ, ENNReal.ofReal (f k)) ≠ ∞) : Summable f :=
  (NNReal.summable_coe.mpr ((ENNReal.tsum_coe_ne_top_iff_summable
    (f := fun k ↦ (f k).toNNReal)).mp h)).congr fun k ↦ Real.coe_toNNReal (f k) (hf k)

private lemma enorm_mul_real (x y : ℝ) : ‖x‖ₑ * ‖y‖ₑ = ENNReal.ofReal ‖x * y‖ := by
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _),
    ← abs_mul, Real.norm_eq_abs]

private lemma tsum_ite_mul_nat {s : ℤ} (hs : s * s = 1) (g : ℕ → ℝ) (hg : ∀ k, 0 < g k) :
    (∑' m : ℤ, if 0 ≤ s * m then ENNReal.ofReal (g (s * m).toNat) else 0) =
      ∑' k : ℕ, ENNReal.ofReal (g k) := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ s * (k.1 : ℤ)) ?_ ?_ ?_
  · intro ⟨k₁, _⟩ ⟨k₂, _⟩ h
    have hs0 : s ≠ 0 := by intro hs0; simp [hs0] at hs
    exact Subtype.ext (Int.ofNat.inj (mul_left_cancel₀ hs0 h))
  · intro m hm
    have hm0 : 0 ≤ s * m := by
      by_contra hneg
      simp only [Function.mem_support, hneg, ↓reduceIte, ne_eq, not_true_eq_false] at hm
    refine ⟨⟨(s * m).toNat, by simp [hg _]⟩, ?_⟩
    simp [Int.toNat_of_nonneg hm0, ← mul_assoc, hs]
  · intro ⟨k, _⟩
    simp [← mul_assoc, hs]

private lemma prod_ofReal_rpow_neg {ι : Type*} (s : Finset ι) {x : ℝ} (hx : 0 < x)
    (α : ι → ℝ) :
    ∏ i ∈ s, ENNReal.ofReal (x ^ (-α i)) = ENNReal.ofReal (x ^ (-∑ i ∈ s, α i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),
      show -(α i + ∑ j ∈ s, α j) = -α i + (-∑ j ∈ s, α j) by ring, Real.rpow_add hx]

/-! ### Section 1: Discrete Convolution and Dyadic Weights -/

/-- The Kronecker delta sequence on `ℤ` with values in `ℝ≥0∞`. -/
def deltaENNReal (k : ℤ) : ℝ≥0∞ := if k = 0 then 1 else 0

/-- At `0`, `deltaENNReal` evaluates to `1`. -/
@[simp] theorem deltaENNReal_zero : deltaENNReal 0 = 1 := by simp [deltaENNReal]

/-- Away from `0`, `deltaENNReal` evaluates to `0`. -/
@[simp] theorem deltaENNReal_of_ne {k : ℤ} (hk : k ≠ 0) : deltaENNReal k = 0 := by
  simp [deltaENNReal, hk]

/-- For every `p ≠ 0`, the counting-measure `ℓ^p` seminorm of `deltaENNReal` is `1`. -/
@[simp]
theorem eLpNorm_deltaENNReal {p : ℝ≥0∞} (hp : p ≠ 0) :
    eLpNorm deltaENNReal p Measure.count = 1 := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_count_top]
    refine le_antisymm (iSup_le fun m ↦ ?_) ?_
    · by_cases hm : m = 0 <;> simp [hm]
    · simpa using le_iSup (fun m ↦ ‖deltaENNReal m‖ₑ) 0
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp hp_top
    rw [eLpNorm_count_eq_tsum hp hp_top]
    have htsum : (∑' m : ℤ, ‖deltaENNReal m‖ₑ ^ p.toReal) = 1 := by
      rw [tsum_eq_single (0 : ℤ)]
      · simp
      · intro m hm; simp [hm, ENNReal.zero_rpow_of_pos hp0]
    rw [htsum, ENNReal.one_rpow]

/-- Discrete convolution `(a * b)(k) = ∑' m : ℤ, a m * b (k - m)` on `ℤ → ℝ≥0∞`. -/
noncomputable def discreteConvENNReal (a b : ℤ → ℝ≥0∞) (k : ℤ) : ℝ≥0∞ :=
  ∑' m : ℤ, a m * b (k - m)

/-- Definitional unfolding of `discreteConvENNReal`. -/
theorem discreteConvENNReal_def (a b : ℤ → ℝ≥0∞) (k : ℤ) :
    discreteConvENNReal a b k = ∑' m : ℤ, a m * b (k - m) := rfl

/-- Convolution on the left with `0` vanishes identically. -/
@[simp] theorem discreteConvENNReal_zero_left (b : ℤ → ℝ≥0∞) (k : ℤ) :
    discreteConvENNReal 0 b k = 0 := by simp [discreteConvENNReal]

/-- Convolution on the right with `0` vanishes identically. -/
@[simp] theorem discreteConvENNReal_zero_right (a : ℤ → ℝ≥0∞) (k : ℤ) :
    discreteConvENNReal a 0 k = 0 := by simp [discreteConvENNReal]

/-- `deltaENNReal` is a left identity for `discreteConvENNReal`. -/
@[simp] theorem discreteConvENNReal_delta_left (a : ℤ → ℝ≥0∞) (k : ℤ) :
    discreteConvENNReal deltaENNReal a k = a k := by
  rw [discreteConvENNReal_def, tsum_eq_single (0 : ℤ)]
  · simp
  · intro m hm; simp [hm]

/-- `deltaENNReal` is a right identity for `discreteConvENNReal`. -/
@[simp] theorem discreteConvENNReal_delta_right (a : ℤ → ℝ≥0∞) (k : ℤ) :
    discreteConvENNReal a deltaENNReal k = a k := by
  rw [discreteConvENNReal_def, tsum_eq_single k]
  · simp
  · intro m hm; simp [sub_ne_zero.mpr hm.symm]

/-- Commutativity of `discreteConvENNReal`. -/
theorem discreteConvENNReal_comm (a b : ℤ → ℝ≥0∞) (k : ℤ) :
    discreteConvENNReal a b k = discreteConvENNReal b a k := by
  rw [discreteConvENNReal_def, discreteConvENNReal_def, ← (Equiv.subLeft k).tsum_eq]
  exact tsum_congr fun m ↦ by simp [Equiv.subLeft_apply, mul_comm]

/-- Associativity of `discreteConvENNReal`. -/
theorem discreteConvENNReal_assoc (a b c : ℤ → ℝ≥0∞) (k : ℤ) :
    discreteConvENNReal (discreteConvENNReal a b) c k =
      discreteConvENNReal a (discreteConvENNReal b c) k := by
  simp only [discreteConvENNReal_def]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun n ↦ ?_
  simp only [mul_assoc]
  rw [ENNReal.tsum_mul_left, ← (Equiv.addRight n).tsum_eq]
  congr 1; refine tsum_congr fun m ↦ ?_
  change b (m + n - n) * c (k - (m + n)) = b m * c (k - n - m)
  rw [add_sub_cancel_right, add_comm m n, ← sub_sub]

/-- Pointwise monotonicity of `discreteConvENNReal`. -/
theorem discreteConvENNReal_mono {a a' b b' : ℤ → ℝ≥0∞} (ha : ∀ m, a m ≤ a' m)
    (hb : ∀ m, b m ≤ b' m) (k : ℤ) :
    discreteConvENNReal a b k ≤ discreteConvENNReal a' b' k :=
  tsum_le_tsum fun m ↦ mul_le_mul' (ha m) (hb (k - m))

/-- Scaling by nonnegative constants factors out of `discreteConvENNReal`. -/
theorem discreteConvENNReal_const_mul (c₁ c₂ : ℝ≥0∞) (a b : ℤ → ℝ≥0∞) (k : ℤ) :
    discreteConvENNReal (fun m ↦ c₁ * a m) (fun m ↦ c₂ * b m) k =
      (c₁ * c₂) * discreteConvENNReal a b k := by
  simp only [discreteConvENNReal_def, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun m ↦ by ring

/-- Dyadic exponential weight `m ↦ ENNReal.ofReal ((2 : ℝ) ^ (-θ * m))` on `ℤ`. -/
noncomputable def dyadicWeight (θ : ℝ) (m : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (-θ * (m : ℝ)))

/-- Definitional unfolding of `dyadicWeight`. -/
theorem dyadicWeight_def (θ : ℝ) (m : ℤ) :
    dyadicWeight θ m = ENNReal.ofReal ((2 : ℝ) ^ (-θ * (m : ℝ))) := rfl

/-- At `0`, `dyadicWeight θ 0 = 1`. -/
@[simp] theorem dyadicWeight_zero (θ : ℝ) : dyadicWeight θ 0 = 1 := by simp [dyadicWeight]

/-- Multiplicativity of `dyadicWeight` under integer addition. -/
theorem dyadicWeight_add (θ : ℝ) (m n : ℤ) :
    dyadicWeight θ (m + n) = dyadicWeight θ m * dyadicWeight θ n := by
  simp only [dyadicWeight, Int.cast_add, mul_add]
  rw [Real.rpow_add zero_lt_two, ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]

/-- Cancelling opposite dyadic weights at `m`. -/
@[simp] theorem dyadicWeight_mul_neg (θ : ℝ) (m : ℤ) :
    dyadicWeight θ m * dyadicWeight (-θ) m = 1 := by
  simp only [dyadicWeight, neg_neg, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
    ← Real.rpow_add zero_lt_two]
  simp

/-- Cocycle factorization `dyadicWeight θ m * dyadicWeight θ (k - m) = dyadicWeight θ k`. -/
theorem dyadicWeight_sub (θ : ℝ) (k m : ℤ) :
    dyadicWeight θ m * dyadicWeight θ (k - m) = dyadicWeight θ k := by
  rw [← dyadicWeight_add, add_sub_cancel]

/-- Translation-invariant dyadic weight factors cleanly through `discreteConvENNReal`. -/
theorem dyadicWeight_mul_discreteConvENNReal (θ : ℝ) (a b : ℤ → ℝ≥0∞) (k : ℤ) :
    dyadicWeight θ k * discreteConvENNReal a b k =
      discreteConvENNReal (fun m ↦ dyadicWeight θ m * a m)
        (fun m ↦ dyadicWeight θ m * b m) k := by
  rw [discreteConvENNReal_def, discreteConvENNReal_def, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  calc
    dyadicWeight θ k * (a m * b (k - m))
        = (dyadicWeight θ m * dyadicWeight θ (k - m)) * (a m * b (k - m)) := by
          rw [dyadicWeight_sub]
    _ = (dyadicWeight θ m * a m) * (dyadicWeight θ (k - m) * b (k - m)) := by ring

/-- Multilinear discrete convolution of `n` sequences `ℤ → ℝ≥0∞`. -/
noncomputable def finConvENNReal : {n : ℕ} → (Fin n → ℤ → ℝ≥0∞) → ℤ → ℝ≥0∞
  | 0, _ => deltaENNReal
  | _ + 1, a => discreteConvENNReal (a 0) (finConvENNReal (fun i ↦ a i.succ))

/-- Empty multilinear convolution is `deltaENNReal`. -/
@[simp] theorem finConvENNReal_zero (a : Fin 0 → ℤ → ℝ≥0∞) :
    finConvENNReal a = deltaENNReal := rfl

/-- Successor recurrence for `finConvENNReal`. -/
theorem finConvENNReal_succ {n : ℕ} (a : Fin (n + 1) → ℤ → ℝ≥0∞) :
    finConvENNReal a = discreteConvENNReal (a 0) (finConvENNReal (fun i ↦ a i.succ)) := rfl

/-- Unary convolution reduces to the single sequence `a 0`. -/
@[simp] theorem finConvENNReal_one (a : Fin 1 → ℤ → ℝ≥0∞) : finConvENNReal a = a 0 := by
  ext k; rw [finConvENNReal_succ, finConvENNReal_zero, discreteConvENNReal_delta_right]

/-- Binary convolution reduces to `discreteConvENNReal (a 0) (a 1)`. -/
theorem finConvENNReal_two (a : Fin 2 → ℤ → ℝ≥0∞) :
    finConvENNReal a = discreteConvENNReal (a 0) (a 1) := by
  rw [finConvENNReal_succ, finConvENNReal_one]; rfl

/-- Repeated convolution of `deltaENNReal` equals `deltaENNReal`. -/
@[simp] theorem finConvENNReal_delta (n : ℕ) :
    finConvENNReal (fun _ : Fin n ↦ deltaENNReal) = deltaENNReal := by
  induction n with
  | zero => rfl
  | succ n ih => ext k; rw [finConvENNReal_succ, ih, discreteConvENNReal_delta_left]

/-- Convolving `f` at coordinate `i` with `deltaENNReal` at all other coordinates yields `f`. -/
theorem finConvENNReal_single_delta {n : ℕ} (i : Fin n) (f : ℤ → ℝ≥0∞) :
    finConvENNReal (fun j ↦ if j = i then f else deltaENNReal) = f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · ext k; simp [finConvENNReal_succ, Fin.succ_ne_zero]
    · ext k
      simp only [finConvENNReal_succ, (Fin.succ_ne_zero j).symm, ↓reduceIte,
        discreteConvENNReal_delta_left]
      have hsub : (fun r : Fin n ↦ if r.succ = j.succ then f else deltaENNReal) =
          (fun r : Fin n ↦ if r = j then f else deltaENNReal) := by
        ext r m; simp [Fin.succ_inj]
      rw [hsub, ih j]

/-- Coordinatewise monotonicity of `finConvENNReal`. -/
theorem finConvENNReal_mono {n : ℕ} {a b : Fin n → ℤ → ℝ≥0∞} (hab : ∀ i m, a i m ≤ b i m)
    (k : ℤ) : finConvENNReal a k ≤ finConvENNReal b k := by
  induction n generalizing k with
  | zero => exact le_rfl
  | succ n ih =>
    rw [finConvENNReal_succ, finConvENNReal_succ]
    exact discreteConvENNReal_mono (hab 0) (fun m ↦ ih (fun i m' ↦ hab i.succ m') m) k

/-- Constant multipliers factor out of `finConvENNReal` as a finite product. -/
theorem finConvENNReal_const_mul {n : ℕ} (c : Fin n → ℝ≥0∞) (a : Fin n → ℤ → ℝ≥0∞) (k : ℤ) :
    finConvENNReal (fun i m ↦ c i * a i m) k = (∏ i, c i) * finConvENNReal a k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [finConvENNReal_succ, finConvENNReal_succ, Fin.prod_univ_succ]
    have htail : finConvENNReal (fun i : Fin n ↦ fun m' ↦ c i.succ * a i.succ m') =
        fun m ↦ (∏ i : Fin n, c i.succ) * finConvENNReal (fun i : Fin n ↦ a i.succ) m := by
      ext m; exact ih (fun i ↦ c i.succ) (fun i ↦ a i.succ) m
    rw [htail, discreteConvENNReal_const_mul]

/-- A uniform dyadic weight `dyadicWeight θ` distributes across `finConvENNReal`. -/
theorem dyadicWeight_mul_finConvENNReal (θ : ℝ) {n : ℕ} (a : Fin n → ℤ → ℝ≥0∞) (k : ℤ) :
    dyadicWeight θ k * finConvENNReal a k =
      finConvENNReal (fun i m ↦ dyadicWeight θ m * a i m) k := by
  induction n generalizing k with
  | zero =>
    rw [finConvENNReal_zero, finConvENNReal_zero]
    by_cases hk : k = 0 <;> simp [hk]
  | succ n ih =>
    rw [finConvENNReal_succ, finConvENNReal_succ, dyadicWeight_mul_discreteConvENNReal]
    congr 1; ext m; exact ih (fun i ↦ a i.succ) m

/-- The real-valued Kronecker delta sequence on `ℤ`. -/
def deltaReal (k : ℤ) : ℝ := if k = 0 then 1 else 0

/-- At `0`, `deltaReal` evaluates to `1`. -/
@[simp] theorem deltaReal_zero : deltaReal 0 = 1 := by simp [deltaReal]

/-- Away from `0`, `deltaReal` evaluates to `0`. -/
@[simp] theorem deltaReal_of_ne {k : ℤ} (hk : k ≠ 0) : deltaReal k = 0 := by
  simp [deltaReal, hk]

/-- Real-valued discrete convolution `(a * b)(k) = ∑' m : ℤ, a m * b (k - m)` on `ℤ → ℝ`. -/
noncomputable def discreteConvReal (a b : ℤ → ℝ) (k : ℤ) : ℝ := ∑' m : ℤ, a m * b (k - m)

/-- Definitional unfolding of `discreteConvReal`. -/
theorem discreteConvReal_def (a b : ℤ → ℝ) (k : ℤ) :
    discreteConvReal a b k = ∑' m : ℤ, a m * b (k - m) := rfl

/-- `deltaReal` is a left identity for `discreteConvReal`. -/
@[simp] theorem discreteConvReal_delta_left (a : ℤ → ℝ) (k : ℤ) :
    discreteConvReal deltaReal a k = a k := by
  rw [discreteConvReal_def, tsum_eq_single (0 : ℤ)]
  · simp [deltaReal]
  · intro m hm; simp [deltaReal, hm]

/-- `deltaReal` is a right identity for `discreteConvReal`. -/
@[simp] theorem discreteConvReal_delta_right (a : ℤ → ℝ) (k : ℤ) :
    discreteConvReal a deltaReal k = a k := by
  rw [discreteConvReal_def, tsum_eq_single k]
  · simp [deltaReal]
  · intro m hm; simp [deltaReal, sub_ne_zero.mpr hm.symm]

/-- Commutativity of `discreteConvReal`. -/
theorem discreteConvReal_comm (a b : ℤ → ℝ) (k : ℤ) :
    discreteConvReal a b k = discreteConvReal b a k := by
  rw [discreteConvReal_def, discreteConvReal_def, ← (Equiv.subLeft k).tsum_eq]
  exact tsum_congr fun m ↦ by simp [Equiv.subLeft_apply, mul_comm]

/-- Pointwise comparison between `‖discreteConvReal a b k‖ₑ` and `discreteConvENNReal` of
`‖·‖ₑ`, requiring no prior summability assumption. -/
theorem enorm_discreteConvReal_le (a b : ℤ → ℝ) (k : ℤ) :
    ‖discreteConvReal a b k‖ₑ ≤
      discreteConvENNReal (fun m ↦ ‖a m‖ₑ) (fun m ↦ ‖b m‖ₑ) k := by
  by_cases hfin : discreteConvENNReal (fun m ↦ ‖a m‖ₑ) (fun m ↦ ‖b m‖ₑ) k = ∞
  · rw [hfin]; exact le_top
  · have hsum_nn : Summable (fun m : ℤ ↦ ‖a m * b (k - m)‖) := by
      have hne : (∑' m : ℤ, ENNReal.ofReal ‖a m * b (k - m)‖) ≠ ∞ := by
        simpa only [discreteConvENNReal_def, ← enorm_mul_real] using hfin
      exact summable_of_tsum_ofReal_ne_top (fun _ ↦ norm_nonneg _) hne
    calc
      ‖discreteConvReal a b k‖ₑ = ENNReal.ofReal ‖∑' m : ℤ, a m * b (k - m)‖ :=
        (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (∑' m : ℤ, ‖a m * b (k - m)‖) :=
        ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hsum_nn)
      _ = ∑' m : ℤ, ENNReal.ofReal ‖a m * b (k - m)‖ :=
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum_nn
      _ = discreteConvENNReal (fun m ↦ ‖a m‖ₑ) (fun m ↦ ‖b m‖ₑ) k := by
        simp only [discreteConvENNReal_def, enorm_mul_real]

/-- For nonnegative real sequences with summable convolution series at `k`, `ENNReal.ofReal`
intertwines `discreteConvReal` and `discreteConvENNReal`. -/
theorem ofReal_discreteConvReal_eq {a b : ℤ → ℝ} (ha : ∀ m, 0 ≤ a m) (hb : ∀ m, 0 ≤ b m)
    {k : ℤ} (hsum : Summable fun m : ℤ ↦ a m * b (k - m)) :
    ENNReal.ofReal (discreteConvReal a b k) =
      discreteConvENNReal (fun m ↦ ENNReal.ofReal (a m)) (fun m ↦ ENNReal.ofReal (b m)) k := by
  rw [discreteConvReal_def, discreteConvENNReal_def,
    ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (ha m) (hb (k - m))) hsum]
  exact tsum_congr fun m ↦ ENNReal.ofReal_mul (ha m)

/-- Multilinear discrete convolution of `n` real-valued sequences `ℤ → ℝ`. -/
noncomputable def finConvReal : {n : ℕ} → (Fin n → ℤ → ℝ) → ℤ → ℝ
  | 0, _ => deltaReal
  | _ + 1, a => discreteConvReal (a 0) (finConvReal (fun i ↦ a i.succ))

/-- Empty real multilinear convolution is `deltaReal`. -/
@[simp] theorem finConvReal_zero (a : Fin 0 → ℤ → ℝ) : finConvReal a = deltaReal := rfl

/-- Successor recurrence for `finConvReal`. -/
theorem finConvReal_succ {n : ℕ} (a : Fin (n + 1) → ℤ → ℝ) :
    finConvReal a = discreteConvReal (a 0) (finConvReal (fun i ↦ a i.succ)) := rfl

/-- Unary real convolution reduces to `a 0`. -/
@[simp] theorem finConvReal_one (a : Fin 1 → ℤ → ℝ) : finConvReal a = a 0 := by
  ext k; rw [finConvReal_succ, finConvReal_zero, discreteConvReal_delta_right]

/-- Binary real convolution reduces to `discreteConvReal (a 0) (a 1)`. -/
theorem finConvReal_two (a : Fin 2 → ℤ → ℝ) :
    finConvReal a = discreteConvReal (a 0) (a 1) := by
  rw [finConvReal_succ, finConvReal_one]; rfl

private lemma finConvReal_single_delta {n : ℕ} (i : Fin n) (f : ℤ → ℝ) :
    finConvReal (fun j ↦ if j = i then f else deltaReal) = f := by
  have h0 : ∀ m : ℕ, finConvReal (fun _ : Fin m ↦ deltaReal) = deltaReal := by
    intro m; induction m with
    | zero => rfl
    | succ m ihm => ext z; rw [finConvReal_succ, ihm, discreteConvReal_delta_left]
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · ext k
      have hsub : (fun r : Fin n ↦ if r.succ = (0 : Fin (n + 1)) then f else deltaReal) =
          fun _ ↦ deltaReal := by ext r m; simp [Fin.succ_ne_zero]
      simp only [finConvReal_succ, ↓reduceIte, hsub, h0, discreteConvReal_delta_right]
    · ext k
      simp only [finConvReal_succ, (Fin.succ_ne_zero j).symm, ↓reduceIte,
        discreteConvReal_delta_left]
      have hsub : (fun r : Fin n ↦ if r.succ = j.succ then f else deltaReal) =
          (fun r : Fin n ↦ if r = j then f else deltaReal) := by
        ext r m; simp [Fin.succ_inj]
      rw [hsub, ih j]

/-- Pointwise comparison between `‖finConvReal a k‖ₑ` and `finConvENNReal` of `‖a i ·‖ₑ`. -/
theorem enorm_finConvReal_le {n : ℕ} (a : Fin n → ℤ → ℝ) (k : ℤ) :
    ‖finConvReal a k‖ₑ ≤ finConvENNReal (fun i m ↦ ‖a i m‖ₑ) k := by
  induction n generalizing k with
  | zero =>
    rw [finConvReal_zero, finConvENNReal_zero]
    by_cases hk : k = 0 <;> simp [deltaReal, hk]
  | succ n ih =>
    rw [finConvReal_succ, finConvENNReal_succ]
    exact (enorm_discreteConvReal_le _ _ k).trans
      (discreteConvENNReal_mono (fun _ ↦ le_rfl) (fun m ↦ ih (fun i ↦ a i.succ) m) k)

/-! ### Section 2: Counting-Measure `ℓ^p` Monotonicity and Bilinear Discrete Young -/

/-- On a countable type with counting measure, `eLpNorm f q₂ count ≤ eLpNorm f q₁ count`
whenever `0 < q₁ ≤ q₂ ≤ ∞` (`ℓ^{q₁} ↪ ℓ^{q₂}` embedding). -/
theorem eLpNorm_le_of_le_count {α ε : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] [TopologicalSpace ε] [ContinuousENorm ε] {q₁ q₂ : ℝ≥0∞} (hq₁ : 0 < q₁)
    (hq : q₁ ≤ q₂) (f : α → ε) :
    eLpNorm f q₂ Measure.count ≤ eLpNorm f q₁ Measure.count := by
  rcases eq_or_ne q₂ ∞ with rfl | hq₂_top
  · rw [eLpNorm_count_top]; exact iSup_le fun i ↦ eNorm_le_eLpNorm_count f i hq₁.ne'
  have hq₁_top : q₁ ≠ ∞ := ne_top_of_le_ne_top hq₂_top hq
  have hq₂_pos : 0 < q₂ := hq₁.trans_le hq
  set M := eLpNorm f q₁ Measure.count
  rcases eq_or_ne M ∞ with hM_top | hM_top
  · rw [hM_top]; exact le_top
  rcases eq_or_ne M 0 with hM_zero | hM_zero
  · have hzero : ∀ i, ‖f i‖ₑ = 0 := fun i ↦ by
      have hi := eNorm_le_eLpNorm_count f i hq₁.ne'
      change ‖f i‖ₑ ≤ M at hi; rwa [hM_zero, nonpos_iff_eq_zero] at hi
    have hq₂r : 0 < q₂.toReal := ENNReal.toReal_pos hq₂_pos.ne' hq₂_top
    rw [eLpNorm_count_eq_tsum hq₂_pos.ne' hq₂_top, one_div]
    simp [hzero, ENNReal.zero_rpow_of_pos hq₂r, ENNReal.zero_rpow_of_pos (inv_pos.mpr hq₂r)]
  have hq₁r : 0 < q₁.toReal := ENNReal.toReal_pos hq₁.ne' hq₁_top
  have hq₂r : 0 < q₂.toReal := ENNReal.toReal_pos hq₂_pos.ne' hq₂_top
  have htsum_eq : (∑' i, ‖f i‖ₑ ^ q₁.toReal) = M ^ q₁.toReal := by
    have hM : M = (∑' i, ‖f i‖ₑ ^ q₁.toReal) ^ (1 / q₁.toReal) :=
      eLpNorm_count_eq_tsum hq₁.ne' hq₁_top f
    rw [hM, ← ENNReal.rpow_mul, one_div_mul_cancel hq₁r.ne', ENNReal.rpow_one]
  have hdiv_le : (∑' i, ‖f i‖ₑ ^ q₂.toReal) / M ^ q₂.toReal ≤ 1 := by
    have hpt : ∀ i, ‖f i‖ₑ ^ q₂.toReal / M ^ q₂.toReal ≤ ‖f i‖ₑ ^ q₁.toReal / M ^ q₁.toReal :=
      fun i ↦ by
        rw [← ENNReal.div_rpow_of_nonneg _ _ hq₂r.le, ← ENNReal.div_rpow_of_nonneg _ _ hq₁r.le]
        exact ENNReal.rpow_le_rpow_of_exponent_ge
          (ENNReal.div_le_of_le_mul (by simpa using eNorm_le_eLpNorm_count f i hq₁.ne'))
          (ENNReal.toReal_mono hq₂_top hq)
    calc
      (∑' i, ‖f i‖ₑ ^ q₂.toReal) / M ^ q₂.toReal
          = ∑' i, ‖f i‖ₑ ^ q₂.toReal / M ^ q₂.toReal := by
            simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
      _ ≤ ∑' i, ‖f i‖ₑ ^ q₁.toReal / M ^ q₁.toReal := tsum_le_tsum hpt
      _ = (∑' i, ‖f i‖ₑ ^ q₁.toReal) / M ^ q₁.toReal := by
            simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
      _ = M ^ q₁.toReal / M ^ q₁.toReal := by rw [htsum_eq]
      _ ≤ 1 := ENNReal.div_le_of_le_mul (by simp)
  have hsum_le : ∑' i, ‖f i‖ₑ ^ q₂.toReal ≤ M ^ q₂.toReal := by
    rwa [ENNReal.div_le_iff (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hM_zero) hq₂r.le).ne'
      (ENNReal.rpow_ne_top_of_nonneg hq₂r.le hM_top), one_mul] at hdiv_le
  rw [eLpNorm_count_eq_tsum hq₂_pos.ne' hq₂_top]
  calc
    (∑' i, ‖f i‖ₑ ^ q₂.toReal) ^ (1 / q₂.toReal)
        ≤ (M ^ q₂.toReal) ^ (1 / q₂.toReal) := ENNReal.rpow_le_rpow hsum_le (by positivity)
    _ = M := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq₂r.ne', ENNReal.rpow_one]

private lemma eLpNorm_discreteConvENNReal_top_one (a b : ℤ → ℝ≥0∞) :
    eLpNorm (discreteConvENNReal a b) ∞ Measure.count ≤
      eLpNorm a ∞ Measure.count * eLpNorm b 1 Measure.count := by
  rw [eLpNorm_count_top, eLpNorm_count_top, eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top]
  simp only [eNorm_eq_self, ENNReal.toReal_one, ENNReal.rpow_one, one_div, inv_one]
  refine iSup_le fun k ↦ ?_
  calc
    discreteConvENNReal a b k = ∑' m : ℤ, a m * b (k - m) := rfl
    _ ≤ ∑' m : ℤ, (⨆ i, a i) * b (k - m) :=
        tsum_le_tsum fun m ↦ mul_le_mul' (le_iSup a m) le_rfl
    _ = (⨆ i, a i) * ∑' m : ℤ, b (k - m) := ENNReal.tsum_mul_left
    _ = (⨆ i, a i) * ∑' m : ℤ, b m := by congr 1; exact (Equiv.subLeft k).tsum_eq b

private lemma eq_top_and_one_of_inv_add_eq {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : p.toReal⁻¹ = 1 + q.toReal⁻¹) : q = ∞ ∧ p = 1 := by
  have hp_inv_le : p.toReal⁻¹ ≤ 1 := by
    rcases eq_or_ne p ∞ with rfl | hntop
    · simp
    · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hntop hp)
  have hq_inv_nn : 0 ≤ q.toReal⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hq_inv0 : q.toReal⁻¹ = 0 := by linarith
  have hq_top : q = ∞ :=
    (ENNReal.toReal_eq_zero_iff q).mp (inv_eq_zero.mp hq_inv0) |>.resolve_left
      (zero_lt_one.trans_le hq).ne'
  have hp_one : p = 1 :=
    (ENNReal.toReal_eq_one_iff p).mp
      (by simpa using congrArg Inv.inv (by linarith : p.toReal⁻¹ = 1))
  exact ⟨hq_top, hp_one⟩

private lemma eLpNorm_discreteConvENNReal_le_of_eq {p₁ p₂ q : ℝ≥0∞} (hp₁ : 1 ≤ p₁)
    (hp₂ : 1 ≤ p₂) (hq : 1 ≤ q) (hpow : p₁.toReal⁻¹ + p₂.toReal⁻¹ = 1 + q.toReal⁻¹)
    (a b : ℤ → ℝ≥0∞) :
    eLpNorm (discreteConvENNReal a b) q Measure.count ≤
      eLpNorm a p₁ Measure.count * eLpNorm b p₂ Measure.count := by
  have hp₁_ne0 : p₁ ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  have hp₂_ne0 : p₂ ≠ 0 := (zero_lt_one.trans_le hp₂).ne'
  have hq_ne0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  rcases eq_or_ne p₁ ∞ with rfl | hp₁_top
  · obtain ⟨rfl, rfl⟩ := eq_top_and_one_of_inv_add_eq hp₂ hq (by simpa using hpow)
    exact eLpNorm_discreteConvENNReal_top_one a b
  rcases eq_or_ne p₂ ∞ with rfl | hp₂_top
  · obtain ⟨rfl, rfl⟩ := eq_top_and_one_of_inv_add_eq hp₁ hq (by simpa using hpow)
    rw [mul_comm, show discreteConvENNReal a b = discreteConvENNReal b a from
      funext fun k ↦ discreteConvENNReal_comm a b k]
    exact eLpNorm_discreteConvENNReal_top_one b a
  have hp₁_pos : 0 < p₁.toReal := ENNReal.toReal_pos hp₁_ne0 hp₁_top
  have hp₂_pos : 0 < p₂.toReal := ENNReal.toReal_pos hp₂_ne0 hp₂_top
  have hp₁_inv_le : p₁.toReal⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp₁_top hp₁)
  have hp₂_inv_le : p₂.toReal⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp₂_top hp₂)
  rcases eq_or_ne q ∞ with rfl | hq_top
  · simp only [ENNReal.toReal_top, inv_zero, add_zero] at hpow
    have hconj : p₁.toReal.HolderConjugate p₂.toReal :=
      Real.holderConjugate_iff.mpr
        ⟨(inv_lt_one₀ hp₁_pos).mp (by linarith [inv_pos.mpr hp₂_pos]), hpow⟩
    rw [eLpNorm_count_top, eLpNorm_count_eq_tsum hp₁_ne0 hp₁_top,
      eLpNorm_count_eq_tsum hp₂_ne0 hp₂_top]
    simp only [eNorm_eq_self]
    refine iSup_le fun k ↦ ?_
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℤ) hconj
      (measurable_of_countable a).aemeasurable
      (measurable_of_countable fun m : ℤ ↦ b (k - m)).aemeasurable
    simp only [lintegral_count, Pi.mul_apply] at hhold
    have htsum_b : (∑' m : ℤ, b (k - m) ^ p₂.toReal) = ∑' m : ℤ, b m ^ p₂.toReal :=
      (Equiv.subLeft k).tsum_eq (fun m ↦ b m ^ p₂.toReal)
    rwa [htsum_b] at hhold
  have hp₂_ge : 1 ≤ p₂.toReal := by simpa using ENNReal.toReal_mono hp₂_top hp₂
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq_ne0 hq_top
  have hp₂q : p₂.toReal ≤ q.toReal :=
    (inv_le_inv₀ hq_pos hp₂_pos).mp (by linarith [hp₁_inv_le])
  set A : ℝ≥0∞ := ∑' z : ℤ, a z ^ p₁.toReal
  set G : ℝ≥0∞ := ∑' y : ℤ, b y ^ p₂.toReal
  have hschur := TauCeti.lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq
    (μ := (Measure.count : Measure ℤ)) (ν := (Measure.count : Measure ℤ))
    (k := fun x y : ℤ ↦ a (x - y)) (g := b)
    (measurable_of_countable _).aemeasurable (measurable_of_countable b).aemeasurable
    hp₂_ge hp₂q (add_comm p₂.toReal⁻¹ p₁.toReal⁻¹ ▸ hpow)
    (A := A) (Filter.Eventually.of_forall fun x ↦ by
      rw [lintegral_count]; exact ((Equiv.subLeft x).tsum_eq (fun z ↦ a z ^ p₁.toReal)).le)
    (B := A) (Filter.Eventually.of_forall fun y ↦ by
      rw [lintegral_count]; exact ((Equiv.subRight y).tsum_eq (fun z ↦ a z ^ p₁.toReal)).le)
  have hconv_pt : ∀ x : ℤ, ∫⁻ y, a (x - y) * b y ∂Measure.count = discreteConvENNReal a b x :=
    fun x ↦ by
    rw [lintegral_count, discreteConvENNReal_comm, discreteConvENNReal_def]
    exact tsum_congr fun y ↦ mul_comm _ _
  simp_rw [hconv_pt, lintegral_count] at hschur
  have hA_comb : A ^ (q.toReal * (1 - p₂.toReal⁻¹)) * A =
      A ^ (q.toReal * (1 - p₂.toReal⁻¹) + 1) := by
    conv_lhs => rhs; rw [← ENNReal.rpow_one A]
    rw [← ENNReal.rpow_add_of_nonneg _ _
      (mul_nonneg hq_pos.le (sub_nonneg.mpr hp₂_inv_le)) zero_le_one]
  rw [hA_comb] at hschur
  rw [eLpNorm_count_eq_tsum hq_ne0 hq_top, eLpNorm_count_eq_tsum hp₁_ne0 hp₁_top,
    eLpNorm_count_eq_tsum hp₂_ne0 hp₂_top]
  simp only [eNorm_eq_self]
  calc
    (∑' x : ℤ, discreteConvENNReal a b x ^ q.toReal) ^ (1 / q.toReal)
        ≤ (A ^ (q.toReal * (1 - p₂.toReal⁻¹) + 1) * G ^ (q.toReal / p₂.toReal)) ^
            (1 / q.toReal) := ENNReal.rpow_le_rpow hschur (by positivity)
    _ = A ^ ((q.toReal * (1 - p₂.toReal⁻¹) + 1) * (1 / q.toReal)) *
          G ^ ((q.toReal / p₂.toReal) * (1 / q.toReal)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
    _ = A ^ (1 / p₁.toReal) * G ^ (1 / p₂.toReal) := by
        have h1 : (q.toReal * (1 - p₂.toReal⁻¹) + 1) * (1 / q.toReal) = 1 / p₁.toReal := by
          have : p₁.toReal⁻¹ = 1 - p₂.toReal⁻¹ + q.toReal⁻¹ := by linarith
          simp only [one_div, this]; field_simp [hq_pos.ne']
        have h2 : (q.toReal / p₂.toReal) * (1 / q.toReal) = 1 / p₂.toReal := by
          field_simp [hq_pos.ne']
        rw [h1, h2]

/-- **Bilinear discrete Young inequality** on `ℤ → ℝ≥0∞`: for `1 ≤ p₁, p₂, q ≤ ∞` with
`q.toReal⁻¹ ≤ p₁.toReal⁻¹ + p₂.toReal⁻¹ - 1`,
`eLpNorm (discreteConvENNReal a b) q count ≤ eLpNorm a p₁ count * eLpNorm b p₂ count`. -/
theorem eLpNorm_discreteConvENNReal_le {p₁ p₂ q : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (hq : 1 ≤ q) (hpow : q.toReal⁻¹ ≤ p₁.toReal⁻¹ + p₂.toReal⁻¹ - 1) (a b : ℤ → ℝ≥0∞) :
    eLpNorm (discreteConvENNReal a b) q Measure.count ≤
      eLpNorm a p₁ Measure.count * eLpNorm b p₂ Measure.count := by
  have hinv_le : ∀ r : ℝ≥0∞, 1 ≤ r → r.toReal⁻¹ ≤ 1 := fun r hr ↦ by
    rcases eq_or_ne r ∞ with rfl | hntop
    · simp
    · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hntop hr)
  set s_inv : ℝ := p₁.toReal⁻¹ + p₂.toReal⁻¹ - 1
  have hs_nonneg : 0 ≤ s_inv := (inv_nonneg.mpr (@ENNReal.toReal_nonneg q)).trans hpow
  have hs_le_one : s_inv ≤ 1 := by linarith [hinv_le p₁ hp₁, hinv_le p₂ hp₂]
  set q₀ : ℝ≥0∞ := if s_inv = 0 then ∞ else ENNReal.ofReal s_inv⁻¹
  have hq₀_ge1 : 1 ≤ q₀ := by
    dsimp [q₀]; split_ifs with hs0
    · exact le_top
    · rw [ENNReal.one_le_ofReal]
      exact (one_le_inv₀ (lt_of_le_of_ne hs_nonneg (Ne.symm hs0))).mpr hs_le_one
  have hq₀_inv : q₀.toReal⁻¹ = s_inv := by
    dsimp [q₀]; split_ifs with hs0
    · simp [hs0]
    · rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (lt_of_le_of_ne hs_nonneg (Ne.symm hs0)).le),
        inv_inv]
  have hq₀_le_q : q₀ ≤ q := by
    rcases eq_or_ne q ∞ with rfl | hq_top
    · exact le_top
    · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top
      have hs_pos : 0 < s_inv := (inv_pos.mpr hq_pos).trans_le hpow
      have hq₀_eq : q₀ = ENNReal.ofReal s_inv⁻¹ := by dsimp [q₀]; rw [ite_eq_right hs_pos.ne']
      have hq₀_top : q₀ ≠ ∞ := by rw [hq₀_eq]; exact ENNReal.ofReal_ne_top
      have hq₀_pos : 0 < q₀.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq₀_ge1).ne' hq₀_top
      rw [← ENNReal.toReal_le_toReal hq₀_top hq_top, ← inv_le_inv₀ hq_pos hq₀_pos]
      simpa [hq₀_inv] using hpow
  exact (eLpNorm_le_of_le_count (zero_lt_one.trans_le hq₀_ge1) hq₀_le_q _).trans
    (eLpNorm_discreteConvENNReal_le_of_eq hp₁ hp₂ hq₀_ge1 (by linarith [hq₀_inv]) a b)

/-- **Bilinear discrete Young inequality** on `ℤ → ℝ`. -/
theorem eLpNorm_discreteConvReal_le {p₁ p₂ q : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (hq : 1 ≤ q) (hpow : q.toReal⁻¹ ≤ p₁.toReal⁻¹ + p₂.toReal⁻¹ - 1) (a b : ℤ → ℝ) :
    eLpNorm (discreteConvReal a b) q Measure.count ≤
      eLpNorm a p₁ Measure.count * eLpNorm b p₂ Measure.count := by
  have hmono := eLpNorm_mono_eNorm (μ := Measure.count) (p := q)
    (f := discreteConvReal a b) (g := discreteConvENNReal (fun m ↦ ‖a m‖ₑ) (fun m ↦ ‖b m‖ₑ))
    .of_discrete fun k ↦ by simpa only [eNorm_eq_self] using enorm_discreteConvReal_le a b k
  refine hmono.trans ?_
  have hbound := eLpNorm_discreteConvENNReal_le hp₁ hp₂ hq hpow (fun m ↦ ‖a m‖ₑ) (fun m ↦ ‖b m‖ₑ)
  rwa [eLpNorm_eNorm _ .of_discrete, eLpNorm_eNorm _ .of_discrete] at hbound

/-- When `eLpNorm a p₁ count < ∞` and `eLpNorm b p₂ count < ∞` with `1 ≤ p₁, p₂` and
`1 ≤ p₁.toReal⁻¹ + p₂.toReal⁻¹`, the convolution sum `m ↦ a m * b (k - m)` is summable at every
`k : ℤ`. -/
theorem summable_mul_sub_of_eLpNorm_lt_top {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (hpow : 1 ≤ p₁.toReal⁻¹ + p₂.toReal⁻¹) {a b : ℤ → ℝ}
    (ha : eLpNorm a p₁ Measure.count < ∞) (hb : eLpNorm b p₂ Measure.count < ∞) (k : ℤ) :
    Summable (fun m : ℤ ↦ a m * b (k - m)) := by
  have hfin : discreteConvENNReal (fun m ↦ ‖a m‖ₑ) (fun m ↦ ‖b m‖ₑ) k < ∞ := by
    have h1 := eNorm_le_eLpNorm_count
      (discreteConvENNReal (fun m ↦ ‖a m‖ₑ) (fun m ↦ ‖b m‖ₑ)) k ENNReal.top_ne_zero
    have h2 := eLpNorm_discreteConvENNReal_le hp₁ hp₂ le_top
      (by simpa using sub_nonneg.mpr hpow) (fun m ↦ ‖a m‖ₑ) (fun m ↦ ‖b m‖ₑ)
    rw [eLpNorm_eNorm _ .of_discrete, eLpNorm_eNorm _ .of_discrete] at h2
    simp only [eNorm_eq_self] at h1
    exact (h1.trans h2).trans_lt (ENNReal.mul_lt_top ha hb)
  have hne : (∑' m : ℤ, ENNReal.ofReal ‖a m * b (k - m)‖) ≠ ∞ := by
    simpa only [discreteConvENNReal_def, ← enorm_mul_real] using hfin.ne
  exact (summable_of_tsum_ofReal_ne_top (fun _ ↦ norm_nonneg _) hne).of_norm

/-- `Memℓp` formulation of the bilinear discrete Young inequality on `ℤ → ℝ`. -/
theorem memℓp_discreteConvReal {p₁ p₂ q : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hq : 1 ≤ q)
    (hpow : q.toReal⁻¹ ≤ p₁.toReal⁻¹ + p₂.toReal⁻¹ - 1) {a b : ℤ → ℝ} (ha : Memℓp a p₁)
    (hb : Memℓp b p₂) : Memℓp (discreteConvReal a b) q := by
  rw [memℓp_iff_eLpNorm_count_lt_top (zero_lt_one.trans_le hq).ne']
  rw [memℓp_iff_eLpNorm_count_lt_top (zero_lt_one.trans_le hp₁).ne'] at ha
  rw [memℓp_iff_eLpNorm_count_lt_top (zero_lt_one.trans_le hp₂).ne'] at hb
  exact (eLpNorm_discreteConvReal_le hp₁ hp₂ hq hpow a b).trans_lt (ENNReal.mul_lt_top ha hb)

/-! ### Section 3: Multilinear Discrete Young Inequality and Dyadic Weight Equivalence -/

/-- **Multilinear discrete Young inequality** on `ℤ → ℝ≥0∞`: for `1 ≤ p i, q ≤ ∞` with
`q.toReal⁻¹ ≤ (∑ i, (p i).toReal⁻¹) - ((n : ℝ) - 1)`,
`eLpNorm (finConvENNReal a) q count ≤ ∏ i, eLpNorm (a i) (p i) count`. -/
theorem eLpNorm_finConvENNReal_le {n : ℕ} {p : Fin n → ℝ≥0∞} (hp : ∀ i, 1 ≤ p i)
    {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hpow : q.toReal⁻¹ ≤ (∑ i, (p i).toReal⁻¹) - ((n : ℝ) - 1))
    (a : Fin n → ℤ → ℝ≥0∞) :
    eLpNorm (finConvENNReal a) q Measure.count ≤ ∏ i, eLpNorm (a i) (p i) Measure.count := by
  induction n generalizing q with
  | zero =>
    rw [finConvENNReal_zero, Fin.prod_univ_zero, eLpNorm_deltaENNReal (zero_lt_one.trans_le hq).ne']
  | succ n ih =>
    rw [finConvENNReal_succ, Fin.prod_univ_succ]
    set S_tail : ℝ := (∑ i : Fin n, (p i.succ).toReal⁻¹) - ((n : ℝ) - 1)
    have hinv_le : ∀ i : Fin (n + 1), (p i).toReal⁻¹ ≤ 1 := fun i ↦ by
      rcases eq_or_ne (p i) ∞ with htop | hntop
      · simp [htop]
      · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hntop (hp i))
    have hsum_tail_le : ∑ i : Fin n, (p i.succ).toReal⁻¹ ≤ (n : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ hinv_le i.succ).trans (by simp)
    have hS_le : S_tail ≤ 1 := by dsimp [S_tail]; linarith
    have hsum_succ : ∑ i : Fin (n + 1), (p i).toReal⁻¹ =
        (p 0).toReal⁻¹ + ∑ i : Fin n, (p i.succ).toReal⁻¹ :=
      Fin.sum_univ_succ (fun i ↦ (p i).toReal⁻¹)
    have hS_ge_q : q.toReal⁻¹ ≤ S_tail := by
      dsimp [S_tail]; push_cast at hpow; linarith [hsum_succ, hinv_le 0]
    have hS_nonneg : 0 ≤ S_tail := (inv_nonneg.mpr (@ENNReal.toReal_nonneg q)).trans hS_ge_q
    set r : ℝ≥0∞ := if S_tail = 0 then ∞ else ENNReal.ofReal S_tail⁻¹
    have hr_ge1 : 1 ≤ r := by
      dsimp [r]; split_ifs with hS0
      · exact le_top
      · rw [ENNReal.one_le_ofReal]
        exact (one_le_inv₀ (lt_of_le_of_ne hS_nonneg (Ne.symm hS0))).mpr hS_le
    have hr_inv : r.toReal⁻¹ = S_tail := by
      dsimp [r]; split_ifs with hS0
      · simp [hS0]
      · rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (lt_of_le_of_ne hS_nonneg (Ne.symm hS0)).le),
          inv_inv]
    have hbi : q.toReal⁻¹ ≤ (p 0).toReal⁻¹ + r.toReal⁻¹ - 1 := by
      dsimp [S_tail] at hr_inv; push_cast at hpow; linarith [hsum_succ, hr_inv]
    have hstep := eLpNorm_discreteConvENNReal_le (hp 0) hr_ge1 hq hbi (a 0)
      (finConvENNReal fun i ↦ a i.succ)
    have htail := ih (fun i ↦ hp i.succ) hr_ge1 (by rw [hr_inv]) (fun i ↦ a i.succ)
    exact hstep.trans (mul_le_mul' le_rfl htail)

/-- **Multilinear discrete Young inequality** on `ℤ → ℝ`. -/
theorem eLpNorm_finConvReal_le {n : ℕ} {p : Fin n → ℝ≥0∞} (hp : ∀ i, 1 ≤ p i)
    {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hpow : q.toReal⁻¹ ≤ (∑ i, (p i).toReal⁻¹) - ((n : ℝ) - 1))
    (a : Fin n → ℤ → ℝ) :
    eLpNorm (finConvReal a) q Measure.count ≤ ∏ i, eLpNorm (a i) (p i) Measure.count := by
  have hmono := eLpNorm_mono_eNorm (μ := Measure.count) (p := q)
    (f := finConvReal a) (g := finConvENNReal (fun i m ↦ ‖a i m‖ₑ))
    .of_discrete fun k ↦ by simpa only [eNorm_eq_self] using enorm_finConvReal_le a k
  refine hmono.trans ?_
  have hbound := eLpNorm_finConvENNReal_le hp hq hpow (fun i m ↦ ‖a i m‖ₑ)
  simpa only [eLpNorm_eNorm _ .of_discrete] using hbound

/-- `Memℓp` formulation of the multilinear discrete Young inequality on `ℤ → ℝ`. -/
theorem memℓp_finConvReal {n : ℕ} {p : Fin n → ℝ≥0∞} (hp : ∀ i, 1 ≤ p i)
    {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hpow : q.toReal⁻¹ ≤ (∑ i, (p i).toReal⁻¹) - ((n : ℝ) - 1))
    {a : Fin n → ℤ → ℝ} (ha : ∀ i, Memℓp (a i) (p i)) :
    Memℓp (finConvReal a) q := by
  rw [memℓp_iff_eLpNorm_count_lt_top (zero_lt_one.trans_le hq).ne']
  have ha' : ∀ i, eLpNorm (a i) (p i) Measure.count < ∞ := fun i ↦
    (memℓp_iff_eLpNorm_count_lt_top (zero_lt_one.trans_le (hp i)).ne').mp (ha i)
  exact (eLpNorm_finConvReal_le hp hq hpow a).trans_lt (ENNReal.prod_lt_top fun i _ ↦ ha' i)

/-- Dyadically weighted multilinear discrete Young inequality on `ℤ → ℝ≥0∞` when all inputs
carry the same dyadic weight parameter `θ`. -/
theorem eLpNorm_dyadicWeight_finConvENNReal_le (θ : ℝ) {n : ℕ} {p : Fin n → ℝ≥0∞}
    (hp : ∀ i, 1 ≤ p i) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hpow : q.toReal⁻¹ ≤ (∑ i, (p i).toReal⁻¹) - ((n : ℝ) - 1))
    (a : Fin n → ℤ → ℝ≥0∞) :
    eLpNorm (fun m ↦ dyadicWeight θ m * finConvENNReal a m) q Measure.count ≤
      ∏ i, eLpNorm (fun m ↦ dyadicWeight θ m * a i m) (p i) Measure.count := by
  have hfac : (fun m ↦ dyadicWeight θ m * finConvENNReal a m) =
      finConvENNReal (fun i m ↦ dyadicWeight θ m * a i m) := by
    ext m; exact dyadicWeight_mul_finConvENNReal θ a m
  rw [hfac]
  exact eLpNorm_finConvENNReal_le hp hq hpow (fun i m ↦ dyadicWeight θ m * a i m)

/-! ### Section 4: Sharpness Witnesses and Dyadic Weight Equivalence -/

/-- Characteristic function of `{m : ℤ | 0 ≤ m ∧ m < N}` in `ℝ≥0∞`. -/
def indicatorRange (N : ℕ) (m : ℤ) : ℝ≥0∞ :=
  if 0 ≤ m ∧ m < N then 1 else 0

/-- Definitional unfolding of `indicatorRange`. -/
theorem indicatorRange_def (N : ℕ) (m : ℤ) :
    indicatorRange N m = if 0 ≤ m ∧ m < N then 1 else 0 := rfl

/-- Exact `ℓ^p` norm of `indicatorRange N` for `0 < N` and `0 < p ≤ ∞`. -/
theorem eLpNorm_indicatorRange {N : ℕ} (hN : 0 < N) {p : ℝ≥0∞} (hp : 0 < p) :
    eLpNorm (indicatorRange N) p Measure.count = (N : ℝ≥0∞) ^ p.toReal⁻¹ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_count_top]
    simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero]
    refine le_antisymm (iSup_le fun m ↦ ?_) ?_
    · dsimp [indicatorRange]; split_ifs <;> simp
    · exact (show ‖indicatorRange N 0‖ₑ = 1 by simp [indicatorRange, hN]).ge.trans
        (le_iSup (fun m ↦ ‖indicatorRange N m‖ₑ) 0)
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    rw [eLpNorm_count_eq_tsum hp.ne' hp_top, one_div]
    have hpow : ∀ m : ℤ, ‖indicatorRange N m‖ₑ ^ p.toReal = indicatorRange N m := fun m ↦ by
      dsimp [indicatorRange]; split_ifs <;> simp [ENNReal.zero_rpow_of_pos hpr]
    simp_rw [hpow]
    have hsupp : ∀ m : ℤ, m ∉ (Finset.range N).map Nat.castEmbedding →
        indicatorRange N m = 0 := fun m hm ↦ by
      simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply, not_exists,
        not_and] at hm
      dsimp [indicatorRange]; rw [ite_eq_right]
      rintro ⟨h0, hlt⟩; exact (hm m.toNat (by omega) (Int.toNat_of_nonneg h0)).elim
    rw [tsum_eq_sum hsupp, Finset.sum_map]
    have hval : ∀ j ∈ Finset.range N, indicatorRange N (Nat.castEmbedding j) = 1 := fun j hj ↦ by
      rw [Finset.mem_range] at hj; simp [indicatorRange, hj]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma finConvENNReal_indicatorRange_neg {n N : ℕ} {z : ℤ} (hz : z < 0) :
    finConvENNReal (fun _ : Fin n ↦ indicatorRange N) z = 0 := by
  induction n generalizing z with
  | zero => simp [deltaENNReal, hz.ne]
  | succ n ih =>
    rw [finConvENNReal_succ, discreteConvENNReal_def]
    have h0 : ∀ m : ℤ, indicatorRange N m *
        finConvENNReal (fun _ : Fin n ↦ indicatorRange N) (z - m) = 0 := fun m ↦ by
      by_cases hm : 0 ≤ m
      · rw [ih (by omega), mul_zero]
      · simp [indicatorRange, hm]
    simp [h0]

private lemma sum_range_add_choose (n k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), Nat.choose (j + n) n = Nat.choose (k + n + 1) (n + 1) := by
  induction k with
  | zero => simp [Nat.choose_self]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show k + 1 + n = k + n + 1 by omega,
      Nat.choose_succ_succ (k + n + 1) n, add_comm]

/-- Exact binomial formula for the `n`-fold convolution of `indicatorRange N` on `0 ≤ k < N`. -/
theorem finConvENNReal_indicatorRange_eq_choose {n N k : ℕ} (hk : k < N) :
    finConvENNReal (fun _ : Fin (n + 1) ↦ indicatorRange N) k =
      (Nat.choose (k + n) n : ℝ≥0∞) := by
  induction n generalizing k with
  | zero => rw [finConvENNReal_one]; simp [indicatorRange, hk]
  | succ n ih =>
    rw [finConvENNReal_succ, discreteConvENNReal_def]
    have hsupp : ∀ m : ℤ, m ∉ (Finset.range (k + 1)).map Nat.castEmbedding →
        indicatorRange N m * finConvENNReal (fun _ : Fin (n + 1) ↦ indicatorRange N) (k - m) =
          0 := fun m hm ↦ by
      simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply, not_exists,
        not_and] at hm
      by_cases hm0 : 0 ≤ m
      · by_cases hmk : m ≤ k
        · exact (hm m.toNat (by omega) (Int.toNat_of_nonneg hm0)).elim
        · rw [finConvENNReal_indicatorRange_neg (by omega), mul_zero]
      · simp [indicatorRange, hm0]
    rw [tsum_eq_sum hsupp, Finset.sum_map]
    simp only [Nat.castEmbedding_apply]
    have hval : ∀ j ∈ Finset.range (k + 1),
        indicatorRange N j * finConvENNReal (fun _ : Fin (n + 1) ↦ indicatorRange N)
            ((k : ℤ) - j) =
          (Nat.choose ((k - j) + n) n : ℝ≥0∞) := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      have hkj : ((k : ℤ) - j) = ((k - j : ℕ) : ℤ) := by omega
      rw [show indicatorRange N j = 1 by simp [indicatorRange, (by omega : (j : ℤ) < N)],
        one_mul, hkj, ih (by omega)]
    rw [Finset.sum_congr rfl hval]
    have href : ∑ j ∈ Finset.range (k + 1), (Nat.choose (k - j + n) n : ℝ≥0∞) =
        ∑ j ∈ Finset.range (k + 1), (Nat.choose (j + n) n : ℝ≥0∞) := by
      simpa using Finset.sum_range_reflect (fun j ↦ (Nat.choose (j + n) n : ℝ≥0∞)) (k + 1)
    rw [href]
    exact_mod_cast sum_range_add_choose n k

private lemma nat_choose_add_ge_div_factorial (k m : ℕ) :
    (((k + 1 : ℕ) : ℝ) ^ m) / (m.factorial : ℝ) ≤ (Nat.choose (k + m) m : ℝ) := by
  have hm_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [div_le_iff₀ hm_pos]
  have hdesc : (k + 1 : ℕ) ^ m ≤ (k + m).descFactorial m := by
    clear hm_pos
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, show k + (m + 1) = (k + m) + 1 by omega, Nat.succ_descFactorial_succ]
      exact (mul_le_mul' ih (by omega)).trans_eq (mul_comm _ _)
  have hfac : (k + m).descFactorial m = Nat.choose (k + m) m * m.factorial :=
    (Nat.descFactorial_eq_factorial_mul_choose (k + m) m).trans (mul_comm _ _)
  exact_mod_cast hdesc.trans_eq hfac

/-- Sharpness lower bound for multilinear discrete Young on `indicatorRange N`: for `1 ≤ n, N` and
`1 ≤ q ≤ ∞`, `‖finConvENNReal (fun _ ↦ indicatorRange N)‖_q ≥ c_n * N ^ ((n - 1) + q⁻¹)`. -/
theorem discrete_young_sharp_test {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) {q : ℝ≥0∞}
    (hq : 1 ≤ q) :
    ENNReal.ofReal ((3 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1) / ((n - 1).factorial : ℝ)) *
        (N : ℝ≥0∞) ^ (((n : ℝ) - 1) + q.toReal⁻¹) ≤
      eLpNorm (finConvENNReal (fun _ : Fin n ↦ indicatorRange N)) q Measure.count := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, show (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) by push_cast; ring]
  set c : ℝ := (3 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ m / (m.factorial : ℝ)
  rcases eq_or_ne N 1 with rfl | hN1
  · have h0 : (1 : ℝ≥0∞) ≤
        eLpNorm (finConvENNReal (fun _ : Fin (m + 1) ↦ indicatorRange 1)) q Measure.count := by
      have hpt := eNorm_le_eLpNorm_count
        (finConvENNReal (fun _ : Fin (m + 1) ↦ indicatorRange 1)) ((0 : ℕ) : ℤ)
        (zero_lt_one.trans_le hq).ne'
      simpa only [eNorm_eq_self, finConvENNReal_indicatorRange_eq_choose zero_lt_one,
        zero_add, Nat.choose_self, Nat.cast_one] using hpt
    have hc_le : c ≤ 1 := by
      dsimp [c]
      have hfac1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
      have hpow1 : (2 : ℝ)⁻¹ ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      calc
        (3 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ m / (m.factorial : ℝ)
            ≤ (3 : ℝ)⁻¹ * 1 / 1 := div_le_div₀ (by positivity) (by gcongr) zero_lt_one hfac1
        _ ≤ 1 := by norm_num
    simpa only [Nat.cast_one, ENNReal.one_rpow, mul_one, ENNReal.ofReal_le_one] using
      (ENNReal.ofReal_le_ofReal hc_le).trans (by simpa using h0)
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set B : ℝ := ((N : ℝ) / 2) ^ m / (m.factorial : ℝ)
  have hB_nonneg : 0 ≤ B := by positivity
  have hchoose_ge : ∀ k ∈ Finset.Ico ((N + 1) / 2) N,
      ENNReal.ofReal B ≤ finConvENNReal (fun _ : Fin (m + 1) ↦ indicatorRange N) k := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk; rw [finConvENNReal_indicatorRange_eq_choose hk.2]
    have h2 : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N ≤ 2 * ((N + 1) / 2))
    have hk_ge : (N : ℝ) / 2 ≤ ((k + 1 : ℕ) : ℝ) := by
      have hk1 : (((N + 1) / 2 : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr hk.1
      push_cast; linarith
    have hreal : B ≤ (Nat.choose (k + m) m : ℝ) :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk_ge m)
        (Nat.cast_nonneg _)).trans (nat_choose_add_ge_div_factorial k m)
    simpa using ENNReal.ofReal_le_ofReal hreal
  have h_ofReal_pow : (N : ℝ≥0∞) ^ ((m : ℝ) + q.toReal⁻¹) =
      ENNReal.ofReal ((N : ℝ) ^ m * (N : ℝ) ^ q.toReal⁻¹) := by
    rw [← ENNReal.ofReal_natCast N,
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg N) (by positivity),
      Real.rpow_add hN_pos, Real.rpow_natCast]
  have hlow_mul : ENNReal.ofReal c * (N : ℝ≥0∞) ^ ((m : ℝ) + q.toReal⁻¹) =
      ENNReal.ofReal ((3 : ℝ)⁻¹ * (N : ℝ) ^ q.toReal⁻¹ * B) := by
    rw [h_ofReal_pow, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp [c, B]; rw [div_pow, inv_pow]; ring
  rw [hlow_mul]
  rcases eq_or_ne q ∞ with rfl | hq_top
  · have hmem : N - 1 ∈ Finset.Ico ((N + 1) / 2) N := by rw [Finset.mem_Ico]; omega
    have hpt := eNorm_le_eLpNorm_count
      (finConvENNReal (fun _ : Fin (m + 1) ↦ indicatorRange N)) ((N - 1 : ℕ) : ℤ)
      ENNReal.top_ne_zero
    simp only [eNorm_eq_self] at hpt
    have hcle : (3 : ℝ)⁻¹ * (N : ℝ) ^ (∞ : ℝ≥0∞).toReal⁻¹ * B ≤ B := by
      simp only [ENNReal.toReal_top, inv_zero, Real.rpow_zero, mul_one]; linarith
    exact (ENNReal.ofReal_le_ofReal hcle).trans ((hchoose_ge (N - 1) hmem).trans hpt)
  · have hq_ne0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hqr : 0 < q.toReal := ENNReal.toReal_pos hq_ne0 hq_top
    have hq_inv_le : q.toReal⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hq_top hq)
    have hsum_ge :
        ((N / 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal B ^ q.toReal ≤
          ∑' x : ℤ, finConvENNReal (fun _ : Fin (m + 1) ↦ indicatorRange N) x ^ q.toReal := by
      have hcard : (Finset.Ico ((N + 1) / 2) N).card = N / 2 := by rw [Nat.card_Ico]; omega
      have hfin : ∑ _k ∈ Finset.Ico ((N + 1) / 2) N, ENNReal.ofReal B ^ q.toReal ≤
          ∑ k ∈ Finset.Ico ((N + 1) / 2) N,
            finConvENNReal (fun _ : Fin (m + 1) ↦ indicatorRange N) k ^ q.toReal :=
        Finset.sum_le_sum fun k hk ↦ ENNReal.rpow_le_rpow (hchoose_ge k hk) hqr.le
      rw [Finset.sum_const, nsmul_eq_mul, hcard] at hfin
      refine hfin.trans ?_
      have hmap : ∑ k ∈ Finset.Ico ((N + 1) / 2) N,
            finConvENNReal (fun _ : Fin (m + 1) ↦ indicatorRange N) k ^ q.toReal =
          ∑ x ∈ (Finset.Ico ((N + 1) / 2) N).map Nat.castEmbedding,
            finConvENNReal (fun _ : Fin (m + 1) ↦ indicatorRange N) x ^ q.toReal := by
        rw [Finset.sum_map]; rfl
      rw [hmap]; exact sum_le_tsum _
    have hnorm_ge : ((N / 2 : ℕ) : ℝ≥0∞) ^ q.toReal⁻¹ * ENNReal.ofReal B ≤
        eLpNorm (finConvENNReal (fun _ : Fin (m + 1) ↦ indicatorRange N)) q Measure.count := by
      rw [eLpNorm_count_eq_tsum hq_ne0 hq_top, one_div]; simp only [eNorm_eq_self]
      calc
        ((N / 2 : ℕ) : ℝ≥0∞) ^ q.toReal⁻¹ * ENNReal.ofReal B
            = (((N / 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal B ^ q.toReal) ^ q.toReal⁻¹ := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                mul_inv_cancel₀ hqr.ne', ENNReal.rpow_one]
        _ ≤ (∑' x : ℤ, finConvENNReal (fun _ : Fin (m + 1) ↦ indicatorRange N) x ^ q.toReal) ^
              q.toReal⁻¹ := ENNReal.rpow_le_rpow hsum_ge (by positivity)
    have hN2_ge : (N : ℝ) / 3 ≤ ((N / 2 : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ 3 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 3 * (N / 2))
      linarith
    have hrpow_ge : (3 : ℝ)⁻¹ * (N : ℝ) ^ q.toReal⁻¹ ≤ ((N / 2 : ℕ) : ℝ) ^ q.toReal⁻¹ := by
      calc
        (3 : ℝ)⁻¹ * (N : ℝ) ^ q.toReal⁻¹
            ≤ (3 : ℝ) ^ (-q.toReal⁻¹) * (N : ℝ) ^ q.toReal⁻¹ := by
              gcongr; rw [← Real.rpow_neg_one]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = ((N : ℝ) / 3) ^ q.toReal⁻¹ := by
            rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), div_eq_mul_inv,
              Real.mul_rpow (by positivity) (by positivity), mul_comm]
        _ ≤ ((N / 2 : ℕ) : ℝ) ^ q.toReal⁻¹ :=
            Real.rpow_le_rpow (by positivity) hN2_ge (by positivity)
    have hreal_le : ENNReal.ofReal ((3 : ℝ)⁻¹ * (N : ℝ) ^ q.toReal⁻¹ * B) ≤
        ((N / 2 : ℕ) : ℝ≥0∞) ^ q.toReal⁻¹ * ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_natCast (N / 2),
        ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hrpow_ge hB_nonneg)
    exact hreal_le.trans hnorm_ge

/-- Extracting the discrete Young exponent inequality `q⁻¹ ≤ ∑ pᵢ⁻¹ - (n - 1)` from a uniform
`indicatorRange N` bound across all `N ≥ 1`. -/
theorem inv_le_sum_inv_sub_of_finConvENNReal_bound {n : ℕ} (hn : 1 ≤ n)
    {p : Fin n → ℝ≥0∞} (hp : ∀ i, 1 ≤ p i) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hbound : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ N : ℕ, 1 ≤ N →
      eLpNorm (finConvENNReal (fun _ : Fin n ↦ indicatorRange N)) q Measure.count ≤
        C * ∏ i : Fin n, eLpNorm (indicatorRange N) (p i) Measure.count) :
    q.toReal⁻¹ ≤ (∑ i, (p i).toReal⁻¹) - ((n : ℝ) - 1) := by
  obtain ⟨C, hC_top, hC⟩ := hbound
  set c : ℝ := (3 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1) / ((n - 1).factorial : ℝ)
  have hc_pos : 0 < c := by positivity
  by_contra! hgt
  set α : ℝ := ((n : ℝ) - 1) + q.toReal⁻¹
  set β : ℝ := ∑ i : Fin n, (p i).toReal⁻¹
  have hdiff : 0 < α - β := sub_pos.mpr (by linarith)
  have hC_real : ENNReal.ofReal C.toReal = C := ENNReal.ofReal_toReal hC_top.ne
  have hN_bound : ∀ N : ℕ, 1 ≤ N → c * (N : ℝ) ^ α ≤ C.toReal * (N : ℝ) ^ β := fun N hN ↦ by
    have htest := (discrete_young_sharp_test hn hN hq).trans (hC N hN)
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hprod : ∏ i : Fin n, eLpNorm (indicatorRange N) (p i) Measure.count = (N : ℝ≥0∞) ^ β := by
      have hterm : ∀ i : Fin n, eLpNorm (indicatorRange N) (p i) Measure.count =
          ENNReal.ofReal ((N : ℝ) ^ (-(-(p i).toReal⁻¹))) := fun i ↦ by
        rw [eLpNorm_indicatorRange hN (zero_lt_one.trans_le (hp i)), neg_neg,
          ← ENNReal.ofReal_natCast N, ENNReal.ofReal_rpow_of_nonneg hN0 (by positivity)]
      simp_rw [hterm, prod_ofReal_rpow_neg Finset.univ hN_pos, Finset.sum_neg_distrib, neg_neg,
        ← ENNReal.ofReal_rpow_of_nonneg hN0 (Finset.sum_nonneg fun _ _ ↦
          inv_nonneg.mpr ENNReal.toReal_nonneg), ENNReal.ofReal_natCast N]
      rfl
    rw [hprod] at htest
    have hα0 : 0 ≤ α := add_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hn))
      (inv_nonneg.mpr ENNReal.toReal_nonneg)
    rw [← ENNReal.ofReal_natCast N, ENNReal.ofReal_rpow_of_nonneg hN0 hα0,
      ENNReal.ofReal_rpow_of_nonneg hN0 (Finset.sum_nonneg fun _ _ ↦
        inv_nonneg.mpr ENNReal.toReal_nonneg),
      ← ENNReal.ofReal_mul hc_pos.le, ← hC_real,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at htest
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg hN0 _))).mp htest
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((C.toReal / c) ^ (α - β)⁻¹ + 1)
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < N := by
      have hnonneg : (0 : ℝ) ≤ (C.toReal / c) ^ (α - β)⁻¹ := by positivity
      linarith
    exact_mod_cast this.le
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hpow_gt : C.toReal / c < (N : ℝ) ^ (α - β) := by
    have hbase : (C.toReal / c) ^ (α - β)⁻¹ < (N : ℝ) := by linarith
    calc
      C.toReal / c = ((C.toReal / c) ^ (α - β)⁻¹) ^ (α - β) := by
        rw [← Real.rpow_mul (div_nonneg ENNReal.toReal_nonneg hc_pos.le),
          inv_mul_cancel₀ hdiff.ne', Real.rpow_one]
      _ < (N : ℝ) ^ (α - β) := Real.rpow_lt_rpow (by positivity) hbase hdiff
  have hcontr : C.toReal * (N : ℝ) ^ β < c * (N : ℝ) ^ α := by
    rw [show (N : ℝ) ^ α = (N : ℝ) ^ (α - β) * (N : ℝ) ^ β by
      rw [← Real.rpow_add hN_pos, sub_add_cancel], ← mul_assoc]
    exact mul_lt_mul_of_pos_right ((div_lt_iff₀' hc_pos).mp hpow_gt)
      (Real.rpow_pos_of_pos hN_pos β)
  exact hcontr.not_ge (hN_bound N hN1)

private lemma dyadic_weight_eq_of_bounded {n : ℕ} {p : Fin n → ℝ≥0∞} (hp : ∀ i, 1 ≤ p i)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {θ : ℝ} {θᵢ : Fin n → ℝ}
    (hsingle : ∀ (i : Fin n) (f : ℤ → ℝ≥0∞), (∀ m, f m ≠ ∞) →
      eLpNorm (fun m ↦ dyadicWeight (θᵢ i) m * f m) (p i) Measure.count < ∞ →
      eLpNorm (fun m ↦ dyadicWeight θ m * f m) q Measure.count < ∞) :
    ∀ i, θᵢ i = θ := by
  intro i; by_contra hne
  set δ : ℝ := |θᵢ i - θ| / 2
  have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) two_pos
  set s : ℤ := if θᵢ i < θ then -1 else 1
  have hs2 : s * s = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_abs : (θᵢ i - θ) * (s : ℝ) = 2 * δ := by
    dsimp [s, δ]; rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_left hlt, abs_of_neg (sub_neg.mpr hlt)]; push_cast; ring
    · rw [ite_eq_right hgt.not_gt, abs_of_pos (sub_pos.mpr hgt)]; push_cast; ring
  let f : ℤ → ℝ≥0∞ := fun m ↦
    if 0 ≤ s * m then ENNReal.ofReal ((2 : ℝ) ^ (θ * m + δ * (s * m))) else 0
  have hf_ne_top : ∀ m, f m ≠ ∞ := fun m ↦ by
    dsimp [f]; split_ifs <;> simp [ENNReal.ofReal_ne_top]
  have hf_in : eLpNorm (fun m ↦ dyadicWeight (θᵢ i) m * f m) (p i) Measure.count < ∞ := by
    have hrew : (fun m ↦ dyadicWeight (θᵢ i) m * f m) =
        fun m ↦ if 0 ≤ s * m then ENNReal.ofReal ((2 : ℝ) ^ (-δ * (s * m).toNat)) else 0 := by
      ext m; dsimp [f, dyadicWeight]; split_ifs with hm
      · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), ← Real.rpow_add zero_lt_two]
        congr 2
        have htoNat : ((s * m).toNat : ℝ) = ((s * m : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hm
        have hs2r : (s : ℝ) * (s : ℝ) = 1 := by exact_mod_cast hs2
        have hmul : (θᵢ i - θ) * (m : ℝ) = 2 * δ * (s * m : ℝ) := by
          calc
            (θᵢ i - θ) * (m : ℝ) = (θᵢ i - θ) * (s : ℝ) * ((s : ℝ) * m) := by
              rw [mul_assoc, ← mul_assoc (s : ℝ), hs2r, one_mul]
            _ = 2 * δ * (s * m : ℝ) := by rw [hs_abs]
        rw [htoNat]; push_cast; linarith
      · simp
    rw [hrew]
    refine (eLpNorm_le_of_le_count one_pos (hp i) _).trans_lt ?_
    rw [eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top]
    simp only [eNorm_eq_self, ENNReal.toReal_one, ENNReal.rpow_one, one_div, inv_one]
    have hgeom : Summable (fun k : ℕ ↦ (2 : ℝ) ^ (-δ * (k : ℝ))) := by
      have hnorm : ‖(2 : ℝ) ^ (-δ)‖ < 1 := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
        exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
      simpa [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two] using
        summable_geometric_of_norm_lt_one hnorm
    rw [tsum_ite_mul_nat hs2 (fun k ↦ (2 : ℝ) ^ (-δ * (k : ℝ)))
      (fun _ ↦ Real.rpow_pos_of_pos zero_lt_two _),
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg zero_le_two _) hgeom]
    exact ENNReal.ofReal_lt_top
  have hout := hsingle i f hf_ne_top hf_in
  have hblow : eLpNorm (fun m ↦ dyadicWeight θ m * f m) ∞ Measure.count = ∞ := by
    rw [eLpNorm_count_top, iSup_eq_top]
    intro M hM; rcases eq_or_ne M ∞ with rfl | hM_top
    · exact False.elim (lt_irrefl _ hM)
    obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt
      (Real.one_lt_rpow one_lt_two hδ)).eventually_gt_atTop M.toReal |>.exists
    refine ⟨s * (k : ℤ), ?_⟩
    have hsm : 0 ≤ s * (s * (k : ℤ)) := by
      rw [← mul_assoc, hs2, one_mul]; exact Int.natCast_nonneg k
    have hterm : ‖dyadicWeight θ (s * (k : ℤ)) * f (s * (k : ℤ))‖ₑ =
        ENNReal.ofReal (((2 : ℝ) ^ δ) ^ k) := by
      dsimp [dyadicWeight, f]
      simp only [hsm, ↓reduceIte,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), ← Real.rpow_add zero_lt_two]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      congr 1; push_cast
      have hs2r : (s : ℝ) * (s : ℝ) = 1 := by exact_mod_cast hs2
      calc
        -θ * ((s : ℝ) * k) + (θ * ((s : ℝ) * k) + δ * ((s : ℝ) * ((s : ℝ) * k)))
            = δ * ((s : ℝ) * (s : ℝ) * k) := by ring
        _ = δ * k := by rw [hs2r, one_mul]
    rw [hterm, ← ENNReal.ofReal_toReal hM_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos (Real.rpow_pos_of_pos zero_lt_two _) _)).mpr hk
  exact (hblow ▸ eLpNorm_le_of_le_count (zero_lt_one.trans_le hq) le_top _).not_gt hout

private lemma inv_le_sum_inv_sub_of_mem_map {n : ℕ} {p : Fin n → ℝ≥0∞} (hp : ∀ i, 1 ≤ p i)
    {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hmap : ∀ a : Fin n → ℤ → ℝ≥0∞, (∀ i z, a i z ≠ ∞) → (∀ i z, z < 0 → a i z = 0) →
      (∀ i, eLpNorm (a i) (p i) Measure.count < ∞) →
      eLpNorm (finConvENNReal a) q Measure.count < ∞) :
    q.toReal⁻¹ ≤ (∑ i, (p i).toReal⁻¹) - ((n : ℝ) - 1) := by
  by_contra! hgt
  have hn1 : 1 ≤ n := by
    by_contra h0; have hn0 : n = 0 := by omega
    subst hn0
    have hq_inv : q.toReal⁻¹ ≤ 1 := by
      rcases eq_or_ne q ∞ with rfl | hntop
      · simp
      · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hntop hq)
    simp at hgt; linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  set S : ℝ := (∑ i : Fin (m + 1), (p i).toReal⁻¹) - (((m + 1 : ℕ) : ℝ) - 1)
  set Δ : ℝ := q.toReal⁻¹ - S
  have hΔ : 0 < Δ := sub_pos.mpr hgt
  set δ : ℝ := Δ / (2 * ((m + 1 : ℕ) : ℝ))
  have hδ : 0 < δ := by positivity
  set α : Fin (m + 1) → ℝ := fun i ↦ (p i).toReal⁻¹ + δ
  have hα_pos : ∀ i, 0 < α i := fun i ↦
    add_pos_of_nonneg_of_pos (inv_nonneg.mpr ENNReal.toReal_nonneg) hδ
  let a : Fin (m + 1) → ℤ → ℝ≥0∞ := fun i z ↦
    if 0 ≤ z then ENNReal.ofReal (((z.toNat + 1 : ℕ) : ℝ) ^ (-α i)) else 0
  have ha_fin : ∀ i z, a i z ≠ ∞ := fun i z ↦ by
    dsimp [a]; split_ifs <;> simp [ENNReal.ofReal_ne_top]
  have ha_neg : ∀ i z, z < 0 → a i z = 0 := fun i z hz ↦ by dsimp [a]; simp [hz.not_ge]
  have ha_in : ∀ i, eLpNorm (a i) (p i) Measure.count < ∞ := fun i ↦ by
    rcases eq_or_ne (p i) ∞ with htop | hntop
    · rw [htop, eLpNorm_count_top]
      refine (iSup_le fun z ↦ ?_).trans_lt ENNReal.one_lt_top
      dsimp [a]; split_ifs with hz
      · simp only [ENNReal.ofReal_le_one]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_cast; omega) (by linarith [hα_pos i])
      · simp
    · have hp_ne0 : p i ≠ 0 := (zero_lt_one.trans_le (hp i)).ne'
      have hpr : 0 < (p i).toReal := ENNReal.toReal_pos hp_ne0 hntop
      rw [eLpNorm_count_eq_tsum hp_ne0 hntop,
        ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hpr), lt_top_iff_ne_top]
      have hrew : (fun z : ℤ ↦ ‖a i z‖ₑ ^ (p i).toReal) = fun z : ℤ ↦
          if 0 ≤ 1 * z then ENNReal.ofReal (((1 * z).toNat + 1 : ℕ) ^ (-(α i * (p i).toReal)))
          else 0 := by
        ext z; dsimp [a]; rw [one_mul]; split_ifs
        · rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hpr.le,
            ← Real.rpow_mul (Nat.cast_nonneg _), neg_mul]
        · simp [ENNReal.zero_rpow_of_pos hpr]
      rw [hrew, tsum_ite_mul_nat (one_mul 1)
        (fun k ↦ ((k + 1 : ℕ) : ℝ) ^ (-(α i * (p i).toReal)))
        (fun k ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) _)]
      have hlt_neg1 : -(α i * (p i).toReal) < -1 := by
        have : α i * (p i).toReal = 1 + δ * (p i).toReal := by
          dsimp [α]; rw [add_mul, inv_mul_cancel₀ hpr.ne']
        linarith [mul_pos hδ hpr]
      have hsum_real : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(α i * (p i).toReal))) :=
        (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hlt_neg1)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
        hsum_real]
      exact ENNReal.ofReal_ne_top
  have hout := hmap a ha_fin ha_neg ha_in
  set β : ℝ := (∑ i, α i) - (m : ℝ)
  have hβ_lt : β < q.toReal⁻¹ := by
    have hsum_α : ∑ i : Fin (m + 1), α i =
        (∑ i, (p i).toReal⁻¹) + ((m + 1 : ℕ) : ℝ) * δ := by
      simp [α, Finset.sum_add_distrib]
    have hmul_δ : ((m + 1 : ℕ) : ℝ) * δ = Δ / 2 := by
      dsimp [δ]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      field_simp
    have hm_cast : (m : ℝ) = (((m + 1 : ℕ) : ℝ) - 1) := by push_cast; ring
    dsimp [β, S, Δ] at *; linarith [hsum_α, hmul_δ, hm_cast]
  have hlower : ∀ k : ℕ,
      ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ (-β) / (m.factorial : ℝ)) ≤
        finConvENNReal a k := fun k ↦ by
    have hpt : ∀ i z,
        ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ (-α i)) * indicatorRange (k + 1) z ≤ a i z := by
      intro i z; dsimp [indicatorRange, a]
      split_ifs with hz1 hz2
      · rw [mul_one]; refine ENNReal.ofReal_le_ofReal ?_
        have hzk : ((z.toNat + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hzk (by linarith [hα_pos i])
      · exact False.elim (hz2 hz1.1)
      · simp
      · simp
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hmono := finConvENNReal_mono hpt (k : ℤ)
    rw [finConvENNReal_const_mul, finConvENNReal_indicatorRange_eq_choose (Nat.lt_succ_self k),
      prod_ofReal_rpow_neg Finset.univ hk_pos] at hmono
    refine le_trans ?_ hmono
    rw [← ENNReal.ofReal_natCast (Nat.choose (k + m) m),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow_split : ((k + 1 : ℕ) : ℝ) ^ (-β) =
        ((k + 1 : ℕ) : ℝ) ^ (-∑ i, α i) * ((k + 1 : ℕ) : ℝ) ^ (m : ℝ) := by
      rw [← Real.rpow_add hk_pos]; congr 1; dsimp [β]; ring
    calc
      ((k + 1 : ℕ) : ℝ) ^ (-β) / (m.factorial : ℝ)
          = ((k + 1 : ℕ) : ℝ) ^ (-∑ i, α i) * (((k + 1 : ℕ) : ℝ) ^ m / (m.factorial : ℝ)) := by
            rw [hpow_split, Real.rpow_natCast, mul_div_assoc]
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ (-∑ i, α i) * (Nat.choose (k + m) m : ℝ) :=
          mul_le_mul_of_nonneg_left (nat_choose_add_ge_div_factorial k m)
            (Real.rpow_nonneg hk_pos.le _)
  rcases eq_or_ne q ∞ with rfl | hq_top
  · have hβ_neg : 0 < -β := by simp only [ENNReal.toReal_top, inv_zero] at hβ_lt; linarith
    have hblow : eLpNorm (finConvENNReal a) ∞ Measure.count = ∞ := by
      rw [eLpNorm_count_top, iSup_eq_top]
      intro M hM; rcases eq_or_ne M ∞ with rfl | hM_top
      · exact False.elim (lt_irrefl _ hM)
      have htend : Filter.Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-β) / (m.factorial : ℝ))
          Filter.atTop Filter.atTop :=
        ((tendsto_rpow_atTop hβ_neg).comp
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).atTop_div_const
          (Nat.cast_pos.mpr (Nat.factorial_pos m))
      obtain ⟨k, hk⟩ := (htend.eventually_gt_atTop M.toReal).exists
      refine ⟨(k : ℤ), ?_⟩
      have hlt : M < ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ (-β) / (m.factorial : ℝ)) := by
        rw [← ENNReal.ofReal_toReal hM_top]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hk
      exact hlt.trans_le (by simpa only [eNorm_eq_self] using hlower k)
    exact (hblow ▸ hout).false
  · have hq_ne0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hqr : 0 < q.toReal := ENNReal.toReal_pos hq_ne0 hq_top
    rw [eLpNorm_count_eq_tsum hq_ne0 hq_top,
      ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hqr), lt_top_iff_ne_top] at hout
    have hle_sum : (∑' k : ℕ, ENNReal.ofReal
        ((((k + 1 : ℕ) : ℝ) ^ (-β) / (m.factorial : ℝ)) ^ q.toReal)) ≠ ∞ := by
      refine ne_top_of_le_ne_top hout ?_
      have hsum_sub : (∑' k : ℕ, ‖finConvENNReal a (k : ℤ)‖ₑ ^ q.toReal) ≤
          ∑' z : ℤ, ‖finConvENNReal a z‖ₑ ^ q.toReal :=
        tsum_comp_le_tsum_of_injective Nat.cast_injective
          (fun z ↦ ‖finConvENNReal a z‖ₑ ^ q.toReal)
      refine le_trans (tsum_le_tsum fun k ↦ ?_) hsum_sub
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hqr.le]
      simpa only [eNorm_eq_self] using ENNReal.rpow_le_rpow (hlower k) hqr.le
    have hsum_nat : Summable (fun k : ℕ ↦
        (((k + 1 : ℕ) : ℝ) ^ (-β) / (m.factorial : ℝ)) ^ q.toReal) :=
      summable_of_tsum_ofReal_nat_ne_top (fun _ ↦ by positivity) hle_sum
    have hscale : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(β * q.toReal))) := by
      have hfac : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(β * q.toReal))) =
          fun k : ℕ ↦ ((m.factorial : ℝ) ^ q.toReal) *
            ((((k + 1 : ℕ) : ℝ) ^ (-β) / (m.factorial : ℝ)) ^ q.toReal) := by
        ext k
        rw [Real.div_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _),
          ← Real.rpow_mul (Nat.cast_nonneg _), neg_mul,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) _).ne']
      rw [hfac]; exact hsum_nat.mul_left _
    have hnot : ¬ Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(β * q.toReal))) := by
      have hlt1 : β * q.toReal < 1 :=
        calc β * q.toReal < q.toReal⁻¹ * q.toReal := mul_lt_mul_of_pos_right hβ_lt hqr
          _ = 1 := inv_mul_cancel₀ hqr.ne'
      have : ¬ Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(β * q.toReal))) := by
        rw [Real.summable_nat_rpow]; linarith
      exact fun h ↦ this ((summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ (-(β * q.toReal)))
        1).mp (by simpa using h))
    exact hnot hscale

/-- **Dyadically weighted multilinear Young equivalence**: multilinear convolution maps
`∏ i, ℓ^{pᵢ}_{θᵢ}` into `ℓ^q_θ` if and only if all weight parameters match (`∀ i, θᵢ i = θ`) and the
discrete Young exponent condition `q⁻¹ ≤ ∑ pᵢ⁻¹ - (n - 1)` holds. -/
theorem weightedYoung_iff {n : ℕ} {p : Fin n → ℝ≥0∞} (hp : ∀ i, 1 ≤ p i)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (θ : ℝ) (θᵢ : Fin n → ℝ) :
    (∀ a : Fin n → ℤ → ℝ≥0∞,
      (∀ i, eLpNorm (fun m ↦ dyadicWeight (θᵢ i) m * a i m) (p i) Measure.count < ∞) →
      eLpNorm (fun m ↦ dyadicWeight θ m * finConvENNReal a m) q Measure.count < ∞) ↔
      (∀ i, θᵢ i = θ) ∧ q.toReal⁻¹ ≤ (∑ i, (p i).toReal⁻¹) - ((n : ℝ) - 1) := by
  refine ⟨fun hmap ↦ ?_, fun ⟨hθ, hpow⟩ a ha ↦ ?_⟩
  · have hθ : ∀ i, θᵢ i = θ := dyadic_weight_eq_of_bounded hp hq fun i f _ hf ↦ by
      let a : Fin n → ℤ → ℝ≥0∞ := fun j ↦ if j = i then f else deltaENNReal
      have ha_in : ∀ j, eLpNorm (fun m ↦ dyadicWeight (θᵢ j) m * a j m) (p j) Measure.count < ∞ :=
        fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa [a] using hf
        · have hδ : (fun m ↦ dyadicWeight (θᵢ j) m * a j m) = deltaENNReal := by
            ext m; by_cases hm : m = 0 <;> simp [a, hj, hm]
          rw [hδ, eLpNorm_deltaENNReal (zero_lt_one.trans_le (hp j)).ne']; exact ENNReal.one_lt_top
      simpa [a, finConvENNReal_single_delta] using hmap a ha_in
    refine ⟨hθ, inv_le_sum_inv_sub_of_mem_map hp hq fun a _ _ ha ↦ ?_⟩
    have ha' : ∀ i, eLpNorm (fun m ↦ dyadicWeight (θᵢ i) m * (dyadicWeight (-θ) m * a i m))
        (p i) Measure.count < ∞ := fun i ↦ by
      have hcancel : (fun m ↦ dyadicWeight (θᵢ i) m * (dyadicWeight (-θ) m * a i m)) = a i := by
        ext m; rw [hθ i, ← mul_assoc, dyadicWeight_mul_neg, one_mul]
      simpa only [hcancel] using ha i
    have hout := hmap (fun i m ↦ dyadicWeight (-θ) m * a i m) ha'
    have hfac :
        (fun m ↦ dyadicWeight θ m * finConvENNReal (fun i m ↦ dyadicWeight (-θ) m * a i m) m) =
          finConvENNReal a := by
      ext m
      rw [← dyadicWeight_mul_finConvENNReal (-θ) a m, ← mul_assoc, dyadicWeight_mul_neg, one_mul]
    simpa only [hfac] using hout
  · have ha' : ∀ i, eLpNorm (fun m ↦ dyadicWeight θ m * a i m) (p i) Measure.count < ∞ :=
      fun i ↦ by simpa only [hθ i] using ha i
    exact (eLpNorm_dyadicWeight_finConvENNReal_le θ hp hq hpow a).trans_lt
      (ENNReal.prod_lt_top fun i _ ↦ ha' i)

/-- Quantitative constant-`C` equivalence for dyadically weighted multilinear convolution. -/
theorem weightedYoung_le_iff {n : ℕ} {p : Fin n → ℝ≥0∞} (hp : ∀ i, 1 ≤ p i)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (θ : ℝ) (θᵢ : Fin n → ℝ) :
    (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ a : Fin n → ℤ → ℝ≥0∞,
      eLpNorm (fun m ↦ dyadicWeight θ m * finConvENNReal a m) q Measure.count ≤
        C * ∏ i, eLpNorm (fun m ↦ dyadicWeight (θᵢ i) m * a i m) (p i) Measure.count) ↔
      (∀ i, θᵢ i = θ) ∧ q.toReal⁻¹ ≤ (∑ i, (p i).toReal⁻¹) - ((n : ℝ) - 1) := by
  refine ⟨fun ⟨C, hC_top, hC⟩ ↦ (weightedYoung_iff hp hq θ θᵢ).mp fun a ha ↦ ?_,
    fun ⟨hθ, hpow⟩ ↦ ⟨1, ENNReal.one_lt_top, fun a ↦ ?_⟩⟩
  · exact (hC a).trans_lt (ENNReal.mul_lt_top hC_top (ENNReal.prod_lt_top fun i _ ↦ ha i))
  · rw [one_mul]; simpa only [hθ] using eLpNorm_dyadicWeight_finConvENNReal_le θ hp hq hpow a

private lemma finConvENNReal_eq_ofReal_finConvReal_of_nonneg_support {n : ℕ}
    (a : Fin n → ℤ → ℝ≥0∞) (hfin : ∀ i z, a i z ≠ ∞) (hneg : ∀ i z, z < 0 → a i z = 0) :
    (∀ z < 0, finConvENNReal a z = 0) ∧
      (∀ z, 0 ≤ finConvReal (fun i u ↦ (a i u).toReal) z) ∧
      (∀ z, finConvENNReal a z = ENNReal.ofReal (finConvReal (fun i u ↦ (a i u).toReal) z)) := by
  induction n with
  | zero =>
    refine ⟨fun z hz ↦ by simp [hz.ne],
      fun z ↦ by dsimp [finConvReal, deltaReal]; split_ifs <;> norm_num,
      fun z ↦ by by_cases hz : z = 0 <;> simp [finConvReal, deltaReal, hz]⟩
  | succ n ih =>
    obtain ⟨htail_neg, htail_nn, htail_eq⟩ := ih (fun i ↦ a i.succ) (fun i ↦ hfin i.succ)
      (fun i ↦ hneg i.succ)
    let aR0 : ℤ → ℝ := fun u ↦ (a 0 u).toReal
    let tailR : ℤ → ℝ := finConvReal (fun i : Fin n ↦ fun u ↦ (a i.succ u).toReal)
    have htailR_neg : ∀ z < 0, tailR z = 0 := fun z hz ↦ by
      have := htail_eq z; rw [htail_neg z hz] at this
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp this.symm) (htail_nn z)
    have hzero_outside : ∀ z m, m ∉ Finset.Icc (0 : ℤ) z →
        aR0 m * tailR (z - m) = 0 ∧ a 0 m * finConvENNReal (fun i ↦ a i.succ) (z - m) = 0 := by
      intro z m hm; rw [Finset.mem_Icc, not_and, not_le] at hm
      by_cases hm0 : m < 0
      · simp [aR0, hneg 0 m hm0]
      · have hzm : z - m < 0 := by omega
        simp [htail_neg _ hzm, htailR_neg _ hzm]
    have hsum : ∀ z : ℤ, Summable (fun m : ℤ ↦ aR0 m * tailR (z - m)) := fun z ↦
      summable_of_ne_finset_zero (s := Finset.Icc (0 : ℤ) z) fun m hm ↦ (hzero_outside z m hm).1
    refine ⟨fun z hz ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
    · rw [finConvENNReal_succ, discreteConvENNReal_def]
      have h0 : ∀ m : ℤ, a 0 m * finConvENNReal (fun i ↦ a i.succ) (z - m) = 0 := fun m ↦
        (hzero_outside z m (by simp; omega)).2
      simp [h0]
    · rw [finConvReal_succ, discreteConvReal_def]
      exact tsum_nonneg fun m ↦ mul_nonneg ENNReal.toReal_nonneg (htail_nn _)
    · rw [finConvENNReal_succ, finConvReal_succ,
        ofReal_discreteConvReal_eq (fun _ ↦ ENNReal.toReal_nonneg) htail_nn (hsum z)]
      have h0_eq : (fun m ↦ ENNReal.ofReal (aR0 m)) = a 0 :=
        funext fun m ↦ ENNReal.ofReal_toReal (hfin 0 m)
      have ht_eq : (fun m ↦ ENNReal.ofReal (tailR m)) = finConvENNReal (fun i ↦ a i.succ) :=
        funext fun m ↦ (htail_eq m).symm
      rw [h0_eq, ht_eq]

/-- Real-valued `Memℓp` equivalence for dyadically weighted multilinear convolution. -/
theorem weightedYoungReal_iff {n : ℕ} {p : Fin n → ℝ≥0∞} (hp : ∀ i, 1 ≤ p i)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (θ : ℝ) (θᵢ : Fin n → ℝ) :
    (∀ a : Fin n → ℤ → ℝ,
      (∀ i, Memℓp (fun m : ℤ ↦ (2 : ℝ) ^ (-θᵢ i * (m : ℝ)) * a i m) (p i)) →
      Memℓp (fun m : ℤ ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) * finConvReal a m) q) ↔
      (∀ i, θᵢ i = θ) ∧ q.toReal⁻¹ ≤ (∑ i, (p i).toReal⁻¹) - ((n : ℝ) - 1) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hnorm_eq : ∀ (ϑ : ℝ) (g : ℤ → ℝ) (r : ℝ≥0∞),
      eLpNorm (fun m : ℤ ↦ (2 : ℝ) ^ (-ϑ * (m : ℝ)) * g m) r Measure.count =
        eLpNorm (fun m ↦ dyadicWeight ϑ m * ‖g m‖ₑ) r Measure.count := fun ϑ g r ↦ by
    refine eLpNorm_congr_eNorm_ae .of_discrete .of_discrete (Filter.Eventually.of_forall fun m ↦ ?_)
    rw [eNorm_eq_self, ← ofReal_norm, norm_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _),
      ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), ofReal_norm]
    rfl
  refine ⟨fun hmap ↦ ?_, fun ⟨hθ, hpow⟩ a ha ↦ ?_⟩
  · have hθ : ∀ i, θᵢ i = θ := dyadic_weight_eq_of_bounded hp hq fun i f hf_fin hf_in ↦ by
      let a : Fin n → ℤ → ℝ := fun j ↦ if j = i then (fun m ↦ (f m).toReal) else deltaReal
      have ha_in : ∀ j, Memℓp (fun m : ℤ ↦ (2 : ℝ) ^ (-θᵢ j * (m : ℝ)) * a j m) (p j) :=
        fun j ↦ by
        rw [memℓp_iff_eLpNorm_count_lt_top (zero_lt_one.trans_le (hp j)).ne', hnorm_eq]
        by_cases hj : j = i
        · subst hj
          have hlen : ∀ m, ‖a j m‖ₑ = f m := fun m ↦ by
            simp [a, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal (hf_fin m)]
          simpa only [hlen] using hf_in
        · have hδ : (fun m ↦ dyadicWeight (θᵢ j) m * ‖a j m‖ₑ) = deltaENNReal := by
            ext m; by_cases hm : m = 0 <;> simp [a, hj, deltaReal, hm]
          rw [hδ, eLpNorm_deltaENNReal (zero_lt_one.trans_le (hp j)).ne']; exact ENNReal.one_lt_top
      have hout := hmap a ha_in
      rw [memℓp_iff_eLpNorm_count_lt_top hq0, hnorm_eq] at hout
      have hconv : finConvReal a = fun m ↦ (f m).toReal := by
        simpa [a] using finConvReal_single_delta i (fun m ↦ (f m).toReal)
      rw [hconv] at hout
      have hlen : ∀ m, ‖(f m).toReal‖ₑ = f m := fun m ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (hf_fin m)]
      simpa only [hlen] using hout
    refine ⟨hθ, inv_le_sum_inv_sub_of_mem_map hp hq fun a ha_fin ha_neg ha_in ↦ ?_⟩
    let b : Fin n → ℤ → ℝ≥0∞ := fun i m ↦ dyadicWeight (-θ) m * a i m
    have hb_fin : ∀ i z, b i z ≠ ∞ := fun i z ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ha_fin i z)
    have hb_neg : ∀ i z, z < 0 → b i z = 0 := fun i z hz ↦ by simp [b, ha_neg i z hz]
    let aR : Fin n → ℤ → ℝ := fun i m ↦ (b i m).toReal
    have haR_mem : ∀ i, Memℓp (fun m : ℤ ↦ (2 : ℝ) ^ (-θᵢ i * (m : ℝ)) * aR i m) (p i) :=
      fun i ↦ by
      rw [memℓp_iff_eLpNorm_count_lt_top (zero_lt_one.trans_le (hp i)).ne', hnorm_eq]
      have hlen : ∀ m, dyadicWeight (θᵢ i) m * ‖aR i m‖ₑ = a i m := fun m ↦ by
        dsimp [aR, b]
        rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (hb_fin i m), hθ i, ← mul_assoc, dyadicWeight_mul_neg, one_mul]
      simpa only [hlen] using ha_in i
    have houtR := hmap aR haR_mem
    rw [memℓp_iff_eLpNorm_count_lt_top hq0, hnorm_eq] at houtR
    obtain ⟨_, hconv_nn, hconv_eq⟩ :=
      finConvENNReal_eq_ofReal_finConvReal_of_nonneg_support b hb_fin hb_neg
    have hfin_eq : finConvENNReal a = fun m ↦ dyadicWeight θ m * ‖finConvReal aR m‖ₑ := by
      ext m
      have hmul : dyadicWeight θ m * finConvENNReal b m = finConvENNReal a m := by
        rw [← dyadicWeight_mul_finConvENNReal (-θ) a m, ← mul_assoc, dyadicWeight_mul_neg, one_mul]
      rw [← hmul, hconv_eq m, ← ofReal_norm, Real.norm_of_nonneg (hconv_nn m)]
    rwa [hfin_eq]
  · rw [memℓp_iff_eLpNorm_count_lt_top hq0, hnorm_eq]
    have ha' : ∀ i, eLpNorm (fun m ↦ dyadicWeight θ m * ‖a i m‖ₑ) (p i) Measure.count < ∞ :=
      fun i ↦ by
        have hi := (memℓp_iff_eLpNorm_count_lt_top (zero_lt_one.trans_le (hp i)).ne').mp (ha i)
        rwa [hnorm_eq, hθ i] at hi
    have hmono := eLpNorm_mono_eNorm (μ := Measure.count) (p := q)
      (f := fun m ↦ dyadicWeight θ m * ‖finConvReal a m‖ₑ)
      (g := fun m ↦ dyadicWeight θ m * finConvENNReal (fun i u ↦ ‖a i u‖ₑ) m)
      .of_discrete fun m ↦ by
        simpa only [eNorm_eq_self] using mul_le_mul' le_rfl (enorm_finConvReal_le a m)
    exact (hmono.trans (eLpNorm_dyadicWeight_finConvENNReal_le θ hp hq hpow _)).trans_lt
      (ENNReal.prod_lt_top fun i _ ↦ ha' i)

end SequenceSpace
