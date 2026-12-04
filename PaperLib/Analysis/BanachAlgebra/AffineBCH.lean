/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic

import PaperLib.Analysis.BanachAlgebra.CommutatorExponential
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Integral

/-!
# Van-Brunt–Visser Closed-Form Baker–Campbell–Hausdorff Formula for Affine Commutators

This module characterizes the polar locus of `oneSubExpNegDivSelf`, defines the entire numerator
kernel `NormedSpace.vbwBCHNum` and meromorphic coefficient `NormedSpace.vbwBCHCoeff`, and proves
the closed-form Baker–Campbell–Hausdorff identity in complete normed algebras over `ℝ` or `ℂ`
whenever `[x, y] = u • x + v • y + c • 1`, together with `2 × 2` upper-triangular matrix
realizations and the sharp `2πi` pole obstruction.

## Main declarations

* `NormedSpace.oneSubExpNegDivSelf_complex_eq_zero_iff`,
  `NormedSpace.oneSubExpNegDivSelf_real_pos`, `NormedSpace.oneSubExpNegDivSelf_ne_zero_iff`.
* `NormedSpace.vbwBCHNum`, `NormedSpace.vbwBCHCoeff`, `NormedSpace.vbwBCHNum_def`,
  `NormedSpace.vbwBCHCoeff_def`, `NormedSpace.summable_vbwBCHNum_term`,
  `NormedSpace.hasSum_vbwBCHNum`, `NormedSpace.ofReal_vbwBCHNum`,
  `NormedSpace.ofReal_vbwBCHCoeff`, `NormedSpace.continuous_vbwBCHNum`,
  `NormedSpace.mul_vbwBCHNum`, `NormedSpace.vbwBCHNum_eq_div_of_ne`,
  `NormedSpace.vbwBCHNum_eq_of_ne`, `NormedSpace.vbwBCHNum_self`,
  `NormedSpace.vbwBCHNum_zero_left`, `NormedSpace.vbwBCHNum_zero_right`,
  `NormedSpace.vbwBCHNum_zero_zero`, `NormedSpace.exp_neg_mul_vbwBCHNum_symm`,
  `NormedSpace.vbwBCHNum_eq_integral_oneSubExpNegDivSelf`,
  `NormedSpace.continuousAt_vbwBCHCoeff`, `NormedSpace.vbwBCHCoeff_diag`,
  `NormedSpace.vbwBCHCoeff_symm`, `NormedSpace.vbwBCHCoeff_eq_of_ne`,
  `NormedSpace.vbwBCHCoeff_zero_right`, `NormedSpace.tendsto_vbwBCHCoeff_right`.
* `NormedSpace.commutator_eq_smul_of_affine`, `NormedSpace.add_commutator_eq_smul_of_affine`,
  `NormedSpace.exp_mul_exp_eq_exp_add_mul_exp_vbwBCHNum`, `NormedSpace.exp_mul_exp_eq_exp_vbwBCH`,
  `NormedSpace.exp_mul_exp_eq_exp_vbwBCH_real`.
* `Matrix.exp_upperTriangular_rankOne`, `Matrix.vbwBCH_upperTriangular_check`,
  `Matrix.complex_vbw_pole_obstruction`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped Nat

namespace NormedSpace

private lemma exp_add_scalar {𝕜 : Type*} [RCLike 𝕜] (a b : 𝕜) : exp (a + b) = exp a * exp b :=
  exp_add_of_commute (Commute.all a b)

private lemma exp_mul_exp_neg_scalar {𝕜 : Type*} [RCLike 𝕜] (a : 𝕜) : exp a * exp (-a) = 1 := by
  rw [← exp_add_scalar, add_neg_cancel, exp_zero]

private lemma exp_ne_zero_scalar {𝕜 : Type*} [RCLike 𝕜] (a : 𝕜) : exp a ≠ 0 :=
  left_ne_zero_of_mul_eq_one (exp_mul_exp_neg_scalar a)

private lemma exp_neg_scalar {𝕜 : Type*} [RCLike 𝕜] (a : 𝕜) : exp (-a) = (exp a)⁻¹ :=
  eq_inv_of_mul_eq_one_right (exp_mul_exp_neg_scalar a)

private lemma exp_sub_scalar {𝕜 : Type*} [RCLike 𝕜] (a b : 𝕜) : exp (a - b) = exp a / exp b := by
  rw [sub_eq_add_neg, exp_add_scalar, exp_neg_scalar, div_eq_mul_inv]

/-- Over `ℂ`, `oneSubExpNegDivSelf ℂ w = 0` iff `w = n * (2 * π * I)` for a non-zero `n : ℤ`. -/
theorem oneSubExpNegDivSelf_complex_eq_zero_iff (w : ℂ) :
    oneSubExpNegDivSelf ℂ w = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ w = n * (2 * Real.pi * Complex.I) := by
  have hc : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  by_cases hw : w = 0
  · subst hw; simp only [oneSubExpNegDivSelf_zero, one_ne_zero, false_iff]
    rintro ⟨n, hn, h0⟩; exact mul_ne_zero (Int.cast_ne_zero.mpr hn) hc h0.symm
  · refine ⟨fun h0 ↦ ?_, fun ⟨n, _, h⟩ ↦ ?_⟩
    · have hmul := mul_oneSubExpNegDivSelf (𝕂 := ℂ) w
      rw [h0, mul_zero, eq_comm, sub_eq_zero, ← Complex.exp_eq_exp_ℂ] at hmul
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hmul.symm
      exact ⟨-m, neg_ne_zero.mpr (by rintro rfl; simp [hw] at hm),
        by push_cast; linear_combination -hm⟩
    · subst h; apply mul_left_cancel₀ hw
      rw [mul_oneSubExpNegDivSelf, mul_zero, sub_eq_zero, ← Complex.exp_eq_exp_ℂ]
      exact (Complex.exp_eq_one_iff.mpr ⟨-n, by push_cast; ring⟩).symm

/-- Over `ℝ`, `oneSubExpNegDivSelf ℝ w` is strictly positive for every `w : ℝ`. -/
theorem oneSubExpNegDivSelf_real_pos (w : ℝ) : 0 < oneSubExpNegDivSelf ℝ w := by
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · refine pos_of_mul_neg_right ?_ hw.le
    rw [mul_oneSubExpNegDivSelf, ← Real.exp_eq_exp_ℝ]
    linarith [Real.one_lt_exp_iff.mpr (neg_pos.mpr hw)]
  · simp
  · refine pos_of_mul_pos_right ?_ hw.le
    rw [mul_oneSubExpNegDivSelf, ← Real.exp_eq_exp_ℝ]
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)]

/-- Over `[RCLike 𝕜]`, `oneSubExpNegDivSelf 𝕜 (v - u) ≠ 0` iff `u = v` or `exp u ≠ exp v`. -/
theorem oneSubExpNegDivSelf_ne_zero_iff {𝕜 : Type*} [RCLike 𝕜] {u v : 𝕜} :
    oneSubExpNegDivSelf 𝕜 (v - u) ≠ 0 ↔ u = v ∨ exp u ≠ exp v := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  · simp only [huv, false_or]
    refine not_congr ⟨fun h0 ↦ ?_, fun hexp ↦ mul_left_cancel₀ (sub_ne_zero.mpr huv.symm) ?_⟩
    · have hm := mul_oneSubExpNegDivSelf (𝕂 := 𝕜) (v - u)
      rw [h0, mul_zero, neg_sub, eq_comm, sub_eq_zero, exp_sub_scalar] at hm
      exact (div_eq_one_iff_eq (exp_ne_zero_scalar v)).mp hm.symm
    · rw [mul_oneSubExpNegDivSelf, mul_zero, neg_sub, exp_sub_scalar, hexp,
        div_self (exp_ne_zero_scalar v), sub_self]

section Coefficients
variable (𝕜 : Type*) [RCLike 𝕜]

/-- **Entire Van-Brunt–Visser numerator kernel**
`∑' n, ((n + 2)!⁻¹ : 𝕜) * ∑ k ∈ range (n + 1), (u - v) ^ k * u ^ (n - k)`. -/
def vbwBCHNum (u v : 𝕜) : 𝕜 :=
  ∑' n : ℕ, ((n + 2).factorial⁻¹ : 𝕜) * ∑ k ∈ Finset.range (n + 1), (u - v) ^ k * u ^ (n - k)

/-- **Van-Brunt–Visser Baker–Campbell–Hausdorff coefficient**
`vbwBCHNum 𝕜 u v / oneSubExpNegDivSelf 𝕜 (v - u)`. -/
def vbwBCHCoeff (u v : 𝕜) : 𝕜 := vbwBCHNum 𝕜 u v / oneSubExpNegDivSelf 𝕜 (v - u)

variable {𝕜}

/-- Unfolding identity for `NormedSpace.vbwBCHNum`. -/
theorem vbwBCHNum_def (u v : 𝕜) : vbwBCHNum 𝕜 u v = ∑' n : ℕ, ((n + 2).factorial⁻¹ : 𝕜) *
    ∑ k ∈ Finset.range (n + 1), (u - v) ^ k * u ^ (n - k) := by rfl

/-- Unfolding identity for `NormedSpace.vbwBCHCoeff`. -/
theorem vbwBCHCoeff_def (u v : 𝕜) :
    vbwBCHCoeff 𝕜 u v = vbwBCHNum 𝕜 u v / oneSubExpNegDivSelf 𝕜 (v - u) := by rfl

private lemma oneSubExpNegDivSelf_eq_real (w : 𝕜) :
    oneSubExpNegDivSelf 𝕜 w = oneSubExpNegDivSelf ℝ w := by
  rw [oneSubExpNegDivSelf_eq_tsum, oneSubExpNegDivSelf_eq_tsum]
  exact tsum_congr fun n ↦ by
    rw [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv, RCLike.ofReal_natCast, smul_eq_mul]

private lemma oneSubExpNegDivSelf_eq_div {w : 𝕜} (hw : w ≠ 0) :
    oneSubExpNegDivSelf 𝕜 w = (1 - exp (-w)) / w := by
  rw [eq_div_iff hw, oneSubExpNegDivSelf_mul]

private lemma exp_neg_mul_oneSubExpNegDivSelf_neg (w : 𝕜) :
    exp (-w) * oneSubExpNegDivSelf 𝕜 (-w) = oneSubExpNegDivSelf 𝕜 w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · apply mul_left_cancel₀ hw
    calc
      w * (exp (-w) * oneSubExpNegDivSelf 𝕜 (-w)) = -exp (-w) * (1 - exp w) := by
        rw [show w * (exp (-w) * oneSubExpNegDivSelf 𝕜 (-w)) =
          -exp (-w) * (-w * oneSubExpNegDivSelf 𝕜 (-w)) by ring, mul_oneSubExpNegDivSelf, neg_neg]
      _ = 1 - exp (-w) := by
        rw [mul_sub, mul_one, neg_mul, ← exp_add_scalar, neg_add_cancel, exp_zero]; ring
      _ = w * oneSubExpNegDivSelf 𝕜 w := (mul_oneSubExpNegDivSelf w).symm

private lemma norm_vbwBCHNum_term_le {u v : 𝕜} {B : ℝ} (hB : 0 ≤ B)
    (huv : ‖u - v‖ ≤ B) (hu : ‖u‖ ≤ B) (n : ℕ) :
    ‖((n + 2).factorial⁻¹ : 𝕜) * ∑ k ∈ Finset.range (n + 1), (u - v) ^ k * u ^ (n - k)‖ ≤
      B ^ n / n ! := by
  have hsum : ‖∑ k ∈ Finset.range (n + 1), (u - v) ^ k * u ^ (n - k)‖ ≤ (n + 1) * B ^ n := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range (n + 1), ‖(u - v) ^ k * u ^ (n - k)‖ ≤ B ^ n := fun k hk ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff] at hk
      calc
        ‖(u - v) ^ k * u ^ (n - k)‖ = ‖u - v‖ ^ k * ‖u‖ ^ (n - k) := by
          rw [norm_mul, norm_pow, norm_pow]
        _ ≤ B ^ k * B ^ (n - k) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) huv k)
          (pow_le_pow_left₀ (norm_nonneg _) hu (n - k)) (by positivity) (by positivity)
        _ = B ^ n := by rw [← pow_add, Nat.add_sub_of_le hk]
    simpa [Nat.cast_add, Nat.cast_one] using Finset.sum_le_card_nsmul _ _ (B ^ n) hterm
  rw [norm_mul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB n)
  rw [inv_mul_le_iff₀ (by positivity), le_mul_inv_iff₀ (by positivity)]
  exact_mod_cast (Nat.factorial_succ (n + 1)).symm ▸
    Nat.le_mul_of_pos_left (n + 1)! (Nat.succ_pos (n + 1))

/-- The series defining `vbwBCHNum 𝕜 u v` is unconditionally summable for all `u, v : 𝕜`. -/
theorem summable_vbwBCHNum_term (u v : 𝕜) :
    Summable fun n : ℕ ↦
      ((n + 2).factorial⁻¹ : 𝕜) * ∑ k ∈ Finset.range (n + 1), (u - v) ^ k * u ^ (n - k) :=
  .of_norm_bounded (Real.summable_pow_div_factorial (max ‖u - v‖ ‖u‖)) fun n ↦
    norm_vbwBCHNum_term_le (le_trans (norm_nonneg _) (le_max_left _ _))
      (le_max_left _ _) (le_max_right _ _) n

/-- Infinite-sum specification `HasSum` for `vbwBCHNum 𝕜 u v`. -/
theorem hasSum_vbwBCHNum (u v : 𝕜) :
    HasSum (fun n : ℕ ↦ ((n + 2).factorial⁻¹ : 𝕜) *
      ∑ k ∈ Finset.range (n + 1), (u - v) ^ k * u ^ (n - k)) (vbwBCHNum 𝕜 u v) :=
  (summable_vbwBCHNum_term u v).hasSum

/-- Coercing `vbwBCHNum ℝ u v` into `𝕜` agrees with `vbwBCHNum 𝕜 (u : 𝕜) (v : 𝕜)`. -/
theorem ofReal_vbwBCHNum (u v : ℝ) : (vbwBCHNum ℝ u v : 𝕜) = vbwBCHNum 𝕜 (u : 𝕜) (v : 𝕜) := by
  refine ((summable_vbwBCHNum_term (𝕜 := ℝ) u v).map_tsum
    (RCLike.ofRealAm (K := 𝕜)) (RCLike.continuous_ofReal (K := 𝕜))).trans (tsum_congr fun n ↦ ?_)
  simp only [RCLike.ofRealAm_coe, RCLike.ofReal_mul, RCLike.ofReal_inv, RCLike.ofReal_natCast,
    RCLike.ofReal_sum, RCLike.ofReal_pow, RCLike.ofReal_sub]

/-- Coercing `vbwBCHCoeff ℝ u v` into `𝕜` agrees with `vbwBCHCoeff 𝕜 (u : 𝕜) (v : 𝕜)`. -/
theorem ofReal_vbwBCHCoeff (u v : ℝ) :
    (vbwBCHCoeff ℝ u v : 𝕜) = vbwBCHCoeff 𝕜 (u : 𝕜) (v : 𝕜) := by
  have hm := map_oneSubExpNegDivSelf (𝕂 := ℝ) (RCLike.ofRealAm (K := 𝕜))
    (RCLike.continuous_ofReal (K := 𝕜)) (v - u : ℝ)
  rw [vbwBCHCoeff_def, vbwBCHCoeff_def, RCLike.ofReal_div, ofReal_vbwBCHNum]
  exact congrArg _ (by
    simpa only [RCLike.ofRealAm_coe, RCLike.ofReal_sub, oneSubExpNegDivSelf_eq_real] using hm)

/-- `vbwBCHNum 𝕜` is jointly continuous on `𝕜 × 𝕜`. -/
theorem continuous_vbwBCHNum : Continuous (Function.uncurry (vbwBCHNum 𝕜)) := by
  rw [continuous_iff_continuousAt]; intro p₀
  let R : ℝ := ‖p₀‖ + 1
  let F : ℕ → 𝕜 × 𝕜 → 𝕜 := fun n p ↦
    ((n + 2).factorial⁻¹ : 𝕜) * ∑ k ∈ Finset.range (n + 1), (p.1 - p.2) ^ k * p.1 ^ (n - k)
  have hcont : ContinuousOn (fun p : 𝕜 × 𝕜 ↦ ∑' n : ℕ, F n p) (Metric.closedBall 0 R) := by
    refine continuousOn_tsum (fun n ↦ by dsimp only [F]; fun_prop)
      (Real.summable_pow_div_factorial (2 * R)) fun n p hp ↦ ?_
    have hp' : ‖p‖ ≤ R := by simpa using hp
    have hp1 : ‖p.1‖ ≤ R := (norm_fst_le p).trans hp'
    have hp2 : ‖p.2‖ ≤ R := (norm_snd_le p).trans hp'
    exact norm_vbwBCHNum_term_le (by positivity) ((norm_sub_le p.1 p.2).trans (by linarith))
      (hp1.trans (by linarith [norm_nonneg p₀])) n
  exact hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem (by simp [R]))

/-- Multiplying `vbwBCHNum 𝕜 u v` by `v` gives
`oneSubExpNegDivSelf 𝕜 (-u) - oneSubExpNegDivSelf 𝕜 (v - u)` for all `u, v : 𝕜`. -/
theorem mul_vbwBCHNum (u v : 𝕜) :
    v * vbwBCHNum 𝕜 u v = oneSubExpNegDivSelf 𝕜 (-u) - oneSubExpNegDivSelf 𝕜 (v - u) := by
  have hs₁ := summable_oneSubExpNegDivSelf (𝕂 := 𝕜) (-u)
  have hs₂ := summable_oneSubExpNegDivSelf (𝕂 := 𝕜) (v - u)
  have hs₁' : Summable fun n : ℕ ↦ ((n + 2).factorial⁻¹ : 𝕜) * (- -u) ^ (n + 1) := by
    simpa only [smul_eq_mul] using (summable_nat_add_iff 1).2 hs₁
  have hs₂' : Summable fun n : ℕ ↦ ((n + 2).factorial⁻¹ : 𝕜) * (-(v - u)) ^ (n + 1) := by
    simpa only [smul_eq_mul] using (summable_nat_add_iff 1).2 hs₂
  rw [oneSubExpNegDivSelf_eq_tsum, oneSubExpNegDivSelf_eq_tsum,
    hs₁.tsum_eq_zero_add, hs₂.tsum_eq_zero_add]
  simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, smul_eq_mul,
    add_sub_add_left_eq_sub, ← hs₁'.tsum_sub hs₂', vbwBCHNum_def,
    ← (summable_vbwBCHNum_term u v).tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hg := geom_sum₂_mul (u - v) u (n + 1)
  simp only [Nat.add_sub_cancel, sub_sub_cancel_left] at hg
  linear_combination -((n + 2).factorial⁻¹ : 𝕜) * hg

private lemma continuous_oneSubExpNegDivSelf_scalar :
    Continuous (oneSubExpNegDivSelf 𝕜 : 𝕜 → 𝕜) := by
  have hfun : (oneSubExpNegDivSelf 𝕜 : 𝕜 → 𝕜) =
      fun w ↦ 1 - w * Function.uncurry (vbwBCHNum 𝕜) (0, w) := funext fun w ↦ by
    have h := mul_vbwBCHNum (0 : 𝕜) w
    simp only [neg_zero, oneSubExpNegDivSelf_zero, sub_zero, Function.uncurry] at h ⊢
    linear_combination h
  rw [hfun]
  exact continuous_const.sub
    (continuous_id.mul (continuous_vbwBCHNum.comp (continuous_const.prodMk continuous_id)))

/-- Quotient representation of `vbwBCHNum 𝕜 u v` via `oneSubExpNegDivSelf` when `v ≠ 0`. -/
theorem vbwBCHNum_eq_div_of_ne {u v : 𝕜} (hv : v ≠ 0) :
    vbwBCHNum 𝕜 u v = (oneSubExpNegDivSelf 𝕜 (-u) - oneSubExpNegDivSelf 𝕜 (v - u)) / v := by
  rw [eq_div_iff hv, mul_comm, mul_vbwBCHNum]

/-- Generic closed form of `vbwBCHNum 𝕜 u v` when `u ≠ 0`, `v ≠ 0`, and `u ≠ v`. -/
theorem vbwBCHNum_eq_of_ne {u v : 𝕜} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    vbwBCHNum 𝕜 u v =
      ((u - v) * (exp u - 1) - u * (exp (u - v) - 1)) / (u * v * (u - v)) := by
  rw [vbwBCHNum_eq_div_of_ne hv, oneSubExpNegDivSelf_eq_div (neg_ne_zero.mpr hu),
    oneSubExpNegDivSelf_eq_div (sub_ne_zero.mpr huv.symm), neg_neg, neg_sub]
  field_simp [sub_ne_zero.mpr huv]; ring

/-- Diagonal closed form `vbwBCHNum 𝕜 u u = (exp u - 1 - u) / u ^ 2` for `u ≠ 0`. -/
theorem vbwBCHNum_self {u : 𝕜} (hu : u ≠ 0) : vbwBCHNum 𝕜 u u = (exp u - 1 - u) / u ^ 2 := by
  rw [vbwBCHNum_eq_div_of_ne hu, sub_self, oneSubExpNegDivSelf_zero,
    oneSubExpNegDivSelf_eq_div (neg_ne_zero.mpr hu), neg_neg]
  field_simp; ring

/-- Left-axis closed form `vbwBCHNum 𝕜 0 v = (exp (-v) - 1 + v) / v ^ 2` for `v ≠ 0`. -/
theorem vbwBCHNum_zero_left {v : 𝕜} (hv : v ≠ 0) :
    vbwBCHNum 𝕜 0 v = (exp (-v) - 1 + v) / v ^ 2 := by
  rw [vbwBCHNum_eq_div_of_ne hv, sub_zero, neg_zero, oneSubExpNegDivSelf_zero,
    oneSubExpNegDivSelf_eq_div hv]
  field_simp; ring

private lemma sq_mul_vbwBCHNum_zero_right (u : 𝕜) :
    u ^ 2 * vbwBCHNum 𝕜 u 0 = (u - 1) * exp u + 1 := by
  have hexp := exp_series_hasSum_exp' (𝕂 := 𝕜) u
  have hs₁ : HasSum (fun n : ℕ ↦ ((n + 1).factorial⁻¹ : 𝕜) * u ^ (n + 1)) (exp u - 1) := by
    simpa [Finset.sum_range_one, smul_eq_mul] using (hasSum_nat_add_iff' 1).2 hexp
  have hs₂ : HasSum (fun n : ℕ ↦ ((n + 2).factorial⁻¹ : 𝕜) * u ^ (n + 2)) (exp u - 1 - u) := by
    simpa [Finset.sum_range_succ, smul_eq_mul, add_assoc, sub_sub] using
      (hasSum_nat_add_iff' 2).2 hexp
  have hcomb : HasSum (fun n : ℕ ↦ u ^ 2 * (((n + 2).factorial⁻¹ : 𝕜) *
      ∑ k ∈ Finset.range (n + 1), (u - 0) ^ k * u ^ (n - k))) ((u - 1) * exp u + 1) := by
    rw [show (u - 1) * exp u + 1 = u * (exp u - 1) - (exp u - 1 - u) by ring]
    refine ((hs₁.mul_left u).sub hs₂).congr_fun fun n ↦ ?_
    have hc : ∀ k ∈ Finset.range (n + 1), (u - 0) ^ k * u ^ (n - k) = u ^ n := fun k hk ↦ by
      rw [sub_zero, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    have hsum : (∑ k ∈ Finset.range (n + 1), (u - 0) ^ k * u ^ (n - k)) =
        (n + 1 : 𝕜) * u ^ n := by
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; rfl
    have hfac : ((n + 2).factorial⁻¹ : 𝕜) * (n + 1 : 𝕜) =
        ((n + 1).factorial⁻¹ : 𝕜) - ((n + 2).factorial⁻¹ : 𝕜) := by
      have hf1 : ((n + 1).factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((n + 2).factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsucc : ((n + 2).factorial : 𝕜) = (n + 2 : 𝕜) * ((n + 1).factorial : 𝕜) := by
        rw [Nat.factorial_succ]; push_cast; ring
      field_simp [hf1, hf2]; rw [hsucc]; ring
    rw [hsum]
    calc
      u ^ 2 * (((n + 2).factorial⁻¹ : 𝕜) * ((n + 1 : 𝕜) * u ^ n))
          = (((n + 2).factorial⁻¹ : 𝕜) * (n + 1 : 𝕜)) * (u ^ 2 * u ^ n) := by ring
      _ = u * (((n + 1).factorial⁻¹ : 𝕜) * u ^ (n + 1)) -
            ((n + 2).factorial⁻¹ : 𝕜) * u ^ (n + 2) := by rw [hfac]; ring
  exact ((hasSum_vbwBCHNum u 0).mul_left (u ^ 2)).unique hcomb

/-- Right-axis closed form `vbwBCHNum 𝕜 u 0 = ((u - 1) * exp u + 1) / u ^ 2` for `u ≠ 0`. -/
theorem vbwBCHNum_zero_right {u : 𝕜} (hu : u ≠ 0) :
    vbwBCHNum 𝕜 u 0 = ((u - 1) * exp u + 1) / u ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hu), mul_comm, sq_mul_vbwBCHNum_zero_right]

/-- At the origin, `vbwBCHNum 𝕜 0 0 = 2⁻¹`. -/
@[simp]
theorem vbwBCHNum_zero_zero : vbwBCHNum 𝕜 0 0 = 2⁻¹ := by
  rw [vbwBCHNum_def, (summable_vbwBCHNum_term (0 : 𝕜) 0).tsum_eq_zero_add]
  have hzero (n : ℕ) : (((n + 1 + 2).factorial⁻¹ : 𝕜) *
      ∑ k ∈ Finset.range (n + 1 + 1), ((0 : 𝕜) - 0) ^ k * (0 : 𝕜) ^ (n + 1 - k)) = 0 := by
    have hk0 : ∀ k ∈ Finset.range (n + 2), ((0 : 𝕜) - 0) ^ k * (0 : 𝕜) ^ (n + 1 - k) = 0 := by
      intro k _; rcases eq_or_ne k 0 with rfl | hk
      · simp
      · simp [hk]
    rw [Finset.sum_eq_zero hk0, mul_zero]
  simp_rw [hzero]; simp only [tsum_zero, add_zero]; norm_num

/-- Symmetry identity `exp (-u) * vbwBCHNum 𝕜 u v = exp (-v) * vbwBCHNum 𝕜 v u`. -/
theorem exp_neg_mul_vbwBCHNum_symm (u v : 𝕜) :
    exp (-u) * vbwBCHNum 𝕜 u v = exp (-v) * vbwBCHNum 𝕜 v u := by
  rcases eq_or_ne u v with rfl | huv
  · rfl
  rcases eq_or_ne u 0 with rfl | hu
  · rw [neg_zero, exp_zero, one_mul, vbwBCHNum_zero_left huv.symm,
      vbwBCHNum_zero_right huv.symm, exp_neg_scalar]
    have := exp_ne_zero_scalar v; field_simp; ring
  rcases eq_or_ne v 0 with rfl | hv
  · rw [neg_zero, exp_zero, one_mul, vbwBCHNum_zero_right hu,
      vbwBCHNum_zero_left hu, exp_neg_scalar]
    have := exp_ne_zero_scalar u; field_simp; ring
  · rw [vbwBCHNum_eq_of_ne hu hv huv, vbwBCHNum_eq_of_ne hv hu huv.symm,
      exp_sub_scalar, exp_sub_scalar, exp_neg_scalar, exp_neg_scalar]
    have := exp_ne_zero_scalar u; have := exp_ne_zero_scalar v
    field_simp [sub_ne_zero.mpr huv, sub_ne_zero.mpr huv.symm]; ring

private lemma integral_const_mul_rclike (c : 𝕜) {a b : ℝ} {f : ℝ → 𝕜}
    (hf : IntervalIntegrable f volume a b) : c * ∫ s in a..b, f s = ∫ s in a..b, c * f s := by
  simpa only [ContinuousLinearMap.mul_apply'] using
    ((ContinuousLinearMap.mul ℝ 𝕜 c).intervalIntegral_comp_comm hf).symm

private lemma oneSubExpNegDivSelf_eq_integral_rclike (w : 𝕜) :
    oneSubExpNegDivSelf 𝕜 w = ∫ r in (0 : ℝ)..1, exp (-((r : 𝕜) * w)) := by
  rw [oneSubExpNegDivSelf_eq_real, oneSubExpNegDivSelf_eq_integral_exp]
  exact intervalIntegral.integral_congr fun r _ ↦ by rw [RCLike.real_smul_eq_coe_mul, mul_neg]

/-- Single-integral representation
`vbwBCHNum 𝕜 u v = ∫ s in 0..1, s * exp (s * u) * oneSubExpNegDivSelf 𝕜 (s * v)`. -/
theorem vbwBCHNum_eq_integral_oneSubExpNegDivSelf (u v : 𝕜) :
    vbwBCHNum 𝕜 u v =
      ∫ s in (0 : ℝ)..1, (s : 𝕜) * exp ((s : 𝕜) * u) * oneSubExpNegDivSelf 𝕜 ((s : 𝕜) * v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [mul_zero, oneSubExpNegDivSelf_zero, mul_one]
    rcases eq_or_ne u 0 with rfl | hu
    · rw [vbwBCHNum_zero_zero]; simp only [mul_zero, exp_zero, mul_one]
      have h := (RCLike.ofRealCLM (K := 𝕜)).intervalIntegral_comp_comm
        (continuous_id.intervalIntegrable (μ := volume) (0 : ℝ) 1)
      simp only [RCLike.ofRealCLM_apply, id_eq, integral_id, sub_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
      rw [h]; push_cast; ring
    · rw [vbwBCHNum_zero_right hu]
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun r : ℝ ↦ (((r : 𝕜) * u - 1) * exp (r • u)) / u ^ 2)
            ((s : 𝕜) * exp ((s : 𝕜) * u)) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ (r : 𝕜) * u - 1) u s := by
          simpa using ((RCLike.ofRealCLM.hasDerivAt (x := s)).mul_const u).sub_const 1
        refine ((h1.mul (hasDerivAt_exp_smul_const u s)).div_const (u ^ 2)).congr_deriv ?_
        rw [RCLike.real_smul_eq_coe_mul]; field_simp; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      simp only [RCLike.ofReal_one, RCLike.ofReal_zero, one_mul, zero_mul, zero_sub, one_smul,
        zero_smul, exp_zero, mul_one]
      field_simp; ring
  · apply mul_left_cancel₀ hv; rw [mul_vbwBCHNum]
    have hcont : Continuous fun s : ℝ ↦
        (s : 𝕜) * exp ((s : 𝕜) * u) * oneSubExpNegDivSelf 𝕜 ((s : 𝕜) * v) :=
      (RCLike.continuous_ofReal.mul
        (exp_continuous.comp (RCLike.continuous_ofReal.mul continuous_const))).mul
        (continuous_oneSubExpNegDivSelf_scalar.comp
          (RCLike.continuous_ofReal.mul continuous_const))
    have hcongr : ∫ s in (0 : ℝ)..1,
          v * ((s : 𝕜) * exp ((s : 𝕜) * u) * oneSubExpNegDivSelf 𝕜 ((s : 𝕜) * v)) =
        ∫ s in (0 : ℝ)..1, (exp ((s : 𝕜) * u) - exp ((s : 𝕜) * (u - v))) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [show v * ((s : 𝕜) * exp ((s : 𝕜) * u) * oneSubExpNegDivSelf 𝕜 ((s : 𝕜) * v)) =
          exp ((s : 𝕜) * u) * (((s : 𝕜) * v) * oneSubExpNegDivSelf 𝕜 ((s : 𝕜) * v)) by ring,
          mul_oneSubExpNegDivSelf, mul_sub, mul_one, ← exp_add_scalar]
        congr 2; ring
    rw [integral_const_mul_rclike v (hcont.intervalIntegrable 0 1), hcongr,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    congr 1
    · simpa [mul_neg] using oneSubExpNegDivSelf_eq_integral_rclike (-u)
    · exact (oneSubExpNegDivSelf_eq_integral_rclike (v - u)).trans
        (intervalIntegral.integral_congr fun s _ ↦ by congr 1; ring)

/-- `vbwBCHCoeff 𝕜` is jointly continuous at `(u, v)` whenever `u = v` or `exp u ≠ exp v`. -/
theorem continuousAt_vbwBCHCoeff {u v : 𝕜} (h : u = v ∨ exp u ≠ exp v) :
    ContinuousAt (Function.uncurry (vbwBCHCoeff 𝕜)) (u, v) := by
  have hfun : Function.uncurry (vbwBCHCoeff 𝕜) = fun p : 𝕜 × 𝕜 ↦
      Function.uncurry (vbwBCHNum 𝕜) p / oneSubExpNegDivSelf 𝕜 (p.2 - p.1) := funext fun _ ↦ rfl
  rw [hfun]
  refine continuous_vbwBCHNum.continuousAt.div ?_ (oneSubExpNegDivSelf_ne_zero_iff.mpr h)
  exact (continuous_oneSubExpNegDivSelf_scalar.comp
    (continuous_snd.sub continuous_fst)).continuousAt

/-- On the diagonal `u = v`, `vbwBCHCoeff 𝕜 u u = vbwBCHNum 𝕜 u u`. -/
@[simp]
theorem vbwBCHCoeff_diag (u : 𝕜) : vbwBCHCoeff 𝕜 u u = vbwBCHNum 𝕜 u u := by
  rw [vbwBCHCoeff_def, sub_self, oneSubExpNegDivSelf_zero, div_one]

/-- Symmetry of the Van-Brunt–Visser coefficient: `vbwBCHCoeff 𝕜 u v = vbwBCHCoeff 𝕜 v u`. -/
theorem vbwBCHCoeff_symm (u v : 𝕜) : vbwBCHCoeff 𝕜 u v = vbwBCHCoeff 𝕜 v u := by
  have hnum : vbwBCHNum 𝕜 v u = exp (v - u) * vbwBCHNum 𝕜 u v := by
    have h := congrArg (exp v * ·) (exp_neg_mul_vbwBCHNum_symm u v).symm
    rwa [← mul_assoc, exp_mul_exp_neg_scalar, one_mul, ← mul_assoc, ← exp_add_scalar,
      ← sub_eq_add_neg] at h
  have hden : oneSubExpNegDivSelf 𝕜 (u - v) = exp (v - u) * oneSubExpNegDivSelf 𝕜 (v - u) := by
    simpa only [neg_sub] using (exp_neg_mul_oneSubExpNegDivSelf_neg (u - v)).symm
  rw [vbwBCHCoeff_def, vbwBCHCoeff_def, hnum, hden,
    mul_div_mul_left _ _ (exp_ne_zero_scalar (v - u))]

/-- Generic closed form of `vbwBCHCoeff 𝕜 u v` when `u ≠ 0`, `v ≠ 0`, `u ≠ v`, and
`exp u ≠ exp v`. -/
theorem vbwBCHCoeff_eq_of_ne {u v : 𝕜} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (hexp : exp u ≠ exp v) :
    vbwBCHCoeff 𝕜 u v =
      ((u - v) * exp (u + v) - u * exp u + v * exp v) / (u * v * (exp u - exp v)) := by
  have := exp_ne_zero_scalar u; have := exp_ne_zero_scalar v
  rw [vbwBCHCoeff_def, vbwBCHNum_eq_of_ne hu hv huv,
    oneSubExpNegDivSelf_eq_div (sub_ne_zero.mpr huv.symm), neg_sub, exp_sub_scalar,
    exp_add_scalar]
  field_simp [sub_ne_zero.mpr huv, sub_ne_zero.mpr hexp]; ring

/-- Right-axis evaluation `vbwBCHCoeff 𝕜 x 0 = exp x / (exp x - 1) - 1 / x` when `exp x ≠ 1`. -/
theorem vbwBCHCoeff_zero_right {x : 𝕜} (hx : exp x ≠ 1) :
    vbwBCHCoeff 𝕜 x 0 = exp x / (exp x - 1) - 1 / x := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hx exp_zero
  rw [vbwBCHCoeff_def, zero_sub, vbwBCHNum_zero_right hx0,
    oneSubExpNegDivSelf_eq_div (neg_ne_zero.mpr hx0), neg_neg]
  field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hx.symm]; ring

/-- Limit `lim_{y → 0} vbwBCHCoeff 𝕜 x y = exp x / (exp x - 1) - 1 / x` when `exp x ≠ 1`. -/
theorem tendsto_vbwBCHCoeff_right {x : 𝕜} (hx : exp x ≠ 1) :
    Tendsto (fun y : 𝕜 ↦ vbwBCHCoeff 𝕜 x y) (𝓝 0) (𝓝 (exp x / (exp x - 1) - 1 / x)) := by
  rw [← vbwBCHCoeff_zero_right hx]
  exact ((continuousAt_vbwBCHCoeff (.inr (by rwa [exp_zero]))).comp
    (continuous_const.prodMk continuous_id).continuousAt).tendsto

end Coefficients

section AlgebraicCommutator
variable {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]

/-- If `[x, y] = u • x + v • y + c • 1`, then `[x, [x, y]] = v • [x, y]` and
`[y, [x, y]] = (-u) • [x, y]`. -/
theorem commutator_eq_smul_of_affine {x y : A} {u v c : 𝕜}
    (h : x * y - y * x = u • x + v • y + c • 1) :
    x * (x * y - y * x) - (x * y - y * x) * x = v • (x * y - y * x) ∧
      y * (x * y - y * x) - (x * y - y * x) * y = (-u) • (x * y - y * x) := by
  refine ⟨?_, ?_⟩
  · calc
      x * (x * y - y * x) - (x * y - y * x) * x
          = x * (u • x + v • y + c • 1) - (u • x + v • y + c • 1) * x := by rw [h]
      _ = u • (x * x - x * x) + v • (x * y - y * x) + c • (x * 1 - 1 * x) := by
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
      _ = v • (x * y - y * x) := by simp
  · calc
      y * (x * y - y * x) - (x * y - y * x) * y
          = y * (u • x + v • y + c • 1) - (u • x + v • y + c • 1) * y := by rw [h]
      _ = u • (y * x - x * y) + v • (y * y - y * y) + c • (y * 1 - 1 * y) := by
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
      _ = (-u) • (x * y - y * x) := by
          rw [show y * x - x * y = -(x * y - y * x) by abel, smul_neg, ← neg_smul]; simp

/-- If `[x, y] = u • x + v • y + c • 1`, then `[x + y, [x, y]] = (v - u) • [x, y]`. -/
theorem add_commutator_eq_smul_of_affine {x y : A} {u v c : 𝕜}
    (h : x * y - y * x = u • x + v • y + c • 1) :
    (x + y) * (x * y - y * x) - (x * y - y * x) * (x + y) = (v - u) • (x * y - y * x) := by
  obtain ⟨hx, hy⟩ := commutator_eq_smul_of_affine h
  calc
    (x + y) * (x * y - y * x) - (x * y - y * x) * (x + y)
        = (x * (x * y - y * x) - (x * y - y * x) * x) +
            (y * (x * y - y * x) - (x * y - y * x) * y) := by noncomm_ring
    _ = (v - u) • (x * y - y * x) := by rw [hx, hy, ← add_smul, ← sub_eq_add_neg]

end AlgebraicCommutator

section BanachAlgebra
variable {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]

include 𝕜 in
private lemma exp_mul_exp_neg_eq_one (a : A) : exp a * exp (-a) = 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕜 A
  rw [← exp_add_of_commute (Commute.refl a).neg_right, add_neg_cancel, exp_zero]

include 𝕜 in
private lemma exp_neg_mul_exp_eq_one (a : A) : exp (-a) * exp a = 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕜 A
  rw [← exp_add_of_commute (Commute.refl a).neg_left, neg_add_cancel, exp_zero]

/-- **Unconditional quotient factorization for commutator eigenvectors.** Whenever
`[x, [x, y]] = v • [x, y]` and `[y, [x, y]] = (-u) • [x, y]`,
`exp x * exp y = exp (x + y) * exp (vbwBCHNum 𝕜 u v • [x, y])`. -/
theorem exp_mul_exp_eq_exp_add_mul_exp_vbwBCHNum {x y : A} {u v : 𝕜}
    (hx : x * (x * y - y * x) - (x * y - y * x) * x = v • (x * y - y * x))
    (hy : y * (x * y - y * x) - (x * y - y * x) * y = (-u) • (x * y - y * x)) :
    exp x * exp y = exp (x + y) * exp (vbwBCHNum 𝕜 u v • (x * y - y * x)) := by
  let : NormedAlgebra ℝ A := .restrictScalars ℝ 𝕜 A
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕜 A
  have : IsScalarTower ℝ 𝕜 A := .restrictScalars ℝ 𝕜 A
  set z : A := x * y - y * x
  have hxy_z : (x + y) * z - z * (x + y) = (v - u) • z := by
    rw [show (x + y) * z - z * (x + y) = (x * z - z * x) + (y * z - z * y) by noncomm_ring,
      hx, hy, ← add_smul, ← sub_eq_add_neg]
  let W : ℝ → A := fun s ↦ exp (-(s • (x + y))) * exp (s • x) * exp (s • y)
  let f : ℝ → 𝕜 := fun s ↦ (s : 𝕜) * exp ((s : 𝕜) * u) * oneSubExpNegDivSelf 𝕜 ((s : 𝕜) * v)
  have hf : Continuous f :=
    (RCLike.continuous_ofReal.mul
      (exp_continuous.comp (RCLike.continuous_ofReal.mul continuous_const))).mul
      (continuous_oneSubExpNegDivSelf_scalar.comp
        (RCLike.continuous_ofReal.mul continuous_const))
  have hW : ∀ s : ℝ, HasDerivAt W ((f s • z) * W s) s := fun s ↦ by
    have hA : HasDerivAt (fun r : ℝ ↦ exp (-(r • (x + y))))
        (exp (-(s • (x + y))) * (-(x + y))) s := by
      simpa only [← smul_neg] using hasDerivAt_exp_smul_const (-(x + y)) s
    have hstep : exp (s • x) * y * exp (-(s • x)) - y =
        ((s : 𝕜) * oneSubExpNegDivSelf 𝕜 (-((s : 𝕜) * v))) • z := by
      rw [(algebraMap_smul 𝕜 s x).symm, ← exp_continuousCommutator_apply_rclike (𝕜 := 𝕜)]
      have hs := exp_continuousCommutator_sub_one_apply_of_step (𝕜 := 𝕜)
        (x := x) (y := y) (z := z) (μ := v) (TauCeti.Lie.continuousCommutator_apply 𝕜 x y)
        (by simpa [TauCeti.Lie.continuousCommutator_apply] using hx) (s : 𝕜)
      simpa only [sub_apply, one_apply_eq_self] using hs
    have hconj : exp (-(s • (x + y))) * (exp (s • x) * y * exp (-(s • x)) - y) *
        exp (s • (x + y)) = f s • z := by
      rw [hstep, (algebraMap_smul 𝕜 s (x + y)).symm,
        ← exp_neg_continuousCommutator_apply (𝕜 := 𝕜), map_smul,
        exp_neg_continuousCommutator_apply_of_commutator_eq hxy_z (s : 𝕜), smul_smul]
      have hsc : exp (-((s : 𝕜) * (v - u))) * oneSubExpNegDivSelf 𝕜 (-((s : 𝕜) * v)) =
          exp ((s : 𝕜) * u) * oneSubExpNegDivSelf 𝕜 ((s : 𝕜) * v) := by
        rw [show -((s : 𝕜) * (v - u)) = (s : 𝕜) * u + -((s : 𝕜) * v) by ring,
          exp_add_scalar, mul_assoc, exp_neg_mul_oneSubExpNegDivSelf_neg]
      exact congrArg (· • z) (by dsimp only [f]; linear_combination (s : 𝕜) * hsc)
    refine ((hA.mul (hasDerivAt_exp_smul_const' x s)).mul
      (hasDerivAt_exp_smul_const' y s)).congr_deriv ?_
    dsimp only [W]
    calc
      (exp (-(s • (x + y))) * -(x + y) * exp (s • x) +
            exp (-(s • (x + y))) * (x * exp (s • x))) * exp (s • y) +
          exp (-(s • (x + y))) * exp (s • x) * (y * exp (s • y))
          = exp (-(s • (x + y))) *
              (exp (s • x) * y * (exp (-(s • x)) * exp (s • x)) - y * exp (s • x)) *
              exp (s • y) := by
            rw [exp_neg_mul_exp_eq_one (𝕜 := 𝕜) (s • x), mul_one]; noncomm_ring
      _ = exp (-(s • (x + y))) * (exp (s • x) * y * exp (-(s • x)) - y) *
            (exp (s • (x + y)) * exp (-(s • (x + y)))) * exp (s • x) * exp (s • y) := by
            rw [exp_mul_exp_neg_eq_one (𝕜 := 𝕜) (s • (x + y)), mul_one]; noncomm_ring
      _ = f s • z * (exp (-(s • (x + y))) * exp (s • x) * exp (s • y)) := by
            rw [← hconj]; noncomm_ring
  have hsol := TauCeti.eq_dysonSeriesLeft_mul (p := fun s ↦ f s • z)
    (hf.smul continuous_const) hW 1
  simp only [W, zero_smul, neg_zero, exp_zero, mul_one, one_smul] at hsol
  rw [dysonSeriesLeft_smul_const_eq_exp hf z 1,
    ← vbwBCHNum_eq_integral_oneSubExpNegDivSelf] at hsol
  rw [show exp x * exp y = exp (x + y) * (exp (-(x + y)) * exp x * exp y) by
    simp only [← mul_assoc, exp_mul_exp_neg_eq_one (𝕜 := 𝕜), one_mul], hsol]

/-- **Van-Brunt–Visser Baker–Campbell–Hausdorff formula.** If `[x, y] = u • x + v • y + c • 1`
and either `u = v` or `exp u ≠ exp v`, then
`exp x * exp y = exp (x + y + vbwBCHCoeff 𝕜 u v • [x, y])`. -/
theorem exp_mul_exp_eq_exp_vbwBCH {x y : A} {u v c : 𝕜}
    (h : x * y - y * x = u • x + v • y + c • 1) (hpole : u = v ∨ exp u ≠ exp v) :
    exp x * exp y = exp (x + y + vbwBCHCoeff 𝕜 u v • (x * y - y * x)) := by
  obtain ⟨hx, hy⟩ := commutator_eq_smul_of_affine h
  have hmul : vbwBCHCoeff 𝕜 u v * oneSubExpNegDivSelf 𝕜 (v - u) = vbwBCHNum 𝕜 u v := by
    rw [vbwBCHCoeff_def, div_mul_cancel₀ _ (oneSubExpNegDivSelf_ne_zero_iff.mpr hpole)]
  have hpert := exp_add_smul_eq_exp_mul_exp_of_commutator_eq
    (add_commutator_eq_smul_of_affine h) (vbwBCHCoeff 𝕜 u v)
  rw [hmul, ← exp_mul_exp_eq_exp_add_mul_exp_vbwBCHNum hx hy] at hpert
  exact hpert.symm

end BanachAlgebra

/-- **Unconditional real Van-Brunt–Visser formula:** over `ℝ`, `[x, y] = u • x + v • y + c • 1`
implies `exp x * exp y = exp (x + y + vbwBCHCoeff ℝ u v • [x, y])` for all `u, v, c : ℝ`. -/
theorem exp_mul_exp_eq_exp_vbwBCH_real {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {x y : A} {u v c : ℝ}
    (h : x * y - y * x = u • x + v • y + c • 1) :
    exp x * exp y = exp (x + y + vbwBCHCoeff ℝ u v • (x * y - y * x)) :=
  exp_mul_exp_eq_exp_vbwBCH h
    (oneSubExpNegDivSelf_ne_zero_iff.mp (oneSubExpNegDivSelf_real_pos (v - u)).ne')

end NormedSpace

namespace Matrix

open scoped Matrix.Norms.Operator

/-- Explicit exponential of any `2 × 2` upper-triangular rank-one matrix
`M = lam • E₀₀ + w • E₀₁` in `Matrix (Fin 2) (Fin 2) 𝕜`. -/
theorem exp_upperTriangular_rankOne {𝕜 : Type*} [RCLike 𝕜] (lam w : 𝕜) :
    let M : Matrix (Fin 2) (Fin 2) 𝕜 := lam • single 0 0 1 + w • single 0 1 1
    M ^ 2 = lam • M ∧ NormedSpace.exp M = 1 + oneSubExpNegDivSelf 𝕜 (-lam) • M ∧
      NormedSpace.exp M =
        Matrix.of ![![NormedSpace.exp lam, w * oneSubExpNegDivSelf 𝕜 (-lam)], ![0, 1]] := by
  dsimp only; set M : Matrix (Fin 2) (Fin 2) 𝕜 := lam • single 0 0 1 + w • single 0 1 1
  have hM2 : M ^ 2 = lam • M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, sq, Matrix.mul_apply, Matrix.single]
  have hpow (k : ℕ) : M ^ (k + 1) = lam ^ k • M := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, smul_mul_assoc, ← sq, hM2, smul_smul, ← pow_succ]
  have hexp_sum : NormedSpace.exp M = 1 + oneSubExpNegDivSelf 𝕜 (-lam) • M := by
    have hs := (summable_oneSubExpNegDivSelf (𝕂 := 𝕜) (-lam)).hasSum.smul_const M
    rw [← oneSubExpNegDivSelf_eq_tsum] at hs
    have htail : HasSum (fun k : ℕ ↦ ((k + 1).factorial⁻¹ : 𝕜) • M ^ (k + 1))
        (oneSubExpNegDivSelf 𝕜 (-lam) • M) :=
      hs.congr_fun fun k ↦ by rw [hpow k, smul_smul, neg_neg, smul_eq_mul]
    have hfull : HasSum (fun n : ℕ ↦ (n !⁻¹ : 𝕜) • M ^ n)
        (1 + oneSubExpNegDivSelf 𝕜 (-lam) • M) := by
      rw [← hasSum_nat_add_iff' 1]; simpa [Finset.sum_range_one] using htail
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) M).unique hfull
  refine ⟨hM2, hexp_sum, ?_⟩
  rw [hexp_sum]
  have hm := oneSubExpNegDivSelf_mul (𝕂 := 𝕜) (-lam); rw [neg_neg, mul_neg] at hm
  have h00 : 1 + oneSubExpNegDivSelf 𝕜 (-lam) * lam = NormedSpace.exp lam := by
    linear_combination -hm
  ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.single, h00, mul_comm _ w]

/-- **Upper-triangular `2 × 2` realization for arbitrary `(u, v) ∈ 𝕜²`:** `X = v • E₀₀ + b₁ • E₀₁`
and `Y = (-u) • E₀₀ + b₂ • E₀₁` satisfy `[X, Y] = u • X + v • Y`, the unconditional `vbwBCHNum`
factorization, the `vbwBCHCoeff` formula when `u = v ∨ exp u ≠ exp v`, and `[X, Y] ≠ 0` when
`(u, v) ≠ (0, 0)` for `b₁ = star u`, `b₂ = star v`. -/
theorem vbwBCH_upperTriangular_check {𝕜 : Type*} [RCLike 𝕜] (u v b₁ b₂ : 𝕜) :
    let X : Matrix (Fin 2) (Fin 2) 𝕜 := v • single 0 0 1 + b₁ • single 0 1 1
    let Y : Matrix (Fin 2) (Fin 2) 𝕜 := (-u) • single 0 0 1 + b₂ • single 0 1 1
    X * Y - Y * X = (u * b₁ + v * b₂) • single 0 1 1 ∧ X * Y - Y * X = u • X + v • Y ∧
      NormedSpace.exp X =
        Matrix.of ![![NormedSpace.exp v, b₁ * oneSubExpNegDivSelf 𝕜 (-v)], ![0, 1]] ∧
      NormedSpace.exp Y =
        Matrix.of ![![NormedSpace.exp (-u), b₂ * oneSubExpNegDivSelf 𝕜 u], ![0, 1]] ∧
      NormedSpace.exp X * NormedSpace.exp Y =
        NormedSpace.exp (X + Y) *
          NormedSpace.exp (NormedSpace.vbwBCHNum 𝕜 u v • (X * Y - Y * X)) ∧
      (u = v ∨ NormedSpace.exp u ≠ NormedSpace.exp v →
        NormedSpace.exp X * NormedSpace.exp Y =
          NormedSpace.exp (X + Y + NormedSpace.vbwBCHCoeff 𝕜 u v • (X * Y - Y * X))) ∧
      ((u, v) ≠ (0, 0) → b₁ = star u → b₂ = star v → X * Y - Y * X ≠ 0) := by
  dsimp only
  set X : Matrix (Fin 2) (Fin 2) 𝕜 := v • single 0 0 1 + b₁ • single 0 1 1
  set Y : Matrix (Fin 2) (Fin 2) 𝕜 := (-u) • single 0 0 1 + b₂ • single 0 1 1
  have hcomm_single : X * Y - Y * X = (u * b₁ + v * b₂) • single 0 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply, Matrix.single] <;> ring
  have hcomm_aff : X * Y - Y * X = u • X + v • Y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply, Matrix.single] <;> ring
  have haff : X * Y - Y * X = u • X + v • Y + (0 : 𝕜) • 1 := by
    simpa only [zero_smul, add_zero] using hcomm_aff
  obtain ⟨hx, hy⟩ := NormedSpace.commutator_eq_smul_of_affine haff
  refine ⟨hcomm_single, hcomm_aff, (exp_upperTriangular_rankOne v b₁).2.2,
    by simpa only [neg_neg] using (exp_upperTriangular_rankOne (-u) b₂).2.2,
    NormedSpace.exp_mul_exp_eq_exp_add_mul_exp_vbwBCHNum hx hy,
    NormedSpace.exp_mul_exp_eq_exp_vbwBCH haff, fun huv hb₁ hb₂ h0 ↦ ?_⟩
  have h01 := congrFun (congrFun h0 0) 1; rw [hcomm_single] at h01
  simp only [Matrix.single, hb₁, hb₂, RCLike.star_def, RCLike.mul_conj] at h01
  have hre : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 0 := by
    simpa only [← RCLike.ofReal_pow, ← RCLike.ofReal_add, RCLike.ofReal_re, RCLike.zero_re]
      using congrArg RCLike.re (show (‖u‖ ^ 2 + ‖v‖ ^ 2 : 𝕜) = 0 by simpa using h01)
  exact huv (Prod.ext
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖])))
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]))))

/-- **Exact complex pole obstruction at `(u, v) = (0, 2πi)` in `M₂(ℂ)`:** `X = (2πi) • E₀₀` and
`Y = E₀₁` satisfy `[X, Y] = (0 : ℂ) • X + (2πi) • Y ≠ 0` and
`∀ α : ℂ, exp (X + Y + α • [X, Y]) = 1 ≠ exp X * exp Y`, proving sharpness of
`u = v ∨ exp u ≠ exp v`. -/
theorem complex_vbw_pole_obstruction :
    let X : Matrix (Fin 2) (Fin 2) ℂ := (2 * Real.pi * Complex.I) • single 0 0 1
    let Y : Matrix (Fin 2) (Fin 2) ℂ := single 0 1 1
    X * Y - Y * X = (2 * Real.pi * Complex.I) • single 0 1 1 ∧
      X * Y - Y * X = (0 : ℂ) • X + (2 * Real.pi * Complex.I) • Y ∧
      X * Y - Y * X ≠ 0 ∧ NormedSpace.exp X = 1 ∧ NormedSpace.exp Y = 1 + single 0 1 1 ∧
      NormedSpace.exp X * NormedSpace.exp Y = 1 + single 0 1 1 ∧
      ∀ α : ℂ, NormedSpace.exp (X + Y + α • (X * Y - Y * X)) = 1 ∧
        NormedSpace.exp (X + Y + α • (X * Y - Y * X)) ≠
          NormedSpace.exp X * NormedSpace.exp Y := by
  dsimp only
  set w : ℂ := 2 * Real.pi * Complex.I
  set X : Matrix (Fin 2) (Fin 2) ℂ := w • single 0 0 1
  set Y : Matrix (Fin 2) (Fin 2) ℂ := single 0 1 1
  have hw_ne : w ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hexp_w : NormedSpace.exp w = 1 := Complex.exp_eq_exp_ℂ ▸ Complex.exp_two_pi_mul_I
  have hphi_neg_w : oneSubExpNegDivSelf ℂ (-w) = 0 := mul_left_cancel₀ (neg_ne_zero.mpr hw_ne)
    (by rw [mul_oneSubExpNegDivSelf, neg_neg, hexp_w, sub_self, mul_zero])
  have hcomm_single : X * Y - Y * X = w • single 0 1 1 := by simp [X, Y]
  have hcomm_ne : X * Y - Y * X ≠ 0 := fun h0 ↦ hw_ne <| by
    have h01 := congrFun (congrFun h0 0) 1; rw [hcomm_single] at h01; simpa [single] using h01
  have hexpX : NormedSpace.exp X = 1 := by
    simpa [hphi_neg_w, X] using (exp_upperTriangular_rankOne w (0 : ℂ)).2.1
  have hexpY : NormedSpace.exp Y = 1 + single 0 1 1 := by
    simpa [Y] using (exp_upperTriangular_rankOne (0 : ℂ) (1 : ℂ)).2.1
  have hexpXY_prod : NormedSpace.exp X * NormedSpace.exp Y = 1 + single 0 1 1 := by
    rw [hexpX, hexpY, one_mul]
  refine ⟨hcomm_single, by simp [X, Y], hcomm_ne, hexpX, hexpY, hexpXY_prod, fun α ↦ ?_⟩
  have hM : X + Y + α • (X * Y - Y * X) = w • single 0 0 1 + (1 + α * w) • single 0 1 1 := by
    rw [hcomm_single, smul_smul]; ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, single]
  have hexpM : NormedSpace.exp (X + Y + α • (X * Y - Y * X)) = 1 := by
    rw [hM, (exp_upperTriangular_rankOne w (1 + α * w)).2.1, hphi_neg_w, zero_smul, add_zero]
  refine ⟨hexpM, fun hEq ↦ ?_⟩
  rw [hexpM, hexpXY_prod] at hEq
  have h01 := congrFun (congrFun hEq 0) 1; simp [Matrix.single] at h01

end Matrix

end
