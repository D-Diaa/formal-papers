module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Boundary-Shifted Jacobi Integrals, Gradshteyn–Ryzhik 7.391, and Shifted Orthogonality

Develops real weighted interval integrals on `[-1, 1]` for the classical Jacobi polynomials
`Polynomial.jacobiPoly ℝ α β n` against boundary-shifted Jacobi weights
`(1 - x) ^ α * (1 + x) ^ (β - 1)` (`-1 < α`, `0 < β`) and parameter-shifted Jacobi weights
`(1 - x) ^ α * (1 + x) ^ (β + s - 1)` (`-1 < α`, `-1 < β`, `1 ≤ s`):

1. **Boundary-shifted integrability**: interval integrability on `[-1, 1]` of
   `(1 - x) ^ α * (1 + x) ^ (β - 1) * P_n^{(α, β)}(x)` and
   `(1 - x) ^ α * (1 + x) ^ (β - 1) * (P_n^{(α, β)}(x)) ^ 2` for `-1 < α` and `0 < β`.
2. **Exact boundary-shifted moment and Gradshteyn–Ryzhik 7.391 squared norm**: closed-form
   Gamma evaluations
   `∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ (β - 1) * P_n^{(α, β)}(x) =
     (-1) ^ n * 2 ^ (α + β) * Γ(n + α + 1) * Γ(β) / Γ(n + α + β + 1)`
   via Szegő's `β`-parameter shift recurrence, and the Gradshteyn–Ryzhik 7.391 identity
   `∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ (β - 1) * (P_n^{(α, β)}(x)) ^ 2 =
     (2 ^ (α + β) / β) * Γ(n + α + 1) * Γ(n + β + 1) / (n ! * Γ(n + α + β + 1))`
   by dividing `P_n^{(α, β)}(X) - P_n^{(α, β)}(-1)` by `X + 1`.
3. **Shifted-weight orthogonality**: vanishing of
   `∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ (β + s - 1) *
     P_m^{(α, β + 2s)}(x) * P_{m + s}^{(α, β)}(x)`
   for `-1 < α`, `-1 < β`, `m : ℕ`, and `1 ≤ s`.
4. **Concrete evaluations and endpoint sharpness**: explicit values at `(α, β, n) = (0, 1, 1)`,
   `(α, β, n) = (-1 / 2, 1 / 2, 0)`, and `(α, β, m, s) = (0, 0, 0, 1)`, nonvanishing at
   `s = 0`, and failure of interval integrability at the boundary `β = 0`.

## Main declarations

* `Polynomial.intervalIntegrable_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi`,
  `Polynomial.intervalIntegrable_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi_sq`:
  interval integrability of linear and squared Jacobi integrands against the boundary-shifted
  weight `(1 - x) ^ α * (1 + x) ^ (β - 1)`.
* `Polynomial.integral_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi`: exact evaluation of the
  boundary-shifted first moment of `jacobiPoly ℝ α β n` on `[-1, 1]`.
* `Polynomial.integral_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi_sq`: Gradshteyn–Ryzhik
  7.391 squared `L²` integral of `jacobiPoly ℝ α β n` against `(1 - x) ^ α * (1 + x) ^ (β - 1)`.
* `Polynomial.integral_one_sub_rpow_mul_one_add_rpow_jacobi_shift_eq_zero`: orthogonality of
  `jacobiPoly ℝ α (β + 2 * s) m` and `jacobiPoly ℝ α β (m + s)` against
  `(1 - x) ^ α * (1 + x) ^ (β + s - 1)` for `1 ≤ s`.
* `Polynomial.integral_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi_zero_one_one`,
  `Polynomial.integral_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi_sq_zero_one_one`,
  `Polynomial.integral_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi_neg_half_half_zero`,
  `Polynomial.integral_one_sub_rpow_mul_one_add_rpow_jacobi_shift_zero_one`,
  `Polynomial.integral_one_sub_rpow_mul_one_add_rpow_jacobi_shift_zero_step_ne`,
  `Polynomial.not_intervalIntegrable_jacobiWeight_sub_one_zero`,
  `Polynomial.not_intervalIntegrable_jacobiWeight_sub_one_zero_sq`: concrete positive evaluations
  and sharpness witnesses at `s = 0` and `β = 0`.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped Nat

namespace Polynomial

section Helpers

private lemma beta_eq_gamma_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb,
    Complex.betaIntegral_eq_Gamma_mul_div a b (by simpa) (by simpa),
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  norm_cast

private lemma ring_choose_add_eq_gamma {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    Ring.choose (β + n) n =
      Real.Gamma (n + β + 1) / ((n ! : ℝ) * β * Real.Gamma β) := by
  have hreg : ∀ k : ℕ, β + 1 ≠ -(k : ℝ) := fun k hk ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 : (n ! : ℝ) * Ring.choose ((β + 1) + n - 1) n = (ascPochhammer ℝ n).eval (β + 1) := by
    have hns : (n ! : ℝ) * Ring.multichoose (β + 1) n = (ascPochhammer ℕ n).smeval (β + 1) := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (β + 1) n
    rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at hns
  have h2 : Real.Gamma ((β + 1) + n) / Real.Gamma (β + 1) = (ascPochhammer ℝ n).eval (β + 1) :=
    Real.Gamma_add_nat_div_Gamma_eq (β + 1) hreg
  have harg1 : (β + 1) + (n : ℝ) - 1 = β + n := by ring
  have harg2 : (β + 1) + (n : ℝ) = n + β + 1 := by ring
  rw [harg1] at h1
  rw [harg2, Real.Gamma_add_one hβ.ne'] at h2
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hΓ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hprod : (n ! : ℝ) * Ring.choose (β + n) n =
      Real.Gamma (n + β + 1) / (β * Real.Gamma β) := by
    rw [h1, ← h2]
  field_simp [hfac, hβ.ne', hΓ] at hprod ⊢
  linear_combination hprod

private lemma not_intervalIntegrable_jacobiWeight_sub_one_zero_of_ne
    (α : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1)) (hf0 : f (-1) ≠ 0) :
    ¬ IntervalIntegrable (fun x : ℝ ↦
      (1 - x) ^ α * (1 + x) ^ ((0 : ℝ) - 1) * f x) volume (-1) 1 := by
  intro hint
  have hcwa := hf.continuousWithinAt (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1)
  rcases Metric.continuousWithinAt_iff.mp hcwa (|f (-1)| / 2)
    (half_pos (abs_pos.mpr hf0)) with ⟨δ, hδ, hball⟩
  set b : ℝ := min 0 (-1 + δ / 2)
  have hb_gt : -1 < b := lt_min (by norm_num) (by linarith)
  have hb_le0 : b ≤ 0 := min_le_left _ _
  have hb_leδ : b ≤ -1 + δ / 2 := min_le_right _ _
  have hsub : Set.uIcc (-1 : ℝ) b ⊆ Set.uIcc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le hb_gt.le, Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc_right (by linarith)
  have hsub1 : Set.Icc (-1 : ℝ) b ⊆ Set.Icc (-1 : ℝ) 1 :=
    Set.Icc_subset_Icc_right (by linarith)
  have hf_ne : ∀ x ∈ Set.Icc (-1 : ℝ) b, f x ≠ 0 := by
    intro x hx hfx0
    have hdist : dist x (-1 : ℝ) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]
    have hlt := hball (hsub1 hx) hdist
    rw [hfx0, Real.dist_eq, zero_sub, abs_neg] at hlt
    linarith [abs_pos.mpr hf0]
  have hg_cont : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ (-α) * (f x)⁻¹) (Set.uIcc (-1) b) := by
    rw [Set.uIcc_of_le hb_gt.le]
    refine ((continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
      Or.inl (by linarith [hx.2] : (1 : ℝ) - x ≠ 0)).mul ((hf.mono hsub1).inv₀ hf_ne)
  have hmul := (hint.mono_set hsub).mul_continuousOn hg_cont
  have hcongr : Set.EqOn
      (fun x : ℝ ↦ ((1 - x) ^ α * (1 + x) ^ ((0 : ℝ) - 1) * f x) *
        ((1 - x) ^ (-α) * (f x)⁻¹))
      (fun x : ℝ ↦ (x - (-1 : ℝ))⁻¹)
      (Set.uIoc (-1 : ℝ) b) := by
    intro x hx
    rw [Set.uIoc_of_le hb_gt.le] at hx
    have hxIcc : x ∈ Set.Icc (-1 : ℝ) b := ⟨hx.1.le, hx.2⟩
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hr1 : (1 - x) ^ α * (1 - x) ^ (-α) = 1 := by
      rw [← Real.rpow_add h1x, add_neg_cancel, Real.rpow_zero]
    have hr2 : (1 + x) ^ ((0 : ℝ) - 1) = (x - (-1 : ℝ))⁻¹ := by
      rw [zero_sub, Real.rpow_neg_one, show (1 : ℝ) + x = x - (-1 : ℝ) by ring]
    calc ((1 - x) ^ α * (1 + x) ^ ((0 : ℝ) - 1) * f x) * ((1 - x) ^ (-α) * (f x)⁻¹)
        = ((1 - x) ^ α * (1 - x) ^ (-α)) * (1 + x) ^ ((0 : ℝ) - 1) * (f x * (f x)⁻¹) := by ring
      _ = 1 * (x - (-1 : ℝ))⁻¹ * 1 := by rw [hr1, hr2, mul_inv_cancel₀ (hf_ne x hxIcc)]
      _ = (x - (-1 : ℝ))⁻¹ := by ring
  have hinv := (intervalIntegrable_sub_inv_iff (a := (-1 : ℝ)) (b := b) (c := -1)).mp
    (hmul.congr hcongr)
  rcases hinv with heq | hnot
  · exact hb_gt.ne heq
  · exact hnot Set.left_mem_uIcc

end Helpers

section BoundaryShiftIntegrals

/-- Interval integrability on `[-1, 1]` of `(1 - x) ^ α * (1 + x) ^ (β - 1) * P_n^{(α, β)}(x)`
for `-1 < α` and `0 < β`. -/
theorem intervalIntegrable_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi
    {α β : ℝ} (hα : -1 < α) (hβ : 0 < β) (n : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ (β - 1) *
      (jacobiPoly ℝ α β n).eval x) volume (-1) 1 :=
  intervalIntegrable_jacobiWeight_mul hα (by linarith)
    (jacobiPoly ℝ α β n).continuous.continuousOn

/-- Interval integrability on `[-1, 1]` of
`(1 - x) ^ α * (1 + x) ^ (β - 1) * (P_n^{(α, β)}(x)) ^ 2` for `-1 < α` and `0 < β`. -/
theorem intervalIntegrable_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi_sq
    {α β : ℝ} (hα : -1 < α) (hβ : 0 < β) (n : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ (β - 1) *
      ((jacobiPoly ℝ α β n).eval x) ^ 2) volume (-1) 1 :=
  intervalIntegrable_jacobiWeight_mul hα (by linarith)
    ((jacobiPoly ℝ α β n).continuous.pow 2).continuousOn

/-- Exact boundary-shifted Jacobi moment integral on `[-1, 1]` for `-1 < α` and `0 < β`:
`∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ (β - 1) * P_n^{(α, β)}(x) =
  (-1) ^ n * 2 ^ (α + β) * Γ(n + α + 1) * Γ(β) / Γ(n + α + β + 1)`. -/
theorem integral_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi
    {α β : ℝ} (hα : -1 < α) (hβ : 0 < β) (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ (β - 1) * (jacobiPoly ℝ α β n).eval x =
      (-1 : ℝ) ^ n * 2 ^ (α + β) *
        (Real.Gamma (n + α + 1) * Real.Gamma β / Real.Gamma (n + α + β + 1)) := by
  induction n with
  | zero =>
    have h0 : (fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ (β - 1) * (jacobiPoly ℝ α β 0).eval x) =
        (fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ (β - 1) *
          ((jacobiPoly ℝ α (β - 1) 0).eval x) ^ 2) := by
      ext x; simp [jacobiPoly_zero]
    rw [h0, integral_jacobiPoly_zero_sq hα (by linarith),
      beta_eq_gamma_div (by linarith) (by linarith)]
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add]
    ring_nf
  | succ n ih =>
    have hshift := jacobiPoly_param_shift_beta_cleared ℝ α β n
    have hcomb : (fun x : ℝ ↦ (2 * ((n : ℝ) + 1) + α + β) *
        ((1 - x) ^ α * (1 + x) ^ (β - 1) * (1 : ℝ[X]).eval x *
          (jacobiPoly ℝ α (β - 1) (n + 1)).eval x)) =
        (fun x : ℝ ↦ ((n : ℝ) + 1 + α + β) *
            ((1 - x) ^ α * (1 + x) ^ (β - 1) * (jacobiPoly ℝ α β (n + 1)).eval x) +
          ((n : ℝ) + 1 + α) *
            ((1 - x) ^ α * (1 + x) ^ (β - 1) * (jacobiPoly ℝ α β n).eval x)) := by
      ext x
      have hev := congrArg (eval x) hshift
      simp only [eval_add, eval_mul, eval_C] at hev
      simp only [eval_one, mul_one]
      linear_combination (1 - x) ^ α * (1 + x) ^ (β - 1) * hev
    have hintL : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ (β - 1) *
        (1 : ℝ[X]).eval x * (jacobiPoly ℝ α (β - 1) (n + 1)).eval x) volume (-1) 1 := by
      simpa [mul_assoc] using intervalIntegrable_jacobiWeight_mul hα (by linarith : -1 < β - 1)
        ((1 : ℝ[X]).continuous.mul (jacobiPoly ℝ α (β - 1) (n + 1)).continuous).continuousOn
    have hint1 := (intervalIntegrable_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi
      hα hβ (n + 1)).const_mul ((n : ℝ) + 1 + α + β)
    have hint0 := (intervalIntegrable_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi
      hα hβ n).const_mul ((n : ℝ) + 1 + α)
    have hint_eq := congrArg (fun f : ℝ → ℝ ↦ ∫ x in (-1 : ℝ)..1, f x) hcomb
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint0,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_eq
    have hdeg1 : (1 : ℝ[X]).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_one]; exact WithBot.coe_lt_coe.mpr (Nat.succ_pos n)
    have horth := integral_jacobiWeight_mul_poly_eq_zero hα (by linarith : -1 < β - 1) (n + 1) hdeg1
    rw [horth, mul_zero, ih] at hint_eq
    have hden1 : (n : ℝ) + 1 + α + β ≠ 0 := by linarith
    have hden2 : (n : ℝ) + α + 1 ≠ 0 := by linarith
    have hΓ1 : Real.Gamma (((n + 1 : ℕ) : ℝ) + α + 1) =
        ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + α + 1) := by
      rw [Nat.cast_succ, show (n : ℝ) + 1 + α + 1 = ((n : ℝ) + α + 1) + 1 by ring,
        Real.Gamma_add_one hden2]
    have hΓ2 : Real.Gamma (((n + 1 : ℕ) : ℝ) + α + β + 1) =
        ((n : ℝ) + 1 + α + β) * Real.Gamma ((n : ℝ) + α + β + 1) := by
      rw [Nat.cast_succ, show (n : ℝ) + 1 + α + β + 1 = ((n : ℝ) + 1 + α + β) + 1 by ring,
        Real.Gamma_add_one hden1, show (n : ℝ) + 1 + α + β = (n : ℝ) + α + β + 1 by ring]
    have hΓne : Real.Gamma ((n : ℝ) + α + β + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hΓ1, hΓ2, pow_succ']
    apply mul_left_cancel₀ hden1
    have hmul : ((n : ℝ) + 1 + α + β) *
        (∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ (β - 1) *
          (jacobiPoly ℝ α β (n + 1)).eval x) =
        -((n : ℝ) + 1 + α) * ((-1 : ℝ) ^ n * 2 ^ (α + β) *
          (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma β /
            Real.Gamma ((n : ℝ) + α + β + 1))) := by
      linear_combination hint_eq.symm
    rw [hmul]
    field_simp [hden1, hΓne]
    ring

/-- **Gradshteyn–Ryzhik 7.391 boundary-shifted squared Jacobi norm** on `[-1, 1]` for `-1 < α`
and `0 < β`:
`∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ (β - 1) * (P_n^{(α, β)}(x)) ^ 2 =
  (2 ^ (α + β) / β) * Γ(n + α + 1) * Γ(n + β + 1) / (n ! * Γ(n + α + β + 1))`. -/
theorem integral_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi_sq
    {α β : ℝ} (hα : -1 < α) (hβ : 0 < β) (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ (β - 1) * ((jacobiPoly ℝ α β n).eval x) ^ 2 =
      2 ^ (α + β) / β *
        (Real.Gamma (n + α + 1) * Real.Gamma (n + β + 1) /
          ((n ! : ℝ) * Real.Gamma (n + α + β + 1))) := by
  set P := jacobiPoly ℝ α β n
  have hdvd : (X + 1 : ℝ[X]) ∣ (P - C (P.eval (-1))) := by
    have hX : (X + 1 : ℝ[X]) = X - C (-1 : ℝ) := by simp [sub_eq_add_neg]
    rw [hX, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
  rcases hdvd with ⟨Q, hQ⟩
  have hP_eq : P = C (P.eval (-1)) + (X + 1) * Q := by linear_combination hQ
  have hQ_deg : Q.degree < (n : WithBot ℕ) := by
    by_cases hQ0 : Q = 0
    · rw [hQ0, degree_zero]; exact WithBot.bot_lt_coe n
    · have hX1 : (X + 1 : ℝ[X]) = X - C (-1) := by simp
      have h1 : (X + 1 : ℝ[X]) ≠ 0 := by rw [hX1]; exact X_sub_C_ne_zero (-1)
      have hdeg1 : (X + 1 : ℝ[X]).natDegree = 1 := by rw [hX1, natDegree_X_sub_C]
      have hmul : ((X + 1) * Q).natDegree = 1 + Q.natDegree := by
        rw [natDegree_mul h1 hQ0, hdeg1]
      have hsub : ((X + 1) * Q).natDegree = P.natDegree := by
        rw [← hQ, natDegree_sub_C]
      have hle : P.natDegree ≤ n := natDegree_jacobiPoly_le ℝ α β n
      have hQlt : Q.natDegree < n := by omega
      rw [degree_eq_natDegree hQ0]
      exact WithBot.coe_lt_coe.mpr hQlt
  have hcongr : ∀ᵐ x ∂volume, x ∈ Set.uIoc (-1 : ℝ) 1 →
      (1 - x) ^ α * (1 + x) ^ (β - 1) * (P.eval x) ^ 2 =
        P.eval (-1) * ((1 - x) ^ α * (1 + x) ^ (β - 1) * P.eval x) +
          (1 - x) ^ α * (1 + x) ^ β * Q.eval x * P.eval x := by
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hrpow : (1 + x) ^ (β - 1) * (1 + x) = (1 + x) ^ β := by
      rw [← Real.rpow_add_one hx1.ne', sub_add_cancel]
    have hPx : P.eval x = P.eval (-1) + (1 + x) * Q.eval x := by
      have hev := congrArg (eval x) hP_eq
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_one] at hev
      linear_combination hev
    calc (1 - x) ^ α * (1 + x) ^ (β - 1) * (P.eval x) ^ 2
        = (1 - x) ^ α * (1 + x) ^ (β - 1) * (P.eval (-1) + (1 + x) * Q.eval x) * P.eval x := by
            rw [hPx]; ring
      _ = P.eval (-1) * ((1 - x) ^ α * (1 + x) ^ (β - 1) * P.eval x) +
            (1 - x) ^ α * ((1 + x) ^ (β - 1) * (1 + x)) * Q.eval x * P.eval x := by ring
      _ = _ := by rw [hrpow]
  have hint1 := (intervalIntegrable_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi
    hα hβ n).const_mul (P.eval (-1))
  have hint2 : IntervalIntegrable (fun x : ℝ ↦
      (1 - x) ^ α * (1 + x) ^ β * Q.eval x * P.eval x) volume (-1) 1 := by
    simpa [mul_assoc] using intervalIntegrable_jacobiWeight_mul hα (by linarith : -1 < β)
      (Q.continuous.mul P.continuous).continuousOn
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul,
    integral_jacobiWeight_mul_poly_eq_zero hα (by linarith : -1 < β) n hQ_deg, add_zero,
    integral_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi hα hβ n]
  have hPm1 : P.eval (-1) = (-1 : ℝ) ^ n *
      (Real.Gamma (n + β + 1) / ((n ! : ℝ) * β * Real.Gamma β)) := by
    dsimp only [P]
    rw [eval_neg_one_jacobiPoly, ring_choose_add_eq_gamma hβ n]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hΓβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hΓsum : Real.Gamma ((n : ℝ) + α + β + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [hPm1]
  calc (-1 : ℝ) ^ n * (Real.Gamma (n + β + 1) / ((n ! : ℝ) * β * Real.Gamma β)) *
        ((-1 : ℝ) ^ n * 2 ^ (α + β) *
          (Real.Gamma (n + α + 1) * Real.Gamma β / Real.Gamma (n + α + β + 1)))
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
          (Real.Gamma (n + β + 1) / ((n ! : ℝ) * β * Real.Gamma β)) *
          (2 ^ (α + β) * (Real.Gamma (n + α + 1) * Real.Gamma β / Real.Gamma (n + α + β + 1))) := by
          ring
    _ = 1 * (Real.Gamma (n + β + 1) / ((n ! : ℝ) * β * Real.Gamma β)) *
          (2 ^ (α + β) * (Real.Gamma (n + α + 1) * Real.Gamma β / Real.Gamma (n + α + β + 1))) := by
          rw [hsign]
    _ = _ := by field_simp [hβ.ne', hfac, hΓβ, hΓsum]

/-- Shifted-weight orthogonality on `[-1, 1]`: for `-1 < α`, `-1 < β`, `m : ℕ`, and `1 ≤ s`,
`∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ (β + s - 1) *
  P_m^{(α, β + 2s)}(x) * P_{m + s}^{(α, β)}(x) = 0`. -/
theorem integral_one_sub_rpow_mul_one_add_rpow_jacobi_shift_eq_zero
    {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {m s : ℕ} (hs : 1 ≤ s) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ (β + (s : ℝ) - 1) *
        (jacobiPoly ℝ α (β + 2 * (s : ℝ)) m).eval x *
        (jacobiPoly ℝ α β (m + s)).eval x = 0 := by
  let Q : ℝ[X] := (X + 1) ^ (s - 1) * jacobiPoly ℝ α (β + 2 * (s : ℝ)) m
  have hQ_deg : Q.degree < ((m + s : ℕ) : WithBot ℕ) := by
    have h1 : (X + 1 : ℝ[X]).degree ≤ 1 := by
      rw [show (X + 1 : ℝ[X]) = X - C (-1) by simp]
      exact degree_X_sub_C_le (-1)
    have hpow : ((X + 1 : ℝ[X]) ^ (s - 1)).degree ≤ ((s - 1 : ℕ) : WithBot ℕ) := by
      simpa using (degree_pow_le (X + 1 : ℝ[X]) (s - 1)).trans (nsmul_le_nsmul_right h1 (s - 1))
    have hmul := (degree_mul_le ((X + 1 : ℝ[X]) ^ (s - 1))
      (jacobiPoly ℝ α (β + 2 * (s : ℝ)) m)).trans
      (add_le_add hpow (degree_jacobiPoly_le ℝ α (β + 2 * (s : ℝ)) m))
    have hlt_nat : s - 1 + m < m + s := by omega
    have hlt : ((s - 1 : ℕ) : WithBot ℕ) + (m : WithBot ℕ) < ((m + s : ℕ) : WithBot ℕ) := by
      rw [← Nat.cast_add]
      exact WithBot.coe_lt_coe.mpr hlt_nat
    exact lt_of_le_of_lt hmul hlt
  have hcongr : ∀ᵐ x ∂volume, x ∈ Set.uIoc (-1 : ℝ) 1 →
      (1 - x) ^ α * (1 + x) ^ (β + (s : ℝ) - 1) *
        (jacobiPoly ℝ α (β + 2 * (s : ℝ)) m).eval x * (jacobiPoly ℝ α β (m + s)).eval x =
        (1 - x) ^ α * (1 + x) ^ β * Q.eval x * (jacobiPoly ℝ α β (m + s)).eval x := by
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hexp : β + (s : ℝ) - 1 = β + ((s - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hs]; push_cast; ring
    rw [hexp, Real.rpow_add hx1, Real.rpow_natCast]
    simp only [Q, eval_mul, eval_pow, eval_add, eval_X, eval_one, add_comm x 1]
    ring
  rw [intervalIntegral.integral_congr_ae hcongr]
  exact integral_jacobiWeight_mul_poly_eq_zero hα hβ (m + s) hQ_deg

end BoundaryShiftIntegrals

section Witnesses

/-- Concrete boundary-shifted first moment at `(α, β, n) = (0, 1, 1)` equals `-1`. -/
theorem integral_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi_zero_one_one :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ (0 : ℝ) * (1 + x) ^ ((1 : ℝ) - 1) *
      (jacobiPoly ℝ 0 1 1).eval x = -1 := by
  rw [integral_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi (by norm_num) (by norm_num) 1]
  norm_num [Real.Gamma_nat_eq_factorial, show (1 : ℝ) + 0 + 1 = 2 by norm_num,
    show (1 : ℝ) + 0 + 1 + 1 = 3 by norm_num]

/-- Concrete Gradshteyn–Ryzhik 7.391 squared norm at `(α, β, n) = (0, 1, 1)` equals `2`. -/
theorem integral_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi_sq_zero_one_one :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ (0 : ℝ) * (1 + x) ^ ((1 : ℝ) - 1) *
      ((jacobiPoly ℝ 0 1 1).eval x) ^ 2 = 2 := by
  rw [integral_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi_sq (by norm_num) (by norm_num) 1]
  norm_num [Real.Gamma_nat_eq_factorial, show (1 : ℝ) + 0 + 1 = 2 by norm_num,
    show (1 : ℝ) + 1 + 1 = 3 by norm_num, show (1 : ℝ) + 0 + 1 + 1 = 3 by norm_num]

/-- Concrete arcsine-weight boundary-shifted moment at `(α, β, n) = (-1 / 2, 1 / 2, 0)` equals
`π`. -/
theorem integral_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi_neg_half_half_zero :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ (-(1 / 2 : ℝ)) * (1 + x) ^ ((1 / 2 : ℝ) - 1) *
      (jacobiPoly ℝ (-(1 / 2)) (1 / 2) 0).eval x = Real.pi := by
  rw [integral_one_sub_rpow_mul_one_add_rpow_sub_one_mul_jacobi (by norm_num) (by norm_num) 0]
  norm_num [Real.Gamma_one_half_eq, Real.Gamma_one]
  exact Real.mul_self_sqrt Real.pi_pos.le

/-- Concrete shifted-weight orthogonality witness at `(α, β, m, s) = (0, 0, 0, 1)`. -/
theorem integral_one_sub_rpow_mul_one_add_rpow_jacobi_shift_zero_one :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ (0 : ℝ) * (1 + x) ^ ((0 : ℝ) + (1 : ℕ) - 1) *
      (jacobiPoly ℝ 0 (0 + 2 * (1 : ℕ)) 0).eval x *
      (jacobiPoly ℝ 0 0 (0 + 1)).eval x = 0 :=
  integral_one_sub_rpow_mul_one_add_rpow_jacobi_shift_eq_zero (by norm_num) (by norm_num) le_rfl

/-- Sharpness of `1 ≤ s` in shifted-weight orthogonality: at `(α, β, m, s) = (0, 1, 0, 0)`, the
integral equals `2 ≠ 0`. -/
theorem integral_one_sub_rpow_mul_one_add_rpow_jacobi_shift_zero_step_ne :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ (0 : ℝ) * (1 + x) ^ ((1 : ℝ) + (0 : ℕ) - 1) *
      (jacobiPoly ℝ 0 (1 + 2 * (0 : ℕ)) 0).eval x *
      (jacobiPoly ℝ 0 1 (0 + 0)).eval x ≠ 0 := by
  simp [jacobiPoly_zero]

/-- Sharpness of `0 < β`: at `β = 0`, the boundary-shifted linear integrand fails to be interval
integrable on `[-1, 1]` for every `α : ℝ` and `n : ℕ`. -/
theorem not_intervalIntegrable_jacobiWeight_sub_one_zero (α : ℝ) (n : ℕ) :
    ¬ IntervalIntegrable (fun x : ℝ ↦
      (1 - x) ^ α * (1 + x) ^ ((0 : ℝ) - 1) * (jacobiPoly ℝ α 0 n).eval x) volume (-1) 1 := by
  refine not_intervalIntegrable_jacobiWeight_sub_one_zero_of_ne α
    (jacobiPoly ℝ α 0 n).continuous.continuousOn ?_
  rw [eval_neg_one_jacobiPoly, zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one,
    mul_one]
  exact pow_ne_zero n (by norm_num)

/-- Sharpness of `0 < β`: at `β = 0`, the boundary-shifted squared integrand fails to be interval
integrable on `[-1, 1]` for every `α : ℝ` and `n : ℕ`. -/
theorem not_intervalIntegrable_jacobiWeight_sub_one_zero_sq (α : ℝ) (n : ℕ) :
    ¬ IntervalIntegrable (fun x : ℝ ↦
      (1 - x) ^ α * (1 + x) ^ ((0 : ℝ) - 1) * ((jacobiPoly ℝ α 0 n).eval x) ^ 2)
      volume (-1) 1 := by
  refine not_intervalIntegrable_jacobiWeight_sub_one_zero_of_ne α
    ((jacobiPoly ℝ α 0 n).continuous.pow 2).continuousOn ?_
  rw [eval_neg_one_jacobiPoly, zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one,
    mul_one]
  exact pow_ne_zero 2 (pow_ne_zero n (by norm_num))

end Witnesses

end Polynomial
