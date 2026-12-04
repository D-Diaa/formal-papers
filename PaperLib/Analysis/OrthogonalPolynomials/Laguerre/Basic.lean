module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Generalized Laguerre Polynomials: Recurrence Identities and Real Orthogonality

Extends `PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre` (`Polynomial.genLaguerre K α n`)
with additional coefficient accessors, the Pascal parameter-shift and three-term recurrence
identities, and real Gamma-weight `L²` orthogonality and exact squared norms on `(0, ∞)` against
`x ^ α * exp (-x)` for `-1 < α`.

## Main declarations

* `Polynomial.coeff_genLaguerre_of_le`, `Polynomial.coeff_genLaguerre_of_lt`,
  `Polynomial.coeff_genLaguerre_self`, `Polynomial.coeff_genLaguerre_zero`,
  `Polynomial.genLaguerre_zero_eq_laguerre`.
* `Polynomial.genLaguerre_succ_eq_sub`, `Polynomial.X_mul_derivative_genLaguerre_succ`,
  `Polynomial.genLaguerre_mul_add_two`, `Polynomial.genLaguerre_mul_succ_of_one_le`.
* `Polynomial.integrableOn_poly_mul_laguerreWeight`, `Polynomial.integral_genLaguerre_mul_eq_zero`,
  `Polynomial.integral_poly_mul_genLaguerre_eq_zero`, `Polynomial.integral_genLaguerre_mul`,
  `Polynomial.Gamma_add_nat_add_one_div_factorial`, `Polynomial.ring_choose_add_sub_one_pos`.
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset MeasureTheory
open scoped Nat

namespace Polynomial

section Helpers

private lemma negOnePow_smul_eq {K : Type*} [Ring K] (m : ℕ) (x : K) :
    Int.negOnePow m • x = (-1 : K) ^ m * x := by
  rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]

private lemma ring_choose_mul_choose_add {K : Type*} [Field K] [CharZero K]
    (a : K) {j m : ℕ} (hjm : j ≤ m) :
    (m.choose j : K) * Ring.choose a m = Ring.choose a j * Ring.choose (a - j) (m - j) := by
  simpa [nsmul_eq_mul] using Ring.choose_smul_choose a hjm

private lemma mul_ring_choose_eq_mul_pred {K : Type*} [Field K] [CharZero K] (a : K) (k : ℕ) :
    ((k : K) + 1) * Ring.choose (a + 1) (k + 1) = (a + 1) * Ring.choose a k := by
  have h := ring_choose_mul_choose_add (a + 1) (j := 1) (m := k + 1) (Nat.succ_le_succ k.zero_le)
  rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, Ring.choose_one_right,
    add_sub_cancel_right, Nat.add_sub_cancel] at h
  exact h

private lemma factorial_mul_choose_eq_ascPochhammer {K : Type*} [Field K] [CharZero K]
    (r : K) (n : ℕ) :
    (n ! : K) * Ring.choose (r + n - 1) n = (ascPochhammer K n).eval r := by
  have h1 : (n ! : K) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma ascPochhammer_eval_pos {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval r := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]
    exact mul_pos ih (by positivity)

private lemma gamma_add_nat_eq_factorial_mul_choose {s : ℝ} (hs : 0 < s) (m : ℕ) :
    Real.Gamma (s + m) = (m ! : ℝ) * Ring.choose (s + m - 1) m * Real.Gamma s := by
  have hne : ∀ k : ℕ, s ≠ -(k : ℝ) := fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 := factorial_mul_choose_eq_ascPochhammer s m
  have h2 := Real.Gamma_add_nat_div_Gamma_eq s hne (n := m)
  rw [← h1] at h2
  have hΓ : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  rw [div_eq_iff hΓ] at h2
  exact h2

end Helpers

section AlgebraicTheory

section FixedField

variable (K : Type*) [Field K] [CharZero K]

/-- Coefficients of `genLaguerre K α n` in degrees `i ≤ n`. -/
theorem coeff_genLaguerre_of_le (α : K) {n i : ℕ} (hi : i ≤ n) :
    (genLaguerre K α n).coeff i = (-1 : K) ^ i * Ring.choose (α + n) (n - i) / (i ! : K) := by
  simp [hi]

/-- Coefficients of `genLaguerre K α n` above degree `n` vanish. -/
theorem coeff_genLaguerre_of_lt (α : K) {n i : ℕ} (hi : n < i) :
    (genLaguerre K α n).coeff i = 0 := by
  simp [not_le.mpr hi]

/-- The top coefficient of `genLaguerre K α n` is `(-1) ^ n / n !`. -/
theorem coeff_genLaguerre_self (α : K) (n : ℕ) :
    (genLaguerre K α n).coeff n = (-1 : K) ^ n / (n ! : K) := by
  simp

/-- The constant coefficient of `genLaguerre K α n` is `Ring.choose (α + n) n`. -/
theorem coeff_genLaguerre_zero (α : K) (n : ℕ) :
    (genLaguerre K α n).coeff 0 = Ring.choose (α + n) n := by
  simp

/-- Specialization `α = 0` over `ℚ` coincides with the classical `PaperLib.Polynomial.laguerre`. -/
theorem genLaguerre_zero_eq_laguerre (n : ℕ) : genLaguerre ℚ 0 n = laguerre n := by
  simpa using genLaguerre_zero_param ℚ n

/-- Pascal parameter-shift relation `L_{n+1}^{(α)} = L_{n+1}^{(α+1)} - L_n^{(α+1)}`. -/
theorem genLaguerre_succ_eq_sub (α : K) (n : ℕ) :
    genLaguerre K α (n + 1) = genLaguerre K (α + 1) (n + 1) - genLaguerre K (α + 1) n := by
  ext i
  rw [coeff_sub, coeff_genLaguerre, coeff_genLaguerre, coeff_genLaguerre]
  by_cases hi : i ≤ n
  · have hi' : i ≤ n + 1 := hi.trans (Nat.le_succ n)
    rw [ite_eq_left hi', ite_eq_left hi', ite_eq_left hi]
    have hsub : n + 1 - i = (n - i) + 1 := by omega
    have hpas := Ring.choose_succ_succ (α + (n : K) + 1) (n - i)
    have harg1 : (α + 1) + ((n + 1 : ℕ) : K) = (α + (n : K) + 1) + 1 := by push_cast; ring
    have harg2 : α + ((n + 1 : ℕ) : K) = α + (n : K) + 1 := by push_cast; ring
    have harg3 : (α + 1) + (n : K) = α + (n : K) + 1 := by ring
    rw [hsub, harg1, harg2, harg3, hpas]
    ring
  · rcases eq_or_ne i (n + 1) with rfl | hne
    · simp
    · have hi' : ¬ i ≤ n + 1 := by omega
      simp [hi, hi']

/-- Weighted derivative identity
`X * (L_{n+1}^{(α)})' = (n + 1) L_{n+1}^{(α)} - (n + α + 1) L_n^{(α)}`. -/
theorem X_mul_derivative_genLaguerre_succ (α : K) (n : ℕ) :
    X * (genLaguerre K α (n + 1)).derivative =
      C ((n : K) + 1) * genLaguerre K α (n + 1) - C ((n : K) + α + 1) * genLaguerre K α n := by
  ext i
  cases i with
  | zero =>
    simp only [coeff_X_mul_zero, coeff_sub, coeff_C_mul, coeff_genLaguerre_zero]
    have h := mul_ring_choose_eq_mul_pred (α + (n : K)) n
    have harg : α + ((n + 1 : ℕ) : K) = α + (n : K) + 1 := by push_cast; ring
    rw [harg]
    linear_combination -h
  | succ m =>
    rw [coeff_X_mul, coeff_derivative, coeff_sub, coeff_C_mul, coeff_C_mul,
      coeff_genLaguerre, coeff_genLaguerre]
    by_cases hm : m + 1 ≤ n
    · have hm' : m + 1 ≤ n + 1 := hm.trans (Nat.le_succ n)
      rw [ite_eq_left hm', ite_eq_left hm]
      have hsub : n + 1 - (m + 1) = (n - (m + 1)) + 1 := by omega
      have habs := mul_ring_choose_eq_mul_pred (α + (n : K)) (n - (m + 1))
      have harg : α + ((n + 1 : ℕ) : K) = α + (n : K) + 1 := by push_cast; ring
      have hcast : ((n - (m + 1) : ℕ) : K) + 1 = (n : K) + 1 - ((m : K) + 1) := by
        rw [Nat.cast_sub hm]; push_cast; ring
      have hcomb : ((m : K) + 1) * Ring.choose (α + (n : K) + 1) (n - (m + 1) + 1) =
          ((n : K) + 1) * Ring.choose (α + (n : K) + 1) (n - (m + 1) + 1) -
            ((n : K) + α + 1) * Ring.choose (α + (n : K)) (n - (m + 1)) := by
        linear_combination Ring.choose (α + (n : K) + 1) (n - (m + 1) + 1) * hcast - habs
      rw [harg, hsub]
      calc (-1 : K) ^ (m + 1) * Ring.choose (α + (n : K) + 1) (n - (m + 1) + 1) /
            ((m + 1)! : K) * ((m : K) + 1)
          = ((-1 : K) ^ (m + 1) / ((m + 1)! : K)) *
              (((m : K) + 1) * Ring.choose (α + (n : K) + 1) (n - (m + 1) + 1)) := by ring
        _ = ((-1 : K) ^ (m + 1) / ((m + 1)! : K)) *
              (((n : K) + 1) * Ring.choose (α + (n : K) + 1) (n - (m + 1) + 1) -
                ((n : K) + α + 1) * Ring.choose (α + (n : K)) (n - (m + 1))) := by rw [hcomb]
        _ = ((n : K) + 1) * ((-1 : K) ^ (m + 1) *
              Ring.choose (α + (n : K) + 1) (n - (m + 1) + 1) / ((m + 1)! : K)) -
            ((n : K) + α + 1) * ((-1 : K) ^ (m + 1) *
              Ring.choose (α + (n : K)) (n - (m + 1)) / ((m + 1)! : K)) := by ring
    · rcases eq_or_ne (m + 1) (n + 1) with heq | hne
      · have hmn : m = n := Nat.succ.inj heq
        subst hmn
        simp
        ring
      · have hm' : ¬ m + 1 ≤ n + 1 := by omega
        simp [hm, hm']

/-- Cleared-denominator three-term recurrence:
`(n + 2) * L_{n+2}^{(α)} = (2n + α + 3 - X) * L_{n+1}^{(α)} - (n + α + 1) * L_n^{(α)}`. -/
theorem genLaguerre_mul_add_two (α : K) (n : ℕ) :
    C ((n : K) + 2) * genLaguerre K α (n + 2) =
      (C (2 * (n : K) + α + 3) - X) * genLaguerre K α (n + 1) -
        C ((n : K) + α + 1) * genLaguerre K α n := by
  have hd : (genLaguerre K α (n + 2)).derivative =
      (genLaguerre K α (n + 1)).derivative - genLaguerre K α (n + 1) := by
    rw [derivative_genLaguerre_succ, derivative_genLaguerre_succ, genLaguerre_succ_eq_sub K α n]
    ring
  have hXd := congrArg (X * ·) hd
  rw [mul_sub] at hXd
  have h1 := X_mul_derivative_genLaguerre_succ K α (n + 1)
  have h0 := X_mul_derivative_genLaguerre_succ K α n
  simp only [Nat.cast_add, Nat.cast_one] at h1
  linear_combination (norm := (simp only [map_add, map_mul, map_ofNat, map_one]; ring_nf))
    hXd - h1 + h0

/-- Cleared-denominator three-term recurrence for `1 ≤ n`:
`(n + 1) * L_{n+1}^{(α)} = (2n + α + 1 - X) * L_n^{(α)} - (n + α) * L_{n-1}^{(α)}`. -/
theorem genLaguerre_mul_succ_of_one_le (α : K) {n : ℕ} (hn : 1 ≤ n) :
    C ((n : K) + 1) * genLaguerre K α (n + 1) =
      (C (2 * (n : K) + α + 1) - X) * genLaguerre K α n -
        C ((n : K) + α) * genLaguerre K α (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := genLaguerre_mul_add_two K α m
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h ⊢
  convert h using 3 <;> ring_nf

end FixedField

end AlgebraicTheory

section RealOrthogonality

private lemma integrableOn_pow_mul_laguerreWeight {α : ℝ} (hα : -1 < α) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * (x ^ α * Real.exp (-x))) (Set.Ioi 0) := by
  have h := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
    (a := α + k + 1) (r := 1) (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos
  refine h.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [one_mul, add_sub_cancel_right, Real.rpow_add hx, Real.rpow_natCast]
  ring

private lemma integral_pow_mul_laguerreWeight {α : ℝ} (hα : -1 < α) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ k * (x ^ α * Real.exp (-x)) = Real.Gamma (α + k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := α + k + 1) (r := 1) (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos
  rw [div_one, Real.one_rpow, one_mul] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [one_mul, add_sub_cancel_right, Real.rpow_add hx, Real.rpow_natCast]
  ring

/-- Every real polynomial is integrable on `(0, ∞)` against the Laguerre weight
`x ^ α * Real.exp (-x)` whenever `-1 < α`. -/
theorem integrableOn_poly_mul_laguerreWeight {α : ℝ} (hα : -1 < α) (P : ℝ[X]) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * (x ^ α * Real.exp (-x))) (Set.Ioi 0) := by
  have hsum : IntegrableOn
      (fun x : ℝ ↦ ∑ i ∈ range (P.natDegree + 1), P.coeff i * (x ^ i * (x ^ α * Real.exp (-x))))
      (Set.Ioi 0) :=
    integrable_finsetSum _ fun i _ ↦ (integrableOn_pow_mul_laguerreWeight hα i).const_mul _
  refine hsum.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  rw [eval_eq_sum_range, sum_mul]
  refine sum_congr rfl fun i _ ↦ by ring

private lemma tendsto_poly_mul_rpow_exp_neg_atTop (c : ℝ) (P : ℝ[X]) :
    Filter.Tendsto (fun x : ℝ ↦ x ^ c * Real.exp (-x) * P.eval x) Filter.atTop (nhds 0) := by
  have hsum : Filter.Tendsto
      (fun x : ℝ ↦ ∑ i ∈ range (P.natDegree + 1),
        P.coeff i * (x ^ (c + i) * Real.exp (-x))) Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _i ∈ range (P.natDegree + 1), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    simpa only [mul_zero, neg_mul, one_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (c + i) 1 one_pos).const_mul (P.coeff i)
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  rw [eval_eq_sum_range, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_add hx, Real.rpow_natCast]
  ring

/-- **Sturm–Liouville orthogonality** of distinct generalized Laguerre polynomials on `(0, ∞)`
against `x ^ α * Real.exp (-x)` for `-1 < α`. -/
theorem integral_genLaguerre_mul_eq_zero {α : ℝ} (hα : -1 < α) {k n : ℕ} (hkn : k ≠ n) :
    ∫ x in Set.Ioi (0 : ℝ),
      (genLaguerre ℝ α k).eval x * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x)) = 0 := by
  let P := genLaguerre ℝ α k
  let Q := genLaguerre ℝ α n
  let F : ℝ → ℝ := fun x ↦
    x ^ (α + 1) * Real.exp (-x) * (P.derivative.eval x * Q.eval x - P.eval x * Q.derivative.eval x)
  have hcont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    have hrpow : Continuous fun x : ℝ ↦ x ^ (α + 1) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
    have hF : Continuous F :=
      (hrpow.mul (Real.continuous_exp.comp continuous_neg)).mul
        ((P.derivative.continuous.mul Q.continuous).sub
          (P.continuous.mul Q.derivative.continuous))
    exact hF.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F
      (((n : ℝ) - k) * (P.eval x * Q.eval x * (x ^ α * Real.exp (-x)))) x := by
    intro x hx
    have hpos : (0 : ℝ) < x := hx
    have hd_rpow : HasDerivAt (fun t : ℝ ↦ t ^ (α + 1)) ((α + 1) * x ^ α) x := by
      simpa [add_sub_cancel_right] using
        Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hpos.ne')
    have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have hd_w : HasDerivAt (fun t : ℝ ↦ t ^ (α + 1) * Real.exp (-t))
        ((α + 1 - x) * (x ^ α * Real.exp (-x))) x := by
      refine (hd_rpow.mul hd_exp).congr_deriv ?_
      have hx1 : x ^ (α + 1) = x * x ^ α := by
        rw [Real.rpow_add hpos, Real.rpow_one, mul_comm]
      rw [hx1]
      ring
    have hdW : HasDerivAt
        (fun t : ℝ ↦ P.derivative.eval t * Q.eval t - P.eval t * Q.derivative.eval t)
        (P.derivative.derivative.eval x * Q.eval x - P.eval x * Q.derivative.derivative.eval x)
        x := by
      refine ((P.derivative.hasDerivAt x |>.mul (Q.hasDerivAt x)).sub
        ((P.hasDerivAt x).mul (Q.derivative.hasDerivAt x))).congr_deriv ?_
      ring
    have hP_ode : x * P.derivative.derivative.eval x + (α + 1 - x) * P.derivative.eval x +
        (k : ℝ) * P.eval x = 0 := by
      simpa [P] using congrArg (eval x) (genLaguerre_ode ℝ α k)
    have hQ_ode : x * Q.derivative.derivative.eval x + (α + 1 - x) * Q.derivative.eval x +
        (n : ℝ) * Q.eval x = 0 := by
      simpa [Q] using congrArg (eval x) (genLaguerre_ode ℝ α n)
    refine (hd_w.mul hdW).congr_deriv ?_
    have hx1 : x ^ (α + 1) = x * x ^ α := by
      rw [Real.rpow_add hpos, Real.rpow_one, mul_comm]
    rw [hx1]
    linear_combination (x ^ α * Real.exp (-x)) * (Q.eval x * hP_ode - P.eval x * hQ_ode)
  have hint : IntegrableOn
      (fun x : ℝ ↦ ((n : ℝ) - k) * (P.eval x * Q.eval x * (x ^ α * Real.exp (-x)))) (Set.Ioi 0) :=
    ((integrableOn_poly_mul_laguerreWeight hα (P * Q)).congr_fun
      (fun x _ ↦ by simp [eval_mul]) measurableSet_Ioi).const_mul ((n : ℝ) - k)
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    simpa only [F, eval_sub, eval_mul] using
      tendsto_poly_mul_rpow_exp_neg_atTop (α + 1) (P.derivative * Q - P * Q.derivative)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  have hF0 : F 0 = 0 := by
    simp only [F, Real.zero_rpow (by linarith : α + 1 ≠ 0), zero_mul]
  rw [hF0, sub_zero, integral_const_mul] at hftc
  have hnk : (n : ℝ) - k ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hkn.symm)
  exact (mul_eq_zero.mp hftc).resolve_left hnk

/-- Any real polynomial of degree strictly less than `n` is orthogonal to `genLaguerre ℝ α n`
on `(0, ∞)` against `x ^ α * Real.exp (-x)` for `-1 < α`. -/
theorem integral_poly_mul_genLaguerre_eq_zero {α : ℝ} (hα : -1 < α) {n : ℕ}
    {Q : ℝ[X]} (hQ : Q.natDegree < n) :
    ∫ x in Set.Ioi (0 : ℝ), Q.eval x * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x)) =
      0 := by
  induction hdeg : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | ind d ih =>
    rcases eq_or_ne Q 0 with rfl | hQne
    · simp
    · set c := Q.leadingCoeff / (genLaguerre ℝ α d).leadingCoeff
      set R := Q - C c * genLaguerre ℝ α d
      have hdn : d < n := hdeg ▸ hQ
      have hLne : (genLaguerre ℝ α d).leadingCoeff ≠ 0 :=
        leadingCoeff_ne_zero.mpr (genLaguerre_ne_zero ℝ α d)
      have hQ_eq : Q = C c * genLaguerre ℝ α d + R := by ring
      have hR_zero : ∫ x in Set.Ioi (0 : ℝ),
          R.eval x * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x)) = 0 := by
        rcases eq_or_ne R 0 with hR0 | hRne
        · simp [hR0]
        · have hR_lt : R.natDegree < d := by
            have hR_le : R.natDegree ≤ d :=
              natDegree_sub_le_iff_left
                ((natDegree_C_mul_le _ _).trans (by rw [natDegree_genLaguerre])) |>.mpr hdeg.le
            refine lt_of_le_of_ne hR_le fun hRd ↦ ?_
            have hRc : R.coeff d = 0 := by
              simp only [R, coeff_sub, coeff_C_mul]
              have hQlc : Q.coeff d = Q.leadingCoeff := by rw [leadingCoeff, hdeg]
              have hLlc : (genLaguerre ℝ α d).coeff d = (genLaguerre ℝ α d).leadingCoeff := by
                rw [leadingCoeff, natDegree_genLaguerre]
              rw [hQlc, hLlc, div_mul_cancel₀ _ hLne, sub_self]
            exact leadingCoeff_ne_zero.mpr hRne (by rw [leadingCoeff, hRd]; exact hRc)
          exact ih R.natDegree hR_lt (lt_trans hR_lt hdn) rfl
      have hInt1 : IntegrableOn (fun x : ℝ ↦
          c * ((genLaguerre ℝ α d).eval x * (genLaguerre ℝ α n).eval x *
            (x ^ α * Real.exp (-x)))) (Set.Ioi 0) :=
        ((integrableOn_poly_mul_laguerreWeight hα (genLaguerre ℝ α d *
          genLaguerre ℝ α n)).congr_fun (fun x _ ↦ by simp [eval_mul])
            measurableSet_Ioi).const_mul c
      have hInt2 : IntegrableOn (fun x : ℝ ↦
          R.eval x * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x))) (Set.Ioi 0) :=
        (integrableOn_poly_mul_laguerreWeight hα (R * genLaguerre ℝ α n)).congr_fun
          (fun x _ ↦ by simp [eval_mul]) measurableSet_Ioi
      have hsplit : ∫ x in Set.Ioi (0 : ℝ),
          Q.eval x * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x)) =
          c * (∫ x in Set.Ioi (0 : ℝ),
            (genLaguerre ℝ α d).eval x * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x))) +
          ∫ x in Set.Ioi (0 : ℝ),
            R.eval x * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x)) := by
        rw [← integral_const_mul, ← integral_add hInt1 hInt2]
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        rw [hQ_eq, eval_add, eval_mul, eval_C]
        ring
      rw [hsplit, integral_genLaguerre_mul_eq_zero hα hdn.ne, mul_zero, zero_add, hR_zero]

/-- **Gamma-weight orthogonality and squared `L²` norm** of generalized Laguerre polynomials on
`(0, ∞)` for `-1 < α`. -/
theorem integral_genLaguerre_mul {α : ℝ} (hα : -1 < α) (k n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
      (genLaguerre ℝ α k).eval x * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x)) =
      if k = n then Real.Gamma (α + n + 1) / (n ! : ℝ) else 0 := by
  by_cases hkn : k = n
  · subst k
    rw [ite_eq_left rfl]
    let R : ℝ[X] := ∑ i ∈ range n,
      C ((-1 : ℝ) ^ i * Ring.choose (α + n) (n - i) / (i ! : ℝ)) * X ^ i
    have hL : genLaguerre ℝ α n = C ((-1 : ℝ) ^ n / (n ! : ℝ)) * X ^ n + R := by
      rw [genLaguerre_def, sum_range_succ]
      simp [R, add_comm]
    have hR_deg : R.natDegree < n ∨ n = 0 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inr rfl
      · left
        have hR_le : R.degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
          refine (degree_sum_le _ _).trans (Finset.sup_le fun i hi ↦ ?_)
          refine (degree_mul_le_of_le degree_C_le (degree_X_pow_le i)).trans ?_
          rw [zero_add]
          exact_mod_cast (by have := mem_range.mp hi; omega : i ≤ n - 1)
        exact (natDegree_le_of_degree_le hR_le).trans_lt
          (Nat.sub_lt (Nat.pos_of_ne_zero hn0) one_pos)
    have hR_int : ∫ x in Set.Ioi (0 : ℝ),
        R.eval x * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x)) = 0 := by
      rcases hR_deg with hlt | rfl
      · exact integral_poly_mul_genLaguerre_eq_zero hα hlt
      · simp [R]
    have hIntTop : IntegrableOn (fun x : ℝ ↦
        ((-1 : ℝ) ^ n / (n ! : ℝ)) *
          (x ^ n * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x)))) (Set.Ioi 0) :=
      ((integrableOn_poly_mul_laguerreWeight hα (X ^ n * genLaguerre ℝ α n)).congr_fun
        (fun x _ ↦ by simp [eval_mul, eval_pow, eval_X]) measurableSet_Ioi).const_mul _
    have hIntR : IntegrableOn (fun x : ℝ ↦
        R.eval x * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x))) (Set.Ioi 0) :=
      (integrableOn_poly_mul_laguerreWeight hα (R * genLaguerre ℝ α n)).congr_fun
        (fun x _ ↦ by simp [eval_mul]) measurableSet_Ioi
    have hred : ∫ x in Set.Ioi (0 : ℝ),
        (genLaguerre ℝ α n).eval x * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x)) =
        ((-1 : ℝ) ^ n / (n ! : ℝ)) *
          ∫ x in Set.Ioi (0 : ℝ),
            x ^ n * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x)) := by
      rw [← integral_const_mul]
      calc ∫ x in Set.Ioi (0 : ℝ),
            (genLaguerre ℝ α n).eval x * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x))
          = ∫ x in Set.Ioi (0 : ℝ),
              (((-1 : ℝ) ^ n / (n ! : ℝ)) *
                (x ^ n * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x))) +
              R.eval x * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x))) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
            nth_rw 1 [hL]
            simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
            ring
        _ = (∫ x in Set.Ioi (0 : ℝ), ((-1 : ℝ) ^ n / (n ! : ℝ)) *
              (x ^ n * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x)))) +
            ∫ x in Set.Ioi (0 : ℝ),
              R.eval x * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x)) :=
            integral_add hIntTop hIntR
        _ = _ := by rw [hR_int, add_zero]
    rw [hred]
    have hexpand : ∫ x in Set.Ioi (0 : ℝ),
        x ^ n * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x)) =
        ∑ i ∈ range (n + 1),
          ((-1 : ℝ) ^ i * Ring.choose (α + n) (n - i) / (i ! : ℝ)) *
            Real.Gamma (α + (n + i : ℕ) + 1) := by
      have hterm_int : ∀ i ∈ range (n + 1), IntegrableOn (fun x : ℝ ↦
          ((-1 : ℝ) ^ i * Ring.choose (α + n) (n - i) / (i ! : ℝ)) *
            (x ^ (n + i) * (x ^ α * Real.exp (-x)))) (Set.Ioi 0) := fun i _ ↦
        (integrableOn_pow_mul_laguerreWeight hα (n + i)).const_mul _
      calc ∫ x in Set.Ioi (0 : ℝ),
            x ^ n * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x))
          = ∫ x in Set.Ioi (0 : ℝ), ∑ i ∈ range (n + 1),
              ((-1 : ℝ) ^ i * Ring.choose (α + n) (n - i) / (i ! : ℝ)) *
                (x ^ (n + i) * (x ^ α * Real.exp (-x))) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
            rw [genLaguerre_def, eval_finsetSum, mul_sum, sum_mul]
            refine sum_congr rfl fun i _ ↦ ?_
            simp only [eval_mul, eval_C, eval_pow, eval_X, pow_add]
            ring
        _ = ∑ i ∈ range (n + 1), ∫ x in Set.Ioi (0 : ℝ),
              ((-1 : ℝ) ^ i * Ring.choose (α + n) (n - i) / (i ! : ℝ)) *
                (x ^ (n + i) * (x ^ α * Real.exp (-x))) :=
            integral_finsetSum _ hterm_int
        _ = _ := by
            refine sum_congr rfl fun i _ ↦ ?_
            rw [integral_const_mul, integral_pow_mul_laguerreWeight hα (n + i)]
    rw [hexpand]
    have hsum_eq : ∑ i ∈ range (n + 1),
        ((-1 : ℝ) ^ i * Ring.choose (α + n) (n - i) / (i ! : ℝ)) *
          Real.Gamma (α + (n + i : ℕ) + 1) =
        (-1 : ℝ) ^ n * Real.Gamma (α + n + 1) := by
      have hpos : 0 < α + n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hterm : ∀ i ∈ range (n + 1),
          ((-1 : ℝ) ^ i * Ring.choose (α + n) (n - i) / (i ! : ℝ)) *
            Real.Gamma (α + (n + i : ℕ) + 1) =
          Real.Gamma (α + n + 1) *
            (Ring.choose (α + n) (n - i) * Ring.choose (-(α + n + 1)) i) := by
        intro i _
        have hΓ := gamma_add_nat_eq_factorial_mul_choose hpos i
        have harg : α + ((n + i : ℕ) : ℝ) + 1 = (α + n + 1) + i := by push_cast; ring
        have hneg := Ring.choose_neg (α + n + 1) i
        rw [negOnePow_smul_eq] at hneg
        have hif : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
        rw [harg, hΓ, hneg]
        field_simp [hif]
      rw [sum_congr rfl hterm, ← mul_sum]
      have hcv : ∑ i ∈ range (n + 1),
          Ring.choose (α + n) (n - i) * Ring.choose (-(α + n + 1)) i = (-1 : ℝ) ^ n := by
        rw [← sum_range_reflect _ (n + 1)]
        have href : ∑ i ∈ range (n + 1),
            Ring.choose (α + n) (n - (n + 1 - 1 - i)) *
              Ring.choose (-(α + n + 1)) (n + 1 - 1 - i) =
            ∑ i ∈ range (n + 1),
              Ring.choose (α + n) i * Ring.choose (-(α + n + 1)) (n - i) := by
          refine sum_congr rfl fun i hi ↦ ?_
          have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
          rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega]
        rw [href, ← Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b ↦ Ring.choose (α + n) a * Ring.choose (-(α + n + 1)) b),
          ← Ring.add_choose_eq n (Commute.all (α + n) (-(α + n + 1))),
          show (α + n : ℝ) + -(α + n + 1) = -(1 : ℝ) by ring, Ring.choose_neg (1 : ℝ) n,
          negOnePow_smul_eq, add_sub_cancel_left, Ring.choose_natCast, Nat.choose_self,
          Nat.cast_one, mul_one]
      rw [hcv, mul_comm]
    rw [hsum_eq]
    have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc ((-1 : ℝ) ^ n / (n ! : ℝ)) * ((-1 : ℝ) ^ n * Real.Gamma (α + n + 1))
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (Real.Gamma (α + n + 1) / (n ! : ℝ)) := by ring
      _ = Real.Gamma (α + n + 1) / (n ! : ℝ) := by rw [hsq, one_mul]
  · rw [ite_eq_right hkn]
    exact integral_genLaguerre_mul_eq_zero hα hkn

/-- Relation between the Laguerre squared norm `Γ(α + n + 1) / n!` and `Γ(α + 1) * choose (α + n) n`
for `-1 < α`. -/
theorem Gamma_add_nat_add_one_div_factorial {α : ℝ} (hα : -1 < α) (n : ℕ) :
    Real.Gamma (α + n + 1) / (n ! : ℝ) = Real.Gamma (α + 1) * Ring.choose (α + n) n := by
  have hΓ := gamma_add_nat_eq_factorial_mul_choose (by linarith : 0 < α + 1) n
  have harg1 : (α + 1) + (n : ℝ) = α + n + 1 := by ring
  rw [harg1, add_sub_cancel_right] at hΓ
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hΓ]
  field_simp [hnf]

/-- For `0 < r` and `n : ℕ`, the binomial normalization `Ring.choose ((n : ℝ) + r - 1) n` is
strictly positive. -/
theorem ring_choose_add_sub_one_pos {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < Ring.choose ((n : ℝ) + r - 1) n := by
  have h := factorial_mul_choose_eq_ascPochhammer r n
  rw [show r + (n : ℝ) - 1 = (n : ℝ) + r - 1 by ring] at h
  have hpos : 0 < (n ! : ℝ) * Ring.choose ((n : ℝ) + r - 1) n := by
    rw [h]
    exact ascPochhammer_eval_pos hr n
  exact pos_of_mul_pos_right hpos (Nat.cast_nonneg _)

end RealOrthogonality

end Polynomial
