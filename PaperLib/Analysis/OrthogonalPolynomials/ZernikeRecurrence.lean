module

public import PaperLib.Analysis.OrthogonalPolynomials.Zernike
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.OrthogonalPolynomials.GeneralRadialZernike
import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Explicit Expansions, Rodrigues Formula, and Classical Recurrences for Zernike Radial Polynomials

Establishes the classical explicit binomial expansion (Born and Wolf), Rodrigues differential
representation, Chong stopping identities, Prata--Rusch recurrence, Shakibaei--Paramesran
recurrence, and Kintner radial-degree recurrence for the radial Zernike polynomials
`Polynomial.zernikeRadial`.

## Main declarations

* `Polynomial.zernikeRadial_eq_sum_choose`, `Polynomial.eval_zernikeRadial_eq_sum_choose`:
  Born--Wolf alternating binomial expansion.
* `Polynomial.zernikeRadial_rodrigues_poly`, `Polynomial.zernikeRadial_rodrigues_comp_sq`,
  `Polynomial.eval_zernikeRadial_eq_iteratedDeriv`: polynomial and pointwise Rodrigues
  differentiation formulas.
* `Polynomial.zernikeRadial_self`, `Polynomial.eval_zernikeRadial_self`,
  `Polynomial.zernikeRadial_add_two`, `Polynomial.eval_zernikeRadial_add_two`:
  Chong stopping conditions for $n = m$ and $n = m + 2$.
* `Polynomial.zernikeRadial_prataRusch_cleared`, `Polynomial.zernikeRadial_prataRusch`:
  Prata--Rusch mixed-index recurrence.
* `Polynomial.zernikeRadial_shakibaeiParamesran`:
  Shakibaei--Paramesran three-term recurrence.
* `Polynomial.zernikeRadial_kintner_cleared`, `Polynomial.zernikeRadial_kintner`,
  `Polynomial.zernikeRadial_kintner_singular_witness`:
  Kintner fixed-azimuthal recurrence and singular-denominator sharpness witness.
-/

public section

noncomputable section

open Finset
open scoped Nat

namespace Polynomial

section ExplicitAndRodrigues

private lemma two_mul_add_two_eq_add_four_mul {m k : ℕ} :
    2 * (m : ℝ) + 4 * (k : ℝ) + 2 = 2 * ((m + 2 * k : ℕ) : ℝ) + 2 := by
  push_cast; ring

private lemma radialZernikePoly_two_eq_C_mul_zernikeRadial (m k : ℕ) :
    radialZernikePoly 2 m k =
      C (Real.sqrt (2 * (m : ℝ) + 4 * (k : ℝ) + 2)) * zernikeRadial (m + 2 * k) m := by
  rw [radialZernikePoly_def, zernikeRadial_eq_jacobiPoly (by omega) (by simp)]
  have hsub : (m + 2 * k - m) / 2 = k := by omega
  have hpar : (m : ℝ) + ((2 : ℕ) : ℝ) / 2 - 1 = (m : ℝ) := by norm_num
  have hrad : (2 * (m : ℝ) + 4 * (k : ℝ) + ((2 : ℕ) : ℝ)) =
      2 * (m : ℝ) + 4 * (k : ℝ) + 2 := by norm_num
  rw [hsub, hpar, hrad, show C (2 : ℝ) * X ^ 2 - 1 = 2 * X ^ 2 - 1 by simp [C_ofNat]]

/-- **Born--Wolf binomial expansion** of `Polynomial.zernikeRadial n m` when `m ≤ n` and
`(n - m) % 2 = 0`:
`R_n^m(X) = ∑_{s=0}^{(n-m)/2} (-1)^s * C((n-m)/2, s) * C(n - s, (n-m)/2) * X^{n - 2s}`. -/
theorem zernikeRadial_eq_sum_choose {n m : ℕ} (hm : m ≤ n) (heven : (n - m) % 2 = 0) :
    zernikeRadial n m = ∑ s ∈ range ((n - m) / 2 + 1),
      C ((-1 : ℝ) ^ s * (((n - m) / 2).choose s : ℝ) * ((n - s).choose ((n - m) / 2) : ℝ)) *
        X ^ (n - 2 * s) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + 2 * k := ⟨(n - m) / 2, by omega⟩
  have hk_eq : (m + 2 * k - m) / 2 = k := by omega
  have hsqrt : Real.sqrt (2 * (m : ℝ) + 4 * (k : ℝ) + 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hrad := (radialZernikePoly_two_eq_C_mul_zernikeRadial m k).symm.trans
    (radialZernikePoly_two_eq_sum_choose m k)
  have hrad' := mul_left_cancel₀ (C_ne_zero.mpr hsqrt) hrad
  rw [hk_eq]
  exact hrad'

/-- Pointwise Born--Wolf binomial expansion of `(Polynomial.zernikeRadial n m).eval ρ`. -/
theorem eval_zernikeRadial_eq_sum_choose {n m : ℕ} (hm : m ≤ n) (heven : (n - m) % 2 = 0)
    (ρ : ℝ) :
    (zernikeRadial n m).eval ρ = ∑ s ∈ range ((n - m) / 2 + 1),
      (-1 : ℝ) ^ s * (((n - m) / 2).choose s : ℝ) * ((n - s).choose ((n - m) / 2) : ℝ) *
        ρ ^ (n - 2 * s) := by
  rw [zernikeRadial_eq_sum_choose hm heven, eval_finsetSum]
  refine sum_congr rfl fun s _ ↦ ?_
  simp

private lemma iteratedDeriv_eval {p : ℝ[X]} :
    ∀ (k : ℕ) (x : ℝ), iteratedDeriv k (fun u : ℝ ↦ p.eval u) x = (derivative^[k] p).eval x
  | 0, x => by simp
  | k + 1, x => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun u : ℝ ↦ p.eval u) =
        fun u : ℝ ↦ (derivative^[k] p).eval u := by
      ext u; exact iteratedDeriv_eval k u
    rw [hfun, (derivative^[k] p).hasDerivAt x |>.deriv, Function.iterate_succ_apply']

private lemma half_sub_one_comp_two_mul_X_sub_one :
    (C (2 : ℝ)⁻¹ * (X - 1)).comp (2 * X - 1) = X - 1 := by
  simp only [mul_comp, C_comp, sub_comp, X_comp, one_comp]
  have h2 : (C (2 : ℝ)⁻¹ * C 2 : ℝ[X]) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  calc C (2 : ℝ)⁻¹ * (2 * X - 1 - 1) = C (2 : ℝ)⁻¹ * C 2 * (X - 1) := by
        rw [C_ofNat]; ring
    _ = X - 1 := by rw [h2, one_mul]

private lemma half_add_one_comp_two_mul_X_sub_one :
    (C (2 : ℝ)⁻¹ * (X + 1)).comp (2 * X - 1) = X := by
  simp only [mul_comp, C_comp, add_comp, X_comp, one_comp]
  have h2 : (C (2 : ℝ)⁻¹ * C 2 : ℝ[X]) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  calc C (2 : ℝ)⁻¹ * (2 * X - 1 + 1) = C (2 : ℝ)⁻¹ * C 2 * X := by
        rw [C_ofNat]; ring
    _ = X := by rw [h2, one_mul]

private lemma rodrigues_coeff_nat {k m j : ℕ} (hjk : j ≤ k) :
    k.choose (k - j) * (k + m).descFactorial (k - j) * k.descFactorial j =
      k ! * k.choose j * (m + k).choose (k - j) := by
  have h1 : (k + m).descFactorial (k - j) = (m + k).choose (k - j) * (k - j)! := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.add_comm k m, Nat.mul_comm]
  have h2 : k.descFactorial j * (k - j)! = k ! := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm (j !),
      Nat.choose_mul_factorial_mul_factorial hjk]
  calc k.choose (k - j) * (k + m).descFactorial (k - j) * k.descFactorial j
      = k.choose j * ((m + k).choose (k - j) * (k - j)!) * k.descFactorial j := by
        rw [Nat.choose_symm hjk, h1]
    _ = k.choose j * (m + k).choose (k - j) * (k.descFactorial j * (k - j)!) := by ring
    _ = k ! * k.choose j * (m + k).choose (k - j) := by rw [h2]; ring

/-- **Polynomial Rodrigues identity** for shifted Jacobi polynomials `(0, m)`:
`derivative^[k] (X ^ (k + m) * (X - 1) ^ k) = k! * X ^ m * P_k^{(0, m)}(2 X - 1)`. -/
theorem zernikeRadial_rodrigues_poly (k m : ℕ) :
    derivative^[k] (X ^ (k + m) * (X - 1) ^ k : ℝ[X]) =
      C (k ! : ℝ) * X ^ m * (jacobiPoly ℝ 0 (m : ℝ) k).comp (2 * X - 1) := by
  have hx1 : (X - 1 : ℝ[X]) = X - C 1 := by simp
  rw [hx1, iterate_derivative_mul, jacobiPoly_def, sum_comp, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [iterate_derivative_X_pow_eq_C_mul, iterate_derivative_X_sub_pow, map_one,
    nsmul_eq_mul, nsmul_eq_mul, ← C_eq_natCast, ← C_eq_natCast,
    mul_comp, mul_comp, C_comp, pow_comp, pow_comp,
    half_sub_one_comp_two_mul_X_sub_one, half_add_one_comp_two_mul_X_sub_one,
    C_eq_natCast, zero_add, ← Nat.cast_add, Ring.choose_natCast, Ring.choose_natCast]
  have hc : (k.choose j : ℝ) * (((k + m).descFactorial (k - j) : ℕ) : ℝ) *
      ((k.descFactorial j : ℕ) : ℝ) =
      (k ! : ℝ) * ((k.choose j : ℝ) * ((m + k).choose (k - j) : ℝ)) := by
    have hr : k.choose j * (k + m).descFactorial (k - j) * k.descFactorial j =
        k ! * (k.choose j * (m + k).choose (k - j)) := by
      have h0 := rodrigues_coeff_nat (k := k) (m := m) (j := j) hjk
      rw [Nat.choose_symm hjk] at h0
      exact h0.trans (Nat.mul_assoc _ _ _)
    exact_mod_cast hr
  have hpow : (X : ℝ[X]) ^ (k + m - (k - j)) = X ^ m * X ^ j := by
    rw [← pow_add, show k + m - (k - j) = m + j by omega]
  have hch1 : (k.choose j : ℝ[X]) = C (k.choose j : ℝ) := by simp
  calc (k.choose j : ℝ[X]) * (C ((k + m).descFactorial (k - j) : ℝ) * X ^ (k + m - (k - j)) *
          (C (k.descFactorial j : ℝ) * (X - 1) ^ (k - j)))
      = C ((k.choose j : ℝ) * ((k + m).descFactorial (k - j) : ℝ) *
          (k.descFactorial j : ℝ)) * (X ^ (k + m - (k - j)) * (X - 1) ^ (k - j)) := by
        rw [hch1]; simp only [map_mul]; ring
    _ = C ((k ! : ℝ) * ((k.choose j : ℝ) * ((m + k).choose (k - j) : ℝ))) *
          ((X ^ m * X ^ j) * (X - 1) ^ (k - j)) := by rw [hc, hpow]
    _ = C (k ! : ℝ) * X ^ m *
          (C ((k.choose j : ℝ) * ((m + k).choose (k - j) : ℝ)) *
            (X - 1) ^ (k - j) * X ^ j) := by
        simp only [map_mul]; ring

/-- **Zernike Rodrigues polynomial identity** after substituting `X ^ 2`:
`(derivative^[k] (X ^ ((n + m)/2) * (X - 1) ^ k)).comp (X ^ 2) = k! * X ^ m * R_n^m(X)`
where `k = (n - m) / 2`, whenever `m ≤ n` and `(n - m) % 2 = 0`. -/
theorem zernikeRadial_rodrigues_comp_sq {n m : ℕ} (hm : m ≤ n) (heven : (n - m) % 2 = 0) :
    (derivative^[(n - m) / 2] (X ^ ((n + m) / 2) * (X - 1) ^ ((n - m) / 2) : ℝ[X])).comp
        (X ^ 2) =
      C (((n - m) / 2)! : ℝ) * X ^ m * zernikeRadial n m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + 2 * k := ⟨(n - m) / 2, by omega⟩
  have hsub : (m + 2 * k - m) / 2 = k := by omega
  have hkm : k + m = (m + 2 * k + m) / 2 := by omega
  have hrod := zernikeRadial_rodrigues_poly k m
  rw [hkm] at hrod
  have h2x : (2 * X - 1 : ℝ[X]) = C 2 * X - 1 := by simp [C_ofNat]
  rw [h2x] at hrod
  have hcomp := congrArg (fun p : ℝ[X] ↦ p.comp (X ^ 2)) hrod
  simp only [mul_comp, C_comp, pow_comp, X_comp, comp_assoc, sub_comp, one_comp] at hcomp
  rw [hsub, hcomp, zernikeRadial_eq_jacobiPoly (by omega) (by omega), hsub,
    show (2 * X ^ 2 - 1 : ℝ[X]) = C 2 * X ^ 2 - 1 by simp [C_ofNat]]
  have hxm : (X ^ 2 : ℝ[X]) ^ m = X ^ m * X ^ m := by
    rw [← pow_mul, ← pow_add, two_mul]
  rw [hxm]
  ring

/-- **Pointwise Rodrigues differentiation formula** for `zernikeRadial n m` at `ρ ≠ 0` when
`m ≤ n` and `(n - m) % 2 = 0`. -/
theorem eval_zernikeRadial_eq_iteratedDeriv {n m : ℕ} (hm : m ≤ n) (heven : (n - m) % 2 = 0)
    {ρ : ℝ} (hρ : ρ ≠ 0) :
    (zernikeRadial n m).eval ρ =
      (1 / ((((n - m) / 2)! : ℝ) * ρ ^ m)) *
        iteratedDeriv ((n - m) / 2)
          (fun u : ℝ ↦ u ^ ((n + m) / 2) * (u - 1) ^ ((n - m) / 2)) (ρ ^ 2) := by
  set k := (n - m) / 2
  have hden : (k ! : ℝ) * ρ ^ m ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero) (pow_ne_zero m hρ)
  have hfun : (fun u : ℝ ↦ u ^ ((n + m) / 2) * (u - 1) ^ k) =
      fun u : ℝ ↦ (X ^ ((n + m) / 2) * (X - 1) ^ k : ℝ[X]).eval u := by
    ext u; simp
  have hev := congrArg (eval ρ) (zernikeRadial_rodrigues_comp_sq hm heven)
  simp only [eval_comp, eval_pow, eval_X, eval_mul, eval_C] at hev
  rw [hfun, iteratedDeriv_eval k (ρ ^ 2)]
  dsimp only [k]
  rw [hev]
  field_simp [hden]

end ExplicitAndRodrigues

section StoppingConditions

/-- **Diagonal stopping identity** (`n = m`): `zernikeRadial m m = X ^ m`. -/
@[simp, grind =]
theorem zernikeRadial_self (m : ℕ) : zernikeRadial m m = X ^ m := by
  rw [zernikeRadial_eq_jacobiPoly le_rfl (by simp)]
  simp [jacobiPoly_zero]

/-- Pointwise diagonal stopping identity: `(zernikeRadial m m).eval ρ = ρ ^ m`. -/
theorem eval_zernikeRadial_self (m : ℕ) (ρ : ℝ) : (zernikeRadial m m).eval ρ = ρ ^ m := by
  simp [zernikeRadial_self]

/-- **Sub-diagonal stopping identity** (`n = m + 2`):
`zernikeRadial (m + 2) m = X ^ m * (C (m + 2) * X ^ 2 - C (m + 1))`. -/
theorem zernikeRadial_add_two (m : ℕ) :
    zernikeRadial (m + 2) m = X ^ m * (C ((m : ℝ) + 2) * X ^ 2 - C ((m : ℝ) + 1)) := by
  rw [zernikeRadial_eq_jacobiPoly (by omega) (by simp),
    show (m + 2 - m) / 2 = 1 by omega, jacobiPoly_one]
  simp only [zero_add, zero_sub, add_comp, mul_comp, C_comp, X_comp]
  have h1 : C (((m : ℝ) + 2) / 2) * (2 * X ^ 2 - 1) + C (-(m : ℝ) / 2) =
      C ((m : ℝ) + 2) * X ^ 2 - C ((m : ℝ) + 1) := by
    have ha : (C (((m : ℝ) + 2) / 2) * 2 : ℝ[X]) = C ((m : ℝ) + 2) := by
      rw [← C_ofNat, ← map_mul]; congr 1; ring
    have hb : (C (((m : ℝ) + 2) / 2) * (-1) + C (-(m : ℝ) / 2) : ℝ[X]) =
        -C ((m : ℝ) + 1) := by
      rw [← map_one C, ← map_neg, ← map_mul, ← map_add, ← map_neg]; congr 1; ring
    linear_combination X ^ 2 * ha + hb
  rw [h1]

/-- Pointwise sub-diagonal stopping identity:
`(zernikeRadial (m + 2) m).eval ρ = ρ ^ m * ((m + 2) * ρ ^ 2 - (m + 1))`. -/
theorem eval_zernikeRadial_add_two (m : ℕ) (ρ : ℝ) :
    (zernikeRadial (m + 2) m).eval ρ = ρ ^ m * (((m : ℝ) + 2) * ρ ^ 2 - ((m : ℝ) + 1)) := by
  rw [zernikeRadial_add_two]; simp

end StoppingConditions

section Recurrences

private lemma zernikeRadial_eq_zero_of_lt {n m : ℕ} (hlt : n < m) : zernikeRadial n m = 0 :=
  zernikeRadial_of_not fun h ↦ absurd h.1 (not_le.mpr hlt)

private lemma two_mul_X_sq_sub_one_add_one_div_two :
    (C (2 : ℝ)⁻¹ * (X + 1)).comp (2 * X ^ 2 - 1) = X ^ 2 := by
  simp only [mul_comp, C_comp, add_comp, X_comp, one_comp]
  have h2 : (C (2 : ℝ)⁻¹ * C 2 : ℝ[X]) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  calc C (2 : ℝ)⁻¹ * (2 * X ^ 2 - 1 + 1) = (C (2 : ℝ)⁻¹ * C 2) * X ^ 2 := by
        rw [C_ofNat]; ring
    _ = X ^ 2 := by rw [h2, one_mul]

/-- **Prata--Rusch recurrence (cleared denominator form)** for `2 ≤ n` and arbitrary `m : ℕ`:
`(n + m) R_n^m(X) = 2n X R_{n-1}^{|m-1|}(X) + (m - n) R_{n-2}^m(X)`. -/
theorem zernikeRadial_prataRusch_cleared {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    C ((n : ℝ) + (m : ℝ)) * zernikeRadial n m =
      C (2 * (n : ℝ)) * X * zernikeRadial (n - 1) ((m : ℤ) - 1).natAbs +
        C ((m : ℝ) - (n : ℝ)) * zernikeRadial (n - 2) m := by
  by_cases hvalid : m ≤ n ∧ (n - m) % 2 = 0
  · rcases hvalid with ⟨hmn, heven⟩
    cases m with
    | zero =>
      obtain ⟨r, hn_eq⟩ : ∃ r, n = 2 * r + 2 := ⟨n / 2 - 1, by omega⟩
      subst hn_eq
      simp only [Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_one, add_zero]
      rw [zernikeRadial_eq_jacobiPoly (Nat.zero_le _) (by omega),
        zernikeRadial_eq_jacobiPoly (by omega) (by omega),
        zernikeRadial_eq_jacobiPoly (Nat.zero_le _) (by omega),
        show (2 * r + 2 - 0) / 2 = r + 1 by omega,
        show (2 * r + 2 - 1 - 1) / 2 = r by omega,
        show (2 * r + 2 - 2 - 0) / 2 = r by omega]
      have hs := congrArg (fun p : ℝ[X] ↦ p.comp (2 * X ^ 2 - 1))
        (one_add_X_mul_jacobiPoly_cleared ℝ 0 0 r)
      rw [mul_comp, mul_comp, two_mul_X_sq_sub_one_add_one_div_two] at hs
      simp only [add_comp, mul_comp, C_comp, Nat.cast_zero, pow_zero, one_mul, pow_one, add_zero,
        zero_add] at hs ⊢
      push_cast
      have hc1 : C (2 * (r : ℝ) + 2) = C 2 * C ((r : ℝ) + 1) := by
        rw [← map_mul]; congr 1; ring
      have hc2 : C (2 * (2 * (r : ℝ) + 2)) = C 2 * C (2 * (r : ℝ) + 2) := by
        rw [← map_mul]
      have hc3 : C (-(2 * (r : ℝ) + 2)) = -C 2 * C ((r : ℝ) + 1) := by
        rw [← map_neg, ← map_mul]; congr 1; ring
      rw [hc1, hc2, hc3]
      linear_combination -C (2 : ℝ) * hs
    | succ m' =>
      have hnat : (((m' + 1 : ℕ) : ℤ) - 1).natAbs = m' := by omega
      rw [hnat]
      obtain ⟨k, hn_eq⟩ : ∃ k, n = m' + 1 + 2 * k := ⟨(n - (m' + 1)) / 2, by omega⟩
      subst hn_eq
      cases k with
      | zero =>
        rw [mul_zero, add_zero, zernikeRadial_self, Nat.add_sub_cancel, zernikeRadial_self,
          zernikeRadial_eq_zero_of_lt (by omega : m' + 1 - 2 < m' + 1), mul_zero, add_zero,
          pow_succ']
        ring_nf
      | succ r =>
        rw [zernikeRadial_eq_jacobiPoly (by omega) (by omega),
          zernikeRadial_eq_jacobiPoly (by omega) (by omega),
          zernikeRadial_eq_jacobiPoly (by omega) (by omega),
          show (m' + 1 + 2 * (r + 1) - (m' + 1)) / 2 = r + 1 by omega,
          show (m' + 1 + 2 * (r + 1) - 1 - m') / 2 = r + 1 by omega,
          show (m' + 1 + 2 * (r + 1) - 2 - (m' + 1)) / 2 = r by omega]
        have hs := congrArg (fun p : ℝ[X] ↦ p.comp (2 * X ^ 2 - 1))
          (jacobiPoly_param_shift_beta_cleared ℝ 0 ((m' : ℝ) + 1) r)
        simp only [add_comp, mul_comp, C_comp, add_sub_cancel_right, add_zero] at hs
        have hcastm : ((m' + 1 : ℕ) : ℝ) = (m' : ℝ) + 1 := by push_cast; ring
        have hc1 : C (((m' + 1 + 2 * (r + 1) : ℕ) : ℝ) + ((m' + 1 : ℕ) : ℝ)) =
            C 2 * C ((r : ℝ) + 1 + ((m' : ℝ) + 1)) := by
          rw [← map_mul]; congr 1; push_cast; ring
        have hc2 : C (2 * ((m' + 1 + 2 * (r + 1) : ℕ) : ℝ)) =
            C 2 * C (2 * ((r : ℝ) + 1) + ((m' : ℝ) + 1)) := by
          rw [← map_mul]; congr 1; push_cast; ring
        have hc3 : C (((m' + 1 : ℕ) : ℝ) - ((m' + 1 + 2 * (r + 1) : ℕ) : ℝ)) =
            -C 2 * C ((r : ℝ) + 1) := by
          rw [← map_neg, ← map_mul]; congr 1; push_cast; ring
        rw [hc1, hc2, hc3, hcastm, pow_succ]
        linear_combination -C (2 : ℝ) * X ^ (m' + 1) * hs
  · have h1 : zernikeRadial n m = 0 := zernikeRadial_of_not hvalid
    have h2 : zernikeRadial (n - 1) ((m : ℤ) - 1).natAbs = 0 := by
      apply zernikeRadial_of_not
      rintro ⟨hle, hev⟩
      apply hvalid
      cases m with
      | zero =>
        simp only [Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_one] at hle hev
        exact ⟨Nat.zero_le n, by omega⟩
      | succ m' =>
        have hnat : (((m' + 1 : ℕ) : ℤ) - 1).natAbs = m' := by omega
        rw [hnat] at hle hev
        exact ⟨by omega, by omega⟩
    have h3 : zernikeRadial (n - 2) m = 0 := by
      apply zernikeRadial_of_not
      rintro ⟨hle, hev⟩
      exact hvalid ⟨by omega, by omega⟩
    rw [h1, h2, h3]; simp

/-- **Prata--Rusch recurrence (divided form)** for `2 ≤ n` and arbitrary `m : ℕ`:
`R_n^m(X) = (2n / (n + m)) X R_{n-1}^{|m-1|}(X) + ((m - n) / (n + m)) R_{n-2}^m(X)`. -/
theorem zernikeRadial_prataRusch {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    zernikeRadial n m =
      C (2 * (n : ℝ) / ((n : ℝ) + (m : ℝ))) * X *
          zernikeRadial (n - 1) ((m : ℤ) - 1).natAbs +
        C (((m : ℝ) - (n : ℝ)) / ((n : ℝ) + (m : ℝ))) * zernikeRadial (n - 2) m := by
  have hden : (n : ℝ) + (m : ℝ) ≠ 0 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α := ℝ) m]
  apply mul_left_cancel₀ (C_ne_zero.mpr hden)
  rw [zernikeRadial_prataRusch_cleared hn m, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← map_mul, ← map_mul, mul_div_cancel₀ _ hden, mul_div_cancel₀ _ hden]

/-- **Shakibaei--Paramesran three-term recurrence** for `2 ≤ n` and arbitrary `m : ℕ`:
`R_n^m(X) = X (R_{n-1}^{|m-1|}(X) + R_{n-1}^{m+1}(X)) - R_{n-2}^m(X)`. -/
theorem zernikeRadial_shakibaeiParamesran {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    zernikeRadial n m =
      X * (zernikeRadial (n - 1) ((m : ℤ) - 1).natAbs + zernikeRadial (n - 1) (m + 1)) -
        zernikeRadial (n - 2) m := by
  by_cases hvalid : m ≤ n ∧ (n - m) % 2 = 0
  · rcases hvalid with ⟨hmn, heven⟩
    cases m with
    | zero =>
      have hpr := zernikeRadial_prataRusch hn 0
      simp only [Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_one, add_zero] at hpr ⊢
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      rw [hpr, show 2 * (n : ℝ) / (n : ℝ) = 2 by field_simp [hn0],
        show -(n : ℝ) / (n : ℝ) = -1 by field_simp [hn0]]
      simp only [C_ofNat, map_neg, map_one]
      ring
    | succ m' =>
      have hnat : (((m' + 1 : ℕ) : ℤ) - 1).natAbs = m' := by omega
      rw [hnat]
      obtain ⟨k, hn_eq⟩ : ∃ k, n = m' + 1 + 2 * k := ⟨(n - (m' + 1)) / 2, by omega⟩
      subst hn_eq
      cases k with
      | zero =>
        rw [mul_zero, add_zero, zernikeRadial_self, Nat.add_sub_cancel, zernikeRadial_self,
          zernikeRadial_eq_zero_of_lt (by omega : m' < m' + 2),
          zernikeRadial_eq_zero_of_lt (by omega : m' + 1 - 2 < m' + 1),
          add_zero, sub_zero, pow_succ']
      | succ r =>
        rw [zernikeRadial_eq_jacobiPoly (by omega) (by omega),
          zernikeRadial_eq_jacobiPoly (by omega) (by omega),
          zernikeRadial_eq_jacobiPoly (by omega) (by omega),
          zernikeRadial_eq_jacobiPoly (by omega) (by omega),
          show (m' + 1 + 2 * (r + 1) - (m' + 1)) / 2 = r + 1 by omega,
          show (m' + 1 + 2 * (r + 1) - 1 - m') / 2 = r + 1 by omega,
          show (m' + 1 + 2 * (r + 1) - 1 - (m' + 1 + 1)) / 2 = r by omega,
          show (m' + 1 + 2 * (r + 1) - 2 - (m' + 1)) / 2 = r by omega]
        have hA := congrArg (fun p : ℝ[X] ↦ p.comp (2 * X ^ 2 - 1))
          (jacobiPoly_param_shift_beta_cleared ℝ 0 ((m' : ℝ) + 1) r)
        have hB := congrArg (fun p : ℝ[X] ↦ p.comp (2 * X ^ 2 - 1))
          (one_add_X_mul_jacobiPoly_cleared ℝ 0 ((m' : ℝ) + 1) r)
        simp only [add_comp, mul_comp, C_comp, add_sub_cancel_right, add_zero] at hA
        rw [mul_comp, mul_comp, two_mul_X_sq_sub_one_add_one_div_two] at hB
        simp only [add_comp, mul_comp, C_comp, add_zero] at hB
        have hd_ne : (2 * (r : ℝ) + (m' : ℝ) + 3 : ℝ) ≠ 0 := by positivity
        have hcastm1 : ((m' + 1 : ℕ) : ℝ) = (m' : ℝ) + 1 := by push_cast; ring
        have hcastm2 : ((m' + 1 + 1 : ℕ) : ℝ) = (m' : ℝ) + 1 + 1 := by push_cast; ring
        have hcA1 : 2 * ((r : ℝ) + 1) + ((m' : ℝ) + 1) = 2 * (r : ℝ) + (m' : ℝ) + 3 := by ring
        have hcA2 : (r : ℝ) + 1 + ((m' : ℝ) + 1) = (r : ℝ) + (m' : ℝ) + 2 := by ring
        have hcB1 : 2 * (r : ℝ) + ((m' : ℝ) + 1) + 2 = 2 * (r : ℝ) + (m' : ℝ) + 3 := by ring
        have hcB2 : (r : ℝ) + ((m' : ℝ) + 1) + 1 = (r : ℝ) + (m' : ℝ) + 2 := by ring
        rw [hcA1, hcA2] at hA
        rw [hcB1, hcB2] at hB
        have hsum : C (2 * (r : ℝ) + (m' : ℝ) + 3) *
            ((jacobiPoly ℝ 0 (m' : ℝ) (r + 1)).comp (2 * X ^ 2 - 1) +
              X ^ 2 * (jacobiPoly ℝ 0 ((m' : ℝ) + 1 + 1) r).comp (2 * X ^ 2 - 1)) =
            C (2 * (r : ℝ) + (m' : ℝ) + 3) *
              ((jacobiPoly ℝ 0 ((m' : ℝ) + 1) (r + 1)).comp (2 * X ^ 2 - 1) +
                (jacobiPoly ℝ 0 ((m' : ℝ) + 1) r).comp (2 * X ^ 2 - 1)) := by
          have hcSum : C (2 * (r : ℝ) + (m' : ℝ) + 3) =
              C ((r : ℝ) + (m' : ℝ) + 2) + C ((r : ℝ) + 1) := by
            rw [← map_add]; congr 1; ring
          rw [mul_add, ← mul_assoc _ (X ^ 2), hA, hB, hcSum]
          ring
        have hpol := mul_left_cancel₀ (C_ne_zero.mpr hd_ne) hsum
        rw [hcastm1, hcastm2]
        have hP1 : (jacobiPoly ℝ 0 ((m' : ℝ) + 1) (r + 1)).comp (2 * X ^ 2 - 1) =
            (jacobiPoly ℝ 0 (m' : ℝ) (r + 1)).comp (2 * X ^ 2 - 1) +
              X ^ 2 * (jacobiPoly ℝ 0 ((m' : ℝ) + 1 + 1) r).comp (2 * X ^ 2 - 1) -
              (jacobiPoly ℝ 0 ((m' : ℝ) + 1) r).comp (2 * X ^ 2 - 1) := by
          linear_combination -hpol
        rw [hP1, pow_succ', show m' + 1 + 1 = (m' + 1) + 1 by omega, pow_succ', pow_succ']
        ring
  · have h1 : zernikeRadial n m = 0 := zernikeRadial_of_not hvalid
    have h2 : zernikeRadial (n - 1) ((m : ℤ) - 1).natAbs = 0 := by
      apply zernikeRadial_of_not; rintro ⟨hle, hev⟩; apply hvalid
      cases m with
      | zero =>
        simp only [Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_one] at hle hev
        exact ⟨Nat.zero_le n, by omega⟩
      | succ m' =>
        have hnat : (((m' + 1 : ℕ) : ℤ) - 1).natAbs = m' := by omega
        rw [hnat] at hle hev; exact ⟨by omega, by omega⟩
    have h3 : zernikeRadial (n - 1) (m + 1) = 0 := by
      apply zernikeRadial_of_not; rintro ⟨hle, hev⟩; exact hvalid ⟨by omega, by omega⟩
    have h4 : zernikeRadial (n - 2) m = 0 := by
      apply zernikeRadial_of_not; rintro ⟨hle, hev⟩; exact hvalid ⟨by omega, by omega⟩
    rw [h1, h2, h3, h4]; simp

/-- **Kintner fixed-azimuthal recurrence (cleared denominator form)** for `4 ≤ n` and arbitrary
`m : ℕ`:
`K₁ R_n^m = (K₂ X² + K₃) R_{n-2}^m + K₄ R_{n-4}^m`, where
`K₁ = (n + m)(n - m)(n - 2) / 2`, `K₂ = 2n(n - 1)(n - 2)`,
`K₃ = -m²(n - 1) - n(n - 1)(n - 2)`, and `K₄ = -n(n + m - 2)(n - m - 2) / 2`. -/
theorem zernikeRadial_kintner_cleared {n : ℕ} (hn : 4 ≤ n) (m : ℕ) :
    let k₁ : ℝ := ((n : ℝ) + (m : ℝ)) * ((n : ℝ) - (m : ℝ)) * ((n : ℝ) - 2) / 2
    let k₂ : ℝ := 2 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)
    let k₃ : ℝ := -((m : ℝ) ^ 2 * ((n : ℝ) - 1)) - (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)
    let k₄ : ℝ := -((n : ℝ) * ((n : ℝ) + (m : ℝ) - 2) * ((n : ℝ) - (m : ℝ) - 2)) / 2
    C k₁ * zernikeRadial n m =
      (C k₂ * X ^ 2 + C k₃) * zernikeRadial (n - 2) m + C k₄ * zernikeRadial (n - 4) m := by
  intro k₁ k₂ k₃ k₄
  by_cases hvalid : m ≤ n ∧ (n - m) % 2 = 0
  · rcases hvalid with ⟨hmn, heven⟩
    obtain ⟨k, hn_eq⟩ : ∃ k, n = m + 2 * k := ⟨(n - m) / 2, by omega⟩
    subst hn_eq
    cases k with
    | zero =>
      have hk1 : k₁ = 0 := by dsimp [k₁]; simp
      rw [hk1, map_zero, zero_mul, mul_zero, add_zero,
        zernikeRadial_eq_zero_of_lt (by omega : m - 2 < m),
        zernikeRadial_eq_zero_of_lt (by omega : m - 4 < m),
        mul_zero, mul_zero, add_zero]
    | succ k' =>
      cases k' with
      | zero =>
        have hk4 : k₄ = 0 := by dsimp [k₄]; push_cast; ring
        rw [zernikeRadial_eq_zero_of_lt (by omega : m + 2 * 1 - 4 < m), hk4, mul_zero, add_zero,
          show m + 2 * 1 = m + 2 by omega, show m + 2 - 2 = m by omega,
          zernikeRadial_add_two, zernikeRadial_self]
        have hk1 : k₁ = 2 * (m : ℝ) * ((m : ℝ) + 1) := by dsimp [k₁]; push_cast; ring
        have hk2 : k₂ = 2 * (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) := by
          dsimp [k₂]; push_cast; ring
        have hk3 : k₃ = -(2 * (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 1)) := by
          dsimp [k₃]; push_cast; ring
        rw [hk1, hk2, hk3]
        simp only [map_mul, map_neg]
        ring
      | succ r =>
        rw [zernikeRadial_eq_jacobiPoly (by omega) (by omega),
          zernikeRadial_eq_jacobiPoly (by omega) (by omega),
          zernikeRadial_eq_jacobiPoly (by omega) (by omega),
          show (m + 2 * (r + 1 + 1) - m) / 2 = r + 2 by omega,
          show (m + 2 * (r + 1 + 1) - 2 - m) / 2 = r + 1 by omega,
          show (m + 2 * (r + 1 + 1) - 4 - m) / 2 = r by omega]
        have hrec := congrArg (fun p : ℝ[X] ↦ p.comp (2 * X ^ 2 - 1))
          (jacobiPoly_three_term_cleared ℝ 0 (m : ℝ) r)
        simp only [sub_comp, mul_comp, add_comp, C_comp, X_comp, add_zero] at hrec
        have hz2 : (0 : ℝ) ^ 2 - (m : ℝ) ^ 2 = -((m : ℝ) ^ 2) := by ring
        rw [hz2] at hrec
        have hc1 : k₁ = 2 * ((r : ℝ) + 2) * ((r : ℝ) + (m : ℝ) + 2) *
            (2 * (r : ℝ) + (m : ℝ) + 2) := by
          dsimp [k₁]; push_cast; ring
        have hc4 : k₄ = -(2 * ((r : ℝ) + 1) * ((r : ℝ) + 1 + (m : ℝ)) *
            (2 * (r : ℝ) + (m : ℝ) + 4)) := by
          dsimp [k₄]; push_cast; ring
        have hmid : C k₂ * X ^ 2 + C k₃ =
            C (2 * (r : ℝ) + (m : ℝ) + 3) *
              (C ((2 * (r : ℝ) + (m : ℝ) + 2) * (2 * (r : ℝ) + (m : ℝ) + 4)) * (2 * X ^ 2 - 1) +
                C (-((m : ℝ) ^ 2))) := by
          have hk2 : k₂ = (2 * (r : ℝ) + (m : ℝ) + 3) *
              ((2 * (r : ℝ) + (m : ℝ) + 2) * (2 * (r : ℝ) + (m : ℝ) + 4)) * 2 := by
            dsimp [k₂]; push_cast; ring
          have hk3 : k₃ = -((2 * (r : ℝ) + (m : ℝ) + 3) *
              ((2 * (r : ℝ) + (m : ℝ) + 2) * (2 * (r : ℝ) + (m : ℝ) + 4))) +
              (2 * (r : ℝ) + (m : ℝ) + 3) * -((m : ℝ) ^ 2) := by
            dsimp [k₃]; push_cast; ring
          rw [hk2, hk3]
          simp only [C_ofNat, map_add, map_mul, map_neg]
          ring
        rw [hc1, hmid, hc4]
        simp only [map_neg] at hrec ⊢
        linear_combination X ^ m * hrec
  · have h1 : zernikeRadial n m = 0 := zernikeRadial_of_not hvalid
    have h2 : zernikeRadial (n - 2) m = 0 := by
      apply zernikeRadial_of_not; rintro ⟨hle, hev⟩; exact hvalid ⟨by omega, by omega⟩
    have h3 : zernikeRadial (n - 4) m = 0 := by
      apply zernikeRadial_of_not; rintro ⟨hle, hev⟩; exact hvalid ⟨by omega, by omega⟩
    rw [h1, h2, h3]; simp

/-- **Kintner fixed-azimuthal recurrence (divided form)** for `4 ≤ n` whenever the denominator
`k₁ = (n + m)(n - m)(n - 2) / 2` is nonzero (i.e., `m ≠ n`). -/
theorem zernikeRadial_kintner {n : ℕ} (hn : 4 ≤ n) {m : ℕ} (hm : m ≠ n) :
    let k₁ : ℝ := ((n : ℝ) + (m : ℝ)) * ((n : ℝ) - (m : ℝ)) * ((n : ℝ) - 2) / 2
    let k₂ : ℝ := 2 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)
    let k₃ : ℝ := -((m : ℝ) ^ 2 * ((n : ℝ) - 1)) - (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)
    let k₄ : ℝ := -((n : ℝ) * ((n : ℝ) + (m : ℝ) - 2) * ((n : ℝ) - (m : ℝ) - 2)) / 2
    zernikeRadial n m =
      C k₁⁻¹ * ((C k₂ * X ^ 2 + C k₃) * zernikeRadial (n - 2) m +
        C k₄ * zernikeRadial (n - 4) m) := by
  intro k₁ k₂ k₃ k₄
  have hk1 : k₁ ≠ 0 := by
    dsimp [k₁]
    have hnm : (n : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm.symm)
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hadd : (n : ℝ) + (m : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hsub2 : (n : ℝ) - 2 ≠ 0 := by linarith
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hadd hnm) hsub2) two_ne_zero
  have hcl := zernikeRadial_kintner_cleared hn m
  dsimp only at hcl
  apply mul_left_cancel₀ (C_ne_zero.mpr hk1)
  rw [hcl, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hk1, map_one, one_mul]

/-- **Sharpness witness for Kintner's recurrence**: at `(n, m) = (4, 4)` the Kintner denominator
`K₁(4, 4)` vanishes while `zernikeRadial 4 4 = X ^ 4 ≠ 0`. -/
theorem zernikeRadial_kintner_singular_witness :
    (((4 : ℝ) + 4) * ((4 : ℝ) - 4) * ((4 : ℝ) - 2) / 2 = 0) ∧
      zernikeRadial 4 4 = X ^ 4 ∧ zernikeRadial 4 4 ≠ 0 := by
  refine ⟨by norm_num, zernikeRadial_self 4, ?_⟩
  rw [zernikeRadial_self 4]
  exact pow_ne_zero 4 X_ne_zero

end Recurrences

end Polynomial
