module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dirichlet--Mehler Integral Representation of Legendre Polynomials

Develops Bonnet's three-term recurrence for the classical real Legendre polynomials
`Polynomial.legendre` (extending the `Polynomial` namespace alongside
`PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre`) and proves the real
trigonometric and complex Dirichlet--Mehler integral representations of $P_n(\cos u)$ for
$0 < u < \pi$.

## Main declarations

* `Polynomial.legendre_succ_two_mul`: Bonnet's three-term recurrence
  $(n + 2) P_{n+2}(X) - (2n + 3) X P_{n+1}(X) + (n + 1) P_n(X) = 0$.
* `Polynomial.legendre_cos_two_mul_eq_integral`: real trigonometric integral representation
  $P_n(\cos(2\alpha)) = \frac{2}{\pi} \int_0^\alpha
  \frac{\cos((2n+1)\theta)}{\sqrt{\sin^2\alpha - \sin^2\theta}}\,\mathrm{d}\theta$
  for $0 < \alpha < \pi / 2$.
* `Polynomial.legendre_cos_eq_integral`: complex Dirichlet--Mehler integral representation
  $P_n(\cos u) = -\frac{\mathrm{i}}{\pi\sqrt{2}} \int_u^{2\pi - u}
  \frac{\mathrm{e}^{\mathrm{i}(n + 1/2)t}}{\sqrt{\cos u - \cos t}}\,\mathrm{d}t$
  for $0 < u < \pi$.

## References

* N. Ya. Vilenkin, *Special Functions and the Theory of Group Representations*,
  Chapter III, §5.4.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Polynomial

section BonnetRecurrence

private lemma nat_choose_bonnet_identity {n m : ℕ} (hmn : m ≤ n) :
    ((n + 2 : ℤ) * ((n + 2).choose (m + 1) : ℤ) * ((n + m + 3).choose (n + 2) : ℤ) -
      (2 * (n : ℤ) + 3) *
        (((n + 1).choose (m + 1) : ℤ) * ((n + m + 2).choose (n + 1) : ℤ) +
          2 * (((n + 1).choose m : ℤ) * ((n + m + 1).choose (n + 1) : ℤ))) +
      (n + 1 : ℤ) * (n.choose (m + 1) : ℤ) * ((n + m + 1).choose n : ℤ)) = 0 := by
  have hm1_ne : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hnm1_ne : ((n : ℚ) + 1 - m) ≠ 0 := by
    have : (m : ℚ) ≤ n := Nat.cast_le.2 hmn
    linarith
  have hn1_ne : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hn2_ne : ((n : ℚ) + 2) ≠ 0 := by positivity
  have h1 : (((n + 2).choose (m + 1) : ℚ)) =
      ((n + 2 : ℚ) / (n + 1 - m)) * ((n + 1).choose (m + 1) : ℚ) := by
    have hnat : (n + 1 - m) * (n + 2).choose (m + 1) = (n + 2) * (n + 1).choose (m + 1) := by
      have h := Nat.choose_mul_succ_eq (n + 1) (m + 1)
      have hsub : n + 1 + 1 - (m + 1) = n + 1 - m := by omega
      rw [hsub] at h
      linarith
    have hq : ((n : ℚ) + 1 - m) * ((n + 2).choose (m + 1) : ℚ) =
        (n + 2 : ℚ) * ((n + 1).choose (m + 1) : ℚ) := by
      have hzn := congr_arg (Nat.cast : ℕ → ℚ) hnat
      push_cast [show m ≤ n + 1 by omega] at hzn
      exact hzn
    field_simp [hnm1_ne]
    linarith
  have h2 : ((n.choose (m + 1) : ℚ)) =
      ((n - m : ℚ) / (n + 1 : ℚ)) * ((n + 1).choose (m + 1) : ℚ) := by
    have hnat := Nat.choose_mul_succ_eq n (m + 1)
    have hsub : n + 1 - (m + 1) = n - m := by omega
    rw [hsub] at hnat
    have hq : ((n : ℚ) + 1) * (n.choose (m + 1) : ℚ) =
        ((n : ℚ) - m) * ((n + 1).choose (m + 1) : ℚ) := by
      have hzn := congr_arg (Nat.cast : ℕ → ℚ) hnat
      push_cast [hmn] at hzn
      linarith
    field_simp [hn1_ne]
    linarith
  have h3 : (((n + 1).choose m : ℚ)) =
      ((m + 1 : ℚ) / (n + 1 - m)) * ((n + 1).choose (m + 1) : ℚ) := by
    have hnat := Nat.choose_succ_right_eq (n + 1) m
    have hq : ((m : ℚ) + 1) * ((n + 1).choose (m + 1) : ℚ) =
        ((n : ℚ) + 1 - m) * ((n + 1).choose m : ℚ) := by
      have hzn := congr_arg (Nat.cast : ℕ → ℚ) hnat
      push_cast [show m ≤ n + 1 by omega] at hzn
      linarith
    field_simp [hnm1_ne]
    linarith
  have hb1 : (((n + m + 3).choose (n + 2) : ℚ)) =
      ((n + m + 3 : ℚ) * (n + m + 2 : ℚ) / ((n + 2 : ℚ) * (m + 1 : ℚ))) *
        ((n + m + 1).choose (n + 1) : ℚ) := by
    have ha1 := Nat.add_one_mul_choose_eq (n + m + 2) (n + 1)
    have ha2 := Nat.choose_mul_succ_eq (n + m + 1) (n + 1)
    have hsub : n + m + 1 + 1 - (n + 1) = m + 1 := by omega
    rw [hsub] at ha2
    have hq1 : ((n : ℚ) + m + 3) * ((n + m + 2).choose (n + 1) : ℚ) =
        ((n + m + 3).choose (n + 2) : ℚ) * (n + 2 : ℚ) := by
      have hzn := congr_arg (Nat.cast : ℕ → ℚ) ha1
      push_cast at hzn
      linarith
    have hq2 : ((m : ℚ) + 1) * ((n + m + 2).choose (n + 1) : ℚ) =
        (n + m + 2 : ℚ) * ((n + m + 1).choose (n + 1) : ℚ) := by
      have hzn := congr_arg (Nat.cast : ℕ → ℚ) ha2
      push_cast at hzn
      linarith
    field_simp [hm1_ne, hn2_ne]
    nlinarith
  have hb2 : (((n + m + 2).choose (n + 1) : ℚ)) =
      ((n + m + 2 : ℚ) / (m + 1 : ℚ)) * ((n + m + 1).choose (n + 1) : ℚ) := by
    have ha2 := Nat.choose_mul_succ_eq (n + m + 1) (n + 1)
    have hsub : n + m + 1 + 1 - (n + 1) = m + 1 := by omega
    rw [hsub] at ha2
    have hq2 : ((m : ℚ) + 1) * ((n + m + 2).choose (n + 1) : ℚ) =
        (n + m + 2 : ℚ) * ((n + m + 1).choose (n + 1) : ℚ) := by
      have hzn := congr_arg (Nat.cast : ℕ → ℚ) ha2
      push_cast at hzn
      linarith
    field_simp [hm1_ne]
    linarith
  have hb3 : (((n + m + 1).choose n : ℚ)) =
      ((n + 1 : ℚ) / (m + 1 : ℚ)) * ((n + m + 1).choose (n + 1) : ℚ) := by
    have ha3 := Nat.choose_succ_right_eq (n + m + 1) n
    have hsub : n + m + 1 - n = m + 1 := by omega
    rw [hsub] at ha3
    have hq3 : ((n : ℚ) + 1) * ((n + m + 1).choose (n + 1) : ℚ) =
        ((m : ℚ) + 1) * ((n + m + 1).choose n : ℚ) := by
      have hzn := congr_arg (Nat.cast : ℕ → ℚ) ha3
      push_cast at hzn
      linarith
    field_simp [hm1_ne]
    linarith
  refine Int.cast_injective (α := ℚ) ?_
  push_cast
  rw [h1, h2, h3, hb1, hb2, hb3]
  field_simp [hm1_ne, hnm1_ne, hn1_ne, hn2_ne]
  ring

private lemma coeff_shiftedLegendre_bonnet (n k : ℕ) :
    ((n + 2 : ℤ) * (shiftedLegendre (n + 2)).coeff k -
      (2 * (n : ℤ) + 3) *
        ((shiftedLegendre (n + 1)).coeff k -
          2 * (if k = 0 then 0 else (shiftedLegendre (n + 1)).coeff (k - 1))) +
      (n + 1 : ℤ) * (shiftedLegendre n).coeff k) = 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [coeff_shiftedLegendre]
    ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    simp only [Nat.add_one_ne_zero, ↓reduceIte, coeff_shiftedLegendre]
    by_cases hmn : n + 1 < m
    · have h1 : n + 2 < m + 1 := by omega
      have h2 : n + 1 < m + 1 := by omega
      have h3 : n < m + 1 := by omega
      simp [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2,
        Nat.choose_eq_zero_of_lt h3, Nat.choose_eq_zero_of_lt hmn]
    · push Not at hmn
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · rw [Nat.succ_eq_add_one, Nat.choose_eq_zero_of_lt (show n < n + 2 by omega),
          Nat.choose_self, Nat.choose_succ_self, Nat.add_sub_cancel, Nat.choose_self]
        have hb : (n + 2) * (2 * n + 4).choose (n + 2) =
            2 * (2 * n + 3) * (2 * n + 2).choose (n + 1) := by
          have h1 := Nat.add_one_mul_choose_eq (2 * n + 3) (n + 1)
          have h2 := Nat.choose_mul_succ_eq (2 * n + 2) (n + 1)
          have h3 : 2 * n + 2 + 1 - (n + 1) = n + 2 := by omega
          rw [h3] at h2
          have hq1 : ((2 * n + 4 : ℚ)) * ((2 * n + 3).choose (n + 1) : ℚ) =
              ((2 * n + 4).choose (n + 2) : ℚ) * (n + 2 : ℚ) := by
            have hzn := congr_arg (Nat.cast : ℕ → ℚ) h1; push_cast at hzn; linarith
          have hq2 : ((n + 2 : ℚ)) * ((2 * n + 3).choose (n + 1) : ℚ) =
              (2 * n + 3 : ℚ) * ((2 * n + 2).choose (n + 1) : ℚ) := by
            have hzn := congr_arg (Nat.cast : ℕ → ℚ) h2; push_cast at hzn; linarith
          have hq : ((n : ℚ) + 2) * ((2 * n + 4).choose (n + 2) : ℚ) =
              2 * (2 * (n : ℚ) + 3) * ((2 * n + 2).choose (n + 1) : ℚ) := by
            have h4 : (2 * n + 4 : ℚ) = 2 * ((n : ℚ) + 2) := by ring
            have hn2 : ((n : ℚ) + 2) ≠ 0 := by positivity
            nlinarith
          exact_mod_cast hq
        zify at hb
        have hp1 : (-1 : ℤ) ^ (n + 1 + 1) = (-1 : ℤ) ^ n := by
          rw [show n + 1 + 1 = n + 2 by omega, pow_add]; ring
        have hp2 : (-1 : ℤ) ^ (n + 1) = -((-1 : ℤ) ^ n) := by rw [pow_succ]; ring
        rw [show n + 2 + (n + 1 + 1) = 2 * n + 4 by omega,
          show n + 1 + (n + 1) = 2 * n + 2 by omega, hp1, hp2]
        simp only [Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, zero_mul]
        linear_combination (-1 : ℤ) ^ n * hb
      · have hle : m ≤ n := by omega
        have hid := nat_choose_bonnet_identity hle
        have hpow : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by rw [pow_succ]; ring
        rw [show m + 1 - 1 = m by omega]
        rw [show n + 2 + (m + 1) = n + m + 3 by omega,
          show n + 1 + (m + 1) = n + m + 2 by omega,
          show n + 1 + m = n + m + 1 by omega,
          show n + (m + 1) = n + m + 1 by omega, hpow]
        linear_combination -((-1 : ℤ) ^ m) * hid

/-- Bonnet's three-term recurrence for the classical real Legendre polynomials:
$(n + 2) P_{n+2}(X) - (2n + 3) X P_{n+1}(X) + (n + 1) P_n(X) = 0$. -/
theorem legendre_succ_two_mul (n : ℕ) :
    C ((n : ℝ) + 2) * legendre (n + 2) - C (2 * (n : ℝ) + 3) * X * legendre (n + 1) +
      C ((n : ℝ) + 1) * legendre n = 0 := by
  have hshifted :
      C ((n + 2 : ℤ)) * shiftedLegendre (n + 2) -
        C (2 * (n : ℤ) + 3) * (1 - 2 * X) * shiftedLegendre (n + 1) +
        C ((n + 1 : ℤ)) * shiftedLegendre n = 0 := by
    ext k
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_zero]
    have hmul : ((1 - 2 * (X : ℤ[X])) * shiftedLegendre (n + 1)).coeff k =
        (shiftedLegendre (n + 1)).coeff k -
          2 * (if k = 0 then 0 else (shiftedLegendre (n + 1)).coeff (k - 1)) := by
      rw [sub_mul, one_mul, coeff_sub, mul_assoc]
      have h2 : (2 * (X * shiftedLegendre (n + 1))).coeff k =
          2 * (if k = 0 then 0 else (shiftedLegendre (n + 1)).coeff (k - 1)) := by
        rw [show (2 : ℤ[X]) = C 2 by rfl, coeff_C_mul]
        rcases k with _ | k
        · simp
        · simp [coeff_X_mul]
      rw [h2]
    rw [show C (2 * (n : ℤ) + 3) * (1 - 2 * X) * shiftedLegendre (n + 1) =
        C (2 * (n : ℤ) + 3) * ((1 - 2 * X) * shiftedLegendre (n + 1)) by ring,
      coeff_C_mul, hmul]
    exact_mod_cast coeff_shiftedLegendre_bonnet n k
  apply Polynomial.funext
  intro x
  have heval := congr_arg (fun p : ℤ[X] ↦ p.eval₂ (algebraMap ℤ ℝ) ((1 - x) / 2)) hshifted
  simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_one, eval₂_X, eval₂_zero,
    eval₂_ofNat, eval₂_natCast, map_add, map_mul, map_one, eq_intCast,
    Int.cast_natCast, Int.cast_ofNat] at heval
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero, legendre_eval, aeval_def]
  linear_combination heval

end BonnetRecurrence

section TrigonometricIntegral

private lemma sin_sq_sub_sin_sq_pos {α θ : ℝ} (hαπ : α < Real.pi / 2)
    (hθ0 : 0 ≤ θ) (hθα : θ < α) :
    0 < Real.sin α ^ 2 - Real.sin θ ^ 2 := by
  have hsin : Real.sin θ < Real.sin α :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hθα
  have hnonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  nlinarith

private lemma deriv_trig_recurrence_kernel (n : ℕ) {α θ : ℝ} (hαπ : α < Real.pi / 2)
    (hθ0 : 0 < θ) (hθα : θ < α) :
    HasDerivAt (fun t ↦ Real.sin ((2 * (n : ℝ) + 1) * t) *
        Real.sqrt (Real.sin α ^ 2 - Real.sin t ^ 2))
      ((1 / 2 : ℝ) *
        (((n : ℝ) + 1) * Real.cos ((2 * ((n + 1 : ℕ) : ℝ) + 1) * θ) -
          (2 * (n : ℝ) + 1) * Real.cos (2 * α) * Real.cos ((2 * (n : ℝ) + 1) * θ) +
          (n : ℝ) * Real.cos ((2 * ((n - 1 : ℕ) : ℝ) + 1) * θ)) /
        Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)) θ := by
  have hpos := sin_sq_sub_sin_sq_pos hαπ hθ0.le hθα
  have hsq : HasDerivAt (fun t ↦ Real.sin α ^ 2 - Real.sin t ^ 2)
      (-2 * Real.sin θ * Real.cos θ) θ := by
    have hs : HasDerivAt (fun t ↦ Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
      have hpow := (hasDerivAt_pow 2 (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)
      simpa [Function.comp_def] using hpow.congr_deriv (by ring)
    exact ((hasDerivAt_const θ (Real.sin α ^ 2)).fun_sub hs).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (Real.sin α ^ 2 - Real.sin t ^ 2))
      ((-2 * Real.sin θ * Real.cos θ) / (2 * Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2))) θ :=
    hsq.sqrt hpos.ne'
  have hsin : HasDerivAt (fun t ↦ Real.sin ((2 * (n : ℝ) + 1) * t))
      (Real.cos ((2 * (n : ℝ) + 1) * θ) * (2 * (n : ℝ) + 1)) θ := by
    have hcomp := (Real.hasDerivAt_sin ((2 * (n : ℝ) + 1) * θ)).comp θ
      ((hasDerivAt_id θ).const_mul (2 * (n : ℝ) + 1))
    simpa [Function.comp_def, mul_one] using hcomp
  convert hsin.mul hsqrt using 1
  have hsqrt_ne : Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsqrt_sq : Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) ^ 2 =
      Real.sin α ^ 2 - Real.sin θ ^ 2 := Real.sq_sqrt hpos.le
  have hcos_sub : Real.cos (2 * θ) - Real.cos (2 * α) = 2 * (Real.sin α ^ 2 - Real.sin θ ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_two_mul, Real.cos_sq' θ, Real.cos_sq' α]; ring
  have hprod1 : 2 * Real.cos (θ * (2 * (n : ℝ) + 1)) * Real.cos (2 * θ) =
      Real.cos ((2 * (n : ℝ) + 3) * θ) + Real.cos ((2 * (n : ℝ) - 1) * θ) := by
    rw [mul_comm θ, Real.two_mul_cos_mul_cos, add_comm]
    congr 1 <;> congr 1 <;> ring
  have hprod2 : 2 * Real.sin (θ * (2 * (n : ℝ) + 1)) * Real.sin (2 * θ) =
      Real.cos ((2 * (n : ℝ) - 1) * θ) - Real.cos ((2 * (n : ℝ) + 3) * θ) := by
    rw [mul_comm θ, Real.two_mul_sin_mul_sin]
    congr 1 <;> congr 1 <;> ring
  have hsin2θ : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  field_simp [hsqrt_ne]
  rw [hsqrt_sq]
  rcases n with _ | m
  · simp only [Nat.cast_zero, Nat.zero_sub, Nat.cast_one, zero_mul, zero_add,
      one_mul, add_zero, mul_one]
    have hcos3 : Real.cos ((2 + 1 : ℝ) * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
      rw [show (2 + 1 : ℝ) * θ = 3 * θ by ring, Real.cos_three_mul]
    rw [show θ * (2 * (0 : ℝ) + 1) = θ by ring, hcos3, Real.cos_two_mul α,
      show Real.cos θ ^ 3 = Real.cos θ * Real.cos θ ^ 2 by ring,
      Real.cos_sq' θ, Real.cos_sq' α]
    ring
  · have hcast : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
    rw [hcast]
    have hp1 : 2 * Real.cos (θ * (2 * ((m + 1 : ℕ) : ℝ) + 1)) * Real.cos (2 * θ) =
        Real.cos ((2 * ((m + 1 + 1 : ℕ) : ℝ) + 1) * θ) +
          Real.cos (θ * (2 * (m : ℝ) + 1)) := by
      rw [hprod1]; push_cast; congr 1 <;> congr 1 <;> ring
    have hp2 : 2 * Real.sin (θ * (2 * ((m + 1 : ℕ) : ℝ) + 1)) * Real.sin (2 * θ) =
        Real.cos (θ * (2 * (m : ℝ) + 1)) -
          Real.cos ((2 * ((m + 1 + 1 : ℕ) : ℝ) + 1) * θ) := by
      rw [hprod2]; push_cast; congr 1 <;> congr 1 <;> ring
    symm
    calc
      2 * ((2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.cos (θ * (2 * ((m + 1 : ℕ) : ℝ) + 1)) *
            (Real.sin α ^ 2 - Real.sin θ ^ 2) +
          -(Real.sin θ * Real.sin (θ * (2 * ((m + 1 : ℕ) : ℝ) + 1)) * Real.cos θ))
        = (2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.cos (θ * (2 * ((m + 1 : ℕ) : ℝ) + 1)) *
              (Real.cos (2 * θ) - Real.cos (2 * α)) -
            Real.sin (θ * (2 * ((m + 1 : ℕ) : ℝ) + 1)) * Real.sin (2 * θ) := by
          rw [hcos_sub, hsin2θ]; ring
      _ = (1 / 2 : ℝ) * ((2 * ((m + 1 : ℕ) : ℝ) + 1) *
              (2 * Real.cos (θ * (2 * ((m + 1 : ℕ) : ℝ) + 1)) * Real.cos (2 * θ)) -
            2 * Real.sin (θ * (2 * ((m + 1 : ℕ) : ℝ) + 1)) * Real.sin (2 * θ)) -
            (2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.cos (2 * α) *
              Real.cos (θ * (2 * ((m + 1 : ℕ) : ℝ) + 1)) := by ring
      _ = (((m + 1 : ℕ) : ℝ) + 1) * Real.cos ((2 * ((m + 1 + 1 : ℕ) : ℝ) + 1) * θ) -
            (2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.cos (2 * α) *
              Real.cos (θ * (2 * ((m + 1 : ℕ) : ℝ) + 1)) +
            ((m + 1 : ℕ) : ℝ) * Real.cos (θ * (2 * (m : ℝ) + 1)) := by
          rw [hp1, hp2]; push_cast; ring

private lemma intervalIntegrable_inv_sqrt_sin_sq_sub {α : ℝ}
    (hα0 : 0 < α) (hαπ : α < Real.pi / 2) :
    IntervalIntegrable (fun θ ↦ 1 / Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)) volume 0 α := by
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hαπ⟩
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hdom : IntervalIntegrable
      (fun θ ↦ (Real.sqrt (Real.sin α * Real.cos α))⁻¹ * (α - θ) ^ (-(1 / 2 : ℝ))) volume 0 α := by
    refine IntervalIntegrable.const_mul ?_ _
    have h1 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := α)
      (r := -(1 / 2 : ℝ)) (by norm_num)
    simpa [sub_eq_add_neg] using (h1.comp_sub_left α).symm
  refine hdom.mono_fun' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    exact measurable_const.div
      ((continuous_const.sub (Real.continuous_sin.pow 2)).sqrt.measurable)
  · rw [uIoc_of_le hα0.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) fun θ hθ ↦ ?_
    simp only [mem_ofPred_eq, mem_Ioo] at hθ
    have hpos := sin_sq_sub_sin_sq_pos hαπ hθ.1.le hθ.2
    have hnorm : ‖1 / Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)‖ =
        1 / Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) :=
      Real.norm_of_nonneg (by positivity)
    change ‖1 / Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)‖ ≤ _
    dsimp only
    rw [hnorm]
    have hmv : Real.sin α - Real.sin θ ≥ Real.cos α * (α - θ) := by
      have ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hθ.2
        Real.continuous_sin.continuousOn (fun x _ ↦ Real.hasDerivAt_sin x)
      have hcos_le : Real.cos α ≤ Real.cos ξ :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hξ.1, hθ.1]) (by linarith [hξ.2]) hξ.2.le
      have hαθ : α - θ ≠ 0 := sub_ne_zero.2 hθ.2.ne'
      have hslope : Real.sin α - Real.sin θ = Real.cos ξ * (α - θ) := by
        rw [hξeq, div_mul_cancel₀ _ hαθ]
      nlinarith [show 0 < α - θ by linarith]
    have hsum_ge : Real.sin α + Real.sin θ ≥ Real.sin α := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith)
      linarith
    have hprod_ge : Real.sin α ^ 2 - Real.sin θ ^ 2 ≥ (Real.sin α * Real.cos α) * (α - θ) := by
      have hdiff_nn : 0 ≤ Real.sin α - Real.sin θ := by nlinarith [hc.le, hθ.2]
      calc
        (Real.sin α * Real.cos α) * (α - θ)
          = Real.sin α * (Real.cos α * (α - θ)) := by ring
        _ ≤ Real.sin α * (Real.sin α - Real.sin θ) := mul_le_mul_of_nonneg_left hmv hsin_pos.le
        _ ≤ (Real.sin α + Real.sin θ) * (Real.sin α - Real.sin θ) :=
            mul_le_mul_of_nonneg_right hsum_ge hdiff_nn
        _ = Real.sin α ^ 2 - Real.sin θ ^ 2 := by ring
    have hsqrt_ge : Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) ≥
        Real.sqrt (Real.sin α * Real.cos α) * (α - θ) ^ (1 / 2 : ℝ) := by
      calc
        Real.sqrt (Real.sin α * Real.cos α) * (α - θ) ^ (1 / 2 : ℝ)
          = Real.sqrt (Real.sin α * Real.cos α) * Real.sqrt (α - θ) := by
              rw [← Real.sqrt_eq_rpow (α - θ)]
        _ = Real.sqrt ((Real.sin α * Real.cos α) * (α - θ)) :=
              (Real.sqrt_mul (by positivity) (α - θ)).symm
        _ ≤ Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) := Real.sqrt_le_sqrt hprod_ge
    rw [one_div, Real.rpow_neg (by linarith), ← mul_inv]
    exact inv_anti₀ (mul_pos (Real.sqrt_pos.2 (by positivity))
      (Real.rpow_pos_of_pos (by linarith) _)) hsqrt_ge

private lemma intervalIntegrable_cos_div_sqrt_sin_sq_sub (n : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hαπ : α < Real.pi / 2) :
    IntervalIntegrable (fun θ ↦ Real.cos ((2 * (n : ℝ) + 1) * θ) /
      Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)) volume 0 α := by
  refine (intervalIntegrable_inv_sqrt_sin_sq_sub hα0 hαπ).mono_fun' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable.div
      ((continuous_const.sub (Real.continuous_sin.pow 2)).sqrt.measurable)
  · rw [uIoc_of_le hα0.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) fun θ hθ ↦ ?_
    simp only [mem_ofPred_eq, mem_Ioo] at hθ
    have hpos := sin_sq_sub_sin_sq_pos hαπ hθ.1.le hθ.2
    have hnorm : ‖Real.cos ((2 * (n : ℝ) + 1) * θ) / Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)‖ =
        |Real.cos ((2 * (n : ℝ) + 1) * θ)| / Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.2 hpos)]
    change ‖Real.cos ((2 * (n : ℝ) + 1) * θ) / Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)‖ ≤ _
    dsimp only
    rw [hnorm, div_eq_mul_inv, one_div]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)

private lemma intervalIntegrable_sin_div_sqrt_sin_sq_sub (n : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hαπ : α < Real.pi / 2) :
    IntervalIntegrable (fun θ ↦ Real.sin ((2 * (n : ℝ) + 1) * θ) /
      Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)) volume 0 α := by
  refine (intervalIntegrable_inv_sqrt_sin_sq_sub hα0 hαπ).mono_fun' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.div
      ((continuous_const.sub (Real.continuous_sin.pow 2)).sqrt.measurable)
  · rw [uIoc_of_le hα0.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) fun θ hθ ↦ ?_
    simp only [mem_ofPred_eq, mem_Ioo] at hθ
    have hpos := sin_sq_sub_sin_sq_pos hαπ hθ.1.le hθ.2
    have hnorm : ‖Real.sin ((2 * (n : ℝ) + 1) * θ) / Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)‖ =
        |Real.sin ((2 * (n : ℝ) + 1) * θ)| / Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.2 hpos)]
    change ‖Real.sin ((2 * (n : ℝ) + 1) * θ) / Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)‖ ≤ _
    dsimp only
    rw [hnorm, div_eq_mul_inv, one_div]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)

private lemma integral_sin_substitution {α : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi / 2)
    {g : ℝ → ℝ} :
    ∫ θ in (0 : ℝ)..α, g (Real.sin θ / Real.sin α) * (Real.cos θ / Real.sin α) =
      ∫ w in (0 : ℝ)..1, g w := by
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  rw [intervalIntegral.integral_of_le hα0.le, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have himg : (fun θ ↦ Real.sin θ / Real.sin α) '' Ioo 0 α = Ioo 0 1 := by
    ext w
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨θ, ⟨hθ0, hθα⟩, rfl⟩
      refine ⟨div_pos (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)) hsin_pos, ?_⟩
      rw [div_lt_one hsin_pos]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hθα
    · rintro ⟨hw0, hw1⟩
      refine ⟨Real.arcsin (w * Real.sin α), ⟨?_, ?_⟩, ?_⟩
      · exact Real.arcsin_pos.2 (mul_pos hw0 hsin_pos)
      · calc
          Real.arcsin (w * Real.sin α) < Real.arcsin (Real.sin α) :=
            Real.arcsin_lt_arcsin (by nlinarith) (mul_lt_of_lt_one_left hsin_pos hw1)
              (Real.sin_le_one α)
          _ = α := Real.arcsin_sin (by linarith) (by linarith)
      · rw [Real.sin_arcsin (by nlinarith) (by nlinarith [Real.sin_le_one α])]
        field_simp [hsin_pos.ne']
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo]
  · refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [abs_of_pos (div_pos hcos_pos hsin_pos), smul_eq_mul, mul_comm]
  · intro θ _
    exact ((Real.hasDerivAt_sin θ).div_const _).hasDerivWithinAt
  · intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hsin_eq : Real.sin θ₁ = Real.sin θ₂ := (div_left_inj₀ hsin_pos.ne').1 heq
    exact Real.injOn_sin ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
      ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩ hsin_eq

private lemma intervalIntegrable_one_div_sqrt_one_sub_sq_unit :
    IntervalIntegrable (fun w : ℝ ↦ 1 / Real.sqrt (1 - w ^ 2)) volume 0 1 := by
  have hdom : IntervalIntegrable (fun w : ℝ ↦ (1 - w) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    have h1 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (r := -(1 / 2 : ℝ)) (by norm_num)
    simpa [sub_eq_add_neg] using (h1.comp_sub_left 1).symm
  refine hdom.mono_fun' ?_ ?_
  · exact measurable_const.div ((continuous_const.sub (continuous_id.pow 2)).sqrt.measurable)
    |>.aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) fun w hw ↦ ?_
    simp only [mem_ofPred_eq, mem_Ioo] at hw
    have hwpos : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
    have hnorm : ‖1 / Real.sqrt (1 - w ^ 2)‖ = 1 / Real.sqrt (1 - w ^ 2) :=
      Real.norm_of_nonneg (by positivity)
    change ‖1 / Real.sqrt (1 - w ^ 2)‖ ≤ _
    dsimp only
    rw [hnorm, one_div, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow (1 - w)]
    exact inv_anti₀ (Real.sqrt_pos.2 (by linarith))
      (Real.sqrt_le_sqrt (by nlinarith [hw.1, hw.2]))

private lemma integral_one_div_sqrt_one_sub_sq_unit :
    ∫ w in (0 : ℝ)..1, 1 / Real.sqrt (1 - w ^ 2) = Real.pi / 2 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun w hw ↦ by
      simpa [one_div] using Real.hasDerivAt_arcsin (by linarith [hw.1]) hw.2.ne)
    intervalIntegrable_one_div_sqrt_one_sub_sq_unit
    Real.continuous_arcsin.continuousAt.continuousWithinAt
    Real.continuous_arcsin.continuousAt.continuousWithinAt
  rw [hftc, Real.arcsin_one, Real.arcsin_zero, sub_zero]

private lemma integral_trig_kernel_zero {α : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi / 2) :
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..α,
      Real.cos ((2 * (0 : ℝ) + 1) * θ) / Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) = 1 := by
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have heq : (∫ θ in (0 : ℝ)..α, Real.cos ((2 * (0 : ℝ) + 1) * θ) /
      Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)) =
      ∫ x in (0 : ℝ)..α, (1 / Real.sqrt (1 - (Real.sin x / Real.sin α) ^ 2)) *
        (Real.cos x / Real.sin α) := by
    rw [intervalIntegral.integral_of_le hα0.le, intervalIntegral.integral_of_le hα0.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hpos := sin_sq_sub_sin_sq_pos hαπ hθ.1.le hθ.2
    have h1w : 1 - (Real.sin θ / Real.sin α) ^ 2 =
        (Real.sin α ^ 2 - Real.sin θ ^ 2) / Real.sin α ^ 2 := by
      field_simp [hsin_pos.ne']
    rw [h1w, Real.sqrt_div (by positivity), Real.sqrt_sq hsin_pos.le]
    simp only [mul_zero, zero_add, one_mul]
    field_simp [hsin_pos.ne', (Real.sqrt_pos.2 hpos).ne']
  have hsub := integral_sin_substitution hα0 hαπ
    (g := fun w : ℝ ↦ 1 / Real.sqrt (1 - w ^ 2))
  rw [heq, hsub, integral_one_div_sqrt_one_sub_sq_unit]
  field_simp [Real.pi_pos.ne']

private lemma integral_w_sq_div_sqrt_one_sub_sq :
    ∫ w in (0 : ℝ)..1, w ^ 2 / Real.sqrt (1 - w ^ 2) = Real.pi / 4 := by
  have h1 := intervalIntegrable_one_div_sqrt_one_sub_sq_unit
  have h2 : IntervalIntegrable (fun w : ℝ ↦ (1 - 2 * w ^ 2) / Real.sqrt (1 - w ^ 2))
      volume 0 1 := by
    refine h1.mono_fun' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact ((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).measurable).div
        ((continuous_const.sub (continuous_id.pow 2)).sqrt.measurable)
    · rw [uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) fun w hw ↦ ?_
      simp only [mem_ofPred_eq, mem_Ioo] at hw
      have hwpos : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
      have hnorm : ‖(1 - 2 * w ^ 2) / Real.sqrt (1 - w ^ 2)‖ =
          |1 - 2 * w ^ 2| / Real.sqrt (1 - w ^ 2) := by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.2 hwpos)]
      change ‖(1 - 2 * w ^ 2) / Real.sqrt (1 - w ^ 2)‖ ≤ _
      dsimp only
      rw [hnorm, div_eq_mul_inv, one_div]
      refine mul_le_of_le_one_left (by positivity) ?_
      exact abs_le.2 ⟨by nlinarith [hw.2], by nlinarith [hw.1]⟩
  have hftc : ∫ w in (0 : ℝ)..1, (1 - 2 * w ^ 2) / Real.sqrt (1 - w ^ 2) =
      (1 : ℝ) * Real.sqrt (1 - (1 : ℝ) ^ 2) - 0 * Real.sqrt (1 - (0 : ℝ) ^ 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (f := fun w : ℝ ↦ w * Real.sqrt (1 - w ^ 2)) zero_lt_one ?_ h2 ?_ ?_
    · intro w hw
      have hwpos : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
      have hsq : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * w) w := by
        have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * w) w := by
          simpa using hasDerivAt_pow 2 w
        exact ((hasDerivAt_const w (1 : ℝ)).fun_sub hpow).congr_deriv (by ring)
      have hrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2))
          ((-2 * w) / (2 * Real.sqrt (1 - w ^ 2))) w := hsq.sqrt hwpos.ne'
      have hmul : HasDerivAt (fun t : ℝ ↦ t * Real.sqrt (1 - t ^ 2))
          (1 * Real.sqrt (1 - w ^ 2) + w * ((-2 * w) / (2 * Real.sqrt (1 - w ^ 2)))) w :=
        (hasDerivAt_id w).fun_mul hrt
      refine hmul.congr_deriv ?_
      have hrt_ne : Real.sqrt (1 - w ^ 2) ≠ 0 := (Real.sqrt_pos.2 hwpos).ne'
      have hrt_sq : Real.sqrt (1 - w ^ 2) ^ 2 = 1 - w ^ 2 := Real.sq_sqrt hwpos.le
      field_simp [hrt_ne]
      rw [hrt_sq]
      ring
    · exact ((continuous_id.mul ((continuous_const.sub (continuous_id.pow 2)).sqrt)).continuousAt
        ).continuousWithinAt
    · exact ((continuous_id.mul ((continuous_const.sub (continuous_id.pow 2)).sqrt)).continuousAt
        ).continuousWithinAt
  simp only [one_pow, sub_self, Real.sqrt_zero, mul_zero, zero_mul] at hftc
  have hsplit : (fun w : ℝ ↦ w ^ 2 / Real.sqrt (1 - w ^ 2)) =
      fun w ↦ (1 / 2 : ℝ) * (1 / Real.sqrt (1 - w ^ 2) -
        (1 - 2 * w ^ 2) / Real.sqrt (1 - w ^ 2)) := by
    ext w; ring
  rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1 h2,
    integral_one_div_sqrt_one_sub_sq_unit, hftc]
  ring

private lemma integral_trig_kernel_one {α : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi / 2) :
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..α,
      Real.cos ((2 * (1 : ℝ) + 1) * θ) / Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) =
      Real.cos (2 * α) := by
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have h1 := intervalIntegrable_one_div_sqrt_one_sub_sq_unit
  have h2 : IntervalIntegrable (fun w : ℝ ↦ w ^ 2 / Real.sqrt (1 - w ^ 2)) volume 0 1 := by
    refine h1.mono_fun' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact (continuous_id.pow 2).measurable.div
        ((continuous_const.sub (continuous_id.pow 2)).sqrt.measurable)
    · rw [uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) fun w hw ↦ ?_
      simp only [mem_ofPred_eq, mem_Ioo] at hw
      have hwpos : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
      have hnorm : ‖w ^ 2 / Real.sqrt (1 - w ^ 2)‖ =
          w ^ 2 / Real.sqrt (1 - w ^ 2) := by
        rw [Real.norm_of_nonneg (by positivity)]
      change ‖w ^ 2 / Real.sqrt (1 - w ^ 2)‖ ≤ _
      dsimp only
      rw [hnorm, div_eq_mul_inv, one_div]
      refine mul_le_of_le_one_left (by positivity) ?_
      nlinarith [hw.1, hw.2]
  have heq : (∫ θ in (0 : ℝ)..α, Real.cos ((2 * (1 : ℝ) + 1) * θ) /
      Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)) =
      ∫ x in (0 : ℝ)..α,
        ((1 - 4 * Real.sin α ^ 2 * (Real.sin x / Real.sin α) ^ 2) /
          Real.sqrt (1 - (Real.sin x / Real.sin α) ^ 2)) * (Real.cos x / Real.sin α) := by
    rw [intervalIntegral.integral_of_le hα0.le, intervalIntegral.integral_of_le hα0.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hpos := sin_sq_sub_sin_sq_pos hαπ hθ.1.le hθ.2
    have h1w : 1 - (Real.sin θ / Real.sin α) ^ 2 =
        (Real.sin α ^ 2 - Real.sin θ ^ 2) / Real.sin α ^ 2 := by
      field_simp [hsin_pos.ne']
    have hcos3 : Real.cos ((2 * (1 : ℝ) + 1) * θ) =
        Real.cos θ * (1 - 4 * Real.sin θ ^ 2) := by
      rw [show (2 * (1 : ℝ) + 1) * θ = 3 * θ by ring, Real.cos_three_mul]
      have hsq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := Real.cos_sq' θ
      calc
        4 * Real.cos θ ^ 3 - 3 * Real.cos θ = Real.cos θ * (4 * Real.cos θ ^ 2 - 3) := by ring
        _ = Real.cos θ * (4 * (1 - Real.sin θ ^ 2) - 3) := by rw [hsq]
        _ = Real.cos θ * (1 - 4 * Real.sin θ ^ 2) := by ring
    rw [h1w, Real.sqrt_div (by positivity), Real.sqrt_sq hsin_pos.le, hcos3]
    field_simp [hsin_pos.ne', (Real.sqrt_pos.2 hpos).ne']
  rw [heq, integral_sin_substitution hα0 hαπ
    (g := fun w : ℝ ↦ (1 - 4 * Real.sin α ^ 2 * w ^ 2) / Real.sqrt (1 - w ^ 2))]
  have heq2 : (fun w : ℝ ↦ (1 - 4 * Real.sin α ^ 2 * w ^ 2) / Real.sqrt (1 - w ^ 2)) =
      fun w ↦ 1 / Real.sqrt (1 - w ^ 2) -
        (4 * Real.sin α ^ 2) * (w ^ 2 / Real.sqrt (1 - w ^ 2)) := by
    ext w; ring
  rw [heq2, intervalIntegral.integral_sub h1 (h2.const_mul _),
    intervalIntegral.integral_const_mul, integral_one_div_sqrt_one_sub_sq_unit,
    integral_w_sq_div_sqrt_one_sub_sq, Real.cos_two_mul']
  field_simp [Real.pi_pos.ne']
  linear_combination -Real.sin_sq_add_cos_sq α

private lemma integral_trig_kernel_recurrence (n : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hαπ : α < Real.pi / 2) :
    ((n : ℝ) + 2) * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..α,
        Real.cos ((2 * ((n + 2 : ℕ) : ℝ) + 1) * θ) /
          Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)) -
      (2 * (n : ℝ) + 3) * Real.cos (2 * α) * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..α,
        Real.cos ((2 * ((n + 1 : ℕ) : ℝ) + 1) * θ) /
          Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)) +
      ((n : ℝ) + 1) * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..α,
        Real.cos ((2 * (n : ℝ) + 1) * θ) /
          Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)) = 0 := by
  have hint_n := intervalIntegrable_cos_div_sqrt_sin_sq_sub n hα0 hαπ
  have hint_n1 := intervalIntegrable_cos_div_sqrt_sin_sq_sub (n + 1) hα0 hαπ
  have hint_n2 := intervalIntegrable_cos_div_sqrt_sin_sq_sub (n + 2) hα0 hαπ
  have heq : (fun θ ↦ (1 / 2 : ℝ) *
      ((((n + 1 : ℕ) : ℝ) + 1) * Real.cos ((2 * ((n + 1 + 1 : ℕ) : ℝ) + 1) * θ) -
        (2 * ((n + 1 : ℕ) : ℝ) + 1) * Real.cos (2 * α) *
          Real.cos ((2 * ((n + 1 : ℕ) : ℝ) + 1) * θ) +
        ((n + 1 : ℕ) : ℝ) * Real.cos ((2 * (((n + 1 - 1 : ℕ) : ℝ)) + 1) * θ)) /
      Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)) =
      fun θ ↦ ((1 / 2 : ℝ) * ((n : ℝ) + 2)) * (Real.cos ((2 * ((n + 2 : ℕ) : ℝ) + 1) * θ) /
          Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)) -
        ((1 / 2 : ℝ) * (2 * (n : ℝ) + 3) * Real.cos (2 * α)) *
          (Real.cos ((2 * ((n + 1 : ℕ) : ℝ) + 1) * θ) /
            Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)) +
        ((1 / 2 : ℝ) * ((n : ℝ) + 1)) * (Real.cos ((2 * (n : ℝ) + 1) * θ) /
          Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)) := by
    ext θ
    simp only [Nat.add_sub_cancel]
    push_cast
    ring_nf
  have hint_comb : IntervalIntegrable
      (fun θ ↦ (1 / 2 : ℝ) *
        ((((n + 1 : ℕ) : ℝ) + 1) * Real.cos ((2 * ((n + 1 + 1 : ℕ) : ℝ) + 1) * θ) -
          (2 * ((n + 1 : ℕ) : ℝ) + 1) * Real.cos (2 * α) *
            Real.cos ((2 * ((n + 1 : ℕ) : ℝ) + 1) * θ) +
          ((n + 1 : ℕ) : ℝ) * Real.cos ((2 * (((n + 1 - 1 : ℕ) : ℝ)) + 1) * θ)) /
        Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)) volume 0 α := by
    rw [heq]
    exact ((hint_n2.const_mul _).sub (hint_n1.const_mul _)).add (hint_n.const_mul _)
  have hcont : Continuous
      (fun θ : ℝ ↦ Real.sin ((2 * ((n + 1 : ℕ) : ℝ) + 1) * θ) *
        Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      ((continuous_const.sub (Real.continuous_sin.pow 2)).sqrt)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hα0
    (fun θ hθ ↦ deriv_trig_recurrence_kernel (n + 1) hαπ hθ.1 hθ.2)
    hint_comb hcont.continuousAt.continuousWithinAt hcont.continuousAt.continuousWithinAt
  dsimp only at hftc
  have h0 : Real.sin ((2 * ((n + 1 : ℕ) : ℝ) + 1) * 0) *
      Real.sqrt (Real.sin α ^ 2 - Real.sin 0 ^ 2) = 0 := by simp
  have hα : Real.sin ((2 * ((n + 1 : ℕ) : ℝ) + 1) * α) *
      Real.sqrt (Real.sin α ^ 2 - Real.sin α ^ 2) = 0 := by simp
  rw [h0, hα, sub_self, heq,
    intervalIntegral.integral_add ((hint_n2.const_mul _).sub (hint_n1.const_mul _))
      (hint_n.const_mul _),
    intervalIntegral.integral_sub (hint_n2.const_mul _) (hint_n1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  linear_combination (4 / Real.pi) * hftc

/-- Real trigonometric integral representation of Legendre polynomials:
$P_n(\cos(2\alpha)) = \frac{2}{\pi} \int_0^\alpha
\frac{\cos((2n+1)\theta)}{\sqrt{\sin^2\alpha - \sin^2\theta}}\,\mathrm{d}\theta$
for $0 < \alpha < \pi / 2$. -/
theorem legendre_cos_two_mul_eq_integral (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi / 2) :
    (legendre n).eval (Real.cos (2 * α)) =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..α,
        Real.cos ((2 * (n : ℝ) + 1) * θ) / Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simpa using (integral_trig_kernel_zero hα0 hαπ).symm
  | one =>
    simpa using (integral_trig_kernel_one hα0 hαπ).symm
  | more n ih0 ih1 =>
    have hbon := congr_arg (eval (Real.cos (2 * α))) (legendre_succ_two_mul n)
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at hbon
    have hrec := integral_trig_kernel_recurrence n hα0 hαπ
    rw [ih0, ih1] at hbon
    have hpos : (n : ℝ) + 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    linear_combination hbon - hrec

end TrigonometricIntegral

section ComplexDirichletMehler

private lemma intervalIntegrable_cos_div_sqrt_neg {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαπ : α < Real.pi / 2) :
    IntervalIntegrable (fun θ ↦ Real.cos ((2 * (n : ℝ) + 1) * θ) /
      Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)) volume (-α) 0 := by
  have hcomp := ((intervalIntegrable_cos_div_sqrt_sin_sq_sub n hα0 hαπ).comp_mul_left
    (c := -1) (by norm_num)).symm
  simp only [div_neg, div_one, neg_zero] at hcomp
  refine hcomp.congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  simp [mul_neg, Real.cos_neg, Real.sin_neg]

private lemma intervalIntegrable_sin_div_sqrt_neg {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαπ : α < Real.pi / 2) :
    IntervalIntegrable (fun θ ↦ Real.sin ((2 * (n : ℝ) + 1) * θ) /
      Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)) volume (-α) 0 := by
  have hcomp := ((intervalIntegrable_sin_div_sqrt_sin_sq_sub n hα0 hαπ).neg.comp_mul_left
    (c := -1) (by norm_num)).symm
  simp only [div_neg, div_one, neg_zero] at hcomp
  refine hcomp.congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  simp [mul_neg, Real.sin_neg, neg_div]

/-- Complex Dirichlet--Mehler integral representation of Legendre polynomials (Vilenkin,
*Special Functions and the Theory of Group Representations*, Ch. III, §5.4):
$P_n(\cos u) = -\frac{\mathrm{i}}{\pi\sqrt{2}} \int_u^{2\pi - u}
\frac{\mathrm{e}^{\mathrm{i}(n + 1/2)t}}{\sqrt{\cos u - \cos t}}\,\mathrm{d}t$
for $0 < u < \pi$. -/
theorem legendre_cos_eq_integral (n : ℕ) {u : ℝ} (hu0 : 0 < u) (huπ : u < Real.pi) :
    (((legendre n).eval (Real.cos u) : ℝ) : ℂ) =
      -(Complex.I / (Real.pi * Real.sqrt 2)) *
        ∫ t in u..(2 * Real.pi - u),
          Complex.exp (Complex.I * ((n : ℂ) + 1 / 2) * t) /
            Real.sqrt (Real.cos u - Real.cos t) := by
  set α : ℝ := (Real.pi - u) / 2
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hαπ : α < Real.pi / 2 := by dsimp [α]; linarith
  have hu_eq : u = Real.pi - 2 * α := by dsimp [α]; ring
  have h2πu_eq : 2 * Real.pi - u = 2 * α + Real.pi := by dsimp [α]; ring
  have hcos_u : Real.cos u = -Real.cos (2 * α) := by
    rw [hu_eq, Real.cos_pi_sub]
  have hleg_u : (legendre n).eval (Real.cos u) =
      (-1 : ℝ) ^ n * (legendre n).eval (Real.cos (2 * α)) := by
    rw [hcos_u, legendre_eval_neg]
  have hsub := intervalIntegral.integral_comp_mul_add (a := -α) (b := α)
    (f := fun t : ℝ ↦ Complex.exp (Complex.I * ((n : ℂ) + 1 / 2) * t) /
      (Real.sqrt (Real.cos u - Real.cos t) : ℂ))
    (by norm_num : (2 : ℝ) ≠ 0) Real.pi
  simp only [mul_neg, neg_add_eq_sub, ← hu_eq, Complex.real_smul] at hsub
  rw [← h2πu_eq] at hsub
  have hkern : ∀ θ : ℝ,
      Complex.exp (Complex.I * ((n : ℂ) + 1 / 2) * (2 * θ + Real.pi : ℝ)) /
        (Real.sqrt (Real.cos u - Real.cos (2 * θ + Real.pi)) : ℂ) =
      (Complex.I * (-1 : ℂ) ^ n / Real.sqrt 2) *
        (Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * θ) /
          (Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) : ℂ)) := by
    intro θ
    have hcos_shift : Real.cos u - Real.cos (2 * θ + Real.pi) =
        2 * (Real.sin α ^ 2 - Real.sin θ ^ 2) := by
      rw [hcos_u, Real.cos_add_pi, Real.cos_two_mul', Real.cos_two_mul']
      linear_combination -Real.sin_sq_add_cos_sq α + Real.sin_sq_add_cos_sq θ
    have hexp : Complex.exp (Complex.I * ((n : ℂ) + 1 / 2) * (2 * θ + Real.pi : ℝ)) =
        Complex.I * (-1 : ℂ) ^ n * Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * θ) := by
      have harg : Complex.I * ((n : ℂ) + 1 / 2) * (2 * θ + Real.pi : ℝ) =
          (Complex.I * (2 * (n : ℂ) + 1) * θ) + ((n : ℂ) * (Real.pi * Complex.I) +
            Real.pi / 2 * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
        Complex.exp_pi_div_two_mul_I]
      ring
    rw [hcos_shift, Real.sqrt_mul (by norm_num), Complex.ofReal_mul, hexp]
    field_simp [(Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']
  have hint_eq : (∫ x in (-α)..α,
      Complex.exp (Complex.I * ((n : ℂ) + 1 / 2) * (2 * x + Real.pi : ℝ)) /
        (Real.sqrt (Real.cos u - Real.cos (2 * x + Real.pi)) : ℂ)) =
      (Complex.I * (-1 : ℂ) ^ n / Real.sqrt 2) *
        ∫ θ in (-α)..α,
          Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * θ) /
            (Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) : ℂ) := by
    simp_rw [hkern]
    rw [intervalIntegral.integral_const_mul]
  have hint_sym : (∫ θ in (-α)..α,
      Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * θ) /
        (Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) : ℂ)) =
      2 * ((∫ θ in (0 : ℝ)..α,
        Real.cos ((2 * (n : ℝ) + 1) * θ) / Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)) : ℝ) := by
    have hsplit : (fun θ : ℝ ↦ Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * θ) /
        (Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) : ℂ)) =
        fun θ ↦ ((Real.cos ((2 * (n : ℝ) + 1) * θ) /
            Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) : ℝ) : ℂ) +
          Complex.I * ((Real.sin ((2 * (n : ℝ) + 1) * θ) /
            Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) : ℝ) : ℂ) := by
      ext θ
      have harg : Complex.I * (2 * (n : ℂ) + 1) * θ =
          (((2 * (n : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast
      ring
    have hint_re_real := (intervalIntegrable_cos_div_sqrt_neg hα0 hαπ).trans
      (intervalIntegrable_cos_div_sqrt_sin_sq_sub n hα0 hαπ)
    have hint_im_real := (intervalIntegrable_sin_div_sqrt_neg hα0 hαπ).trans
      (intervalIntegrable_sin_div_sqrt_sin_sq_sub n hα0 hαπ)
    have hint_re : IntervalIntegrable
        (fun θ ↦ ((Real.cos ((2 * (n : ℝ) + 1) * θ) /
          Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) : ℝ) : ℂ)) volume (-α) α :=
      ⟨hint_re_real.1.ofReal, hint_re_real.2.ofReal⟩
    have hint_im : IntervalIntegrable
        (fun θ ↦ Complex.I * ((Real.sin ((2 * (n : ℝ) + 1) * θ) /
          Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) : ℝ) : ℂ)) volume (-α) α :=
      IntervalIntegrable.const_mul ⟨hint_im_real.1.ofReal, hint_im_real.2.ofReal⟩ _
    rw [hsplit, intervalIntegral.integral_add hint_re hint_im,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
    have heven : ∫ θ in (-α)..α, Real.cos ((2 * (n : ℝ) + 1) * θ) /
        Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) =
        2 * ∫ θ in (0 : ℝ)..α, Real.cos ((2 * (n : ℝ) + 1) * θ) /
          Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_cos_div_sqrt_neg hα0 hαπ)
        (intervalIntegrable_cos_div_sqrt_sin_sq_sub n hα0 hαπ)]
      have hleft : ∫ θ in (-α)..0, Real.cos ((2 * (n : ℝ) + 1) * θ) /
          Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) =
          ∫ θ in (0 : ℝ)..α, Real.cos ((2 * (n : ℝ) + 1) * θ) /
            Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) := by
        have hcomp := intervalIntegral.integral_comp_neg
          (a := (0 : ℝ)) (b := α) (fun θ ↦ Real.cos ((2 * (n : ℝ) + 1) * θ) /
            Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2))
        simp only [neg_zero] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ _ ↦ ?_)
        simp [mul_neg, Real.cos_neg, Real.sin_neg]
      linarith
    have hodd : ∫ θ in (-α)..α, Real.sin ((2 * (n : ℝ) + 1) * θ) /
        Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) = 0 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sin_div_sqrt_neg hα0 hαπ)
        (intervalIntegrable_sin_div_sqrt_sin_sq_sub n hα0 hαπ)]
      have hleft : ∫ θ in (-α)..0, Real.sin ((2 * (n : ℝ) + 1) * θ) /
          Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2) =
          -(∫ θ in (0 : ℝ)..α, Real.sin ((2 * (n : ℝ) + 1) * θ) /
            Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)) := by
        have hcomp := intervalIntegral.integral_comp_neg
          (a := (0 : ℝ)) (b := α) (fun θ ↦ Real.sin ((2 * (n : ℝ) + 1) * θ) /
            Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2))
        simp only [neg_zero] at hcomp
        rw [← hcomp, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ _ ↦ ?_)
        simp [mul_neg, Real.sin_neg, neg_div]
      linarith
    rw [heven, hodd]
    push_cast
    ring
  have hreal : (legendre n).eval (Real.cos u) =
      (-1 : ℝ) ^ n * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..α,
        Real.cos ((2 * (n : ℝ) + 1) * θ) / Real.sqrt (Real.sin α ^ 2 - Real.sin θ ^ 2)) := by
    rw [hleg_u, legendre_cos_two_mul_eq_integral n hα0 hαπ]
  have hint_u : (∫ t in u..(2 * Real.pi - u),
      Complex.exp (Complex.I * ((n : ℂ) + 1 / 2) * t) /
        (Real.sqrt (Real.cos u - Real.cos t) : ℂ)) =
      2 * ∫ x in (-α)..α,
        Complex.exp (Complex.I * ((n : ℂ) + 1 / 2) * (2 * x + Real.pi : ℝ)) /
          (Real.sqrt (Real.cos u - Real.cos (2 * x + Real.pi)) : ℂ) := by
    rw [hsub]
    push_cast
    ring
  rw [hint_u, hint_eq, hint_sym, hreal]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp [hpi, hrt2]
  rw [Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  push_cast
  ring

end ComplexDirichletMehler

end Polynomial
