module

public import PaperLib.Analysis.OrthogonalPolynomials.MonicJacobi
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiInterlacing
public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.IntervalInterlacing

/-!
# Mixed Parameter-Shift Recurrence and Interlacing Bridge for Monic Jacobi Polynomials

Establishes the zero and strict-interlacing bridge between `Polynomial.monicJacobiPoly ℝ α β n`
and `Polynomial.jacobiZero` / `PaperLib.Polynomial.StrictInterlaces`, together with the
Driver–Jordaan (2018) mixed parameter-shift recurrence identities over any characteristic-zero
field `K` and concrete low-degree witnesses over `ℚ` and `ℝ`, all under standard Lean axioms.

## Main results

* `PaperLib.Polynomial.eval_monicJacobiPoly_zero`: `jacobiZero α β n k` is a root of
  `monicJacobiPoly ℝ α β n` for `-1 < α` and `-1 < β`.
* `PaperLib.Polynomial.strictInterlaces_monicJacobiPoly_succ`: consecutive monic Jacobi
  polynomials `monicJacobiPoly ℝ α β (n + 1)` and `monicJacobiPoly ℝ α β n` strictly interlace on
  `ℝ` for `-1 < α`, `-1 < β`, and `1 ≤ n`.
* `PaperLib.Polynomial.monicJacobiPoly_mixed_shift`: Driver–Jordaan mixed parameter-shift identity
  expressing `C ((n + α + β + 1) / n) * monicJacobiPoly K α β n` in terms of
  `monicJacobiPoly K (α + 1) (β + 1) (n - 1)` and `monicJacobiPoly K (α + 1) (β + 1) n`.
* `PaperLib.Polynomial.monicJacobiPoly_mixed_shift_succ`: successor mixed parameter-shift identity
  eliminating `monicJacobiPoly K (α + 1) (β + 1) (n - 1)` via the `(α + 1, β + 1)` three-term
  recurrence to relate `monicJacobiPoly K α β n` to `monicJacobiPoly K (α + 1) (β + 1) (n + 1)`
  and `monicJacobiPoly K (α + 1) (β + 1) n`.

## References

* K. Driver and K. Jordaan, *Zeros of Jacobi polynomials $P_n^{(\alpha, \beta)}$ when
  $-2 < \alpha < -1$ and $-2 < \beta < -1$*, *Numerical Algorithms* **79** (2018), 1075–1085.

## Tags

orthogonal polynomials, Jacobi polynomials, mixed parameter shift, zero interlacing
-/

public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace PaperLib.Polynomial

section Helpers

private lemma reg_of_gt_neg_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ∀ k < n, (k : ℝ) + (n : ℝ) + α + β + 1 ≠ 0 := fun k hk ↦ by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma monicJacobiPoly_ne_zero_real {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    monicJacobiPoly ℝ α β n ≠ 0 :=
  monicJacobiPoly_ne_zero α β n (reg_of_gt_neg_one hα hβ n)

private lemma natDegree_monicJacobiPoly_real {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (monicJacobiPoly ℝ α β n).natDegree = n :=
  natDegree_monicJacobiPoly α β n (reg_of_gt_neg_one hα hβ n)

private lemma reg_of_interval_shift {K : Type*} [Field K] {α β : K} {n a b : ℕ}
    (ha : a ≤ n + 1) (hb : 2 * n ≤ b) (h : ∀ m, a ≤ m → m ≤ b → α + β + (m : K) ≠ 0) :
    ∀ k < n, (k : K) + n + α + β + 1 ≠ 0 := fun k hk ↦ by
  convert h (k + n + 1) (by omega) (by omega) using 1
  push_cast
  ring

private lemma ring_choose_succ_mul_eq_sub_local {K : Type*} [Field K] [CharZero K]
    (a : K) (n : ℕ) :
    ((n : K) + 1) * Ring.choose a (n + 1) = (a - (n : K)) * Ring.choose a n := by
  have h := Ring.choose_smul_choose a (Nat.le_succ n)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, show n.succ - n = 1 by omega,
    Ring.choose_one_right] at h
  push_cast at h
  linear_combination h

private lemma jacobi_c_ratio_succ_local {K : Type*} [Field K] [CharZero K] (α β : K) (n : ℕ) :
    2 * ((n : K) + 1) * (α + β + (n : K) + 1) *
        (Ring.choose (α + β + 2 * ((n + 1 : ℕ) : K)) (n + 1) / (2 : K) ^ (n + 1)) =
      (α + β + 2 * (n : K) + 2) * (α + β + 2 * (n : K) + 1) *
        (Ring.choose (α + β + 2 * (n : K)) n / (2 : K) ^ n) := by
  have h2 := Ring.choose_smul_choose (α + β + 2 * (n : K) + 2) (Nat.succ_pos n)
  rw [Nat.choose_one_right, nsmul_eq_mul, show n.succ - 1 = n by omega,
    show Nat.succ 0 = 1 by rfl, Ring.choose_one_right, Nat.cast_one] at h2
  push_cast at h2
  have h3 := ring_choose_succ_mul_eq_sub_local (α + β + 2 * (n : K) + 1) n
  have h4 := Ring.choose_smul_choose (α + β + 2 * (n : K) + 1) (Nat.succ_pos n)
  rw [Nat.choose_one_right, nsmul_eq_mul, show n.succ - 1 = n by omega,
    show Nat.succ 0 = 1 by rfl, Ring.choose_one_right, Nat.cast_one] at h4
  push_cast at h4
  have hstep : ((n : K) + 1) * (α + β + (n : K) + 1) *
      Ring.choose (α + β + 2 * (n : K) + 2) (n + 1) =
      (α + β + 2 * (n : K) + 2) * (α + β + 2 * (n : K) + 1) *
        Ring.choose (α + β + 2 * (n : K)) n := by
    rw [show α + β + 2 * (n : K) + 2 - 1 = α + β + 2 * (n : K) + 1 by ring] at h2
    rw [show α + β + 2 * (n : K) + 1 - 1 = α + β + 2 * (n : K) by ring] at h4
    rw [show α + β + 2 * (n : K) + 1 - (n : K) = α + β + (n : K) + 1 by ring] at h3
    linear_combination (α + β + (n : K) + 1) * h2 -
      (α + β + 2 * (n : K) + 2) * h3 + (α + β + 2 * (n : K) + 2) * h4
  rw [pow_succ (2 : K) n]
  field_simp [pow_ne_zero n two_ne_zero]
  rw [show α + β + 2 * ((n + 1 : ℕ) : K) = α + β + 2 * (n : K) + 2 by push_cast; ring]
  linear_combination hstep

private lemma jacobiPoly_eq_C_mul_monic_local {K : Type*} [Field K] [CharZero K]
    (α β : K) (n : ℕ) (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) :
    jacobiPoly K α β n =
      C (Ring.choose (α + β + 2 * (n : K)) n / (2 : K) ^ n) * monicJacobiPoly K α β n := by
  have hch := ring_choose_jacobi_ne_zero_of_reg α β n hreg
  rw [monicJacobiPoly_def, ← mul_assoc, ← map_mul,
    show Ring.choose (α + β + 2 * (n : K)) n / (2 : K) ^ n *
      ((2 : K) ^ n / Ring.choose (α + β + 2 * (n : K)) n) = 1 by
      field_simp [hch, pow_ne_zero n two_ne_zero],
    map_one, one_mul]

private lemma jacobiPoly_mixed_shift_step {K : Type*} [Field K] [CharZero K]
    (α β : K) (k : ℕ) (hs1 : 2 * ((k : K) + 1) + α + β + 1 ≠ 0) :
    C (2 * (2 * ((k : K) + 1) + α + β + 2)) * jacobiPoly K α β (k + 1) =
      -(C (2 * ((k : K) + 1) + α + β + 2) * X - C (α - β)) *
          jacobiPoly K (α + 1) (β + 1) k +
        C (2 * ((k : K) + α + β + 3)) *
          jacobiPoly K (α + 1) (β + 1) (k + 1) := by
  set s : K := 2 * ((k : K) + 1) + α + β
  have h2 : (C (2 : K) * C (2 : K)⁻¹ : K[X]) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have hA := congrArg (C (2 : K) * ·.comp (-X))
    (one_add_X_mul_jacobiPoly_cleared K (β + 1) α k)
  simp only [mul_comp, add_comp, C_comp, X_comp, one_comp, jacobiPoly_comp_neg_X] at hA
  have hB := congrArg (C (2 : K) * ·) (one_add_X_mul_jacobiPoly_cleared K (α + 1) β k)
  have hsq : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by
    rw [← mul_pow]
    simp
  have hA_lhs : C (2 : K) * (C (2 * (k : K) + (β + 1) + α + 2) *
      (C (2 : K)⁻¹ * (-X + 1)) * (C ((-1 : K) ^ k) * jacobiPoly K (α + 1) (β + 1) k)) =
      C (s + 1) * C ((-1 : K) ^ k) * (1 - X) * jacobiPoly K (α + 1) (β + 1) k := by
    have hc : C (2 * (k : K) + (β + 1) + α + 2) = C (s + 1) := by
      congr 1; dsimp only [s]; ring
    rw [hc]
    calc C (2 : K) * (C (s + 1) * (C (2 : K)⁻¹ * (-X + 1)) *
            (C ((-1 : K) ^ k) * jacobiPoly K (α + 1) (β + 1) k))
        = C (s + 1) * C ((-1 : K) ^ k) * ((C (2 : K) * C (2 : K)⁻¹) * (-X + 1)) *
            jacobiPoly K (α + 1) (β + 1) k := by ring
      _ = C (s + 1) * C ((-1 : K) ^ k) * (1 - X) * jacobiPoly K (α + 1) (β + 1) k := by
          rw [h2]; ring
  have hB_lhs : C (2 : K) * (C (2 * (k : K) + (α + 1) + β + 2) *
      (C (2 : K)⁻¹ * (X + 1)) * jacobiPoly K (α + 1) (β + 1) k) =
      C (s + 1) * (1 + X) * jacobiPoly K (α + 1) (β + 1) k := by
    have hc : C (2 * (k : K) + (α + 1) + β + 2) = C (s + 1) := by
      congr 1; dsimp only [s]; ring
    rw [hc]
    calc C (2 : K) * (C (s + 1) * (C (2 : K)⁻¹ * (X + 1)) * jacobiPoly K (α + 1) (β + 1) k)
        = C (s + 1) * ((C (2 : K) * C (2 : K)⁻¹) * (X + 1)) *
            jacobiPoly K (α + 1) (β + 1) k := by ring
      _ = C (s + 1) * (1 + X) * jacobiPoly K (α + 1) (β + 1) k := by
          rw [h2]; ring
  have hA' : C (s + 1) * (1 - X) * jacobiPoly K (α + 1) (β + 1) k =
      -C (2 * ((k : K) + 1)) * jacobiPoly K α (β + 1) (k + 1) +
        C (2 * ((k : K) + α + 1)) * jacobiPoly K α (β + 1) k := by
    have hm := congrArg (C ((-1 : K) ^ k) * ·) hA
    rw [hA_lhs] at hm
    have hcc : C ((-1 : K) ^ k) * (C (s + 1) * C ((-1 : K) ^ k) * (1 - X) *
        jacobiPoly K (α + 1) (β + 1) k) =
        C (s + 1) * (1 - X) * jacobiPoly K (α + 1) (β + 1) k := by
      have hc : C ((-1 : K) ^ k) * C ((-1 : K) ^ k) = 1 := by
        rw [← map_mul, hsq, map_one]
      linear_combination C (s + 1) * (1 - X) * jacobiPoly K (α + 1) (β + 1) k * hc
    have hr1 : C ((-1 : K) ^ k) * (C (2 : K) * (C ((k : K) + 1) *
        (C ((-1 : K) ^ (k + 1)) * jacobiPoly K α (β + 1) (k + 1)))) =
        -C (2 * ((k : K) + 1)) * jacobiPoly K α (β + 1) (k + 1) := by
      have hcoef : ((-1 : K) ^ k) * (2 * (((k : K) + 1) * (-1 : K) ^ (k + 1))) =
          -(2 * ((k : K) + 1)) := by
        rw [pow_succ]
        linear_combination -(2 * ((k : K) + 1)) * hsq
      calc C ((-1 : K) ^ k) * (C (2 : K) * (C ((k : K) + 1) *
              (C ((-1 : K) ^ (k + 1)) * jacobiPoly K α (β + 1) (k + 1))))
          = C (((-1 : K) ^ k) * (2 * (((k : K) + 1) * (-1 : K) ^ (k + 1)))) *
              jacobiPoly K α (β + 1) (k + 1) := by
            simp only [map_mul]
            ring
        _ = -C (2 * ((k : K) + 1)) * jacobiPoly K α (β + 1) (k + 1) := by
            rw [hcoef, map_neg]
    have hr2 : C ((-1 : K) ^ k) * (C (2 : K) * (C ((k : K) + α + 1) *
        (C ((-1 : K) ^ k) * jacobiPoly K α (β + 1) k))) =
        C (2 * ((k : K) + α + 1)) * jacobiPoly K α (β + 1) k := by
      have hcoef : ((-1 : K) ^ k) * (2 * (((k : K) + α + 1) * (-1 : K) ^ k)) =
          2 * ((k : K) + α + 1) := by
        linear_combination (2 * ((k : K) + α + 1)) * hsq
      calc C ((-1 : K) ^ k) * (C (2 : K) * (C ((k : K) + α + 1) *
              (C ((-1 : K) ^ k) * jacobiPoly K α (β + 1) k)))
          = C (((-1 : K) ^ k) * (2 * (((k : K) + α + 1) * (-1 : K) ^ k))) *
              jacobiPoly K α (β + 1) k := by
            simp only [map_mul]
            ring
        _ = C (2 * ((k : K) + α + 1)) * jacobiPoly K α (β + 1) k := by
            rw [hcoef]
    simp only [mul_add] at hm
    rw [hcc, hr1, hr2] at hm
    exact hm
  have hB' : C (s + 1) * (1 + X) * jacobiPoly K (α + 1) (β + 1) k =
      C (2 * ((k : K) + 1)) * jacobiPoly K (α + 1) β (k + 1) +
        C (2 * ((k : K) + β + 1)) * jacobiPoly K (α + 1) β k := by
    rw [hB_lhs] at hB
    rw [hB]
    simp only [map_mul]
    ring
  have hp1 := jacobiPoly_param_shift_beta_cleared K α (β + 1) k
  rw [add_sub_cancel_right] at hp1
  have hp1' : C (s + 1) * jacobiPoly K α β (k + 1) =
      C ((k : K) + α + β + 2) * jacobiPoly K α (β + 1) (k + 1) +
        C ((k : K) + α + 1) * jacobiPoly K α (β + 1) k := by
    rw [show s + 1 = 2 * ((k : K) + 1) + α + (β + 1) by dsimp only [s]; ring,
      show (k : K) + α + β + 2 = (k : K) + 1 + α + (β + 1) by ring,
      show (k : K) + α + 1 = (k : K) + 1 + α by ring]
    exact hp1
  have hp2 := jacobiPoly_param_shift_alpha_cleared K (α + 1) β k
  rw [add_sub_cancel_right] at hp2
  have hp2' : C (s + 1) * jacobiPoly K α β (k + 1) =
      C ((k : K) + α + β + 2) * jacobiPoly K (α + 1) β (k + 1) -
        C ((k : K) + β + 1) * jacobiPoly K (α + 1) β k := by
    rw [show s + 1 = 2 * ((k : K) + 1) + (α + 1) + β by dsimp only [s]; ring,
      show (k : K) + α + β + 2 = (k : K) + 1 + (α + 1) + β by ring,
      show (k : K) + β + 1 = (k : K) + 1 + β by ring]
    exact hp2
  have hmidX : C (s + 1) * X * jacobiPoly K (α + 1) (β + 1) k =
      C (s + 1) * (jacobiPoly K (α + 1) β (k + 1) + jacobiPoly K α (β + 1) (k + 1)) -
        C (2 * (s + 1)) * jacobiPoly K α β (k + 1) := by
    have h2ne : (C (2 : K) : K[X]) ≠ 0 := C_ne_zero.mpr two_ne_zero
    apply mul_left_cancel₀ h2ne
    have hdiff : C (2 : K) * (C (s + 1) * X * jacobiPoly K (α + 1) (β + 1) k) =
        C (s + 1) * (1 + X) * jacobiPoly K (α + 1) (β + 1) k -
          C (s + 1) * (1 - X) * jacobiPoly K (α + 1) (β + 1) k := by
      simp only [map_ofNat]
      ring
    have hp1s : C (2 * (k : K) + 2 * α + 2) * jacobiPoly K α (β + 1) k =
        C (2 * (s + 1)) * jacobiPoly K α β (k + 1) -
          C (2 * ((k : K) + α + β + 2)) * jacobiPoly K α (β + 1) (k + 1) := by
      have h := congrArg (C (2 : K) * ·) hp1'
      simp only [map_mul, map_add, map_ofNat, map_one] at h ⊢
      linear_combination -h
    have hp2s : C (2 * (k : K) + 2 * β + 2) * jacobiPoly K (α + 1) β k =
        C (2 * ((k : K) + α + β + 2)) * jacobiPoly K (α + 1) β (k + 1) -
          C (2 * (s + 1)) * jacobiPoly K α β (k + 1) := by
      have h := congrArg (C (2 : K) * ·) hp2'
      simp only [map_mul, map_add, map_ofNat, map_one] at h ⊢
      linear_combination h
    rw [hdiff, hB', hA']
    have hR : (C (2 * ((k : K) + 1)) * jacobiPoly K (α + 1) β (k + 1) +
          C (2 * ((k : K) + β + 1)) * jacobiPoly K (α + 1) β k) -
        (-C (2 * ((k : K) + 1)) * jacobiPoly K α (β + 1) (k + 1) +
          C (2 * ((k : K) + α + 1)) * jacobiPoly K α (β + 1) k) =
        C (2 : K) * (C (s + 1) * (jacobiPoly K (α + 1) β (k + 1) +
          jacobiPoly K α (β + 1) (k + 1)) -
            C (2 * (s + 1)) * jacobiPoly K α β (k + 1)) := by
      have hb_coef : C (2 * ((k : K) + β + 1)) = C (2 * (k : K) + 2 * β + 2) := by
        congr 1; ring
      have ha_coef : C (2 * ((k : K) + α + 1)) = C (2 * (k : K) + 2 * α + 2) := by
        congr 1; ring
      rw [hb_coef, ha_coef, hp2s, hp1s]
      dsimp only [s]
      simp only [map_mul, map_add, map_ofNat, map_one]
      ring
    exact hR
  have hq1 := jacobiPoly_param_shift_beta_cleared K (α + 1) (β + 1) k
  rw [add_sub_cancel_right] at hq1
  have hq1' : C (s + 2) * jacobiPoly K (α + 1) β (k + 1) =
      C ((k : K) + α + β + 3) * jacobiPoly K (α + 1) (β + 1) (k + 1) +
        C ((k : K) + α + 2) * jacobiPoly K (α + 1) (β + 1) k := by
    rw [show s + 2 = 2 * ((k : K) + 1) + (α + 1) + (β + 1) by dsimp [s]; ring,
      show (k : K) + α + β + 3 = (k : K) + 1 + (α + 1) + (β + 1) by ring,
      show (k : K) + α + 2 = (k : K) + 1 + (α + 1) by ring]
    exact hq1
  have hq2 := jacobiPoly_param_shift_alpha_cleared K (α + 1) (β + 1) k
  rw [add_sub_cancel_right] at hq2
  have hq2' : C (s + 2) * jacobiPoly K α (β + 1) (k + 1) =
      C ((k : K) + α + β + 3) * jacobiPoly K (α + 1) (β + 1) (k + 1) -
        C ((k : K) + β + 2) * jacobiPoly K (α + 1) (β + 1) k := by
    rw [show s + 2 = 2 * ((k : K) + 1) + (α + 1) + (β + 1) by dsimp [s]; ring,
      show (k : K) + α + β + 3 = (k : K) + 1 + (α + 1) + (β + 1) by ring,
      show (k : K) + β + 2 = (k : K) + 1 + (β + 1) by ring]
    exact hq2
  have hsum_top : C (s + 2) * (jacobiPoly K (α + 1) β (k + 1) +
      jacobiPoly K α (β + 1) (k + 1)) =
      C (2 * ((k : K) + α + β + 3)) * jacobiPoly K (α + 1) (β + 1) (k + 1) +
        C (α - β) * jacobiPoly K (α + 1) (β + 1) k := by
    have hc1 : C ((k : K) + α + β + 3) + C ((k : K) + α + β + 3) =
        C (2 * ((k : K) + α + β + 3)) := by
      rw [← map_add]; congr 1; ring
    have hc2 : C ((k : K) + α + 2) - C ((k : K) + β + 2) = C (α - β) := by
      rw [← map_sub]; congr 1; ring
    linear_combination hq1' + hq2' + jacobiPoly K (α + 1) (β + 1) (k + 1) * hc1 +
      jacobiPoly K (α + 1) (β + 1) k * hc2
  have hcomb := congrArg (C (s + 2) * ·) hmidX
  have hcsum : C (s + 2) * (C (s + 1) * (jacobiPoly K (α + 1) β (k + 1) +
      jacobiPoly K α (β + 1) (k + 1))) =
      C (s + 1) * (C (s + 2) * (jacobiPoly K (α + 1) β (k + 1) +
        jacobiPoly K α (β + 1) (k + 1))) := by ring
  rw [mul_sub, hcsum, hsum_top] at hcomb
  have hfinal : C (s + 1) * (C (2 * (s + 2)) * jacobiPoly K α β (k + 1)) =
      C (s + 1) * (-(C (s + 2) * X - C (α - β)) * jacobiPoly K (α + 1) (β + 1) k +
        C (2 * ((k : K) + α + β + 3)) * jacobiPoly K (α + 1) (β + 1) (k + 1)) := by
    have hcL : C (s + 2) * (C (2 * (s + 1)) * jacobiPoly K α β (k + 1)) =
        C (s + 1) * (C (2 * (s + 2)) * jacobiPoly K α β (k + 1)) := by
      simp only [map_mul, map_add, map_ofNat]
      ring
    have hcR : C (s + 2) * (C (s + 1) * X * jacobiPoly K (α + 1) (β + 1) k) =
        C (s + 1) * (C (s + 2) * X * jacobiPoly K (α + 1) (β + 1) k) := by ring
    rw [hcL, hcR] at hcomb
    linear_combination hcomb
  exact mul_left_cancel₀ (C_ne_zero.mpr hs1) hfinal

end Helpers

section RealInterlacingBridge

/-- Every ordered zero `jacobiZero α β n k` is a root of `monicJacobiPoly ℝ α β n` for
`-1 < α` and `-1 < β`. -/
@[simp]
theorem eval_monicJacobiPoly_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (k : Fin n) :
    (monicJacobiPoly ℝ α β n).eval (jacobiZero α β n k) = 0 := by
  rw [monicJacobiPoly_def, eval_mul, eval_C, eval_jacobiZero hα hβ n k, mul_zero]

/-- Consecutive monic Jacobi polynomials `monicJacobiPoly ℝ α β (n + 1)` and
`monicJacobiPoly ℝ α β n` strictly interlace on `ℝ` for `-1 < α`, `-1 < β`, and `1 ≤ n`. -/
theorem strictInterlaces_monicJacobiPoly_succ {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 1 ≤ n) :
    StrictInterlaces (monicJacobiPoly ℝ α β (n + 1)) (monicJacobiPoly ℝ α β n) := by
  refine strictInterlaces_of_root_enum_pred
    (natDegree_monicJacobiPoly_real hα hβ (n + 1))
    (natDegree_monicJacobiPoly_real hα hβ n)
    (monicJacobiPoly_ne_zero_real hα hβ n)
    (fun i ↦ eval_monicJacobiPoly_zero hα hβ (n + 1) i)
    (fun i ↦ eval_monicJacobiPoly_zero hα hβ n i) fun i ↦ ?_
  have hinter := jacobiZero_interlace hα hβ hn i.val i.isLt
  have hL : (⟨i.val, by omega⟩ : Fin (n + 1)) = i.castSucc := Fin.ext rfl
  have hR : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) = i.succ := Fin.ext rfl
  rwa [hL, hR] at hinter

end RealInterlacingBridge

section MixedParameterShift

variable {K : Type*} [Field K] [CharZero K]

/-- Driver–Jordaan mixed parameter-shift recurrence for monic Jacobi polynomials: for `1 ≤ n`
under parameter regularity, `C ((n + α + β + 1) / n) * monicJacobiPoly K α β n` equals
`-(X - C ((α - β) / (2 * n + α + β + 2))) * monicJacobiPoly K (α + 1) (β + 1) (n - 1) +
  C ((2 * n + α + β + 1) / n) * monicJacobiPoly K (α + 1) (β + 1) n`. -/
theorem monicJacobiPoly_mixed_shift (α β : K) {n : ℕ} (hn : 1 ≤ n)
    (hreg : ∀ m, n + 1 ≤ m → m ≤ 2 * n + 2 → α + β + (m : K) ≠ 0) :
    C (((n : K) + α + β + 1) / (n : K)) * monicJacobiPoly K α β n =
      -(X - C ((α - β) / (2 * (n : K) + α + β + 2))) *
          monicJacobiPoly K (α + 1) (β + 1) (n - 1) +
        C ((2 * (n : K) + α + β + 1) / (n : K)) *
          monicJacobiPoly K (α + 1) (β + 1) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  set k : ℕ := m + 1
  have hk_ne : (k : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hd_n1 : (k : K) + α + β + 1 ≠ 0 := by
    convert hreg (m + 2) (by omega) (by omega) using 1
    dsimp only [k]
    push_cast
    ring
  have hd_2n1 : 2 * (k : K) + α + β + 1 ≠ 0 := by
    convert hreg (2 * m + 3) (by omega) (by omega) using 1
    dsimp only [k]
    push_cast
    ring
  have hd_2n2 : 2 * (k : K) + α + β + 2 ≠ 0 := by
    convert hreg (2 * m + 4) (by omega) (by omega) using 1
    dsimp only [k]
    push_cast
    ring
  have hreg_ab : ∀ j < k, (j : K) + (k : K) + α + β + 1 ≠ 0 :=
    reg_of_interval_shift (n := k) (by omega) (by omega) hreg
  have hreg_11_k : ∀ j < k, (j : K) + (k : K) + (α + 1) + (β + 1) + 1 ≠ 0 := fun j hj ↦ by
    convert hreg (j + m + 4) (by omega) (by omega) using 1
    dsimp only [k]
    push_cast
    ring
  have hreg_11_m : ∀ j < m, (j : K) + (m : K) + (α + 1) + (β + 1) + 1 ≠ 0 := fun j hj ↦ by
    convert hreg (j + m + 3) (by omega) (by omega) using 1
    push_cast
    ring
  set σ : K := α + β + 2 * (k : K)
  set c_ab : K := Ring.choose σ k / (2 : K) ^ k
  set c_top : K := Ring.choose (σ + 2) k / (2 : K) ^ k
  set c_prev : K := Ring.choose σ m / (2 : K) ^ m
  have hc_ab : c_ab ≠ 0 := div_ne_zero
    (ring_choose_jacobi_ne_zero_of_reg α β k hreg_ab) (pow_ne_zero k two_ne_zero)
  have hc_prev : c_prev ≠ 0 := div_ne_zero
    (by
      convert ring_choose_jacobi_ne_zero_of_reg (α + 1) (β + 1) m hreg_11_m using 2
      dsimp only [σ, k]
      push_cast
      ring)
    (pow_ne_zero m two_ne_zero)
  have hstep := jacobiPoly_mixed_shift_step α β m (by
    convert hd_2n1 using 1
    dsimp only [k]
    push_cast
    ring)
  have hp_ab : jacobiPoly K α β k = C c_ab * monicJacobiPoly K α β k :=
    jacobiPoly_eq_C_mul_monic_local α β k hreg_ab
  have hp_top : jacobiPoly K (α + 1) (β + 1) k =
      C c_top * monicJacobiPoly K (α + 1) (β + 1) k := by
    have hc_top_eq : c_top =
        Ring.choose ((α + 1) + (β + 1) + 2 * (k : K)) k / (2 : K) ^ k := by
      dsimp only [c_top, σ]
      congr 2
      ring
    rw [hc_top_eq]
    exact jacobiPoly_eq_C_mul_monic_local (α + 1) (β + 1) k hreg_11_k
  have hp_prev : jacobiPoly K (α + 1) (β + 1) m =
      C c_prev * monicJacobiPoly K (α + 1) (β + 1) m := by
    have hc_prev_eq : c_prev =
        Ring.choose ((α + 1) + (β + 1) + 2 * (m : K)) m / (2 : K) ^ m := by
      dsimp only [c_prev, σ, k]
      congr 2
      push_cast
      ring
    rw [hc_prev_eq]
    exact jacobiPoly_eq_C_mul_monic_local (α + 1) (β + 1) m hreg_11_m
  rw [show m + 1 = k from rfl, hp_ab, hp_top, hp_prev] at hstep
  have hrat_prev : (k : K) * Ring.choose σ k = ((k : K) + α + β + 1) * Ring.choose σ m := by
    have h := ring_choose_succ_mul_eq_sub_local σ m
    rw [show (m : K) + 1 = (k : K) by dsimp only [k]; push_cast; ring,
      show σ - (m : K) = (k : K) + α + β + 1 by dsimp only [σ, k]; push_cast; ring] at h
    exact h
  have hrat_top : ((k : K) + α + β + 1) * ((k : K) + α + β + 2) * Ring.choose (σ + 2) k =
      (σ + 2) * (σ + 1) * Ring.choose σ k := by
    have h1 := ring_choose_succ_mul_eq_sub_local (σ + 2) k
    have h2 := Ring.choose_smul_choose (σ + 2) (Nat.succ_pos k)
    rw [Nat.choose_one_right, nsmul_eq_mul, show k.succ - 1 = k by omega,
      show Nat.succ 0 = 1 by rfl, Ring.choose_one_right, Nat.cast_one] at h2
    push_cast at h2
    have h3 := ring_choose_succ_mul_eq_sub_local (σ + 1) k
    have h4 := Ring.choose_smul_choose (σ + 1) (Nat.succ_pos k)
    rw [Nat.choose_one_right, nsmul_eq_mul, show k.succ - 1 = k by omega,
      show Nat.succ 0 = 1 by rfl, Ring.choose_one_right, Nat.cast_one] at h4
    push_cast at h4
    rw [show σ + 2 - 1 = σ + 1 by ring] at h2
    rw [show σ + 1 - 1 = σ by ring] at h4
    rw [show σ + 1 - (k : K) = (k : K) + α + β + 1 by dsimp only [σ]; ring] at h3
    have h_eq : ((k : K) + 1) * ((k : K) + α + β + 1) * Ring.choose (σ + 2) (k + 1) =
        (σ + 2) * (σ + 1) * Ring.choose σ k := by
      linear_combination ((k : K) + α + β + 1) * h2 - (σ + 2) * h3 + (σ + 2) * h4
    rw [show σ + 2 - (k : K) = (k : K) + α + β + 2 by dsimp only [σ]; ring] at h1
    have h_eq' : ((k : K) + α + β + 1) * (((k : K) + 1) * Ring.choose (σ + 2) (k + 1)) =
        (σ + 2) * (σ + 1) * Ring.choose σ k := by
      rw [← h_eq]
      ring
    rw [h1] at h_eq'
    rw [← h_eq']
    ring
  set M : K := 2 * (k : K) * (σ + 2) * c_ab / ((k : K) + α + β + 1)
  have hσ2 : σ + 2 = 2 * ((m : K) + 1) + α + β + 2 := by
    dsimp only [σ, k]
    push_cast
    ring
  have hσ2_ne : σ + 2 ≠ 0 := by
    rw [hσ2]
    convert hd_2n2 using 1
    dsimp only [k]
    push_cast
    ring
  have hM_ne : M ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hk_ne) hσ2_ne) hc_ab) hd_n1
  have hsL : 2 * (2 * ((m : K) + 1) + α + β + 2) * c_ab =
      M * (((k : K) + α + β + 1) / (k : K)) := by
    dsimp only [M]
    rw [← hσ2]
    field_simp [hk_ne, hd_n1]
  have hsR1_1 : (2 * ((m : K) + 1) + α + β + 2) * c_prev = M := by
    have hc_prev_eq : c_prev = 2 * (k : K) * c_ab / ((k : K) + α + β + 1) := by
      dsimp only [c_prev, c_ab]
      have hpow : (2 : K) ^ k = (2 : K) ^ m * 2 := by
        dsimp only [k]
        rw [pow_succ]
      rw [hpow]
      field_simp [hd_n1, pow_ne_zero m (two_ne_zero (α := K))]
      calc Ring.choose σ m * ((k : K) + α + β + 1)
          = ((k : K) + α + β + 1) * Ring.choose σ m := by ring
        _ = (k : K) * Ring.choose σ k := hrat_prev.symm
    rw [hc_prev_eq, ← hσ2]
    dsimp only [M]
    ring
  have hsR1_0 : (α - β) * c_prev = M * ((α - β) / (2 * (k : K) + α + β + 2)) := by
    have h2n2_eq : 2 * (k : K) + α + β + 2 = 2 * ((m : K) + 1) + α + β + 2 := by
      dsimp only [k]
      push_cast
      ring
    rw [← hsR1_1, h2n2_eq]
    have h_ne : 2 * ((m : K) + 1) + α + β + 2 ≠ 0 := by
      rw [← h2n2_eq]
      exact hd_2n2
    field_simp [h_ne]
  have hsR2 : 2 * ((m : K) + α + β + 3) * c_top =
      M * ((2 * (k : K) + α + β + 1) / (k : K)) := by
    have hm_top : (m : K) + α + β + 3 = (k : K) + α + β + 2 := by
      dsimp only [k]
      push_cast
      ring
    have hσ1 : 2 * (k : K) + α + β + 1 = σ + 1 := by
      dsimp only [σ]
      ring
    rw [hm_top, hσ1]
    dsimp only [M, c_top, c_ab]
    field_simp [hk_ne, hd_n1, pow_ne_zero k (two_ne_zero (α := K))]
    calc ((k : K) + α + β + 2) * Ring.choose (σ + 2) k * ((k : K) + α + β + 1)
        = ((k : K) + α + β + 1) * ((k : K) + α + β + 2) * Ring.choose (σ + 2) k := by ring
      _ = (σ + 2) * (σ + 1) * Ring.choose σ k := hrat_top
      _ = (σ + 2) * Ring.choose σ k * (σ + 1) := by ring
  have hL : C (2 * (2 * ((m : K) + 1) + α + β + 2)) * (C c_ab * monicJacobiPoly K α β k) =
      C M * (C (((k : K) + α + β + 1) / (k : K)) * monicJacobiPoly K α β k) := by
    rw [← mul_assoc, ← C_mul, hsL, C_mul, mul_assoc]
  have hR1 : -(C (2 * ((m : K) + 1) + α + β + 2) * X - C (α - β)) *
        (C c_prev * monicJacobiPoly K (α + 1) (β + 1) m) =
      C M * (-(X - C ((α - β) / (2 * (k : K) + α + β + 2))) *
        monicJacobiPoly K (α + 1) (β + 1) m) := by
    calc -(C (2 * ((m : K) + 1) + α + β + 2) * X - C (α - β)) *
            (C c_prev * monicJacobiPoly K (α + 1) (β + 1) m)
        = -(C ((2 * ((m : K) + 1) + α + β + 2) * c_prev) * X - C ((α - β) * c_prev)) *
            monicJacobiPoly K (α + 1) (β + 1) m := by
          simp only [C_mul]
          ring
      _ = -(C M * X - C (M * ((α - β) / (2 * (k : K) + α + β + 2)))) *
            monicJacobiPoly K (α + 1) (β + 1) m := by
          rw [hsR1_1, hsR1_0]
      _ = C M * (-(X - C ((α - β) / (2 * (k : K) + α + β + 2))) *
            monicJacobiPoly K (α + 1) (β + 1) m) := by
          simp only [C_mul]
          ring
  have hR2 : C (2 * ((m : K) + α + β + 3)) *
        (C c_top * monicJacobiPoly K (α + 1) (β + 1) k) =
      C M * (C ((2 * (k : K) + α + β + 1) / (k : K)) *
        monicJacobiPoly K (α + 1) (β + 1) k) := by
    rw [← mul_assoc, ← C_mul, hsR2, C_mul, mul_assoc]
  rw [hL, hR1, hR2, ← mul_add] at hstep
  exact mul_left_cancel₀ (C_ne_zero.mpr hM_ne) hstep

/-- Successor form of the Driver–Jordaan mixed parameter-shift recurrence: eliminating
`monicJacobiPoly K (α + 1) (β + 1) (n - 1)` via the monic three-term recurrence at `(α + 1, β + 1)`
relates `monicJacobiPoly K α β n` to `monicJacobiPoly K (α + 1) (β + 1) (n + 1)` and
`monicJacobiPoly K (α + 1) (β + 1) n`. -/
theorem monicJacobiPoly_mixed_shift_succ (α β : K) {n : ℕ} (hn : 1 ≤ n)
    (hreg : ∀ m, n + 1 ≤ m → m ≤ 2 * n + 4 → α + β + (m : K) ≠ 0) :
    C (((n : K) + α + β + 1) * monicJacobiRecGamma (α + 1) (β + 1) n / (n : K)) *
        monicJacobiPoly K α β n =
      (X - C ((α - β) / (2 * (n : K) + α + β + 2))) *
          monicJacobiPoly K (α + 1) (β + 1) (n + 1) -
        ((X - C ((α - β) / (2 * (n : K) + α + β + 2))) *
            (X - C (monicJacobiRecBeta (α + 1) (β + 1) n)) -
          C ((2 * (n : K) + α + β + 1) / (n : K) *
            monicJacobiRecGamma (α + 1) (β + 1) n)) *
          monicJacobiPoly K (α + 1) (β + 1) n := by
  set g : K := monicJacobiRecGamma (α + 1) (β + 1) n
  set b : K := monicJacobiRecBeta (α + 1) (β + 1) n
  set s : K := (α - β) / (2 * (n : K) + α + β + 2)
  have hshift := monicJacobiPoly_mixed_shift α β hn fun m hm1 hm2 ↦
    hreg m hm1 (by omega)
  have h3t := monicJacobiPoly_three_term (K := K) (α + 1) (β + 1) n fun m hm1 hm2 ↦ by
    convert hreg (m + 2) (by omega) (by omega) using 1
    push_cast
    ring
  have hmul : C (((n : K) + α + β + 1) * g / (n : K)) * monicJacobiPoly K α β n =
      C g * (C (((n : K) + α + β + 1) / (n : K)) * monicJacobiPoly K α β n) := by
    rw [← mul_assoc, ← C_mul]
    congr 2
    ring
  rw [hmul, hshift]
  have h3t' : C g * monicJacobiPoly K (α + 1) (β + 1) (n - 1) =
      (X - C b) * monicJacobiPoly K (α + 1) (β + 1) n -
        monicJacobiPoly K (α + 1) (β + 1) (n + 1) := by
    dsimp only [g, b]
    rw [h3t]
    ring
  calc C g * (-(X - C s) * monicJacobiPoly K (α + 1) (β + 1) (n - 1) +
          C ((2 * (n : K) + α + β + 1) / (n : K)) * monicJacobiPoly K (α + 1) (β + 1) n)
      = -(X - C s) * (C g * monicJacobiPoly K (α + 1) (β + 1) (n - 1)) +
          C ((2 * (n : K) + α + β + 1) / (n : K) * g) *
            monicJacobiPoly K (α + 1) (β + 1) n := by
        simp only [C_mul]
        ring
    _ = -(X - C s) * ((X - C b) * monicJacobiPoly K (α + 1) (β + 1) n -
            monicJacobiPoly K (α + 1) (β + 1) (n + 1)) +
          C ((2 * (n : K) + α + β + 1) / (n : K) * g) *
            monicJacobiPoly K (α + 1) (β + 1) n := by
        rw [h3t']
    _ = (X - C s) * monicJacobiPoly K (α + 1) (β + 1) (n + 1) -
          ((X - C s) * (X - C b) - C ((2 * (n : K) + α + β + 1) / (n : K) * g)) *
            monicJacobiPoly K (α + 1) (β + 1) n := by
        ring

end MixedParameterShift

section Witnesses

/-- Concrete degree-`1` mixed parameter-shift and interlacing witness at `α = 0, β = 0`:
verifies `monicJacobiPoly_mixed_shift`, `monicJacobiPoly_mixed_shift_succ`, and
`strictInterlaces_monicJacobiPoly_succ` for the Legendre case. -/
private theorem monicJacobiPoly_mixed_shift_witness_one :
    C ((((1 : ℕ) : ℚ) + 0 + 0 + 1) / ((1 : ℕ) : ℚ)) * monicJacobiPoly ℚ 0 0 1 =
      -(X - C (((0 : ℚ) - 0) / (2 * ((1 : ℕ) : ℚ) + 0 + 0 + 2))) *
          monicJacobiPoly ℚ (0 + 1) (0 + 1) (1 - 1) +
        C ((2 * ((1 : ℕ) : ℚ) + 0 + 0 + 1) / ((1 : ℕ) : ℚ)) *
          monicJacobiPoly ℚ (0 + 1) (0 + 1) 1 ∧
      C ((((1 : ℕ) : ℚ) + 0 + 0 + 1) * monicJacobiRecGamma (0 + 1) (0 + 1) 1 / ((1 : ℕ) : ℚ)) *
          monicJacobiPoly ℚ 0 0 1 =
        (X - C (((0 : ℚ) - 0) / (2 * ((1 : ℕ) : ℚ) + 0 + 0 + 2))) *
            monicJacobiPoly ℚ (0 + 1) (0 + 1) (1 + 1) -
          ((X - C (((0 : ℚ) - 0) / (2 * ((1 : ℕ) : ℚ) + 0 + 0 + 2))) *
              (X - C (monicJacobiRecBeta (0 + 1) (0 + 1) 1)) -
            C ((2 * ((1 : ℕ) : ℚ) + 0 + 0 + 1) / ((1 : ℕ) : ℚ) *
              monicJacobiRecGamma (0 + 1) (0 + 1) 1)) *
            monicJacobiPoly ℚ (0 + 1) (0 + 1) 1 ∧
      StrictInterlaces (monicJacobiPoly ℝ 0 0 2) (monicJacobiPoly ℝ 0 0 1) := by
  have h1 := monicJacobiPoly_mixed_shift (K := ℚ) 0 0 (n := 1) le_rfl fun m hm _ ↦ by
    have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    linarith
  have h2 := monicJacobiPoly_mixed_shift_succ (K := ℚ) 0 0 (n := 1) le_rfl fun m hm _ ↦ by
    have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    linarith
  have hint := strictInterlaces_monicJacobiPoly_succ (α := 0) (β := 0)
    (by norm_num) (by norm_num) (n := 1) le_rfl
  exact ⟨h1, h2, hint⟩

/-- Concrete degree-`2` mixed parameter-shift witness at `α = 1, β = 0` over `ℚ`: verifies
both `monicJacobiPoly_mixed_shift` and `monicJacobiPoly_mixed_shift_succ` with explicit
asymmetric shift `(1 - 0) / (2 * 2 + 1 + 0 + 2) = 1 / 7`. -/
private theorem monicJacobiPoly_mixed_shift_witness_two :
    C ((((2 : ℕ) : ℚ) + 1 + 0 + 1) / ((2 : ℕ) : ℚ)) * monicJacobiPoly ℚ 1 0 2 =
      -(X - C (((1 : ℚ) - 0) / (2 * ((2 : ℕ) : ℚ) + 1 + 0 + 2))) *
          monicJacobiPoly ℚ (1 + 1) (0 + 1) (2 - 1) +
        C ((2 * ((2 : ℕ) : ℚ) + 1 + 0 + 1) / ((2 : ℕ) : ℚ)) *
          monicJacobiPoly ℚ (1 + 1) (0 + 1) 2 ∧
      C ((((2 : ℕ) : ℚ) + 1 + 0 + 1) * monicJacobiRecGamma (1 + 1) (0 + 1) 2 / ((2 : ℕ) : ℚ)) *
          monicJacobiPoly ℚ 1 0 2 =
        (X - C (((1 : ℚ) - 0) / (2 * ((2 : ℕ) : ℚ) + 1 + 0 + 2))) *
            monicJacobiPoly ℚ (1 + 1) (0 + 1) (2 + 1) -
          ((X - C (((1 : ℚ) - 0) / (2 * ((2 : ℕ) : ℚ) + 1 + 0 + 2))) *
              (X - C (monicJacobiRecBeta (1 + 1) (0 + 1) 2)) -
            C ((2 * ((2 : ℕ) : ℚ) + 1 + 0 + 1) / ((2 : ℕ) : ℚ) *
              monicJacobiRecGamma (1 + 1) (0 + 1) 2)) *
            monicJacobiPoly ℚ (1 + 1) (0 + 1) 2 := by
  have h1 := monicJacobiPoly_mixed_shift (K := ℚ) 1 0 (n := 2) (by omega) fun m hm _ ↦ by
    have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    linarith
  have h2 := monicJacobiPoly_mixed_shift_succ (K := ℚ) 1 0 (n := 2) (by omega) fun m hm _ ↦ by
    have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    linarith
  exact ⟨h1, h2⟩

end Witnesses

end PaperLib.Polynomial

end
