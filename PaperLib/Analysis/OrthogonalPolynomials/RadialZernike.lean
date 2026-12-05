module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
public import PaperLib.Analysis.OrthogonalPolynomials.ShiftedJacobi

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Function.Jacobian.OneDim
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# 3D Radial Zernike Polynomials, Weighted `L²_{r²}((0, 1))` Hilbert Basis, and Monomial Expansions

Develops the 3D radial Zernike polynomials `Polynomial.radialZernike3D ℓ k` in `ℝ[X]`, their
Gamma, rising Pochhammer, Legendre duplication, and Mathar four-binomial coefficient identities,
their exact shifted and classical Jacobi polynomial representations and second-order Sturm–Liouville
differential equation, their exact `L²((0, 1), r² dr)` orthonormality and complete `HilbertBasis`
`Polynomial.radialZernike3DHilbertBasis` for every angular degree `ℓ : ℕ`, and the closed-form
Pochhammer monomial expansion coefficients `Polynomial.radialZernike3DChi`.

## Main declarations

* `Polynomial.radialZernike3D`, `Polynomial.radialZernike3D_def`, `Polynomial.radialZernike3D_eval`,
  `Polynomial.radialZernike3D_zero_right`, `Polynomial.radialZernike3D_zero_one`,
  `Polynomial.radialZernike3D_zero_one_eval`, `Polynomial.coeff_radialZernike3D_sub`,
  `Polynomial.ringChoose_eq_gamma_div`, `Polynomial.ascPochhammer_eval_eq_gamma_div`,
  `Polynomial.ascPochhammer_eval_div_factorial`, `Polynomial.ascPochhammer_eval_two_mul`,
  `Polynomial.radialZernike3D_coeff_eq_mathar`, `Polynomial.radialZernike3D_eq_sum_mathar`,
  `Polynomial.radialZernike3D_eq_shiftedJacobiPoly_comp`,
  `Polynomial.radialZernike3D_eq_jacobiPoly_comp`, `Polynomial.radialZernike3D_eval_eq_jacobiPoly`,
  `Polynomial.radialZernike3D_ne_zero`, `Polynomial.natDegree_radialZernike3D`,
  `Polynomial.degree_radialZernike3D`, `Polynomial.eval_one_radialZernike3D`,
  `Polynomial.radialZernike3D_comp_neg_X`, `Polynomial.radialZernike3D_eval_neg`,
  `Polynomial.radialZernike3D_ode`.
* `Polynomial.radialBallMeasure`, `Polynomial.radialBallMeasure_def`,
  `Polynomial.instIsFiniteMeasureRadialBallMeasure`, `Polynomial.ae_radialBallMeasure_iff_ae_Ioo`,
  `Polynomial.integral_radialBallMeasure_eq_intervalIntegral`,
  `Polynomial.integral_radialBallMeasure_eq_intervalIntegral_mul`,
  `Polynomial.memLp_two_radialBallMeasure_iff`, `Polynomial.integral_radialZernike3D_mul`,
  `Polynomial.integral_radialBallMeasure_radialZernike3D_mul`, `Polynomial.radialZernike3DL2Equiv`,
  `Polynomial.coeFn_radialZernike3DL2Equiv`, `Polynomial.radialZernike3DHilbertBasis`,
  `Polynomial.coeFn_radialZernike3DHilbertBasis`,
  `Polynomial.ae_eq_zero_of_forall_integral_radialZernike3D_eq_zero`,
  `Polynomial.ae_eq_zero_of_forall_intervalIntegral_radialZernike3D_eq_zero`,
  `Polynomial.ae_eq_zero_on_Ioo_of_forall_intervalIntegral_radialZernike3D_eq_zero`.
* `Polynomial.radialZernike3DChi`, `Polynomial.radialZernike3DChi_def`,
  `Polynomial.radialZernike3DChi_pos`, `Polynomial.radialZernike3DChi_eq_zero_of_lt`,
  `Polynomial.radialZernike3DChi_zero_right`, `Polynomial.integral_pow_mul_radialZernike3D`,
  `Polynomial.integral_radialBallMeasure_pow_mul_radialZernike3D`,
  `Polynomial.X_pow_eq_sum_radialZernike3D`, `Polynomial.rpow_eq_sum_radialZernike3D`.
-/

public section
noncomputable section

open Finset MeasureTheory Set
open scoped Nat

namespace Polynomial

section Definition

/-- The 3D radial Zernike polynomial $R_\ell^k(X) \in \mathbb{R}[X]$ for angular degree `ℓ : ℕ` and
radial order `k : ℕ`, normalized in $L^2((0, 1), r^2 \, dr)$. -/
def radialZernike3D (ℓ k : ℕ) : ℝ[X] :=
  C (Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3)) * ∑ s ∈ range (k + 1),
    C ((-1 : ℝ) ^ s * (k.choose s : ℝ) *
      Ring.choose ((ℓ : ℝ) + 2 * (k : ℝ) - (s : ℝ) + 1 / 2) k) * X ^ (ℓ + 2 * k - 2 * s)

/-- Definitional expansion of `Polynomial.radialZernike3D`. -/
theorem radialZernike3D_def (ℓ k : ℕ) :
    radialZernike3D ℓ k = C (Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3)) * ∑ s ∈ range (k + 1),
      C ((-1 : ℝ) ^ s * (k.choose s : ℝ) *
        Ring.choose ((ℓ : ℝ) + 2 * (k : ℝ) - (s : ℝ) + 1 / 2) k) * X ^ (ℓ + 2 * k - 2 * s) := by
  rfl

/-- Pointwise evaluation of `radialZernike3D ℓ k` at `r : ℝ`. -/
@[simp, grind =]
theorem radialZernike3D_eval (ℓ k : ℕ) (r : ℝ) :
    (radialZernike3D ℓ k).eval r = Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3) *
      ∑ s ∈ range (k + 1), (-1 : ℝ) ^ s * (k.choose s : ℝ) *
        Ring.choose ((ℓ : ℝ) + 2 * (k : ℝ) - (s : ℝ) + 1 / 2) k * r ^ (ℓ + 2 * k - 2 * s) := by
  simp [radialZernike3D_def, eval_finsetSum]

/-- Radial order `k = 0` gives the regular solid-harmonic profile `R_ℓ^0(X) = √(2ℓ + 3) X^ℓ`. -/
@[simp, grind =]
theorem radialZernike3D_zero_right (ℓ : ℕ) :
    radialZernike3D ℓ 0 = C (Real.sqrt (2 * (ℓ : ℝ) + 3)) * X ^ ℓ := by simp [radialZernike3D_def]

/-- Concrete specialization `R_0^1(X) = √7 * (5/2 * X^2 - 3/2)`. -/
theorem radialZernike3D_zero_one :
    radialZernike3D 0 1 = C (Real.sqrt 7) * (C (5 / 2) * X ^ 2 - C (3 / 2)) := by
  have hs0 : (-1 : ℝ) ^ 0 * ((1 : ℕ).choose 0 : ℝ) *
      Ring.choose (((0 : ℕ) : ℝ) + 2 * ((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) + 1 / 2) 1 = 5 / 2 := by
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, Ring.choose_one_right]
    norm_num
  have hs1 : (-1 : ℝ) ^ 1 * ((1 : ℕ).choose 1 : ℝ) *
      Ring.choose (((0 : ℕ) : ℝ) + 2 * ((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + 1 / 2) 1 = -(3 / 2) := by
    simp only [pow_one, Nat.choose_self, Nat.cast_one, Nat.cast_zero, Ring.choose_one_right]
    norm_num
  rw [radialZernike3D_def, sum_range_succ, range_one, sum_singleton,
    show 2 * ((0 : ℕ) : ℝ) + 4 * ((1 : ℕ) : ℝ) + 3 = 7 by norm_num, hs0, hs1]
  simp only [zero_add, mul_zero, mul_one, Nat.sub_self, pow_zero, map_neg]; ring

/-- Pointwise evaluation `R_0^1(r) = √7 * (5/2 * r^2 - 3/2)`. -/
theorem radialZernike3D_zero_one_eval (r : ℝ) :
    (radialZernike3D 0 1).eval r = Real.sqrt 7 * (5 / 2 * r ^ 2 - 3 / 2) := by
  rw [radialZernike3D_zero_one]; simp

/-- Coefficient of `X ^ (ℓ + 2 * k - 2 * s)` in `radialZernike3D ℓ k` for `s ≤ k`. -/
theorem coeff_radialZernike3D_sub (ℓ k : ℕ) {s : ℕ} (hs : s ≤ k) :
    (radialZernike3D ℓ k).coeff (ℓ + 2 * k - 2 * s) = Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3) *
      ((-1 : ℝ) ^ s * (k.choose s : ℝ) *
        Ring.choose ((ℓ : ℝ) + 2 * (k : ℝ) - (s : ℝ) + 1 / 2) k) := by
  rw [radialZernike3D_def, coeff_C_mul, finsetSum_coeff]; congr 1
  rw [sum_eq_single s]
  · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
  · intro j hj _
    have := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
  · exact fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hs)) hnot

end Definition

section GammaPochhammerAndJacobi

private lemma factorial_mul_ringChoose (r : ℝ) (n : ℕ) :
    (n ! : ℝ) * Ring.choose (r + (n : ℝ) - 1) n = (ascPochhammer ℝ n).eval r := by
  have h1 : (n ! : ℝ) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma ascPochhammer_eval_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) m])

private lemma ascPochhammer_nat_add_one_eq_div (a m : ℕ) :
    (ascPochhammer ℝ m).eval ((a : ℝ) + 1) = (((a + m)! : ℕ) : ℝ) / (a ! : ℝ) := by
  rw [eq_div_iff (by positivity)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, mul_right_comm, ih, Nat.add_succ, Nat.factorial_succ]
    push_cast; ring

private lemma natChoose_eq_div_factorial {n r : ℕ} (h : r ≤ n) :
    (n.choose r : ℝ) = (n ! : ℝ) / ((r ! : ℝ) * (((n - r)! : ℕ) : ℝ)) := by
  rw [eq_div_iff (by positivity), ← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

/-- **Generalized binomial Gamma formula**: for `(n : ℝ) - 1 < x`,
`Ring.choose x n = Γ(x + 1) / (n! * Γ(x - n + 1))`. -/
theorem ringChoose_eq_gamma_div {x : ℝ} {n : ℕ} (hx : (n : ℝ) - 1 < x) :
    Ring.choose x n = Real.Gamma (x + 1) / ((n ! : ℝ) * Real.Gamma (x - (n : ℝ) + 1)) := by
  set r : ℝ := x - (n : ℝ) + 1
  have hr : 0 < r := by dsimp only [r]; linarith
  have h1 := factorial_mul_ringChoose r n
  have h2 := Real.Gamma_add_nat_div_Gamma_eq r
    (fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) (n := n)
  rw [show r + (n : ℝ) - 1 = x by dsimp only [r]; ring] at h1
  rw [show r + (n : ℝ) = x + 1 by dsimp only [r]; ring, ← h1] at h2
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hΓ : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
  field_simp [hn, hΓ] at h2 ⊢; linear_combination -h2

/-- **Rising Pochhammer Gamma formula**: for `0 < x`, `(x)_n = Γ(x + n) / Γ(x)`. -/
theorem ascPochhammer_eval_eq_gamma_div {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (ascPochhammer ℝ n).eval x = Real.Gamma (x + (n : ℝ)) / Real.Gamma x :=
  (Real.Gamma_add_nat_div_Gamma_eq x (fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])).symm

/-- **Rising Pochhammer to generalized binomial identity**:
`(x)_k / k! = Ring.choose (x + k - 1) k` for all `x : ℝ` and `k : ℕ`. -/
theorem ascPochhammer_eval_div_factorial (x : ℝ) (k : ℕ) :
    (ascPochhammer ℝ k).eval x / (k ! : ℝ) = Ring.choose (x + (k : ℝ) - 1) k := by
  rw [← factorial_mul_ringChoose x k, mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]

/-- **Legendre duplication formula for rising Pochhammer symbols**:
`(2x)_{2k} = 4^k (x)_k (x + 1/2)_k` for all `x : ℝ` and `k : ℕ`. -/
theorem ascPochhammer_eval_two_mul (x : ℝ) (k : ℕ) :
    (ascPochhammer ℝ (2 * k)).eval (2 * x) =
      (4 : ℝ) ^ k * (ascPochhammer ℝ k).eval x * (ascPochhammer ℝ k).eval (x + 1 / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]
    push_cast; ring

/-- **Mathar's four-binomial and Pochhammer-ratio identities** for the `s`-th term scalar of
`radialZernike3D ℓ k` (`s ≤ k`). -/
theorem radialZernike3D_coeff_eq_mathar (ℓ k : ℕ) {s : ℕ} (hs : s ≤ k) :
    let c : ℝ := Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3) * ((-1 : ℝ) ^ s * (k.choose s : ℝ) *
      Ring.choose ((ℓ : ℝ) + 2 * (k : ℝ) - (s : ℝ) + 1 / 2) k)
    c = (-1 : ℝ) ^ s * Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3) / (4 : ℝ) ^ k *
        (((ℓ + 2 * k).choose ℓ : ℝ)⁻¹ * ((ℓ + 2 * k).choose s : ℝ) *
          ((ℓ + k - s).choose ℓ : ℝ) * ((2 * ℓ + 4 * k - 2 * s + 1).choose (2 * k) : ℝ)) ∧
    c = (-1 : ℝ) ^ s * Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3) /
          ((k ! : ℝ) * (4 : ℝ) ^ k) * (k.choose s : ℝ) *
        ((ascPochhammer ℝ (2 * k)).eval (2 * (ℓ : ℝ) + 2 * (k : ℝ) - 2 * (s : ℝ) + 2) /
          (ascPochhammer ℝ k).eval ((ℓ : ℝ) + (k : ℝ) - (s : ℝ) + 1)) := by
  intro c
  set x : ℝ := (ℓ : ℝ) + (k : ℝ) - (s : ℝ) + 1
  have hsk_cast : (s : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hs
  have hpoch_ne : (ascPochhammer ℝ k).eval x ≠ 0 :=
    (ascPochhammer_eval_pos (by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) ℓ]) k).ne'
  have h4_ne : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hk_fac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hc_poch : c = (-1 : ℝ) ^ s * Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3) /
        ((k ! : ℝ) * (4 : ℝ) ^ k) * (k.choose s : ℝ) *
      ((ascPochhammer ℝ (2 * k)).eval (2 * (ℓ : ℝ) + 2 * (k : ℝ) - 2 * (s : ℝ) + 2) /
        (ascPochhammer ℝ k).eval x) := by
    have hbin := ascPochhammer_eval_div_factorial (x + 1 / 2) k
    rw [show x + 1 / 2 + (k : ℝ) - 1 = (ℓ : ℝ) + 2 * (k : ℝ) - (s : ℝ) + 1 / 2 by
      dsimp only [x]; ring] at hbin
    dsimp only [c]
    rw [show 2 * (ℓ : ℝ) + 2 * (k : ℝ) - 2 * (s : ℝ) + 2 = 2 * x by dsimp only [x]; ring,
      ascPochhammer_eval_two_mul x k, ← hbin]
    field_simp [hpoch_ne, h4_ne, hk_fac_ne]
  refine ⟨?_, hc_poch⟩
  rw [hc_poch]
  suffices hcore :
      (((ℓ + 2 * k).choose ℓ : ℝ)⁻¹ * ((ℓ + 2 * k).choose s : ℝ) *
        ((ℓ + k - s).choose ℓ : ℝ) * ((2 * ℓ + 4 * k - 2 * s + 1).choose (2 * k) : ℝ)) =
      (k ! : ℝ)⁻¹ * (k.choose s : ℝ) *
        ((ascPochhammer ℝ (2 * k)).eval (2 * (ℓ : ℝ) + 2 * (k : ℝ) - 2 * (s : ℝ) + 2) /
          (ascPochhammer ℝ k).eval x) by rw [hcore]; field_simp [h4_ne, hk_fac_ne]
  have hp1 := ascPochhammer_nat_add_one_eq_div (ℓ + k - s) k
  rw [show (((ℓ + k - s : ℕ) : ℝ) + 1) = x by
      dsimp only [x]; rw [Nat.cast_sub (by omega : s ≤ ℓ + k)]; push_cast; ring,
    show ℓ + k - s + k = ℓ + 2 * k - s by omega] at hp1
  have hp2 := ascPochhammer_nat_add_one_eq_div (2 * ℓ + 2 * k - 2 * s + 1) (2 * k)
  rw [show (((2 * ℓ + 2 * k - 2 * s + 1 : ℕ) : ℝ) + 1) =
      2 * (ℓ : ℝ) + 2 * (k : ℝ) - 2 * (s : ℝ) + 2 by
      rw [Nat.cast_add, Nat.cast_sub (by omega : 2 * s ≤ 2 * ℓ + 2 * k)]; push_cast; ring,
    show 2 * ℓ + 2 * k - 2 * s + 1 + 2 * k = 2 * ℓ + 4 * k - 2 * s + 1 by omega] at hp2
  rw [natChoose_eq_div_factorial (Nat.le_add_right ℓ (2 * k)), Nat.add_sub_cancel_left, inv_div,
    natChoose_eq_div_factorial (by omega : s ≤ ℓ + 2 * k),
    natChoose_eq_div_factorial (by omega : ℓ ≤ ℓ + k - s), show ℓ + k - s - ℓ = k - s by omega,
    natChoose_eq_div_factorial (by omega : 2 * k ≤ 2 * ℓ + 4 * k - 2 * s + 1),
    show 2 * ℓ + 4 * k - 2 * s + 1 - 2 * k = 2 * ℓ + 2 * k - 2 * s + 1 by omega,
    natChoose_eq_div_factorial hs, hp1, hp2]
  field_simp

/-- Mathar's four-binomial polynomial sum representation of `radialZernike3D ℓ k`. -/
theorem radialZernike3D_eq_sum_mathar (ℓ k : ℕ) :
    radialZernike3D ℓ k = ∑ s ∈ range (k + 1),
      C ((-1 : ℝ) ^ s * Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3) / (4 : ℝ) ^ k *
        (((ℓ + 2 * k).choose ℓ : ℝ)⁻¹ * ((ℓ + 2 * k).choose s : ℝ) *
          ((ℓ + k - s).choose ℓ : ℝ) * ((2 * ℓ + 4 * k - 2 * s + 1).choose (2 * k) : ℝ))) *
        X ^ (ℓ + 2 * k - 2 * s) := by
  rw [radialZernike3D_def, mul_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [← mul_assoc, ← map_mul,
    (radialZernike3D_coeff_eq_mathar ℓ k (Nat.lt_succ_iff.mp (mem_range.mp hs))).1]

/-- **Shifted Jacobi polynomial representation**:
`R_ℓ^k(X) = √(2ℓ + 4k + 3) X^ℓ * (shiftedJacobiPoly ℝ (ℓ + 3/2) 1 k).comp (X^2)`. -/
theorem radialZernike3D_eq_shiftedJacobiPoly_comp (ℓ k : ℕ) :
    radialZernike3D ℓ k = C (Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3)) * X ^ ℓ *
      (shiftedJacobiPoly ℝ ((ℓ : ℝ) + 3 / 2) 1 k).comp (X ^ 2) := by
  rw [radialZernike3D_def, shiftedJacobiPoly_eq_sum_pow_X, sum_comp, mul_assoc]; congr 1
  conv_rhs => rw [← sum_range_reflect _ (k + 1), mul_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  have hsk : s ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hs)
  simp only [mul_comp, C_comp, pow_comp, X_comp]
  rw [show k + 1 - 1 - s = k - s by omega, show k - (k - s) = s by omega]
  have hch : (k.choose s : ℝ) * Ring.choose ((ℓ : ℝ) + 2 * (k : ℝ) - (s : ℝ) + 1 / 2) k =
      Ring.choose ((ℓ : ℝ) + 3 / 2 + (k : ℝ) - 1) s *
        Ring.choose ((ℓ : ℝ) + 3 / 2 + 1 + (k : ℝ) + ((k - s : ℕ) : ℝ) - 2) (k - s) := by
    have hsm : (k.choose (k - s) : ℝ) *
        Ring.choose ((ℓ : ℝ) + 2 * (k : ℝ) - (s : ℝ) + 1 / 2) k =
        Ring.choose ((ℓ : ℝ) + 2 * (k : ℝ) - (s : ℝ) + 1 / 2) (k - s) *
          Ring.choose (((ℓ : ℝ) + 2 * (k : ℝ) - (s : ℝ) + 1 / 2) - ((k - s : ℕ) : ℝ))
            (k - (k - s)) := by
      simpa [nsmul_eq_mul] using
        Ring.choose_smul_choose ((ℓ : ℝ) + 2 * (k : ℝ) - (s : ℝ) + 1 / 2) (Nat.sub_le k s)
    rw [Nat.choose_symm hsk, show k - (k - s) = s by omega] at hsm
    rw [hsm, Nat.cast_sub hsk,
      show (ℓ : ℝ) + 2 * (k : ℝ) - (s : ℝ) + 1 / 2 - ((k : ℝ) - (s : ℝ)) =
        (ℓ : ℝ) + 3 / 2 + (k : ℝ) - 1 by ring,
      show (ℓ : ℝ) + 3 / 2 + 1 + (k : ℝ) + ((k : ℝ) - (s : ℝ)) - 2 =
        (ℓ : ℝ) + 2 * (k : ℝ) - (s : ℝ) + 1 / 2 by ring, mul_comm]
  rw [← pow_mul, show 2 * (k - s) = 2 * k - 2 * s by omega,
    mul_left_comm (X ^ ℓ), ← pow_add, show ℓ + (2 * k - 2 * s) = ℓ + 2 * k - 2 * s by omega]
  congr 1; congr 1; linear_combination (-1 : ℝ) ^ s * hch

/-- **Classical Jacobi polynomial representation**:
`R_ℓ^k(X) = √(2ℓ + 4k + 3) X^ℓ P_k^{(0, ℓ + 1/2)}(2 X^2 - 1)`. -/
theorem radialZernike3D_eq_jacobiPoly_comp (ℓ k : ℕ) :
    radialZernike3D ℓ k = C (Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3)) * X ^ ℓ *
      (jacobiPoly ℝ 0 ((ℓ : ℝ) + 1 / 2) k).comp (C 2 * X ^ 2 - 1) := by
  rw [radialZernike3D_eq_shiftedJacobiPoly_comp, shiftedJacobiPoly_def, sub_self,
    show (ℓ : ℝ) + 3 / 2 - 1 = (ℓ : ℝ) + 1 / 2 by ring, comp_assoc]
  simp [sub_comp, mul_comp]

/-- Pointwise classical Jacobi formula `R_ℓ^k(r) = √(2ℓ + 4k + 3) r^ℓ P_k^{(0, ℓ + 1/2)}(2r^2 - 1)`.
-/
theorem radialZernike3D_eval_eq_jacobiPoly (ℓ k : ℕ) (r : ℝ) :
    (radialZernike3D ℓ k).eval r = Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3) * r ^ ℓ *
      (jacobiPoly ℝ 0 ((ℓ : ℝ) + 1 / 2) k).eval (2 * r ^ 2 - 1) := by
  simpa [eval_comp] using congrArg (eval r) (radialZernike3D_eq_jacobiPoly_comp ℓ k)

/-- Nonvanishing of `radialZernike3D ℓ k` in `ℝ[X]` for all `ℓ, k : ℕ`. -/
theorem radialZernike3D_ne_zero (ℓ k : ℕ) : radialZernike3D ℓ k ≠ 0 := by
  rw [radialZernike3D_eq_shiftedJacobiPoly_comp]
  have hc_ne : C (Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3)) ≠ 0 :=
    C_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hS_coeff : (shiftedJacobiPoly ℝ ((ℓ : ℝ) + 3 / 2) 1 k).coeff k ≠ 0 :=
    coeff_shiftedJacobiPoly_self_ne_zero ℝ ((ℓ : ℝ) + 3 / 2) 1 k fun j hj ↦ by
      have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      linarith [Nat.cast_nonneg (α := ℝ) j]
  have hS_ne : shiftedJacobiPoly ℝ ((ℓ : ℝ) + 3 / 2) 1 k ≠ 0 := fun h0 ↦ hS_coeff (by simp [h0])
  have hX2 : (X ^ 2 : ℝ[X]).natDegree ≠ 0 := by simp
  have hcomp_ne : (shiftedJacobiPoly ℝ ((ℓ : ℝ) + 3 / 2) 1 k).comp (X ^ 2) ≠ 0 := fun h0 ↦ by
    have hlc := leadingCoeff_comp hX2 (p := shiftedJacobiPoly ℝ ((ℓ : ℝ) + 3 / 2) 1 k)
    rw [h0, leadingCoeff_zero, leadingCoeff_X_pow, one_pow, mul_one] at hlc
    exact leadingCoeff_ne_zero.mpr hS_ne hlc.symm
  exact mul_ne_zero (mul_ne_zero hc_ne (pow_ne_zero ℓ X_ne_zero)) hcomp_ne

/-- Exact natural degree `(radialZernike3D ℓ k).natDegree = ℓ + 2 * k`. -/
@[simp, grind =]
theorem natDegree_radialZernike3D (ℓ k : ℕ) : (radialZernike3D ℓ k).natDegree = ℓ + 2 * k := by
  have hne := radialZernike3D_ne_zero ℓ k
  rw [radialZernike3D_eq_shiftedJacobiPoly_comp] at hne ⊢
  rw [natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
    natDegree_C_mul (Real.sqrt_pos.mpr (by positivity)).ne', natDegree_X_pow, natDegree_comp,
    natDegree_shiftedJacobiPoly_of_pos (by positivity) zero_lt_one k, natDegree_X_pow]
  omega

/-- Exact `WithBot ℕ` degree `(radialZernike3D ℓ k).degree = ℓ + 2 * k`. -/
@[simp, grind =]
theorem degree_radialZernike3D (ℓ k : ℕ) :
    (radialZernike3D ℓ k).degree = ((ℓ + 2 * k : ℕ) : WithBot ℕ) := by
  rw [degree_eq_natDegree (radialZernike3D_ne_zero ℓ k), natDegree_radialZernike3D]

/-- Boundary normalization `R_ℓ^k(1) = √(2ℓ + 4k + 3)`. -/
@[grind =]
theorem eval_one_radialZernike3D (ℓ k : ℕ) :
    (radialZernike3D ℓ k).eval 1 = Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3) := by
  rw [radialZernike3D_eval_eq_jacobiPoly, one_pow, mul_one,
    show (2 : ℝ) * 1 ^ 2 - 1 = 1 by norm_num, eval_one_jacobiPoly, zero_add,
    Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one]

/-- Polynomial parity `(radialZernike3D ℓ k).comp (-X) = (-1)^ℓ * radialZernike3D ℓ k`. -/
theorem radialZernike3D_comp_neg_X (ℓ k : ℕ) :
    (radialZernike3D ℓ k).comp (-X) = C ((-1 : ℝ) ^ ℓ) * radialZernike3D ℓ k := by
  rw [radialZernike3D_eq_jacobiPoly_comp]
  simp only [mul_comp, C_comp, pow_comp, X_comp, comp_assoc, sub_comp, one_comp]
  rw [neg_sq, show (-X : ℝ[X]) = C (-1) * X by simp, mul_pow, ← map_pow]; ring

/-- Pointwise parity `R_ℓ^k(-r) = (-1)^ℓ R_ℓ^k(r)`. -/
theorem radialZernike3D_eval_neg (ℓ k : ℕ) (r : ℝ) :
    (radialZernike3D ℓ k).eval (-r) = (-1 : ℝ) ^ ℓ * (radialZernike3D ℓ k).eval r := by
  simpa [eval_comp] using congrArg (eval r) (radialZernike3D_comp_neg_X ℓ k)

/-- **Second-order Sturm–Liouville differential equation** for `radialZernike3D ℓ k`. -/
theorem radialZernike3D_ode (ℓ k : ℕ) :
    let R := radialZernike3D ℓ k
    X ^ 2 * (1 - X ^ 2) * R.derivative.derivative + X * (C 2 - C 4 * X ^ 2) * R.derivative +
      (C (-((ℓ : ℝ) * ((ℓ : ℝ) + 1))) +
        C (((ℓ : ℝ) + 2 * (k : ℝ)) * ((ℓ : ℝ) + 2 * (k : ℝ) + 3)) * X ^ 2) * R = 0 := by
  intro R
  have hQ := X_pow_mul_jacobiPoly_comp_two_mul_sq_sub_one_ode (K := ℝ) 0 ((ℓ : ℝ) + 1 / 2) k ℓ
  dsimp only at hQ
  set Q : ℝ[X] := X ^ ℓ * (jacobiPoly ℝ 0 ((ℓ : ℝ) + 1 / 2) k).comp (C 2 * X ^ 2 - 1)
  have hR : R = C (Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3)) * Q := by
    dsimp only [R, Q]; rw [radialZernike3D_eq_jacobiPoly_comp, mul_assoc]
  rw [show 2 * ((ℓ : ℝ) + 1 / 2) + 1 - 2 * (ℓ : ℝ) = 2 by ring,
    show 2 * (0 : ℝ) + 2 * ((ℓ : ℝ) + 1 / 2) + 3 - 2 * (ℓ : ℝ) = 4 by ring,
    show (ℓ : ℝ) * ((ℓ : ℝ) - 2 * ((ℓ : ℝ) + 1 / 2)) = -((ℓ : ℝ) * ((ℓ : ℝ) + 1)) by ring,
    show 4 * (k : ℝ) * ((k : ℝ) + 0 + ((ℓ : ℝ) + 1 / 2) + 1) +
      (ℓ : ℝ) * (2 * (0 : ℝ) + 2 * ((ℓ : ℝ) + 1 / 2) + 2 - (ℓ : ℝ)) =
      ((ℓ : ℝ) + 2 * (k : ℝ)) * ((ℓ : ℝ) + 2 * (k : ℝ) + 3) by ring] at hQ
  have hmul := congrArg (C (Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3)) * ·) hQ
  rw [mul_zero] at hmul; rw [hR, derivative_C_mul, derivative_C_mul]; linear_combination hmul

end GammaPochhammerAndJacobi

section OrthonormalityAndHilbertBasis

/-- The radial unit-ball measure `r^2 dr` restricted to the open unit interval `(0, 1)`. -/
def radialBallMeasure : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun r ↦ ENNReal.ofReal (r ^ 2)

/-- Definitional expansion of `radialBallMeasure`. -/
theorem radialBallMeasure_def :
    radialBallMeasure =
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun r ↦ ENNReal.ofReal (r ^ 2) := by rfl

/-- `radialBallMeasure` is a finite Borel measure on `ℝ`. -/
instance instIsFiniteMeasureRadialBallMeasure : IsFiniteMeasure radialBallMeasure := by
  rw [radialBallMeasure_def]
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ 2) (Ioo (0 : ℝ) 1) volume := by
    rw [← integrableOn_Icc_iff_integrableOn_Ioo]
    exact (continuous_pow 2).continuousOn.integrableOn_Icc
  exact isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral

/-- Almost-everywhere equivalence between `radialBallMeasure` and Lebesgue measure on `(0, 1)`. -/
theorem ae_radialBallMeasure_iff_ae_Ioo {p : ℝ → Prop} :
    (∀ᵐ r ∂radialBallMeasure, p r) ↔ ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) 1)), p r := by
  rw [radialBallMeasure_def, ae_withDensity_iff (continuous_pow 2).measurable.ennreal_ofReal]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ hr _ ↦ hr⟩
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with r hr hrIoo
  exact hr (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hrIoo.1)).ne'

/-- Bochner integration against `radialBallMeasure` equals `∫ r in 0..1, r ^ 2 • f r`. -/
theorem integral_radialBallMeasure_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ r, f r ∂radialBallMeasure = ∫ r in (0 : ℝ)..1, r ^ 2 • f r := by
  rw [radialBallMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (continuous_pow 2).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by
    rw [ENNReal.toReal_ofReal (sq_nonneg r)]

/-- Real-valued integration against `radialBallMeasure` as `∫ r in 0..1, f r * r ^ 2`. -/
theorem integral_radialBallMeasure_eq_intervalIntegral_mul (f : ℝ → ℝ) :
    ∫ r, f r ∂radialBallMeasure = ∫ r in (0 : ℝ)..1, f r * r ^ 2 := by
  rw [integral_radialBallMeasure_eq_intervalIntegral]
  exact intervalIntegral.integral_congr fun r _ ↦ by simp [smul_eq_mul, mul_comm]

/-- Characterization of `MemLp f 2 radialBallMeasure` via weighted square-integrability on
`(0, 1)`. -/
theorem memLp_two_radialBallMeasure_iff {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp f 2 radialBallMeasure ↔
      IntegrableOn (fun r : ℝ ↦ f r ^ 2 * r ^ 2) (Ioo (0 : ℝ) 1) volume := by
  have hmeas : AEStronglyMeasurable f radialBallMeasure := by
    rw [radialBallMeasure_def]; exact hf.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [memLp_two_iff_integrable_sq hmeas, radialBallMeasure_def]
  have hcoe : (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2)) =
      fun r : ℝ ↦ ((Real.toNNReal (r ^ 2) : NNReal) : ENNReal) := rfl
  rw [hcoe, integrable_withDensity_iff_integrable_smul₀
    (continuous_pow 2).measurable.real_toNNReal.aemeasurable]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r _
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r), smul_eq_mul, mul_comm]

private lemma neg_one_lt_add_half (ℓ : ℕ) : (-1 : ℝ) < (ℓ : ℝ) + 1 / 2 := by
  linarith [Nat.cast_nonneg (α := ℝ) ℓ]

private lemma intervalIntegral_image_Ioo {a : ℝ} (ha : a ≤ 1) (f f' : ℝ → ℝ)
    (himg : f '' Ioo (0 : ℝ) 1 = Ioo a 1)
    (hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt f (f' r) (Ioo (0 : ℝ) 1) r)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f' r) (g : ℝ → ℝ) :
    ∫ x in a..1, g x = ∫ r in (0 : ℝ)..1, f' r * g (f r) := by
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul_of_ne_zero
    (convex_Ioo (0 : ℝ) 1) hderiv (fun r hr ↦ (hpos r hr).ne') g
  rw [himg] at hjac
  rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm, hjac]
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
    rw [abs_of_pos (hpos r hr), smul_eq_mul]

private abbrev radialPhi (r : ℝ) : ℝ := 2 * r ^ 2 - 1

private abbrev radialPsi (x : ℝ) : ℝ := Real.sqrt ((x + 1) / 2)

private abbrev radialJacobiWeight (ℓ : ℕ) (r : ℝ) : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) + 5 / 2) * r ^ (2 * ℓ)

private abbrev radialAuxMeasure (ℓ : ℕ) : Measure ℝ :=
  radialBallMeasure.withDensity fun r ↦ ENNReal.ofReal (radialJacobiWeight ℓ r)

private abbrev jacobiHalfMeasure (ℓ : ℕ) : Measure ℝ := jacobiMeasure 0 ((ℓ : ℝ) + 1 / 2)

private lemma intervalIntegral_jacobiWeight_zero_half_eq (ℓ : ℕ) (g : ℝ → ℝ) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ (0 : ℝ) * (1 + x) ^ ((ℓ : ℝ) + 1 / 2) * g x =
      (2 : ℝ) ^ ((ℓ : ℝ) + 5 / 2) * ∫ r in (0 : ℝ)..1, r ^ (2 * ℓ + 2) * g (radialPhi r) := by
  have himg : radialPhi '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    ext x; simp only [mem_image, Set.mem_Ioo, radialPhi]
    exact ⟨fun ⟨r, ⟨hr0, hr1⟩, hrx⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨hx0, hx1⟩ ↦
      ⟨radialPsi x, ⟨Real.sqrt_pos.mpr (by linarith),
        by rw [radialPsi, Real.sqrt_lt' zero_lt_one]; linarith⟩,
        by rw [radialPsi, Real.sq_sqrt (by linarith)]; ring⟩⟩
  rw [intervalIntegral_image_Ioo (by norm_num) radialPhi (fun r ↦ 4 * r) himg
      (fun r _ ↦ ((((hasDerivAt_pow 2 r).const_mul 2).sub
        (hasDerivAt_const r 1)).congr_deriv (by ring)).hasDerivWithinAt)
      (fun r hr ↦ by linarith [hr.1]),
    ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  rw [Real.rpow_zero, one_mul, show 1 + radialPhi r = 2 * r ^ 2 by dsimp [radialPhi]; ring,
    Real.mul_rpow two_pos.le (sq_nonneg r), ← Real.rpow_natCast r 2,
    ← Real.rpow_mul hr.1.le, Nat.cast_ofNat,
    show (2 : ℝ) * ((ℓ : ℝ) + 1 / 2) = ((2 * ℓ + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, show (2 : ℝ) ^ ((ℓ : ℝ) + 5 / 2) = 4 * (2 : ℝ) ^ ((ℓ : ℝ) + 1 / 2) by
      rw [show (ℓ : ℝ) + 5 / 2 = 2 + ((ℓ : ℝ) + 1 / 2) by ring, Real.rpow_add two_pos]; norm_num,
    show 2 * ℓ + 2 = (2 * ℓ + 1) + 1 by omega, pow_succ]
  ring

private lemma jacobiNormSq_zero_add_half (ℓ k : ℕ) :
    jacobiNormSq 0 ((ℓ : ℝ) + 1 / 2) k =
      (2 : ℝ) ^ ((ℓ : ℝ) + 5 / 2) / (2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3) := by
  rw [jacobiNormSq_def,
    show (∫ x in (-1 : ℝ)..1, jacobiWeight 0 ((ℓ : ℝ) + 1 / 2) x *
        (jacobiPoly ℝ 0 ((ℓ : ℝ) + 1 / 2) k).eval x ^ 2) =
      ∫ x in (-1 : ℝ)..1, (1 - x) ^ (0 : ℝ) * (1 + x) ^ ((ℓ : ℝ) + 1 / 2) *
        (jacobiPoly ℝ 0 ((ℓ : ℝ) + 1 / 2) k).eval x ^ 2 from
      intervalIntegral.integral_congr fun x _ ↦ by rw [jacobiWeight_def],
    integral_jacobiPoly_sq (by norm_num) (neg_one_lt_add_half ℓ) k (Or.inr (by positivity)),
    show Real.Gamma ((k : ℝ) + 0 + 1) = (k ! : ℝ) by rw [add_zero, Real.Gamma_nat_eq_factorial],
    show (k : ℝ) + 0 + ((ℓ : ℝ) + 1 / 2) + 1 = (k : ℝ) + ((ℓ : ℝ) + 1 / 2) + 1 by ring,
    show (2 : ℝ) ^ ((ℓ : ℝ) + 5 / 2) = 2 * (2 : ℝ) ^ ((0 : ℝ) + ((ℓ : ℝ) + 1 / 2) + 1) by
      rw [show (ℓ : ℝ) + 5 / 2 = 1 + ((0 : ℝ) + ((ℓ : ℝ) + 1 / 2) + 1) by ring,
        Real.rpow_add two_pos, Real.rpow_one]]
  have hΓ_ne : Real.Gamma ((k : ℝ) + ((ℓ : ℝ) + 1 / 2) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hden_ne : 2 * (k : ℝ) + 0 + ((ℓ : ℝ) + 1 / 2) + 1 ≠ 0 := by positivity
  have hden2_ne : 2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3 ≠ 0 := by positivity
  field_simp [hΓ_ne, hfac_ne, hden_ne, hden2_ne]; ring

/-- **Orthonormality of 3D radial Zernike polynomials** on `(0, 1)` against `r^2 dr`:
`∫ r in 0..1, R_ℓ^k(r) * R_ℓ^{k'}(r) * r^2 = δ_{k, k'}`. -/
theorem integral_radialZernike3D_mul (ℓ k k' : ℕ) :
    ∫ r in (0 : ℝ)..1, (radialZernike3D ℓ k).eval r * (radialZernike3D ℓ k').eval r * r ^ 2 =
      if k = k' then 1 else 0 := by
  set c : ℕ → ℝ := fun m ↦ Real.sqrt (2 * (ℓ : ℝ) + 4 * (m : ℝ) + 3)
  have h2_ne : (2 : ℝ) ^ ((ℓ : ℝ) + 5 / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  rw [show (fun r : ℝ ↦ (radialZernike3D ℓ k).eval r * (radialZernike3D ℓ k').eval r * r ^ 2) =
      fun r : ℝ ↦ (c k * c k') * (r ^ (2 * ℓ + 2) *
        ((jacobiPoly ℝ 0 ((ℓ : ℝ) + 1 / 2) k).eval (radialPhi r) *
          (jacobiPoly ℝ 0 ((ℓ : ℝ) + 1 / 2) k').eval (radialPhi r))) by
      ext r; simp only [radialZernike3D_eval_eq_jacobiPoly, c, radialPhi]
      rw [show 2 * ℓ + 2 = ℓ + ℓ + 2 by omega, pow_add, pow_add]; ring,
    intervalIntegral.integral_const_mul,
    show (∫ r in (0 : ℝ)..1, r ^ (2 * ℓ + 2) *
        ((jacobiPoly ℝ 0 ((ℓ : ℝ) + 1 / 2) k).eval (radialPhi r) *
          (jacobiPoly ℝ 0 ((ℓ : ℝ) + 1 / 2) k').eval (radialPhi r))) =
      ((2 : ℝ) ^ ((ℓ : ℝ) + 5 / 2))⁻¹ *
        ∫ x in (-1 : ℝ)..1, (1 - x) ^ (0 : ℝ) * (1 + x) ^ ((ℓ : ℝ) + 1 / 2) *
          (jacobiPoly ℝ 0 ((ℓ : ℝ) + 1 / 2) k).eval x *
          (jacobiPoly ℝ 0 ((ℓ : ℝ) + 1 / 2) k').eval x by
      rw [eq_comm]; refine (inv_mul_eq_iff_eq_mul₀ h2_ne).mpr ?_
      rw [← intervalIntegral_jacobiWeight_zero_half_eq ℓ
        (fun x ↦ (jacobiPoly ℝ 0 ((ℓ : ℝ) + 1 / 2) k).eval x *
          (jacobiPoly ℝ 0 ((ℓ : ℝ) + 1 / 2) k').eval x)]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring]
  split_ifs with hkk'
  · subst hkk'
    rw [show (∫ x in (-1 : ℝ)..1, (1 - x) ^ (0 : ℝ) * (1 + x) ^ ((ℓ : ℝ) + 1 / 2) *
          (jacobiPoly ℝ 0 ((ℓ : ℝ) + 1 / 2) k).eval x *
          (jacobiPoly ℝ 0 ((ℓ : ℝ) + 1 / 2) k).eval x) = jacobiNormSq 0 ((ℓ : ℝ) + 1 / 2) k by
        rw [jacobiNormSq_def]
        exact intervalIntegral.integral_congr fun x _ ↦ by rw [jacobiWeight_def, sq]; ring,
      jacobiNormSq_zero_add_half, show c k * c k = 2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3 from
        Real.mul_self_sqrt (by positivity)]
    have hden_ne : 2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3 ≠ 0 := by positivity
    field_simp [h2_ne, hden_ne]
  · rw [integral_jacobiPoly_mul_eq_zero (by norm_num) (neg_one_lt_add_half ℓ) hkk',
      mul_zero, mul_zero]

/-- Measure-integral form of `integral_radialZernike3D_mul` with respect to `radialBallMeasure`. -/
theorem integral_radialBallMeasure_radialZernike3D_mul (ℓ k k' : ℕ) :
    ∫ r, (radialZernike3D ℓ k).eval r * (radialZernike3D ℓ k').eval r ∂radialBallMeasure =
      if k = k' then 1 else 0 := by
  rw [integral_radialBallMeasure_eq_intervalIntegral_mul, integral_radialZernike3D_mul]

private lemma measurable_radialJacobiWeight (ℓ : ℕ) : Measurable (radialJacobiWeight ℓ) :=
  measurable_const.mul (continuous_pow (2 * ℓ)).measurable

private lemma ae_pos_radialJacobiWeight (ℓ : ℕ) :
    ∀ᵐ r ∂radialBallMeasure, 0 < radialJacobiWeight ℓ r := by
  rw [ae_radialBallMeasure_iff_ae_Ioo]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact mul_pos (Real.rpow_pos_of_pos two_pos _) (pow_pos hr.1 (2 * ℓ))

private lemma ac_radialAuxMeasure (ℓ : ℕ) : radialBallMeasure ≪ radialAuxMeasure ℓ :=
  absolutelyContinuous_withDensity_ofReal (measurable_radialJacobiWeight ℓ).aemeasurable
    (ae_pos_radialJacobiWeight ℓ)

private lemma map_radialPhi_radialAuxMeasure (ℓ : ℕ) :
    Measure.map radialPhi (radialAuxMeasure ℓ) = jacobiHalfMeasure ℓ := by
  have hν_fin : IsFiniteMeasure (radialAuxMeasure ℓ) := by
    refine isFiniteMeasure_withDensity_ofReal
      (Integrable.of_bound (measurable_radialJacobiWeight ℓ).aestronglyMeasurable
        ((2 : ℝ) ^ ((ℓ : ℝ) + 5 / 2)) ?_).hasFiniteIntegral
    rw [ae_radialBallMeasure_iff_ae_Ioo]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos two_pos _).le (pow_nonneg hr.1.le _))]
    exact mul_le_of_le_one_right (Real.rpow_pos_of_pos two_pos _).le (pow_le_one₀ hr.1.le hr.2.le)
  have hJ_fin : IsFiniteMeasure (jacobiHalfMeasure ℓ) :=
    isFiniteMeasure_jacobiMeasure (by norm_num) (neg_one_lt_add_half ℓ)
  have hφ_meas : Measurable radialPhi := by fun_prop
  have hmap_fin : IsFiniteMeasure (Measure.map radialPhi (radialAuxMeasure ℓ)) :=
    Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  change ∫ x, f.toContinuousMap x ∂(Measure.map radialPhi (radialAuxMeasure ℓ)) =
    ∫ x, f.toContinuousMap x ∂(jacobiHalfMeasure ℓ)
  rw [integral_map hφ_meas.aemeasurable f.toContinuousMap.continuous.aestronglyMeasurable,
    jacobiHalfMeasure, integral_jacobiMeasure_eq_intervalIntegral, radialAuxMeasure,
    integral_withDensity_eq_integral_toReal_smul (measurable_radialJacobiWeight ℓ).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_radialBallMeasure_eq_intervalIntegral_mul, eq_comm,
    show (∫ x in (-1 : ℝ)..1, jacobiWeight 0 ((ℓ : ℝ) + 1 / 2) x * f.toContinuousMap x) =
      ∫ x in (-1 : ℝ)..1, (1 - x) ^ (0 : ℝ) * (1 + x) ^ ((ℓ : ℝ) + 1 / 2) * f.toContinuousMap x from
      intervalIntegral.integral_congr fun x _ ↦ by rw [jacobiWeight_def],
    intervalIntegral_jacobiWeight_zero_half_eq ℓ f.toContinuousMap,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hw_nn : 0 ≤ radialJacobiWeight ℓ r :=
    mul_nonneg (Real.rpow_pos_of_pos two_pos _).le
      (by rw [pow_mul]; exact pow_nonneg (sq_nonneg r) ℓ)
  rw [ENNReal.toReal_ofReal hw_nn, smul_eq_mul]; dsimp only [radialJacobiWeight]; rw [pow_add]; ring

private lemma measurePreserving_radialPhi (ℓ : ℕ) :
    MeasurePreserving radialPhi (radialAuxMeasure ℓ) (jacobiHalfMeasure ℓ) :=
  ⟨by fun_prop, map_radialPhi_radialAuxMeasure ℓ⟩

private lemma radialPhi_comp_radialPsi_ae (ℓ : ℕ) :
    (radialPhi ∘ radialPsi) =ᵐ[jacobiHalfMeasure ℓ] id := by
  filter_upwards [ae_mem_Icc_jacobiMeasure 0 ((ℓ : ℝ) + 1 / 2)] with x hx
  simp only [Function.comp_apply, id_eq, radialPhi, radialPsi]
  rw [Real.sq_sqrt (by linarith [hx.1])]; ring

private lemma radialPsi_comp_radialPhi_ae (ℓ : ℕ) :
    (radialPsi ∘ radialPhi) =ᵐ[radialAuxMeasure ℓ] id := by
  have hac := withDensity_absolutelyContinuous radialBallMeasure
    fun r ↦ ENNReal.ofReal (radialJacobiWeight ℓ r)
  have hmem : ∀ᵐ r ∂radialBallMeasure, r ∈ Ioo (0 : ℝ) 1 :=
    ae_radialBallMeasure_iff_ae_Ioo.mpr (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hmem.filter_mono hac.ae_le] with r hr
  simp only [Function.comp_apply, id_eq, radialPhi, radialPsi]
  rw [show (2 * r ^ 2 - 1 + 1) / 2 = r ^ 2 by ring, Real.sqrt_sq hr.1.le]

private lemma measurePreserving_radialPsi (ℓ : ℕ) :
    MeasurePreserving radialPsi (jacobiHalfMeasure ℓ) (radialAuxMeasure ℓ) where
  measurable := by fun_prop
  map_eq := by
    have h1 : Measurable radialPsi := by fun_prop
    have h2 : Measurable radialPhi := by fun_prop
    rw [← map_radialPhi_radialAuxMeasure ℓ, Measure.map_map h1 h2,
      Measure.map_congr (radialPsi_comp_radialPhi_ae ℓ), Measure.map_id]

/-- **Unitary `L²` change-of-variables equivalence** from `Lp 𝕜 2 (jacobiMeasure 0 (ℓ + 1/2))` onto
`Lp 𝕜 2 radialBallMeasure`, acting via `(U_ℓ F)(r) = 2^{(ℓ + 5/2)/2} r^ℓ F(2 r^2 - 1)`. -/
def radialZernike3DL2Equiv (𝕜 : Type*) [RCLike 𝕜] (ℓ : ℕ) :
    Lp 𝕜 2 (jacobiMeasure 0 ((ℓ : ℝ) + 1 / 2)) ≃ₗᵢ[𝕜] Lp 𝕜 2 radialBallMeasure :=
  (Lp.compMeasurePreservingₗᵢEquiv 𝕜 (measurePreserving_radialPhi ℓ)
    (measurePreserving_radialPsi ℓ) (radialPhi_comp_radialPsi_ae ℓ)).trans
    (TauCeti.weightL2Isometry 𝕜 radialBallMeasure (radialJacobiWeight ℓ)
      (ae_pos_radialJacobiWeight ℓ) (measurable_radialJacobiWeight ℓ).aemeasurable)

/-- Almost-everywhere pointwise formula for `radialZernike3DL2Equiv 𝕜 ℓ`. -/
theorem coeFn_radialZernike3DL2Equiv (𝕜 : Type*) [RCLike 𝕜] (ℓ : ℕ)
    (f : Lp 𝕜 2 (jacobiMeasure 0 ((ℓ : ℝ) + 1 / 2))) :
    ⇑(radialZernike3DL2Equiv 𝕜 ℓ f) =ᵐ[radialBallMeasure]
      fun r ↦ (Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) + 5 / 2)) * r ^ ℓ) • f (2 * r ^ 2 - 1) := by
  let g := Lp.compMeasurePreservingₗᵢEquiv 𝕜 (measurePreserving_radialPhi ℓ)
    (measurePreserving_radialPsi ℓ) (radialPhi_comp_radialPsi_ae ℓ) f
  have h1 := TauCeti.coeFn_weightL2Isometry 𝕜 radialBallMeasure (radialJacobiWeight ℓ)
    (ae_pos_radialJacobiWeight ℓ) (measurable_radialJacobiWeight ℓ).aemeasurable g
  have h2 := (Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜 (measurePreserving_radialPhi ℓ)
    (measurePreserving_radialPsi ℓ) (radialPhi_comp_radialPsi_ae ℓ) f).filter_mono
    (ac_radialAuxMeasure ℓ).ae_le
  have hIoo : ∀ᵐ r ∂radialBallMeasure, r ∈ Ioo (0 : ℝ) 1 :=
    ae_radialBallMeasure_iff_ae_Ioo.mpr (ae_restrict_mem measurableSet_Ioo)
  change ⇑(TauCeti.weightL2Isometry 𝕜 radialBallMeasure (radialJacobiWeight ℓ)
    (ae_pos_radialJacobiWeight ℓ) (measurable_radialJacobiWeight ℓ).aemeasurable g)
    =ᵐ[radialBallMeasure] _
  filter_upwards [h1, h2, hIoo] with r hr1 hr2 hrIoo
  rw [hr1, hr2, Function.comp_apply]; congr 1; dsimp only [radialJacobiWeight]
  rw [Real.sqrt_mul (Real.rpow_pos_of_pos two_pos _).le, mul_comm 2 ℓ, pow_mul,
    Real.sqrt_sq (pow_nonneg hrIoo.1.le ℓ)]

/-- **Complete orthonormal `HilbertBasis` of 3D radial Zernike polynomials** in
`Lp 𝕜 2 radialBallMeasure` for every angular degree `ℓ : ℕ` and `[RCLike 𝕜]`, transported from
`Polynomial.jacobiHilbertBasis` along `radialZernike3DL2Equiv 𝕜 ℓ`. -/
def radialZernike3DHilbertBasis (𝕜 : Type*) [RCLike 𝕜] (ℓ : ℕ) :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 radialBallMeasure) :=
  (jacobiHilbertBasis 𝕜 (α := 0) (β := (ℓ : ℝ) + 1 / 2)
    (by norm_num) (neg_one_lt_add_half ℓ)).mapₗᵢ (radialZernike3DL2Equiv 𝕜 ℓ)

/-- **Element-level characterization of `radialZernike3DHilbertBasis`**: the `k`-th basis vector is
represented almost everywhere under `radialBallMeasure` by
`r ↦ algebraMap ℝ 𝕜 ((radialZernike3D ℓ k).eval r)`. -/
theorem coeFn_radialZernike3DHilbertBasis (𝕜 : Type*) [RCLike 𝕜] (ℓ k : ℕ) :
    ⇑(radialZernike3DHilbertBasis 𝕜 ℓ k) =ᵐ[radialBallMeasure]
      fun r ↦ (algebraMap ℝ 𝕜) ((radialZernike3D ℓ k).eval r) := by
  let jb := jacobiHilbertBasis 𝕜 (α := 0) (β := (ℓ : ℝ) + 1 / 2)
    (by norm_num) (neg_one_lt_add_half ℓ) k
  rw [radialZernike3DHilbertBasis, HilbertBasis.mapₗᵢ_apply]
  have hcomp := ((measurePreserving_radialPhi ℓ).quasiMeasurePreserving.ae_eq_comp
    (coeFn_jacobiHilbertBasis 𝕜 (α := 0) (β := (ℓ : ℝ) + 1 / 2)
      (by norm_num) (neg_one_lt_add_half ℓ) k)).filter_mono (ac_radialAuxMeasure ℓ).ae_le
  filter_upwards [coeFn_radialZernike3DL2Equiv 𝕜 ℓ jb, hcomp] with r hr1 hr2
  rw [hr1]
  change (Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) + 5 / 2)) * r ^ ℓ) • ((⇑jb ∘ radialPhi) r) = _
  rw [hr2, Function.comp_apply, Algebra.smul_def, ← map_mul]; congr 1
  rw [orthonormalJacobiPoly_def, eval_mul, eval_C, jacobiNormSq_zero_add_half,
    Real.sqrt_div (Real.rpow_pos_of_pos two_pos _).le, inv_div, radialZernike3D_eval_eq_jacobiPoly]
  have hsqrt2 : Real.sqrt ((2 : ℝ) ^ ((ℓ : ℝ) + 5 / 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos two_pos _)).ne'
  dsimp only [radialPhi]; field_simp [hsqrt2]

/-- **`L²` completeness of `radialZernike3D ℓ` (`radialBallMeasure` form)**: if
`f ∈ L²(radialBallMeasure)` is orthogonal to `radialZernike3D ℓ k` for all `k : ℕ`, then `f = 0`
almost everywhere under `radialBallMeasure`. -/
theorem ae_eq_zero_of_forall_integral_radialZernike3D_eq_zero (ℓ : ℕ) {f : ℝ → ℝ}
    (hf : MemLp f 2 radialBallMeasure)
    (hzero : ∀ k : ℕ, ∫ r, f r * (radialZernike3D ℓ k).eval r ∂radialBallMeasure = 0) :
    f =ᵐ[radialBallMeasure] 0 := by
  let b := radialZernike3DHilbertBasis ℝ ℓ
  let F : Lp ℝ 2 radialBallMeasure := hf.toLp f
  have hrepr : b.repr F = 0 := by
    ext k
    rw [b.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply, MeasureTheory.L2.inner_def]
    have hcongr : ∫ r, inner ℝ (b k r) (F r) ∂radialBallMeasure =
        ∫ r, f r * (radialZernike3D ℓ k).eval r ∂radialBallMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_radialZernike3DHilbertBasis ℝ ℓ k, hf.coeFn_toLp] with r hbk hF
      rw [hbk, hF, RCLike.inner_apply, RCLike.conj_to_real, Algebra.algebraMap_self,
        RingHom.id_apply, mul_comm]
    rw [hcongr, hzero k]
  exact hf.coeFn_toLp.symm.trans
    (Lp.eq_zero_iff_ae_eq_zero.mp (b.repr.injective (hrepr.trans (map_zero b.repr).symm)))

/-- **`L²` completeness of `radialZernike3D ℓ` (interval-integral form)**. -/
theorem ae_eq_zero_of_forall_intervalIntegral_radialZernike3D_eq_zero (ℓ : ℕ) {f : ℝ → ℝ}
    (hf : MemLp f 2 radialBallMeasure)
    (hzero : ∀ k : ℕ, ∫ r in (0 : ℝ)..1, f r * (radialZernike3D ℓ k).eval r * r ^ 2 = 0) :
    f =ᵐ[radialBallMeasure] 0 :=
  ae_eq_zero_of_forall_integral_radialZernike3D_eq_zero ℓ hf fun k ↦ by
    rw [integral_radialBallMeasure_eq_intervalIntegral_mul, hzero k]

/-- **`L²` completeness of `radialZernike3D ℓ` on `(0, 1)`**. -/
theorem ae_eq_zero_on_Ioo_of_forall_intervalIntegral_radialZernike3D_eq_zero (ℓ : ℕ) {f : ℝ → ℝ}
    (hf : MemLp f 2 radialBallMeasure)
    (hzero : ∀ k : ℕ, ∫ r in (0 : ℝ)..1, f r * (radialZernike3D ℓ k).eval r * r ^ 2 = 0) :
    f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
  ae_radialBallMeasure_iff_ae_Ioo.mp
    (ae_eq_zero_of_forall_intervalIntegral_radialZernike3D_eq_zero ℓ hf hzero)

end OrthonormalityAndHilbertBasis

section MonomialExpansion

/-- The monomial-to-radial-Zernike expansion coefficient
`χ_ℓ^{p, q} = √(2ℓ + 4q + 3) * (p - q + 1)_q / ((2ℓ + 2p + 3) * (ℓ + p + 5/2)_q)`. -/
def radialZernike3DChi (ℓ p q : ℕ) : ℝ :=
  Real.sqrt (2 * (ℓ : ℝ) + 4 * (q : ℝ) + 3) *
    (ascPochhammer ℝ q).eval ((p : ℝ) - (q : ℝ) + 1) /
    ((2 * (ℓ : ℝ) + 2 * (p : ℝ) + 3) * (ascPochhammer ℝ q).eval ((ℓ : ℝ) + (p : ℝ) + 5 / 2))

/-- Definitional expansion of `radialZernike3DChi`. -/
theorem radialZernike3DChi_def (ℓ p q : ℕ) :
    radialZernike3DChi ℓ p q = Real.sqrt (2 * (ℓ : ℝ) + 4 * (q : ℝ) + 3) *
      (ascPochhammer ℝ q).eval ((p : ℝ) - (q : ℝ) + 1) /
      ((2 * (ℓ : ℝ) + 2 * (p : ℝ) + 3) *
        (ascPochhammer ℝ q).eval ((ℓ : ℝ) + (p : ℝ) + 5 / 2)) := by rfl

private lemma ascPochhammer_eval_sub_add_one_eq_descFactorial (p q : ℕ) :
    (ascPochhammer ℝ q).eval ((p : ℝ) - (q : ℝ) + 1) = (p.descFactorial q : ℝ) := by
  by_cases hqp : q ≤ p
  · have h1 := ascPochhammer_nat_add_one_eq_div (p - q) q
    rw [Nat.cast_sub hqp, Nat.sub_add_cancel hqp] at h1
    rw [h1, eq_comm, eq_div_iff (by positivity), mul_comm]
    exact_mod_cast Nat.factorial_mul_descFactorial hqp
  · have hpq : p < q := Nat.lt_of_not_ge hqp
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hpq, Nat.cast_zero, ascPochhammer_eval_eq_zero_iff]
    exact ⟨q - 1 - p, by omega, by rw [Nat.cast_sub (by omega : p ≤ q - 1),
      Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; ring⟩

/-- Strict positivity of `radialZernike3DChi ℓ p q` whenever `q ≤ p`. -/
theorem radialZernike3DChi_pos (ℓ : ℕ) {p q : ℕ} (hqp : q ≤ p) :
    0 < radialZernike3DChi ℓ p q := by
  have hpq_cast : (q : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hqp
  rw [radialZernike3DChi_def]
  exact div_pos
    (mul_pos (Real.sqrt_pos.mpr (by positivity)) (ascPochhammer_eval_pos (by linarith) q))
    (mul_pos (by positivity) (ascPochhammer_eval_pos (by positivity) q))

/-- Vanishing of `radialZernike3DChi ℓ p q` whenever `p < q`. -/
@[simp, grind =]
theorem radialZernike3DChi_eq_zero_of_lt (ℓ : ℕ) {p q : ℕ} (hpq : p < q) :
    radialZernike3DChi ℓ p q = 0 := by
  rw [radialZernike3DChi_def, ascPochhammer_eval_sub_add_one_eq_descFactorial,
    Nat.descFactorial_eq_zero_iff_lt.mpr hpq, Nat.cast_zero, mul_zero, zero_div]

/-- Radial order `q = 0` specialization `χ_ℓ^{p, 0} = √(2ℓ + 3) / (2ℓ + 2p + 3)`. -/
@[simp, grind =]
theorem radialZernike3DChi_zero_right (ℓ p : ℕ) :
    radialZernike3DChi ℓ p 0 = Real.sqrt (2 * (ℓ : ℝ) + 3) / (2 * (ℓ : ℝ) + 2 * (p : ℝ) + 3) := by
  simp [radialZernike3DChi_def]

private lemma iterate_derivative_X_pow_eq (p q : ℕ) :
    (derivative^[q] (X ^ p : ℝ[X])) = C ((p.descFactorial q : ℕ) : ℝ) * X ^ (p - q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_X_pow,
      Nat.descFactorial_succ, Nat.cast_mul, map_mul, Nat.sub_sub]; ring

/-- **Exact radial monomial inner product** against `radialZernike3D ℓ q` for all `ℓ, p, q : ℕ`:
`∫ r in 0..1, r ^ (ℓ + 2 * p) * R_ℓ^q(r) * r^2 = χ_ℓ^{p, q}`. -/
theorem integral_pow_mul_radialZernike3D (ℓ p q : ℕ) :
    ∫ r in (0 : ℝ)..1, r ^ (ℓ + 2 * p) * (radialZernike3D ℓ q).eval r * r ^ 2 =
      radialZernike3DChi ℓ p q := by
  set c : ℝ := Real.sqrt (2 * (ℓ : ℝ) + 4 * (q : ℝ) + 3)
  set S : ℝ[X] := shiftedJacobiPoly ℝ ((ℓ : ℝ) + 3 / 2) 1 q
  have himg_sq : (fun r : ℝ ↦ r ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_image, Set.mem_Ioo]
    exact ⟨fun ⟨r, ⟨hr0, hr1⟩, hru⟩ ↦ hru ▸ ⟨sq_pos_of_pos hr0, pow_lt_one₀ hr0.le hr1 (by omega)⟩,
      fun ⟨hu0, hu1⟩ ↦ ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0,
        by rw [Real.sqrt_lt' zero_lt_one]; linarith⟩, Real.sq_sqrt hu0.le⟩⟩
  have hchg : ∫ r in (0 : ℝ)..1, r ^ (ℓ + 2 * p) * (radialZernike3D ℓ q).eval r * r ^ 2 =
      (c / 2) * ∫ u in Icc (0 : ℝ) 1, (X ^ p : ℝ[X]).eval u * S.eval u *
        (u ^ (((ℓ : ℝ) + 3 / 2) - 1) * (1 - u) ^ ((1 : ℝ) - 1)) := by
    conv_rhs =>
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral_image_Ioo zero_le_one (fun r ↦ r ^ 2) (fun r ↦ 2 * r) himg_sq
          (fun r _ ↦ ((hasDerivAt_pow 2 r).congr_deriv (by ring)).hasDerivWithinAt)
          (fun r hr ↦ by linarith [hr.1])]
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr2 : (r ^ 2) ^ ((ℓ : ℝ) + 1 / 2) = r ^ (2 * ℓ + 1) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.1.le, Nat.cast_ofNat,
        show (2 : ℝ) * ((ℓ : ℝ) + 1 / 2) = ((2 * ℓ + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hev := congrArg (eval r) (radialZernike3D_eq_shiftedJacobiPoly_comp ℓ q)
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_comp] at hev
    rw [hev, eval_pow, eval_X, sub_self, Real.rpow_zero, mul_one,
      show (ℓ : ℝ) + 3 / 2 - 1 = (ℓ : ℝ) + 1 / 2 by ring, hr2, ← pow_mul]
    dsimp only [c, S]; ring
  rw [hchg, integral_Icc_poly_mul_shiftedJacobiPoly_eq_iteratedDeriv (by positivity) zero_lt_one q,
    iterate_derivative_X_pow_eq p q]
  by_cases hqp : q ≤ p
  · have hbeta : ∫ u in Icc (0 : ℝ) 1,
        (C ((p.descFactorial q : ℕ) : ℝ) * (X : ℝ[X]) ^ (p - q)).eval u *
          (u ^ ((ℓ : ℝ) + 3 / 2 + (q : ℝ) - 1) * (1 - u) ^ (1 + (q : ℝ) - 1)) =
        (p.descFactorial q : ℝ) *
          ProbabilityTheory.beta ((ℓ : ℝ) + (p : ℝ) + 3 / 2) ((q : ℝ) + 1) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        ← TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (by positivity),
        ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      rw [mul_assoc ((p.descFactorial q : ℕ) : ℝ), ← mul_assoc (u ^ (p - q)),
        ← Real.rpow_natCast u (p - q), ← Real.rpow_add hu.1]
      congr 1; congr 1
      · congr 1; rw [Nat.cast_sub hqp]; ring
      · congr 1; ring
    rw [hbeta, ProbabilityTheory.beta, radialZernike3DChi_def,
      ascPochhammer_eval_sub_add_one_eq_descFactorial,
      show (ℓ : ℝ) + (p : ℝ) + 3 / 2 + ((q : ℝ) + 1) =
        ((ℓ : ℝ) + (p : ℝ) + 5 / 2) + (q : ℝ) by ring, Real.Gamma_nat_eq_factorial q,
      ascPochhammer_eval_eq_gamma_div (by positivity : 0 < (ℓ : ℝ) + (p : ℝ) + 5 / 2) q,
      show Real.Gamma ((ℓ : ℝ) + (p : ℝ) + 5 / 2) =
        ((ℓ : ℝ) + (p : ℝ) + 3 / 2) * Real.Gamma ((ℓ : ℝ) + (p : ℝ) + 3 / 2) by
        rw [show (ℓ : ℝ) + (p : ℝ) + 5 / 2 = ((ℓ : ℝ) + (p : ℝ) + 3 / 2) + 1 by ring]
        exact Real.Gamma_add_one (by positivity)]
    have hΓ1_ne : Real.Gamma ((ℓ : ℝ) + (p : ℝ) + 3 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hΓ3_ne : Real.Gamma (((ℓ : ℝ) + (p : ℝ) + 5 / 2) + (q : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hq_fac_ne : (q ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
    have hlin_ne : 2 * (ℓ : ℝ) + 2 * (p : ℝ) + 3 ≠ 0 := by positivity
    dsimp only [c]; field_simp [hΓ1_ne, hΓ3_ne, hq_fac_ne, hlin_ne]
  · have hpq : p < q := Nat.lt_of_not_ge hqp
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hpq, Nat.cast_zero, map_zero, zero_mul]
    simp [radialZernike3DChi_eq_zero_of_lt ℓ hpq]

/-- Measure-integral form of `integral_pow_mul_radialZernike3D` against `radialBallMeasure`. -/
theorem integral_radialBallMeasure_pow_mul_radialZernike3D (ℓ p q : ℕ) :
    ∫ r, r ^ (ℓ + 2 * p) * (radialZernike3D ℓ q).eval r ∂radialBallMeasure =
      radialZernike3DChi ℓ p q := by
  rw [integral_radialBallMeasure_eq_intervalIntegral_mul, integral_pow_mul_radialZernike3D]

/-- **Exact finite polynomial expansion of `X ^ (ℓ + 2 * p)`** in 3D radial Zernike polynomials:
`X ^ (ℓ + 2 * p) = ∑ q ∈ range (p + 1), C (radialZernike3DChi ℓ p q) * radialZernike3D ℓ q`. -/
theorem X_pow_eq_sum_radialZernike3D (ℓ p : ℕ) :
    (X : ℝ[X]) ^ (ℓ + 2 * p) =
      ∑ q ∈ range (p + 1), C (radialZernike3DChi ℓ p q) * radialZernike3D ℓ q := by
  set D : ℝ[X] := (X : ℝ[X]) ^ (ℓ + 2 * p) -
    ∑ q ∈ range (p + 1), C (radialZernike3DChi ℓ p q) * radialZernike3D ℓ q
  suffices hD : D = 0 from sub_eq_zero.mp hD
  have hmem : MemLp (fun r : ℝ ↦ D.eval r) 2 radialBallMeasure := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1) D.continuous.continuousOn
    refine MemLp.of_bound D.continuous.aestronglyMeasurable M ?_
    rw [ae_radialBallMeasure_iff_ae_Ioo]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact hM r (Ioo_subset_Icc_self hr)
  have horth : ∀ k : ℕ, ∫ r in (0 : ℝ)..1, D.eval r * (radialZernike3D ℓ k).eval r * r ^ 2 = 0 := by
    intro k
    have hint_poly : ∀ P : ℝ[X],
        IntervalIntegrable (fun r : ℝ ↦ P.eval r * (radialZernike3D ℓ k).eval r * r ^ 2)
          volume 0 1 := fun P ↦
      ((P.continuous.mul (radialZernike3D ℓ k).continuous).mul
        (continuous_pow 2)).intervalIntegrable 0 1
    rw [show (fun r : ℝ ↦ D.eval r * (radialZernike3D ℓ k).eval r * r ^ 2) =
        fun r : ℝ ↦ ((X : ℝ[X]) ^ (ℓ + 2 * p)).eval r * (radialZernike3D ℓ k).eval r * r ^ 2 -
          (∑ q ∈ range (p + 1), C (radialZernike3DChi ℓ p q) * radialZernike3D ℓ q).eval r *
            (radialZernike3D ℓ k).eval r * r ^ 2 by ext r; simp only [D, eval_sub]; ring,
      intervalIntegral.integral_sub (hint_poly ((X : ℝ[X]) ^ (ℓ + 2 * p))) (hint_poly _),
      show (∫ r in (0 : ℝ)..1, ((X : ℝ[X]) ^ (ℓ + 2 * p)).eval r *
          (radialZernike3D ℓ k).eval r * r ^ 2) = radialZernike3DChi ℓ p k by
        simpa only [eval_pow, eval_X] using integral_pow_mul_radialZernike3D ℓ p k,
      show (fun r : ℝ ↦
          (∑ q ∈ range (p + 1), C (radialZernike3DChi ℓ p q) * radialZernike3D ℓ q).eval r *
            (radialZernike3D ℓ k).eval r * r ^ 2) =
        fun r : ℝ ↦ ∑ q ∈ range (p + 1), radialZernike3DChi ℓ p q *
          ((radialZernike3D ℓ q).eval r * (radialZernike3D ℓ k).eval r * r ^ 2) by
        ext r; simp only [eval_finsetSum, eval_mul, eval_C, sum_mul]
        exact sum_congr rfl fun _ _ ↦ by ring,
      intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_radialZernike3D_mul]
      by_cases hkp : k ≤ p
      · rw [sum_eq_single k (fun q _ hqk ↦ by simp [hqk])
          (fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hkp)) hnot)]; simp
      · have hpk : p < k := Nat.lt_of_not_ge hkp
        rw [radialZernike3DChi_eq_zero_of_lt ℓ hpk, sum_eq_zero fun q hq ↦ by
          have : q ≠ k := by have := mem_range.mp hq; omega
          simp [this]]; simp
    · exact fun q _ ↦ (hint_poly (radialZernike3D ℓ q)).const_mul (radialZernike3DChi ℓ p q)
  have hae := ae_eq_zero_on_Ioo_of_forall_intervalIntegral_radialZernike3D_eq_zero ℓ hmem horth
  by_contra hD_ne
  have hvol0 : volume {r : ℝ | D.eval r = 0} = 0 :=
    ((D.roots.toFinset.finite_toSet).subset fun r hr ↦
      Multiset.mem_toFinset.mpr ((mem_roots hD_ne).mpr hr)).measure_zero volume
  have hcompl : volume (Ioo (0 : ℝ) 1 \ {r : ℝ | D.eval r = 0}) = 0 := by
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hae
    convert hae using 2; ext r; simp [and_comm]
  have hvol1 : volume (Ioo (0 : ℝ) 1) ≤ 0 :=
    (measure_mono (Set.sdiff_union_self.symm ▸ subset_union_left)).trans
      ((measure_union_le _ _).trans (by rw [hcompl, hvol0, add_zero]))
  rw [Real.volume_Ioo] at hvol1; norm_num at hvol1

/-- **Pointwise finite expansion of `r ^ (ℓ + 2 * p)`** in 3D radial Zernike polynomials for all
`r : ℝ`. -/
theorem rpow_eq_sum_radialZernike3D (ℓ p : ℕ) (r : ℝ) :
    r ^ (ℓ + 2 * p) =
      ∑ q ∈ range (p + 1), radialZernike3DChi ℓ p q * (radialZernike3D ℓ q).eval r := by
  simpa [eval_finsetSum] using congrArg (eval r) (X_pow_eq_sum_radialZernike3D ℓ p)

end MonomialExpansion

end Polynomial
