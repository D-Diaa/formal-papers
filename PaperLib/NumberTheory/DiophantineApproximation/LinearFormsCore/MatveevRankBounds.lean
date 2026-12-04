module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import PaperLib.NumberTheory.DiophantineApproximation.LaurentInterpolationDet

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.NumberTheory.DiophantineApproximation.LaurentProof
import PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore.WeilHeight
import TauCeti.NumberTheory.Height.FundamentalInequality

/-!
# Explicit Three-Logarithm Matveev Constants and Unconditional Rank-1 and Rank-2 Bounds

This module develops the explicit three-logarithm Matveev constants, lower-bound predicates,
monotone parameter API, and unconditional rank-$1$ and rank-$2$ lower bounds under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), without invoking any `megatheorem` or
conjecture axiom.

## Main definitions

* `PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore.matveevThreeKappa`:
  Matveev's (2000) / Mignotte–Voutier's (2024) structural constant $\kappa_1(D, \chi)$ for linear
  forms in three logarithms over a number field of degree $D$ and real-embedding index $\chi$.
* `PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore.matveevThreeLowerBoundRHS`:
  the explicit three-logarithm lower-bound magnitude $M_3(D, \chi, A, B)$.
* `PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore.SatisfiesMatveevThreeBound` and
  `PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore.SatisfiesRealMatveevThreeBound`:
  complex and real three-logarithm Matveev lower-bound predicates.

## Main results

* Parameter API: zero-degree and zero-chi vanishing (`@[simp, grind =]`), positivity, nonnegativity,
  monotonicity in $A$, $B$, and $\chi \in \{1, 2\}$, extraction of $1 \le B$, and the explicit
  comparison `lmn_lower_bound_lt_matveevThreeLowerBoundRHS` showing Laurent–Mignotte–Nesterenko's
  two-logarithm bound is strictly smaller than `matveevThreeLowerBoundRHS D 1 A B` for
  $B \le \exp(10^6)$.
* Unconditional rank-$1$ lower bounds via Liouville's height inequality (`WeilHeight`):
  `matveevThree_rank_one`, `matveevThree_rank_one_fst`, `matveevThree_rank_one_real`,
  `matveevThree_rank_one_real_fst`, `matveevThree_common_base_rank_one`, and
  `matveevThree_common_base_rank_one_of_ne_zero`.
* Unconditional rank-$2$ lower bounds via Laurent–Mignotte–Nesterenko (`LaurentProof`) and
  Laurent's interpolation determinant (`LaurentInterpolationDet`):
  `matveevThree_rank_two_real_of_zero_lmn`, `matveevThree_rank_two_real_of_zero`,
  `matveevThree_one_log_and_pi_I`, `matveevThree_one_log_and_two_pi_I`,
  `matveevThree_one_log_and_pi_I_three`, `matveevThree_exp_elim_of_rank_two_lmn`, and
  `matveevThree_exp_elim_of_rank_two`.

## References

* E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in logarithms of
  algebraic numbers. II*, Izv. Math. 64(6) (2000), 1217–1269.
* M. Mignotte and P. Voutier, *A kit for linear forms in three logarithms*, Math. Comp. 93(348)
  (2024), 1903–1951.
* M. Laurent, M. Mignotte, and Y. Nesterenko, *Formes linéaires en deux logarithmes et
  déterminants d'interpolation*, J. Number Theory 55(2) (1995), 285–321.
* M. Laurent, *Sur quelques résultats récents de transcendance*, Astérisque 198–200 (1991),
  209–230.
-/

public section

namespace PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore

open scoped BigOperators
open PaperLib.NumberField.BakerThueMahler

/-! ### Constants, Predicates, and Parameter API -/

section ConstantsAndPredicates

/-- Structural constant
$\kappa_1(D, \chi) = \frac{5 \cdot 16^5}{6\chi} e^3 (7 + 2\chi) \left(\frac{3e}{2}\right)^\chi
(26.25 + \log(D^2 \log(e D)))$ in Matveev's Theorem 2.1 for three logarithms over a number field
of degree $D$ and real-embedding index $\chi$. -/
@[expose] noncomputable def matveevThreeKappa (D χ : ℕ) : ℝ :=
  ((5 * (16 : ℝ) ^ 5) / (6 * (χ : ℝ))) * (Real.exp 1) ^ 3 * (7 + 2 * (χ : ℝ)) *
    ((3 * Real.exp 1 / 2) ^ χ) *
    (26.25 + Real.log ((D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ))))

/-- Defining formula for `matveevThreeKappa`. -/
theorem matveevThreeKappa_def (D χ : ℕ) :
    matveevThreeKappa D χ =
      ((5 * (16 : ℝ) ^ 5) / (6 * (χ : ℝ))) * (Real.exp 1) ^ 3 * (7 + 2 * (χ : ℝ)) *
        ((3 * Real.exp 1 / 2) ^ χ) *
        (26.25 + Real.log ((D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ)))) := rfl

/-- At `χ = 0`, `matveevThreeKappa D 0` vanishes by totalized division. -/
@[simp, grind =]
theorem matveevThreeKappa_zero_right (D : ℕ) : matveevThreeKappa D 0 = 0 := by
  simp [matveevThreeKappa_def]

private lemma one_le_log_exp_one_mul_natCast {D : ℕ} (hD : 1 ≤ D) :
    1 ≤ Real.log (Real.exp 1 * (D : ℝ)) := by
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
  have heD : Real.exp 1 ≤ Real.exp 1 * (D : ℝ) := le_mul_of_one_le_right (by positivity) hD1
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 * (D : ℝ)) := Real.log_le_log (Real.exp_pos 1) heD

private lemma nonneg_log_sq_mul_log_exp_one_mul {D : ℕ} (hD : 1 ≤ D) :
    0 ≤ Real.log ((D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ))) := by
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
  exact Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD1) (one_le_log_exp_one_mul_natCast hD))

/-- Positivity of `matveevThreeKappa` for `1 ≤ D` and `1 ≤ χ`. -/
theorem matveevThreeKappa_pos {D χ : ℕ} (hD : 1 ≤ D) (hχ : 1 ≤ χ) :
    0 < matveevThreeKappa D χ := by
  rw [matveevThreeKappa_def]
  have _hχ_pos : (0 : ℝ) < (χ : ℝ) := Nat.cast_pos.mpr hχ
  have hlog_nn := nonneg_log_sq_mul_log_exp_one_mul hD
  positivity

/-- Nonnegativity of `matveevThreeKappa` for all `D, χ : ℕ`. -/
theorem matveevThreeKappa_nonneg (D χ : ℕ) : 0 ≤ matveevThreeKappa D χ := by
  rcases eq_or_ne χ 0 with rfl | hχ
  · simp
  rcases eq_or_ne D 0 with rfl | hD
  · rw [matveevThreeKappa_def]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.log_zero, add_zero]
    positivity
  · exact (matveevThreeKappa_pos (Nat.one_le_iff_ne_zero.mpr hD)
      (Nat.one_le_iff_ne_zero.mpr hχ)).le

/-- Monotonicity of `matveevThreeKappa` from `χ = 1` to `χ = 2`. -/
theorem matveevThreeKappa_one_le_two (D : ℕ) :
    matveevThreeKappa D 1 ≤ matveevThreeKappa D 2 := by
  have he : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have h9 : (9 : ℝ) ≤ (11 / 2 : ℝ) * (3 * Real.exp 1 / 2) := by linarith
  have hfac : 0 ≤ ((5 * (16 : ℝ) ^ 5) / 6) * (Real.exp 1) ^ 3 * (3 * Real.exp 1 / 2) := by
    positivity
  have hcore :
      ((5 * (16 : ℝ) ^ 5) / 6) * (Real.exp 1) ^ 3 * 9 * (3 * Real.exp 1 / 2) ≤
        ((5 * (16 : ℝ) ^ 5) / 12) * (Real.exp 1) ^ 3 * 11 * (3 * Real.exp 1 / 2) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h9 hfac
    linarith
  have hlog_nn : 0 ≤ 26.25 + Real.log ((D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ))) := by
    rcases eq_or_ne D 0 with rfl | hD
    · norm_num
    · linarith [nonneg_log_sq_mul_log_exp_one_mul (Nat.one_le_iff_ne_zero.mpr hD)]
  rw [matveevThreeKappa_def, matveevThreeKappa_def]
  simp only [Nat.cast_one, mul_one, pow_one, Nat.cast_ofNat]
  have hnorm : ((6 : ℝ) * 2) = 12 ∧ (7 + 2 : ℝ) = 9 ∧ (7 + 2 * 2 : ℝ) = 11 := by norm_num
  rw [hnorm.1, hnorm.2.1, hnorm.2.2]
  exact mul_le_mul_of_nonneg_right hcore hlog_nn

/-- Monotonicity of `matveevThreeKappa` in the field degree `D ≥ 1`. -/
theorem matveevThreeKappa_mono_degree {D₁ D₂ χ : ℕ} (hD₁ : 1 ≤ D₁) (hD : D₁ ≤ D₂) :
    matveevThreeKappa D₁ χ ≤ matveevThreeKappa D₂ χ := by
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := Nat.cast_pos.mpr hD₁
  have hD_le : (D₁ : ℝ) ≤ (D₂ : ℝ) := Nat.cast_le.mpr hD
  have hlog₁ : 0 < Real.log (Real.exp 1 * (D₁ : ℝ)) := by
    linarith [one_le_log_exp_one_mul_natCast hD₁]
  have hlog_le : Real.log (Real.exp 1 * (D₁ : ℝ)) ≤ Real.log (Real.exp 1 * (D₂ : ℝ)) :=
    Real.log_le_log (mul_pos (Real.exp_pos 1) hD₁_pos)
      (mul_le_mul_of_nonneg_left hD_le (Real.exp_pos 1).le)
  have hprod_le :
      (D₁ : ℝ) ^ 2 * Real.log (Real.exp 1 * (D₁ : ℝ)) ≤
        (D₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * (D₂ : ℝ)) :=
    mul_le_mul (pow_le_pow_left₀ hD₁_pos.le hD_le 2) hlog_le hlog₁.le (by positivity)
  have hlog_outer :
      Real.log ((D₁ : ℝ) ^ 2 * Real.log (Real.exp 1 * (D₁ : ℝ))) ≤
        Real.log ((D₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * (D₂ : ℝ))) :=
    Real.log_le_log (mul_pos (sq_pos_of_pos hD₁_pos) hlog₁) hprod_le
  rw [matveevThreeKappa_def, matveevThreeKappa_def]
  gcongr

private lemma matveevThreeKappa_ge_general {D χ : ℕ} (hD : 1 ≤ D) (hχ : 1 ≤ χ) :
    (1.5e10 : ℝ) ≤ matveevThreeKappa D χ := by
  have hlog_nn := nonneg_log_sq_mul_log_exp_one_mul hD
  have he : (2.7182818 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
  have h26 : (26.25 : ℝ) ≤ 26.25 + Real.log ((D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ))) :=
    by linarith
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := Nat.cast_pos.mpr hχ
  have hbase_ge : (1 : ℝ) ≤ 3 * Real.exp 1 / 2 := by linarith
  have hχ_factor :
      12 * Real.exp 1 ≤ ((7 + 2 * (χ : ℝ)) / (χ : ℝ)) * (3 * Real.exp 1 / 2) ^ χ := by
    rcases eq_or_lt_of_le hχ with rfl | hχ2
    · simp only [Nat.cast_one, div_one, pow_one]
      linarith
    · have hratio : (2 : ℝ) ≤ (7 + 2 * (χ : ℝ)) / (χ : ℝ) := by
        rw [le_div_iff₀ hχ_pos]; linarith
      have hpow : (3 * Real.exp 1 / 2) ^ 2 ≤ (3 * Real.exp 1 / 2) ^ χ :=
        pow_le_pow_right₀ hbase_ge hχ2
      have hquad : 12 * Real.exp 1 ≤ 2 * (3 * Real.exp 1 / 2) ^ 2 := by nlinarith
      exact hquad.trans (mul_le_mul hratio hpow (by positivity) (by positivity))
  have hrew :
      ((5 * (16 : ℝ) ^ 5) / (6 * (χ : ℝ))) * (Real.exp 1) ^ 3 * (7 + 2 * (χ : ℝ)) *
          ((3 * Real.exp 1 / 2) ^ χ) =
        ((5 * (16 : ℝ) ^ 5) / 6) * (Real.exp 1) ^ 3 *
          (((7 + 2 * (χ : ℝ)) / (χ : ℝ)) * (3 * Real.exp 1 / 2) ^ χ) := by
    field_simp [hχ_pos.ne']
  rw [matveevThreeKappa_def, hrew]
  have h1 :
      ((5 * (16 : ℝ) ^ 5) / 6) * (2.7182818 : ℝ) ^ 3 * (12 * 2.7182818) * 26.25 ≤
        ((5 * (16 : ℝ) ^ 5) / 6) * (Real.exp 1) ^ 3 *
          (((7 + 2 * (χ : ℝ)) / (χ : ℝ)) * (3 * Real.exp 1 / 2) ^ χ) *
          (26.25 + Real.log ((D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ)))) := by
    have h12e :
        12 * (2.7182818 : ℝ) ≤ ((7 + 2 * (χ : ℝ)) / (χ : ℝ)) * (3 * Real.exp 1 / 2) ^ χ := by
      linarith
    gcongr
  have hnum :
      (1.5e10 : ℝ) ≤
        ((5 * (16 : ℝ) ^ 5) / 6) * (2.7182818 : ℝ) ^ 3 * (12 * 2.7182818) * 26.25 := by
    norm_num
  exact hnum.trans h1

private lemma matveevThreeKappa_one_ge {D : ℕ} (hD : 1 ≤ D) :
    (1.69e10 : ℝ) ≤ matveevThreeKappa D 1 := by
  have hlog_nn := nonneg_log_sq_mul_log_exp_one_mul hD
  have he : (2.7182818 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
  rw [matveevThreeKappa_def]
  simp only [Nat.cast_one, mul_one, pow_one]
  have h1 :
      ((5 * (16 : ℝ) ^ 5) / 6) * (2.7182818 : ℝ) ^ 3 * (7 + 2) * (3 * 2.7182818 / 2) * 26.25 ≤
        ((5 * (16 : ℝ) ^ 5) / 6) * (Real.exp 1) ^ 3 * (7 + 2) * (3 * Real.exp 1 / 2) *
          (26.25 + Real.log ((D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ)))) := by
    gcongr
    linarith
  have hnum :
      (1.69e10 : ℝ) ≤
        ((5 * (16 : ℝ) ^ 5) / 6) * (2.7182818 : ℝ) ^ 3 * (7 + 2) * (3 * 2.7182818 / 2) * 26.25 :=
    by norm_num
  exact hnum.trans h1

/-- Explicit magnitude
$M_3(D, \chi, A, B) = \kappa_1(D, \chi) D^2 A_0 A_1 A_2 \log(1.5 e D B \log(e D))$
in Matveev's Theorem 2.1 for three logarithms. -/
@[expose] noncomputable def matveevThreeLowerBoundRHS (D χ : ℕ) (A : Fin 3 → ℝ) (B : ℝ) : ℝ :=
  matveevThreeKappa D χ * (D : ℝ) ^ 2 * A 0 * A 1 * A 2 *
    Real.log (1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ)))

/-- Defining formula for `matveevThreeLowerBoundRHS`. -/
theorem matveevThreeLowerBoundRHS_def (D χ : ℕ) (A : Fin 3 → ℝ) (B : ℝ) :
    matveevThreeLowerBoundRHS D χ A B =
      matveevThreeKappa D χ * (D : ℝ) ^ 2 * A 0 * A 1 * A 2 *
        Real.log (1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ))) := rfl

/-- At `D = 0`, `matveevThreeLowerBoundRHS 0 χ A B` vanishes. -/
@[simp, grind =]
theorem matveevThreeLowerBoundRHS_zero_degree (χ : ℕ) (A : Fin 3 → ℝ) (B : ℝ) :
    matveevThreeLowerBoundRHS 0 χ A B = 0 := by
  simp [matveevThreeLowerBoundRHS_def]

/-- At `χ = 0`, `matveevThreeLowerBoundRHS D 0 A B` vanishes. -/
@[simp, grind =]
theorem matveevThreeLowerBoundRHS_zero_chi (D : ℕ) (A : Fin 3 → ℝ) (B : ℝ) :
    matveevThreeLowerBoundRHS D 0 A B = 0 := by
  simp [matveevThreeLowerBoundRHS_def]

private lemma one_le_log_matveev_arg {D : ℕ} (hD : 1 ≤ D) {B : ℝ} (hB : 1 ≤ B) :
    1 ≤ Real.log (1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ))) := by
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
  have hlog_eD := one_le_log_exp_one_mul_natCast hD
  have h1 : Real.exp 1 ≤ 1.5 * Real.exp 1 := by linarith [Real.exp_pos 1]
  have h2 : 1 ≤ (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ)) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD1 hB) hlog_eD
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ))) := by
      apply Real.log_le_log (Real.exp_pos 1)
      nlinarith [mul_le_mul h1 h2 zero_le_one (by positivity)]

private lemma log_B_add_one_le_log_matveev_arg {D : ℕ} (hD : 1 ≤ D) {B : ℝ} (hB : 1 ≤ B) :
    Real.log B + 1.4 ≤
      Real.log (1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ))) := by
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
  have hlog_eD := one_le_log_exp_one_mul_natCast hD
  have he : Real.exp 1 < 2.7183 := Real.exp_one_lt_d9.trans (by norm_num)
  have h04 : Real.exp 0.4 ≤ 1.5 := by
    have h5 : (Real.exp 0.4) ^ 5 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have hsq_lt : (Real.exp 1) ^ 2 < (2.7183 : ℝ) ^ 2 := by nlinarith [Real.exp_pos 1]
    have hlt : (Real.exp 0.4) ^ 5 < (1.5 : ℝ) ^ 5 := by rw [h5]; linarith [hsq_lt]
    exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp hlt |>.le
  have h15e : Real.exp 1.4 ≤ 1.5 * Real.exp 1 := by
    rw [show (1.4 : ℝ) = 0.4 + 1 by norm_num, Real.exp_add]
    exact mul_le_mul_of_nonneg_right h04 (Real.exp_pos 1).le
  have hB_pos : 0 < B := by linarith
  have hDlog : 1 ≤ (D : ℝ) * Real.log (Real.exp 1 * (D : ℝ)) :=
    one_le_mul_of_one_le_of_one_le hD1 hlog_eD
  have hprod : Real.exp 1.4 * B ≤
      1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ)) := by
    calc
      Real.exp 1.4 * B ≤ 1.5 * Real.exp 1 * B := mul_le_mul_of_nonneg_right h15e hB_pos.le
      _ ≤ 1.5 * Real.exp 1 * B * ((D : ℝ) * Real.log (Real.exp 1 * (D : ℝ))) :=
        le_mul_of_one_le_right (by positivity) hDlog
      _ = 1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ)) := by ring
  have hlog := Real.log_le_log (by positivity) hprod
  rw [Real.log_mul (Real.exp_pos _).ne' hB_pos.ne', Real.log_exp] at hlog
  linarith

private lemma nonneg_log_matveev_arg {D : ℕ} (hD : 1 ≤ D) {B : ℝ} (hB : 1 ≤ B) :
    0 ≤ Real.log (1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ))) := by
  linarith [one_le_log_matveev_arg hD hB]

/-- Positivity of `matveevThreeLowerBoundRHS` when `1 ≤ D`, `1 ≤ χ`, `0 < A j`, and `1 ≤ B`. -/
theorem matveevThreeLowerBoundRHS_pos {D χ : ℕ} (hD : 1 ≤ D) (hχ : 1 ≤ χ)
    {A : Fin 3 → ℝ} (hA : ∀ j, 0 < A j) {B : ℝ} (hB : 1 ≤ B) :
    0 < matveevThreeLowerBoundRHS D χ A B := by
  rw [matveevThreeLowerBoundRHS_def]
  have hκ := matveevThreeKappa_pos hD hχ
  have hlog_arg :
      0 < Real.log (1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ))) := by
    linarith [one_le_log_matveev_arg hD hB]
  have _hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hA0 := hA 0; have hA1 := hA 1; have hA2 := hA 2
  positivity

/-- Nonnegativity of `matveevThreeLowerBoundRHS` when `0 ≤ A j` and `1 ≤ B`. -/
theorem matveevThreeLowerBoundRHS_nonneg (D χ : ℕ) {A : Fin 3 → ℝ} (hA : ∀ j, 0 ≤ A j)
    {B : ℝ} (hB : 1 ≤ B) :
    0 ≤ matveevThreeLowerBoundRHS D χ A B := by
  rcases eq_or_ne D 0 with rfl | hD
  · simp
  have hlog_nn := nonneg_log_matveev_arg (Nat.one_le_iff_ne_zero.mpr hD) hB
  rw [matveevThreeLowerBoundRHS_def]
  have hκ := matveevThreeKappa_nonneg D χ
  have hA0 := hA 0; have hA1 := hA 1; have hA2 := hA 2
  positivity

/-- Monotonicity of `matveevThreeLowerBoundRHS` in the parameter vector `A`. -/
theorem matveevThreeLowerBoundRHS_mono_A (D χ : ℕ) {A A' : Fin 3 → ℝ}
    (hA : ∀ j, 0 ≤ A j) (hAA' : ∀ j, A j ≤ A' j) {B : ℝ} (hB : 1 ≤ B) :
    matveevThreeLowerBoundRHS D χ A B ≤ matveevThreeLowerBoundRHS D χ A' B := by
  rcases eq_or_ne D 0 with rfl | hD
  · simp
  have hlog_nn := nonneg_log_matveev_arg (Nat.one_le_iff_ne_zero.mpr hD) hB
  have hκ := matveevThreeKappa_nonneg D χ
  have hA0 := hA 0; have hA1 := hA 1; have hA2 := hA 2
  have hprod : A 0 * A 1 * A 2 ≤ A' 0 * A' 1 * A' 2 :=
    mul_le_mul (mul_le_mul (hAA' 0) (hAA' 1) hA1 (hA0.trans (hAA' 0)))
      (hAA' 2) hA2 (mul_nonneg (hA0.trans (hAA' 0)) (hA1.trans (hAA' 1)))
  rw [matveevThreeLowerBoundRHS_def, matveevThreeLowerBoundRHS_def,
    show matveevThreeKappa D χ * (D : ℝ) ^ 2 * A 0 * A 1 * A 2 =
      matveevThreeKappa D χ * (D : ℝ) ^ 2 * (A 0 * A 1 * A 2) by ring,
    show matveevThreeKappa D χ * (D : ℝ) ^ 2 * A' 0 * A' 1 * A' 2 =
      matveevThreeKappa D χ * (D : ℝ) ^ 2 * (A' 0 * A' 1 * A' 2) by ring]
  gcongr

/-- Monotonicity of `matveevThreeLowerBoundRHS` in `B ≥ 1`. -/
theorem matveevThreeLowerBoundRHS_mono_B (D χ : ℕ) {A : Fin 3 → ℝ} (hA : ∀ j, 0 ≤ A j)
    {B B' : ℝ} (hB : 1 ≤ B) (hBB' : B ≤ B') :
    matveevThreeLowerBoundRHS D χ A B ≤ matveevThreeLowerBoundRHS D χ A B' := by
  rcases eq_or_ne D 0 with rfl | hD
  · simp
  have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr hD
  have _hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD1
  have hlog_eD : 0 < Real.log (Real.exp 1 * (D : ℝ)) := by
    linarith [one_le_log_exp_one_mul_natCast hD1]
  have hκ := matveevThreeKappa_nonneg D χ
  have hA0 := hA 0
  have hA1 := hA 1
  have hA2 := hA 2
  have _harg_pos : 0 < 1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ)) := by
    have _hB_pos : 0 < B := by linarith
    positivity
  rw [matveevThreeLowerBoundRHS_def, matveevThreeLowerBoundRHS_def]
  gcongr

/-- Monotonicity of `matveevThreeLowerBoundRHS` from `χ = 1` to `χ = 2`. -/
theorem matveevThreeLowerBoundRHS_mono_chi_one_two (D : ℕ) {A : Fin 3 → ℝ} (hA : ∀ j, 0 ≤ A j)
    {B : ℝ} (hB : 1 ≤ B) :
    matveevThreeLowerBoundRHS D 1 A B ≤ matveevThreeLowerBoundRHS D 2 A B := by
  rcases eq_or_ne D 0 with rfl | hD
  · simp
  have hlog_nn := nonneg_log_matveev_arg (Nat.one_le_iff_ne_zero.mpr hD) hB
  have hA0 := hA 0
  have hA1 := hA 1
  have hA2 := hA 2
  rw [matveevThreeLowerBoundRHS_def, matveevThreeLowerBoundRHS_def]
  gcongr
  exact matveevThreeKappa_one_le_two D

/-- Lower-bound predicate for complex three-logarithm linear forms:
$\exp(-M_3(D, \chi, A, B)) < \|\sum_{j=0}^2 b_j \ell_j\|$ (equivalently, nonvanishing together with
$-M_3(D, \chi, A, B) < \log \|\sum_{j=0}^2 b_j \ell_j\|$). -/
@[expose] def SatisfiesMatveevThreeBound (D χ : ℕ) (ℓ : Fin 3 → ℂ) (b : Fin 3 → ℤ)
    (A : Fin 3 → ℝ) (B : ℝ) : Prop :=
  Real.exp (-matveevThreeLowerBoundRHS D χ A B) < ‖∑ j : Fin 3, (b j : ℂ) * ℓ j‖

/-- Unfolding characterization of `SatisfiesMatveevThreeBound`. -/
@[simp, grind =]
theorem satisfiesMatveevThreeBound_iff (D χ : ℕ) (ℓ : Fin 3 → ℂ) (b : Fin 3 → ℤ)
    (A : Fin 3 → ℝ) (B : ℝ) :
    SatisfiesMatveevThreeBound D χ ℓ b A B ↔
      Real.exp (-matveevThreeLowerBoundRHS D χ A B) < ‖∑ j : Fin 3, (b j : ℂ) * ℓ j‖ :=
  Iff.rfl

/-- Increasing `A` preserves `SatisfiesMatveevThreeBound`. -/
theorem SatisfiesMatveevThreeBound.mono_A {D χ : ℕ} {ℓ : Fin 3 → ℂ} {b : Fin 3 → ℤ}
    {A A' : Fin 3 → ℝ} {B : ℝ} (hA : ∀ j, 0 ≤ A j) (hAA' : ∀ j, A j ≤ A' j) (hB : 1 ≤ B)
    (h : SatisfiesMatveevThreeBound D χ ℓ b A B) :
    SatisfiesMatveevThreeBound D χ ℓ b A' B :=
  (Real.exp_le_exp.mpr (neg_le_neg (matveevThreeLowerBoundRHS_mono_A D χ hA hAA' hB))).trans_lt h

/-- Increasing `B` preserves `SatisfiesMatveevThreeBound`. -/
theorem SatisfiesMatveevThreeBound.mono_B {D χ : ℕ} {ℓ : Fin 3 → ℂ} {b : Fin 3 → ℤ}
    {A : Fin 3 → ℝ} {B B' : ℝ} (hA : ∀ j, 0 ≤ A j) (hB : 1 ≤ B) (hBB' : B ≤ B')
    (h : SatisfiesMatveevThreeBound D χ ℓ b A B) :
    SatisfiesMatveevThreeBound D χ ℓ b A B' :=
  (Real.exp_le_exp.mpr (neg_le_neg (matveevThreeLowerBoundRHS_mono_B D χ hA hB hBB'))).trans_lt h

/-- Increasing `χ` from `1` to `2` preserves `SatisfiesMatveevThreeBound`. -/
theorem SatisfiesMatveevThreeBound.mono_chi_one_two {D : ℕ} {ℓ : Fin 3 → ℂ} {b : Fin 3 → ℤ}
    {A : Fin 3 → ℝ} {B : ℝ} (hA : ∀ j, 0 ≤ A j) (hB : 1 ≤ B)
    (h : SatisfiesMatveevThreeBound D 1 ℓ b A B) :
    SatisfiesMatveevThreeBound D 2 ℓ b A B :=
  (Real.exp_le_exp.mpr (neg_le_neg (matveevThreeLowerBoundRHS_mono_chi_one_two D hA hB))).trans_lt h

/-- Lower-bound predicate for real three-logarithm linear forms:
$\exp(-M_3(D, 1, A, B)) < \lvert \sum_{j=0}^2 b_j \log \gamma_j \rvert$. -/
@[expose] def SatisfiesRealMatveevThreeBound (D : ℕ) (γ : Fin 3 → ℝ) (b : Fin 3 → ℤ)
    (A : Fin 3 → ℝ) (B : ℝ) : Prop :=
  Real.exp (-matveevThreeLowerBoundRHS D 1 A B) < |∑ j : Fin 3, (b j : ℝ) * Real.log (γ j)|

/-- Unfolding characterization of `SatisfiesRealMatveevThreeBound`. -/
@[simp, grind =]
theorem satisfiesRealMatveevThreeBound_iff (D : ℕ) (γ : Fin 3 → ℝ) (b : Fin 3 → ℤ)
    (A : Fin 3 → ℝ) (B : ℝ) :
    SatisfiesRealMatveevThreeBound D γ b A B ↔
      Real.exp (-matveevThreeLowerBoundRHS D 1 A B) < |∑ j : Fin 3, (b j : ℝ) * Real.log (γ j)| :=
  Iff.rfl

/-- Equivalence between `SatisfiesRealMatveevThreeBound` and `SatisfiesMatveevThreeBound`
at `χ = 1`. -/
theorem satisfiesRealMatveevThreeBound_iff_complex (D : ℕ) (γ : Fin 3 → ℝ)
    (b : Fin 3 → ℤ) (A : Fin 3 → ℝ) (B : ℝ) :
    SatisfiesRealMatveevThreeBound D γ b A B ↔
      SatisfiesMatveevThreeBound D 1 (fun j ↦ (Real.log (γ j) : ℂ)) b A B := by
  have hsum :
      ∑ j : Fin 3, (b j : ℂ) * (Real.log (γ j) : ℂ) =
        ((∑ j : Fin 3, (b j : ℝ) * Real.log (γ j) : ℝ) : ℂ) := by
    simp [Complex.ofReal_sum, Complex.ofReal_mul]
  rw [satisfiesRealMatveevThreeBound_iff, satisfiesMatveevThreeBound_iff, hsum,
    Complex.norm_real, Real.norm_eq_abs]

/-- Increasing `A` preserves `SatisfiesRealMatveevThreeBound`. -/
theorem SatisfiesRealMatveevThreeBound.mono_A {D : ℕ} {γ : Fin 3 → ℝ} {b : Fin 3 → ℤ}
    {A A' : Fin 3 → ℝ} {B : ℝ} (hA : ∀ j, 0 ≤ A j) (hAA' : ∀ j, A j ≤ A' j) (hB : 1 ≤ B)
    (h : SatisfiesRealMatveevThreeBound D γ b A B) :
    SatisfiesRealMatveevThreeBound D γ b A' B :=
  (satisfiesRealMatveevThreeBound_iff_complex D γ b A' B).mpr
    (((satisfiesRealMatveevThreeBound_iff_complex D γ b A B).mp h).mono_A hA hAA' hB)

/-- Increasing `B` preserves `SatisfiesRealMatveevThreeBound`. -/
theorem SatisfiesRealMatveevThreeBound.mono_B {D : ℕ} {γ : Fin 3 → ℝ} {b : Fin 3 → ℤ}
    {A : Fin 3 → ℝ} {B B' : ℝ} (hA : ∀ j, 0 ≤ A j) (hB : 1 ≤ B) (hBB' : B ≤ B')
    (h : SatisfiesRealMatveevThreeBound D γ b A B) :
    SatisfiesRealMatveevThreeBound D γ b A B' :=
  (satisfiesRealMatveevThreeBound_iff_complex D γ b A B').mpr
    (((satisfiesRealMatveevThreeBound_iff_complex D γ b A B).mp h).mono_B hA hB hBB')

/-- Extracting `1 ≤ B` from `b 0 ≠ 0`, `0 < A 0`, and `∀ j, |(b j : ℝ)| * A j / A 0 ≤ B`. -/
theorem one_le_B_of_hB {b : Fin 3 → ℤ} {A : Fin 3 → ℝ} {B : ℝ}
    (hb₀ : b 0 ≠ 0) (hA₀ : 0 < A 0) (hB : ∀ j, |(b j : ℝ)| * A j / A 0 ≤ B) :
    1 ≤ B := by
  have h1 : (1 : ℝ) ≤ |(b 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hb₀
  have h0 : |(b 0 : ℝ)| = |(b 0 : ℝ)| * A 0 / A 0 := by field_simp [hA₀.ne']
  exact (h1.trans_eq h0).trans (hB 0)

end ConstantsAndPredicates

/-! ### Comparison Between Laurent–Mignotte–Nesterenko and Matveev Three-Log Bounds -/

section LMNComparison

private lemma log_sq_le_25_mul {x : ℝ} (hx : 0.16 ≤ x) :
    (Real.log x) ^ 2 ≤ 25 * x := by
  rcases le_or_gt 1 x with hx1 | hx1
  · have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    have hlog_sqrt : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    have hlog_eq : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt (by linarith)]
      ring
    have hnonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hlt : Real.log x ≤ 2 * Real.sqrt x := by linarith
    calc
      (Real.log x) ^ 2 ≤ (2 * Real.sqrt x) ^ 2 :=
        pow_le_pow_left₀ hnonneg hlt 2
      _ = 4 * x := by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
      _ ≤ 25 * x := by linarith
  · have hlog_neg : Real.log x ≤ 0 := (Real.log_neg (by linarith) hx1).le
    have hlog_lo : -Real.log (1 / 0.16) ≤ Real.log x := by
      rw [one_div, Real.log_inv, neg_neg]
      exact Real.log_le_log (by norm_num) hx
    have hexp_ge : (1 / 0.16 : ℝ) ≤ Real.exp 2 := by
      have he : (2.7 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
      have hsq : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
      rw [← Real.exp_nat_mul] at hsq
      norm_num at hsq ⊢; linarith
    have hlog_ub : Real.log (1 / 0.16) ≤ 2 := by
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) hexp_ge
    have habs : |Real.log x| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      (Real.log x) ^ 2 = |Real.log x| ^ 2 := (sq_abs _).symm
      _ ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ 25 * x := by linarith

private lemma third_index_exists {i j : Fin 3} (hij : i ≠ j) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | exact ⟨2, by decide, by decide⟩ |
      exact ⟨1, by decide, by decide⟩ | exact ⟨0, by decide, by decide⟩

private lemma prod_three_fin3_eq {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (f : Fin 3 → ℝ) :
    f i * f j * f k = f 0 * f 1 * f 2 := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals try contradiction
  all_goals (dsimp; first | done | ring)

private lemma log_80_add_014_le : Real.log 80 + 0.14 ≤ 4.6 := by
  have he : (2.718 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
  have hpow4 : (2.718 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at hpow4
  have h_exp4 : (54.5 : ℝ) < Real.exp 4 := by norm_num at hpow4 ⊢; linarith
  have h_exp046 : (1.56 : ℝ) < Real.exp 0.46 := by
    have hlow := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.46 by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.cast_ofNat, Nat.factorial_two] at hlow
    linarith
  have h80_lt : (80 : ℝ) < Real.exp 4.46 := by
    have hmul : (80 : ℝ) < Real.exp 4 * Real.exp 0.46 := by nlinarith
    rwa [← Real.exp_add, show (4 : ℝ) + 0.46 = 4.46 by norm_num] at hmul
  have h1 : Real.log 80 ≤ 4.46 := by
    simpa [Real.log_exp] using Real.log_le_log (by norm_num) h80_lt.le
  linarith

private lemma log_13_add_014_le : Real.log 12.5 + 0.14 ≤ 2.7 := by
  have he : (2.718 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
  have hpow2 : (2.718 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at hpow2
  have h_exp2 : (7.38 : ℝ) < Real.exp 2 := by norm_num at hpow2 ⊢; linarith
  have h_exp056 : (1.7 : ℝ) < Real.exp 0.56 := by
    have hlow := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.56 by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.cast_ofNat, Nat.factorial_two] at hlow
    linarith
  have h12_lt : (12.5 : ℝ) < Real.exp 2.56 := by
    have hmul : (12.5 : ℝ) < Real.exp 2 * Real.exp 0.56 := by nlinarith
    rwa [← Real.exp_add, show (2 : ℝ) + 0.56 = 2.56 by norm_num] at hmul
  have h1 : Real.log 12.5 ≤ 2.56 := by
    simpa [Real.log_exp] using Real.log_le_log (by norm_num) h12_lt.le
  linarith

private lemma lmn_H_log_le_of_mul {D : ℕ} (hD : 1 ≤ D) {x K : ℝ}
    (hx_nn : 0 ≤ x) (hK1 : 1 ≤ K) (hxK : x ≤ K) :
    (max (Real.log x + 0.14) (max (21 / (D : ℝ)) (1 / 2))) ^ 2 ≤
      max ((Real.log K + 0.14) ^ 2) 441 := by
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
  have h21 : max (21 / (D : ℝ)) (1 / 2) ≤ 21 :=
    max_le (div_le_self (by norm_num) hD1) (by norm_num)
  have h21_sq : (max (21 / (D : ℝ)) (1 / 2)) ^ 2 ≤ 441 := by
    calc
      (max (21 / (D : ℝ)) (1 / 2)) ^ 2 ≤ 21 ^ 2 :=
        pow_le_pow_left₀ (le_trans (by norm_num) (le_max_right _ _)) h21 2
      _ = 441 := by norm_num
  rcases le_total (Real.log x + 0.14) (max (21 / (D : ℝ)) (1 / 2)) with hc | hc
  · rw [max_eq_right hc]; exact h21_sq.trans (le_max_right _ _)
  · rw [max_eq_left hc]
    have hnn : 0 ≤ Real.log x + 0.14 :=
      le_trans (le_trans (by norm_num) (le_max_right _ _)) hc
    have hlog_le : Real.log x ≤ Real.log K := by
      rcases eq_or_lt_of_le hx_nn with rfl | hx_pos
      · rw [Real.log_zero]; exact Real.log_nonneg hK1
      · exact Real.log_le_log hx_pos hxK
    exact (pow_le_pow_left₀ hnn (by linarith) 2).trans (le_max_left _ _)

private noncomputable def lmnRHS (D : ℕ) (b₁ b₂ : ℤ) (B₁ B₂ : ℝ) : ℝ :=
  24.34 * (D : ℝ) ^ 4 *
    (max (Real.log (|(b₁ : ℝ)| / ((D : ℝ) * Real.log B₂) +
        |(b₂ : ℝ)| / ((D : ℝ) * Real.log B₁)) + 0.14)
      (max (21 / (D : ℝ)) (1 / 2))) ^ 2 *
    Real.log B₁ * Real.log B₂

private lemma matveevRHS_one_ge_169e10 {D : ℕ} (hD : 1 ≤ D) {A : Fin 3 → ℝ}
    (hA : ∀ r : Fin 3, 0.16 ≤ A r) {B : ℝ} (hB1 : 1 ≤ B) :
    (1.69e10 : ℝ) * (D : ℝ) ^ 2 * (A 0 * A 1 * A 2) * (Real.log B + 1.4) ≤
      matveevThreeLowerBoundRHS D 1 A B := by
  have hκ_ge := matveevThreeKappa_one_ge hD
  have hlog_rhs := log_B_add_one_le_log_matveev_arg hD hB1
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hA0 := hA 0; have hA1 := hA 1; have hA2 := hA 2
  rw [matveevThreeLowerBoundRHS_def,
    show matveevThreeKappa D 1 * (D : ℝ) ^ 2 * A 0 * A 1 * A 2 =
      matveevThreeKappa D 1 * (D : ℝ) ^ 2 * (A 0 * A 1 * A 2) by ring]
  gcongr

private lemma lmn_D4_log_le {D : ℕ} (hD : 1 ≤ D) {i j : Fin 3} {A : Fin 3 → ℝ}
    (hA : ∀ r : Fin 3, 0.16 ≤ A r) :
    let B₁ : ℝ := Real.exp (max 1 (A i) / (D : ℝ))
    let B₂ : ℝ := Real.exp (max 1 (A j) / (D : ℝ))
    (D : ℝ) ^ 4 * Real.log B₁ * Real.log B₂ ≤ 6.25 ^ 2 * (D : ℝ) ^ 2 * (A i * A j) := by
  intro B₁ B₂
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hAi := hA i; have hAj := hA j
  have h_eq : (D : ℝ) ^ 4 * Real.log B₁ * Real.log B₂ =
      (D : ℝ) ^ 2 * (max 1 (A i) * max 1 (A j)) := by
    simp only [B₁, B₂, Real.log_exp]; field_simp [hD_pos.ne']
  have hmax_i : max 1 (A i) ≤ 6.25 * A i := max_le (by linarith) (by linarith)
  have hmax_j : max 1 (A j) ≤ 6.25 * A j := max_le (by linarith) (by linarith)
  have _hnn_i : 0 ≤ max 1 (A i) := le_trans zero_le_one (le_max_left _ _)
  have hnn_j : 0 ≤ max 1 (A j) := le_trans zero_le_one (le_max_left _ _)
  rw [h_eq]
  have := mul_le_mul hmax_i hmax_j hnn_j (by positivity)
  nlinarith [sq_nonneg (D : ℝ)]

private lemma lmn_lower_bound_lt_case_zero {D : ℕ} (hD : 1 ≤ D)
    {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    {b : Fin 3 → ℤ} {A : Fin 3 → ℝ} {B : ℝ}
    (hA : ∀ r : Fin 3, 0.16 ≤ A r) (hB1 : 1 ≤ B)
    (hB : ∀ r : Fin 3, |(b r : ℝ)| * A r / A 0 ≤ B)
    (hB_ub : B ≤ Real.exp (10 ^ 6)) (hzero : i = 0 ∨ j = 0) :
    lmnRHS D (b i) (b j) (Real.exp (max 1 (A i) / (D : ℝ)))
      (Real.exp (max 1 (A j) / (D : ℝ))) < matveevThreeLowerBoundRHS D 1 A B := by
  set B₁ : ℝ := Real.exp (max 1 (A i) / (D : ℝ))
  set B₂ : ℝ := Real.exp (max 1 (A j) / (D : ℝ))
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hB_pos : 0 < B := by linarith
  have hDlogB₁ : (D : ℝ) * Real.log B₁ = max 1 (A i) := by
    simp only [B₁, Real.log_exp]; field_simp [hD_pos.ne']
  have hDlogB₂ : (D : ℝ) * Real.log B₂ = max 1 (A j) := by
    simp only [B₂, Real.log_exp]; field_simp [hD_pos.ne']
  have hdiv_zero_eq : ∀ r : Fin 3, |(b 0 : ℝ)| / max 1 (A r) ≤ 6.25 * B := fun r ↦ by
    have h0_le : |(b 0 : ℝ)| ≤ B := by
      have h := hB 0; rwa [mul_div_cancel_right₀ _ (by linarith [hA 0])] at h
    calc
      |(b 0 : ℝ)| / max 1 (A r) ≤ B / 0.16 :=
        div_le_div₀ hB_pos.le h0_le (by norm_num) (le_trans (by norm_num) (le_max_left 1 (A r)))
      _ = 6.25 * B := by ring
  have hdiv_other_zero : ∀ r : Fin 3, |(b r : ℝ)| / max 1 (A 0) ≤ 6.25 * B := fun r ↦ by
    have hr_le : |(b r : ℝ)| ≤ B * A 0 / A r := by
      have h := hB r; rw [div_le_iff₀ (by linarith [hA 0])] at h
      rw [le_div_iff₀ (by linarith [hA r])]; linarith
    have hBA0_nn : 0 ≤ B * A 0 / A r := by have := hA 0; have := hA r; positivity
    calc
      |(b r : ℝ)| / max 1 (A 0) ≤ (B * A 0 / A r) / A 0 :=
        div_le_div₀ hBA0_nn hr_le (by linarith [hA 0]) (le_max_right 1 (A 0))
      _ = B / A r := by field_simp [show A 0 ≠ 0 by linarith [hA 0]]
      _ ≤ B / 0.16 := div_le_div_of_nonneg_left hB_pos.le (by norm_num) (hA r)
      _ = 6.25 * B := by ring
  have hb'_le : |(b i : ℝ)| / ((D : ℝ) * Real.log B₂) +
      |(b j : ℝ)| / ((D : ℝ) * Real.log B₁) ≤ 12.5 * B := by
    rw [hDlogB₁, hDlogB₂]
    rcases hzero with rfl | rfl <;>
      [linarith [hdiv_zero_eq j, hdiv_other_zero j]; linarith [hdiv_other_zero i, hdiv_zero_eq i]]
  have hH_xnn : 0 ≤ |(b i : ℝ)| / ((D : ℝ) * Real.log B₂) +
      |(b j : ℝ)| / ((D : ℝ) * Real.log B₁) := by
    have h1 : 0 ≤ (D : ℝ) * Real.log B₂ := by rw [hDlogB₂]; linarith [le_max_left 1 (A j)]
    have h2 : 0 ≤ (D : ℝ) * Real.log B₁ := by rw [hDlogB₁]; linarith [le_max_left 1 (A i)]
    positivity
  have hH_max := lmn_H_log_le_of_mul hD hH_xnn (by linarith) hb'_le
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hlogB_ub : Real.log B ≤ 10 ^ 6 := by
    simpa [Real.log_exp] using Real.log_le_log hB_pos hB_ub
  have hH_sq :
      (max (Real.log (|(b i : ℝ)| / ((D : ℝ) * Real.log B₂) +
          |(b j : ℝ)| / ((D : ℝ) * Real.log B₁)) + 0.14)
        (max (21 / (D : ℝ)) (1 / 2))) ^ 2 ≤ (10 ^ 6 + 5.4) * Real.log B + 448.29 := by
    have hlog12 : Real.log (12.5 * B) + 0.14 ≤ Real.log B + 2.7 := by
      rw [Real.log_mul (by norm_num) hB_pos.ne']; linarith [log_13_add_014_le]
    have hsq : (Real.log (12.5 * B) + 0.14) ^ 2 ≤ (Real.log B + 2.7) ^ 2 :=
      pow_le_pow_left₀ (by linarith [Real.log_nonneg (show 1 ≤ 12.5 * B by linarith)]) hlog12 2
    have hlog_sq : (Real.log B) ^ 2 ≤ 10 ^ 6 * Real.log B := by nlinarith
    exact hH_max.trans (max_le (by linarith) (by nlinarith))
  have hD4_log_le :
      (D : ℝ) ^ 4 * Real.log B₁ * Real.log B₂ ≤ 6.25 ^ 3 * (D : ℝ) ^ 2 * (A 0 * A 1 * A 2) := by
    have := hA i; have := hA j
    have hmul := le_mul_of_one_le_right (show 0 ≤
      6.25 ^ 2 * (D : ℝ) ^ 2 * (A i * A j) by positivity)
      (show 1 ≤ 6.25 * A k by linarith [hA k])
    have hle := (lmn_D4_log_le hD (i := i) (j := j) hA).trans hmul
    rwa [show 6.25 ^ 2 * (D : ℝ) ^ 2 * (A i * A j) * (6.25 * A k) =
      6.25 ^ 3 * (D : ℝ) ^ 2 * (A 0 * A 1 * A 2) by rw [← prod_three_fin3_eq hij hki hkj]; ring]
      at hle
  have hA0 := hA 0; have hA1 := hA 1; have hA2 := hA 2
  have hmul_pos : 0 < (D : ℝ) ^ 2 * (A 0 * A 1 * A 2) := by positivity
  have hcoeff_lt : 24.34 * 6.25 ^ 3 * ((10 ^ 6 + 5.4) * Real.log B + 448.29) <
      (1.69e10 : ℝ) * (Real.log B + 1.4) := by nlinarith
  have hstrict := mul_lt_mul_of_pos_left hcoeff_lt hmul_pos
  have hLHS_le : lmnRHS D (b i) (b j) B₁ B₂ ≤
      24.34 * 6.25 ^ 3 * (D : ℝ) ^ 2 * (A 0 * A 1 * A 2) *
        ((10 ^ 6 + 5.4) * Real.log B + 448.29) := by
    have hm1 := mul_le_mul_of_nonneg_left hD4_log_le (show (0 : ℝ) ≤ 24.34 by norm_num)
    have hm2 := mul_le_mul hm1 hH_sq (sq_nonneg _) (by positivity)
    rw [lmnRHS]; linarith
  exact lt_of_le_of_lt hLHS_le (lt_of_lt_of_le (by linarith) (matveevRHS_one_ge_169e10 hD hA hB1))

private lemma lmn_lower_bound_lt_case_nonzero {D : ℕ} (hD : 1 ≤ D)
    {i j : Fin 3} (hij : i ≠ j) (hi0 : i ≠ 0) (hj0 : j ≠ 0)
    {b : Fin 3 → ℤ} {A : Fin 3 → ℝ} {B : ℝ}
    (hA : ∀ r : Fin 3, 0.16 ≤ A r) (hB1 : 1 ≤ B)
    (hB : ∀ r : Fin 3, |(b r : ℝ)| * A r / A 0 ≤ B)
    (hB_ub : B ≤ Real.exp (10 ^ 6)) :
    lmnRHS D (b i) (b j) (Real.exp (max 1 (A i) / (D : ℝ)))
      (Real.exp (max 1 (A j) / (D : ℝ))) < matveevThreeLowerBoundRHS D 1 A B := by
  set B₁ : ℝ := Real.exp (max 1 (A i) / (D : ℝ))
  set B₂ : ℝ := Real.exp (max 1 (A j) / (D : ℝ))
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hB_pos : 0 < B := by linarith
  have hA0 := hA 0; have hAi := hA i; have hAj := hA j
  have hDlogB₁ : (D : ℝ) * Real.log B₁ = max 1 (A i) := by
    simp only [B₁, Real.log_exp]; field_simp [hD_pos.ne']
  have hDlogB₂ : (D : ℝ) * Real.log B₂ = max 1 (A j) := by
    simp only [B₂, Real.log_exp]; field_simp [hD_pos.ne']
  have hdiv_gen : ∀ r s : Fin 3,
      |(b r : ℝ)| / max 1 (A s) ≤ B * A 0 / (0.16 * 0.16) := fun r s ↦ by
    have hr_le : |(b r : ℝ)| * A r / A 0 ≤ B := hB r
    have hr_bnd : |(b r : ℝ)| ≤ B * A 0 / A r := by
      rw [le_div_iff₀ (by linarith [hA r])]; rw [div_le_iff₀ (by linarith)] at hr_le; linarith
    have hBA0_nn : 0 ≤ B * A 0 / A r := by have := hA r; positivity
    calc
      |(b r : ℝ)| / max 1 (A s) ≤ (B * A 0 / A r) / 0.16 :=
        div_le_div₀ hBA0_nn hr_bnd (by norm_num) (le_trans (by norm_num) (le_max_left 1 _))
      _ = B * A 0 / (A r * 0.16) := by ring
      _ ≤ B * A 0 / (0.16 * 0.16) := div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (mul_le_mul_of_nonneg_right (hA r) (by norm_num))
  have hb'_le : |(b i : ℝ)| / ((D : ℝ) * Real.log B₂) +
      |(b j : ℝ)| / ((D : ℝ) * Real.log B₁) ≤ 80 * B * A 0 := by
    rw [hDlogB₁, hDlogB₂]
    have h00 : B * A 0 / (0.16 * 0.16) + B * A 0 / (0.16 * 0.16) ≤ 80 * B * A 0 := by
      have hBA_nn : 0 ≤ B * A 0 := by positivity
      calc
        B * A 0 / (0.16 * 0.16) + B * A 0 / (0.16 * 0.16) = (625 / 8 : ℝ) * (B * A 0) := by ring
        _ ≤ 80 * (B * A 0) := mul_le_mul_of_nonneg_right (by norm_num) hBA_nn
        _ = 80 * B * A 0 := by ring
    linarith [hdiv_gen i j, hdiv_gen j i, h00]
  have hH_xnn : 0 ≤ |(b i : ℝ)| / ((D : ℝ) * Real.log B₂) +
      |(b j : ℝ)| / ((D : ℝ) * Real.log B₁) := by
    have h1 : 0 ≤ (D : ℝ) * Real.log B₂ := by rw [hDlogB₂]; linarith [le_max_left 1 (A j)]
    have h2 : 0 ≤ (D : ℝ) * Real.log B₁ := by rw [hDlogB₁]; linarith [le_max_left 1 (A i)]
    positivity
  have hH_max := lmn_H_log_le_of_mul hD hH_xnn (by nlinarith) hb'_le
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hlogB_ub : Real.log B ≤ 10 ^ 6 := by
    simpa [Real.log_exp] using Real.log_le_log hB_pos hB_ub
  have hlogA0_sq := log_sq_le_25_mul hA0
  have hH_bound :
      (max (Real.log (|(b i : ℝ)| / ((D : ℝ) * Real.log B₂) +
          |(b j : ℝ)| / ((D : ℝ) * Real.log B₁)) + 0.14)
        (max (21 / (D : ℝ)) (1 / 2))) ^ 2 ≤
        (12.5 * ((10 ^ 6 + 9.2) * Real.log B + 21.16) + 2807) * A 0 := by
    have hlog80 : Real.log (80 * B * A 0) + 0.14 ≤ (Real.log B + 4.6) + Real.log (A 0) := by
      rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) hB_pos.ne']
      linarith [log_80_add_014_le]
    have hsq1 : (Real.log (80 * B * A 0) + 0.14) ^ 2 ≤
        2 * (Real.log B + 4.6) ^ 2 + 2 * (Real.log (A 0)) ^ 2 := by
      have hsq := pow_le_pow_left₀
        (by linarith [Real.log_nonneg (show 1 ≤ 80 * B * A 0 by nlinarith)]) hlog80 2
      have hsq2 : ((Real.log B + 4.6) + Real.log (A 0)) ^ 2 ≤
          2 * (Real.log B + 4.6) ^ 2 + 2 * (Real.log (A 0)) ^ 2 := by
        nlinarith [sq_nonneg ((Real.log B + 4.6) - Real.log (A 0))]
      exact hsq.trans hsq2
    have hlogB_poly : (Real.log B + 4.6) ^ 2 ≤ (10 ^ 6 + 9.2) * Real.log B + 21.16 := by
      have hsq : (Real.log B) ^ 2 ≤ 10 ^ 6 * Real.log B := by nlinarith
      nlinarith
    have hone_le_A0 : 1 ≤ 6.25 * A 0 := by linarith
    have _htail_nn : 0 ≤ (10 ^ 6 + 9.2) * Real.log B := by positivity
    refine hH_max.trans (max_le ?_ (by nlinarith))
    have hnn : 0 ≤ 2 * ((10 ^ 6 + 9.2) * Real.log B + 21.16) := by positivity
    have h1 : 2 * (Real.log B + 4.6) ^ 2 ≤
        (12.5 * ((10 ^ 6 + 9.2) * Real.log B + 21.16)) * A 0 := by
      calc
        2 * (Real.log B + 4.6) ^ 2 ≤ 2 * ((10 ^ 6 + 9.2) * Real.log B + 21.16) := by linarith
        _ ≤ 2 * ((10 ^ 6 + 9.2) * Real.log B + 21.16) * (6.25 * A 0) :=
          le_mul_of_one_le_right hnn hone_le_A0
        _ = (12.5 * ((10 ^ 6 + 9.2) * Real.log B + 21.16)) * A 0 := by ring
    linarith
  have hprod_eq : A i * A j * A 0 = A 0 * A 1 * A 2 :=
    prod_three_fin3_eq hij hi0.symm hj0.symm A
  have hD4_log_le := lmn_D4_log_le hD (i := i) (j := j) hA
  have hA1 := hA 1; have hA2 := hA 2
  have hmul_pos : 0 < (D : ℝ) ^ 2 * (A 0 * A 1 * A 2) := by positivity
  have hcoeff_lt : 24.34 * 6.25 ^ 2 * (12.5 * ((10 ^ 6 + 9.2) * Real.log B + 21.16) + 2807) <
      (1.69e10 : ℝ) * (Real.log B + 1.4) := by nlinarith
  have hstrict := mul_lt_mul_of_pos_left hcoeff_lt hmul_pos
  have hLHS_le :
      lmnRHS D (b i) (b j) B₁ B₂ ≤
        24.34 * 6.25 ^ 2 * (D : ℝ) ^ 2 * (A 0 * A 1 * A 2) *
          (12.5 * ((10 ^ 6 + 9.2) * Real.log B + 21.16) + 2807) := by
    have hm1 := mul_le_mul_of_nonneg_left hD4_log_le (show (0 : ℝ) ≤ 24.34 by norm_num)
    have hm2 := mul_le_mul hm1 hH_bound (sq_nonneg _) (by positivity)
    rw [lmnRHS]
    linarith [show 24.34 * (6.25 ^ 2 * (D : ℝ) ^ 2 * (A i * A j)) *
        ((12.5 * ((10 ^ 6 + 9.2) * Real.log B + 21.16) + 2807) * A 0) =
      24.34 * 6.25 ^ 2 * (D : ℝ) ^ 2 * (A 0 * A 1 * A 2) *
        (12.5 * ((10 ^ 6 + 9.2) * Real.log B + 21.16) + 2807) by
      rw [← hprod_eq]; ring]
  exact lt_of_le_of_lt hLHS_le (lt_of_lt_of_le (by linarith) (matveevRHS_one_ge_169e10 hD hA hB1))

/-- Explicit comparison showing that Laurent–Mignotte–Nesterenko's two-logarithm lower-bound RHS
with $\log B_1 = \max(1, A_i)/D$, $\log B_2 = \max(1, A_j)/D$ is strictly smaller than
`matveevThreeLowerBoundRHS D 1 A B` whenever $A_r \ge 0.16$, $1 \le B \le \exp(10^6)$, and
$\lvert b_r \rvert A_r / A_0 \le B$. -/
theorem lmn_lower_bound_lt_matveevThreeLowerBoundRHS {D : ℕ} (hD : 1 ≤ D)
    {i j : Fin 3} (hij : i ≠ j) {b : Fin 3 → ℤ} {A : Fin 3 → ℝ} {B : ℝ}
    (hA : ∀ r : Fin 3, 0.16 ≤ A r) (hB1 : 1 ≤ B)
    (hB : ∀ r : Fin 3, |(b r : ℝ)| * A r / A 0 ≤ B)
    (hB_ub : B ≤ Real.exp (10 ^ 6)) :
    let B₁ : ℝ := Real.exp (max 1 (A i) / (D : ℝ))
    let B₂ : ℝ := Real.exp (max 1 (A j) / (D : ℝ))
    24.34 * (D : ℝ) ^ 4 *
      (max (Real.log (|(b i : ℝ)| / ((D : ℝ) * Real.log B₂) +
          |(b j : ℝ)| / ((D : ℝ) * Real.log B₁)) + 0.14)
        (max (21 / (D : ℝ)) (1 / 2))) ^ 2 *
      Real.log B₁ * Real.log B₂ <
      matveevThreeLowerBoundRHS D 1 A B := by
  obtain ⟨k, hki, hkj⟩ := third_index_exists hij
  by_cases hzero : i = 0 ∨ j = 0
  · exact lmn_lower_bound_lt_case_zero hD hij hki hkj hA hB1 hB hB_ub hzero
  · push Not at hzero
    exact lmn_lower_bound_lt_case_nonzero hD hij hzero.1 hzero.2 hA hB1 hB hB_ub

/-- Specialization of `lmn_lower_bound_lt_matveevThreeLowerBoundRHS` when $1 \le A_r$ for all
$r$, so $\log B_1 = A_i / D$ and $\log B_2 = A_j / D$ directly. -/
theorem lmn_lower_bound_lt_matveevThreeLowerBoundRHS_of_one_le {D : ℕ} (hD : 1 ≤ D)
    {i j : Fin 3} (hij : i ≠ j) {b : Fin 3 → ℤ} {A : Fin 3 → ℝ} {B : ℝ}
    (hA : ∀ r : Fin 3, 1 ≤ A r) (hB1 : 1 ≤ B)
    (hB : ∀ r : Fin 3, |(b r : ℝ)| * A r / A 0 ≤ B)
    (hB_ub : B ≤ Real.exp (10 ^ 6)) :
    let B₁ : ℝ := Real.exp (A i / (D : ℝ))
    let B₂ : ℝ := Real.exp (A j / (D : ℝ))
    24.34 * (D : ℝ) ^ 4 *
      (max (Real.log (|(b i : ℝ)| / ((D : ℝ) * Real.log B₂) +
          |(b j : ℝ)| / ((D : ℝ) * Real.log B₁)) + 0.14)
        (max (21 / (D : ℝ)) (1 / 2))) ^ 2 *
      Real.log B₁ * Real.log B₂ <
      matveevThreeLowerBoundRHS D 1 A B := by
  have hmain := lmn_lower_bound_lt_matveevThreeLowerBoundRHS hD hij (b := b)
    (fun r ↦ le_trans (by norm_num) (hA r)) hB1 hB hB_ub
  rwa [max_eq_right (hA i), max_eq_right (hA j)] at hmain

end LMNComparison

/-! ### Unconditional Rank-1 Three-Logarithm Matveev Lower Bounds -/

section RankOneBounds

private lemma liouville_rank_one_lt_matveevThreeLowerBoundRHS {D χ : ℕ} (hD : 1 ≤ D) (hχ : 1 ≤ χ)
    {j₀ : Fin 3} {A : Fin 3 → ℝ} (hA : ∀ r : Fin 3, 0.16 ≤ A r) {B : ℝ} (hB : 1 ≤ B) :
    Real.log 2 + (D : ℝ) * Real.log 2 + A j₀ < matveevThreeLowerBoundRHS D χ A B := by
  have hκ_ge := matveevThreeKappa_ge_general hD hχ
  have hlogB := one_le_log_matveev_arg hD hB
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
  have hD2 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := one_le_pow₀ hD1
  have hD_le_D2 : (D : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
  have hA0_16 : 0.16 ≤ A 0 := hA 0
  have hA1_16 : 0.16 ≤ A 1 := hA 1
  have hA2_16 : 0.16 ≤ A 2 := hA 2
  have hAj_16 : 0.16 ≤ A j₀ := hA j₀
  have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hA_prod_ge : 0.0256 * A j₀ ≤ A 0 * A 1 * A 2 := by
    have h12 : 0.0256 ≤ A 1 * A 2 := by nlinarith
    have _h02 : 0.0256 ≤ A 0 * A 2 := by nlinarith
    have _h01 : 0.0256 ≤ A 0 * A 1 := by nlinarith
    fin_cases j₀ <;> dsimp
    · nlinarith
    · nlinarith
    · nlinarith
  have hRHS_ge : (3.84e8 : ℝ) * (D : ℝ) ^ 2 * A j₀ ≤ matveevThreeLowerBoundRHS D χ A B := by
    rw [matveevThreeLowerBoundRHS_def,
      show matveevThreeKappa D χ * (D : ℝ) ^ 2 * A 0 * A 1 * A 2 =
        matveevThreeKappa D χ * (D : ℝ) ^ 2 * (A 0 * A 1 * A 2) by ring]
    have h1 :
        (3.84e8 : ℝ) * (D : ℝ) ^ 2 * A j₀ ≤
          (1.5e10 : ℝ) * (D : ℝ) ^ 2 * (0.0256 * A j₀) * 1 := by linarith
    have h2 :
        (1.5e10 : ℝ) * (D : ℝ) ^ 2 * (0.0256 * A j₀) * 1 ≤
          matveevThreeKappa D χ * (D : ℝ) ^ 2 * (A 0 * A 1 * A 2) *
            Real.log (1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ))) := by
      gcongr
    exact h1.trans h2
  have _hone_le_Aj : 1 ≤ 6.25 * A j₀ := by linarith
  have hLHS_le : Real.log 2 + (D : ℝ) * Real.log 2 + A j₀ < (13.5 : ℝ) * (D : ℝ) ^ 2 * A j₀ := by
    have h1 : 1 ≤ 6.25 * (D : ℝ) ^ 2 * A j₀ := by nlinarith
    have hD_bnd : (D : ℝ) ≤ 6.25 * (D : ℝ) ^ 2 * A j₀ := by nlinarith
    have hA_bnd : A j₀ ≤ (D : ℝ) ^ 2 * A j₀ := by nlinarith
    nlinarith
  have hDA_pos : 0 < (D : ℝ) ^ 2 * A j₀ := by positivity
  linarith

private lemma min_abs_sub_one_le_abs_log_real {γ : ℝ} (hγ : 0 < γ) :
    min |γ - 1| |γ⁻¹ - 1| ≤ |Real.log γ| := by
  rcases lt_trichotomy γ 1 with hlt | rfl | hgt
  · have hlog : Real.log γ ≤ γ - 1 := Real.log_le_sub_one_of_pos hγ
    have habs_sub : |γ - 1| = -(γ - 1) := abs_of_neg (sub_neg.mpr hlt)
    have habs_log : |Real.log γ| = -Real.log γ := abs_of_neg (Real.log_neg hγ hlt)
    exact (min_le_left _ _).trans (by linarith)
  · simp
  · have hlog_inv : Real.log γ⁻¹ ≤ γ⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hγ)
    rw [Real.log_inv] at hlog_inv
    have habs_inv : |γ⁻¹ - 1| = 1 - γ⁻¹ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hgt.le))]
    have habs_log : |Real.log γ| = Real.log γ := abs_of_pos (Real.log_pos hgt)
    exact (min_le_right _ _).trans (by linarith)

private lemma exp_neg_lt_of_log_gt {r x : ℝ} (hx : 0 < x) (h : -r < Real.log x) :
    Real.exp (-r) < x := by
  simpa [Real.exp_log hx] using Real.exp_lt_exp.mpr h

/-- Unconditional (under standard Lean axioms) rank-$1$ complex Matveev three-logarithm lower
bound: when all exponents except $b_{j_0}$ vanish, $b_{j_0} \ne 0$, and $\ell_{j_0} \ne 0$,
`SatisfiesMatveevThreeBound` holds via Liouville's inequality. -/
theorem matveevThree_rank_one {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (χ : ℕ) (hχ : 1 ≤ χ)
    (α : Fin 3 → K) (ℓ : Fin 3 → ℂ) (b : Fin 3 → ℤ) (A : Fin 3 → ℝ) (B : ℝ)
    (_hα₀ : ∀ j : Fin 3, α j ≠ 0)
    (hℓ : ∀ j : Fin 3, Complex.exp (ℓ j) = σ (α j))
    (j₀ : Fin 3) (hℓ₀ : ℓ j₀ ≠ 0) (hb_ne : b j₀ ≠ 0) (hb_zero : ∀ j ≠ j₀, b j = 0)
    (hA : ∀ j : Fin 3,
      max ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ (α j))
        (max ‖ℓ j‖ 0.16) ≤ A j)
    (hB1 : 1 ≤ B) :
    SatisfiesMatveevThreeBound (Module.finrank ℚ K) χ ℓ b A B := by
  have hsum : ∑ j : Fin 3, (b j : ℂ) * ℓ j = (b j₀ : ℂ) * ℓ j₀ := by
    refine Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem)
    simp [hb_zero j hj]
  rw [satisfiesMatveevThreeBound_iff, hsum]
  refine exp_neg_lt_of_log_gt (norm_pos_iff.mpr (mul_ne_zero (Int.cast_ne_zero.mpr hb_ne) hℓ₀)) ?_
  set D : ℕ := Module.finrank ℚ K
  have hD : 1 ≤ D := Module.finrank_pos
  have hA16 : ∀ j : Fin 3, 0.16 ≤ A j := fun j ↦
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hA j)
  have hApos : ∀ j : Fin 3, 0 < A j := fun j ↦ by linarith [hA16 j]
  have hRHS_pos : 0 < matveevThreeLowerBoundRHS D χ A B :=
    matveevThreeLowerBoundRHS_pos hD hχ hApos hB1
  have hb_ge : (1 : ℝ) ≤ |(b j₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hb_ne
  by_cases hα1 : α j₀ = 1
  · have hexp1 : Complex.exp (ℓ j₀) = 1 := by rw [hℓ j₀, hα1, map_one]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hk_ne : k ≠ 0 := by
      intro hk0; apply hℓ₀; rw [hk, hk0]; simp
    have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
    have hnorm_ge : 1 < ‖(b j₀ : ℂ) * ℓ j₀‖ := by
      rw [norm_mul, Complex.norm_intCast, hk, norm_mul, Complex.norm_intCast,
        show (2 : ℂ) * Real.pi * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
          push_cast; rfl,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_I, mul_one]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hbk : (1 : ℝ) ≤ |(b j₀ : ℝ)| * |(k : ℝ)| := by nlinarith
      nlinarith
    have hlog_pos : 0 < Real.log ‖(b j₀ : ℂ) * ℓ j₀‖ := Real.log_pos hnorm_ge
    linarith
  · by_cases hnorm1 : 1 < ‖(b j₀ : ℂ) * ℓ j₀‖
    · have hlog_pos : 0 < Real.log ‖(b j₀ : ℂ) * ℓ j₀‖ := Real.log_pos hnorm1
      linarith
    · push Not at hnorm1
      have hmul_le : ‖ℓ j₀‖ ≤ ‖(b j₀ : ℂ) * ℓ j₀‖ := by
        rw [norm_mul, Complex.norm_intCast]
        exact le_mul_of_one_le_left (norm_nonneg _) hb_ge
      have htrans := norm_cexp_sub_one_le_two_mul_norm (hmul_le.trans hnorm1)
      rw [hℓ j₀] at htrans
      have hliou := liouville_sub_norm_ge σ hα1
      rw [NumberField.absLogHeight₁_one, add_zero, map_one] at hliou
      have hlhs_pos :
          0 < (1 / 2 : ℝ) * Real.exp (-(D : ℝ) * (Real.log 2 + NumberField.absLogHeight₁ (α j₀))) :=
        by positivity
      have hlog := Real.log_le_log hlhs_pos (by linarith :
        (1 / 2 : ℝ) * Real.exp (-(D : ℝ) * (Real.log 2 + NumberField.absLogHeight₁ (α j₀))) ≤
          ‖(b j₀ : ℂ) * ℓ j₀‖)
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div,
        Real.log_inv] at hlog
      have hAj_ht : (D : ℝ) * NumberField.absLogHeight₁ (α j₀) ≤ A j₀ :=
        (le_max_left _ _).trans (hA j₀)
      have hcmp := liouville_rank_one_lt_matveevThreeLowerBoundRHS hD hχ hA16 hB1 (j₀ := j₀)
      linarith

/-- Specialization of `matveevThree_rank_one` to `j₀ = 0` (`b 1 = 0 ∧ b 2 = 0`), extracting
`1 ≤ B` automatically from `hB : ∀ j, |(b j : ℝ)| * A j / A 0 ≤ B`. -/
theorem matveevThree_rank_one_fst {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (χ : ℕ) (hχ : 1 ≤ χ)
    (α : Fin 3 → K) (ℓ : Fin 3 → ℂ) (b : Fin 3 → ℤ) (A : Fin 3 → ℝ) (B : ℝ)
    (hα₀ : ∀ j : Fin 3, α j ≠ 0)
    (hℓ : ∀ j : Fin 3, Complex.exp (ℓ j) = σ (α j))
    (hℓ₀ : ℓ 0 ≠ 0) (hb₀ : b 0 ≠ 0) (hb1 : b 1 = 0) (hb2 : b 2 = 0)
    (hA : ∀ j : Fin 3,
      max ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ (α j))
        (max ‖ℓ j‖ 0.16) ≤ A j)
    (hB : ∀ j : Fin 3, |(b j : ℝ)| * A j / A 0 ≤ B) :
    SatisfiesMatveevThreeBound (Module.finrank ℚ K) χ ℓ b A B :=
  matveevThree_rank_one σ χ hχ α ℓ b A B hα₀ hℓ 0 hℓ₀ hb₀
    (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | exact hb1 | exact hb2) hA
    (one_le_B_of_hB hb₀
      (by linarith [((le_max_right _ _).trans (le_max_right _ _)).trans (hA 0)]) hB)

/-- Unconditional (under standard Lean axioms) rank-$1$ real Matveev three-logarithm lower bound
over any finite-degree intermediate field $E \subseteq \mathbb{R}$, for any surviving index `j₀`.
-/
theorem matveevThree_rank_one_real (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (γ : Fin 3 → E) (b : Fin 3 → ℤ) (A : Fin 3 → ℝ) (B : ℝ)
    (hγ_pos : ∀ j : Fin 3, 0 < (γ j : ℝ))
    (j₀ : Fin 3) (hγ_ne : (γ j₀ : ℝ) ≠ 1) (hb_ne : b j₀ ≠ 0) (hb_zero : ∀ j ≠ j₀, b j = 0)
    (hA : ∀ j : Fin 3,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ j : ℝ))
        (max |Real.log (γ j : ℝ)| 0.16) ≤ A j)
    (hB1 : 1 ≤ B) :
    SatisfiesRealMatveevThreeBound (Module.finrank ℚ E) (fun j ↦ (γ j : ℝ)) b A B := by
  have : NumberField E := {}
  rw [satisfiesRealMatveevThreeBound_iff_complex]
  let σ : E →+* ℂ := Complex.ofRealHom.comp E.val
  have hα₀ : ∀ j : Fin 3, γ j ≠ 0 := fun j hj ↦ by
    have h := hγ_pos j
    rw [hj] at h
    simp at h
  have hℓ : ∀ j : Fin 3, Complex.exp (Real.log (γ j : ℝ) : ℂ) = σ (γ j) := fun j ↦ by
    change Complex.exp (Real.log (γ j : ℝ) : ℂ) = ((γ j : ℝ) : ℂ)
    rw [← Complex.ofReal_exp, Real.exp_log (hγ_pos j)]
  have hℓ₀ : (Real.log (γ j₀ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one (hγ_pos j₀) hγ_ne)
  have hAC : ∀ j : Fin 3,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ j))
        (max ‖(Real.log (γ j : ℝ) : ℂ)‖ 0.16) ≤ A j := fun j ↦ by
    have hht : NumberField.absLogHeight₁ (γ j) = NumberField.absLogHeight₁ (γ j : ℝ) :=
      (NumberField.absLogHeight₁_map (E.val : E →+* ℝ) (γ j)).symm
    have hnorm : ‖(Real.log (γ j : ℝ) : ℂ)‖ = |Real.log (γ j : ℝ)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hht, hnorm]
    exact hA j
  exact matveevThree_rank_one σ 1 le_rfl γ (fun j ↦ (Real.log (γ j : ℝ) : ℂ)) b A B
    hα₀ hℓ j₀ hℓ₀ hb_ne hb_zero hAC hB1

/-- Specialization of `matveevThree_rank_one_real` to `j₀ = 0` (`b 1 = 0 ∧ b 2 = 0`), extracting
`1 ≤ B` from `hB`. -/
theorem matveevThree_rank_one_real_fst (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (γ : Fin 3 → E) (b : Fin 3 → ℤ) (A : Fin 3 → ℝ) (B : ℝ)
    (hγ_pos : ∀ j : Fin 3, 0 < (γ j : ℝ))
    (hγ₀_ne : (γ 0 : ℝ) ≠ 1) (hb₀ : b 0 ≠ 0) (hb1 : b 1 = 0) (hb2 : b 2 = 0)
    (hA : ∀ j : Fin 3,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ j : ℝ))
        (max |Real.log (γ j : ℝ)| 0.16) ≤ A j)
    (hB : ∀ j : Fin 3, |(b j : ℝ)| * A j / A 0 ≤ B) :
    SatisfiesRealMatveevThreeBound (Module.finrank ℚ E) (fun j ↦ (γ j : ℝ)) b A B := by
  have hA0_pos : 0 < A 0 := by
    have h016 : 0.16 ≤ A 0 := ((le_max_right _ _).trans (le_max_right _ _)).trans (hA 0)
    linarith
  have hB1 : 1 ≤ B := one_le_B_of_hB hb₀ hA0_pos hB
  refine matveevThree_rank_one_real E γ b A B hγ_pos 0 hγ₀_ne hb₀ ?_ hA hB1
  intro j hj
  fin_cases j
  · exact absurd rfl hj
  · exact hb1
  · exact hb2

/-- Unconditional (under standard Lean axioms) rank-$1$ Matveev bound for three bases sharing a
common positive generator $\eta \in E \setminus \{1\}$ ($\gamma_j = \eta^{m_j}$) with
$\sum_j b_j m_j \ne 0$. -/
theorem matveevThree_common_base_rank_one
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (η : E) (hη_pos : 0 < (η : ℝ)) (hη_ne : (η : ℝ) ≠ 1)
    (γ : Fin 3 → E) (m b : Fin 3 → ℤ) (A : Fin 3 → ℝ) (B : ℝ)
    (hγ : ∀ j : Fin 3, γ j = η ^ m j)
    (hsum_ne : ∑ j : Fin 3, b j * m j ≠ 0)
    (hη_A : (Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (η : ℝ) ≤ A 0)
    (hA16 : ∀ j : Fin 3, 0.16 ≤ A j)
    (hB1 : 1 ≤ B) :
    SatisfiesRealMatveevThreeBound (Module.finrank ℚ E) (fun j ↦ (γ j : ℝ)) b A B := by
  have : NumberField E := {}
  rw [satisfiesRealMatveevThreeBound_iff]
  set D : ℕ := Module.finrank ℚ E
  have hD : 1 ≤ D := Module.finrank_pos
  set k : ℤ := ∑ j : Fin 3, b j * m j
  have hsum : ∑ j : Fin 3, (b j : ℝ) * Real.log (γ j : ℝ) = (k : ℝ) * Real.log (η : ℝ) := by
    have hterm : ∀ j : Fin 3, (b j : ℝ) * Real.log (γ j : ℝ) =
        ((b j * m j : ℤ) : ℝ) * Real.log (η : ℝ) := fun j ↦ by
      have hpow : (γ j : ℝ) = (η : ℝ) ^ m j := by
        rw [hγ j]
        exact map_zpow₀ (E.val : E →+* ℝ) η (m j)
      rw [hpow, Real.log_zpow]
      push_cast
      ring
    simp_rw [hterm, ← Finset.sum_mul, k]
    push_cast
    rfl
  rw [hsum]
  refine exp_neg_lt_of_log_gt (abs_pos.mpr
    (mul_ne_zero (Int.cast_ne_zero.mpr hsum_ne) (Real.log_ne_zero_of_pos_of_ne_one hη_pos hη_ne)))
    ?_
  have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hsum_ne
  have hmin_pos : 0 < min |(η : ℝ) - 1| |(η : ℝ)⁻¹ - 1| :=
    lt_min (abs_pos.mpr (sub_ne_zero.mpr hη_ne))
      (abs_pos.mpr (sub_ne_zero.mpr (inv_ne_one.mpr hη_ne)))
  have hmin_le : min |(η : ℝ) - 1| |(η : ℝ)⁻¹ - 1| ≤ |(k : ℝ) * Real.log (η : ℝ)| := by
    rw [abs_mul]
    calc min |(η : ℝ) - 1| |(η : ℝ)⁻¹ - 1| ≤ |Real.log (η : ℝ)| :=
        min_abs_sub_one_le_abs_log_real hη_pos
      _ ≤ |(k : ℝ)| * |Real.log (η : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hk_ge
  have hlog_ge := Real.log_le_log hmin_pos hmin_le
  let σC : E →+* ℂ := Complex.ofRealHom.comp E.val
  have hliou_pos : ∀ s : ℤ, |s| = 1 →
      -((D : ℝ) * (Real.log 2 + NumberField.absLogHeight₁ (η : ℝ))) ≤
        Real.log |(η : ℝ) ^ s - 1| := fun s hs ↦ by
    have hs_ne : η ^ s ≠ 1 := by
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hs with rfl | rfl
      · exact fun h1 ↦ hη_ne (by simpa using congrArg Subtype.val h1)
      · exact fun h1 ↦ (inv_ne_one.mpr hη_ne) (by simpa using congrArg Subtype.val h1)
    have hl := liouville_sub_norm_ge σC (α := η ^ s) (β := 1) hs_ne
    have hs_nat : s.natAbs = 1 := by
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hs with rfl | rfl <;> rfl
    have hht_s : NumberField.absLogHeight₁ (η ^ s) = NumberField.absLogHeight₁ (η : ℝ) := by
      rw [absLogHeight₁_zpow, hs_nat, Nat.cast_one, one_mul]
      exact (NumberField.absLogHeight₁_map (E.val : E →+* ℝ) η).symm
    rw [hht_s, NumberField.absLogHeight₁_one, add_zero, map_one] at hl
    have hnorm_eq : ‖σC (η ^ s) - 1‖ = |(η : ℝ) ^ s - 1| := by
      have hcoe : σC (η ^ s) = (((η : ℝ) ^ s : ℝ) : ℂ) := by simp [σC]
      rw [hcoe, show (((η : ℝ) ^ s : ℝ) : ℂ) - 1 = (((η : ℝ) ^ s - 1 : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
    have hlog := Real.log_le_log (Real.exp_pos _) (hnorm_eq ▸ hl)
    rwa [Real.log_exp, neg_mul] at hlog
  have hlog_min :
      -((D : ℝ) * (Real.log 2 + NumberField.absLogHeight₁ (η : ℝ))) ≤
        Real.log (min |(η : ℝ) - 1| |(η : ℝ)⁻¹ - 1|) := by
    rcases min_cases |(η : ℝ) - 1| |(η : ℝ)⁻¹ - 1| with ⟨heq, _⟩ | ⟨heq, _⟩
    · have hl1 := hliou_pos 1 (by norm_num); rwa [zpow_one, ← heq] at hl1
    · have hl_neg1 := hliou_pos (-1) (by norm_num); rwa [zpow_neg_one, ← heq] at hl_neg1
  have hcmp := liouville_rank_one_lt_matveevThreeLowerBoundRHS hD le_rfl hA16 hB1 (j₀ := 0)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith

/-- Corollary of `matveevThree_common_base_rank_one` when `m 0 ≠ 0` and `A` satisfies the
standard Matveev height lower bounds on `γ`. -/
theorem matveevThree_common_base_rank_one_of_ne_zero
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (η : E) (hη_pos : 0 < (η : ℝ)) (hη_ne : (η : ℝ) ≠ 1)
    (γ : Fin 3 → E) (m b : Fin 3 → ℤ) (A : Fin 3 → ℝ) (B : ℝ)
    (hγ : ∀ j : Fin 3, γ j = η ^ m j)
    (hm₀ : m 0 ≠ 0)
    (hsum_ne : ∑ j : Fin 3, b j * m j ≠ 0)
    (hA : ∀ j : Fin 3,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ j : ℝ))
        (max |Real.log (γ j : ℝ)| 0.16) ≤ A j)
    (hB1 : 1 ≤ B) :
    SatisfiesRealMatveevThreeBound (Module.finrank ℚ E) (fun j ↦ (γ j : ℝ)) b A B := by
  have : NumberField E := {}
  have hm0_ge : (1 : ℝ) ≤ ((m 0).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm₀
  have hη_ht :
      (Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (η : ℝ) ≤ A 0 := by
    have h1 : NumberField.absLogHeight₁ (η : ℝ) ≤ NumberField.absLogHeight₁ (γ 0 : ℝ) := by
      have hγ0 : NumberField.absLogHeight₁ (γ 0 : ℝ) = NumberField.absLogHeight₁ (γ 0) :=
        NumberField.absLogHeight₁_map (E.val : E →+* ℝ) (γ 0)
      have hη0 : NumberField.absLogHeight₁ (η : ℝ) = NumberField.absLogHeight₁ η :=
        NumberField.absLogHeight₁_map (E.val : E →+* ℝ) η
      rw [hγ0, hη0, hγ 0, absLogHeight₁_zpow]
      exact le_mul_of_one_le_left (NumberField.zero_le_absLogHeight₁ η) hm0_ge
    have hD_nn : (0 : ℝ) ≤ (Module.finrank ℚ E : ℝ) := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left h1 hD_nn).trans ((le_max_left _ _).trans (hA 0))
  have hA16 : ∀ j : Fin 3, 0.16 ≤ A j := fun j ↦
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hA j)
  exact matveevThree_common_base_rank_one E η hη_pos hη_ne γ m b A B hγ hsum_ne hη_ht hA16 hB1

end RankOneBounds

/-! ### Unconditional Rank-2 Three-Logarithm Lower Bounds -/

section RankTwoBounds

private lemma sum_fin3_eq_two_of_zero {j₀ i j : Fin 3} (hi : i ≠ j₀) (hj : j ≠ j₀) (hij : i ≠ j)
    (f : Fin 3 → ℝ) (hf : f j₀ = 0) :
    ∑ r : Fin 3, f r = f i + f j := by
  rw [Fin.sum_univ_three]
  fin_cases j₀ <;> fin_cases i <;> fin_cases j <;>
    first | contradiction | (dsimp at hf ⊢; linarith)

private lemma sum_fin3_log_ne_zero_of_indep {γ : Fin 3 → ℝ} {b : Fin 3 → ℤ}
    (hγ_pos : ∀ r : Fin 3, 0 < γ r) {j₀ i j : Fin 3} (hi : i ≠ j₀) (hj : j ≠ j₀)
    (hij : i ≠ j) (hb_zero : b j₀ = 0) (hb_i : b i ≠ 0)
    (hindep : ∀ k₁ k₂ : ℤ, γ i ^ k₁ * γ j ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0) :
    ∑ r : Fin 3, (b r : ℝ) * Real.log (γ r) ≠ 0 := by
  intro h0
  have hsum : (b i : ℝ) * Real.log (γ i) + (b j : ℝ) * Real.log (γ j) = 0 := by
    rw [← sum_fin3_eq_two_of_zero hi hj hij (fun r ↦ (b r : ℝ) * Real.log (γ r))
      (by simp [hb_zero])]
    exact h0
  have hexp := congrArg Real.exp hsum
  rw [Real.exp_add, Real.exp_zero, mul_comm (b i : ℝ), mul_comm (b j : ℝ),
    ← Real.rpow_def_of_pos (hγ_pos i), ← Real.rpow_def_of_pos (hγ_pos j),
    Real.rpow_intCast, Real.rpow_intCast] at hexp
  exact hb_i (hindep (b i) (b j) hexp).1

/-- Unconditional (under standard Lean axioms) Laurent–Mignotte–Nesterenko lower bound for a
three-logarithm real linear form with one vanishing exponent $b_{j_0} = 0$, valid for all $B$
without upper bound on $B$. -/
theorem matveevThree_rank_two_real_of_zero_lmn
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (γ : Fin 3 → E) (b : Fin 3 → ℤ) (A : Fin 3 → ℝ)
    (hγ_pos : ∀ r : Fin 3, 0 < (γ r : ℝ))
    (j₀ i j : Fin 3) (hi : i ≠ j₀) (hj : j ≠ j₀) (hij : i ≠ j)
    (hb_zero : b j₀ = 0) (hb_i : b i ≠ 0) (hb_j : b j ≠ 0)
    (hindep : ∀ k₁ k₂ : ℤ, (γ i : ℝ) ^ k₁ * (γ j : ℝ) ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    (hA : ∀ r : Fin 3,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ r : ℝ))
        (max |Real.log (γ r : ℝ)| 0.16) ≤ A r) :
    let D : ℕ := Module.finrank ℚ E;
    let B₁ : ℝ := Real.exp (max 1 (A i) / (D : ℝ));
    let B₂ : ℝ := Real.exp (max 1 (A j) / (D : ℝ));
    -(24.34 * (D : ℝ) ^ 4 *
      (max (Real.log (|(b i : ℝ)| / ((D : ℝ) * Real.log B₂) +
          |(b j : ℝ)| / ((D : ℝ) * Real.log B₁)) + 0.14)
        (max (21 / (D : ℝ)) (1 / 2))) ^ 2 *
      Real.log B₁ * Real.log B₂) <
      Real.log |∑ r : Fin 3, (b r : ℝ) * Real.log (γ r : ℝ)| := by
  intro D B₁ B₂
  have hD : 1 ≤ D := Module.finrank_pos
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hB₁_gt : 1 < B₁ := by
    rw [Real.one_lt_exp_iff]
    exact div_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 (A i))) hD_pos
  have hB₂_gt : 1 < B₂ := by
    rw [Real.one_lt_exp_iff]
    exact div_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 (A j))) hD_pos
  have hlogB_cond : ∀ r : Fin 3,
      max (NumberField.absLogHeight₁ (γ r : ℝ))
        (max (|Real.log (γ r : ℝ)| / (D : ℝ)) (1 / (D : ℝ))) ≤
        Real.log (Real.exp (max 1 (A r) / (D : ℝ))) := fun r ↦ by
    rw [Real.log_exp]
    have hAr := hA r
    have h1 : NumberField.absLogHeight₁ (γ r : ℝ) ≤ max 1 (A r) / (D : ℝ) := by
      rw [le_div_iff₀ hD_pos, mul_comm]
      exact ((le_max_left _ _).trans hAr).trans (le_max_right 1 (A r))
    have h2 : |Real.log (γ r : ℝ)| / (D : ℝ) ≤ max 1 (A r) / (D : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hD_pos.le
      exact (((le_max_left _ _).trans (le_max_right _ _)).trans hAr).trans (le_max_right 1 (A r))
    have h3 : 1 / (D : ℝ) ≤ max 1 (A r) / (D : ℝ) :=
      div_le_div_of_nonneg_right (le_max_left 1 (A r)) hD_pos.le
    exact max_le h1 (max_le h2 h3)
  have hlmn := LaurentProof.laurentMignotteNesterenko_two_logs_proof E (γ i) (γ j) (b i) (b j)
    B₁ B₂ (hγ_pos i) (hγ_pos j) hindep hb_i hb_j hB₁_gt hB₂_gt
    (hlogB_cond i) (hlogB_cond j)
  have hsum :
      ∑ r : Fin 3, (b r : ℝ) * Real.log (γ r : ℝ) =
        (b i : ℝ) * Real.log (γ i : ℝ) + (b j : ℝ) * Real.log (γ j : ℝ) :=
    sum_fin3_eq_two_of_zero hi hj hij (fun r ↦ (b r : ℝ) * Real.log (γ r : ℝ)) (by simp [hb_zero])
  rwa [hsum]

/-- Unconditional (under standard Lean axioms) rank-$2$ real Matveev three-logarithm lower bound
when one exponent vanishes (`b j₀ = 0`) and the remaining two bases are multiplicatively
independent, for $1 \le B \le \exp(10^6)$. -/
theorem matveevThree_rank_two_real_of_zero
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (γ : Fin 3 → E) (b : Fin 3 → ℤ) (A : Fin 3 → ℝ) (B : ℝ)
    (hγ_pos : ∀ r : Fin 3, 0 < (γ r : ℝ))
    (j₀ i j : Fin 3) (hi : i ≠ j₀) (hj : j ≠ j₀) (hij : i ≠ j)
    (hb_zero : b j₀ = 0) (hb_i : b i ≠ 0) (hb_j : b j ≠ 0)
    (hindep : ∀ k₁ k₂ : ℤ, (γ i : ℝ) ^ k₁ * (γ j : ℝ) ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    (hA : ∀ r : Fin 3,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ r : ℝ))
        (max |Real.log (γ r : ℝ)| 0.16) ≤ A r)
    (hB1 : 1 ≤ B)
    (hB : ∀ r : Fin 3, |(b r : ℝ)| * A r / A 0 ≤ B)
    (hB_ub : B ≤ Real.exp (10 ^ 6)) :
    SatisfiesRealMatveevThreeBound (Module.finrank ℚ E) (fun r ↦ (γ r : ℝ)) b A B := by
  rw [satisfiesRealMatveevThreeBound_iff]
  refine exp_neg_lt_of_log_gt (abs_pos.mpr
    (sum_fin3_log_ne_zero_of_indep hγ_pos hi hj hij hb_zero hb_i hindep)) ?_
  have hD : 1 ≤ Module.finrank ℚ E := Module.finrank_pos
  have hA16 : ∀ r : Fin 3, 0.16 ≤ A r := fun r ↦
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hA r)
  have hlmn := matveevThree_rank_two_real_of_zero_lmn E γ b A hγ_pos j₀ i j hi hj hij
    hb_zero hb_i hb_j hindep hA
  have hcmp := lmn_lower_bound_lt_matveevThreeLowerBoundRHS hD hij (b := b) hA16 hB1 hB hB_ub
  dsimp only at hlmn hcmp
  linarith

/-- Unconditional (under standard Lean axioms) complex rank-$2$ lower bound for forms
$b_0 \log(\sigma \alpha) + b_1 (i \pi)$ when $\alpha \in K^\times$ is not a root of unity, via
`PaperLib.NumberField.BakerThueMahler.laurent_one_log_and_pi_I`. -/
theorem matveevThree_one_log_and_pi_I {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) {α : K} (hα : α ≠ 0) (hNoRoot : ∀ m : ℤ, m ≠ 0 → α ^ m ≠ 1)
    {b₀ b₁ : ℤ} (hb₀ : b₀ ≠ 0)
    (hΛ : (b₀ : ℂ) * Complex.log (σ α) + (b₁ : ℂ) * (Real.pi * Complex.I) ≠ 0) :
    -(laurentConst (Module.finrank ℚ K)) * modifiedLogHeight σ α * modifiedLogHeight σ (-1) *
        (max (Real.log (laurentBPrime σ α (-1) b₀.natAbs b₁.natAbs)) laurentLogFloor) ^ 2 ≤
      Real.log ‖(b₀ : ℂ) * Complex.log (σ α) + (b₁ : ℂ) * (Real.pi * Complex.I)‖ := by
  have hb₀' : -b₀ ≠ 0 := neg_ne_zero.mpr hb₀
  have heq : (b₀ : ℂ) * Complex.log (σ α) + (b₁ : ℂ) * (Real.pi * Complex.I) =
      (b₁ : ℂ) * (Real.pi * Complex.I) - ((-b₀ : ℤ) : ℂ) * Complex.log (σ α) := by
    push_cast; ring
  have hΛ' : (b₁ : ℂ) * (Real.pi * Complex.I) - ((-b₀ : ℤ) : ℂ) * Complex.log (σ α) ≠ 0 := by
    rwa [← heq]
  have h := laurent_one_log_and_pi_I σ hα hNoRoot hb₀' hΛ'
  have hnat : (-b₀).natAbs = b₀.natAbs := Int.natAbs_neg b₀
  rw [hnat] at h
  rwa [heq]

/-- Specialization of `matveevThree_one_log_and_pi_I` to forms
$b_0 \log(\sigma \alpha) + k (2\pi i)$, governing unit-circle and exponential-difference bounds. -/
theorem matveevThree_one_log_and_two_pi_I {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) {α : K} (hα : α ≠ 0) (hNoRoot : ∀ m : ℤ, m ≠ 0 → α ^ m ≠ 1)
    {b₀ k : ℤ} (hb₀ : b₀ ≠ 0)
    (hΛ : (b₀ : ℂ) * Complex.log (σ α) + (k : ℂ) * (2 * Real.pi * Complex.I) ≠ 0) :
    -(laurentConst (Module.finrank ℚ K)) * modifiedLogHeight σ α * modifiedLogHeight σ (-1) *
        (max (Real.log (laurentBPrime σ α (-1) b₀.natAbs (2 * k).natAbs)) laurentLogFloor) ^ 2 ≤
      Real.log ‖(b₀ : ℂ) * Complex.log (σ α) + (k : ℂ) * (2 * Real.pi * Complex.I)‖ := by
  have heq : (b₀ : ℂ) * Complex.log (σ α) + (k : ℂ) * (2 * Real.pi * Complex.I) =
      (b₀ : ℂ) * Complex.log (σ α) + ((2 * k : ℤ) : ℂ) * (Real.pi * Complex.I) := by
    push_cast; ring
  rw [heq] at hΛ ⊢
  exact matveevThree_one_log_and_pi_I σ hα hNoRoot hb₀ hΛ

/-- Three-term complex rank-$2$ packaging of `matveevThree_one_log_and_pi_I` for
$\ell = (\log(\sigma \alpha), i\pi, \ell_2)$ and $b = (b_0, b_1, 0)$. -/
theorem matveevThree_one_log_and_pi_I_three {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) {α : K} (hα : α ≠ 0) (hNoRoot : ∀ m : ℤ, m ≠ 0 → α ^ m ≠ 1)
    (ℓ₂ : ℂ) {b₀ b₁ : ℤ} (hb₀ : b₀ ≠ 0)
    (hΛ : (b₀ : ℂ) * Complex.log (σ α) + (b₁ : ℂ) * (Real.pi * Complex.I) ≠ 0) :
    -(laurentConst (Module.finrank ℚ K)) * modifiedLogHeight σ α * modifiedLogHeight σ (-1) *
        (max (Real.log (laurentBPrime σ α (-1) b₀.natAbs b₁.natAbs)) laurentLogFloor) ^ 2 ≤
      Real.log ‖∑ j : Fin 3,
        (![b₀, b₁, 0] j : ℂ) * (![Complex.log (σ α), Real.pi * Complex.I, ℓ₂] j)‖ := by
  have hsum :
      ∑ j : Fin 3,
          (![b₀, b₁, 0] j : ℂ) * (![Complex.log (σ α), Real.pi * Complex.I, ℓ₂] j) =
        (b₀ : ℂ) * Complex.log (σ α) + (b₁ : ℂ) * (Real.pi * Complex.I) := by
    simp [Fin.sum_univ_three]
  rw [hsum]
  exact matveevThree_one_log_and_pi_I σ hα hNoRoot hb₀ hΛ

/-- Unconditional exponential-elimination corollary (Laurent–Mignotte–Nesterenko form) when one
exponent vanishes (`b j₀ = 0`) and $| \sum_r b_r \log \gamma_r | \le C \rho^{-x}$. -/
theorem matveevThree_exp_elim_of_rank_two_lmn
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    {γ : Fin 3 → E} {b : Fin 3 → ℤ} {A : Fin 3 → ℝ} {C ρ x : ℝ}
    (hγ_pos : ∀ r : Fin 3, 0 < (γ r : ℝ))
    (j₀ i j : Fin 3) (hi : i ≠ j₀) (hj : j ≠ j₀) (hij : i ≠ j)
    (hb_zero : b j₀ = 0) (hb_i : b i ≠ 0) (hb_j : b j ≠ 0)
    (hindep : ∀ k₁ k₂ : ℤ, (γ i : ℝ) ^ k₁ * (γ j : ℝ) ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    (hA : ∀ r : Fin 3,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ r : ℝ))
        (max |Real.log (γ r : ℝ)| 0.16) ≤ A r)
    (hC : 0 < C) (hρ : 0 < ρ)
    (hub : |∑ r : Fin 3, (b r : ℝ) * Real.log (γ r : ℝ)| ≤ C * ρ ^ (-x)) :
    let D : ℕ := Module.finrank ℚ E;
    let B₁ : ℝ := Real.exp (max 1 (A i) / (D : ℝ));
    let B₂ : ℝ := Real.exp (max 1 (A j) / (D : ℝ));
    x * Real.log ρ - Real.log C <
      24.34 * (D : ℝ) ^ 4 *
        (max (Real.log (|(b i : ℝ)| / ((D : ℝ) * Real.log B₂) +
            |(b j : ℝ)| / ((D : ℝ) * Real.log B₁)) + 0.14)
          (max (21 / (D : ℝ)) (1 / 2))) ^ 2 *
        Real.log B₁ * Real.log B₂ := by
  intro D B₁ B₂
  have hΛ : ∑ r : Fin 3, (b r : ℝ) * Real.log (γ r : ℝ) ≠ 0 :=
    sum_fin3_log_ne_zero_of_indep hγ_pos hi hj hij hb_zero hb_i hindep
  have hlb := matveevThree_rank_two_real_of_zero_lmn E γ b A hγ_pos j₀ i j hi hj hij
    hb_zero hb_i hb_j hindep hA
  have hlog_ub :
      Real.log |∑ r : Fin 3, (b r : ℝ) * Real.log (γ r : ℝ)| ≤ Real.log C - x * Real.log ρ := by
    calc
      Real.log |∑ r : Fin 3, (b r : ℝ) * Real.log (γ r : ℝ)|
          ≤ Real.log (C * ρ ^ (-x)) := Real.log_le_log (abs_pos.mpr hΛ) hub
      _ = Real.log C + Real.log (ρ ^ (-x)) :=
          Real.log_mul hC.ne' (Real.rpow_pos_of_pos hρ (-x)).ne'
      _ = Real.log C - x * Real.log ρ := by rw [Real.log_rpow hρ]; ring
  dsimp only at hlb
  linarith

/-- Unconditional (under standard Lean axioms) exponential-elimination corollary in Matveev
three-logarithm form when one exponent vanishes (`b j₀ = 0`) and $1 \le B \le \exp(10^6)$. -/
theorem matveevThree_exp_elim_of_rank_two
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    {γ : Fin 3 → E} {b : Fin 3 → ℤ} {A : Fin 3 → ℝ} {B C ρ x : ℝ}
    (hγ_pos : ∀ r : Fin 3, 0 < (γ r : ℝ))
    (j₀ i j : Fin 3) (hi : i ≠ j₀) (hj : j ≠ j₀) (hij : i ≠ j)
    (hb_zero : b j₀ = 0) (hb_i : b i ≠ 0) (hb_j : b j ≠ 0)
    (hindep : ∀ k₁ k₂ : ℤ, (γ i : ℝ) ^ k₁ * (γ j : ℝ) ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    (hA : ∀ r : Fin 3,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ r : ℝ))
        (max |Real.log (γ r : ℝ)| 0.16) ≤ A r)
    (hB1 : 1 ≤ B)
    (hB : ∀ r : Fin 3, |(b r : ℝ)| * A r / A 0 ≤ B)
    (hB_ub : B ≤ Real.exp (10 ^ 6))
    (hC : 0 < C) (hρ : 0 < ρ)
    (hub : |∑ r : Fin 3, (b r : ℝ) * Real.log (γ r : ℝ)| ≤ C * ρ ^ (-x)) :
    x * Real.log ρ - Real.log C < matveevThreeLowerBoundRHS (Module.finrank ℚ E) 1 A B := by
  have hD : 1 ≤ Module.finrank ℚ E := Module.finrank_pos
  have hA16 : ∀ r : Fin 3, 0.16 ≤ A r := fun r ↦
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hA r)
  have hlmn := matveevThree_exp_elim_of_rank_two_lmn E hγ_pos j₀ i j hi hj hij
    hb_zero hb_i hb_j hindep hA hC hρ hub
  have hcmp := lmn_lower_bound_lt_matveevThreeLowerBoundRHS hD hij (b := b) hA16 hB1 hB hB_ub
  dsimp only at hlmn hcmp
  linarith

end RankTwoBounds

/-! ### Non-Degenerate Witnesses -/

section NonDegenerateWitnesses

private lemma height_rat_natCast_le {n : ℕ} :
    NumberField.absLogHeight₁ (n : ℝ) ≤ Real.log (n : ℝ) := by
  have hmap := NumberField.absLogHeight₁_map (Rat.castHom ℝ) ((n : ℤ) : ℚ)
  have hq : NumberField.absLogHeight₁ ((n : ℤ) : ℚ) = Real.log (n : ℝ) := by
    rw [absLogHeight₁_intCast (n : ℤ)]; simp
  simp only [Rat.coe_castHom, Int.cast_natCast] at hmap
  exact (hmap.trans hq).le

private lemma witness_two_three_five_hA (r : Fin 3) :
    max ((Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ) : ℝ) *
        NumberField.absLogHeight₁ ((![2, 3, 5] : Fin 3 → (⊥ : IntermediateField ℚ ℝ)) r : ℝ))
      (max |Real.log ((![2, 3, 5] : Fin 3 → (⊥ : IntermediateField ℚ ℝ)) r : ℝ)| 0.16) ≤
      (![2, 2, 2] r) := by
  have hfin : (Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ) : ℝ) = 1 := by
    simp [IntermediateField.finrank_bot]
  have hcoe : ∀ k : Fin 3,
      ((![2, 3, 5] : Fin 3 → (⊥ : IntermediateField ℚ ℝ)) k : ℝ) = ![(2 : ℝ), 3, 5] k :=
    fun k ↦ by fin_cases k <;> rfl
  have h5_lt : Real.log 5 < 2 := by
    have he : (2.7 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
    have hsq : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hsq
    exact (Real.log_lt_log (by norm_num) (by norm_num at hsq ⊢; linarith)).trans_eq (Real.log_exp 2)
  rw [hfin, one_mul, hcoe r]
  fin_cases r <;> dsimp
  · have hpos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hht : NumberField.absLogHeight₁ (2 : ℝ) ≤ Real.log 2 := by
      simpa using height_rat_natCast_le (n := 2)
    exact max_le (by linarith [Real.log_two_lt_d9])
      (max_le (by rw [abs_of_nonneg hpos]; linarith [Real.log_two_lt_d9]) (by norm_num))
  · have hpos : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hht : NumberField.absLogHeight₁ (3 : ℝ) ≤ Real.log 3 := by
      simpa using height_rat_natCast_le (n := 3)
    exact max_le (by linarith [Real.log_three_lt_d9])
      (max_le (by rw [abs_of_nonneg hpos]; linarith [Real.log_three_lt_d9]) (by norm_num))
  · have hpos : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    have hht : NumberField.absLogHeight₁ (5 : ℝ) ≤ Real.log 5 := by
      simpa using height_rat_natCast_le (n := 5)
    exact max_le (hht.trans h5_lt.le)
      (max_le (by rw [abs_of_nonneg hpos]; linarith) (by norm_num))

private lemma witness_two_three_five_pos (r : Fin 3) :
    0 < ((![2, 3, 5] : Fin 3 → (⊥ : IntermediateField ℚ ℝ)) r : ℝ) := by
  have hcoe : ((![2, 3, 5] : Fin 3 → (⊥ : IntermediateField ℚ ℝ)) r : ℝ) =
      ![(2 : ℝ), 3, 5] r := by fin_cases r <;> rfl
  rw [hcoe]; fin_cases r <;> norm_num

example :
    SatisfiesRealMatveevThreeBound (Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ))
      ![(2 : ℝ), 3, 5] ![3, 0, 0] ![2, 2, 2] 3 := by
  let γ : Fin 3 → (⊥ : IntermediateField ℚ ℝ) := ![2, 3, 5]
  have hγ_coe : (fun j ↦ (γ j : ℝ)) = ![(2 : ℝ), 3, 5] := by ext j; fin_cases j <;> rfl
  rw [← hγ_coe]
  exact matveevThree_rank_one_real_fst (⊥ : IntermediateField ℚ ℝ) γ ![3, 0, 0]
    ![2, 2, 2] 3 witness_two_three_five_pos (by change (2 : ℝ) ≠ 1; norm_num) (by norm_num) rfl rfl
    witness_two_three_five_hA (fun r ↦ by fin_cases r <;> norm_num)

example :
    SatisfiesRealMatveevThreeBound (Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ))
      ![(2 : ℝ), 3, 5] ![1, -1, 0] ![2, 2, 2] 1 := by
  let γ : Fin 3 → (⊥ : IntermediateField ℚ ℝ) := ![2, 3, 5]
  have hγ_coe : (fun j ↦ (γ j : ℝ)) = ![(2 : ℝ), 3, 5] := by ext j; fin_cases j <;> rfl
  have hindep : ∀ k₁ k₂ : ℤ, (γ 0 : ℝ) ^ k₁ * (γ 1 : ℝ) ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0 := by
    intro k₁ k₂ hmul
    apply two_three_mul_independent k₁ k₂
    have hq : (((2 : ℚ) ^ k₁ * (3 : ℚ) ^ k₂ : ℚ) : ℝ) = 1 := by
      push_cast; exact hmul
    exact_mod_cast hq
  rw [← hγ_coe]
  exact matveevThree_rank_two_real_of_zero (⊥ : IntermediateField ℚ ℝ) γ ![1, -1, 0]
    ![2, 2, 2] 1 witness_two_three_five_pos 2 0 1 (by decide) (by decide) (by decide) rfl
    (by norm_num) (by norm_num) hindep witness_two_three_five_hA le_rfl
    (fun r ↦ by fin_cases r <;> norm_num) (Real.one_le_exp (by positivity))

example :
    -(laurentConst (Module.finrank ℚ ℚ)) * modifiedLogHeight (Rat.castHom ℂ) (2 : ℚ) *
        modifiedLogHeight (Rat.castHom ℂ) (-1 : ℚ) *
        (max (Real.log (laurentBPrime (Rat.castHom ℂ) (2 : ℚ) (-1 : ℚ) 1 1))
          laurentLogFloor) ^ 2 ≤
      Real.log ‖(1 : ℂ) * Complex.log ((Rat.castHom ℂ) (2 : ℚ)) +
        (1 : ℂ) * (Real.pi * Complex.I)‖ := by
  simpa using matveevThree_one_log_and_pi_I (Rat.castHom ℂ) (α := (2 : ℚ)) (by norm_num)
    (fun m hm heq ↦ hm (two_three_mul_independent m 0 (by simpa using heq)).1)
    (b₀ := 1) (b₁ := 1) (by norm_num) (by
      intro h0
      have hre := congrArg Complex.re h0
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      simp only [Int.cast_one, one_mul, Complex.add_re, Rat.coe_castHom, Rat.cast_ofNat,
        Complex.log_re, Complex.norm_ofNat, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Complex.zero_re]
        at hre
      linarith)

end NonDegenerateWitnesses

end PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore
