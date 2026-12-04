/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.FiniteSimpleGroup.AschbacherSpaces
public import PaperLib.GroupTheory.FiniteSimpleGroup.OrthogonalSubspaces
public import PaperLib.GroupTheory.FiniteSimpleGroup.OrthogonalUnionBound
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic

import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.CharTwoPlanes
import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.QuadraticSign
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic

/-!
# Orthogonal Direct-Sum Proportions and $\mathbb{F}_2$ Problem

This module proves the rational proportion bound for complementary nondegenerate even-dimensional
orthogonal subspaces in finite-dimensional polar-nondegenerate quadratic spaces $(V, Q)$ over
finite fields $K$ (`3 ≤ |K|`), under standard Lean axioms, building on `OrthogonalSubspaces` and
`OrthogonalUnionBound`.

## Main definitions

* `QuadraticForm.ClassicalDirectSumFieldTwoConjecture`: Open Problem 1 over fields of cardinality
  `2` (existence of a uniform constant `c < 2` with direct-sum proportion `≥ 1 - c / |K|`).

## Main results

* `QuadraticForm.orthogonalDirectSumTerm_sum_le`: rational upper bound
  $T_1 + T_2 \le \frac{43}{16 q}$ for real $q \ge 3$, even $e, e' \ge 2$, and nonzero signs
  $\epsilon, \sigma, \sigma'$.
* `QuadraticForm.orthogonal_complement_proportion_ge`: fixed-subspace complement proportion lower
  bound `1 - 43 / (16 * |K|)`.
* `QuadraticForm.orthogonal_directSum_proportion_ge`: pair proportion lower bound (`[Forms Theorem
  1.1(c)]` / `T:O`) `1 - 43 / (16 * |K|)`.
* `QuadraticForm.hyperbolicQuadraticForm_four_zmod3_directSum_proportion_ge` and
  `QuadraticForm.exists_uncorrelated_orthogonalSign_complements_zmod3`: concrete `ZMod 3` witnesses
  on `Aschbacher.hyperbolicQuadraticForm 4 (ZMod 3)`.
* `QuadraticForm.classicalDirectSumFieldTwoConjecture_universe_lift`: universe-polymorphic lift of
  `ClassicalDirectSumFieldTwoConjecture` from `Type` to arbitrary universes `Type u`, `Type v`.

## References

* S. P. Glasby, Alice C. Niemeyer, and Cheryl E. Praeger, *Random generation of direct sums of
  finite non-degenerate subspaces*, Linear Algebra Appl. **649** (2022), 203–233,
  `doi:10.1016/j.laa.2022.05.016` (`arXiv:2111.02198`).
-/

public section

namespace QuadraticForm

open TauCeti
open LinearMap (BilinForm)

/-! ### 1. Rational proportion bound (`[Forms Theorem 1.1(c)]`) and `ZMod 3` witnesses -/

section ProportionBounds

private lemma sign_intVal_cases (s : Aschbacher.OrthogonalSign) (hs : s ≠ .zero) :
    (s.intVal : ℝ) = 1 ∨ (s.intVal : ℝ) = -1 := by
  cases s with
  | zero => exact absurd rfl hs
  | plus => exact .inl (by simp)
  | minus => exact .inr (by simp)

private lemma nonsing_comm (q : ℝ) (e e' : ℕ) (ε σ σ' : Aschbacher.OrthogonalSign) :
    orthogonalDirectSumNonsingTerm q e e' ε σ σ' =
      orthogonalDirectSumNonsingTerm q e' e ε σ' σ := by
  simp only [orthogonalDirectSumNonsingTerm_def, add_comm e e', mul_comm (q ^ (e / 2) - _)]

private lemma iso_comm (q : ℝ) (e e' : ℕ) (ε σ σ' : Aschbacher.OrthogonalSign) :
    orthogonalDirectSumIsoTerm q e e' ε σ σ' =
      orthogonalDirectSumIsoTerm q e' e ε σ' σ := by
  simp only [orthogonalDirectSumIsoTerm_def, add_comm e e',
    mul_comm ((q ^ (e / 2) - _) * (q ^ (e / 2 - 1) + _))]

private lemma sub_sign_le {q : ℝ} (hq : 3 ≤ q) (k : ℕ)
    {s : Aschbacher.OrthogonalSign} (hs : s ≠ .zero) :
    (q ^ k - (s.intVal : ℝ)) / q ^ k ≤ 1 + q⁻¹ ^ k := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hs1 : -1 ≤ (s.intVal : ℝ) := by
    rcases sign_intVal_cases s hs with h | h <;> linarith
  rw [div_le_iff₀ (pow_pos hq0 k), one_add_mul, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero k hq0.ne')]
  linarith

private lemma sub_sign_ge {q : ℝ} (hq : 3 ≤ q) (k : ℕ)
    {s : Aschbacher.OrthogonalSign} (hs : s ≠ .zero) :
    1 - q⁻¹ ^ k ≤ (q ^ k - (s.intVal : ℝ)) / q ^ k := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hs1 : (s.intVal : ℝ) ≤ 1 := by
    rcases sign_intVal_cases s hs with h | h <;> linarith
  rw [le_div_iff₀ (pow_pos hq0 k), sub_mul, one_mul, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero k hq0.ne')]
  linarith

private lemma add_sign_ge {q : ℝ} (hq : 3 ≤ q) (k : ℕ)
    {s : Aschbacher.OrthogonalSign} (hs : s ≠ .zero) :
    1 - q⁻¹ ^ k ≤ (q ^ k + (s.intVal : ℝ)) / q ^ k := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hs1 : -1 ≤ (s.intVal : ℝ) := by
    rcases sign_intVal_cases s hs with h | h <;> linarith
  rw [le_div_iff₀ (pow_pos hq0 k), sub_mul, one_mul, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero k hq0.ne')]
  linarith

private lemma add_sign_le {q : ℝ} (hq : 3 ≤ q) (k : ℕ)
    {s : Aschbacher.OrthogonalSign} (hs : s ≠ .zero) :
    (q ^ k + (s.intVal : ℝ)) / q ^ k ≤ 1 + q⁻¹ ^ k := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hs1 : (s.intVal : ℝ) ≤ 1 := by
    rcases sign_intVal_cases s hs with h | h <;> linarith
  rw [div_le_iff₀ (pow_pos hq0 k), one_add_mul, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero k hq0.ne')]
  linarith

private lemma inv_pow_le_three_inv_pow {q : ℝ} (hq : 3 ≤ q) {k m : ℕ} (hm : m ≤ k) :
    q⁻¹ ^ k ≤ (3 : ℝ)⁻¹ ^ m := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hqinv_le : q⁻¹ ≤ 3⁻¹ := (inv_le_inv₀ hq0 (by norm_num)).mpr hq
  have hp : q⁻¹ ^ k ≤ q⁻¹ ^ m :=
    pow_le_pow_of_le_one (by positivity) ((inv_le_one₀ hq0).mpr (by linarith)) hm
  exact hp.trans (pow_le_pow_left₀ (by positivity) hqinv_le m)

private lemma div_sub_sign_le_of_le {q : ℝ} (hq : 3 ≤ q) {k m : ℕ} (hm : m ≤ k)
    {s : Aschbacher.OrthogonalSign} (hs : s ≠ .zero) :
    (q ^ k - (s.intVal : ℝ)) / q ^ k ≤ 1 + (3 : ℝ)⁻¹ ^ m :=
  (sub_sign_le hq k hs).trans (add_le_add_right (inv_pow_le_three_inv_pow hq hm) 1)

private lemma div_sub_sign_ge_of_le {q : ℝ} (hq : 3 ≤ q) {k m : ℕ} (hm : m ≤ k)
    {s : Aschbacher.OrthogonalSign} (hs : s ≠ .zero) :
    1 - (3 : ℝ)⁻¹ ^ m ≤ (q ^ k - (s.intVal : ℝ)) / q ^ k :=
  (sub_le_sub_left (inv_pow_le_three_inv_pow hq hm) 1).trans (sub_sign_ge hq k hs)

private lemma div_add_sign_ge_of_le {q : ℝ} (hq : 3 ≤ q) {k m : ℕ} (hm : m ≤ k)
    {s : Aschbacher.OrthogonalSign} (hs : s ≠ .zero) :
    1 - (3 : ℝ)⁻¹ ^ m ≤ (q ^ k + (s.intVal : ℝ)) / q ^ k :=
  (sub_le_sub_left (inv_pow_le_three_inv_pow hq hm) 1).trans (add_sign_ge hq k hs)

private lemma div_add_sign_le_of_le {q : ℝ} (hq : 3 ≤ q) {k m : ℕ} (hm : m ≤ k)
    {s : Aschbacher.OrthogonalSign} (hs : s ≠ .zero) :
    (q ^ k + (s.intVal : ℝ)) / q ^ k ≤ 1 + (3 : ℝ)⁻¹ ^ m :=
  (add_sign_le hq k hs).trans (add_le_add_right (inv_pow_le_three_inv_pow hq hm) 1)

private lemma sub_sign_nonneg {q : ℝ} (hq : 3 ≤ q) {k : ℕ} (hk : 1 ≤ k)
    {s : Aschbacher.OrthogonalSign} (hs : s ≠ .zero) :
    0 ≤ q ^ k - (s.intVal : ℝ) := by
  have hq1 : (3 : ℝ) ≤ q ^ k :=
    (by norm_num : (3 : ℝ) = 3 ^ 1).trans_le
      ((pow_le_pow_left₀ (by norm_num) hq 1).trans (pow_le_pow_right₀ (by linarith) hk))
  rcases sign_intVal_cases s hs with h | h <;> linarith

private lemma add_sign_nonneg {q : ℝ} (hq : 3 ≤ q) (k : ℕ)
    {s : Aschbacher.OrthogonalSign} (hs : s ≠ .zero) :
    0 ≤ q ^ k + (s.intVal : ℝ) := by
  have hq1 : (1 : ℝ) ≤ q ^ k := one_le_pow₀ (by linarith)
  rcases sign_intVal_cases s hs with h | h <;> linarith

private lemma pair_sign_nonneg {q : ℝ} (hq : 3 ≤ q) {k : ℕ} (hk : 1 ≤ k)
    {s : Aschbacher.OrthogonalSign} (hs : s ≠ .zero) :
    0 ≤ (q ^ k - (s.intVal : ℝ)) * (q ^ (k - 1) + (s.intVal : ℝ)) / q ^ (2 * k - 1) :=
  div_nonneg (mul_nonneg (sub_sign_nonneg hq hk hs) (add_sign_nonneg hq (k - 1) hs))
    (pow_nonneg (by linarith) _)

private lemma pair_sign_upper {q : ℝ} (hq : 3 ≤ q) {k : ℕ} (hk : 2 ≤ k)
    {s : Aschbacher.OrthogonalSign} (hs : s ≠ .zero) :
    (q ^ k - (s.intVal : ℝ)) * (q ^ (k - 1) + (s.intVal : ℝ)) / q ^ (2 * k - 1) ≤ 4 / 3 := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hpow : q ^ (2 * k - 1) = q ^ k * q ^ (k - 1) := by rw [← pow_add]; congr 1; omega
  rw [hpow, ← div_mul_div_comm]
  have h1_nn : 0 ≤ (q ^ k - (s.intVal : ℝ)) / q ^ k :=
    div_nonneg (sub_sign_nonneg hq (by omega) hs) (pow_pos hq0 k).le
  have h2_nn : 0 ≤ (q ^ (k - 1) + (s.intVal : ℝ)) / q ^ (k - 1) :=
    div_nonneg (add_sign_nonneg hq (k - 1) hs) (pow_pos hq0 _).le
  rcases sign_intVal_cases s hs with hs1 | hs1
  · have h1 : (q ^ k - (s.intVal : ℝ)) / q ^ k ≤ 1 := by
      rw [div_le_one (pow_pos hq0 k), hs1]; linarith
    have h2 : (q ^ (k - 1) + (s.intVal : ℝ)) / q ^ (k - 1) ≤ 4 / 3 := by
      have ha := div_add_sign_le_of_le hq (by omega : 1 ≤ k - 1) hs
      norm_num at ha; exact ha
    calc _ ≤ 1 * (4 / 3) := mul_le_mul h1 h2 h2_nn (by norm_num)
      _ = 4 / 3 := one_mul _
  · have h1 : (q ^ (k - 1) + (s.intVal : ℝ)) / q ^ (k - 1) ≤ 1 := by
      rw [div_le_one (pow_pos hq0 _), hs1]; linarith
    have h2 : (q ^ k - (s.intVal : ℝ)) / q ^ k ≤ 10 / 9 := by
      have ha := div_sub_sign_le_of_le hq hk hs
      norm_num at ha; exact ha
    calc _ ≤ (10 / 9) * 1 := mul_le_mul h2 h1 h2_nn (by norm_num)
      _ ≤ 4 / 3 := by norm_num

private lemma pair_sign_lower {q : ℝ} (hq : 3 ≤ q) {d : ℕ} (hd : 3 ≤ d)
    {ε : Aschbacher.OrthogonalSign} (hε : ε ≠ .zero) :
    (26 / 27) * (8 / 9) ≤
      (q ^ d - (ε.intVal : ℝ)) * (q ^ (d - 1) + (ε.intVal : ℝ)) / q ^ (2 * d - 1) := by
  have hpow : q ^ (2 * d - 1) = q ^ d * q ^ (d - 1) := by rw [← pow_add]; congr 1; omega
  rw [hpow, ← div_mul_div_comm]
  have h1 : 26 / 27 ≤ (q ^ d - (ε.intVal : ℝ)) / q ^ d := by
    have ha := div_sub_sign_ge_of_le hq hd hε
    norm_num at ha; exact ha
  have h2 : 8 / 9 ≤ (q ^ (d - 1) + (ε.intVal : ℝ)) / q ^ (d - 1) := by
    have ha := div_add_sign_ge_of_le hq (by omega : 2 ≤ d - 1) hε
    norm_num at ha; exact ha
  exact mul_le_mul h1 h2 (by norm_num) (by linarith)

private lemma term_sum_one_one {q : ℝ} (hq : 3 ≤ q) {ε σ σ' : Aschbacher.OrthogonalSign}
    (hε : ε ≠ .zero) (hσ : σ ≠ .zero) (hσ' : σ' ≠ .zero) :
    orthogonalDirectSumNonsingTerm q 2 2 ε σ σ' + orthogonalDirectSumIsoTerm q 2 2 ε σ σ' ≤
      43 / (16 * q) := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hq2m1 : 0 < q ^ 2 - 1 := by nlinarith
  have hd_ge : q ^ 2 - 1 ≤ q ^ 2 - (ε.intVal : ℝ) := by
    rcases sign_intVal_cases ε hε with h | h <;> linarith
  have he_ge : q - 1 ≤ q + (ε.intVal : ℝ) := by
    rcases sign_intVal_cases ε hε with h | h <;> linarith
  rcases sign_intVal_cases σ hσ with hσ_eq | hσ_eq <;>
    rcases sign_intVal_cases σ' hσ' with hσ'_eq | hσ'_eq
  · have hT1 : orthogonalDirectSumNonsingTerm q 2 2 ε σ σ' ≤ 1 / q := by
      rw [orthogonalDirectSumNonsingTerm_def,
        show (2 : ℕ) / 2 = 1 from rfl, show (2 + 2 : ℕ) / 2 = 2 from rfl, pow_one, hσ_eq, hσ'_eq]
      have h1 : (q - 1) ^ 2 / (q * (q ^ 2 - (ε.intVal : ℝ))) ≤ (q - 1) ^ 2 / (q * (q ^ 2 - 1)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hq0 hq2m1)
          (mul_le_mul_of_nonneg_left hd_ge hq0.le)
      have h2 : (q - 1) ^ 2 / (q * (q ^ 2 - 1)) ≤ 1 / q := by
        rw [div_le_div_iff₀ (mul_pos hq0 hq2m1) hq0]
        nlinarith
      simpa [sq] using h1.trans h2
    have hT2 : orthogonalDirectSumIsoTerm q 2 2 ε σ σ' ≤ 3 / (2 * q) := by
      rw [orthogonalDirectSumIsoTerm_def,
        show (2 : ℕ) / 2 = 1 from rfl, show (2 + 2 : ℕ) / 2 = 2 from rfl,
        Nat.sub_self, show 2 - 1 = 1 from rfl, pow_zero, pow_one, hσ_eq, hσ'_eq]
      have hden_le : (q - 1) * (q ^ 2 - 1) * (q - 1) ≤
          (q - 1) * (q ^ 2 - (ε.intVal : ℝ)) * (q + (ε.intVal : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hd_ge hqm1.le) he_ge hqm1.le
          (mul_nonneg hqm1.le (by linarith))
      have h1 : ((q - 1) * (1 + 1) * ((q - 1) * (1 + 1))) /
            ((q - 1) * (q ^ 2 - (ε.intVal : ℝ)) * (q + (ε.intVal : ℝ))) ≤
          ((q - 1) * (1 + 1) * ((q - 1) * (1 + 1))) / ((q - 1) * (q ^ 2 - 1) * (q - 1)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos (mul_pos hqm1 hq2m1) hqm1) hden_le
      have h2 : ((q - 1) * (1 + 1) * ((q - 1) * (1 + 1))) / ((q - 1) * (q ^ 2 - 1) * (q - 1)) ≤
          3 / (2 * q) := by
        rw [div_le_div_iff₀ (mul_pos (mul_pos hqm1 hq2m1) hqm1) (mul_pos (by norm_num) hq0)]
        have hpoly : 0 ≤ (q - 1) ^ 2 * (3 * q + 1) * (q - 3) := by
          have : 0 ≤ q - 3 := by linarith
          positivity
        nlinarith
      linarith
    calc orthogonalDirectSumNonsingTerm q 2 2 ε σ σ' + orthogonalDirectSumIsoTerm q 2 2 ε σ σ'
        ≤ 1 / q + 3 / (2 * q) := add_le_add hT1 hT2
      _ = (5 / 2) / q := by ring
      _ ≤ (43 / 16) / q := div_le_div_of_nonneg_right (by norm_num) hq0.le
      _ = 43 / (16 * q) := by ring
  all_goals
  · have hT2 : orthogonalDirectSumIsoTerm q 2 2 ε σ σ' = 0 := by
      simp [orthogonalDirectSumIsoTerm_def, hσ_eq, hσ'_eq]
    have hT1 : orthogonalDirectSumNonsingTerm q 2 2 ε σ σ' ≤ 2 / q := by
      rw [orthogonalDirectSumNonsingTerm_def,
        show (2 : ℕ) / 2 = 1 from rfl, show (2 + 2 : ℕ) / 2 = 2 from rfl, pow_one]
      have hnum : (q - (σ.intVal : ℝ)) * (q - (σ'.intVal : ℝ)) ≤ (q + 1) ^ 2 := by
        have h1 : q - (σ.intVal : ℝ) ≤ q + 1 := by linarith
        have h2 : q - (σ'.intVal : ℝ) ≤ q + 1 := by linarith
        nlinarith [show 0 ≤ q - (σ.intVal : ℝ) by linarith,
          show 0 ≤ q - (σ'.intVal : ℝ) by linarith]
      have h1 : (q - (σ.intVal : ℝ)) * (q - (σ'.intVal : ℝ)) / (q * (q ^ 2 - (ε.intVal : ℝ))) ≤
          (q + 1) ^ 2 / (q * (q ^ 2 - 1)) :=
        div_le_div₀ (by positivity) hnum (mul_pos hq0 hq2m1)
          (mul_le_mul_of_nonneg_left hd_ge hq0.le)
      have h2 : (q + 1) ^ 2 / (q * (q ^ 2 - 1)) ≤ 2 / q := by
        rw [div_le_div_iff₀ (mul_pos hq0 hq2m1) hq0]
        have hpoly : 0 ≤ (q + 1) * (q - 3) * q := by
          have : 0 ≤ q - 3 := by linarith
          positivity
        nlinarith
      linarith
    calc orthogonalDirectSumNonsingTerm q 2 2 ε σ σ' + orthogonalDirectSumIsoTerm q 2 2 ε σ σ'
        = orthogonalDirectSumNonsingTerm q 2 2 ε σ σ' := by rw [hT2, add_zero]
      _ ≤ 2 / q := hT1
      _ ≤ (43 / 16) / q := div_le_div_of_nonneg_right (by norm_num) hq0.le
      _ = 43 / (16 * q) := by ring

private lemma term_sum_one_ge_two {q : ℝ} (hq : 3 ≤ q) {b : ℕ} (hb : 2 ≤ b)
    {ε σ σ' : Aschbacher.OrthogonalSign} (hε : ε ≠ .zero) (hσ : σ ≠ .zero) (hσ' : σ' ≠ .zero) :
    orthogonalDirectSumNonsingTerm q 2 (2 * b) ε σ σ' +
        orthogonalDirectSumIsoTerm q 2 (2 * b) ε σ σ' ≤ 43 / (16 * q) := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have h1b_ge : (26 : ℝ) / 27 ≤ (q ^ (1 + b) - (ε.intVal : ℝ)) / q ^ (1 + b) := by
    have ha := div_sub_sign_ge_of_le hq (by omega : 3 ≤ 1 + b) hε
    norm_num at ha; exact ha
  have hb_le : (q ^ b - (σ'.intVal : ℝ)) / q ^ b ≤ 10 / 9 := by
    have ha := div_sub_sign_le_of_le hq hb hσ'
    norm_num at ha; exact ha
  have hb_nn : 0 ≤ (q ^ b - (σ'.intVal : ℝ)) / q ^ b :=
    div_nonneg (sub_sign_nonneg hq (by omega) hσ') (pow_pos hq0 b).le
  have hpow_1b : q ^ (1 + b) = q * q ^ b := by rw [add_comm, pow_succ']
  have hT1_rew : orthogonalDirectSumNonsingTerm q 2 (2 * b) ε σ σ' =
      ((q - (σ.intVal : ℝ)) / q) * ((q ^ b - (σ'.intVal : ℝ)) / q ^ b) /
        (q * ((q ^ (1 + b) - (ε.intVal : ℝ)) / q ^ (1 + b))) := by
    rw [orthogonalDirectSumNonsingTerm_def, show (2 : ℕ) / 2 = 1 from rfl,
      show 2 * b / 2 = b by omega, show (2 + 2 * b) / 2 = 1 + b by omega, pow_one, hpow_1b]
    field_simp [hq0.ne', pow_ne_zero b hq0.ne']
  rcases sign_intVal_cases σ hσ with hσ_eq | hσ_eq
  · have hT1_bd : orthogonalDirectSumNonsingTerm q 2 (2 * b) ε σ σ' ≤ 15 / (13 * q) := by
      rw [hT1_rew, hσ_eq]
      have hq1 : (q - 1) / q ≤ 1 := by rw [div_le_one hq0]; linarith
      have hnum : ((q - 1) / q) * ((q ^ b - (σ'.intVal : ℝ)) / q ^ b) ≤ 10 / 9 := by
        calc _ ≤ 1 * (10 / 9) := mul_le_mul hq1 hb_le hb_nn (by norm_num)
          _ = 10 / 9 := one_mul _
      have hden : q * (26 / 27) ≤ q * ((q ^ (1 + b) - (ε.intVal : ℝ)) / q ^ (1 + b)) :=
        mul_le_mul_of_nonneg_left h1b_ge hq0.le
      calc _ ≤ (10 / 9) / (q * (26 / 27)) :=
            div_le_div₀ (by norm_num) hnum (mul_pos hq0 (by norm_num)) hden
        _ = 15 / (13 * q) := by field_simp [hq0.ne']; norm_num
    have hT2_rew : orthogonalDirectSumIsoTerm q 2 (2 * b) ε σ σ' =
        2 * ((q ^ b - (σ'.intVal : ℝ)) * (q ^ (b - 1) + (σ'.intVal : ℝ)) / q ^ (2 * b - 1)) /
          (q ^ 2 * ((q ^ (1 + b) - (ε.intVal : ℝ)) * (q ^ b + (ε.intVal : ℝ)) /
            q ^ (2 * (1 + b) - 1))) := by
      have hpowA : q ^ (2 * (1 + b) - 1) = q ^ 2 * q ^ (2 * b - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [orthogonalDirectSumIsoTerm_def, show (2 : ℕ) / 2 = 1 from rfl,
        show 2 * b / 2 = b by omega, show (2 + 2 * b) / 2 = 1 + b by omega,
        Nat.sub_self, show 1 + b - 1 = b by omega, pow_zero, pow_one, hσ_eq, hpowA]
      field_simp [hq0.ne', hqm1.ne', pow_ne_zero (2 * b - 1) hq0.ne']
      ring
    have hT2_bd : orthogonalDirectSumIsoTerm q 2 (2 * b) ε σ σ' ≤ 27 / (26 * q) := by
      rw [hT2_rew]
      have hnum := pair_sign_upper hq hb hσ'
      have hden_p := pair_sign_lower hq (by omega : 3 ≤ 1 + b) hε
      simp only [Nat.add_sub_cancel_left] at hden_p
      have hden : q ^ 2 * ((26 / 27) * (8 / 9)) ≤ q ^ 2 *
          ((q ^ (1 + b) - (ε.intVal : ℝ)) * (q ^ b + (ε.intVal : ℝ)) / q ^ (2 * (1 + b) - 1)) :=
        mul_le_mul_of_nonneg_left hden_p (sq_nonneg q)
      have hbd1 : 2 * ((q ^ b - (σ'.intVal : ℝ)) * (q ^ (b - 1) + (σ'.intVal : ℝ)) /
            q ^ (2 * b - 1)) / (q ^ 2 * ((q ^ (1 + b) - (ε.intVal : ℝ)) *
            (q ^ b + (ε.intVal : ℝ)) / q ^ (2 * (1 + b) - 1))) ≤
          2 * (4 / 3) / (q ^ 2 * ((26 / 27) * (8 / 9))) :=
        div_le_div₀ (by norm_num) (by linarith) (mul_pos (pow_pos hq0 2) (by norm_num)) hden
      have hbd2 : 2 * (4 / 3) / (q ^ 2 * ((26 / 27) * (8 / 9))) ≤ 27 / (26 * q) := by
        rw [div_le_div_iff₀ (mul_pos (pow_pos hq0 2) (by norm_num)) (mul_pos (by norm_num) hq0)]
        nlinarith
      linarith
    have hsum : 15 / (13 * q) + 27 / (26 * q) ≤ 43 / (16 * q) := by
      rw [show 15 / (13 * q) + 27 / (26 * q) = (57 / 26) / q by ring,
        show (43 / (16 * q) : ℝ) = (43 / 16) / q by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hq0.le
    linarith
  · have hT2 : orthogonalDirectSumIsoTerm q 2 (2 * b) ε σ σ' = 0 := by
      simp [orthogonalDirectSumIsoTerm_def, hσ_eq]
    have hT1_bd : orthogonalDirectSumNonsingTerm q 2 (2 * b) ε σ σ' ≤ 20 / (13 * q) := by
      rw [hT1_rew, hσ_eq]
      have hq1 : (q - (-1 : ℝ)) / q ≤ 4 / 3 := by
        rw [div_le_iff₀ hq0]; linarith
      have hnum : ((q - (-1 : ℝ)) / q) * ((q ^ b - (σ'.intVal : ℝ)) / q ^ b) ≤ 40 / 27 := by
        calc _ ≤ (4 / 3) * (10 / 9) := mul_le_mul hq1 hb_le hb_nn (by norm_num)
          _ = 40 / 27 := by norm_num
      have hden : q * (26 / 27) ≤ q * ((q ^ (1 + b) - (ε.intVal : ℝ)) / q ^ (1 + b)) :=
        mul_le_mul_of_nonneg_left h1b_ge hq0.le
      calc _ ≤ (40 / 27) / (q * (26 / 27)) :=
            div_le_div₀ (by norm_num) hnum (mul_pos hq0 (by norm_num)) hden
        _ = 20 / (13 * q) := by field_simp [hq0.ne']; norm_num
    have hcmp : 20 / (13 * q) ≤ 43 / (16 * q) := by
      rw [div_le_div_iff₀ (mul_pos (by norm_num) hq0) (mul_pos (by norm_num) hq0)]
      linarith
    linarith

private lemma term_sum_ge_two_ge_two {q : ℝ} (hq : 3 ≤ q) {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {ε σ σ' : Aschbacher.OrthogonalSign} (hε : ε ≠ .zero) (hσ : σ ≠ .zero) (hσ' : σ' ≠ .zero) :
    orthogonalDirectSumNonsingTerm q (2 * a) (2 * b) ε σ σ' +
        orthogonalDirectSumIsoTerm q (2 * a) (2 * b) ε σ σ' ≤ 43 / (16 * q) := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have ha_le : (q ^ a - (σ.intVal : ℝ)) / q ^ a ≤ 10 / 9 := by
    have h1 := div_sub_sign_le_of_le hq ha hσ
    norm_num at h1; exact h1
  have hb_le : (q ^ b - (σ'.intVal : ℝ)) / q ^ b ≤ 10 / 9 := by
    have h1 := div_sub_sign_le_of_le hq hb hσ'
    norm_num at h1; exact h1
  have ha_nn : 0 ≤ (q ^ a - (σ.intVal : ℝ)) / q ^ a :=
    div_nonneg (sub_sign_nonneg hq (by omega) hσ) (pow_pos hq0 a).le
  have hb_nn : 0 ≤ (q ^ b - (σ'.intVal : ℝ)) / q ^ b :=
    div_nonneg (sub_sign_nonneg hq (by omega) hσ') (pow_pos hq0 b).le
  have hab_ge : (80 : ℝ) / 81 ≤ (q ^ (a + b) - (ε.intVal : ℝ)) / q ^ (a + b) := by
    have h1 := div_sub_sign_ge_of_le hq (by omega : 4 ≤ a + b) hε
    norm_num at h1; exact h1
  have hT1_rew : orthogonalDirectSumNonsingTerm q (2 * a) (2 * b) ε σ σ' =
      (((q ^ a - (σ.intVal : ℝ)) / q ^ a) * ((q ^ b - (σ'.intVal : ℝ)) / q ^ b)) /
        (q * ((q ^ (a + b) - (ε.intVal : ℝ)) / q ^ (a + b))) := by
    rw [orthogonalDirectSumNonsingTerm_def, show 2 * a / 2 = a by omega,
      show 2 * b / 2 = b by omega, show (2 * a + 2 * b) / 2 = a + b by omega, pow_add]
    field_simp [hq0.ne', pow_ne_zero a hq0.ne', pow_ne_zero b hq0.ne']
  have hT1_bd : orthogonalDirectSumNonsingTerm q (2 * a) (2 * b) ε σ σ' ≤ 5 / (4 * q) := by
    rw [hT1_rew]
    have hnum := mul_le_mul ha_le hb_le hb_nn (by norm_num)
    have hden : q * (80 / 81) ≤ q * ((q ^ (a + b) - (ε.intVal : ℝ)) / q ^ (a + b)) :=
      mul_le_mul_of_nonneg_left hab_ge hq0.le
    calc _ ≤ (10 / 9 * (10 / 9)) / (q * (80 / 81)) :=
          div_le_div₀ (by norm_num) hnum (mul_pos hq0 (by norm_num)) hden
      _ = 5 / (4 * q) := by field_simp [hq0.ne']; norm_num
  have hT2_rew : orthogonalDirectSumIsoTerm q (2 * a) (2 * b) ε σ σ' =
      (((q ^ a - (σ.intVal : ℝ)) * (q ^ (a - 1) + (σ.intVal : ℝ)) / q ^ (2 * a - 1)) *
        ((q ^ b - (σ'.intVal : ℝ)) * (q ^ (b - 1) + (σ'.intVal : ℝ)) / q ^ (2 * b - 1))) /
        (q * (q - 1) * ((q ^ (a + b) - (ε.intVal : ℝ)) * (q ^ (a + b - 1) + (ε.intVal : ℝ)) /
          q ^ (2 * (a + b) - 1))) := by
    have hpowA : q ^ (2 * (a + b) - 1) = q * (q ^ (2 * a - 1) * q ^ (2 * b - 1)) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    rw [orthogonalDirectSumIsoTerm_def, show 2 * a / 2 = a by omega,
      show 2 * b / 2 = b by omega, show (2 * a + 2 * b) / 2 = a + b by omega, hpowA]
    field_simp [hq0.ne', hqm1.ne', pow_ne_zero (2 * a - 1) hq0.ne',
      pow_ne_zero (2 * b - 1) hq0.ne']
  have hb_pair_nn := pair_sign_nonneg hq (by omega : 1 ≤ b) hσ'
  have hT2_bd : orthogonalDirectSumIsoTerm q (2 * a) (2 * b) ε σ σ' ≤ 27 / (26 * q) := by
    rw [hT2_rew]
    have hnum := mul_le_mul (pair_sign_upper hq ha hσ) (pair_sign_upper hq hb hσ')
      hb_pair_nn (by norm_num)
    have hden_p := pair_sign_lower hq (by omega : 3 ≤ a + b) hε
    have hq_23 : (2 / 3) * q ≤ q - 1 := by linarith
    have hden1 : q * ((2 / 3) * q) ≤ q * (q - 1) := mul_le_mul_of_nonneg_left hq_23 hq0.le
    have hden : q * ((2 / 3) * q) * ((26 / 27) * (8 / 9)) ≤ q * (q - 1) *
        ((q ^ (a + b) - (ε.intVal : ℝ)) * (q ^ (a + b - 1) + (ε.intVal : ℝ)) /
          q ^ (2 * (a + b) - 1)) :=
      mul_le_mul hden1 hden_p (by norm_num) (mul_nonneg hq0.le hqm1.le)
    have hbd1 : ((q ^ a - (σ.intVal : ℝ)) * (q ^ (a - 1) + (σ.intVal : ℝ)) / q ^ (2 * a - 1) *
        ((q ^ b - (σ'.intVal : ℝ)) * (q ^ (b - 1) + (σ'.intVal : ℝ)) / q ^ (2 * b - 1))) /
        (q * (q - 1) * ((q ^ (a + b) - (ε.intVal : ℝ)) * (q ^ (a + b - 1) + (ε.intVal : ℝ)) /
          q ^ (2 * (a + b) - 1))) ≤
        ((4 / 3) * (4 / 3)) / (q * ((2 / 3) * q) * ((26 / 27) * (8 / 9))) :=
      div_le_div₀ (by norm_num) hnum
        (mul_pos (mul_pos hq0 (by linarith)) (by norm_num)) hden
    have hbd2 : ((4 / 3) * (4 / 3)) / (q * ((2 / 3) * q) * ((26 / 27) * (8 / 9))) ≤
        27 / (26 * q) := by
      rw [div_le_div_iff₀ (mul_pos (mul_pos hq0 (by linarith)) (by norm_num))
        (mul_pos (by norm_num) hq0)]
      nlinarith
    linarith
  have hsum : 5 / (4 * q) + 27 / (26 * q) ≤ 43 / (16 * q) := by
    rw [show 5 / (4 * q) + 27 / (26 * q) = (119 / 52) / q by ring,
      show (43 / (16 * q) : ℝ) = (43 / 16) / q by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hq0.le
  linarith

/-- Rational upper bound `T₁ + T₂ ≤ 43 / (16 * q)` for all real `q ≥ 3`, even `e, e' ≥ 2`, and
nonzero signs `ε, σ, σ'`. -/
theorem orthogonalDirectSumTerm_sum_le {q : ℝ} (hq : 3 ≤ q) {e e' : ℕ}
    (he : Even e) (he' : Even e') (he2 : 2 ≤ e) (he'2 : 2 ≤ e')
    {ε σ σ' : Aschbacher.OrthogonalSign} (hε : ε ≠ .zero) (hσ : σ ≠ .zero) (hσ' : σ' ≠ .zero) :
    orthogonalDirectSumNonsingTerm q e e' ε σ σ' + orthogonalDirectSumIsoTerm q e e' ε σ σ' ≤
      43 / (16 * q) := by
  obtain ⟨a, ha⟩ := he
  obtain ⟨b, hb⟩ := he'
  have hea : e = 2 * a := by omega
  have heb : e' = 2 * b := by omega
  subst hea; subst heb
  rcases eq_or_lt_of_le (by omega : 1 ≤ a) with rfl | ha2
  · rcases eq_or_lt_of_le (by omega : 1 ≤ b) with rfl | hb2
    · exact term_sum_one_one hq hε hσ hσ'
    · exact term_sum_one_ge_two hq hb2 hε hσ hσ'
  · rcases eq_or_lt_of_le (by omega : 1 ≤ b) with rfl | hb2
    · rw [nonsing_comm, iso_comm]
      exact term_sum_one_ge_two hq ha2 hε hσ' hσ
    · exact term_sum_ge_two_ge_two hq ha2 hb2 hε hσ hσ'

private lemma polarBilin_nondegenerate_of_equiv {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁]
    [Module K V₁] [AddCommGroup V₂] [Module K V₂] {Q₁ : QuadraticForm K V₁}
    {Q₂ : QuadraticForm K V₂} (hQ₁ : Q₁.polarBilin.Nondegenerate)
    (e : Q₁.IsometryEquiv Q₂) : Q₂.polarBilin.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (QuadraticMap.isSymm_polarBilin Q₂).isRefl).mpr fun x hx ↦ ?_
  have hpol : ∀ u v : V₁, Q₂.polarBilin (e u) (e v) = Q₁.polarBilin u v := fun u v ↦ by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
      QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
      ← map_add e, e.map_app, e.map_app, e.map_app]
  have hx1 : e.symm x = 0 := hQ₁.1 (e.symm x) fun y ↦ by
    have h := hx (e y)
    rw [← e.apply_symm_apply x, hpol (e.symm x) y] at h
    exact h
  exact e.symm.injective (hx1.trans (map_zero e.symm).symm)

private lemma restrict_sup_nondegenerate_of_inf_eq_bot {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {U U' : Submodule K V} {e e' : ℕ}
    (hU : Module.finrank K U = e) (hU' : Module.finrank K U' = e')
    (hd : Module.finrank K V = e + e') (hinf : U ⊓ U' = ⊥) :
    (Q.restrict (U ⊔ U')).polarBilin.Nondegenerate := by
  have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq U U'
  rw [hU, hU', hinf, finrank_bot, add_zero, ← hd] at hsup_dim
  have htop : U ⊔ U' = ⊤ := Submodule.eq_top_of_finrank_eq hsup_dim
  rw [htop]
  let eT : Q.IsometryEquiv (Q.restrict (⊤ : Submodule K V)) :=
    ⟨Submodule.topEquiv.symm, fun _ ↦ rfl⟩
  exact polarBilin_nondegenerate_of_equiv hQ eT

/-- Fixed-subspace complement proportion lower bound: for `3 ≤ |K|`, `Q.polarBilin.Nondegenerate`,
even `e, e' ≥ 2` with `dim V = e + e'`, `σ, σ' ≠ .zero`, and any fixed
`U ∈ orthogonalNondegenerateSubspaces Q e σ`, the proportion of complements
`U' ∈ orthogonalNondegenerateSubspaces Q e' σ'` forming a nondegenerate direct sum `U ⊕ U'` is at
least `1 - 43 / (16 * |K|)`. -/
theorem orthogonal_complement_proportion_ge {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hcard : 3 ≤ Nat.card K) {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    {e e' : ℕ} (he : Even e) (he' : Even e') (he2 : 2 ≤ e) (he'2 : 2 ≤ e')
    (hd : Module.finrank K V = e + e') {σ σ' : Aschbacher.OrthogonalSign}
    (hσ : σ ≠ .zero) (hσ' : σ' ≠ .zero) {U : Submodule K V}
    (hU : U ∈ orthogonalNondegenerateSubspaces Q e σ) :
    1 - (43 : ℝ) / (16 * (Nat.card K : ℝ)) ≤
      (Nat.card {U' : orthogonalNondegenerateSubspaces Q e' σ' //
          U ⊓ U'.1 = ⊥ ∧ (Q.restrict (U ⊔ U'.1)).polarBilin.Nondegenerate} : ℝ) /
        (Nat.card (orthogonalNondegenerateSubspaces Q e' σ') : ℝ) := by
  have heqv : {U' : orthogonalNondegenerateSubspaces Q e' σ' // U ⊓ U'.1 = ⊥} ≃
      {U' : orthogonalNondegenerateSubspaces Q e' σ' //
        U ⊓ U'.1 = ⊥ ∧ (Q.restrict (U ⊔ U'.1)).polarBilin.Nondegenerate} :=
    Equiv.subtypeEquivRight fun U' ↦ ⟨fun hinf ↦ ⟨hinf, restrict_sup_nondegenerate_of_inf_eq_bot
      hQ (finrank_of_mem_orthogonalNondegenerateSubspaces hU)
      (finrank_of_mem_orthogonalNondegenerateSubspaces U'.2) hd hinf⟩, fun h ↦ h.1⟩
  rw [← Nat.card_congr heqv]
  have hbd := orthogonal_directSum_proportion_ge_bound hcard hQ he he' he2 he'2 hd hσ hσ' hU
  have hε : Q.orthogonalSign ≠ .zero := by
    rw [ne_eq, orthogonalSign_eq_zero_iff, hd]
    exact Nat.not_odd_iff_even.mpr (he.add he')
  have hq3 : (3 : ℝ) ≤ (Nat.card K : ℝ) := by exact_mod_cast hcard
  have hsum := orthogonalDirectSumTerm_sum_le hq3 he he' he2 he'2 hε hσ hσ'
  linarith

/-- **`[Forms Theorem 1.1(c)]` (`T:O`)**: in a finite-dimensional polar-nondegenerate quadratic
space `(V, Q)` of dimension `e + e'` over a finite field `K` with `3 ≤ |K|` (`e, e' ≥ 2` even,
`σ, σ' ≠ .zero`), the proportion of pairs `(U, U') ∈ O_{e,σ}(V, Q) × O_{e',σ'}(V, Q)` forming a
nondegenerate direct sum `V = U ⊕ U'` is at least `1 - 43 / (16 * |K|)`. -/
theorem orthogonal_directSum_proportion_ge {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hcard : 3 ≤ Nat.card K) {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    {e e' : ℕ} (he : Even e) (he' : Even e') (he2 : 2 ≤ e) (he'2 : 2 ≤ e')
    (hd : Module.finrank K V = e + e') {σ σ' : Aschbacher.OrthogonalSign}
    (hσ : σ ≠ .zero) (hσ' : σ' ≠ .zero) :
    1 - (43 : ℝ) / (16 * (Nat.card K : ℝ)) ≤
      (Nat.card {p : orthogonalNondegenerateSubspaces Q e σ ×
            orthogonalNondegenerateSubspaces Q e' σ' //
          p.1.1 ⊓ p.2.1 = ⊥ ∧ (Q.restrict (p.1.1 ⊔ p.2.1)).polarBilin.Nondegenerate} : ℝ) /
        ((Nat.card (orthogonalNondegenerateSubspaces Q e σ) : ℝ) *
          (Nat.card (orthogonalNondegenerateSubspaces Q e' σ') : ℝ)) := by
  classical
  -- Step 1: Pick a base subspace `U₀ ∈ O_{e,σ}(V, Q)` and transport good complements via `O(Q)`.
  have : Finite V := Module.finite_of_finite K
  let _ := Fintype.ofFinite V
  obtain ⟨U₀_sub, hU₀⟩ := exists_mem_orthogonalNondegenerateSubspaces hQ he (by omega) hσ
    (fun _ ↦ by omega) (fun _ ↦ by omega)
  let U₀ : orthogonalNondegenerateSubspaces Q e σ := ⟨U₀_sub, hU₀⟩
  let Good (U : orthogonalNondegenerateSubspaces Q e σ) : Type _ :=
    {U' : orthogonalNondegenerateSubspaces Q e' σ' //
      U.1 ⊓ U'.1 = ⊥ ∧ (Q.restrict (U.1 ⊔ U'.1)).polarBilin.Nondegenerate}
  have hEquivGood (U : orthogonalNondegenerateSubspaces Q e σ) : Nonempty (Good U₀ ≃ Good U) := by
    obtain ⟨g, hg, hmap⟩ := exists_orthogonalSubgroup_map_eq hQ he U₀.2 U.2
    have hginv : g⁻¹ ∈ Aschbacher.orthogonalSubgroup Q :=
      (Aschbacher.orthogonalSubgroup Q).inv_mem hg
    have hmap_inv : U.1.map g⁻¹.toLinearMap = U₀.1 := by
      have h := congrArg (Submodule.map g⁻¹.toLinearMap) hmap
      rw [← Submodule.map_comp] at h
      have hid : g⁻¹.toLinearMap.comp g.toLinearMap = LinearMap.id := by ext z; simp
      rw [hid, Submodule.map_id] at h
      exact h.symm
    refine ⟨{
      toFun := fun U' ↦
        ⟨⟨U'.1.1.map g.toLinearMap,
          map_mem_orthogonalNondegenerateSubspaces_of_mem_orthogonalSubgroup hg U'.1.2⟩,
          by rw [← hmap, ← Submodule.map_inf _ g.injective, U'.2.1, Submodule.map_bot],
          by
            rw [← hmap, ← Submodule.map_sup]
            let eG : (Q.restrict (U₀.1 ⊔ U'.1.1)).IsometryEquiv
                (Q.restrict ((U₀.1 ⊔ U'.1.1).map g.toLinearMap)) :=
              ⟨g.submoduleMap (U₀.1 ⊔ U'.1.1), fun x ↦
                (Aschbacher.mem_orthogonalSubgroup_iff Q).mp hg x.1⟩
            exact polarBilin_nondegenerate_of_equiv U'.2.2 eG⟩
      invFun := fun U' ↦
        ⟨⟨U'.1.1.map g⁻¹.toLinearMap,
          map_mem_orthogonalNondegenerateSubspaces_of_mem_orthogonalSubgroup hginv U'.1.2⟩,
          by rw [← hmap_inv, ← Submodule.map_inf _ g⁻¹.injective, U'.2.1, Submodule.map_bot],
          by
            rw [← hmap_inv, ← Submodule.map_sup]
            let eG : (Q.restrict (U.1 ⊔ U'.1.1)).IsometryEquiv
                (Q.restrict ((U.1 ⊔ U'.1.1).map g⁻¹.toLinearMap)) :=
              ⟨g⁻¹.submoduleMap (U.1 ⊔ U'.1.1), fun x ↦
                (Aschbacher.mem_orthogonalSubgroup_iff Q).mp hginv x.1⟩
            exact polarBilin_nondegenerate_of_equiv U'.2.2 eG⟩
      left_inv := fun U' ↦ Subtype.ext (Subtype.ext (by
        change (U'.1.1.map g.toLinearMap).map g⁻¹.toLinearMap = U'.1.1
        rw [← Submodule.map_comp]
        ext z
        change (∃ w ∈ U'.1.1, g⁻¹ (g w) = z) ↔ z ∈ U'.1.1
        simp only [show ∀ w, g⁻¹ (g w) = w from fun w ↦ g.symm_apply_apply w, exists_eq_right]))
      right_inv := fun U' ↦ Subtype.ext (Subtype.ext (by
        change (U'.1.1.map g⁻¹.toLinearMap).map g.toLinearMap = U'.1.1
        rw [← Submodule.map_comp]
        ext z
        change (∃ w ∈ U'.1.1, g (g⁻¹ w) = z) ↔ z ∈ U'.1.1
        simp only [show ∀ w, g (g⁻¹ w) = w from fun w ↦ g.apply_symm_apply w, exists_eq_right])) }⟩
  -- Step 2: Factor the pair count as `|O_{e,σ}(V, Q)| * |Good U₀|` over the sigma fiber.
  let _ := Fintype.ofFinite (orthogonalNondegenerateSubspaces Q e σ)
  let eFib :
      {p : orthogonalNondegenerateSubspaces Q e σ × orthogonalNondegenerateSubspaces Q e' σ' //
          p.1.1 ⊓ p.2.1 = ⊥ ∧ (Q.restrict (p.1.1 ⊔ p.2.1)).polarBilin.Nondegenerate} ≃
        Σ U : orthogonalNondegenerateSubspaces Q e σ, Good U :=
    ⟨fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩, fun ⟨U, U'⟩ ↦ ⟨(U, U'.1), U'.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hCardPair :
      Nat.card {p : orthogonalNondegenerateSubspaces Q e σ ×
            orthogonalNondegenerateSubspaces Q e' σ' //
          p.1.1 ⊓ p.2.1 = ⊥ ∧ (Q.restrict (p.1.1 ⊔ p.2.1)).polarBilin.Nondegenerate} =
        Nat.card (orthogonalNondegenerateSubspaces Q e σ) * Nat.card (Good U₀) := by
    rw [Nat.card_congr eFib, Nat.card_sigma]
    have hconst (U : orthogonalNondegenerateSubspaces Q e σ) :
        Nat.card (Good U) = Nat.card (Good U₀) := by
      obtain ⟨φ⟩ := hEquivGood U
      exact (Nat.card_congr φ).symm
    simp only [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card]
  -- Step 3: Cancel `|O_{e,σ}(V, Q)|` and apply the fixed-subspace bound at `U₀`.
  have hSe_pos : (0 : ℝ) < (Nat.card (orthogonalNondegenerateSubspaces Q e σ) : ℝ) := by
    have : Nonempty (orthogonalNondegenerateSubspaces Q e σ) := ⟨U₀⟩
    exact_mod_cast Nat.card_pos (α := orthogonalNondegenerateSubspaces Q e σ)
  rw [hCardPair, Nat.cast_mul, mul_div_mul_left _ _ hSe_pos.ne']
  exact orthogonal_complement_proportion_ge hcard hQ he he' he2 he'2 hd hσ hσ' U₀.2

section Witnesses

private noncomputable def hyperbolicSpanEquiv {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} {v w : V}
    (hv : Q v = 0) (hw : Q w = 0) (hvw : Q.polarBilin v w = 1) :
    (hyperbolicPlane K).IsometryEquiv (Q.restrict (Submodule.span K ({v, w} : Set V))) :=
  have hz (u : V) (hu : Q u = 0) : Q.polarBilin u u = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hu, smul_zero]
  have hpa (a b : K) : Q.polarBilin (a • v + b • w) w = a := by
    simp [map_add, map_smul, hvw, hz w hw]
  have hpb (a b : K) : Q.polarBilin v (a • v + b • w) = b := by
    simp [map_add, map_smul, hvw, hz v hv]
  ⟨{ toFun x := x 0 • ⟨v, Submodule.subset_span (Set.mem_insert v {w})⟩ +
       x 1 • ⟨w, Submodule.subset_span (Set.mem_insert_of_mem v rfl)⟩
     invFun u := ![Q.polarBilin u.1 w, Q.polarBilin v u.1]
     map_add' _ _ := Subtype.ext (by dsimp; module)
     map_smul' _ _ := Subtype.ext (by dsimp; module)
     left_inv x := by ext i; fin_cases i <;> [exact hpa _ _; exact hpb _ _]
     right_inv u := Subtype.ext <| by
       obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp u.2
       change Q.polarBilin u.1 w • v + Q.polarBilin v u.1 • w = u.1; rw [← hab, hpa, hpb] },
  fun x ↦ by
    rw [QuadraticMap.restrict_apply, hyperbolicPlane_apply]; change Q (x 0 • v + x 1 • w) = _
    rw [QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, smul_eq_mul, smul_eq_mul, hv, hw,
      mul_zero, mul_zero, zero_add, zero_add, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul,
      ← QuadraticMap.polarBilin_apply_apply, hvw, mul_one]⟩

private lemma hyperbolicQuadraticForm_four_apply (K : Type*) [Field K] (v : Fin 4 → K) :
    Aschbacher.hyperbolicQuadraticForm 4 K v = v 0 * v 1 + v 2 * v 3 := by
  change (∑ i : Fin (4 / 2), QuadraticMap.linMulLin
    (LinearMap.proj (ι := Fin 4) (R := K) (φ := fun _ ↦ K) ⟨2 * i.val, by omega⟩)
    (LinearMap.proj (ι := Fin 4) (R := K) (φ := fun _ ↦ K) ⟨2 * i.val + 1, by omega⟩)) v = _
  simp [Fin.sum_univ_two]

private lemma hyperbolicQuadraticForm_four_polarBilin (K : Type*) [Field K] (x y : Fin 4 → K) :
    (Aschbacher.hyperbolicQuadraticForm 4 K).polarBilin x y =
      x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  simp only [Pi.add_apply, hyperbolicQuadraticForm_four_apply]
  ring

private lemma mem_orthogonalNondegenerateSubspaces_of_hyperbolicPlane_equiv
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {U : Submodule K V}
    (e : (hyperbolicPlane K).IsometryEquiv (Q.restrict U)) :
    U ∈ orthogonalNondegenerateSubspaces Q 2 .plus := by
  refine mem_orthogonalNondegenerateSubspaces_iff.mpr
    ⟨by rw [← e.toLinearEquiv.finrank_eq]; simp,
      polarBilin_nondegenerate_of_equiv (polarBilin_hyperbolicPlane_nondegenerate _) e, ?_⟩
  rw [← orthogonalSign_congr e,
    orthogonalSign_congr (⟨(LinearEquiv.funUnique (Fin 1) K _).symm, fun _ ↦ by
      simp [hyperbolicPi_apply, hyperbolicPlane_apply]⟩ :
      (hyperbolicPlane K).IsometryEquiv (hyperbolicPi K 1)),
    orthogonalSign_hyperbolicPi]

private lemma polarBilin_hyperbolicQuadraticForm_four_nondegenerate (K : Type*) [Field K] :
    (Aschbacher.hyperbolicQuadraticForm 4 K).polarBilin.Nondegenerate := by
  let Q := Aschbacher.hyperbolicQuadraticForm 4 K
  have hpol := hyperbolicQuadraticForm_four_polarBilin K
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (QuadraticMap.isSymm_polarBilin Q).isRefl).mpr fun x hx ↦ ?_
  have hx' : ∀ y, Q.polarBilin x y = 0 := fun y ↦ by
    simpa [Q, QuadraticMap.polarBilin_apply_apply] using hx y
  have h0 : x 1 = 0 := by simpa [Q, hpol] using hx' ![1, 0, 0, 0]
  have h1 : x 0 = 0 := by simpa [Q, hpol] using hx' ![0, 1, 0, 0]
  have h2 : x 3 = 0 := by simpa [Q, hpol] using hx' ![0, 0, 1, 0]
  have h3 : x 2 = 0 := by simpa [Q, hpol] using hx' ![0, 0, 0, 1]
  ext i; fin_cases i <;> [exact h1; exact h0; exact h3; exact h2]

/-- Concrete witness over `ZMod 3` on `Aschbacher.hyperbolicQuadraticForm 4 (ZMod 3)` with
`e = 2`, `e' = 2`: for any nonzero signs `σ, σ'`, the direct-sum proportion is at least `5 / 48`. -/
theorem hyperbolicQuadraticForm_four_zmod3_directSum_proportion_ge
    {σ σ' : Aschbacher.OrthogonalSign} (hσ : σ ≠ .zero) (hσ' : σ' ≠ .zero) :
    (5 : ℝ) / 48 ≤
      (Nat.card {p : orthogonalNondegenerateSubspaces
            (Aschbacher.hyperbolicQuadraticForm 4 (ZMod 3)) 2 σ ×
            orthogonalNondegenerateSubspaces
              (Aschbacher.hyperbolicQuadraticForm 4 (ZMod 3)) 2 σ' //
          p.1.1 ⊓ p.2.1 = ⊥ ∧
            ((Aschbacher.hyperbolicQuadraticForm 4 (ZMod 3)).restrict
              (p.1.1 ⊔ p.2.1)).polarBilin.Nondegenerate} : ℝ) /
        ((Nat.card (orthogonalNondegenerateSubspaces
            (Aschbacher.hyperbolicQuadraticForm 4 (ZMod 3)) 2 σ) : ℝ) *
          (Nat.card (orthogonalNondegenerateSubspaces
            (Aschbacher.hyperbolicQuadraticForm 4 (ZMod 3)) 2 σ') : ℝ)) := by
  have hz3 : Nat.card (ZMod 3) = 3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hprop := orthogonal_directSum_proportion_ge (by omega : 3 ≤ Nat.card (ZMod 3))
    (polarBilin_hyperbolicQuadraticForm_four_nondegenerate (ZMod 3))
    even_two even_two (le_refl 2) (le_refl 2) (by simp) hσ hσ'
  rw [hz3] at hprop
  norm_num at hprop
  exact hprop

/-- Concrete uncorrelated-sign witness over `ZMod 3` on `Aschbacher.hyperbolicQuadraticForm 4
(ZMod 3)`: the fixed `+`-plane `U' = span {e₀, e₁}` has both a `+`-plane complement `Uplus` and a
`-`-plane complement `Uminus` forming nondegenerate direct sums `V = U' ⊕ Uplus = U' ⊕ Uminus`. -/
theorem exists_uncorrelated_orthogonalSign_complements_zmod3 :
    let Q := Aschbacher.hyperbolicQuadraticForm 4 (ZMod 3)
    let U' : Submodule (ZMod 3) (Fin 4 → ZMod 3) :=
      Submodule.span (ZMod 3) ({![1, 0, 0, 0], ![0, 1, 0, 0]} : Set (Fin 4 → ZMod 3))
    U' ∈ orthogonalNondegenerateSubspaces Q 2 .plus ∧
      (∃ Uplus ∈ orthogonalNondegenerateSubspaces Q 2 .plus,
        U' ⊓ Uplus = ⊥ ∧ (Q.restrict (U' ⊔ Uplus)).polarBilin.Nondegenerate) ∧
      (∃ Uminus ∈ orthogonalNondegenerateSubspaces Q 2 .minus,
        U' ⊓ Uminus = ⊥ ∧ (Q.restrict (U' ⊔ Uminus)).polarBilin.Nondegenerate) := by
  dsimp only
  let Q := Aschbacher.hyperbolicQuadraticForm 4 (ZMod 3)
  let hQ := polarBilin_hyperbolicQuadraticForm_four_nondegenerate (ZMod 3)
  let e0 : Fin 4 → ZMod 3 := ![1, 0, 0, 0]
  let e1 : Fin 4 → ZMod 3 := ![0, 1, 0, 0]
  let e2 : Fin 4 → ZMod 3 := ![0, 0, 1, 0]
  let e3 : Fin 4 → ZMod 3 := ![0, 0, 0, 1]
  let w1 : Fin 4 → ZMod 3 := ![1, 1, 1, 0]
  let w2 : Fin 4 → ZMod 3 := ![1, -1, 0, 1]
  let U' := Submodule.span (ZMod 3) ({e0, e1} : Set (Fin 4 → ZMod 3))
  let Uplus := Submodule.span (ZMod 3) ({e2, e3} : Set (Fin 4 → ZMod 3))
  let Uminus := Submodule.span (ZMod 3) ({w1, w2} : Set (Fin 4 → ZMod 3))
  -- Step 1: Verify `U'` and `Uplus` are hyperbolic (`+`-sign) planes and disjoint.
  have hU'_mem : U' ∈ orthogonalNondegenerateSubspaces Q 2 .plus :=
    mem_orthogonalNondegenerateSubspaces_of_hyperbolicPlane_equiv <| hyperbolicSpanEquiv
      (by rw [hyperbolicQuadraticForm_four_apply]; decide)
      (by rw [hyperbolicQuadraticForm_four_apply]; decide)
      (by rw [hyperbolicQuadraticForm_four_polarBilin]; decide)
  have hUplus_mem : Uplus ∈ orthogonalNondegenerateSubspaces Q 2 .plus :=
    mem_orthogonalNondegenerateSubspaces_of_hyperbolicPlane_equiv <| hyperbolicSpanEquiv
      (by rw [hyperbolicQuadraticForm_four_apply]; decide)
      (by rw [hyperbolicQuadraticForm_four_apply]; decide)
      (by rw [hyperbolicQuadraticForm_four_polarBilin]; decide)
  have hU'_coord : ∀ v ∈ U', v 2 = 0 ∧ v 3 = 0 := fun v hv ↦ by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
    simp [e0, e1]
  have hUplus_coord : ∀ v ∈ Uplus, v 0 = 0 ∧ v 1 = 0 := fun v hv ↦ by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
    simp [e2, e3]
  have hinf_plus : U' ⊓ Uplus = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hv1, hv2⟩
    obtain ⟨h2, h3⟩ := hU'_coord v hv1
    obtain ⟨h0, h1⟩ := hUplus_coord v hv2
    ext i; fin_cases i <;> assumption
  -- Step 2: Verify `Uminus` is a `2`-dimensional anisotropic (`-`-sign) plane disjoint from `U'`.
  have hli_minus : LinearIndependent (ZMod 3) ![w1, w2] := by
    refine LinearIndependent.pair_iff.mpr fun a b hab ↦ ?_
    have h2 : a * 1 + b * 0 = 0 := by simpa [w1, w2] using congrFun hab 2
    have h3 : a * 0 + b * 1 = 0 := by simpa [w1, w2] using congrFun hab 3
    simp only [mul_one, mul_zero, add_zero, zero_add] at h2 h3
    exact ⟨h2, h3⟩
  have hUminus_dim : Module.finrank (ZMod 3) Uminus = 2 := by
    rw [show Uminus = Submodule.span (ZMod 3) (Set.range ![w1, w2]) by
      simp [Uminus, Set.pair_comm], finrank_span_eq_card hli_minus, Fintype.card_fin]
  have hUminus_aniso : (Q.restrict Uminus).Anisotropic := fun x hx ↦ Subtype.ext <| by
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp x.2
    change Q (x : Fin 4 → ZMod 3) = 0 at hx
    rw [← hab, hyperbolicQuadraticForm_four_apply] at hx
    have hval : (a * 1 + b * 1) * (a * 1 + b * -1) + (a * 1 + b * 0) * (a * 0 + b * 1) = 0 := by
      simpa [w1, w2] using hx
    have hab0 : a = 0 ∧ b = 0 := by clear hab hx; revert a b hval; decide
    rw [← hab, hab0.1, hab0.2, zero_smul, zero_smul, add_zero]; rfl
  have hUminus_nd : (Q.restrict Uminus).polarBilin.Nondegenerate := by
    let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
    exact polarBilin_nondegenerate_of_nondegenerate hUminus_aniso.nondegenerate
  have hUminus_sig : orthogonalSign (Q.restrict Uminus) = .minus := by
    rw [orthogonalSign_eq_minus_iff_of_even ⟨1, by rw [hUminus_dim]⟩, hUminus_dim,
      Nat.div_self (by decide)]
    intro heqv
    have hani : (hyperbolicPi (ZMod 3) 1).Anisotropic := heqv.anisotropic_iff.mp hUminus_aniso
    have h0 : (hyperbolicPi (ZMod 3) 1) (fun _ ↦ ![1, 0]) = 0 := by simp [hyperbolicPi_apply]
    exact one_ne_zero (congrFun (congrFun (hani (fun _ ↦ ![1, 0]) h0) 0) 0)
  have hinf_minus : U' ⊓ Uminus = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hv1, hv2⟩
    obtain ⟨h2, h3⟩ := hU'_coord v hv1
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv2
    change a * 1 + b * 0 = 0 at h2
    change a * 0 + b * 1 = 0 at h3
    simp only [mul_one, mul_zero, add_zero, zero_add] at h2 h3
    simp [h2, h3]
  -- Step 3: Conclude nondegenerate direct sums `V = U' ⊕ Uplus = U' ⊕ Uminus`.
  refine ⟨hU'_mem, ⟨Uplus, hUplus_mem, hinf_plus, restrict_sup_nondegenerate_of_inf_eq_bot hQ
    (mem_orthogonalNondegenerateSubspaces_iff.mp hU'_mem).1
    (mem_orthogonalNondegenerateSubspaces_iff.mp hUplus_mem).1 (by simp) hinf_plus⟩,
    ⟨Uminus, mem_orthogonalNondegenerateSubspaces_iff.mpr ⟨hUminus_dim, hUminus_nd, hUminus_sig⟩,
      hinf_minus, restrict_sup_nondegenerate_of_inf_eq_bot hQ
        (mem_orthogonalNondegenerateSubspaces_iff.mp hU'_mem).1 hUminus_dim (by simp) hinf_minus⟩⟩

end Witnesses

end ProportionBounds

/-! ### 2. Open Problem 1 over `𝔽₂` (`ClassicalDirectSumFieldTwoConjecture`) -/

section FieldTwoConjecture

/-- **Open Problem 1 over $\mathbb{F}_2$**: there exists a uniform constant `c < 2` such that in
every finite-dimensional polar-nondegenerate quadratic space `(V, Q)` over a field `K` of
cardinality `2`, for all even `e, e' ≥ 2` with `e + e' ≤ dim V` and nonzero Witt signs `σ, σ'`,
the proportion of pairs `(U, U') ∈ O_{e,σ}(V, Q) × O_{e',σ'}(V, Q)` forming a nondegenerate direct
sum `U ⊕ U'` is at least `1 - c / |K|`. -/
@[expose] def ClassicalDirectSumFieldTwoConjecture : Prop :=
  ∃ c : ℝ, c < 2 ∧
    ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (Q : QuadraticForm K V) (e e' : ℕ) (σ σ' : Aschbacher.OrthogonalSign),
      Nat.card K = 2 → Q.polarBilin.Nondegenerate →
      Even e → Even e' → 2 ≤ e → 2 ≤ e' → e + e' ≤ Module.finrank K V →
      σ ≠ .zero → σ' ≠ .zero →
      1 - c / (Nat.card K : ℝ) ≤
        (Nat.card {p : orthogonalNondegenerateSubspaces Q e σ ×
              orthogonalNondegenerateSubspaces Q e' σ' //
            p.1.1 ⊓ p.2.1 = ⊥ ∧ (Q.restrict (p.1.1 ⊔ p.2.1)).polarBilin.Nondegenerate} : ℝ) /
          ((Nat.card (orthogonalNondegenerateSubspaces Q e σ) : ℝ) *
            (Nat.card (orthogonalNondegenerateSubspaces Q e' σ') : ℝ))

/-- Definitional unfolding of `QuadraticForm.ClassicalDirectSumFieldTwoConjecture`. -/
theorem classicalDirectSumFieldTwoConjecture_def :
    ClassicalDirectSumFieldTwoConjecture =
      (∃ c : ℝ, c < 2 ∧
        ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
          (Q : QuadraticForm K V) (e e' : ℕ) (σ σ' : Aschbacher.OrthogonalSign),
          Nat.card K = 2 → Q.polarBilin.Nondegenerate →
          Even e → Even e' → 2 ≤ e → 2 ≤ e' → e + e' ≤ Module.finrank K V →
          σ ≠ .zero → σ' ≠ .zero →
          1 - c / (Nat.card K : ℝ) ≤
            (Nat.card {p : orthogonalNondegenerateSubspaces Q e σ ×
                  orthogonalNondegenerateSubspaces Q e' σ' //
                p.1.1 ⊓ p.2.1 = ⊥ ∧
                  (Q.restrict (p.1.1 ⊔ p.2.1)).polarBilin.Nondegenerate} : ℝ) /
              ((Nat.card (orthogonalNondegenerateSubspaces Q e σ) : ℝ) *
                (Nat.card (orthogonalNondegenerateSubspaces Q e' σ') : ℝ))) := by rfl

private noncomputable def ringEquivZModTwoOfCardTwo {K : Type*} [Field K]
    (hcard : Nat.card K = 2) : ZMod 2 ≃+* K := by
  classical
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite K
  have hc : Fintype.card K = 2 := by rwa [← Nat.card_eq_fintype_card]
  have h2 : (2 : K) = 0 := by
    have h01 : (0 : K) ≠ 1 := zero_ne_one
    have huniv : ({0, 1} : Finset K) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair h01, hc]
    have hmem : (2 : K) ∈ ({0, 1} : Finset K) := huniv ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp hmem with h | h
    · exact h
    · rw [Finset.mem_singleton] at h
      exfalso; exact one_ne_zero (by linear_combination h)
  have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  let f : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, by rw [ZMod.card, hc]⟩
  exact RingEquiv.ofBijective f hbij

private lemma equivalent_pullback_hyperbolicPi_iff {K V₀ V : Type*} [Field K]
    [AddCommGroup V₀] [Module (ZMod 2) V₀] [AddCommGroup V] [Module K V]
    (eK : ZMod 2 ≃+* K) (eV : V₀ ≃+ V) (hsmul : ∀ (r : ZMod 2) (x : V₀), eV (r • x) = eK r • eV x)
    (Q : QuadraticForm K V) (Q₀ : QuadraticForm (ZMod 2) V₀)
    (hQ₀ : ∀ x : V₀, Q₀ x = eK.symm (Q (eV x))) (k : ℕ) :
    Q₀.Equivalent (hyperbolicPi (ZMod 2) k) ↔ Q.Equivalent (hyperbolicPi K k) := by
  let L_K : (Fin k → Fin 2 → ZMod 2) ≃+ (Fin k → Fin 2 → K) :=
    { toFun := fun f i j ↦ eK (f i j)
      invFun := fun g i j ↦ eK.symm (g i j)
      map_add' := fun f g ↦ by ext i j; exact map_add eK _ _
      left_inv := fun f ↦ by ext i j; exact eK.symm_apply_apply _
      right_inv := fun g ↦ by ext i j; exact eK.apply_symm_apply _ }
  have hL_smul (r : ZMod 2) (f : Fin k → Fin 2 → ZMod 2) : L_K (r • f) = eK r • L_K f := by
    ext i j; exact map_mul eK r (f i j)
  constructor
  · rintro ⟨Φ⟩
    let L : V ≃ₗ[K] (Fin k → Fin 2 → K) :=
      { toFun := fun v ↦ L_K (Φ (eV.symm v))
        invFun := fun g ↦ eV (Φ.symm (L_K.symm g))
        map_add' := fun u v ↦ by simp [map_add]
        map_smul' := fun c v ↦ by
          have hs : eV.symm (c • v) = eK.symm c • eV.symm v :=
            eV.injective (by rw [eV.apply_symm_apply, hsmul, eK.apply_symm_apply,
              eV.apply_symm_apply])
          simp [hs, hL_smul]
        left_inv := fun v ↦ by simp
        right_inv := fun g ↦ by simp }
    refine ⟨⟨L, fun v ↦ ?_⟩⟩
    change (hyperbolicPi K k) (L_K (Φ (eV.symm v))) = Q v
    have hmap : hyperbolicPi (ZMod 2) k (Φ (eV.symm v)) = Q₀ (eV.symm v) :=
      Φ.map_app (eV.symm v)
    rw [hQ₀, eV.apply_symm_apply] at hmap
    have hhyp : (hyperbolicPi K k) (L_K (Φ (eV.symm v))) =
      eK (hyperbolicPi (ZMod 2) k (Φ (eV.symm v))) := by
      simp only [hyperbolicPi_apply, map_sum, map_mul]; rfl
    rw [hhyp, hmap, eK.apply_symm_apply]
  · rintro ⟨Φ⟩
    let L : V₀ ≃ₗ[ZMod 2] (Fin k → Fin 2 → ZMod 2) :=
      { toFun := fun x ↦ L_K.symm (Φ (eV x))
        invFun := fun f ↦ eV.symm (Φ.symm (L_K f))
        map_add' := fun x y ↦ by simp [map_add]
        map_smul' := fun r x ↦ by
          have hs : L_K.symm (eK r • Φ (eV x)) = r • L_K.symm (Φ (eV x)) :=
            L_K.injective (by rw [L_K.apply_symm_apply, hL_smul, L_K.apply_symm_apply])
          simp [hsmul, hs]
        left_inv := fun x ↦ by simp
        right_inv := fun f ↦ by simp }
    refine ⟨⟨L, fun x ↦ ?_⟩⟩
    change (hyperbolicPi (ZMod 2) k) (L_K.symm (Φ (eV x))) = Q₀ x
    have hmap : hyperbolicPi K k (Φ (eV x)) = Q (eV x) := Φ.map_app (eV x)
    have hhyp : (hyperbolicPi (ZMod 2) k) (L_K.symm (Φ (eV x))) =
        eK.symm (hyperbolicPi K k (Φ (eV x))) := by
      simp only [hyperbolicPi_apply, map_sum, map_mul]; rfl
    rw [hhyp, hmap, hQ₀]

/-- Universe-polymorphic lift of `QuadraticForm.ClassicalDirectSumFieldTwoConjecture` from `Type`
to arbitrary universes `{K : Type u} {V : Type v}`. -/
theorem classicalDirectSumFieldTwoConjecture_universe_lift.{u, v}
    (hConj : ClassicalDirectSumFieldTwoConjecture) :
    ∃ c : ℝ, c < 2 ∧
      ∀ {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
        [FiniteDimensional K V] (Q : QuadraticForm K V) (e e' : ℕ)
        (σ σ' : Aschbacher.OrthogonalSign),
        Nat.card K = 2 → Q.polarBilin.Nondegenerate →
        Even e → Even e' → 2 ≤ e → 2 ≤ e' → e + e' ≤ Module.finrank K V →
        σ ≠ .zero → σ' ≠ .zero →
        1 - c / (Nat.card K : ℝ) ≤
          (Nat.card {p : orthogonalNondegenerateSubspaces Q e σ ×
                orthogonalNondegenerateSubspaces Q e' σ' //
              p.1.1 ⊓ p.2.1 = ⊥ ∧
                (Q.restrict (p.1.1 ⊔ p.2.1)).polarBilin.Nondegenerate} : ℝ) /
            ((Nat.card (orthogonalNondegenerateSubspaces Q e σ) : ℝ) *
              (Nat.card (orthogonalNondegenerateSubspaces Q e' σ') : ℝ)) := by
  obtain ⟨c, hc, hC⟩ := hConj
  refine ⟨c, hc, fun {K : Type u} {V : Type v} _ _ _ _ Q e e' σ σ' hcard hQ he he' he2 he'2
      hle hσ hσ' ↦ ?_⟩
  -- Step 1: Identify `(K, V)` with `(ZMod 2, Fin d → ZMod 2)` and pull back `Q` to `Q₀`.
  let d := Module.finrank K V
  let eK := ringEquivZModTwoOfCardTwo hcard
  let b := Module.finBasis K V
  let V₀ := Fin d → ZMod 2
  let eV : V₀ ≃+ V :=
    { toFun := fun x ↦ ∑ i : Fin d, eK (x i) • b i
      invFun := fun v i ↦ eK.symm (b.repr v i)
      map_add' := fun x y ↦ by
        change ∑ i : Fin d, eK (x i + y i) • b i =
          (∑ i : Fin d, eK (x i) • b i) + ∑ i : Fin d, eK (y i) • b i
        simp only [map_add, add_smul, Finset.sum_add_distrib]
      left_inv := fun x ↦ by
        ext i
        dsimp only
        rw [map_sum]
        simp [Finset.sum_apply, b.repr_self, Finsupp.single_apply, eK.symm_apply_apply]
      right_inv := fun v ↦ by
        simp only [eK.apply_symm_apply]
        exact b.sum_repr v }
  have hsmul (r : ZMod 2) (x : V₀) : eV (r • x) = eK r • eV x := by
    change ∑ i : Fin d, eK ((r • x) i) • b i = eK r • ∑ i : Fin d, eK (x i) • b i
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (r • x) i = r * x i from rfl, map_mul, smul_smul]
  let Q₀ : QuadraticForm (ZMod 2) V₀ :=
    { toFun := fun x ↦ eK.symm (Q (eV x))
      toFun_smul := fun r x ↦ by
        rw [hsmul, Q.map_smul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, eK.symm_apply_apply]
      exists_companion' := ⟨
        { toFun := fun x ↦
            { toFun := fun y ↦ eK.symm (Q.polarBilin (eV x) (eV y))
              map_add' := fun y₁ y₂ ↦ by simp [map_add]
              map_smul' := fun r y ↦ by simp [hsmul, map_smul] }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp [map_add]
          map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by simp [hsmul, map_smul] },
        fun x y ↦ by
          change eK.symm (Q (eV (x + y))) =
            eK.symm (Q (eV x)) + eK.symm (Q (eV y)) + eK.symm (Q.polarBilin (eV x) (eV y))
          rw [map_add eV, QuadraticMap.map_add Q, map_add, map_add,
            QuadraticMap.polarBilin_apply_apply]⟩ }
  have hpol₀ (x y : V₀) : Q₀.polarBilin x y = eK.symm (Q.polarBilin (eV x) (eV y)) := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
      QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
      map_sub, map_sub, ← map_add eV]; rfl
  have hQ₀_nd : Q₀.polarBilin.Nondegenerate :=
    (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (QuadraticMap.isSymm_polarBilin Q₀).isRefl
      ).mpr fun x hx ↦ eV.injective (by
        rw [map_zero]
        refine hQ.1 (eV x) fun v ↦ ?_
        have h := hx (eV.symm v)
        rw [hpol₀, eV.apply_symm_apply] at h
        exact eK.symm.injective (h.trans (map_zero _).symm))
  -- Step 2: Build the order isomorphism of submodule lattices preserving dimension, nondegeneracy,
  -- and Witt sign.
  let subEquiv : Submodule (ZMod 2) V₀ ≃o Submodule K V :=
    { toFun := fun U₀ ↦
        { carrier := eV '' (U₀ : Set V₀)
          add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, U₀.add_mem hx hy,
            map_add eV x y⟩
          zero_mem' := ⟨0, U₀.zero_mem, map_zero eV⟩
          smul_mem' := by
            rintro c _ ⟨x, hx, rfl⟩
            exact ⟨eK.symm c • x, U₀.smul_mem _ hx, by rw [hsmul, eK.apply_symm_apply]⟩ }
      invFun := fun U ↦
        { carrier := eV.symm '' (U : Set V)
          add_mem' := by rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩; exact ⟨u + v, U.add_mem hu hv,
            map_add eV.symm u v⟩
          zero_mem' := ⟨0, U.zero_mem, map_zero eV.symm⟩
          smul_mem' := by
            rintro r _ ⟨u, hu, rfl⟩
            refine ⟨eK r • u, U.smul_mem _ hu, eV.injective ?_⟩
            rw [hsmul, eV.apply_symm_apply, eV.apply_symm_apply] }
      left_inv := fun U₀ ↦ SetLike.ext fun x ↦ by
        change x ∈ eV.symm '' (eV '' (U₀ : Set V₀)) ↔ x ∈ U₀
        simp [Set.mem_image]
      right_inv := fun U ↦ SetLike.ext fun v ↦ by
        change v ∈ eV '' (eV.symm '' (U : Set V)) ↔ v ∈ U
        simp [Set.mem_image]
      map_rel_iff' := by
        intro U₁ U₂
        change eV '' (U₁ : Set V₀) ⊆ eV '' (U₂ : Set V₀) ↔ (U₁ : Set V₀) ⊆ (U₂ : Set V₀)
        exact Set.image_subset_image_iff eV.injective }
  let subAddEquiv (U₀ : Submodule (ZMod 2) V₀) : U₀ ≃+ subEquiv U₀ :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨eV x, ⟨x, hx, rfl⟩⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨eV.symm v, by
        obtain ⟨x, hx, hxv⟩ := hv; simpa [← hxv] using hx⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add eV _ _)
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (eV.symm_apply_apply x)
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (eV.apply_symm_apply v) }
  have hsub_finrank (U₀ : Submodule (ZMod 2) V₀) :
      Module.finrank (ZMod 2) U₀ = Module.finrank K (subEquiv U₀) := by
    have : Finite (ZMod 2) := inferInstance
    have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    have hcard_eq : Nat.card U₀ = Nat.card (subEquiv U₀) :=
      Nat.card_congr (subAddEquiv U₀).toEquiv
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := U₀)
    have h2 := Module.natCard_eq_pow_finrank (K := K) (V := subEquiv U₀)
    rw [h1, h2, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card, hcard] at hcard_eq
    exact Nat.pow_right_injective (by omega) hcard_eq
  have hsub_nd (U₀ : Submodule (ZMod 2) V₀) :
      (Q₀.restrict U₀).polarBilin.Nondegenerate ↔
        (Q.restrict (subEquiv U₀)).polarBilin.Nondegenerate := by
    let eU := subAddEquiv U₀
    rw [LinearMap.IsRefl.nondegenerate_iff_separatingLeft
        (QuadraticMap.isSymm_polarBilin (Q₀.restrict U₀)).isRefl,
      LinearMap.IsRefl.nondegenerate_iff_separatingLeft
        (QuadraticMap.isSymm_polarBilin (Q.restrict (subEquiv U₀))).isRefl]
    constructor
    · intro h ⟨v, hv⟩ hxv
      refine Subtype.ext ?_
      have hx0 : eU.symm ⟨v, hv⟩ = 0 := h (eU.symm ⟨v, hv⟩) fun y ↦ by
        have hy := hxv (eU y)
        change Q.polarBilin v (eV y.1) = 0 at hy
        rw [QuadraticMap.polarBilin_restrict, LinearMap.domRestrict₁₂_apply, hpol₀,
          show eV (eU.symm ⟨v, hv⟩).1 = v from congrArg Subtype.val (eU.apply_symm_apply ⟨v, hv⟩),
          hy, map_zero]
      exact eV.symm.injective (by simpa using congrArg Subtype.val hx0)
    · intro h ⟨x, hx⟩ hxv
      refine Subtype.ext ?_
      have hx0 : eU ⟨x, hx⟩ = 0 := h (eU ⟨x, hx⟩) fun y ↦ by
        have hy := hxv (eU.symm y)
        rw [QuadraticMap.polarBilin_restrict, LinearMap.domRestrict₁₂_apply, hpol₀,
          show eV (eU.symm y).1 = y.1 from congrArg Subtype.val (eU.apply_symm_apply y)] at hy
        change Q.polarBilin (eV x) y.1 = 0
        exact eK.symm.injective (hy.trans (map_zero _).symm)
      exact eV.injective (by simpa using congrArg Subtype.val hx0)
  have hsub_sig (U₀ : Submodule (ZMod 2) V₀) :
      orthogonalSign (Q₀.restrict U₀) = orthogonalSign (Q.restrict (subEquiv U₀)) := by
    let eU := subAddEquiv U₀
    have hev : Even (Module.finrank (ZMod 2) U₀) ↔ Even (Module.finrank K (subEquiv U₀)) := by
      rw [hsub_finrank U₀]
    rcases Nat.even_or_odd (Module.finrank (ZMod 2) U₀) with he0 | ho0
    · have heK : Even (Module.finrank K (subEquiv U₀)) := hev.mp he0
      have hdiv : Module.finrank (ZMod 2) U₀ / 2 = Module.finrank K (subEquiv U₀) / 2 := by
        rw [hsub_finrank U₀]
      have heqv_iff := equivalent_pullback_hyperbolicPi_iff eK eU
        (fun r x ↦ Subtype.ext (hsmul r x.1)) (Q.restrict (subEquiv U₀)) (Q₀.restrict U₀)
        (fun _ ↦ rfl) (Module.finrank K (subEquiv U₀) / 2)
      by_cases hp : (Q.restrict (subEquiv U₀)).Equivalent
          (hyperbolicPi K (Module.finrank K (subEquiv U₀) / 2))
      · rw [(orthogonalSign_eq_plus_iff_of_even he0).mpr (by rw [hdiv]; exact heqv_iff.mpr hp),
          (orthogonalSign_eq_plus_iff_of_even heK).mpr hp]
      · rw [(orthogonalSign_eq_minus_iff_of_even he0).mpr (by rw [hdiv]; exact mt heqv_iff.mp hp),
          (orthogonalSign_eq_minus_iff_of_even heK).mpr hp]
    · rw [orthogonalSign_of_odd ho0, orthogonalSign_of_odd (hsub_finrank U₀ ▸ ho0)]
  -- Step 3: Transport `O_{e,σ}` orbits and good direct-sum pairs along `subEquiv`.
  have hsub_mem (k : ℕ) (τ : Aschbacher.OrthogonalSign) (U₀ : Submodule (ZMod 2) V₀) :
      U₀ ∈ orthogonalNondegenerateSubspaces Q₀ k τ ↔
        subEquiv U₀ ∈ orthogonalNondegenerateSubspaces Q k τ := by
    simp only [mem_orthogonalNondegenerateSubspaces_iff, hsub_finrank, hsub_nd, hsub_sig]
  let eqv_sub (k : ℕ) (τ : Aschbacher.OrthogonalSign) :
      orthogonalNondegenerateSubspaces Q₀ k τ ≃ orthogonalNondegenerateSubspaces Q k τ :=
    { toFun := fun U₀ ↦ ⟨subEquiv U₀.1, (hsub_mem k τ U₀.1).mp U₀.2⟩
      invFun := fun U ↦ ⟨subEquiv.symm U.1,
        (hsub_mem k τ (subEquiv.symm U.1)).mpr (by simp)⟩
      left_inv := fun U₀ ↦ Subtype.ext (subEquiv.symm_apply_apply U₀.1)
      right_inv := fun U ↦ Subtype.ext (subEquiv.apply_symm_apply U.1) }
  let eqv_good :
      {p : orthogonalNondegenerateSubspaces Q₀ e σ ×
            orthogonalNondegenerateSubspaces Q₀ e' σ' //
          p.1.1 ⊓ p.2.1 = ⊥ ∧ (Q₀.restrict (p.1.1 ⊔ p.2.1)).polarBilin.Nondegenerate} ≃
      {p : orthogonalNondegenerateSubspaces Q e σ ×
            orthogonalNondegenerateSubspaces Q e' σ' //
          p.1.1 ⊓ p.2.1 = ⊥ ∧ (Q.restrict (p.1.1 ⊔ p.2.1)).polarBilin.Nondegenerate} :=
    { toFun := fun p ↦ ⟨(eqv_sub e σ p.1.1, eqv_sub e' σ' p.1.2), by
        have h1 : subEquiv (p.1.1.1 ⊓ p.1.2.1) = subEquiv ⊥ := congrArg subEquiv p.2.1
        rw [map_inf, map_bot] at h1
        have h2 := (hsub_nd (p.1.1.1 ⊔ p.1.2.1)).mp p.2.2
        rw [map_sup] at h2
        exact ⟨h1, h2⟩⟩
      invFun := fun p ↦ ⟨((eqv_sub e σ).symm p.1.1, (eqv_sub e' σ').symm p.1.2), by
        have h1 : subEquiv.symm (p.1.1.1 ⊓ p.1.2.1) = subEquiv.symm ⊥ :=
          congrArg subEquiv.symm p.2.1
        rw [map_inf, map_bot] at h1
        have h2 := (hsub_nd (subEquiv.symm p.1.1.1 ⊔ subEquiv.symm p.1.2.1)).mpr (by
          rw [map_sup, subEquiv.apply_symm_apply, subEquiv.apply_symm_apply]; exact p.2.2)
        exact ⟨h1, h2⟩⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext ((eqv_sub e σ).symm_apply_apply p.1.1)
        ((eqv_sub e' σ').symm_apply_apply p.1.2))
      right_inv := fun p ↦ Subtype.ext (Prod.ext ((eqv_sub e σ).apply_symm_apply p.1.1)
        ((eqv_sub e' σ').apply_symm_apply p.1.2)) }
  -- Step 4: Transfer the `Type 0` conjecture bound from `(ZMod 2, V₀)` to `(K, V)`.
  have hcard₀ : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hdim₀ : Module.finrank (ZMod 2) V₀ = d := by simp [V₀]
  have hC₀ := hC (ZMod 2) V₀ Q₀ e e' σ σ' hcard₀ hQ₀_nd he he' he2 he'2
    (hdim₀.symm ▸ hle) hσ hσ'
  rw [Nat.card_congr eqv_good, Nat.card_congr (eqv_sub e σ), Nat.card_congr (eqv_sub e' σ'),
    hcard₀, ← hcard] at hC₀
  exact hC₀

end FieldTwoConjecture

end QuadraticForm
