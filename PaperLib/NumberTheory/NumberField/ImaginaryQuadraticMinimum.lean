/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.NumberField.NormEuclidean
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.NumberField.Quadratic.Model

/-!
# Exact Euclidean Minima and Non-Isolation for Imaginary Quadratic Fields

This module computes the exact global norm-Euclidean minimum `NumberField.euclideanMinimum` of
every imaginary quadratic number field $K = \mathbb{Q}(\sqrt{m})$ (`QuadraticAlgebra ℚ (m : ℚ) 0`
for squarefree $m < 0$), classifies the five norm-Euclidean imaginary quadratic fields
$m \in \{-1, -2, -3, -7, -11\}$, and proves that the Euclidean minimum is non-isolated
($M_2(K) = M(K)$) for every imaginary quadratic field. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exact Euclidean minimum formula**:
   - When $m \equiv 2, 3 \pmod 4$ (`m % 4 ≠ 1`), $M(\mathbb{Q}(\sqrt{m})) = \frac{1 + |m|}{4}$,
     attained at $\frac{1 + \sqrt{m}}{2}$.
   - When $m \equiv 1 \pmod 4$ (`m % 4 = 1`),
     $M(\mathbb{Q}(\sqrt{m})) = \frac{(1 + |m|)^2}{16|m|}$, attained at
     $\frac{(1 + |m|)\sqrt{m}}{4|m|}$.
2. **Norm-Euclidean imaginary quadratic fields**: the complete classification
   `PaperLib.NumberField.isNormEuclidean_imaginaryQuadratic_iff`, showing that
   $\mathbb{Q}(\sqrt{m})$ is norm-Euclidean if and only if $m \in \{-1, -2, -3, -7, -11\}$.
3. **Non-isolation of the Euclidean minimum**: for every squarefree $m < 0$, rational
   perturbations $\xi_\varepsilon \in \mathbb{Q}(\sqrt{m})$ satisfy
   $M(K, \xi_\varepsilon) < M(K)$ and approach $M(K)$ arbitrarily closely, so the second global
   Euclidean minimum $\sup \{M(K, \xi) \mid M(K, \xi) < M(K)\}$ coincides with $M(K)$.

## Main definitions

* `PaperLib.NumberField.imaginaryQuadraticMinVal`: rational formula for $M(\mathbb{Q}(\sqrt{m}))$.
* `PaperLib.NumberField.secondEuclideanMinimum`: second global Euclidean minimum $M_2(K)$.

## Main results

* `PaperLib.NumberField.imaginaryQuadraticMinVal_of_mod_four_eq_one`,
  `PaperLib.NumberField.imaginaryQuadraticMinVal_of_mod_four_ne_one`,
  `PaperLib.NumberField.imaginaryQuadraticMinVal_pos`: case evaluation and positivity of
  `imaginaryQuadraticMinVal`.
* `PaperLib.NumberField.secondEuclideanMinimum_le`,
  `PaperLib.NumberField.euclideanMinimumAt_le_secondEuclideanMinimum`,
  `PaperLib.NumberField.secondEuclideanMinimum_le_iff`,
  `PaperLib.NumberField.le_secondEuclideanMinimum_iff`: order-theoretic API for
  `secondEuclideanMinimum`.
* `PaperLib.NumberField.euclideanMinimumAt_imaginaryQuadratic_le_of_mod_four_ne_one`,
  `PaperLib.NumberField.euclideanMinimumAt_imaginaryQuadratic_half_of_mod_four_ne_one`,
  `PaperLib.NumberField.euclideanMinimum_imaginaryQuadratic_of_mod_four_ne_one`: pointwise bound,
  critical attainment, and global Euclidean minimum when $m \not\equiv 1 \pmod 4$.
* `PaperLib.NumberField.euclideanMinimumAt_imaginaryQuadratic_le_of_mod_four_eq_one`,
  `PaperLib.NumberField.euclideanMinimumAt_imaginaryQuadratic_crit_of_mod_four_eq_one`,
  `PaperLib.NumberField.euclideanMinimum_imaginaryQuadratic_of_mod_four_eq_one`: pointwise bound,
  critical attainment, and global Euclidean minimum when $m \equiv 1 \pmod 4$.
* `PaperLib.NumberField.euclideanMinimum_imaginaryQuadratic`: unified exact formula for
  `euclideanMinimum (QuadraticAlgebra ℚ (m : ℚ) 0)`.
* `PaperLib.NumberField.isNormEuclidean_imaginaryQuadratic_iff`: norm-Euclidean characterization
  $m \in \{-1, -2, -3, -7, -11\}$.
* `PaperLib.NumberField.exists_euclideanMinimumAt_lt_and_gt_imaginaryQuadratic`,
  `PaperLib.NumberField.secondEuclideanMinimum_imaginaryQuadratic_eq`: non-isolation $M_2(K) = M(K)$
  for all squarefree $m < 0$.

## References

* G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the
  Theory of Numbers* (2008), 6th ed., Oxford University Press, Chapter XIV (§§14.6–14.8),
  ISBN 978-0-19-921986-5.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory* (1990), 2nd ed.,
  Graduate Texts in Mathematics 84, Springer-Verlag, New York, ISBN 0-387-97329-X,
  doi:10.1007/978-1-4757-2103-4.
* H. Cohen, *A Course in Computational Algebraic Number Theory* (1993), Graduate Texts in
  Mathematics 138, Springer-Verlag, Berlin, doi:10.1007/978-3-662-02945-9.
* J. Neukirch, *Algebraic Number Theory* (1999), Grundlehren der mathematischen Wissenschaften
  322, Springer-Verlag, Berlin, Chapter I, ISBN 3-540-65399-6, doi:10.1007/978-3-662-03983-0.

## Tags

imaginary quadratic field, Euclidean minimum, norm-Euclidean field, non-isolation
-/

public section

open _root_.NumberField (IsNormEuclidean RingOfIntegers euclideanMinimum euclideanMinimumAt
  euclideanMinimumAt_le_abs_norm_sub euclideanMinimumAt_le_euclideanMinimum
  euclideanMinimumAt_sub_int euclideanMinimum_le_iff
  isNormEuclidean_iff_forall_euclideanMinimumAt_lt_one isNormEuclidean_of_euclideanMinimum_lt_one
  le_euclideanMinimumAt_iff)
open scoped NumberField ENNReal

namespace PaperLib.NumberField

/-! ### Formula for the Euclidean Minimum and Second Euclidean Minimum -/

/-- Exact rational value of the norm-Euclidean minimum $M(\mathbb{Q}(\sqrt{m}))$ for squarefree
$m < 0$: $(1 - m) / 4$ when $m \not\equiv 1 \pmod 4$, and $(1 - m)^2 / (-16 m)$ when
$m \equiv 1 \pmod 4$. -/
@[expose]
noncomputable def imaginaryQuadraticMinVal (m : ℤ) : ℝ :=
  if m % 4 = 1 then (1 - (m : ℝ)) ^ 2 / (-16 * (m : ℝ)) else (1 - (m : ℝ)) / 4

/-- Definitional formula for `PaperLib.NumberField.imaginaryQuadraticMinVal`. -/
lemma imaginaryQuadraticMinVal_def (m : ℤ) :
    imaginaryQuadraticMinVal m =
      if m % 4 = 1 then (1 - (m : ℝ)) ^ 2 / (-16 * (m : ℝ)) else (1 - (m : ℝ)) / 4 :=
  rfl

/-- Evaluation of `imaginaryQuadraticMinVal` when `m % 4 = 1`. -/
@[simp]
theorem imaginaryQuadraticMinVal_of_mod_four_eq_one {m : ℤ} (hd4 : m % 4 = 1) :
    imaginaryQuadraticMinVal m = (1 - (m : ℝ)) ^ 2 / (-16 * (m : ℝ)) := by
  simp only [imaginaryQuadraticMinVal_def, hd4, ↓reduceIte]

/-- Evaluation of `imaginaryQuadraticMinVal` when `m % 4 ≠ 1`. -/
theorem imaginaryQuadraticMinVal_of_mod_four_ne_one {m : ℤ} (hd4 : m % 4 ≠ 1) :
    imaginaryQuadraticMinVal m = (1 - (m : ℝ)) / 4 := by
  simp only [imaginaryQuadraticMinVal_def, hd4, ↓reduceIte]

/-- Positivity of `imaginaryQuadraticMinVal m` for every negative integer `m < 0`. -/
theorem imaginaryQuadraticMinVal_pos {m : ℤ} (hm : m < 0) :
    0 < imaginaryQuadraticMinVal m := by
  have hmR : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
  by_cases hd4 : m % 4 = 1
  · rw [imaginaryQuadraticMinVal_of_mod_four_eq_one hd4]
    exact div_pos (by nlinarith) (by linarith)
  · rw [imaginaryQuadraticMinVal_of_mod_four_ne_one hd4]
    linarith

/-- The **second global Euclidean minimum** $M_2(K) \in \mathbb{R}_{\ge 0}^\infty$ of a field $K$
over $\mathbb{Q}$, defined as the supremum of $M(K, \xi)$ over all points $\xi \in K$ where the
first Euclidean minimum $M(K)$ is not attained ($\mathrm{ENNReal.ofReal}(M(K, \xi)) < M(K)$). -/
@[expose]
noncomputable def secondEuclideanMinimum (K : Type*) [Field K] [Algebra ℚ K] : ℝ≥0∞ :=
  ⨆ (ξ : K) (_ : ENNReal.ofReal (euclideanMinimumAt K ξ) < euclideanMinimum K),
    ENNReal.ofReal (euclideanMinimumAt K ξ)

/-- Definitional formula for `PaperLib.NumberField.secondEuclideanMinimum`. -/
lemma secondEuclideanMinimum_def (K : Type*) [Field K] [Algebra ℚ K] :
    secondEuclideanMinimum K =
      ⨆ (ξ : K) (_ : ENNReal.ofReal (euclideanMinimumAt K ξ) < euclideanMinimum K),
        ENNReal.ofReal (euclideanMinimumAt K ξ) :=
  rfl

/-- For every field $K$ over $\mathbb{Q}$, $M_2(K) \le M(K)$. -/
theorem secondEuclideanMinimum_le (K : Type*) [Field K] [Algebra ℚ K] :
    secondEuclideanMinimum K ≤ euclideanMinimum K :=
  iSup₂_le fun ξ _ ↦ euclideanMinimumAt_le_euclideanMinimum ξ

section SecondMinimumAPI

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Any point `ξ : K` strictly below `euclideanMinimum K` bounds `secondEuclideanMinimum K` from
below. -/
theorem euclideanMinimumAt_le_secondEuclideanMinimum {ξ : K}
    (hξ : ENNReal.ofReal (euclideanMinimumAt K ξ) < euclideanMinimum K) :
    ENNReal.ofReal (euclideanMinimumAt K ξ) ≤ secondEuclideanMinimum K :=
  le_iSup₂ (f := fun (x : K)
    (_ : ENNReal.ofReal (euclideanMinimumAt K x) < euclideanMinimum K) ↦
    ENNReal.ofReal (euclideanMinimumAt K x)) ξ hξ

/-- Upper-bound characterization of `secondEuclideanMinimum`. -/
theorem secondEuclideanMinimum_le_iff {c : ℝ≥0∞} :
    secondEuclideanMinimum K ≤ c ↔
      ∀ ξ : K, ENNReal.ofReal (euclideanMinimumAt K ξ) < euclideanMinimum K →
        ENNReal.ofReal (euclideanMinimumAt K ξ) ≤ c := by
  rw [secondEuclideanMinimum_def, iSup₂_le_iff]

/-- Lower-bound characterization of `secondEuclideanMinimum`. -/
theorem le_secondEuclideanMinimum_iff {c : ℝ≥0∞} :
    c ≤ secondEuclideanMinimum K ↔
      ∀ b < c, ∃ ξ : K,
        ENNReal.ofReal (euclideanMinimumAt K ξ) < euclideanMinimum K ∧
          b < ENNReal.ofReal (euclideanMinimumAt K ξ) := by
  rw [secondEuclideanMinimum_def]
  constructor
  · intro hc b hb
    by_contra h
    push Not at h
    have hle : (⨆ (ξ : K) (_ : ENNReal.ofReal (euclideanMinimumAt K ξ) < euclideanMinimum K),
        ENNReal.ofReal (euclideanMinimumAt K ξ)) ≤ b :=
      iSup₂_le h
    exact not_lt_of_ge (hc.trans hle) hb
  · intro h
    refine le_of_forall_lt fun b hb ↦ ?_
    obtain ⟨ξ, hξ_lt, hξ_gt⟩ := h b hb
    exact hξ_gt.trans_le (le_iSup₂ (f := fun (x : K)
      (_ : ENNReal.ofReal (euclideanMinimumAt K x) < euclideanMinimum K) ↦
      ENNReal.ofReal (euclideanMinimumAt K x)) ξ hξ_lt)

end SecondMinimumAPI

/-! ### Exact Evaluation for Imaginary Quadratic Fields -/

section Evaluation

private lemma abs_norm_quadratic_eq {m : ℤ} (hm : m < 0)
    (z : QuadraticAlgebra ℚ (m : ℚ) 0) :
    |(Algebra.norm ℚ z : ℝ)| = (z.re : ℝ) ^ 2 - (m : ℝ) * (z.im : ℝ) ^ 2 := by
  rw [Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]
  have hval : ((z.re * z.re + 0 * z.re * z.im - (m : ℚ) * z.im * z.im : ℚ) : ℝ) =
      (z.re : ℝ) ^ 2 - (m : ℝ) * (z.im : ℝ) ^ 2 := by
    push_cast
    ring
  rw [hval, abs_of_nonneg]
  have hmR : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
  nlinarith [sq_nonneg (z.re : ℝ), sq_nonneg (z.im : ℝ)]

private lemma one_le_sq_two_mul_add_one (a : ℤ) : (1 : ℝ) ≤ (2 * (a : ℝ) + 1) ^ 2 := by
  have hne : 2 * a + 1 ≠ 0 := by omega
  have habs : (1 : ℤ) ≤ |2 * a + 1| := Int.one_le_abs hne
  have hsq : (1 : ℤ) ≤ (2 * a + 1) ^ 2 := by nlinarith [sq_abs (2 * a + 1)]
  exact_mod_cast hsq

private lemma one_le_sq_one_sub_two_mul (a : ℤ) : (1 : ℝ) ≤ (1 - 2 * (a : ℝ)) ^ 2 := by
  simpa only [Int.cast_neg, mul_neg, sub_eq_add_neg, add_comm] using
    one_le_sq_two_mul_add_one (-a)

private lemma abs_rat_sub_round_le_half (x : ℚ) :
    |((x - (round x : ℚ) : ℚ) : ℝ)| ≤ 1 / 2 := by
  have hq : |x - (round x : ℚ)| ≤ 1 / 2 := abs_sub_round x
  have hR : ((|x - (round x : ℚ)| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hq
  simpa [Rat.cast_abs] using hR

private lemma sq_rat_sub_round_le_quarter (x : ℚ) :
    ((x - (round x : ℚ) : ℚ) : ℝ) ^ 2 ≤ 1 / 4 := by
  rw [Rat.cast_sub, Rat.cast_intCast]
  have hle := abs_le.mp (abs_rat_sub_round_le_half x)
  rw [Rat.cast_sub, Rat.cast_intCast] at hle
  nlinarith

private lemma sq_rat_sub_sign_half (q : ℚ) :
    (((q - ((if 0 ≤ q then (1 : ℤ) else -1 : ℤ) : ℚ) / 2 : ℚ) : ℝ)) ^ 2 =
      (1 / 2 - |(q : ℝ)|) ^ 2 := by
  by_cases h0 : 0 ≤ q
  · have h0R : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.mpr h0
    simp only [h0, ↓reduceIte, Int.cast_one, Rat.cast_sub, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat, abs_of_nonneg h0R]
    ring
  · have h0R : (q : ℝ) ≤ 0 := Rat.cast_nonpos.mpr (le_of_not_ge h0)
    simp only [h0, ↓reduceIte, Int.cast_neg, Int.cast_one, Rat.cast_sub, Rat.cast_div,
      Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, abs_of_nonpos h0R]
    ring

private lemma exists_pos_rat_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℚ, 0 < (ε : ℝ) ∧ (ε : ℝ) < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  refine ⟨1 / ((n : ℚ) + 4), ?_, ?_⟩
  · positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) + 4 := by positivity
    have h1 : 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat]
    rw [div_lt_iff₀ hn_pos]
    linarith

private lemma quad_poly_le {D r s : ℝ} (hD : 0 < D) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2)
    (hs0 : 0 ≤ s) (hlin : r + D * s ≤ (1 + D) / 4) :
    r ^ 2 + D * s ^ 2 ≤ (1 + D) ^ 2 / (16 * D) := by
  rw [le_div_iff₀ (by linarith)]
  have hid : (1 + D) ^ 2 - (r ^ 2 + D * s ^ 2) * (16 * D) =
      ((1 + D - 4 * r) ^ 2 - (4 * D * s) ^ 2) + 8 * r * (1 - 2 * r) * (1 + D) := by ring
  have h4 : 4 * D * s ≤ 1 + D - 4 * r := by linarith
  have h4_pos : 0 ≤ 4 * D * s := by positivity
  have h4_sq : (4 * D * s) ^ 2 ≤ (1 + D - 4 * r) ^ 2 := by nlinarith
  have hterm2 : 0 ≤ 8 * r * (1 - 2 * r) * (1 + D) := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr0) (by linarith)) (by linarith)
  linarith

private lemma quad_crit_lower_bound {D : ℝ} (hD3 : 3 ≤ D) (a b : ℤ) :
    (1 + D) ^ 2 / (16 * D) ≤
      ((a : ℝ) + (b : ℝ) / 2) ^ 2 + D * ((1 + D) / (4 * D) - (b : ℝ) / 2) ^ 2 := by
  have hD_pos : 0 < D := by linarith
  rw [div_le_iff₀ (by linarith)]
  by_cases hb0 : b = 0
  · rw [hb0, Int.cast_zero]
    have hsimp : (((a : ℝ) + 0 / 2) ^ 2 + D * ((1 + D) / (4 * D) - 0 / 2) ^ 2) * (16 * D) =
        16 * D * (a : ℝ) ^ 2 + (1 + D) ^ 2 := by
      field_simp [hD_pos.ne']
      ring
    rw [hsimp]
    nlinarith [sq_nonneg (a : ℝ)]
  by_cases hb1 : b = 1
  · rw [hb1, Int.cast_one]
    have hodd : (1 : ℝ) ≤ (2 * (a : ℝ) + 1) ^ 2 := one_le_sq_two_mul_add_one a
    have hsimp : (((a : ℝ) + 1 / 2) ^ 2 + D * ((1 + D) / (4 * D) - 1 / 2) ^ 2) * (16 * D) =
        4 * D * (2 * (a : ℝ) + 1) ^ 2 + (D - 1) ^ 2 := by
      field_simp [hD_pos.ne']
      ring
    rw [hsimp]
    nlinarith
  have hb_cases : b ≤ -1 ∨ 2 ≤ b := by omega
  have hsq : ((1 + D) / (4 * D)) ^ 2 ≤ ((1 + D) / (4 * D) - (b : ℝ) / 2) ^ 2 := by
    have hpos1 : 0 ≤ (1 + D) / (4 * D) := by positivity
    rcases hb_cases with hneg | hge2
    · have hbR : (b : ℝ) ≤ -1 := by exact_mod_cast hneg
      have hdiff : (1 + D) / (4 * D) ≤ (1 + D) / (4 * D) - (b : ℝ) / 2 := by linarith
      nlinarith
    · have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hge2
      have hdiff : (1 + D) / (4 * D) ≤ (b : ℝ) / 2 - (1 + D) / (4 * D) := by
        rw [le_sub_iff_add_le]
        have hadd : (1 + D) / (4 * D) + (1 + D) / (4 * D) = (1 + D) / (2 * D) := by ring
        rw [hadd, div_le_iff₀ (by linarith)]
        nlinarith
      nlinarith
  have hprod : (1 + D) ^ 2 = D * ((1 + D) / (4 * D)) ^ 2 * (16 * D) := by
    field_simp [hD_pos.ne']
    ring
  have hmul1 : D * ((1 + D) / (4 * D)) ^ 2 ≤ D * ((1 + D) / (4 * D) - (b : ℝ) / 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hD_pos.le
  have hmul2 : D * ((1 + D) / (4 * D)) ^ 2 * (16 * D) ≤
      (((a : ℝ) + (b : ℝ) / 2) ^ 2 + D * ((1 + D) / (4 * D) - (b : ℝ) / 2) ^ 2) * (16 * D) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith [sq_nonneg ((a : ℝ) + (b : ℝ) / 2)]
  linarith

private lemma quad_subcrit_lower_bound {D s ε : ℝ} (hD3 : 3 ≤ D) (hε0 : 0 < ε)
    (hε1 : ε < (1 + D) / (8 * D)) (hs : s = (1 + D) / (4 * D) - ε) (a b : ℤ) :
    D * s ^ 2 ≤ ((a : ℝ) + (b : ℝ) / 2) ^ 2 + D * (s - (b : ℝ) / 2) ^ 2 := by
  have hD_pos : 0 < D := by linarith
  have hs_pos : 0 < s := by
    have hhalf : (1 + D) / (8 * D) < (1 + D) / (4 * D) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hs_lt : s < (1 + D) / (4 * D) := by linarith
  by_cases hb0 : b = 0
  · rw [hb0, Int.cast_zero]
    have hzero : s - 0 / 2 = s := by ring
    rw [hzero]
    linarith [sq_nonneg ((a : ℝ) + 0 / 2)]
  by_cases hb1 : b = 1
  · rw [hb1, Int.cast_one]
    have hodd : (1 : ℝ) ≤ (2 * (a : ℝ) + 1) ^ 2 := one_le_sq_two_mul_add_one a
    have h14 : (1 : ℝ) / 4 ≤ ((a : ℝ) + 1 / 2) ^ 2 := by nlinarith
    have hsub_eq : 1 / 2 - (1 + D) / (4 * D) = (D - 1) / (4 * D) := by
      field_simp [hD_pos.ne']
      ring
    have hsub_le : (D - 1) / (4 * D) ≤ 1 / 2 - s := by linarith
    have hd1_nonneg : 0 ≤ (D - 1) / (4 * D) := div_nonneg (by linarith) (by positivity)
    have hsq1 : ((D - 1) / (4 * D)) ^ 2 ≤ (s - 1 / 2) ^ 2 := by nlinarith
    have hmul1 : D * ((D - 1) / (4 * D)) ^ 2 ≤ D * (s - 1 / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq1 hD_pos.le
    have h4 : (1 : ℝ) / 4 + D * ((D - 1) / (4 * D)) ^ 2 = (1 + D) ^ 2 / (16 * D) := by
      field_simp [hD_pos.ne']
      ring
    have htop : D * ((1 + D) / (4 * D)) ^ 2 = (1 + D) ^ 2 / (16 * D) := by
      field_simp [hD_pos.ne']
      ring
    have hs_sq : s ^ 2 ≤ ((1 + D) / (4 * D)) ^ 2 := by nlinarith
    have hlt_s : D * s ^ 2 ≤ (1 + D) ^ 2 / (16 * D) := by
      rw [← htop]
      exact mul_le_mul_of_nonneg_left hs_sq hD_pos.le
    linarith
  have hb_cases : b ≤ -1 ∨ 2 ≤ b := by omega
  have hs_sq_le : s ^ 2 ≤ (s - (b : ℝ) / 2) ^ 2 := by
    rcases hb_cases with hneg | hge2
    · have hbR : (b : ℝ) ≤ -1 := by exact_mod_cast hneg
      have hdiff : s ≤ s - (b : ℝ) / 2 := by linarith
      nlinarith
    · have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hge2
      have hlt12 : (1 + D) / (4 * D) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hdiff : s ≤ (b : ℝ) / 2 - s := by linarith
      nlinarith
  have hmul : D * s ^ 2 ≤ D * (s - (b : ℝ) / 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hs_sq_le hD_pos.le
  linarith [sq_nonneg ((a : ℝ) + (b : ℝ) / 2)]

private lemma quad_subcrit_bounds {D M b ε s : ℝ} (hD3 : 3 ≤ D)
    (hM : M = (1 + D) ^ 2 / (16 * D)) (hε0 : 0 < ε) (hε1 : ε < (1 + D) / (8 * D))
    (hε2 : ε < (M - max b 0) / (2 * (1 + D))) (hs : s = (1 + D) / (4 * D) - ε) :
    b < D * s ^ 2 ∧ D * s ^ 2 < M := by
  have hD_pos : 0 < D := by linarith
  have hs_pos : 0 < s := by
    have hhalf : (1 + D) / (8 * D) < (1 + D) / (4 * D) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  refine ⟨?_, ?_⟩
  · have hdiff : M - D * s ^ 2 = ε * ((1 + D) / 2 - D * ε) := by
      rw [hM, hs]
      field_simp [hD_pos.ne']
      ring
    have h1 : (1 + D) / 2 - D * ε < 2 * (1 + D) := by nlinarith
    have h2 : ε * (2 * (1 + D)) < M - max b 0 := (lt_div_iff₀ (by positivity)).mp hε2
    have hup : M - D * s ^ 2 < M - max b 0 := by
      rw [hdiff]
      nlinarith
    linarith [le_max_left b 0]
  · rw [hM]
    have hs_lt : s < (1 + D) / (4 * D) := by linarith
    have hs_sq : s ^ 2 < ((1 + D) / (4 * D)) ^ 2 := by nlinarith
    have hEq : D * ((1 + D) / (4 * D)) ^ 2 = (1 + D) ^ 2 / (16 * D) := by
      field_simp [hD_pos.ne']
      ring
    rw [← hEq]
    exact mul_lt_mul_of_pos_left hs_sq hD_pos

section ModFourNeOne

variable {m : ℤ} [Fact (¬ IsSquare m)]

/-- Pointwise upper bound $M(\mathbb{Q}(\sqrt{m}), \xi) \le (1 - m) / 4$ for squarefree $m < 0$
with $m \not\equiv 1 \pmod 4$. -/
theorem euclideanMinimumAt_imaginaryQuadratic_le_of_mod_four_ne_one
    (hsf : Squarefree m) (hm : m < 0) (hd4 : m % 4 ≠ 1)
    (ξ : QuadraticAlgebra ℚ (m : ℚ) 0) :
    euclideanMinimumAt (QuadraticAlgebra ℚ (m : ℚ) 0) ξ ≤ (1 - (m : ℝ)) / 4 := by
  let a : ℤ := round ξ.re
  let b : ℤ := round ξ.im
  let γ : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0) :=
    (QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm ⟨a, b⟩
  refine (euclideanMinimumAt_le_abs_norm_sub _ ξ γ).trans ?_
  rw [abs_norm_quadratic_eq hm, QuadraticAlgebra.ringOfIntegersEquiv_symm_apply_coe]
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
  have ha2 : ((ξ.re - (a : ℚ) : ℚ) : ℝ) ^ 2 ≤ 1 / 4 := sq_rat_sub_round_le_quarter ξ.re
  have hb2 : ((ξ.im - (b : ℚ) : ℚ) : ℝ) ^ 2 ≤ 1 / 4 := sq_rat_sub_round_le_quarter ξ.im
  have hmR : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
  nlinarith

/-- Exact evaluation $M(\mathbb{Q}(\sqrt{m}), (1 + \sqrt{m})/2) = (1 - m) / 4$ for squarefree
$m < 0$ with $m \not\equiv 1 \pmod 4$. -/
theorem euclideanMinimumAt_imaginaryQuadratic_half_of_mod_four_ne_one
    (hsf : Squarefree m) (hm : m < 0) (hd4 : m % 4 ≠ 1) :
    euclideanMinimumAt (QuadraticAlgebra ℚ (m : ℚ) 0) ⟨1 / 2, 1 / 2⟩ = (1 - (m : ℝ)) / 4 := by
  apply le_antisymm
    (euclideanMinimumAt_imaginaryQuadratic_le_of_mod_four_ne_one hsf hm hd4 ⟨1 / 2, 1 / 2⟩)
  rw [le_euclideanMinimumAt_iff]
  intro γ
  let z := QuadraticAlgebra.ringOfIntegersEquiv hsf hd4 γ
  have hγ : γ = (QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm z :=
    ((QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm_apply_apply γ).symm
  rw [hγ, abs_norm_quadratic_eq hm, QuadraticAlgebra.ringOfIntegersEquiv_symm_apply_coe]
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
  have hre1 : (1 : ℝ) ≤ (1 - 2 * (z.re : ℝ)) ^ 2 := one_le_sq_one_sub_two_mul z.re
  have him1 : (1 : ℝ) ≤ (1 - 2 * (z.im : ℝ)) ^ 2 := one_le_sq_one_sub_two_mul z.im
  have hre_term : (((1 / 2 - (z.re : ℚ) : ℚ) : ℝ)) ^ 2 = (1 - 2 * (z.re : ℝ)) ^ 2 / 4 := by
    push_cast
    ring
  have him_term : (((1 / 2 - (z.im : ℚ) : ℚ) : ℝ)) ^ 2 = (1 - 2 * (z.im : ℝ)) ^ 2 / 4 := by
    push_cast
    ring
  rw [hre_term, him_term]
  clear hγ
  have hmR : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
  nlinarith

/-- Exact global Euclidean minimum $M(\mathbb{Q}(\sqrt{m})) = (1 - m) / 4$ for squarefree $m < 0$
with $m \not\equiv 1 \pmod 4$. -/
theorem euclideanMinimum_imaginaryQuadratic_of_mod_four_ne_one
    (hsf : Squarefree m) (hm : m < 0) (hd4 : m % 4 ≠ 1) :
    euclideanMinimum (QuadraticAlgebra ℚ (m : ℚ) 0) = ENNReal.ofReal ((1 - (m : ℝ)) / 4) := by
  apply le_antisymm
  · rw [euclideanMinimum_le_iff]
    exact fun ξ ↦ ENNReal.ofReal_le_ofReal
      (euclideanMinimumAt_imaginaryQuadratic_le_of_mod_four_ne_one hsf hm hd4 ξ)
  · rw [← euclideanMinimumAt_imaginaryQuadratic_half_of_mod_four_ne_one hsf hm hd4]
    exact euclideanMinimumAt_le_euclideanMinimum (K := QuadraticAlgebra ℚ (m : ℚ) 0) ⟨1 / 2, 1 / 2⟩

end ModFourNeOne

section ModFourEqOne

variable {m : ℤ} [Fact (¬ IsSquare m)]

/-- Pointwise upper bound $M(\mathbb{Q}(\sqrt{m}), \xi) \le (1 - m)^2 / (-16 m)$ for squarefree
$m < 0$ with $m \equiv 1 \pmod 4$. -/
theorem euclideanMinimumAt_imaginaryQuadratic_le_of_mod_four_eq_one
    (hsf : Squarefree m) (hm : m < 0) (hd4 : m % 4 = 1)
    (ξ : QuadraticAlgebra ℚ (m : ℚ) 0) :
    euclideanMinimumAt (QuadraticAlgebra ℚ (m : ℚ) 0) ξ ≤
      (1 - (m : ℝ)) ^ 2 / (-16 * (m : ℝ)) := by
  -- Step 1: Translate `ξ` by an integer lattice point `j + k√m ∈ 𝒪_K` into `[-1/2, 1/2]²`.
  let j : ℤ := round ξ.re
  let k : ℤ := round ξ.im
  let γ₀ : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0) :=
    (QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).symm ⟨j - k, 2 * k⟩
  have hγ₀_coe : (γ₀ : QuadraticAlgebra ℚ (m : ℚ) 0) = ⟨j, k⟩ := by
    rw [QuadraticAlgebra.ringOfIntegersEquivHalf_symm_apply_coe]
    ext <;> push_cast <;> ring
  let ξ₁ : QuadraticAlgebra ℚ (m : ℚ) 0 := ξ - (γ₀ : QuadraticAlgebra ℚ (m : ℚ) 0)
  have hshift : euclideanMinimumAt (QuadraticAlgebra ℚ (m : ℚ) 0) ξ =
      euclideanMinimumAt (QuadraticAlgebra ℚ (m : ℚ) 0) ξ₁ :=
    (euclideanMinimumAt_sub_int _ ξ γ₀).symm
  rw [hshift]
  have hr₁_le : |(ξ₁.re : ℝ)| ≤ 1 / 2 := by
    have hre : ξ₁.re = ξ.re - (j : ℚ) := by simp only [ξ₁, hγ₀_coe, QuadraticAlgebra.re_sub]
    rw [hre]
    exact abs_rat_sub_round_le_half ξ.re
  have hs₁_le : |(ξ₁.im : ℝ)| ≤ 1 / 2 := by
    have him : ξ₁.im = ξ.im - (k : ℚ) := by simp only [ξ₁, hγ₀_coe, QuadraticAlgebra.im_sub]
    rw [him]
    exact abs_rat_sub_round_le_half ξ.im
  let D : ℝ := -(m : ℝ)
  have hD_pos : 0 < D := neg_pos.mpr (Int.cast_lt_zero.mpr hm)
  have htarget_eq : (1 - (m : ℝ)) ^ 2 / (-16 * (m : ℝ)) = (1 + D) ^ 2 / (16 * D) := by
    dsimp only [D]
    ring
  rw [htarget_eq]
  let r : ℝ := |(ξ₁.re : ℝ)|
  let s : ℝ := |(ξ₁.im : ℝ)|
  have hr0 : 0 ≤ r := abs_nonneg _
  have hs0 : 0 ≤ s := abs_nonneg _
  -- Step 2: If `r + D * s ≤ (1 + D) / 4`, use `γ = 0`; otherwise shift to a half-integer corner.
  by_cases hlin : r + D * s ≤ (1 + D) / 4
  · refine (euclideanMinimumAt_le_abs_norm_sub _ ξ₁ 0).trans ?_
    rw [RingOfIntegers.coe_eq_algebraMap, map_zero, sub_zero, abs_norm_quadratic_eq hm]
    have hsq : (ξ₁.re : ℝ) ^ 2 - (m : ℝ) * (ξ₁.im : ℝ) ^ 2 = r ^ 2 + D * s ^ 2 := by
      dsimp only [r, s, D]
      rw [sq_abs, sq_abs]
      ring
    rw [hsq]
    exact quad_poly_le hD_pos hr0 hr₁_le hs0 hlin
  · push Not at hlin
    let a_s : ℤ := if 0 ≤ ξ₁.re then 1 else -1
    let b_s : ℤ := if 0 ≤ ξ₁.im then 1 else -1
    have hpar : (a_s - b_s) % 2 = 0 := by
      dsimp only [a_s, b_s]
      split_ifs <;> decide
    let γ₁ : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0) :=
      (QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).symm ⟨(a_s - b_s) / 2, b_s⟩
    have hγ₁_coe : (γ₁ : QuadraticAlgebra ℚ (m : ℚ) 0) = ⟨(a_s : ℚ) / 2, (b_s : ℚ) / 2⟩ := by
      rw [QuadraticAlgebra.ringOfIntegersEquivHalf_symm_apply_coe]
      have hdiv : 2 * ((a_s - b_s) / 2) = a_s - b_s :=
        Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hpar)
      have hdivQ : (((a_s - b_s) / 2 : ℤ) : ℚ) + (b_s : ℚ) / 2 = (a_s : ℚ) / 2 := by
        have hQ : (2 : ℚ) * (((a_s - b_s) / 2 : ℤ) : ℚ) = (a_s : ℚ) - (b_s : ℚ) := by
          exact_mod_cast hdiv
        linarith
      ext
      · exact hdivQ
      · rfl
    refine (euclideanMinimumAt_le_abs_norm_sub _ ξ₁ γ₁).trans ?_
    rw [abs_norm_quadratic_eq hm, hγ₁_coe]
    simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
    rw [sq_rat_sub_sign_half ξ₁.re, sq_rat_sub_sign_half ξ₁.im]
    have hD_eq : (1 / 2 - r) ^ 2 - (m : ℝ) * (1 / 2 - s) ^ 2 =
        (1 / 2 - r) ^ 2 + D * (1 / 2 - s) ^ 2 := by
      dsimp only [D, r, s]
      ring
    rw [hD_eq]
    have hr'0 : 0 ≤ 1 / 2 - r := sub_nonneg.mpr hr₁_le
    have hr'1 : 1 / 2 - r ≤ 1 / 2 := sub_le_self _ hr0
    have hs'0 : 0 ≤ 1 / 2 - s := sub_nonneg.mpr hs₁_le
    have hlin' : (1 / 2 - r) + D * (1 / 2 - s) ≤ (1 + D) / 4 := by
      have hid_lin : (1 / 2 - r) + D * (1 / 2 - s) = (1 + D) / 2 - (r + D * s) := by ring
      rw [hid_lin, sub_le_iff_le_add']
      have hsum : (1 + D) / 2 = (1 + D) / 4 + (1 + D) / 4 := by ring
      rw [hsum]
      exact add_le_add_left hlin.le ((1 + D) / 4)
    exact quad_poly_le hD_pos hr'0 hr'1 hs'0 hlin'

/-- Exact evaluation $M(\mathbb{Q}(\sqrt{m}), \frac{(1 - m)\sqrt{m}}{-4m}) =
\frac{(1 - m)^2}{-16m}$ for squarefree $m < 0$ with $m \equiv 1 \pmod 4$. -/
theorem euclideanMinimumAt_imaginaryQuadratic_crit_of_mod_four_eq_one
    (hsf : Squarefree m) (hm : m < 0) (hd4 : m % 4 = 1) :
    euclideanMinimumAt (QuadraticAlgebra ℚ (m : ℚ) 0) ⟨0, (1 - (m : ℚ)) / (-4 * (m : ℚ))⟩ =
      (1 - (m : ℝ)) ^ 2 / (-16 * (m : ℝ)) := by
  apply le_antisymm
    (euclideanMinimumAt_imaginaryQuadratic_le_of_mod_four_eq_one hsf hm hd4 _)
  rw [le_euclideanMinimumAt_iff]
  intro γ
  have hm3 : m ≤ -3 := by omega
  let D : ℝ := -(m : ℝ)
  have hD3 : (3 : ℝ) ≤ D := by
    dsimp only [D]
    exact_mod_cast (show (3 : ℤ) ≤ -m by omega)
  let z := QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4 γ
  have hγ : γ = (QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).symm z :=
    ((QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).symm_apply_apply γ).symm
  rw [hγ, abs_norm_quadratic_eq hm, QuadraticAlgebra.ringOfIntegersEquivHalf_symm_apply_coe]
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
  have hgoal_eq : (1 - (m : ℝ)) ^ 2 / (-16 * (m : ℝ)) = (1 + D) ^ 2 / (16 * D) := by
    dsimp only [D]
    ring
  have hrhs_eq : (((0 - ((z.re : ℚ) + (z.im : ℚ) / 2) : ℚ) : ℝ)) ^ 2 -
      (m : ℝ) * ((((1 - (m : ℚ)) / (-4 * (m : ℚ)) - (z.im : ℚ) / 2 : ℚ) : ℝ)) ^ 2 =
        ((z.re : ℝ) + (z.im : ℝ) / 2) ^ 2 +
          D * ((1 + D) / (4 * D) - (z.im : ℝ) / 2) ^ 2 := by
    simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_neg,
      Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast, D]
    ring
  rw [hgoal_eq, hrhs_eq]
  exact quad_crit_lower_bound hD3 z.re z.im

/-- Exact global Euclidean minimum $M(\mathbb{Q}(\sqrt{m})) = (1 - m)^2 / (-16 m)$ for squarefree
$m < 0$ with $m \equiv 1 \pmod 4$. -/
theorem euclideanMinimum_imaginaryQuadratic_of_mod_four_eq_one
    (hsf : Squarefree m) (hm : m < 0) (hd4 : m % 4 = 1) :
    euclideanMinimum (QuadraticAlgebra ℚ (m : ℚ) 0) =
      ENNReal.ofReal ((1 - (m : ℝ)) ^ 2 / (-16 * (m : ℝ))) := by
  apply le_antisymm
  · rw [euclideanMinimum_le_iff]
    exact fun ξ ↦ ENNReal.ofReal_le_ofReal
      (euclideanMinimumAt_imaginaryQuadratic_le_of_mod_four_eq_one hsf hm hd4 ξ)
  · rw [← euclideanMinimumAt_imaginaryQuadratic_crit_of_mod_four_eq_one hsf hm hd4]
    exact euclideanMinimumAt_le_euclideanMinimum
      (K := QuadraticAlgebra ℚ (m : ℚ) 0) ⟨0, (1 - (m : ℚ)) / (-4 * (m : ℚ))⟩

end ModFourEqOne

/-- **Unified Formula for Imaginary Quadratic Euclidean Minima**: for every squarefree $m < 0$,
`euclideanMinimum (QuadraticAlgebra ℚ (m : ℚ) 0) = ENNReal.ofReal (imaginaryQuadraticMinVal m)`. -/
theorem euclideanMinimum_imaginaryQuadratic {m : ℤ} [Fact (¬ IsSquare m)]
    (hsf : Squarefree m) (hm : m < 0) :
    euclideanMinimum (QuadraticAlgebra ℚ (m : ℚ) 0) =
      ENNReal.ofReal (imaginaryQuadraticMinVal m) := by
  by_cases hd4 : m % 4 = 1
  · rw [imaginaryQuadraticMinVal_of_mod_four_eq_one hd4]
    exact euclideanMinimum_imaginaryQuadratic_of_mod_four_eq_one hsf hm hd4
  · rw [imaginaryQuadraticMinVal_of_mod_four_ne_one hd4]
    exact euclideanMinimum_imaginaryQuadratic_of_mod_four_ne_one hsf hm hd4

end Evaluation

/-! ### Norm-Euclidean Classification and Non-Isolation -/

section ClassificationAndNonIsolation

variable {m : ℤ} [Fact (¬ IsSquare m)]

/-- An imaginary quadratic field $\mathbb{Q}(\sqrt{m})$ ($m < 0$ squarefree) is norm-Euclidean if
and only if $m \in \{-1, -2, -3, -7, -11\}$. -/
theorem isNormEuclidean_imaginaryQuadratic_iff (hsf : Squarefree m) (hm : m < 0) :
    IsNormEuclidean (QuadraticAlgebra ℚ (m : ℚ) 0) ↔
      m ∈ ({-1, -2, -3, -7, -11} : Finset ℤ) := by
  constructor
  · intro hEuc
    rw [isNormEuclidean_iff_forall_euclideanMinimumAt_lt_one] at hEuc
    by_cases hd4 : m % 4 = 1
    · have hlt := hEuc ⟨0, (1 - (m : ℚ)) / (-4 * (m : ℚ))⟩
      rw [euclideanMinimumAt_imaginaryQuadratic_crit_of_mod_four_eq_one hsf hm hd4] at hlt
      have hm_pos : (0 : ℝ) < -16 * (m : ℝ) := by
        have hmR : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
        linarith
      rw [div_lt_one hm_pos] at hlt
      have hm_gt : -15 < m := by
        by_contra hle
        push Not at hle
        have hleR : (m : ℝ) ≤ -15 := by exact_mod_cast hle
        nlinarith
      have hcases : m = -3 ∨ m = -7 ∨ m = -11 := by omega
      rcases hcases with rfl | rfl | rfl <;> decide
    · have hlt := hEuc ⟨1 / 2, 1 / 2⟩
      rw [euclideanMinimumAt_imaginaryQuadratic_half_of_mod_four_ne_one hsf hm hd4] at hlt
      have hm_gt : -3 < m := by
        by_contra hle
        push Not at hle
        have hleR : (m : ℝ) ≤ -3 := by exact_mod_cast hle
        linarith
      have hcases : m = -1 ∨ m = -2 := by omega
      rcases hcases with rfl | rfl <;> decide
  · intro hmem
    apply isNormEuclidean_of_euclideanMinimum_lt_one
    rw [euclideanMinimum_imaginaryQuadratic hsf hm, ← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_
    rw [imaginaryQuadraticMinVal_def]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- **Arbitrarily Close Strict Sub-Maxima (Non-Isolation)**: for every squarefree $m < 0$ and every
$b < \mathrm{imaginaryQuadraticMinVal}\, m$, there exists $\xi \in \mathbb{Q}(\sqrt{m})$ such that
$b < M(\mathbb{Q}(\sqrt{m}), \xi) < \mathrm{imaginaryQuadraticMinVal}\, m$. -/
theorem exists_euclideanMinimumAt_lt_and_gt_imaginaryQuadratic
    (hsf : Squarefree m) (hm : m < 0) {b : ℝ} (hb : b < imaginaryQuadraticMinVal m) :
    ∃ ξ : QuadraticAlgebra ℚ (m : ℚ) 0,
      b < euclideanMinimumAt (QuadraticAlgebra ℚ (m : ℚ) 0) ξ ∧
        euclideanMinimumAt (QuadraticAlgebra ℚ (m : ℚ) 0) ξ < imaginaryQuadraticMinVal m := by
  rw [imaginaryQuadraticMinVal_def] at hb ⊢
  split_ifs at hb ⊢ with hd4
  · -- Step 1 (`m % 4 = 1`): Perturb the critical imaginary coordinate by a small rational `εQ > 0`.
    have hm3 : m ≤ -3 := by omega
    let D : ℝ := -(m : ℝ)
    have hD3 : (3 : ℝ) ≤ D := by
      dsimp only [D]
      exact_mod_cast (show (3 : ℤ) ≤ -m by omega)
    have hD_pos : 0 < D := lt_of_lt_of_le (by norm_num) hD3
    let M : ℝ := (1 - (m : ℝ)) ^ 2 / (-16 * (m : ℝ))
    have hM_eq : M = (1 + D) ^ 2 / (16 * D) := by
      dsimp only [M, D]
      ring
    let δ : ℝ := min ((1 + D) / (8 * D)) ((M - max b 0) / (2 * (1 + D)))
    have hM_gt_max : max b 0 < M := by
      rw [max_lt_iff]
      refine ⟨hb, ?_⟩
      rw [hM_eq]
      positivity
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      apply lt_min
      · positivity
      · exact div_pos (sub_pos.mpr hM_gt_max) (by positivity)
    obtain ⟨εQ, hεR_pos, hεR_lt⟩ := exists_pos_rat_lt hδ_pos
    have hε_le1 : (εQ : ℝ) < (1 + D) / (8 * D) := hεR_lt.trans_le (min_le_left _ _)
    have hε_le2 : (εQ : ℝ) < (M - max b 0) / (2 * (1 + D)) := hεR_lt.trans_le (min_le_right _ _)
    let sQ : ℚ := (1 - (m : ℚ)) / (-4 * (m : ℚ)) - εQ
    let ξ : QuadraticAlgebra ℚ (m : ℚ) 0 := ⟨0, sQ⟩
    have hsR : (sQ : ℝ) = (1 + D) / (4 * D) - (εQ : ℝ) := by
      dsimp only [sQ, D]
      push_cast
      ring
    -- Step 2 (`m % 4 = 1`): Verify `M(K, ξ) = D * sQ^2` and apply `quad_subcrit_bounds`.
    have hval_ξ : euclideanMinimumAt (QuadraticAlgebra ℚ (m : ℚ) 0) ξ = D * (sQ : ℝ) ^ 2 := by
      apply le_antisymm
      · refine (euclideanMinimumAt_le_abs_norm_sub _ ξ 0).trans ?_
        rw [RingOfIntegers.coe_eq_algebraMap, map_zero, sub_zero, abs_norm_quadratic_eq hm]
        have hre0 : (ξ.re : ℝ) = 0 := by simp only [ξ, Rat.cast_zero]
        have him_s : (ξ.im : ℝ) = (sQ : ℝ) := rfl
        rw [hre0, him_s]
        dsimp only [D]
        exact le_of_eq (by ring)
      · rw [le_euclideanMinimumAt_iff]
        intro γ
        let z := QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4 γ
        have hγ : γ = (QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).symm z :=
          ((QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).symm_apply_apply γ).symm
        rw [hγ, abs_norm_quadratic_eq hm, QuadraticAlgebra.ringOfIntegersEquivHalf_symm_apply_coe]
        simp only [ξ, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
        have hrhs : (((0 - ((z.re : ℚ) + (z.im : ℚ) / 2) : ℚ) : ℝ)) ^ 2 -
            (m : ℝ) * (((sQ - (z.im : ℚ) / 2 : ℚ) : ℝ)) ^ 2 =
              ((z.re : ℝ) + (z.im : ℝ) / 2) ^ 2 + D * ((sQ : ℝ) - (z.im : ℝ) / 2) ^ 2 := by
          simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_zero, Rat.cast_ofNat,
            Rat.cast_intCast, D]
          ring
        rw [hrhs]
        exact quad_subcrit_lower_bound hD3 hεR_pos hε_le1 hsR z.re z.im
    refine ⟨ξ, ?_⟩
    rw [hval_ξ]
    exact quad_subcrit_bounds hD3 hM_eq hεR_pos hε_le1 hε_le2 hsR
  · -- Step 3 (`m % 4 ≠ 1`): Perturb `(1 + √m) / 2` along the real coordinate by `εQ > 0`.
    let M : ℝ := (1 - (m : ℝ)) / 4
    have hmR : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have hM_gt_max : max b (-(m : ℝ) / 4) < M := by
      rw [max_lt_iff]
      refine ⟨hb, ?_⟩
      dsimp only [M]
      linarith
    let δ : ℝ := min (1 / 4) (M - max b (-(m : ℝ) / 4))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (sub_pos.mpr hM_gt_max)
    obtain ⟨εQ, hεR_pos, hεR_lt⟩ := exists_pos_rat_lt hδ_pos
    have hε_le1 : (εQ : ℝ) < 1 / 4 := hεR_lt.trans_le (min_le_left _ _)
    have hε_le2 : (εQ : ℝ) < M - max b (-(m : ℝ) / 4) := hεR_lt.trans_le (min_le_right _ _)
    let ξ : QuadraticAlgebra ℚ (m : ℚ) 0 := ⟨1 / 2 - εQ, 1 / 2⟩
    have hval_ξ : euclideanMinimumAt (QuadraticAlgebra ℚ (m : ℚ) 0) ξ =
        (1 / 2 - (εQ : ℝ)) ^ 2 - (m : ℝ) / 4 := by
      apply le_antisymm
      · refine (euclideanMinimumAt_le_abs_norm_sub _ ξ 0).trans ?_
        rw [RingOfIntegers.coe_eq_algebraMap, map_zero, sub_zero, abs_norm_quadratic_eq hm]
        have hre_ξ : (ξ.re : ℝ) = 1 / 2 - (εQ : ℝ) := by
          simp only [ξ, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
        have him_ξ : (ξ.im : ℝ) = 1 / 2 := by
          simp only [ξ, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
        rw [hre_ξ, him_ξ]
        exact le_of_eq (by ring)
      · rw [le_euclideanMinimumAt_iff]
        intro γ
        let z := QuadraticAlgebra.ringOfIntegersEquiv hsf hd4 γ
        have hγ : γ = (QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm z :=
          ((QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm_apply_apply γ).symm
        rw [hγ, abs_norm_quadratic_eq hm, QuadraticAlgebra.ringOfIntegersEquiv_symm_apply_coe]
        simp only [ξ, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
        clear hγ
        have him1 : (1 : ℝ) / 4 ≤ (((1 / 2 - (z.im : ℚ) : ℚ) : ℝ)) ^ 2 := by
          have hsqR : (1 : ℝ) ≤ (1 - 2 * (z.im : ℝ)) ^ 2 := one_le_sq_one_sub_two_mul z.im
          push_cast
          nlinarith
        have hre_ge : (1 / 2 - (εQ : ℝ)) ^ 2 ≤
            (((1 / 2 - εQ - (z.re : ℚ) : ℚ) : ℝ)) ^ 2 := by
          push_cast
          by_cases hz0 : z.re = 0
          · rw [hz0, Int.cast_zero, sub_zero]
          · have hcases : z.re ≤ -1 ∨ 1 ≤ z.re := by omega
            rcases hcases with hneg | hpos
            · have hzR : (z.re : ℝ) ≤ -1 := by exact_mod_cast hneg
              nlinarith
            · have hzR : (1 : ℝ) ≤ (z.re : ℝ) := by exact_mod_cast hpos
              nlinarith
        have hm_nonpos : (m : ℝ) ≤ 0 := hmR.trans (by norm_num)
        nlinarith
    refine ⟨ξ, ?_, ?_⟩
    · rw [hval_ξ]
      have hdiff : M - ((1 / 2 - (εQ : ℝ)) ^ 2 - (m : ℝ) / 4) =
          (εQ : ℝ) * (1 - (εQ : ℝ)) := by
        dsimp only [M]
        ring
      have hprod : (εQ : ℝ) * (1 - (εQ : ℝ)) < (εQ : ℝ) := by nlinarith
      linarith [le_max_left b (-(m : ℝ) / 4)]
    · rw [hval_ξ]
      nlinarith

/-- **Non-Isolation of the Euclidean Minimum ($M_2(K) = M(K)$)**: for every squarefree $m < 0$, the
second global Euclidean minimum of $\mathbb{Q}(\sqrt{m})$ equals its first global Euclidean minimum.
-/
theorem secondEuclideanMinimum_imaginaryQuadratic_eq (hsf : Squarefree m) (hm : m < 0) :
    secondEuclideanMinimum (QuadraticAlgebra ℚ (m : ℚ) 0) =
      euclideanMinimum (QuadraticAlgebra ℚ (m : ℚ) 0) := by
  apply le_antisymm (secondEuclideanMinimum_le _)
  rw [euclideanMinimum_imaginaryQuadratic hsf hm]
  refine le_of_forall_lt fun c hc ↦ ?_
  have hc_top : c ≠ ⊤ := ne_top_of_lt hc
  have hpos : 0 < imaginaryQuadraticMinVal m := imaginaryQuadraticMinVal_pos hm
  have hc_real : c.toReal < imaginaryQuadraticMinVal m := by
    have hlt := (ENNReal.toReal_lt_toReal hc_top ENNReal.ofReal_ne_top).mpr hc
    rwa [ENNReal.toReal_ofReal hpos.le] at hlt
  obtain ⟨ξ, hgt, hlt⟩ :=
    exists_euclideanMinimumAt_lt_and_gt_imaginaryQuadratic hsf hm hc_real
  have hlt_enn : ENNReal.ofReal (euclideanMinimumAt (QuadraticAlgebra ℚ (m : ℚ) 0) ξ) <
      euclideanMinimum (QuadraticAlgebra ℚ (m : ℚ) 0) := by
    rw [euclideanMinimum_imaginaryQuadratic hsf hm]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt
  calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc_top).symm
    _ < ENNReal.ofReal (euclideanMinimumAt (QuadraticAlgebra ℚ (m : ℚ) 0) ξ) :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hgt)).mpr hgt
    _ ≤ secondEuclideanMinimum (QuadraticAlgebra ℚ (m : ℚ) 0) :=
        euclideanMinimumAt_le_secondEuclideanMinimum hlt_enn

end ClassificationAndNonIsolation

/-! ### Non-Vacuity and Concrete Examples -/

section Examples

example : IsNormEuclidean (QuadraticAlgebra ℚ (-(1 : ℕ) : ℤ) 0) :=
  (isNormEuclidean_imaginaryQuadratic_iff (m := -(1 : ℕ)) (by norm_num) (by decide)).mpr
    (by decide)

example : IsNormEuclidean (QuadraticAlgebra ℚ (-(3 : ℕ) : ℤ) 0) :=
  (isNormEuclidean_imaginaryQuadratic_iff (m := -(3 : ℕ))
    (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree (by decide)).mpr (by decide)

example : ¬ IsNormEuclidean (QuadraticAlgebra ℚ (-(19 : ℕ) : ℤ) 0) := by
  have hsf : Squarefree (-(19 : ℕ) : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree
  rw [isNormEuclidean_imaginaryQuadratic_iff hsf (by decide)]
  decide

example :
    secondEuclideanMinimum (QuadraticAlgebra ℚ (-(1 : ℕ) : ℤ) 0) =
      ENNReal.ofReal (1 / 2) := by
  rw [secondEuclideanMinimum_imaginaryQuadratic_eq (m := -(1 : ℕ)) (by norm_num) (by decide),
    euclideanMinimum_imaginaryQuadratic (m := -(1 : ℕ)) (by norm_num) (by decide),
    imaginaryQuadraticMinVal_of_mod_four_ne_one (by decide)]
  norm_num

example :
    secondEuclideanMinimum (QuadraticAlgebra ℚ (-(3 : ℕ) : ℤ) 0) =
      ENNReal.ofReal (1 / 3) := by
  have hsf : Squarefree (-(3 : ℕ) : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree
  rw [secondEuclideanMinimum_imaginaryQuadratic_eq (m := -(3 : ℕ)) hsf (by decide),
    euclideanMinimum_imaginaryQuadratic (m := -(3 : ℕ)) hsf (by decide),
    imaginaryQuadraticMinVal_of_mod_four_eq_one (by decide)]
  norm_num

end Examples

end PaperLib.NumberField
