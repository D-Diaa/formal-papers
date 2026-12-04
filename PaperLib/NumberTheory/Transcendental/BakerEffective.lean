/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Height.NumberField

import PaperLib.NumberTheory.Transcendental.ElementaryValues
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.Height.NumberField

/-!
# Effective Baker–Wüstholz Constants, Modified Heights, and One-Variable Base Cases

This module defines the explicit Baker–Wüstholz (1993) constant `C(n, d)` and modified
logarithmic height `h'_d(α)` on `ℂ`, develops their positivity, boundary, and rational-height API,
and proves unconditional (under standard Lean axioms) one-variable Baker–Wüstholz lower bounds as
well as hypothesis-sharpness counterexamples.

1. **Baker–Wüstholz constant and modified height**: `PaperLib.Complex.bakerWustholzConst` and
   `PaperLib.Complex.bakerModifiedHeight` (built directly on Mathlib's
   `NumberField.absLogHeight₁`), with positivity, nonnegativity, boundary evaluations, lower
   bounds, and positive-rational formulas.
2. **Unconditional one-variable base cases**: exact Baker–Wüstholz lower bounds at $n = 1$ over any
   finite-degree subfield $K \subset \mathbb{C}$ for every positive rational $q \ne 1$ and for
   $\alpha = -1$, together with concrete witnesses at $\alpha = 2$ and $\alpha = -1$.
3. **Hypothesis-sharpness counterexamples**: explicit proofs showing that nonvanishing
   ($\Lambda \ne 0$), algebraicity ($\alpha_i \in K$), and the exponent cutoff ($e \le B$) in the
   Baker–Wüstholz inequality cannot be dropped.

## Main definitions

* `PaperLib.Complex.bakerWustholzConst`: the Baker–Wüstholz explicit constant
  $C(n, d) = 18 (n + 1)!\, n^{n + 1} (32 d)^{n + 2} \log(2 n d)$.
* `PaperLib.Complex.bakerModifiedHeight`: the modified logarithmic height
  $h'_d(\alpha) = \max(h(\alpha), \|\log \alpha\| / d, d^{-1})$ built directly on
  `NumberField.absLogHeight₁`.

## Main results

* `PaperLib.Complex.bakerWustholzConst_zero_left`,
  `PaperLib.Complex.bakerWustholzConst_zero_right`, `PaperLib.Complex.one_lt_bakerWustholzConst`,
  `PaperLib.Complex.one_le_bakerWustholzConst`, `PaperLib.Complex.bakerWustholzConst_pos`,
  `PaperLib.Complex.bakerWustholzConst_nonneg`: boundary, positivity, nonnegativity, and lower-bound
  properties of `bakerWustholzConst`.
* `PaperLib.Complex.bakerModifiedHeight_zero`, `PaperLib.Complex.bakerModifiedHeight_one`,
  `PaperLib.Complex.absLogHeight₁_le_bakerModifiedHeight`,
  `PaperLib.Complex.norm_log_div_le_bakerModifiedHeight`,
  `PaperLib.Complex.inv_le_bakerModifiedHeight`, `PaperLib.Complex.bakerModifiedHeight_pos`,
  `PaperLib.Complex.bakerModifiedHeight_nonneg`,
  `PaperLib.Complex.bakerModifiedHeight_of_ratCast_pos`: structural bounds, nonnegativity, and
  positive-rational formula for `bakerModifiedHeight`.
* `PaperLib.Real.bakerWustholz_rat_fin_one`, `PaperLib.Complex.bakerWustholz_neg_one_fin_one`,
  `PaperLib.Complex.bakerWustholz_fin_one_witness_two`,
  `PaperLib.Complex.bakerWustholz_fin_one_witness_neg_one`: unconditional one-variable base cases
  and concrete witnesses under standard Lean axioms.
* `PaperLib.Complex.bakerWustholz_sharpness_vanishing`,
  `PaperLib.Complex.bakerWustholz_sharpness_transcendental_of_pos`,
  `PaperLib.Complex.bakerWustholz_sharpness_transcendental`,
  `PaperLib.Complex.bakerWustholz_sharpness_exp_one_le_B`: hypothesis-sharpness counterexamples
  under standard Lean axioms.

## References

* A. Baker and G. Wüstholz, *Logarithmic forms and group varieties* (1993), Journal für die reine
  und angewandte Mathematik 442, 19--62, Theorem, p. 20, doi:10.1515/crll.1993.442.19.
* A. Baker and G. Wüstholz, *Logarithmic Forms and Diophantine Geometry* (2007), New Mathematical
  Monographs 9, Cambridge University Press, Chapter 2, Theorem 2.1, ISBN 978-0-521-88268-2.

## Tags

Baker-Wustholz theorem, linear forms in logarithms, modified Weil height, transcendence,
sharpness counterexamples
-/

public section

namespace PaperLib

section PrivateHelpers

private lemma rat_num_natAbs_ne_den {q : ℚ} (hq_pos : 0 < q) (hq_ne : q ≠ 1) :
    q.num.natAbs ≠ q.den := by
  intro heq
  apply hq_ne
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hnum_den : q.num = (q.den : ℤ) := by
    rw [← Int.natAbs_of_nonneg hnum_pos.le, heq]
  rw [← Rat.num_div_den q, hnum_den, Int.cast_natCast, div_self (Nat.cast_ne_zero.mpr q.den_nz)]

private lemma abs_log_ratCast_le_absLogHeight₁ {q : ℚ} (hq : 0 < q) :
    |Real.log (q : ℝ)| ≤ NumberField.absLogHeight₁ (q : ℂ) := by
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hnum_eq : (q.num : ℝ) = (q.num.natAbs : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
  have hp_ge : (1 : ℝ) ≤ (q.num.natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr hnum_pos.ne'
  have hr_ge : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hM_ge_p : (q.num.natAbs : ℝ) ≤ (max q.num.natAbs q.den : ℕ) := by
    exact_mod_cast le_max_left q.num.natAbs q.den
  have hM_ge_r : (q.den : ℝ) ≤ (max q.num.natAbs q.den : ℕ) := by
    exact_mod_cast le_max_right q.num.natAbs q.den
  have hlogp_nn : 0 ≤ Real.log (q.num.natAbs : ℝ) := Real.log_nonneg hp_ge
  have hlogr_nn : 0 ≤ Real.log (q.den : ℝ) := Real.log_nonneg hr_ge
  have hlogp_le : Real.log (q.num.natAbs : ℝ) ≤ Real.log (max q.num.natAbs q.den : ℕ) :=
    Real.log_le_log (by positivity) hM_ge_p
  have hlogr_le : Real.log (q.den : ℝ) ≤ Real.log (max q.num.natAbs q.den : ℕ) :=
    Real.log_le_log (by positivity) hM_ge_r
  have hq_eq : (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, hnum_eq]
  rw [hq_eq, Real.log_div (by positivity) (by positivity), NumberField.absLogHeight₁_ratCast,
    Rat.logHeight₁_eq_log_max, abs_le]
  constructor <;> linarith

private lemma inv_le_log_div_of_lt {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    (b : ℝ)⁻¹ ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (ha.trans hab)
  have hsub : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
    have hcast : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  have hlog := Real.one_sub_inv_le_log_of_pos (x := (b : ℝ) / (a : ℝ)) (by positivity)
  rw [inv_div] at hlog
  have h1 : (b : ℝ)⁻¹ ≤ 1 - (a : ℝ) / (b : ℝ) := by
    rw [inv_eq_one_div, one_sub_div hb_pos.ne']
    exact div_le_div_of_nonneg_right hsub hb_pos.le
  exact h1.trans hlog

private lemma inv_max_le_abs_log_ratCast {q : ℚ} (hq_pos : 0 < q) (hq_ne : q ≠ 1) :
    ((max q.num.natAbs q.den : ℕ) : ℝ)⁻¹ ≤ |Real.log (q : ℝ)| := by
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hnum_eq : (q.num : ℝ) = (q.num.natAbs : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
  have hp_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr hnum_pos.ne'
  have hr_pos : 0 < q.den := q.den_pos
  have hne : q.num.natAbs ≠ q.den := rat_num_natAbs_ne_den hq_pos hq_ne
  have hq_eq : (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, hnum_eq]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hge := inv_le_log_div_of_lt hp_pos hlt
    have hneg : Real.log ((q.den : ℝ) / (q.num.natAbs : ℝ)) = -Real.log (q : ℝ) := by
      rw [hq_eq, ← Real.log_inv, inv_div]
    rw [max_eq_right hlt.le]
    exact hge.trans (by rw [hneg]; exact neg_le_abs _)
  · have hge := inv_le_log_div_of_lt hr_pos hgt
    rw [max_eq_left hgt.le]
    exact hge.trans (by rw [← hq_eq]; exact le_abs_self _)

private lemma absLogHeight₁_of_not_isAlgebraic {z : ℂ} (hz : ¬ IsAlgebraic ℚ z) :
    NumberField.absLogHeight₁ z = 0 := by
  have hint : ¬ IsIntegral ℚ z := fun h ↦ hz h.isAlgebraic
  simp [NumberField.absLogHeight₁, NumberField.absMulHeight₁, hint]

end PrivateHelpers

/-! ### Baker–Wüstholz Constant and Modified Height -/

namespace Complex

/-- The explicit Baker–Wüstholz (1993) constant
$C(n, d) = 18 (n + 1)! \, n^{n + 1} (32 d)^{n + 2} \log(2 n d)$ governing linear forms in $n$
logarithms over a number field of degree $d$ over $\mathbb{Q}$. -/
noncomputable def bakerWustholzConst (n d : ℕ) : ℝ :=
  18 * ((n + 1).factorial : ℝ) * (n : ℝ) ^ (n + 1) * (32 * (d : ℝ)) ^ (n + 2) *
    Real.log (2 * (n : ℝ) * (d : ℝ))

/-- Definitional expansion of `PaperLib.Complex.bakerWustholzConst`. -/
lemma bakerWustholzConst_def (n d : ℕ) :
    bakerWustholzConst n d =
      18 * ((n + 1).factorial : ℝ) * (n : ℝ) ^ (n + 1) * (32 * (d : ℝ)) ^ (n + 2) *
        Real.log (2 * (n : ℝ) * (d : ℝ)) := by
  rw [bakerWustholzConst]

/-- At `n = 0`, `PaperLib.Complex.bakerWustholzConst 0 d` equals `0`. -/
@[simp]
theorem bakerWustholzConst_zero_left (d : ℕ) : bakerWustholzConst 0 d = 0 := by
  simp [bakerWustholzConst_def]

/-- At `d = 0`, `PaperLib.Complex.bakerWustholzConst n 0` equals `0`. -/
@[simp]
theorem bakerWustholzConst_zero_right (n : ℕ) : bakerWustholzConst n 0 = 0 := by
  simp [bakerWustholzConst_def]

/-- For every $n \ge 1$ and $d \ge 1$, the Baker–Wüstholz constant satisfies $C(n, d) > 1$. -/
theorem one_lt_bakerWustholzConst {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    1 < bakerWustholzConst n d := by
  rw [bakerWustholzConst_def]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hfac : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
  have hnpow : (1 : ℝ) ≤ (n : ℝ) ^ (n + 1) := one_le_pow₀ hn1
  have h32d : (1 : ℝ) ≤ (32 * (d : ℝ)) ^ (n + 2) := one_le_pow₀ (by linarith)
  have h2nd : (2 : ℝ) ≤ 2 * (n : ℝ) * (d : ℝ) := by nlinarith
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ) * (d : ℝ)) :=
    hhalf.trans (Real.log_le_log (by norm_num) h2nd)
  have hprod : (18 : ℝ) ≤
      18 * ((n + 1).factorial : ℝ) * (n : ℝ) ^ (n + 1) * (32 * (d : ℝ)) ^ (n + 2) := by
    have h1 : (18 : ℝ) ≤ 18 * ((n + 1).factorial : ℝ) := by nlinarith
    have h2 : (18 : ℝ) ≤ 18 * ((n + 1).factorial : ℝ) * (n : ℝ) ^ (n + 1) := by nlinarith
    nlinarith
  nlinarith

/-- For every $n \ge 1$ and $d \ge 1$, the Baker–Wüstholz constant satisfies $1 \le C(n, d)$. -/
theorem one_le_bakerWustholzConst {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    1 ≤ bakerWustholzConst n d :=
  (one_lt_bakerWustholzConst hn hd).le

/-- For every $n \ge 1$ and $d \ge 1$, the Baker–Wüstholz constant is strictly positive. -/
theorem bakerWustholzConst_pos {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    0 < bakerWustholzConst n d :=
  zero_lt_one.trans (one_lt_bakerWustholzConst hn hd)

/-- For all `n d : ℕ`, the Baker–Wüstholz constant is nonnegative. -/
theorem bakerWustholzConst_nonneg (n d : ℕ) : 0 ≤ bakerWustholzConst n d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact (bakerWustholzConst_pos hn hd).le

/-- The Baker–Wüstholz modified logarithmic height
$h'_d(\alpha) = \max\bigl(h(\alpha), \|\log \alpha\| / d, d^{-1}\bigr)$ of $\alpha \in \mathbb{C}$
relative to a number field degree $d \in \mathbb{N}$, where $h(\alpha)$ is the absolute logarithmic
Weil height `NumberField.absLogHeight₁`. -/
noncomputable def bakerModifiedHeight (d : ℕ) (α : ℂ) : ℝ :=
  max (NumberField.absLogHeight₁ α) (max (‖_root_.Complex.log α‖ / (d : ℝ)) ((d : ℝ)⁻¹))

/-- Definitional expansion of `PaperLib.Complex.bakerModifiedHeight`. -/
lemma bakerModifiedHeight_def (d : ℕ) (α : ℂ) :
    bakerModifiedHeight d α =
      max (NumberField.absLogHeight₁ α)
        (max (‖_root_.Complex.log α‖ / (d : ℝ)) ((d : ℝ)⁻¹)) := by
  rw [bakerModifiedHeight]

/-- At `α = 0`, `PaperLib.Complex.bakerModifiedHeight d 0` equals `(d : ℝ)⁻¹`. -/
@[simp]
theorem bakerModifiedHeight_zero (d : ℕ) : bakerModifiedHeight d 0 = (d : ℝ)⁻¹ := by
  simp [bakerModifiedHeight_def]

/-- At `α = 1`, `PaperLib.Complex.bakerModifiedHeight d 1` equals `(d : ℝ)⁻¹`. -/
@[simp]
theorem bakerModifiedHeight_one (d : ℕ) : bakerModifiedHeight d 1 = (d : ℝ)⁻¹ := by
  simp [bakerModifiedHeight_def]

/-- The absolute logarithmic height is bounded above by the Baker–Wüstholz modified height. -/
theorem absLogHeight₁_le_bakerModifiedHeight (d : ℕ) (α : ℂ) :
    NumberField.absLogHeight₁ α ≤ bakerModifiedHeight d α :=
  le_max_left _ _

/-- The normalized principal logarithm norm $\|\log \alpha\| / d$ is bounded above by the
Baker–Wüstholz modified height. -/
theorem norm_log_div_le_bakerModifiedHeight (d : ℕ) (α : ℂ) :
    ‖_root_.Complex.log α‖ / (d : ℝ) ≤ bakerModifiedHeight d α :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- The inverse degree $d^{-1}$ is bounded above by the Baker–Wüstholz modified height. -/
theorem inv_le_bakerModifiedHeight (d : ℕ) (α : ℂ) :
    (d : ℝ)⁻¹ ≤ bakerModifiedHeight d α :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- For every positive degree $d > 0$ and every $\alpha \in \mathbb{C}$, the Baker–Wüstholz
modified height is strictly positive. -/
theorem bakerModifiedHeight_pos {d : ℕ} (hd : 0 < d) (α : ℂ) :
    0 < bakerModifiedHeight d α :=
  lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr hd)) (inv_le_bakerModifiedHeight d α)

/-- For all `d : ℕ` and `α : ℂ`, the Baker–Wüstholz modified height is nonnegative. -/
theorem bakerModifiedHeight_nonneg (d : ℕ) (α : ℂ) :
    0 ≤ bakerModifiedHeight d α :=
  (inv_nonneg.mpr (Nat.cast_nonneg d)).trans (inv_le_bakerModifiedHeight d α)

/-- For every positive degree $d > 0$ and every positive rational $q > 0$, the archimedean
logarithm term $|\log q| / d$ is dominated by `NumberField.absLogHeight₁`, so
$h'_d(q) = \max\bigl(\log \max(|q_{\mathrm{num}}|, q_{\mathrm{den}}), d^{-1}\bigr)$. -/
theorem bakerModifiedHeight_of_ratCast_pos {d : ℕ} (hd : 0 < d) {q : ℚ} (hq : 0 < q) :
    bakerModifiedHeight d (q : ℂ) =
      max (Real.log (max q.num.natAbs q.den : ℕ)) ((d : ℝ)⁻¹) := by
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
  have hlog : ‖_root_.Complex.log (q : ℂ)‖ = |Real.log (q : ℝ)| := by
    rw [← _root_.Complex.ofReal_ratCast, ← _root_.Complex.ofReal_log hqR_pos.le,
      _root_.Complex.norm_real, Real.norm_eq_abs]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdiv_le :
      ‖_root_.Complex.log (q : ℂ)‖ / (d : ℝ) ≤ NumberField.absLogHeight₁ (q : ℂ) := by
    rw [hlog]
    exact (div_le_self (abs_nonneg _) hd1).trans (abs_log_ratCast_le_absLogHeight₁ hq)
  rw [bakerModifiedHeight_def, ← max_assoc, max_eq_left hdiv_le,
    NumberField.absLogHeight₁_ratCast, Rat.logHeight₁_eq_log_max]

end Complex

/-! ### Unconditional One-Variable Base Cases -/

namespace Real

/-- Unconditional (under standard Lean axioms) $n = 1$ base case of the Baker–Wüstholz inequality
for every positive rational $q > 0$ with $q \ne 1$, every finite-degree subfield
$K \subset \mathbb{C}$, every nonzero integer $b \in \mathbb{Z}$, and every $B \ge e$ (without
requiring $|b| \le B$). -/
theorem bakerWustholz_rat_fin_one (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    {q : ℚ} (hq_pos : 0 < q) (hq_ne : q ≠ 1) {b : ℤ} (hb : b ≠ 0)
    {B : ℝ} (hBe : _root_.Real.exp 1 ≤ B) :
    _root_.Real.exp (-Complex.bakerWustholzConst 1 (Module.finrank ℚ K) *
      (∏ i : Fin 1, Complex.bakerModifiedHeight (Module.finrank ℚ K) (![(q : ℂ)] i)) *
      _root_.Real.log B) <
      ‖∑ i : Fin 1, ((![b] i : ℤ) : ℂ) * _root_.Complex.log (![(q : ℂ)] i)‖ := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hC : 1 < Complex.bakerWustholzConst 1 (Module.finrank ℚ K) :=
    Complex.one_lt_bakerWustholzConst one_pos hd
  have hlogB : 1 ≤ _root_.Real.log B := by
    have h := _root_.Real.log_le_log (_root_.Real.exp_pos 1) hBe
    rwa [_root_.Real.log_exp] at h
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hp_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr hnum_pos.ne'
  have hr_pos : 0 < q.den := q.den_pos
  have hne : q.num.natAbs ≠ q.den := rat_num_natAbs_ne_den hq_pos hq_ne
  have hM_ge_two : 2 ≤ max q.num.natAbs q.den := by omega
  have hM_pos : (0 : ℝ) < (max q.num.natAbs q.den : ℕ) := by positivity
  have hM_gt_one : (1 : ℝ) < (max q.num.natAbs q.den : ℕ) := by
    exact_mod_cast (by omega : 1 < max q.num.natAbs q.den)
  have hh_pos : 0 < NumberField.absLogHeight₁ (q : ℂ) := by
    rw [NumberField.absLogHeight₁_ratCast, Rat.logHeight₁_eq_log_max]
    exact _root_.Real.log_pos hM_gt_one
  have hh_le : NumberField.absLogHeight₁ (q : ℂ) ≤
      Complex.bakerModifiedHeight (Module.finrank ℚ K) (q : ℂ) :=
    Complex.absLogHeight₁_le_bakerModifiedHeight _ _
  have hexp_lt :
      -Complex.bakerWustholzConst 1 (Module.finrank ℚ K) *
        (∏ i : Fin 1, Complex.bakerModifiedHeight (Module.finrank ℚ K) (![(q : ℂ)] i)) *
        _root_.Real.log B < -NumberField.absLogHeight₁ (q : ℂ) := by
    rw [Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero]
    have hmul : NumberField.absLogHeight₁ (q : ℂ) <
        Complex.bakerWustholzConst 1 (Module.finrank ℚ K) *
          Complex.bakerModifiedHeight (Module.finrank ℚ K) (q : ℂ) := by
      calc NumberField.absLogHeight₁ (q : ℂ)
        _ = 1 * NumberField.absLogHeight₁ (q : ℂ) := (one_mul _).symm
        _ < Complex.bakerWustholzConst 1 (Module.finrank ℚ K) *
              NumberField.absLogHeight₁ (q : ℂ) :=
            mul_lt_mul_of_pos_right hC hh_pos
        _ ≤ Complex.bakerWustholzConst 1 (Module.finrank ℚ K) *
              Complex.bakerModifiedHeight (Module.finrank ℚ K) (q : ℂ) :=
            mul_le_mul_of_nonneg_left hh_le (zero_lt_one.trans hC).le
    have hmul_nn : 0 ≤ Complex.bakerWustholzConst 1 (Module.finrank ℚ K) *
        Complex.bakerModifiedHeight (Module.finrank ℚ K) (q : ℂ) :=
      mul_nonneg (zero_lt_one.trans hC).le (hh_pos.le.trans hh_le)
    have hmulB : Complex.bakerWustholzConst 1 (Module.finrank ℚ K) *
        Complex.bakerModifiedHeight (Module.finrank ℚ K) (q : ℂ) ≤
        Complex.bakerWustholzConst 1 (Module.finrank ℚ K) *
          Complex.bakerModifiedHeight (Module.finrank ℚ K) (q : ℂ) * _root_.Real.log B :=
      le_mul_of_one_le_right hmul_nn hlogB
    linarith
  have hnorm_eq :
      ‖∑ i : Fin 1, ((![b] i : ℤ) : ℂ) * _root_.Complex.log (![(q : ℂ)] i)‖ =
        |(b : ℝ)| * |_root_.Real.log (q : ℝ)| := by
    rw [Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, norm_mul, _root_.Complex.norm_intCast]
    congr 1
    rw [← _root_.Complex.ofReal_ratCast, ← _root_.Complex.ofReal_log (Rat.cast_pos.mpr hq_pos).le,
      _root_.Complex.norm_real, _root_.Real.norm_eq_abs]
  have hb_ge : (1 : ℝ) ≤ |(b : ℝ)| := by
    have : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
    exact_mod_cast this
  have hlower :
      _root_.Real.exp (-NumberField.absLogHeight₁ (q : ℂ)) ≤
        ‖∑ i : Fin 1, ((![b] i : ℤ) : ℂ) * _root_.Complex.log (![(q : ℂ)] i)‖ := by
    rw [hnorm_eq, NumberField.absLogHeight₁_ratCast, Rat.logHeight₁_eq_log_max,
      _root_.Real.exp_neg, _root_.Real.exp_log hM_pos]
    calc ((max q.num.natAbs q.den : ℕ) : ℝ)⁻¹
      _ ≤ |_root_.Real.log (q : ℝ)| := inv_max_le_abs_log_ratCast hq_pos hq_ne
      _ ≤ |(b : ℝ)| * |_root_.Real.log (q : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hb_ge
  exact (_root_.Real.exp_lt_exp.mpr hexp_lt).trans_le hlower

end Real

namespace Complex

/-- Unconditional (under standard Lean axioms) concrete witness at $n = 1$, $K = \mathbb{Q}$,
$\alpha = (2)$, $b = (1)$, $B = e$ for the Baker–Wüstholz inequality. -/
theorem bakerWustholz_fin_one_witness_two :
    Real.exp (-bakerWustholzConst 1 (Module.finrank ℚ (⊥ : IntermediateField ℚ ℂ)) *
      (∏ i : Fin 1, bakerModifiedHeight (Module.finrank ℚ (⊥ : IntermediateField ℚ ℂ))
        (![(2 : ℂ)] i)) * Real.log (Real.exp 1)) <
      ‖∑ i : Fin 1, ((![(1 : ℤ)] i : ℤ) : ℂ) * _root_.Complex.log (![(2 : ℂ)] i)‖ := by
  simpa using Real.bakerWustholz_rat_fin_one (⊥ : IntermediateField ℚ ℂ)
    (q := 2) (by norm_num) (by norm_num) one_ne_zero le_rfl

/-- Unconditional (under standard Lean axioms) non-real base case at $n = 1$ and $\alpha = (-1)$
for every finite-degree intermediate field $K \subset \mathbb{C}$, every nonzero integer
$b \in \mathbb{Z}$, and every $B \ge e$, since $\|b \log(-1)\| = |b| \pi \ge \pi > 1$. -/
theorem bakerWustholz_neg_one_fin_one
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    {b : ℤ} (hb : b ≠ 0) {B : ℝ} (hBe : Real.exp 1 ≤ B) :
    Real.exp (-bakerWustholzConst 1 (Module.finrank ℚ K) *
      (∏ i : Fin 1, bakerModifiedHeight (Module.finrank ℚ K) (![(-1 : ℂ)] i)) * Real.log B) <
      ‖∑ i : Fin 1, ((![b] i : ℤ) : ℂ) * _root_.Complex.log (![(-1 : ℂ)] i)‖ := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hC : 0 < bakerWustholzConst 1 (Module.finrank ℚ K) :=
    bakerWustholzConst_pos one_pos hd
  have hh : 0 < ∏ i : Fin 1, bakerModifiedHeight (Module.finrank ℚ K) (![(-1 : ℂ)] i) :=
    Finset.prod_pos fun i _ ↦ bakerModifiedHeight_pos hd _
  have hlogB : 1 ≤ Real.log B := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log B := Real.log_le_log (Real.exp_pos 1) hBe
  have hexp_lt :
      Real.exp (-bakerWustholzConst 1 (Module.finrank ℚ K) *
        (∏ i : Fin 1, bakerModifiedHeight (Module.finrank ℚ K) (![(-1 : ℂ)] i)) * Real.log B) <
        1 := by
    refine Real.exp_lt_one_iff.mpr ?_
    have hprod_pos :
        0 < bakerWustholzConst 1 (Module.finrank ℚ K) *
          (∏ i : Fin 1, bakerModifiedHeight (Module.finrank ℚ K) (![(-1 : ℂ)] i)) *
          Real.log B :=
      mul_pos (mul_pos hC hh) (zero_lt_one.trans_le hlogB)
    linarith
  have hb_ge : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast Int.one_le_abs hb
  have hnorm :
      ‖∑ i : Fin 1, ((![b] i : ℤ) : ℂ) * _root_.Complex.log (![(-1 : ℂ)] i)‖ =
        |(b : ℝ)| * Real.pi := by
    rw [Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, _root_.Complex.log_neg_one, norm_mul,
      _root_.Complex.norm_intCast, _root_.Complex.norm_real, Real.norm_eq_abs,
      _root_.Complex.norm_I, mul_one, abs_of_pos Real.pi_pos]
  rw [hnorm]
  have hpi_le : Real.pi ≤ |(b : ℝ)| * Real.pi := by nlinarith [Real.pi_pos]
  linarith [Real.two_le_pi]

/-- Unconditional (under standard Lean axioms) non-real concrete witness at $n = 1$,
$K = \mathbb{Q}$, $\alpha = (-1)$, $b = (1)$, $B = e$ for the Baker–Wüstholz inequality, where
$\|\log(-1)\| = \pi > 1$. -/
theorem bakerWustholz_fin_one_witness_neg_one :
    Real.exp (-bakerWustholzConst 1 (Module.finrank ℚ (⊥ : IntermediateField ℚ ℂ)) *
      (∏ i : Fin 1, bakerModifiedHeight (Module.finrank ℚ (⊥ : IntermediateField ℚ ℂ))
        (![(-1 : ℂ)] i)) * Real.log (Real.exp 1)) <
      ‖∑ i : Fin 1, ((![(1 : ℤ)] i : ℤ) : ℂ) * _root_.Complex.log (![(-1 : ℂ)] i)‖ :=
  bakerWustholz_neg_one_fin_one (⊥ : IntermediateField ℚ ℂ) one_ne_zero le_rfl

/-! ### Unconditional Hypothesis-Sharpness Counterexamples -/

/-- Unconditional (under standard Lean axioms) hypothesis-sharpness counterexample: dropping
nonvanishing $\Lambda \ne 0$ refutes the Baker–Wüstholz lower bound even when all other hypotheses
hold, witnessed by $n = 2$, $K = \mathbb{Q}$, $\alpha = (2, 4)$, $b = (2, -1)$, $B = e$. -/
theorem bakerWustholz_sharpness_vanishing :
    let K : IntermediateField ℚ ℂ := ⊥
    let α : Fin 2 → ℂ := ![(2 : ℂ), 4]
    let b : Fin 2 → ℤ := ![(2 : ℤ), -1]
    let B : ℝ := Real.exp 1
    (∀ i, α i ∈ K) ∧ (∀ i, α i ≠ 0) ∧ Real.exp 1 ≤ B ∧
      (∀ i, |(b i : ℝ)| ≤ B) ∧ ∑ i, (b i : ℂ) * _root_.Complex.log (α i) = 0 ∧
      ‖∑ i, (b i : ℂ) * _root_.Complex.log (α i)‖ <
        Real.exp (-bakerWustholzConst 2 (Module.finrank ℚ K) *
          (∏ i, bakerModifiedHeight (Module.finrank ℚ K) (α i)) * Real.log B) := by
  dsimp only
  have hΛ :
      ∑ i : Fin 2, ((![(2 : ℤ), -1] i : ℤ) : ℂ) * _root_.Complex.log (![(2 : ℂ), 4] i) = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    have hlog2 : _root_.Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by simp
    have hlog4 : _root_.Complex.log (4 : ℂ) = (Real.log 4 : ℂ) := by simp
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hlog2, hlog4, h4, _root_.Complex.ofReal_mul]
    push_cast
    ring
  refine ⟨?_, ?_, le_rfl, ?_, hΛ, ?_⟩
  · intro i
    fin_cases i
    · exact IntermediateField.natCast_mem (⊥ : IntermediateField ℚ ℂ) 2
    · exact IntermediateField.natCast_mem (⊥ : IntermediateField ℚ ℂ) 4
  · intro i; fin_cases i <;> norm_num
  · intro i
    fin_cases i
    · dsimp; norm_num; exact Real.exp_one_gt_two.le
    · dsimp; norm_num
  · rw [hΛ, norm_zero]
    exact Real.exp_pos _

/-- Unconditional (under standard Lean axioms) hypothesis-sharpness counterexample for any constant
$C > 0$: dropping algebraicity $\alpha_i \in K$ refutes any lower bound of the shape
$\exp(-C h'_1(z) \log e) \le \|\log z\|$ at $n = 1$, $b = (1)$, $B = e$, witnessed by
$z = \exp(r)$ for a small positive rational $r > 0$. -/
theorem bakerWustholz_sharpness_transcendental_of_pos {C : ℝ} (hC : 0 < C) :
    ∃ z : ℂ, z ≠ 0 ∧ ¬ IsAlgebraic ℚ z ∧
      ∑ i : Fin 1, ((![(1 : ℤ)] i : ℤ) : ℂ) * _root_.Complex.log (![z] i) ≠ 0 ∧
      ‖∑ i : Fin 1, ((![(1 : ℤ)] i : ℤ) : ℂ) * _root_.Complex.log (![z] i)‖ <
        Real.exp (-C * (∏ i : Fin 1, bakerModifiedHeight
          (Module.finrank ℚ (⊥ : IntermediateField ℚ ℂ)) (![z] i)) * Real.log (Real.exp 1)) := by
  have hd : Module.finrank ℚ (⊥ : IntermediateField ℚ ℂ) = 1 :=
    IntermediateField.finrank_bot
  set ε : ℝ := Real.exp (-C * 1 * Real.log (Real.exp 1))
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_lt_one : ε < 1 := by
    rw [show ε = Real.exp (-C * 1 * Real.log (Real.exp 1)) from rfl,
      Real.log_exp, mul_one, mul_one]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hC)
  obtain ⟨r, hr_pos, hr_lt⟩ := exists_rat_btwn hε_pos
  have hr_ne : r ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ) (by rwa [h0, Rat.cast_zero] at hr_pos)
  let z : ℂ := _root_.Complex.exp (r : ℂ)
  have htr : ¬ IsAlgebraic ℚ z := _root_.Complex.transcendental_rat_exp_ratCast hr_ne
  have hlogz : _root_.Complex.log z = (r : ℂ) := by
    have him : ((r : ℂ)).im = 0 := by exact_mod_cast _root_.Complex.ofReal_im (r : ℝ)
    exact _root_.Complex.log_exp (by rw [him]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [him]; exact Real.pi_pos.le)
  have hnorm_log : ‖_root_.Complex.log z‖ = (r : ℝ) := by
    rw [hlogz, ← _root_.Complex.ofReal_ratCast, _root_.Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr_pos]
  have hh_eq : bakerModifiedHeight 1 z = 1 := by
    rw [bakerModifiedHeight_def, absLogHeight₁_of_not_isAlgebraic htr, hnorm_log, Nat.cast_one,
      div_one, inv_one, max_eq_right (hr_lt.trans hε_lt_one).le, max_eq_right zero_le_one]
  refine ⟨z, _root_.Complex.exp_ne_zero _, htr, ?_, ?_⟩
  · rw [Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, Int.cast_one, one_mul, hlogz]
    exact Rat.cast_ne_zero.mpr hr_ne
  · rw [Fin.sum_univ_one, Fin.prod_univ_one, hd]
    simp only [Matrix.cons_val_zero, Int.cast_one, one_mul, hh_eq, hnorm_log]
    exact hr_lt

/-- Unconditional (under standard Lean axioms) hypothesis-sharpness counterexample: dropping
algebraicity $\alpha_i \in K$ refutes the Baker–Wüstholz lower bound even at $n = 1$, $b = (1)$,
$B = e$ with $\Lambda \ne 0$, witnessed by $z = \exp(r)$ for a small positive rational $r > 0$. -/
theorem bakerWustholz_sharpness_transcendental :
    ∃ z : ℂ, z ≠ 0 ∧ ¬ IsAlgebraic ℚ z ∧
      ∑ i : Fin 1, ((![(1 : ℤ)] i : ℤ) : ℂ) * _root_.Complex.log (![z] i) ≠ 0 ∧
      ‖∑ i : Fin 1, ((![(1 : ℤ)] i : ℤ) : ℂ) * _root_.Complex.log (![z] i)‖ <
        Real.exp (-bakerWustholzConst 1 (Module.finrank ℚ (⊥ : IntermediateField ℚ ℂ)) *
          (∏ i : Fin 1, bakerModifiedHeight (Module.finrank ℚ (⊥ : IntermediateField ℚ ℂ))
            (![z] i)) * Real.log (Real.exp 1)) :=
  bakerWustholz_sharpness_transcendental_of_pos
    (bakerWustholzConst_pos one_pos Module.finrank_pos)

/-- Unconditional (under standard Lean axioms) hypothesis-sharpness counterexample: dropping the
cutoff $e \le B$ refutes the Baker–Wüstholz lower bound even when all other hypotheses hold,
witnessed by $n = 1$, $K = \mathbb{Q}$, $\alpha = (2)$, $b = (1)$, $B = 1$ (where $\log B = 0$
makes the right-hand exponential equal $1 > \log 2$). -/
theorem bakerWustholz_sharpness_exp_one_le_B :
    let K : IntermediateField ℚ ℂ := ⊥
    let α : Fin 1 → ℂ := ![(2 : ℂ)]
    let b : Fin 1 → ℤ := ![(1 : ℤ)]
    let B : ℝ := 1
    (∀ i, α i ∈ K) ∧ (∀ i, α i ≠ 0) ∧ (∀ i, |(b i : ℝ)| ≤ B) ∧
      ∑ i, (b i : ℂ) * _root_.Complex.log (α i) ≠ 0 ∧
      ‖∑ i, (b i : ℂ) * _root_.Complex.log (α i)‖ <
        Real.exp (-bakerWustholzConst 1 (Module.finrank ℚ K) *
          (∏ i, bakerModifiedHeight (Module.finrank ℚ K) (α i)) * Real.log B) := by
  dsimp only
  have hlog2 : _root_.Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i; exact IntermediateField.natCast_mem (⊥ : IntermediateField ℚ ℂ) 2
  · intro i; fin_cases i; norm_num
  · intro i; fin_cases i; norm_num
  · rw [Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, Int.cast_one, one_mul, hlog2]
    exact _root_.Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  · rw [Fin.sum_univ_one, Real.log_one, mul_zero, Real.exp_zero]
    simp only [Matrix.cons_val_zero, Int.cast_one, one_mul, hlog2, _root_.Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    linarith [Real.log_two_lt_d9]

end Complex

end PaperLib

end
