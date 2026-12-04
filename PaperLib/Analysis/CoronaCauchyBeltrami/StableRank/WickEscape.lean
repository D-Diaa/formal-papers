/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickDyadic
import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickBlaschke
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Vertical Escape Measure Bounds for Bounded Holomorphic Functions

For any function `f` holomorphic on `ball (0 : ℂ) R` (`1 < R`) with `‖f‖ ≤ 1` on
`closedBall (0 : ℂ) 1` and `f ≠ 0` on `sphere (0 : ℂ) 1`, if `‖f (polar r₀ θ₀)‖ ≥ α` and
`θ₀ ∈ Icc a b` with `c₁ * (1 - r₀) ≤ b - a ≤ 2 * (1 - r₀)`, then there exists a uniform threshold
`η ∈ (0, α / 2]` depending only on `(α, c₁, ε₀)` such that the set of angles `θ ∈ Icc a b` whose
radial ray `[r₀, 1]` dips below `η` has Lebesgue measure at most `ε₀ * (b - a)`.

The proof factors `f = B * O` into a finite Blaschke product and a nonvanishing outer factor,
splits both the Poisson integral of `-log ‖f‖` on `S¹` and the Blaschke zeros into far and near
regimes using three `2π`-shifts to handle angular wraparound, and controls the near contributions
via the weak-`(1, 1)` maximal inequality for the 1D Poisson kernel. All results are proved under
standard Lean axioms.

## Main definitions

- `PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEscape.escapeEta`: uniform positive
  vertical-escape threshold `η(α, c₁, ε₀) ∈ (0, α / 2]`.

## Main results

- `PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEscape.escapeEta_pos`,
  `PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEscape.escapeEta_le_half`: positivity and
  upper bound `≤ α / 2` for `escapeEta`.
- `PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEscape.vertical_escape_measure_bound`:
  Lebesgue measure bound on exceptional angles whose radial ray dips below `escapeEta`.
- `PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEscape.exists_vertical_escape_threshold`:
  existential textbook form of the vertical escape lemma.

## References

- J. B. Garnett, *Bounded Analytic Functions*, Springer, 2007 (doi:10.1007/0-387-49763-3).
- J. B. Garnett and D. E. Marshall, *Harmonic Measure*, Cambridge Univ. Press, 2005
  (doi:10.1017/cbo9780511546617).
- L. Carleson, *Interpolations by bounded analytic functions and the corona problem*,
  Ann. of Math. (2) **76** (1962), 547–559 (doi:10.2307/1970375).
- S. Treil, *The stable rank of the algebra $H^\infty$ equals 1*,
  J. Funct. Anal. **109** (1992), 130–154 (doi:10.1016/0022-1236(92)90015-b).
-/

public section

noncomputable section

open Complex Filter Metric MeasureTheory Real Set Topology
open Complex.WickDyadic
open scoped ENNReal NNReal ComplexConjugate

namespace PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEscape

private def escapeLogBound (α c₁ ε₀ : ℝ) : ℝ :=
  let L := Real.log (2 / α)
  let γ := min 1 (ε₀ * c₁ / (12000 * L))
  (21000 / α ^ 2) * L + (5120000 * L) / (α * ε₀ * c₁) +
    (46080 / (α ^ 2 * γ ^ 2)) * (120000 * L / (ε₀ * c₁)) + 1

/-- Uniform positive vertical-escape threshold `η(α, c₁, ε₀)` depending only on the modulus lower
bound `α`, angular scale ratio `c₁`, and exceptional-measure fraction `ε₀`. -/
def escapeEta (α c₁ ε₀ : ℝ) : ℝ := Real.exp (-escapeLogBound α c₁ ε₀)

/-- Positivity of the vertical-escape threshold `escapeEta`. -/
lemma escapeEta_pos (α c₁ ε₀ : ℝ) : 0 < escapeEta α c₁ ε₀ := Real.exp_pos _

/-- Upper bound `escapeEta α c₁ ε₀ ≤ α / 2` for `α ∈ (0, 1]`, `c₁ > 0`, and `ε₀ > 0`. -/
lemma escapeEta_le_half {α c₁ ε₀ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hc₁ : 0 < c₁)
    (hε₀ : 0 < ε₀) : escapeEta α c₁ ε₀ ≤ α / 2 := by
  have hL : 0 < Real.log (2 / α) := Real.log_pos (by rw [one_lt_div hα0]; linarith)
  have hγ : 0 < min 1 (ε₀ * c₁ / (12000 * Real.log (2 / α))) := lt_min zero_lt_one (by positivity)
  have hlb : Real.log (2 / α) ≤ escapeLogBound α c₁ ε₀ := by
    unfold escapeLogBound; dsimp only
    have h1 : 1 ≤ 21000 / α ^ 2 := by rw [one_le_div (by positivity)]; nlinarith
    have ht1 : Real.log (2 / α) ≤ (21000 / α ^ 2) * Real.log (2 / α) := by nlinarith
    have ht2 : 0 ≤ (5120000 * Real.log (2 / α)) / (α * ε₀ * c₁) := by positivity
    have ht3 : 0 ≤ (46080 / (α ^ 2 * (min 1 (ε₀ * c₁ / (12000 * Real.log (2 / α)))) ^ 2)) *
        (120000 * Real.log (2 / α) / (ε₀ * c₁)) := by positivity
    linarith
  calc escapeEta α c₁ ε₀ = Real.exp (-escapeLogBound α c₁ ε₀) := rfl
    _ ≤ Real.exp (-Real.log (2 / α)) := Real.exp_le_exp.mpr (neg_le_neg hlb)
    _ = (Real.exp (Real.log (2 / α)))⁻¹ := Real.exp_neg _
    _ = (2 / α)⁻¹ := by rw [Real.exp_log (by positivity)]
    _ = α / 2 := inv_div 2 α

/-! ### Helper Lemmas for Blaschke Factors -/

private lemma one_sub_sq_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ 1 - x ^ 2 := by nlinarith
private lemma one_sub_le_one_sub_sq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 - x ≤ 1 - x ^ 2 := by nlinarith
private lemma one_sub_sq_le_two_mul_one_sub {x : ℝ} (h1 : x ≤ 1) :
    1 - x ^ 2 ≤ 2 * (1 - x) := by nlinarith
private lemma mul_lt_one_of_nonneg_lt_one {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hy1 : y < 1) :
    x * y < 1 := by nlinarith
private lemma one_sub_sq_le_two_one_sub_sq {r₀ r : ℝ} (hr₀0 : 0 ≤ r₀) (hr_ge : r₀ ≤ r)
    (hr1 : r ≤ 1) : 1 - r ^ 2 ≤ 2 * (1 - r₀ ^ 2) := by nlinarith

private lemma one_sub_conj_mul_ne_zero {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    1 - conj w * z ≠ 0 := by
  have hlt : ‖conj w * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_lt_one_of_nonneg_lt_one (norm_nonneg w) hw hz
  intro h0
  have : conj w * z = 1 := by linear_combination -h0
  rw [this, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma one_sub_norm_blaschke_sq_eq {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    1 - ‖blaschkeFactor w z‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj w * z‖ ^ 2 := by
  have hden : ‖1 - conj w * z‖ ≠ 0 := norm_ne_zero_iff.mpr (one_sub_conj_mul_ne_zero hw hz)
  rw [blaschkeFactor_def, norm_div, div_pow, one_sub_div (pow_ne_zero 2 hden)]
  congr 1
  exact norm_one_sub_conj_mul_sq_sub_norm_sub_sq w z

private lemma neg_log_blaschke_le {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) (hne : z ≠ w) :
    -Real.log ‖blaschkeFactor w z‖ ≤
      (1 / 2) * ((1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖z - w‖ ^ 2) := by
  have hsub : ‖z - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hden : ‖1 - conj w * z‖ ≠ 0 := norm_ne_zero_iff.mpr (one_sub_conj_mul_ne_zero hw hz)
  have hinv_sq : (‖blaschkeFactor w z‖ ^ 2)⁻¹ =
      1 + (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖z - w‖ ^ 2 := by
    rw [blaschkeFactor_def, norm_div, div_pow, inv_div,
      ← norm_one_sub_conj_mul_sq_sub_norm_sub_sq w z]
    field_simp [hsub]
    ring
  have hlog : -Real.log ‖blaschkeFactor w z‖ =
      (1 / 2) * Real.log ((‖blaschkeFactor w z‖ ^ 2)⁻¹) := by
    rw [Real.log_inv, Real.log_pow]
    push_cast; ring
  rw [hlog, hinv_sq]
  have hpos : 0 < 1 + (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖z - w‖ ^ 2 := by
    have h1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    positivity
  have hle := Real.log_le_sub_one_of_pos hpos
  linarith

private lemma one_sub_sq_div_le_two_neg_log_blaschke {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1)
    (hne : z ≠ w) :
    (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj w * z‖ ^ 2 ≤
      2 * (-Real.log ‖blaschkeFactor w z‖) := by
  rw [← one_sub_norm_blaschke_sq_eq hw hz]
  have hsub : ‖z - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hden : ‖1 - conj w * z‖ ≠ 0 := norm_ne_zero_iff.mpr (one_sub_conj_mul_ne_zero hw hz)
  have hbf_pos : 0 < ‖blaschkeFactor w z‖ := by
    rw [blaschkeFactor_def, norm_div]
    exact div_pos (lt_of_le_of_ne (norm_nonneg _) hsub.symm)
      (lt_of_le_of_ne (norm_nonneg _) hden.symm)
  have hle := Real.log_le_sub_one_of_pos (pow_pos hbf_pos 2)
  rw [Real.log_pow] at hle
  push_cast at hle
  linarith

private lemma neg_log_blaschke_nonneg {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) (hne : z ≠ w) :
    0 ≤ -Real.log ‖blaschkeFactor w z‖ := by
  have h := one_sub_sq_div_le_two_neg_log_blaschke hw hz hne
  have hnn : 0 ≤ (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj w * z‖ ^ 2 := by
    have h1 := one_sub_sq_nonneg (norm_nonneg w) hw.le
    have h2 := one_sub_sq_nonneg (norm_nonneg z) hz.le
    positivity
  linarith

private lemma blaschkeProduct_one_ne_zero {A : Multiset ℂ} {z : ℂ}
    (hne : ∀ w ∈ A, blaschkeFactor w z ≠ 0) : blaschkeProduct 1 A z ≠ 0 := by
  have h1 : ((1 : Circle) : ℂ) = 1 := rfl
  rw [blaschkeProduct_def, h1, one_mul]
  exact Multiset.prod_ne_zero (by simpa using hne)

private lemma blaschkeProduct_one_eq_zero_of_mem {A : Multiset ℂ} {w z : ℂ}
    (hw : w ∈ A) (h0 : blaschkeFactor w z = 0) : blaschkeProduct 1 A z = 0 := by
  have h1 : ((1 : Circle) : ℂ) = 1 := rfl
  rw [blaschkeProduct_def, h1, one_mul]
  exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨w, hw, h0⟩)

private lemma log_norm_blaschkeProduct_eq_sum (A : Multiset ℂ) (z : ℂ)
    (hne : ∀ w ∈ A, blaschkeFactor w z ≠ 0) :
    Real.log ‖blaschkeProduct 1 A z‖ =
      (A.map (fun w ↦ Real.log ‖blaschkeFactor w z‖)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [blaschkeProduct_zero]
  | cons a s ih =>
    have ha : blaschkeFactor a z ≠ 0 := hne a (Multiset.mem_cons_self a s)
    have hs : ∀ w ∈ s, blaschkeFactor w z ≠ 0 :=
      fun w hw ↦ hne w (Multiset.mem_cons_of_mem hw)
    have hps_ne : blaschkeProduct 1 s z ≠ 0 := blaschkeProduct_one_ne_zero hs
    rw [blaschkeProduct_cons, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ha)
      (norm_ne_zero_iff.mpr hps_ne), ih hs, Multiset.map_cons, Multiset.sum_cons]

private lemma far_zero_norm_bound {α r₀ r θ₀ θ : ℝ} {w : ℂ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ < 1)
    (hr_r₀ : r₀ ≤ r) (hr_α : α / 16 ≤ r) (_hr1 : r < 1)
    (hθ : |θ - θ₀| ≤ 2 * (1 - r₀)) (hw : ‖w‖ < 1)
    (hfar : ‖w‖ < α / 32 ∨ 2 * (1 - r₀) < 1 - ‖w‖ ∨
      8 * (1 - r₀) < |Complex.arg (w * Complex.exp (-(θ₀ : ℂ) * I))|) :
    ‖1 - conj w * polar r₀ θ₀‖ ≤ (100 / α) * ‖polar r θ - w‖ := by
  set φ := θ₀ + Complex.arg (w * Complex.exp (-(θ₀ : ℂ) * I))
  have hw_eq : polar ‖w‖ φ = w := polar_of_arg_shifted θ₀ w
  have hφ_le : |φ - θ₀| ≤ π := by
    have harg := Complex.abs_arg_le_pi (w * Complex.exp (-(θ₀ : ℂ) * I))
    simpa [φ] using harg
  have hzw_rad : r - ‖w‖ ≤ ‖polar r θ - w‖ := by
    have h1 := norm_sub_norm_le (polar r θ) w
    rwa [norm_polar (by linarith)] at h1
  have hnum_le : ‖1 - conj w * polar r₀ θ₀‖ ≤ (1 - r₀) + (1 - ‖w‖) + |φ - θ₀| := by
    have h := norm_one_sub_conj_polar_le hr₀0 hr₀1.le (norm_nonneg w) hw.le θ₀ φ
    rw [hw_eq, abs_sub_comm] at h
    exact h
  have hnum_le2 : ‖1 - conj w * polar r₀ θ₀‖ ≤ 2 := by
    calc ‖1 - conj w * polar r₀ θ₀‖ ≤ ‖(1 : ℂ)‖ + ‖conj w * polar r₀ θ₀‖ := norm_sub_le _ _
      _ = 1 + ‖w‖ * r₀ := by
        rw [norm_one, norm_mul, Complex.norm_conj, norm_polar hr₀0]
      _ ≤ 2 := by
        have hlt := mul_lt_one_of_nonneg_lt_one (norm_nonneg w) hw hr₀1
        linarith
  by_cases h1 : ‖w‖ < α / 32
  · have hge : α / 32 ≤ ‖polar r θ - w‖ := by linarith
    have h2_le : 2 ≤ (100 / α) * (α / 32) := by
      have hαne : α ≠ 0 := hα0.ne'
      rw [show (100 / α) * (α / 32) = 100 / 32 by field_simp [hαne]]
      norm_num
    have hmul := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ 100 / α)
    linarith
  · push Not at h1
    by_cases h3 : 8 * (1 - r₀) < |φ - θ₀|
    · have hθ_small : |θ - θ₀| ≤ (1 / 4) * |φ - θ₀| := by linarith
      have hch : (1 / 3) * |φ - θ₀| ≤ ‖Complex.exp (((φ - θ : ℝ) : ℂ) * I) - 1‖ := by
        have := norm_cexp_I_sub_one_ge_third hφ_le hθ_small
        have hsub : (φ - θ₀) - (θ - θ₀) = φ - θ := by ring
        rwa [hsub] at this
      have hch' : (1 / 3) * |φ - θ₀| ≤ ‖Complex.exp (((θ - φ : ℝ) : ℂ) * I) - 1‖ := by
        have heq : ‖Complex.exp (((θ - φ : ℝ) : ℂ) * I) - 1‖ =
            ‖Complex.exp (((φ - θ : ℝ) : ℂ) * I) - 1‖ := by
          rw [norm_cexp_I_sub_one_eq, norm_cexp_I_sub_one_eq,
            show (θ - φ) / 2 = -((φ - θ) / 2) by ring, Real.sin_neg, abs_neg]
        rwa [heq]
      have hsq : ((α / 72) * |φ - θ₀|) ^ 2 ≤ ‖polar r θ - w‖ ^ 2 := by
        have hsub_eq : polar r θ - w = polar r θ - polar ‖w‖ φ := by rw [hw_eq]
        rw [hsub_eq, norm_polar_sub_sq]
        have hr_nn : 0 ≤ r := by linarith
        have hrw : α ^ 2 / 512 ≤ r * ‖w‖ := by
          calc α ^ 2 / 512 = (α / 16) * (α / 32) := by ring
            _ ≤ r * ‖w‖ := mul_le_mul hr_α h1 (by positivity) hr_nn
        have hch2 : (1 / 9) * |φ - θ₀| ^ 2 ≤
            ‖Complex.exp (((θ - φ : ℝ) : ℂ) * I) - 1‖ ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hch' 2
          rw [mul_pow] at this
          linarith
        have hprod : (α ^ 2 / 512) * ((1 / 9) * |φ - θ₀| ^ 2) ≤
            r * ‖w‖ * ‖Complex.exp (((θ - φ : ℝ) : ℂ) * I) - 1‖ ^ 2 :=
          mul_le_mul hrw hch2 (by positivity) (mul_nonneg hr_nn (norm_nonneg w))
        have hnum : (α / 72) ^ 2 ≤ (α ^ 2 / 512) * (1 / 9) := by
          rw [div_pow]
          have : 0 ≤ α ^ 2 := sq_nonneg α
          linarith
        have hmul2 := mul_le_mul_of_nonneg_right hnum (sq_nonneg |φ - θ₀|)
        rw [mul_pow]
        linarith [sq_nonneg (r - ‖w‖)]
      have hge_ang : (α / 72) * |φ - θ₀| ≤ ‖polar r θ - w‖ :=
        le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
      have hφ_bound : |φ - θ₀| ≤ (72 / α) * ‖polar r θ - w‖ := by
        have hαne : α ≠ 0 := hα0.ne'
        have := mul_le_mul_of_nonneg_left hge_ang (by positivity : 0 ≤ 72 / α)
        have hcancel : (72 / α) * ((α / 72) * |φ - θ₀|) = |φ - θ₀| := by field_simp [hαne]
        linarith
      by_cases h2 : 2 * (1 - r₀) < 1 - ‖w‖
      · have hge_rad : (1 / 2) * (1 - ‖w‖) ≤ ‖polar r θ - w‖ := by linarith
        have h3_α : (3 : ℝ) ≤ 3 / α := by rw [le_div_iff₀ hα0]; linarith
        have h75_le : 3 + 72 / α ≤ 100 / α := by
          have hadd : 3 / α + 72 / α = 75 / α := by ring
          have hle : 75 / α ≤ 100 / α := div_le_div_of_nonneg_right (by norm_num) hα0.le
          linarith
        calc ‖1 - conj w * polar r₀ θ₀‖
            ≤ (3 / 2) * (1 - ‖w‖) + |φ - θ₀| := by linarith
          _ ≤ 3 * ‖polar r θ - w‖ + (72 / α) * ‖polar r θ - w‖ := by linarith
          _ = (3 + 72 / α) * ‖polar r θ - w‖ := by ring
          _ ≤ (100 / α) * ‖polar r θ - w‖ :=
              mul_le_mul_of_nonneg_right h75_le (norm_nonneg _)
      · push Not at h2
        have h1_le : (1 - r₀) + (1 - ‖w‖) + |φ - θ₀| ≤ (11 / 8) * |φ - θ₀| := by linarith
        have h99 : (11 / 8) * (72 / α) = 99 / α := by ring
        have h99_le : 99 / α ≤ 100 / α :=
          div_le_div_of_nonneg_right (by norm_num) hα0.le
        calc ‖1 - conj w * polar r₀ θ₀‖ ≤ (11 / 8) * |φ - θ₀| := hnum_le.trans h1_le
          _ ≤ (11 / 8) * ((72 / α) * ‖polar r θ - w‖) := by linarith
          _ = (99 / α) * ‖polar r θ - w‖ := by rw [← mul_assoc, h99]
          _ ≤ (100 / α) * ‖polar r θ - w‖ :=
            mul_le_mul_of_nonneg_right h99_le (norm_nonneg _)
    · push Not at h3
      have h2 : 2 * (1 - r₀) < 1 - ‖w‖ := by
        rcases hfar with hf1 | hf2 | hf3
        · linarith
        · exact hf2
        · exfalso; simp only [φ, add_sub_cancel_left] at h3; linarith
      have hge_rad : (1 / 2) * (1 - ‖w‖) ≤ ‖polar r θ - w‖ := by linarith
      have hnum_11 : ‖1 - conj w * polar r₀ θ₀‖ ≤ (11 / 2) * (1 - ‖w‖) := by linarith
      have h11_le : (11 : ℝ) ≤ 100 / α := by
        rw [le_div_iff₀ hα0]; linarith
      calc ‖1 - conj w * polar r₀ θ₀‖ ≤ 11 * ‖polar r θ - w‖ := by linarith
        _ ≤ (100 / α) * ‖polar r θ - w‖ :=
          mul_le_mul_of_nonneg_right h11_le (norm_nonneg _)

private lemma lintegral_bump_eq {c γ yw : ℝ} (hγ0 : 0 < γ) :
    ∫⁻ t, ENNReal.ofReal (if |t - c| ≤ (γ / 2) * yw then 1 / γ else 0) = ENNReal.ofReal yw := by
  have hset : {t : ℝ | |t - c| ≤ (γ / 2) * yw} = Icc (c - (γ / 2) * yw) (c + (γ / 2) * yw) := by
    ext t; simp only [mem_ofPred_eq, mem_Icc, abs_le]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have heq : (fun t ↦ ENNReal.ofReal (if |t - c| ≤ (γ / 2) * yw then 1 / γ else 0)) =
      (Icc (c - (γ / 2) * yw) (c + (γ / 2) * yw)).indicator (fun _ ↦ ENNReal.ofReal (1 / γ)) := by
    ext t
    have hmem : t ∈ Icc (c - (γ / 2) * yw) (c + (γ / 2) * yw) ↔ |t - c| ≤ (γ / 2) * yw := by
      rw [← hset]; rfl
    by_cases ht : |t - c| ≤ (γ / 2) * yw
    · simp [ht, hmem.mpr ht]
    · simp [ht, show ¬ t ∈ _ from mt hmem.mp ht]
  rw [heq, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; have hγne : γ ≠ 0 := hγ0.ne'; field_simp [hγne]; ring

/-- Pointwise bound on the near Blaschke term using the mollified bump integral. -/
private lemma near_blaschke_term_le {α γ r θ φ₀ : ℝ} {w : ℂ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hr_α : α / 16 ≤ r) (hr1 : r < 1)
    (hw_lo : α / 32 ≤ ‖w‖) (hw1 : ‖w‖ < 1)
    (hw_eq : polar ‖w‖ φ₀ = w)
    (habs : |φ₀ - θ| < 3 * π)
    (hnot_near : ∀ m : Fin 3, γ * (1 - ‖w‖) < |θ - (φ₀ + shiftVal m)|) :
    polar r θ ≠ w ∧
      ENNReal.ofReal (-Real.log ‖blaschkeFactor w (polar r θ)‖) ≤
        ENNReal.ofReal (46080 / (α ^ 2 * γ ^ 2)) *
          ∫⁻ t, ENNReal.ofReal (poisson1D (1 - r) θ t) *
            ∑ m : Fin 3, ENNReal.ofReal
              (if |t - (φ₀ + shiftVal m)| ≤ (γ / 2) * (1 - ‖w‖) then 1 / γ else 0) := by
  have hr_nn : 0 ≤ r := by linarith
  have hy_pos : 0 < 1 - r := by linarith
  have hyw_pos : 0 < 1 - ‖w‖ := by linarith
  obtain ⟨m, hm⟩ := exists_shift_abs_le_pi habs
  set φm := φ₀ + shiftVal m
  set d := |θ - φm|
  set y := 1 - r
  set yw := 1 - ‖w‖
  have hd_gt : γ * yw < d := hnot_near m
  have hd_pos : 0 < d := lt_trans (by positivity) hd_gt
  -- Lower bound on ‖polar r θ - w‖²
  have hch : (1 / 2) * d ≤ ‖Complex.exp (((θ - φm : ℝ) : ℂ) * I) - 1‖ := by
    have hm' : |θ - φm| ≤ π := by
      have heq : θ - φm = -(φ₀ - θ + shiftVal m) := by dsimp only [φm]; ring
      rw [heq, abs_neg]; exact hm
    exact half_abs_le_norm_cexp_I_sub_one hm'
  have hnorm_sq_ge : (α ^ 2 * γ ^ 2 / 10240) * (d ^ 2 + y ^ 2) ≤ ‖polar r θ - w‖ ^ 2 := by
    have hw_m : polar ‖w‖ φm = w := (polar_add_shiftVal ‖w‖ φ₀ m).trans hw_eq
    have hsub_eq : polar r θ - w = polar r θ - polar ‖w‖ φm := by rw [hw_m]
    rw [hsub_eq, norm_polar_sub_sq]
    have hch2 : (1 / 4) * d ^ 2 ≤ ‖Complex.exp (((θ - φm : ℝ) : ℂ) * I) - 1‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hch 2
      rw [mul_pow] at this
      linarith
    have hrw : α ^ 2 / 512 ≤ r * ‖w‖ := by
      calc α ^ 2 / 512 = (α / 16) * (α / 32) := by ring
        _ ≤ r * ‖w‖ := mul_le_mul hr_α hw_lo (by positivity) hr_nn
    have hang : (α ^ 2 / 2048) * d ^ 2 ≤
        r * ‖w‖ * ‖Complex.exp (((θ - φm : ℝ) : ℂ) * I) - 1‖ ^ 2 := by
      calc (α ^ 2 / 2048) * d ^ 2 = (α ^ 2 / 512) * ((1 / 4) * d ^ 2) := by ring
        _ ≤ r * ‖w‖ * ‖Complex.exp (((θ - φm : ℝ) : ℂ) * I) - 1‖ ^ 2 :=
            mul_le_mul hrw hch2 (by positivity) (mul_nonneg hr_nn (norm_nonneg w))
    have hrad_eq : (r - ‖w‖) ^ 2 = (yw - y) ^ 2 := by dsimp only [y, yw]; ring
    rw [hrad_eq]
    have hγ2 : γ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ hγ0.le hγ1 2; simpa using this
    by_cases hcase : y ≤ 2 * yw
    · have hdy : (γ / 2) * y ≤ d := by
        have := mul_le_mul_of_nonneg_left hcase (by positivity : 0 ≤ γ / 2)
        linarith
      have hdy2 : (γ ^ 2 / 4) * y ^ 2 ≤ d ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hdy 2
        rw [mul_pow, div_pow] at this
        linarith
      have hγd : γ ^ 2 * d ^ 2 ≤ d ^ 2 := by
        simpa using mul_le_mul_of_nonneg_right hγ2 (sq_nonneg d)
      have hsum : γ ^ 2 * (d ^ 2 + y ^ 2) ≤ 5 * d ^ 2 := by linarith
      have h1 : (α ^ 2 * γ ^ 2 / 10240) * (d ^ 2 + y ^ 2) ≤ (α ^ 2 / 2048) * d ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ α ^ 2 / 10240)
        linarith
      linarith [sq_nonneg (yw - y)]
    · push Not at hcase
      have hrad_lin : (1 / 2) * y ≤ y - yw := by linarith
      have hrad : (1 / 4) * y ^ 2 ≤ (yw - y) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hrad_lin 2
        rw [mul_pow] at this
        rw [show (yw - y) ^ 2 = (y - yw) ^ 2 by ring]
        linarith
      have hα2 : α ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ hα0.le hα1 2; simpa using this
      have hαγ : α ^ 2 * γ ^ 2 ≤ α ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hγ2 (sq_nonneg α)
      have hc1 : α ^ 2 * γ ^ 2 / 10240 ≤ α ^ 2 / 2048 := by linarith [sq_nonneg α]
      have hc2 : α ^ 2 * γ ^ 2 / 10240 ≤ 1 / 4 := by linarith
      have h1a := mul_le_mul_of_nonneg_right hc1 (sq_nonneg d)
      have h1b := mul_le_mul_of_nonneg_right hc2 (sq_nonneg y)
      linarith
  have hne : polar r θ ≠ w := by
    intro heq
    have hpos : 0 < (α ^ 2 * γ ^ 2 / 10240) * (d ^ 2 + y ^ 2) := by positivity
    rw [heq, sub_self, norm_zero, zero_pow two_ne_zero] at hnorm_sq_ge
    linarith
  refine ⟨hne, ?_⟩
  have hz1 : ‖polar r θ‖ < 1 := by rw [norm_polar hr_nn]; exact hr1
  have hlog_le : -Real.log ‖blaschkeFactor w (polar r θ)‖ ≤
      (20480 / (α ^ 2 * γ ^ 2)) * (y * yw / (d ^ 2 + y ^ 2)) := by
    have h1 := neg_log_blaschke_le hw1 hz1 hne
    rw [norm_polar hr_nn] at h1
    have hnum : (1 - ‖w‖ ^ 2) * (1 - r ^ 2) ≤ 4 * (y * yw) := by
      have ha : 1 - ‖w‖ ^ 2 ≤ 2 * yw := one_sub_sq_le_two_mul_one_sub hw1.le
      have hb : 1 - r ^ 2 ≤ 2 * y := one_sub_sq_le_two_mul_one_sub hr1.le
      have := mul_le_mul ha hb (one_sub_sq_nonneg hr_nn hr1.le) (by positivity)
      linarith
    have hden_pos : 0 < (α ^ 2 * γ ^ 2 / 10240) * (d ^ 2 + y ^ 2) := by positivity
    calc -Real.log ‖blaschkeFactor w (polar r θ)‖
        ≤ (1 / 2) * ((1 - ‖w‖ ^ 2) * (1 - r ^ 2) / ‖polar r θ - w‖ ^ 2) := h1
      _ ≤ (1 / 2) * ((4 * (y * yw)) / ((α ^ 2 * γ ^ 2 / 10240) * (d ^ 2 + y ^ 2))) := by
          gcongr
      _ = (20480 / (α ^ 2 * γ ^ 2)) * (y * yw / (d ^ 2 + y ^ 2)) := by
          have hαne : α ≠ 0 := hα0.ne'
          have hγne : γ ≠ 0 := hγ0.ne'
          field_simp [hαne, hγne]; ring
  -- Lower bound the bump integral
  let bm : ℝ → ℝ := fun t ↦ if |t - φm| ≤ (γ / 2) * yw then 1 / γ else 0
  have hbm_lint : ∫⁻ t, ENNReal.ofReal (bm t) = ENNReal.ofReal yw :=
    lintegral_bump_eq hγ0
  have hpt_bump : ∀ t, ENNReal.ofReal ((4 / 9) * (y / (d ^ 2 + y ^ 2))) * ENNReal.ofReal (bm t) ≤
      ENNReal.ofReal (poisson1D y θ t) * ENNReal.ofReal (bm t) := by
    intro t
    by_cases ht : |t - φm| ≤ (γ / 2) * yw
    · refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
      have htd : |θ - t| ≤ (3 / 2) * d := by
        have htri : |θ - t| ≤ |θ - φm| + |φm - t| := by
          calc |θ - t| = |(θ - φm) + (φm - t)| := by ring_nf
            _ ≤ |θ - φm| + |φm - t| := abs_add_le _ _
        rw [abs_sub_comm φm t] at htri
        linarith
      have hsq : (θ - t) ^ 2 + y ^ 2 ≤ (9 / 4) * (d ^ 2 + y ^ 2) := by
        have h1 : (θ - t) ^ 2 ≤ ((3 / 2) * d) ^ 2 := by
          rw [← sq_abs (θ - t)]
          exact pow_le_pow_left₀ (abs_nonneg _) htd 2
        rw [mul_pow] at h1
        have hyn : 0 ≤ y ^ 2 := sq_nonneg y
        linarith
      calc (4 / 9) * (y / (d ^ 2 + y ^ 2)) = y / ((9 / 4) * (d ^ 2 + y ^ 2)) := by
            field_simp
        _ ≤ y / ((θ - t) ^ 2 + y ^ 2) :=
            div_le_div_of_nonneg_left hy_pos.le (by positivity) hsq
        _ = poisson1D y θ t := rfl
    · simp [bm, ht]
  have hint_m : ENNReal.ofReal ((4 / 9) * (y * yw / (d ^ 2 + y ^ 2))) ≤
      ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) *
        ∑ m' : Fin 3, ENNReal.ofReal
          (if |t - (φ₀ + shiftVal m')| ≤ (γ / 2) * yw then 1 / γ else 0) := by
    calc ENNReal.ofReal ((4 / 9) * (y * yw / (d ^ 2 + y ^ 2)))
        = ENNReal.ofReal ((4 / 9) * (y / (d ^ 2 + y ^ 2))) * ENNReal.ofReal yw := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ = ENNReal.ofReal ((4 / 9) * (y / (d ^ 2 + y ^ 2))) * ∫⁻ t, ENNReal.ofReal (bm t) := by
          rw [hbm_lint]
      _ = ∫⁻ t, ENNReal.ofReal ((4 / 9) * (y / (d ^ 2 + y ^ 2))) * ENNReal.ofReal (bm t) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) * ENNReal.ofReal (bm t) :=
          lintegral_mono hpt_bump
      _ ≤ ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) *
            ∑ m' : Fin 3, ENNReal.ofReal
              (if |t - (φ₀ + shiftVal m')| ≤ (γ / 2) * yw then 1 / γ else 0) := by
          refine lintegral_mono fun t ↦ mul_le_mul_of_nonneg_left ?_ zero_le
          exact Finset.single_le_sum (f := fun m' : Fin 3 ↦
            ENNReal.ofReal (if |t - (φ₀ + shiftVal m')| ≤ (γ / 2) * yw then 1 / γ else 0))
            (fun _ _ ↦ zero_le) (Finset.mem_univ m)
  calc ENNReal.ofReal (-Real.log ‖blaschkeFactor w (polar r θ)‖)
      ≤ ENNReal.ofReal ((20480 / (α ^ 2 * γ ^ 2)) * (y * yw / (d ^ 2 + y ^ 2))) :=
        ENNReal.ofReal_le_ofReal hlog_le
    _ = ENNReal.ofReal (46080 / (α ^ 2 * γ ^ 2)) *
          ENNReal.ofReal ((4 / 9) * (y * yw / (d ^ 2 + y ^ 2))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (46080 / (α ^ 2 * γ ^ 2)) *
          ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) *
            ∑ m' : Fin 3, ENNReal.ofReal
              (if |t - (φ₀ + shiftVal m')| ≤ (γ / 2) * yw then 1 / γ else 0) :=
        mul_le_mul_of_nonneg_left hint_m zero_le

private lemma continuous_poissonKernel_polar_mul {z : ℂ} {ν : ℝ → ℝ}
    (hz : ‖z‖ < 1) (hν : Continuous ν) :
    Continuous (fun φ ↦ poissonKernel 0 z (polar 1 φ) * ν φ) :=
  ((TauCeti.continuousOn_poissonKernel (c := 0) (w := z) (s := sphere 0 1) (by
    rw [mem_sphere_zero_iff_norm]; exact hz.ne)).comp_continuous
    (by change Continuous (fun φ : ℝ ↦ ((1 : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * I)); fun_prop)
    (fun φ ↦ by rw [mem_sphere_zero_iff_norm, norm_polar zero_le_one])).mul hν

private lemma outer_neg_log_bound {α r₀ θ₀ r θ L lam_out : ℝ} {ν : ℝ → ℝ} {O : ℂ → ℂ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ < 1)
    (hr_ge_r₀ : r₀ ≤ r) (hr_ge_α : α / 16 ≤ r) (hr_lt1 : r < 1)
    (hθ_dist : |θ - θ₀| ≤ 2 * (1 - r₀)) (hL_pos : 0 < L) (hlam_nn : 0 ≤ lam_out)
    (hν_cont : Continuous ν) (hν_nn : ∀ φ, 0 ≤ ν φ)
    (hO_z₀_le : -Real.log ‖O (polar r₀ θ₀)‖ ≤ L)
    (hO_int : ∀ z ∈ ball (0 : ℂ) 1, -Real.log ‖O z‖ =
      (2 * π)⁻¹ * ∫ φ in (θ₀ - π)..(θ₀ + π), poissonKernel 0 z (polar 1 φ) * ν φ)
    (hout_le : ∫⁻ t, ENNReal.ofReal (poisson1D (1 - r) θ t) *
      ‖(let δ_cut := min π (8 * (1 - r₀))
        let ν₀ : ℝ → ℝ := fun u ↦ if u ∈ Icc (θ₀ - δ_cut) (θ₀ + δ_cut) then ν u else 0
        ν₀ t + ν₀ (t - 2 * π) + ν₀ (t + 2 * π))‖ₑ ≤ ENNReal.ofReal lam_out) :
    -Real.log ‖O (polar r θ)‖ ≤ 162 * L + (2 * π)⁻¹ * ((128 / α) * lam_out) := by
  set z₀ := polar r₀ θ₀
  set z := polar r θ
  set y := 1 - r
  set δ_cut := min π (8 * (1 - r₀))
  let ν₀ : ℝ → ℝ := fun t ↦ if t ∈ Icc (θ₀ - δ_cut) (θ₀ + δ_cut) then ν t else 0
  let g_out : ℝ → ℝ := fun t ↦ ν₀ t + ν₀ (t - 2 * π) + ν₀ (t + 2 * π)
  have hr_nn : 0 ≤ r := by linarith
  have hy_pos : 0 < y := by linarith
  have hδ_pos : 0 < δ_cut := lt_min Real.pi_pos (by linarith)
  have hδ_le_pi : δ_cut ≤ π := min_le_left _ _
  have hz₀_norm : ‖z₀‖ = r₀ := norm_polar hr₀0 θ₀
  have hz_norm : ‖z‖ = r := norm_polar hr_nn θ
  have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by rw [hz₀_norm]; exact hr₀1)
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by rw [hz_norm]; exact hr_lt1)
  have hν₀_meas : Measurable ν₀ := hν_cont.measurable.ite measurableSet_Icc measurable_const
  have hν₀_nn : ∀ t, 0 ≤ ν₀ t := fun t ↦ by dsimp only [ν₀]; split_ifs; exacts [hν_nn t, le_rfl]
  have hg_out_nn : ∀ t, 0 ≤ g_out t := fun t ↦ by
    dsimp only [g_out]; linarith [hν₀_nn t, hν₀_nn (t - 2 * π), hν₀_nn (t + 2 * π)]
  have hc_z : Continuous (fun φ ↦ poissonKernel 0 z (polar 1 φ) * ν φ) :=
    continuous_poissonKernel_polar_mul (by rw [hz_norm]; exact hr_lt1) hν_cont
  have hc_z₀ : Continuous (fun φ ↦ poissonKernel 0 z₀ (polar 1 φ) * ν φ) :=
    continuous_poissonKernel_polar_mul (by rw [hz₀_norm]; exact hr₀1) hν_cont
  have hsplit : ∫ φ in (θ₀ - π)..(θ₀ + π), poissonKernel 0 z (polar 1 φ) * ν φ =
      (∫ φ in (θ₀ - π)..(θ₀ - δ_cut), poissonKernel 0 z (polar 1 φ) * ν φ) +
      (∫ φ in (θ₀ - δ_cut)..(θ₀ + δ_cut), poissonKernel 0 z (polar 1 φ) * ν φ) +
      (∫ φ in (θ₀ + δ_cut)..(θ₀ + π), poissonKernel 0 z (polar 1 φ) * ν φ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hc_z.intervalIntegrable _ _) (hc_z.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
      (hc_z.intervalIntegrable _ _) (hc_z.intervalIntegrable _ _)]
  have hfar_tail :
      (∫ φ in (θ₀ - π)..(θ₀ - δ_cut), poissonKernel 0 z (polar 1 φ) * ν φ) +
      (∫ φ in (θ₀ + δ_cut)..(θ₀ + π), poissonKernel 0 z (polar 1 φ) * ν φ) ≤
      162 * (2 * π * L) := by
    by_cases hδ_eq : δ_cut = π
    · rw [hδ_eq, intervalIntegral.integral_same, intervalIntegral.integral_same, add_zero]
      positivity
    · have hδ_8 : δ_cut = 8 * (1 - r₀) := (min_choice π (8 * (1 - r₀))).resolve_left hδ_eq
      have htail_mono : ∀ u v : ℝ, u ≤ v →
          (∀ φ ∈ Icc u v, 8 * (1 - r₀) ≤ |φ - θ₀| ∧ |φ - θ₀| ≤ π) →
          ∫ φ in u..v, poissonKernel 0 z (polar 1 φ) * ν φ ≤
            162 * ∫ φ in u..v, poissonKernel 0 z₀ (polar 1 φ) * ν φ := by
        intro u v huv hbd_φ
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on huv (hc_z.intervalIntegrable _ _)
          ((hc_z₀.intervalIntegrable _ _).const_mul _) fun φ hφ ↦ ?_
        have hker := far_outer_poissonKernel_le hr₀0 hr₀1 hr_ge_r₀ hr_lt1 hθ_dist
          (hbd_φ φ hφ).1 (hbd_φ φ hφ).2
        linarith [mul_le_mul_of_nonneg_right hker (hν_nn φ)]
      have hL_tail := htail_mono (θ₀ - π) (θ₀ - δ_cut) (by linarith) fun φ hφ ↦ by
        rw [abs_of_nonpos (by linarith [hφ.2])]; exact ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
      have hR_tail := htail_mono (θ₀ + δ_cut) (θ₀ + π) (by linarith) fun φ hφ ↦ by
        rw [abs_of_nonneg (by linarith [hφ.1])]; exact ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
      have hmid_nn : 0 ≤ ∫ φ in (θ₀ - δ_cut)..(θ₀ + δ_cut),
          poissonKernel 0 z₀ (polar 1 φ) * ν φ :=
        intervalIntegral.integral_nonneg (by linarith) fun φ _ ↦
          mul_nonneg (TauCeti.poissonKernel_nonneg (by
            simp only [sub_zero, hz₀_norm, norm_polar zero_le_one]; exact hr₀1.le)) (hν_nn φ)
      have hsum_z₀ : (∫ φ in (θ₀ - π)..(θ₀ - δ_cut), poissonKernel 0 z₀ (polar 1 φ) * ν φ) +
          (∫ φ in (θ₀ - δ_cut)..(θ₀ + δ_cut), poissonKernel 0 z₀ (polar 1 φ) * ν φ) +
          (∫ φ in (θ₀ + δ_cut)..(θ₀ + π), poissonKernel 0 z₀ (polar 1 φ) * ν φ) =
          ∫ φ in (θ₀ - π)..(θ₀ + π), poissonKernel 0 z₀ (polar 1 φ) * ν φ := by
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hc_z₀.intervalIntegrable _ _) (hc_z₀.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals
          (hc_z₀.intervalIntegrable _ _) (hc_z₀.intervalIntegrable _ _)]
      have hfull_le : ∫ φ in (θ₀ - π)..(θ₀ + π), poissonKernel 0 z₀ (polar 1 φ) * ν φ ≤
          2 * π * L := by
        have hEq := hO_int z₀ hz₀_ball
        have h2pi : (0 : ℝ) < 2 * π := by positivity
        have := mul_le_mul_of_nonneg_left hO_z₀_le h2pi.le
        rwa [hEq, mul_inv_cancel_left₀ h2pi.ne'] at this
      linarith
  have hnear_out : ∫ φ in (θ₀ - δ_cut)..(θ₀ + δ_cut), poissonKernel 0 z (polar 1 φ) * ν φ ≤
      (128 / α) * lam_out := by
    have hg_out_eq : ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) * ‖g_out t‖ₑ =
        ∫⁻ φ in Icc (θ₀ - δ_cut) (θ₀ + δ_cut),
          ENNReal.ofReal ((poisson1D y θ φ + poisson1D y θ (φ + 2 * π) +
            poisson1D y θ (φ - 2 * π)) * ν φ) := by
      have hexp : ∀ t, ENNReal.ofReal (poisson1D y θ t) * ‖g_out t‖ₑ =
          ENNReal.ofReal (poisson1D y θ t) * ENNReal.ofReal (ν₀ t) +
          ENNReal.ofReal (poisson1D y θ t) * ENNReal.ofReal (ν₀ (t - 2 * π)) +
          ENNReal.ofReal (poisson1D y θ t) * ENNReal.ofReal (ν₀ (t + 2 * π)) := fun t ↦ by
        rw [Real.eNorm_eq_ofReal (hg_out_nn t)]
        dsimp only [g_out]
        rw [ENNReal.ofReal_add (add_nonneg (hν₀_nn _) (hν₀_nn _)) (hν₀_nn _),
          ENNReal.ofReal_add (hν₀_nn _) (hν₀_nn _), mul_add, mul_add]
      simp_rw [hexp]
      have hp_meas : Measurable (fun t ↦ ENNReal.ofReal (poisson1D y θ t)) :=
        (Continuous.div continuous_const
          (((continuous_const.sub continuous_id).pow 2).add continuous_const)
          fun _ ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _)
            (sq_pos_of_pos hy_pos))).measurable.ennreal_ofReal
      have hm1 : Measurable (fun t ↦ ENNReal.ofReal (poisson1D y θ t) *
          ENNReal.ofReal (ν₀ t)) := hp_meas.mul hν₀_meas.ennreal_ofReal
      have hm2 : Measurable (fun t ↦ ENNReal.ofReal (poisson1D y θ t) *
          ENNReal.ofReal (ν₀ (t - 2 * π))) :=
        hp_meas.mul (hν₀_meas.comp (measurable_id.sub measurable_const)).ennreal_ofReal
      have hm12 : Measurable (fun t ↦
          ENNReal.ofReal (poisson1D y θ t) * ENNReal.ofReal (ν₀ t) +
          ENNReal.ofReal (poisson1D y θ t) * ENNReal.ofReal (ν₀ (t - 2 * π))) := hm1.add hm2
      rw [lintegral_add_left hm12, lintegral_add_left hm1]
      have hs2 : ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) * ENNReal.ofReal (ν₀ (t - 2 * π)) =
          ∫⁻ φ, ENNReal.ofReal (poisson1D y θ (φ + 2 * π)) * ENNReal.ofReal (ν₀ φ) := by
        rw [← lintegral_add_right_eq_self
          (fun t ↦ ENNReal.ofReal (poisson1D y θ t) * ENNReal.ofReal (ν₀ (t - 2 * π))) (2 * π)]
        simp
      have hs3 : ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) * ENNReal.ofReal (ν₀ (t + 2 * π)) =
          ∫⁻ φ, ENNReal.ofReal (poisson1D y θ (φ - 2 * π)) * ENNReal.ofReal (ν₀ φ) := by
        rw [← lintegral_sub_right_eq_self
          (fun t ↦ ENNReal.ofReal (poisson1D y θ t) * ENNReal.ofReal (ν₀ (t + 2 * π))) (2 * π)]
        simp
      rw [hs2, hs3]
      have hm2' : Measurable (fun φ ↦ ENNReal.ofReal (poisson1D y θ (φ + 2 * π)) *
          ENNReal.ofReal (ν₀ φ)) :=
        (hp_meas.comp (measurable_id.add measurable_const)).mul hν₀_meas.ennreal_ofReal
      have hm12' : Measurable (fun φ ↦
          ENNReal.ofReal (poisson1D y θ φ) * ENNReal.ofReal (ν₀ φ) +
          ENNReal.ofReal (poisson1D y θ (φ + 2 * π)) * ENNReal.ofReal (ν₀ φ)) := hm1.add hm2'
      rw [← lintegral_add_left hm1, ← lintegral_add_left hm12',
        ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun φ ↦ ?_
      by_cases hφ : φ ∈ Icc (θ₀ - δ_cut) (θ₀ + δ_cut)
      · simp only [Set.indicator_of_mem hφ, ν₀, hφ, ↓reduceIte]
        rw [← add_mul, ← add_mul,
          ← ENNReal.ofReal_add (poisson1D_nonneg hy_pos.le _ _)
            (poisson1D_nonneg hy_pos.le _ _),
          ← ENNReal.ofReal_add (add_nonneg (poisson1D_nonneg hy_pos.le _ _)
            (poisson1D_nonneg hy_pos.le _ _)) (poisson1D_nonneg hy_pos.le _ _),
          ← ENNReal.ofReal_mul (by
            linarith [poisson1D_nonneg hy_pos.le θ φ,
              poisson1D_nonneg hy_pos.le θ (φ + 2 * π),
              poisson1D_nonneg hy_pos.le θ (φ - 2 * π)])]
      · simp only [Set.indicator_of_notMem hφ, ν₀, hφ, ↓reduceIte, ENNReal.ofReal_zero,
          mul_zero, add_zero]
    have hnear_ofReal : ENNReal.ofReal (∫ φ in (θ₀ - δ_cut)..(θ₀ + δ_cut),
          poissonKernel 0 z (polar 1 φ) * ν φ) ≤ ENNReal.ofReal ((128 / α) * lam_out) := by
      rw [intervalIntegral.integral_of_le (by linarith : θ₀ - δ_cut ≤ θ₀ + δ_cut),
        ofReal_integral_eq_lintegral_ofReal hc_z.integrableOn_Ioc
          (Eventually.of_forall fun φ ↦ mul_nonneg (TauCeti.poissonKernel_nonneg (by
            simp only [sub_zero, hz_norm, norm_polar zero_le_one]; exact hr_lt1.le)) (hν_nn φ)),
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      calc ∫⁻ φ in Icc (θ₀ - δ_cut) (θ₀ + δ_cut),
            ENNReal.ofReal (poissonKernel 0 z (polar 1 φ) * ν φ)
          ≤ ∫⁻ φ in Icc (θ₀ - δ_cut) (θ₀ + δ_cut),
              ENNReal.ofReal (128 / α) *
                ENNReal.ofReal ((poisson1D y θ φ + poisson1D y θ (φ + 2 * π) +
                  poisson1D y θ (φ - 2 * π)) * ν φ) := by
            refine setLIntegral_mono' measurableSet_Icc fun φ hφ ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have habs : |φ - θ| < 3 * π := by
              have htri : |φ - θ| ≤ |φ - θ₀| + |θ - θ₀| := by
                calc |φ - θ| = |(φ - θ₀) - (θ - θ₀)| := by ring_nf
                  _ ≤ |φ - θ₀| + |θ - θ₀| := abs_sub _ _
              have h1 : |φ - θ₀| ≤ π := by
                rw [abs_le]; constructor <;> linarith [hφ.1, hφ.2]
              linarith [Real.pi_gt_three]
            have hker := near_outer_poissonKernel_le hα0 hα1 hr_ge_α hr_lt1 habs
            calc poissonKernel 0 z (polar 1 φ) * ν φ
                ≤ ((128 / α) * (poisson1D y θ φ + poisson1D y θ (φ + 2 * π) +
                    poisson1D y θ (φ - 2 * π))) * ν φ :=
                  mul_le_mul_of_nonneg_right hker (hν_nn φ)
              _ = (128 / α) * ((poisson1D y θ φ + poisson1D y θ (φ + 2 * π) +
                    poisson1D y θ (φ - 2 * π)) * ν φ) := by ring
        _ = ENNReal.ofReal (128 / α) *
              ∫⁻ φ in Icc (θ₀ - δ_cut) (θ₀ + δ_cut),
                ENNReal.ofReal ((poisson1D y θ φ + poisson1D y θ (φ + 2 * π) +
                  poisson1D y θ (φ - 2 * π)) * ν φ) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (128 / α) *
              ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) * ‖g_out t‖ₑ := by rw [hg_out_eq]
        _ ≤ ENNReal.ofReal (128 / α) * ENNReal.ofReal lam_out := by gcongr
        _ = ENNReal.ofReal ((128 / α) * lam_out) := (ENNReal.ofReal_mul (by positivity)).symm
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hnear_ofReal
  rw [hO_int z hz_ball, hsplit]
  have hsum_le : (∫ φ in (θ₀ - π)..(θ₀ - δ_cut), poissonKernel 0 z (polar 1 φ) * ν φ) +
      (∫ φ in (θ₀ - δ_cut)..(θ₀ + δ_cut), poissonKernel 0 z (polar 1 φ) * ν φ) +
      (∫ φ in (θ₀ + δ_cut)..(θ₀ + π), poissonKernel 0 z (polar 1 φ) * ν φ) ≤
      162 * (2 * π * L) + (128 / α) * lam_out := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ (2 * π)⁻¹)
  have h162 : (2 * π)⁻¹ * (162 * (2 * π * L) + (128 / α) * lam_out) =
      162 * L + (2 * π)⁻¹ * ((128 / α) * lam_out) := by
    have hpine : π ≠ 0 := Real.pi_ne_zero
    field_simp [hpine]
  linarith

private noncomputable def shiftArg (θ₀ : ℝ) (w : ℂ) : ℝ :=
  θ₀ + Complex.arg (w * Complex.exp (-(θ₀ : ℂ) * I))

private noncomputable def nearBump (θ₀ γ : ℝ) (w : ℂ) (m : Fin 3) (t : ℝ) : ℝ :=
  if |t - (shiftArg θ₀ w + shiftVal m)| ≤ (γ / 2) * (1 - ‖w‖) then 1 / γ else 0

private lemma nearBump_meas (θ₀ γ : ℝ) (w : ℂ) (m : Fin 3) :
    Measurable (nearBump θ₀ γ w m) :=
  Measurable.ite (measurableSet_le
    (continuous_abs.comp (continuous_id.sub continuous_const)).measurable measurable_const)
    measurable_const measurable_const

private lemma nearBump_enorm_and_lintegral {θ₀ γ M : ℝ} {A_near : Multiset ℂ}
    (hγ_pos : 0 < γ) (hA_near : ∀ w ∈ A_near, ‖w‖ < 1)
    (hmass : (A_near.map (fun w ↦ 1 - ‖w‖)).sum ≤ M) :
    (∀ t, ‖(A_near.map (fun w ↦ ∑ m : Fin 3, nearBump θ₀ γ w m t)).sum‖ₑ =
      (A_near.map (fun w ↦ ∑ m : Fin 3, ENNReal.ofReal (nearBump θ₀ γ w m t))).sum) ∧
    ∫⁻ t, ‖(A_near.map (fun w ↦ ∑ m : Fin 3, nearBump θ₀ γ w m t)).sum‖ₑ ≤
      ENNReal.ofReal (3 * M) := by
  have hbump_nn : ∀ w m t, 0 ≤ nearBump θ₀ γ w m t := fun w m t ↦ by
    dsimp only [nearBump]; split_ifs
    · positivity
    · exact le_rfl
  have hbump_lint : ∀ w ∈ A_near, ∀ m : Fin 3,
      ∫⁻ t, ENNReal.ofReal (nearBump θ₀ γ w m t) = ENNReal.ofReal (1 - ‖w‖) :=
    fun _ _ _ ↦ lintegral_bump_eq hγ_pos
  have hg_enorm : ∀ t, ‖(A_near.map (fun w ↦ ∑ m : Fin 3, nearBump θ₀ γ w m t)).sum‖ₑ =
      (A_near.map (fun w ↦ ∑ m : Fin 3, ENNReal.ofReal (nearBump θ₀ γ w m t))).sum := fun t ↦ by
    have hnn : 0 ≤ (A_near.map (fun w ↦ ∑ m : Fin 3, nearBump θ₀ γ w m t)).sum :=
      Multiset.sum_nonneg fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨w, _, rfl⟩
        exact Finset.sum_nonneg fun m _ ↦ hbump_nn w m t
    rw [Real.eNorm_eq_ofReal hnn]
    have hsum_ofReal : ∀ S : Multiset ℝ, (∀ x ∈ S, 0 ≤ x) →
        ENNReal.ofReal S.sum = (S.map ENNReal.ofReal).sum := by
      intro S; induction S using Multiset.induction_on with
      | empty => intro _; simp
      | cons x s ih =>
        intro hxs
        rw [Multiset.sum_cons, ENNReal.ofReal_add (hxs x (Multiset.mem_cons_self _ _))
          (Multiset.sum_nonneg fun y hy ↦ hxs y (Multiset.mem_cons_of_mem hy)),
          Multiset.map_cons, Multiset.sum_cons, ih fun y hy ↦ hxs y (Multiset.mem_cons_of_mem hy)]
    rw [hsum_ofReal _ (fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨w, _, rfl⟩
      exact Finset.sum_nonneg fun m _ ↦ hbump_nn w m t), Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun w _ ↦
      ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hbump_nn w m t)
  refine ⟨hg_enorm, ?_⟩
  simp_rw [hg_enorm]
  have hlint_ms : ∀ S : Multiset ℂ, (∀ w ∈ S, w ∈ A_near) →
      ∫⁻ t, (S.map (fun w ↦ ∑ m : Fin 3, ENNReal.ofReal (nearBump θ₀ γ w m t))).sum =
        (S.map (fun w ↦ ENNReal.ofReal (3 * (1 - ‖w‖)))).sum := by
    intro S; induction S using Multiset.induction_on with
    | empty => intro _; simp
    | cons w s ih =>
      intro hsub
      have hw : w ∈ A_near := hsub w (Multiset.mem_cons_self _ _)
      simp only [Multiset.map_cons, Multiset.sum_cons]
      have hm1 : Measurable (fun t ↦ ∑ m : Fin 3, ENNReal.ofReal (nearBump θ₀ γ w m t)) :=
        Finset.measurable_sum _ fun m _ ↦ (nearBump_meas θ₀ γ w m).ennreal_ofReal
      rw [lintegral_add_left hm1, ih fun u hu ↦ hsub u (Multiset.mem_cons_of_mem hu)]
      congr 1
      rw [lintegral_finsetSum _ fun m _ ↦ (nearBump_meas θ₀ γ w m).ennreal_ofReal]
      simp_rw [hbump_lint w hw]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have haux : ∀ S : Multiset ℂ, (∀ w ∈ S, ‖w‖ < 1) →
      (S.map (fun w ↦ ENNReal.ofReal (3 * (1 - ‖w‖)))).sum =
        ENNReal.ofReal (3 * (S.map (fun w ↦ 1 - ‖w‖)).sum) := by
    intro S; induction S using Multiset.induction_on with
    | empty => intro _; simp
    | cons w s ih =>
      intro hlt
      have hw1 : ‖w‖ < 1 := hlt w (Multiset.mem_cons_self _ _)
      have hs : ∀ u ∈ s, ‖u‖ < 1 := fun u hu ↦ hlt u (Multiset.mem_cons_of_mem hu)
      simp only [Multiset.map_cons, Multiset.sum_cons, ih hs]
      have hsnn : 0 ≤ (s.map (fun u ↦ 1 - ‖u‖)).sum :=
        Multiset.sum_nonneg fun x hx ↦ by
          rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩; linarith [hs u hu]
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  rw [hlint_ms A_near (fun _ h ↦ h), haux A_near hA_near]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma blaschke_neg_log_bounds {α r₀ r θ₀ θ γ L lam_near : ℝ}
    {A A_near A_far : Multiset ℂ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ < 1)
    (hr_ge_r₀ : r₀ ≤ r) (hr_ge_α : α / 16 ≤ r) (hr_lt1 : r < 1)
    (hθ_dist : |θ - θ₀| ≤ 2 * (1 - r₀)) (hγ_pos : 0 < γ) (hγ_le1 : γ ≤ 1)
    (hlam_nn : 0 ≤ lam_near) (hA : ∀ w ∈ A, ‖w‖ < 1) (hA_split : A_near + A_far = A)
    (hnear_spec : ∀ w ∈ A_near, α / 32 ≤ ‖w‖ ∧ 1 - ‖w‖ ≤ 2 * (1 - r₀) ∧
      |shiftArg θ₀ w - θ₀| ≤ 8 * (1 - r₀))
    (hfar_spec : ∀ w ∈ A_far, ¬ (α / 32 ≤ ‖w‖ ∧ 1 - ‖w‖ ≤ 2 * (1 - r₀) ∧
      |shiftArg θ₀ w - θ₀| ≤ 8 * (1 - r₀)))
    (hB_sq_sum : (A.map (fun w ↦ (1 - ‖w‖ ^ 2) * (1 - r₀ ^ 2) /
      ‖1 - conj w * polar r₀ θ₀‖ ^ 2)).sum ≤ 2 * L)
    (hnot_near : ∀ w ∈ A_near, ∀ m : Fin 3, γ * (1 - ‖w‖) < |θ - (shiftArg θ₀ w + shiftVal m)|)
    (hbl_le_lam : ∫⁻ t, ENNReal.ofReal (poisson1D (1 - r) θ t) *
      (A_near.map (fun w ↦ ∑ m : Fin 3, ENNReal.ofReal (nearBump θ₀ γ w m t))).sum ≤
      ENNReal.ofReal lam_near) :
    (∀ w ∈ A, polar r θ ≠ w) ∧
    (A_far.map (fun w ↦ -Real.log ‖blaschkeFactor w (polar r θ)‖)).sum ≤ (20000 / α ^ 2) * L ∧
    (A_near.map (fun w ↦ -Real.log ‖blaschkeFactor w (polar r θ)‖)).sum ≤
      (46080 / (α ^ 2 * γ ^ 2)) * lam_near := by
  set z₀ := polar r₀ θ₀
  set z := polar r θ
  set y := 1 - r
  have hy_pos : 0 < y := by linarith
  have hz₀_norm : ‖z₀‖ = r₀ := norm_polar hr₀0 θ₀
  have hz_norm : ‖z‖ = r := norm_polar (by linarith) θ
  have hA_near : ∀ w ∈ A_near, ‖w‖ < 1 := fun w hw ↦
    hA w (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inl hw))
  have hA_far : ∀ w ∈ A_far, ‖w‖ < 1 := fun w hw ↦
    hA w (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inr hw))
  have hfar_term : ∀ w ∈ A_far, z ≠ w ∧
      -Real.log ‖blaschkeFactor w z‖ ≤
        (10000 / α ^ 2) * ((1 - ‖w‖ ^ 2) * (1 - r₀ ^ 2) / ‖1 - conj w * z₀‖ ^ 2) := by
    intro w hw
    have hw1 : ‖w‖ < 1 := hA_far w hw
    have hfar_disj : ‖w‖ < α / 32 ∨ 2 * (1 - r₀) < 1 - ‖w‖ ∨
        8 * (1 - r₀) < |Complex.arg (w * Complex.exp (-(θ₀ : ℂ) * I))| := by
      have hnot := hfar_spec w hw
      dsimp only [shiftArg] at hnot; simp only [add_sub_cancel_left] at hnot
      by_contra hc; push Not at hc; exact hnot ⟨hc.1, hc.2.1, hc.2.2⟩
    have hbd_far := far_zero_norm_bound hα0 hα1 hr₀0 hr₀1 hr_ge_r₀ hr_ge_α hr_lt1 hθ_dist
      hw1 hfar_disj
    have hden0_pos : 0 < ‖1 - conj w * z₀‖ :=
      norm_pos_iff.mpr (one_sub_conj_mul_ne_zero hw1 (by rw [hz₀_norm]; exact hr₀1))
    have hne_w : z ≠ w := by
      intro heq; dsimp only [z] at heq; rw [heq, sub_self, norm_zero, mul_zero] at hbd_far; linarith
    refine ⟨hne_w, ?_⟩
    have h1 := neg_log_blaschke_le hw1 (by rw [hz_norm]; exact hr_lt1) hne_w
    rw [hz_norm] at h1
    have hsq : ‖1 - conj w * z₀‖ ^ 2 ≤ (10000 / α ^ 2) * ‖z - w‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hbd_far 2
      rw [mul_pow, div_pow] at this; linarith
    have hzw_pos : 0 < ‖z - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_w))
    have h1r : 1 - r ^ 2 ≤ 2 * (1 - r₀ ^ 2) :=
      one_sub_sq_le_two_one_sub_sq hr₀0 hr_ge_r₀ hr_lt1.le
    have h1w_nn : 0 ≤ 1 - ‖w‖ ^ 2 := one_sub_sq_nonneg (norm_nonneg w) hw1.le
    have h1r₀_nn : 0 ≤ 1 - r₀ ^ 2 := one_sub_sq_nonneg hr₀0 hr₀1.le
    calc -Real.log ‖blaschkeFactor w z‖
        ≤ (1 / 2) * ((1 - ‖w‖ ^ 2) * (1 - r ^ 2) / ‖z - w‖ ^ 2) := h1
      _ ≤ (1 / 2) * ((1 - ‖w‖ ^ 2) * (2 * (1 - r₀ ^ 2)) / ‖z - w‖ ^ 2) := by gcongr
      _ = (1 - ‖w‖ ^ 2) * (1 - r₀ ^ 2) / ‖z - w‖ ^ 2 := by ring
      _ ≤ (10000 / α ^ 2) * ((1 - ‖w‖ ^ 2) * (1 - r₀ ^ 2) / ‖1 - conj w * z₀‖ ^ 2) := by
          rw [mul_div_assoc', div_le_div_iff₀ hzw_pos (pow_pos hden0_pos 2)]
          have := mul_le_mul_of_nonneg_left hsq (mul_nonneg h1w_nn h1r₀_nn); linarith
  have hfar_sum : (A_far.map (fun w ↦ -Real.log ‖blaschkeFactor w z‖)).sum ≤
      (20000 / α ^ 2) * L := by
    have h1 : (A_far.map (fun w ↦ -Real.log ‖blaschkeFactor w z‖)).sum ≤
        (A_far.map (fun w ↦ (10000 / α ^ 2) *
          ((1 - ‖w‖ ^ 2) * (1 - r₀ ^ 2) / ‖1 - conj w * z₀‖ ^ 2))).sum :=
      Multiset.sum_map_le_sum_map _ _ fun w hw ↦ (hfar_term w hw).2
    rw [Multiset.sum_map_mul_left] at h1
    have h2 : (A_far.map (fun w ↦ (1 - ‖w‖ ^ 2) * (1 - r₀ ^ 2) / ‖1 - conj w * z₀‖ ^ 2)).sum ≤
        (A.map (fun w ↦ (1 - ‖w‖ ^ 2) * (1 - r₀ ^ 2) / ‖1 - conj w * z₀‖ ^ 2)).sum := by
      rw [← hA_split, Multiset.map_add, Multiset.sum_add]
      have hnn : 0 ≤ (A_near.map (fun w ↦ (1 - ‖w‖ ^ 2) * (1 - r₀ ^ 2) /
          ‖1 - conj w * z₀‖ ^ 2)).sum :=
        Multiset.sum_nonneg fun x hx ↦ by
          rcases Multiset.mem_map.mp hx with ⟨w, hw, rfl⟩
          have := one_sub_sq_nonneg (norm_nonneg w) (hA_near w hw).le
          have := one_sub_sq_nonneg hr₀0 hr₀1.le; positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left (h2.trans hB_sq_sum) (by positivity : 0 ≤ 10000 / α ^ 2)
    have heq : (10000 / α ^ 2) * (2 * L) = (20000 / α ^ 2) * L := by ring
    linarith
  have hnear_term : ∀ w ∈ A_near, z ≠ w ∧
      ENNReal.ofReal (-Real.log ‖blaschkeFactor w z‖) ≤
        ENNReal.ofReal (46080 / (α ^ 2 * γ ^ 2)) *
          ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) *
            ∑ m : Fin 3, ENNReal.ofReal (nearBump θ₀ γ w m t) := by
    intro w hw
    have habs : |shiftArg θ₀ w - θ| < 3 * π := by
      have htri : |shiftArg θ₀ w - θ| ≤ |shiftArg θ₀ w - θ₀| + |θ - θ₀| := by
        calc |shiftArg θ₀ w - θ| = |(shiftArg θ₀ w - θ₀) - (θ - θ₀)| := by ring_nf
          _ ≤ |shiftArg θ₀ w - θ₀| + |θ - θ₀| := abs_sub _ _
      have harg : |shiftArg θ₀ w - θ₀| ≤ π := by
        simpa [shiftArg] using Complex.abs_arg_le_pi (w * Complex.exp (-(θ₀ : ℂ) * I))
      linarith [Real.pi_gt_three]
    exact near_blaschke_term_le hα0 hα1 hγ_pos hγ_le1 hr_ge_α hr_lt1 (hnear_spec w hw).1
      (hA_near w hw) (polar_of_arg_shifted θ₀ w) habs (hnot_near w hw)
  have hnear_sum : (A_near.map (fun w ↦ -Real.log ‖blaschkeFactor w z‖)).sum ≤
      (46080 / (α ^ 2 * γ ^ 2)) * lam_near := by
    have hp_meas : Measurable (fun t ↦ ENNReal.ofReal (poisson1D y θ t)) :=
      (Continuous.div continuous_const
        (((continuous_const.sub continuous_id).pow 2).add continuous_const)
        fun _ ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _)
          (sq_pos_of_pos hy_pos))).measurable.ennreal_ofReal
    have hms_sum : ∀ S : Multiset ℂ, (∀ w ∈ S, w ∈ A_near) →
        ENNReal.ofReal (S.map (fun w ↦ -Real.log ‖blaschkeFactor w z‖)).sum ≤
          ENNReal.ofReal (46080 / (α ^ 2 * γ ^ 2)) *
            ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) *
              (S.map (fun w ↦ ∑ m : Fin 3, ENNReal.ofReal (nearBump θ₀ γ w m t))).sum := by
      intro S; induction S using Multiset.induction_on with
      | empty => intro _; simp
      | cons w s ih =>
        intro hsub
        have hw : w ∈ A_near := hsub w (Multiset.mem_cons_self _ _)
        have hs : ∀ u ∈ s, u ∈ A_near := fun u hu ↦ hsub u (Multiset.mem_cons_of_mem hu)
        have hw_nn : 0 ≤ -Real.log ‖blaschkeFactor w z‖ :=
          neg_log_blaschke_nonneg (hA_near w hw) (by rw [hz_norm]; exact hr_lt1) (hnear_term w hw).1
        have hs_nn : 0 ≤ (s.map (fun u ↦ -Real.log ‖blaschkeFactor u z‖)).sum :=
          Multiset.sum_nonneg fun x hx ↦ by
            rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩
            exact neg_log_blaschke_nonneg (hA_near u (hs u hu))
              (by rw [hz_norm]; exact hr_lt1) (hnear_term u (hs u hu)).1
        simp only [Multiset.map_cons, Multiset.sum_cons]
        rw [ENNReal.ofReal_add hw_nn hs_nn]
        have hm1 : Measurable (fun t ↦ ENNReal.ofReal (poisson1D y θ t) *
            ∑ m : Fin 3, ENNReal.ofReal (nearBump θ₀ γ w m t)) :=
          hp_meas.mul (Finset.measurable_sum _ fun m _ ↦ (nearBump_meas θ₀ γ w m).ennreal_ofReal)
        have hadd_int : ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) *
              ((∑ m : Fin 3, ENNReal.ofReal (nearBump θ₀ γ w m t)) +
                (s.map (fun u ↦ ∑ m : Fin 3, ENNReal.ofReal (nearBump θ₀ γ u m t))).sum) =
            (∫⁻ t, ENNReal.ofReal (poisson1D y θ t) *
                ∑ m : Fin 3, ENNReal.ofReal (nearBump θ₀ γ w m t)) +
              ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) *
                (s.map (fun u ↦ ∑ m : Fin 3, ENNReal.ofReal (nearBump θ₀ γ u m t))).sum := by
          simp_rw [mul_add]; exact lintegral_add_left hm1 _
        rw [hadd_int, mul_add]
        exact add_le_add (hnear_term w hw).2 (ih hs)
    have hof : ENNReal.ofReal (A_near.map (fun w ↦ -Real.log ‖blaschkeFactor w z‖)).sum ≤
        ENNReal.ofReal ((46080 / (α ^ 2 * γ ^ 2)) * lam_near) :=
      calc ENNReal.ofReal (A_near.map (fun w ↦ -Real.log ‖blaschkeFactor w z‖)).sum
          ≤ ENNReal.ofReal (46080 / (α ^ 2 * γ ^ 2)) *
              ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) *
                (A_near.map (fun w ↦ ∑ m : Fin 3, ENNReal.ofReal (nearBump θ₀ γ w m t))).sum :=
            hms_sum A_near fun _ h ↦ h
        _ ≤ ENNReal.ofReal (46080 / (α ^ 2 * γ ^ 2)) * ENNReal.ofReal lam_near :=
            mul_le_mul_of_nonneg_left hbl_le_lam zero_le
        _ = ENNReal.ofReal ((46080 / (α ^ 2 * γ ^ 2)) * lam_near) :=
            (ENNReal.ofReal_mul (by positivity)).symm
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hof
  refine ⟨fun w hw ↦ ?_, hfar_sum, hnear_sum⟩
  rw [← hA_split] at hw
  rcases Multiset.mem_add.mp hw with hw_n | hw_f
  · exact (hnear_term w hw_n).1
  · exact (hfar_term w hw_f).1

/-! ### Main Results -/

/-- **Vertical Escape Measure Bound**: if `f` is holomorphic on `ball 0 R` (`1 < R`),
bounded by `1` on `closedBall 0 1`, nonvanishing on `sphere 0 1`, and `‖f (polar r₀ θ₀)‖ ≥ α`,
then on any interval `[a, b]` containing `θ₀` with `c₁ * (1 - r₀) ≤ b - a ≤ 2 * (1 - r₀)`, the set
of angles `θ ∈ [a, b]` whose radial ray `[r₀, 1]` dips below `escapeEta α c₁ ε₀` has Lebesgue
measure at most `ε₀ * (b - a)`. -/
theorem vertical_escape_measure_bound {R α c₁ ε₀ r₀ θ₀ a b : ℝ} {f : ℂ → ℂ}
    (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hbd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hne : ∀ z ∈ sphere (0 : ℂ) 1, f z ≠ 0)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hc₁ : 0 < c₁) (hε₀ : 0 < ε₀)
    (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ < 1)
    (hα : α ≤ ‖f (polar r₀ θ₀)‖)
    (hab : a < b) (hθ₀ : θ₀ ∈ Icc a b)
    (hba_lo : c₁ * (1 - r₀) ≤ b - a) (hba_hi : b - a ≤ 2 * (1 - r₀)) :
    volume {θ ∈ Icc a b | ∃ r ∈ Icc r₀ 1, ‖f (polar r θ)‖ < escapeEta α c₁ ε₀} ≤
      ENNReal.ofReal (ε₀ * (b - a)) := by
  classical
  set z₀ := polar r₀ θ₀
  set L := Real.log (2 / α)
  set γ := min 1 (ε₀ * c₁ / (12000 * L))
  set η := escapeEta α c₁ ε₀
  set r₁ := max r₀ (α / 16)
  have hz₀_norm : ‖z₀‖ = r₀ := norm_polar hr₀0 θ₀
  have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by rw [hz₀_norm]; exact hr₀1)
  have hL_pos : 0 < L := Real.log_pos (by rw [one_lt_div hα0]; linarith)
  have hγ_pos : 0 < γ := lt_min zero_lt_one (by positivity)
  have hγ_le1 : γ ≤ 1 := min_le_left _ _
  have hγ_le : γ ≤ ε₀ * c₁ / (12000 * L) := min_le_right _ _
  have hr₁_lt1 : r₁ < 1 := max_lt hr₀1 (by linarith)
  have hr₁_ge_r₀ : r₀ ≤ r₁ := le_max_left _ _
  have hr₁_ge_α : α / 16 ≤ r₁ := le_max_right _ _
  have hη_le_half : η ≤ α / 2 := escapeEta_le_half hα0 hα1 hc₁ hε₀
  -- Step 0: Finite Blaschke factorization `f = B * O`
  obtain ⟨A, O, hA, hO_diff, hO_ne, hO_bd, hfac⟩ :=
    WickBlaschke.exists_finiteBlaschke_factorization hR hf hbd hne
  have hfz₀_ne : f z₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hα; linarith
  have hAz₀_ne : ∀ w ∈ A, z₀ ≠ w := fun w hw heq ↦
    hfz₀_ne (by rw [hfac z₀ (ball_subset_closedBall hz₀_ball),
      blaschkeProduct_one_eq_zero_of_mem hw (by simp [heq]), zero_mul])
  have hbf_z₀_ne : ∀ w ∈ A, blaschkeFactor w z₀ ≠ 0 := fun w hw h0 ↦
    hfz₀_ne (by rw [hfac z₀ (ball_subset_closedBall hz₀_ball),
      blaschkeProduct_one_eq_zero_of_mem hw h0, zero_mul])
  have hneg_log_fz₀ : -Real.log ‖f z₀‖ ≤ L := by
    have h1 : Real.log α ≤ Real.log ‖f z₀‖ := Real.log_le_log hα0 hα
    have h2 : -Real.log α ≤ L := by
      simp only [L, Real.log_div (by norm_num : (2 : ℝ) ≠ 0) hα0.ne']
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    linarith
  have hbp_z₀_ne : blaschkeProduct 1 A z₀ ≠ 0 := by
    intro h0
    exact hfz₀_ne (by rw [hfac z₀ (ball_subset_closedBall hz₀_ball), h0, zero_mul])
  have hO_z₀_ne : O z₀ ≠ 0 := hO_ne z₀ (ball_subset_closedBall hz₀_ball)
  have hdecomp_z₀ : -Real.log ‖f z₀‖ =
      (A.map (fun w ↦ -Real.log ‖blaschkeFactor w z₀‖)).sum + (-Real.log ‖O z₀‖) := by
    rw [hfac z₀ (ball_subset_closedBall hz₀_ball), norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr hbp_z₀_ne) (norm_ne_zero_iff.mpr hO_z₀_ne),
      log_norm_blaschkeProduct_eq_sum A z₀ hbf_z₀_ne, neg_add, ← Multiset.sum_map_neg]
  have hO_z₀_nn : 0 ≤ -Real.log ‖O z₀‖ := by
    have hpos : 0 < ‖O z₀‖ := norm_pos_iff.mpr hO_z₀_ne
    have hle1 : ‖O z₀‖ ≤ 1 := hO_bd z₀ (ball_subset_closedBall hz₀_ball)
    linarith [Real.log_nonpos hpos.le hle1]
  have hB_z₀_nn : 0 ≤ (A.map (fun w ↦ -Real.log ‖blaschkeFactor w z₀‖)).sum :=
    Multiset.sum_nonneg fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨w, hw, rfl⟩
      exact neg_log_blaschke_nonneg (hA w hw) (mem_ball_zero_iff.mp hz₀_ball) (hAz₀_ne w hw)
  have hO_z₀_le : -Real.log ‖O z₀‖ ≤ L := by linarith
  have hB_z₀_le : (A.map (fun w ↦ -Real.log ‖blaschkeFactor w z₀‖)).sum ≤ L := by linarith
  have hB_sq_sum : (A.map (fun w ↦ (1 - ‖w‖ ^ 2) * (1 - r₀ ^ 2) /
      ‖1 - conj w * z₀‖ ^ 2)).sum ≤ 2 * L := by
    have hle : (A.map (fun w ↦ (1 - ‖w‖ ^ 2) * (1 - r₀ ^ 2) / ‖1 - conj w * z₀‖ ^ 2)).sum ≤
        (A.map (fun w ↦ 2 * (-Real.log ‖blaschkeFactor w z₀‖))).sum := by
      refine Multiset.sum_map_le_sum_map _ _ fun w hw ↦ ?_
      rw [← hz₀_norm]
      exact one_sub_sq_div_le_two_neg_log_blaschke (hA w hw)
        (mem_ball_zero_iff.mp hz₀_ball) (hAz₀_ne w hw)
    have hmul : (A.map (fun w ↦ 2 * (-Real.log ‖blaschkeFactor w z₀‖))).sum =
        2 * (A.map (fun w ↦ -Real.log ‖blaschkeFactor w z₀‖)).sum := by
      rw [← Multiset.sum_map_mul_left]
    linarith
  -- Step 1: Outer boundary data `ν`, `δ_cut`, and 3-shifted `g_out`
  let ν : ℝ → ℝ := fun φ ↦ -Real.log ‖f (polar 1 φ)‖
  have hν_cont : Continuous ν := by
    refine Continuous.neg (Continuous.log ?_ fun φ ↦ ?_)
    · exact (hf.continuousOn.comp_continuous
        (by change Continuous (fun φ : ℝ ↦ ((1 : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * I)); fun_prop)
        fun φ ↦ by
        rw [mem_ball_zero_iff, norm_polar zero_le_one]; exact hR).norm
    · exact norm_ne_zero_iff.mpr (hne (polar 1 φ) (by
        rw [mem_sphere_zero_iff_norm, norm_polar zero_le_one]))
  have hν_nn : ∀ φ, 0 ≤ ν φ := fun φ ↦ by
    have hpos : 0 < ‖f (polar 1 φ)‖ := norm_pos_iff.mpr (hne _ (by
      rw [mem_sphere_zero_iff_norm, norm_polar zero_le_one]))
    have hle1 : ‖f (polar 1 φ)‖ ≤ 1 := hbd _ (by
      rw [mem_closedBall_zero_iff, norm_polar zero_le_one])
    exact neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)
  have hν_per : Function.Periodic ν (2 * π) := fun φ ↦ by simp only [ν, polar_add_two_pi]
  have hO_int : ∀ z ∈ ball (0 : ℂ) 1, -Real.log ‖O z‖ =
      (2 * π)⁻¹ * ∫ φ in (θ₀ - π)..(θ₀ + π),
        poissonKernel 0 z (polar 1 φ) * ν φ := by
    intro z hz
    rw [WickBlaschke.neg_log_norm_outer_eq_planarPoissonIntegral hR hA hO_diff hO_ne hfac hz,
      TauCeti.planarPoissonIntegral_def, Real.circleAverage_def, smul_eq_mul]
    congr 1
    have hper : Function.Periodic
        (fun φ ↦ poissonKernel 0 z (polar 1 φ) * ν φ) (2 * π) := fun φ ↦ by
      simp only [polar_add_two_pi, hν_per φ]
    have h1 := hper.intervalIntegral_add_eq 0 (θ₀ - π)
    rw [zero_add, show θ₀ - π + 2 * π = θ₀ + π by ring] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    simp [polar_one_eq_circleMap, ν]
  set δ_cut := min π (8 * (1 - r₀))
  have hδ_pos : 0 < δ_cut := lt_min Real.pi_pos (by linarith)
  have hδ_le_pi : δ_cut ≤ π := min_le_left _ _
  have hδ_le_8 : δ_cut ≤ 8 * (1 - r₀) := min_le_right _ _
  have hν_near_int : ∫ φ in (θ₀ - δ_cut)..(θ₀ + δ_cut), ν φ ≤ 162 * π * (1 - r₀) * L := by
    have hker_lo : ∀ φ ∈ Icc (θ₀ - δ_cut) (θ₀ + δ_cut),
        1 / (81 * (1 - r₀)) ≤ poissonKernel 0 z₀ (polar 1 φ) := by
      intro φ hφ
      rw [poissonKernel_def]
      simp only [sub_zero, norm_polar zero_le_one, hz₀_norm, one_pow]
      have hdist : ‖polar 1 φ - z₀‖ ≤ 9 * (1 - r₀) := by
        have h1 := norm_polar_sub_le zero_le_one le_rfl hr₀0 hr₀1.le φ θ₀
        have habs : |φ - θ₀| ≤ 8 * (1 - r₀) := by
          rw [abs_le]; constructor <;> linarith [hφ.1, hφ.2]
        rw [abs_of_nonneg (by linarith : 0 ≤ 1 - r₀)] at h1
        linarith
      have hden_pos : 0 < ‖polar 1 φ - z₀‖ ^ 2 := by
        have hne_z : polar 1 φ - z₀ ≠ 0 := by
          intro h0
          have := congrArg norm (sub_eq_zero.mp h0)
          rw [norm_polar zero_le_one, hz₀_norm] at this; linarith
        exact sq_pos_of_pos (norm_pos_iff.mpr hne_z)
      have hden_le : ‖polar 1 φ - z₀‖ ^ 2 ≤ (9 * (1 - r₀)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdist 2
      have hnum_ge : 1 - r₀ ≤ 1 - r₀ ^ 2 := one_sub_le_one_sub_sq hr₀0 hr₀1.le
      calc 1 / (81 * (1 - r₀)) = (1 - r₀) / (9 * (1 - r₀)) ^ 2 := by
            have hne1 : 1 - r₀ ≠ 0 := by linarith
            field_simp [hne1]; ring
        _ ≤ (1 - r₀ ^ 2) / (9 * (1 - r₀)) ^ 2 := div_le_div_of_nonneg_right hnum_ge (by positivity)
        _ ≤ (1 - r₀ ^ 2) / ‖polar 1 φ - z₀‖ ^ 2 :=
            div_le_div_of_nonneg_left (one_sub_sq_nonneg hr₀0 hr₀1.le) hden_pos hden_le
    have hcont_prod : Continuous (fun φ ↦ poissonKernel 0 z₀ (polar 1 φ) * ν φ) :=
      continuous_poissonKernel_polar_mul (by rw [hz₀_norm]; exact hr₀1) hν_cont
    have hmono1 : (1 / (81 * (1 - r₀))) * ∫ φ in (θ₀ - δ_cut)..(θ₀ + δ_cut), ν φ ≤
        ∫ φ in (θ₀ - δ_cut)..(θ₀ + δ_cut),
          poissonKernel 0 z₀ (polar 1 φ) * ν φ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hν_cont.intervalIntegrable _ _).const_mul _) (hcont_prod.intervalIntegrable _ _)
        fun φ hφ ↦ mul_le_mul_of_nonneg_right (hker_lo φ hφ) (hν_nn φ)
    have hmono2 : ∫ φ in (θ₀ - δ_cut)..(θ₀ + δ_cut),
          poissonKernel 0 z₀ (polar 1 φ) * ν φ ≤
        ∫ φ in (θ₀ - π)..(θ₀ + π),
          poissonKernel 0 z₀ (polar 1 φ) * ν φ := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_mono_set hcont_prod.integrableOn_Ioc ?_
        (Eventually.of_forall fun φ hφ ↦ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩)
      filter_upwards with φ
      refine mul_nonneg (TauCeti.poissonKernel_nonneg ?_) (hν_nn φ)
      simp only [sub_zero, hz₀_norm, norm_polar zero_le_one]; exact hr₀1.le
    have hbound_full : ∫ φ in (θ₀ - π)..(θ₀ + π),
        poissonKernel 0 z₀ (polar 1 φ) * ν φ ≤ 2 * π * L := by
      have hEq := hO_int z₀ hz₀_ball
      have h2pi : (0 : ℝ) < 2 * π := by positivity
      have := mul_le_mul_of_nonneg_left hO_z₀_le h2pi.le
      rw [hEq, mul_inv_cancel_left₀ h2pi.ne'] at this
      exact this
    have hcomb := hmono1.trans (hmono2.trans hbound_full)
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 81 * (1 - r₀))
    have hcancel : (81 * (1 - r₀)) * ((1 / (81 * (1 - r₀))) *
        ∫ φ in (θ₀ - δ_cut)..(θ₀ + δ_cut), ν φ) =
        ∫ φ in (θ₀ - δ_cut)..(θ₀ + δ_cut), ν φ := by
      have hne1 : 1 - r₀ ≠ 0 := by linarith
      field_simp [hne1]
    linarith
  let ν₀ : ℝ → ℝ := fun t ↦ if t ∈ Icc (θ₀ - δ_cut) (θ₀ + δ_cut) then ν t else 0
  let g_out : ℝ → ℝ := fun t ↦ ν₀ t + ν₀ (t - 2 * π) + ν₀ (t + 2 * π)
  have hν₀_meas : Measurable ν₀ :=
    Measurable.ite measurableSet_Icc hν_cont.measurable measurable_const
  have hν₀_nn : ∀ t, 0 ≤ ν₀ t := fun t ↦ by
    dsimp only [ν₀]; split_ifs
    · exact hν_nn t
    · exact le_rfl
  have hg_out_nn : ∀ t, 0 ≤ g_out t := fun t ↦ by
    dsimp only [g_out]; linarith [hν₀_nn t, hν₀_nn (t - 2 * π), hν₀_nn (t + 2 * π)]
  have hν₀_lint : ∫⁻ t, ENNReal.ofReal (ν₀ t) ≤ ENNReal.ofReal (162 * π * (1 - r₀) * L) := by
    have heq : ∫⁻ t, ENNReal.ofReal (ν₀ t) =
        ∫⁻ t in Icc (θ₀ - δ_cut) (θ₀ + δ_cut), ENNReal.ofReal (ν t) := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : t ∈ Icc (θ₀ - δ_cut) (θ₀ + δ_cut)
      · simp only [Set.indicator_of_mem ht, ν₀, ht, ↓reduceIte]
      · simp only [Set.indicator_of_notMem ht, ν₀, ht, ↓reduceIte, ENNReal.ofReal_zero]
    rw [heq, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← ofReal_integral_eq_lintegral_ofReal hν_cont.integrableOn_Ioc
        (Eventually.of_forall hν_nn),
      ← intervalIntegral.integral_of_le (by linarith : θ₀ - δ_cut ≤ θ₀ + δ_cut)]
    exact ENNReal.ofReal_le_ofReal hν_near_int
  have hg_out_lint : ∫⁻ t, ‖g_out t‖ₑ ≤ ENNReal.ofReal (486 * π * (1 - r₀) * L) := by
    have heq : ∀ t, ‖g_out t‖ₑ =
        ENNReal.ofReal (ν₀ t) + ENNReal.ofReal (ν₀ (t - 2 * π)) +
          ENNReal.ofReal (ν₀ (t + 2 * π)) := fun t ↦ by
      rw [Real.eNorm_eq_ofReal (hg_out_nn t)]
      dsimp only [g_out]
      rw [ENNReal.ofReal_add (add_nonneg (hν₀_nn _) (hν₀_nn _)) (hν₀_nn _),
        ENNReal.ofReal_add (hν₀_nn _) (hν₀_nn _)]
    simp_rw [heq]
    have hm1 : Measurable (fun t ↦ ENNReal.ofReal (ν₀ t)) := hν₀_meas.ennreal_ofReal
    have hm2 : Measurable (fun t ↦ ENNReal.ofReal (ν₀ (t - 2 * π))) :=
      (hν₀_meas.comp (measurable_id.sub measurable_const)).ennreal_ofReal
    have hm12 : Measurable (fun t ↦ ENNReal.ofReal (ν₀ t) +
        ENNReal.ofReal (ν₀ (t - 2 * π))) := hm1.add hm2
    rw [lintegral_add_left hm12, lintegral_add_left hm1,
      lintegral_sub_right_eq_self (fun t ↦ ENNReal.ofReal (ν₀ t)) (2 * π),
      lintegral_add_right_eq_self (fun t ↦ ENNReal.ofReal (ν₀ t)) (2 * π)]
    calc (∫⁻ t, ENNReal.ofReal (ν₀ t)) + (∫⁻ t, ENNReal.ofReal (ν₀ t)) +
          (∫⁻ t, ENNReal.ofReal (ν₀ t))
        ≤ ENNReal.ofReal (162 * π * (1 - r₀) * L) + ENNReal.ofReal (162 * π * (1 - r₀) * L) +
          ENNReal.ofReal (162 * π * (1 - r₀) * L) := by gcongr
      _ = ENNReal.ofReal (486 * π * (1 - r₀) * L) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
  -- Step 2: NEAR/FAR Blaschke zeros, `B_near`, and mollified bump `g_near`
  let φOf : ℂ → ℝ := shiftArg θ₀
  let isNear : ℂ → Prop := fun w ↦
    α / 32 ≤ ‖w‖ ∧ 1 - ‖w‖ ≤ 2 * (1 - r₀) ∧ |φOf w - θ₀| ≤ 8 * (1 - r₀)
  let A_near : Multiset ℂ := A.filter isNear
  let A_far : Multiset ℂ := A.filter (fun w ↦ ¬ isNear w)
  have hA_split : A_near + A_far = A := Multiset.filter_add_not isNear A
  have hnear_mass : (A_near.map (fun w ↦ 1 - ‖w‖)).sum ≤ 242 * (1 - r₀) * L := by
    have h1 : (A_near.map (fun w ↦ (1 - ‖w‖) / (121 * (1 - r₀)))).sum ≤
        (A_near.map (fun w ↦ (1 - ‖w‖ ^ 2) * (1 - r₀ ^ 2) / ‖1 - conj w * z₀‖ ^ 2)).sum := by
      refine Multiset.sum_map_le_sum_map _ _ fun w hw ↦ ?_
      have hwm := Multiset.mem_filter.mp hw
      have hw1 : ‖w‖ < 1 := hA w hwm.1
      have hwn := hwm.2
      have hden : ‖1 - conj w * z₀‖ ≤ 11 * (1 - r₀) := by
        have h := norm_one_sub_conj_polar_le hr₀0 hr₀1.le (norm_nonneg w) hw1.le θ₀ (φOf w)
        dsimp only [φOf, shiftArg] at h
        rw [polar_of_arg_shifted, abs_sub_comm] at h
        dsimp only [z₀]
        dsimp only [isNear, φOf, shiftArg] at hwn
        linarith [hwn.2.1, hwn.2.2]
      have hden_pos : 0 < ‖1 - conj w * z₀‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr
          (one_sub_conj_mul_ne_zero hw1 (mem_ball_zero_iff.mp hz₀_ball)))
      have hden_sq : ‖1 - conj w * z₀‖ ^ 2 ≤ (11 * (1 - r₀)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hden 2
      have hnum : (1 - ‖w‖) * (1 - r₀) ≤ (1 - ‖w‖ ^ 2) * (1 - r₀ ^ 2) :=
        mul_le_mul (one_sub_le_one_sub_sq (norm_nonneg w) hw1.le)
          (one_sub_le_one_sub_sq hr₀0 hr₀1.le) (by linarith)
          (one_sub_sq_nonneg (norm_nonneg w) hw1.le)
      calc (1 - ‖w‖) / (121 * (1 - r₀)) = (1 - ‖w‖) * (1 - r₀) / (11 * (1 - r₀)) ^ 2 := by
            have hne1 : 1 - r₀ ≠ 0 := by linarith
            field_simp [hne1]; ring
        _ ≤ (1 - ‖w‖ ^ 2) * (1 - r₀ ^ 2) / (11 * (1 - r₀)) ^ 2 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (1 - ‖w‖ ^ 2) * (1 - r₀ ^ 2) / ‖1 - conj w * z₀‖ ^ 2 :=
            div_le_div_of_nonneg_left
              (mul_nonneg (one_sub_sq_nonneg (norm_nonneg w) hw1.le)
                (one_sub_sq_nonneg hr₀0 hr₀1.le))
              hden_pos hden_sq
    have h2 : (A_near.map (fun w ↦ (1 - ‖w‖ ^ 2) * (1 - r₀ ^ 2) / ‖1 - conj w * z₀‖ ^ 2)).sum ≤
        (A.map (fun w ↦ (1 - ‖w‖ ^ 2) * (1 - r₀ ^ 2) / ‖1 - conj w * z₀‖ ^ 2)).sum := by
      rw [← hA_split, Multiset.map_add, Multiset.sum_add]
      have hfar_nn : 0 ≤ (A_far.map (fun w ↦ (1 - ‖w‖ ^ 2) * (1 - r₀ ^ 2) /
          ‖1 - conj w * z₀‖ ^ 2)).sum :=
        Multiset.sum_nonneg fun x hx ↦ by
          rcases Multiset.mem_map.mp hx with ⟨w, hw, rfl⟩
          have hw1 : ‖w‖ < 1 := hA w (Multiset.mem_filter.mp hw).1
          have := one_sub_sq_nonneg (norm_nonneg w) hw1.le
          have := one_sub_sq_nonneg hr₀0 hr₀1.le
          positivity
      linarith
    have hdiv : (A_near.map (fun w ↦ (1 - ‖w‖) / (121 * (1 - r₀)))).sum =
        (A_near.map (fun w ↦ 1 - ‖w‖)).sum / (121 * (1 - r₀)) := by
      simp_rw [div_eq_mul_inv]
      rw [Multiset.sum_map_mul_right]
    rw [hdiv] at h1
    have hcomb := (h1.trans h2).trans hB_sq_sum
    have := (div_le_iff₀ (by linarith : 0 < 121 * (1 - r₀))).mp hcomb
    linarith
  let B_near : Set ℝ :=
    ⋃ w ∈ A_near.toFinset, ⋃ m : Fin 3,
      Icc (φOf w + shiftVal m - γ * (1 - ‖w‖)) (φOf w + shiftVal m + γ * (1 - ‖w‖))
  have hB_near_vol : volume B_near ≤ ENNReal.ofReal ((1 / 4) * ε₀ * (b - a)) := by
    calc volume B_near
        ≤ ∑ w ∈ A_near.toFinset, volume (⋃ m : Fin 3,
            Icc (φOf w + shiftVal m - γ * (1 - ‖w‖))
              (φOf w + shiftVal m + γ * (1 - ‖w‖))) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ w ∈ A_near.toFinset, ∑ m : Fin 3,
            volume (Icc (φOf w + shiftVal m - γ * (1 - ‖w‖))
              (φOf w + shiftVal m + γ * (1 - ‖w‖))) := by
          gcongr with w
          exact measure_iUnion_fintype_le _ _
      _ = ∑ w ∈ A_near.toFinset, ENNReal.ofReal (6 * γ * (1 - ‖w‖)) := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hterm : ∀ m : Fin 3,
              volume (Icc (φOf w + shiftVal m - γ * (1 - ‖w‖))
                (φOf w + shiftVal m + γ * (1 - ‖w‖))) =
                ENNReal.ofReal (2 * γ * (1 - ‖w‖)) := fun m ↦ by
            rw [Real.volume_Icc]; congr 1; ring
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
      _ = ENNReal.ofReal (∑ w ∈ A_near.toFinset, 6 * γ * (1 - ‖w‖)) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro w hw
          have hw1 : ‖w‖ < 1 := hA w (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw)).1
          have : 0 ≤ 1 - ‖w‖ := by linarith
          positivity
      _ ≤ ENNReal.ofReal (6 * γ * (A_near.map (fun w ↦ 1 - ‖w‖)).sum) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          gcongr
          have hdedup : (A_near.dedup.map (fun w ↦ 1 - ‖w‖)).sum ≤
              (A_near.map (fun w ↦ 1 - ‖w‖)).sum := by
            obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp (Multiset.dedup_le A_near)
            have ht_nn : 0 ≤ (t.map (fun w ↦ 1 - ‖w‖)).sum :=
              Multiset.sum_nonneg fun x hx ↦ by
                rcases Multiset.mem_map.mp hx with ⟨w, hw, rfl⟩
                have hw_in : w ∈ A_near := by rw [ht]; exact Multiset.mem_add.mpr (Or.inr hw)
                linarith [hA w (Multiset.mem_filter.mp hw_in).1]
            calc (A_near.dedup.map (fun w ↦ 1 - ‖w‖)).sum
                ≤ (A_near.dedup.map (fun w ↦ 1 - ‖w‖)).sum +
                    (t.map (fun w ↦ 1 - ‖w‖)).sum := by linarith
              _ = ((A_near.dedup + t).map (fun w ↦ 1 - ‖w‖)).sum := by
                    rw [Multiset.map_add, Multiset.sum_add]
              _ = (A_near.map (fun w ↦ 1 - ‖w‖)).sum := by rw [← ht]
          exact hdedup
      _ ≤ ENNReal.ofReal ((1 / 4) * ε₀ * (b - a)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hmass_nn : 0 ≤ (A_near.map (fun w ↦ 1 - ‖w‖)).sum :=
            Multiset.sum_nonneg fun x hx ↦ by
              rcases Multiset.mem_map.mp hx with ⟨w, hw, rfl⟩
              linarith [hA w (Multiset.mem_filter.mp hw).1]
          have h1 : 6 * γ * (A_near.map (fun w ↦ 1 - ‖w‖)).sum ≤
              6 * (ε₀ * c₁ / (12000 * L)) * (242 * (1 - r₀) * L) :=
            mul_le_mul (by gcongr) hnear_mass hmass_nn (by positivity)
          have h2 : 6 * (ε₀ * c₁ / (12000 * L)) * (242 * (1 - r₀) * L) =
              (1452 / 12000) * (ε₀ * (c₁ * (1 - r₀))) := by
            have hLne : L ≠ 0 := hL_pos.ne'
            field_simp [hLne]; ring
          have h3 : ε₀ * (c₁ * (1 - r₀)) ≤ ε₀ * (b - a) :=
            mul_le_mul_of_nonneg_left hba_lo hε₀.le
          have h4 : 0 ≤ ε₀ * (c₁ * (1 - r₀)) := by positivity
          linarith
  let g_near : ℝ → ℝ := fun t ↦
    (A_near.map (fun w ↦ ∑ m : Fin 3, nearBump θ₀ γ w m t)).sum
  obtain ⟨hg_near_enorm, hg_near_lint0⟩ := nearBump_enorm_and_lintegral hγ_pos
    (fun w hw ↦ hA w (Multiset.mem_filter.mp hw).1) hnear_mass
  have hg_near_lint : ∫⁻ t, ‖g_near t‖ₑ ≤ ENNReal.ofReal (726 * (1 - r₀) * L) := by
    convert hg_near_lint0 using 2; ring
  -- Step 3: Maximal bad sets `B_out` and `B_blaschke`
  set lam_out := 80000 * π * L / (ε₀ * c₁)
  set lam_near := 120000 * L / (ε₀ * c₁)
  let B_out : Set ℝ := {θ : ℝ | ∃ y > 0, ENNReal.ofReal lam_out <
    ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) * ‖g_out t‖ₑ}
  let B_blaschke : Set ℝ := {θ : ℝ | ∃ y > 0, ENNReal.ofReal lam_near <
    ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) * ‖g_near t‖ₑ}
  have hmax_vol : ∀ (g : ℝ → ℝ) {lam M : ℝ}, 0 < lam → ∫⁻ t, ‖g t‖ₑ ≤ ENNReal.ofReal M →
      (40 / lam) * M ≤ (1 / 4) * ε₀ * (b - a) →
      volume {θ : ℝ | ∃ y > 0, ENNReal.ofReal lam <
        ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) * ‖g t‖ₑ} ≤
        ENNReal.ofReal ((1 / 4) * ε₀ * (b - a)) := fun g {lam M} hlam hM hle ↦
    (volume_exists_poisson1D_gt_le g hlam).trans <|
      (mul_le_mul_of_nonneg_left hM zero_le).trans <| by
        rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal hle
  have hba_eps : ε₀ * (c₁ * (1 - r₀)) ≤ ε₀ * (b - a) := mul_le_mul_of_nonneg_left hba_lo hε₀.le
  have hba_nn : 0 ≤ ε₀ * (c₁ * (1 - r₀)) := by positivity
  have hB_out_vol : volume B_out ≤ ENNReal.ofReal ((1 / 4) * ε₀ * (b - a)) :=
    hmax_vol g_out (by positivity) hg_out_lint <| by
      have hcalc : (40 / lam_out) * (486 * π * (1 - r₀) * L) =
          (19440 / 80000) * (ε₀ * (c₁ * (1 - r₀))) := by
        simp only [lam_out]; field_simp [hL_pos.ne', Real.pi_ne_zero]; ring
      rw [hcalc]; linarith
  have hB_bl_vol : volume B_blaschke ≤ ENNReal.ofReal ((1 / 4) * ε₀ * (b - a)) :=
    hmax_vol g_near (by positivity) hg_near_lint <| by
      have hcalc : (40 / lam_near) * (726 * (1 - r₀) * L) =
          (29040 / 120000) * (ε₀ * (c₁ * (1 - r₀))) := by
        simp only [lam_near]; field_simp [hL_pos.ne']; ring
      rw [hcalc]; linarith
  -- Step 4: Every bad θ lies in B_near ∪ B_out ∪ B_blaschke
  have hbad_sub : {θ ∈ Icc a b | ∃ r ∈ Icc r₀ 1, ‖f (polar r θ)‖ < η} ⊆
      B_near ∪ B_out ∪ B_blaschke := by
    intro θ ⟨hθ_Icc, r_init, hr_init, hlt_init⟩
    by_contra hnot
    have hnot_near : θ ∉ B_near := fun h ↦ hnot (Or.inl (Or.inl h))
    have hnot_out : θ ∉ B_out := fun h ↦ hnot (Or.inl (Or.inr h))
    have hnot_bl : θ ∉ B_blaschke := fun h ↦ hnot (Or.inr h)
    have hθ_dist : |θ - θ₀| ≤ 2 * (1 - r₀) := by
      rw [abs_le]; constructor <;> linarith [hθ_Icc.1, hθ_Icc.2, hθ₀.1, hθ₀.2]
    have hex_r : ∃ r ∈ Ico r₁ 1, ‖f (polar r θ)‖ < η := by
      have hr_ge_r₁ : r₁ ≤ r_init := by
        by_contra hlt_r₁
        push Not at hlt_r₁
        have hr₀_lt : r₀ < α / 16 := by
          by_contra hge
          push Not at hge
          have : r₁ = r₀ := max_eq_left hge
          linarith [hr_init.1]
        have hr₁_eq : r₁ = α / 16 := max_eq_right hr₀_lt.le
        have hclose : ‖polar r_init θ - z₀‖ ≤ (α / 4) * (1 - ‖z₀‖) := by
          have hmul := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - r₀ by linarith)
            (by positivity : 0 ≤ α / 4)
          calc ‖polar r_init θ - z₀‖ ≤ ‖polar r_init θ‖ + ‖z₀‖ := norm_sub_le _ _
            _ = r_init + r₀ := by rw [norm_polar (by linarith [hr_init.1]), hz₀_norm]
            _ ≤ α / 8 := by linarith
            _ ≤ (α / 4) * (1 - r₀) := by linarith
            _ = (α / 4) * (1 - ‖z₀‖) := by rw [hz₀_norm]
        have hge_half := norm_ge_half_of_close hR hf hbd hα0 hα1 hz₀_ball hα hclose
        linarith
      rcases lt_or_eq_of_le hr_init.2 with hlt1 | rfl
      · exact ⟨r_init, ⟨hr_ge_r₁, hlt1⟩, hlt_init⟩
      · have hcont : ContinuousAt (fun r : ℝ ↦ ‖f (polar r θ)‖) 1 := by
          have hf1 : ContinuousAt f ((fun r : ℝ ↦ polar r θ) 1) :=
            hf.continuousOn.continuousAt (isOpen_ball.mem_nhds (by
              rw [mem_ball_zero_iff, norm_polar zero_le_one]; exact hR))
          exact (ContinuousAt.comp (g := f) (f := fun r : ℝ ↦ polar r θ) hf1
            (by change ContinuousAt (fun r : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * I)) 1
                fun_prop)).norm
        obtain ⟨ε_r, hε_r, hball_r⟩ :=
          Metric.eventually_nhds_iff.mp (hcont.eventually (Iio_mem_nhds hlt_init))
        let r' := max r₁ (1 - ε_r / 2)
        refine ⟨r', ⟨le_max_left _ _, max_lt hr₁_lt1 (by linarith)⟩, hball_r ?_⟩
        rw [Real.dist_eq, abs_lt]
        have h1 : 1 - ε_r / 2 ≤ r' := le_max_right _ _
        have h2 : r' < 1 := max_lt hr₁_lt1 (by linarith)
        constructor <;> linarith
    obtain ⟨r, ⟨hr_ge_r₁, hr_lt1⟩, hlt_r⟩ := hex_r
    set z := polar r θ
    have hr_ge_α : α / 16 ≤ r := hr₁_ge_α.trans hr_ge_r₁
    have hr_ge_r₀ : r₀ ≤ r := hr₁_ge_r₀.trans hr_ge_r₁
    have hr_nn : 0 ≤ r := by linarith
    have hz_norm : ‖z‖ = r := norm_polar hr_nn θ
    have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by rw [hz_norm]; exact hr_lt1)
    set y := 1 - r
    have hy_pos : 0 < y := by linarith
    -- Outer bound
    have hO_bound : -Real.log ‖O z‖ ≤ 162 * L + (5120000 * L) / (α * ε₀ * c₁) := by
      have hout_le_lam : ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) * ‖g_out t‖ₑ ≤
          ENNReal.ofReal lam_out := by
        by_contra hgt; push Not at hgt; exact hnot_out ⟨y, hy_pos, hgt⟩
      have hbd_O := outer_neg_log_bound hα0 hα1 hr₀0 hr₀1 hr_ge_r₀ hr_ge_α hr_lt1 hθ_dist
        hL_pos (by positivity) hν_cont hν_nn hO_z₀_le hO_int hout_le_lam
      have hrhs : (2 * π)⁻¹ * ((128 / α) * lam_out) = (5120000 * L) / (α * ε₀ * c₁) := by
        simp only [lam_out]
        have hpine : π ≠ 0 := Real.pi_ne_zero
        have hαne : α ≠ 0 := hα0.ne'
        field_simp [hpine, hαne]; ring
      linarith
    have hbl_le_lam : ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) *
        (A_near.map (fun w ↦ ∑ m : Fin 3, ENNReal.ofReal (nearBump θ₀ γ w m t))).sum ≤
        ENNReal.ofReal lam_near := by
      have h1 : ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) * ‖g_near t‖ₑ ≤
          ENNReal.ofReal lam_near := by
        by_contra hgt; push Not at hgt; exact hnot_bl ⟨y, hy_pos, hgt⟩
      exact (lintegral_congr fun t ↦ congrArg _ (hg_near_enorm t).symm).le.trans h1
    have hnot_near' : ∀ w ∈ A_near, ∀ m : Fin 3,
        γ * (1 - ‖w‖) < |θ - (shiftArg θ₀ w + shiftVal m)| := by
      intro w hw m
      by_contra hle; push Not at hle; apply hnot_near
      refine Set.mem_iUnion₂.mpr ⟨w, Multiset.mem_toFinset.mpr hw, Set.mem_iUnion.mpr ⟨m, ?_⟩⟩
      rw [abs_le] at hle; exact ⟨by linarith [hle.1], by linarith [hle.2]⟩
    obtain ⟨hAz_ne, hfar_sum, hnear_sum⟩ := blaschke_neg_log_bounds hα0 hα1 hr₀0 hr₀1
      hr_ge_r₀ hr_ge_α hr_lt1 hθ_dist hγ_pos hγ_le1 (by positivity) hA hA_split
      (fun w hw ↦ (Multiset.mem_filter.mp hw).2) (fun w hw ↦ (Multiset.mem_filter.mp hw).2)
      hB_sq_sum hnot_near' hbl_le_lam
    have hbf_z_ne : ∀ w ∈ A, blaschkeFactor w z ≠ 0 := fun w hw ↦ by
      rw [blaschkeFactor_def]
      exact div_ne_zero (sub_ne_zero.mpr (hAz_ne w hw))
        (one_sub_conj_mul_ne_zero (hA w hw) (mem_ball_zero_iff.mp hz_ball))
    have hbp_z_ne : blaschkeProduct 1 A z ≠ 0 := blaschkeProduct_one_ne_zero hbf_z_ne
    have hO_z_ne : O z ≠ 0 := hO_ne z (ball_subset_closedBall hz_ball)
    have hfz_ne : f z ≠ 0 := by
      rw [hfac z (ball_subset_closedBall hz_ball)]
      exact mul_ne_zero hbp_z_ne hO_z_ne
    have hdecomp_z : -Real.log ‖f z‖ =
        (A_near.map (fun w ↦ -Real.log ‖blaschkeFactor w z‖)).sum +
        (A_far.map (fun w ↦ -Real.log ‖blaschkeFactor w z‖)).sum +
        (-Real.log ‖O z‖) := by
      rw [hfac z (ball_subset_closedBall hz_ball), norm_mul,
        Real.log_mul (norm_ne_zero_iff.mpr hbp_z_ne) (norm_ne_zero_iff.mpr hO_z_ne),
        log_norm_blaschkeProduct_eq_sum A z hbf_z_ne, neg_add, ← Multiset.sum_map_neg]
      have hmap : (A.map (fun w ↦ -Real.log ‖blaschkeFactor w z‖)).sum =
          (A_near.map (fun w ↦ -Real.log ‖blaschkeFactor w z‖)).sum +
          (A_far.map (fun w ↦ -Real.log ‖blaschkeFactor w z‖)).sum := by
        rw [← hA_split, Multiset.map_add, Multiset.sum_add]
      simpa [Function.comp_def] using congrArg (· + (-Real.log ‖O z‖)) hmap
    have h162 : 162 * L ≤ (1000 / α ^ 2) * L := by
      have hα2 : α ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ hα0.le hα1 2; simpa using this
      have h1 : (162 : ℝ) ≤ 1000 / α ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      exact mul_le_mul_of_nonneg_right h1 hL_pos.le
    have htot : -Real.log ‖f z‖ < escapeLogBound α c₁ ε₀ := by
      rw [hdecomp_z]
      unfold escapeLogBound
      dsimp only
      have hcomb : (20000 / α ^ 2) * L + 162 * L ≤ (21000 / α ^ 2) * L := by
        have : (20000 / α ^ 2) * L + (1000 / α ^ 2) * L = (21000 / α ^ 2) * L := by ring
        linarith
      linarith
    have hge_η : η < ‖f z‖ := by
      dsimp only [η, escapeEta]
      rw [← Real.exp_log (norm_pos_iff.mpr hfz_ne)]
      exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  -- Step 5: Combine the 3 measure bounds (1/4 + 1/4 + 1/4 ≤ 1)
  have hεba : 0 ≤ ε₀ * (b - a) := mul_nonneg hε₀.le (by linarith)
  calc volume {θ ∈ Icc a b | ∃ r ∈ Icc r₀ 1, ‖f (polar r θ)‖ < η}
      ≤ volume (B_near ∪ B_out ∪ B_blaschke) := measure_mono hbad_sub
    _ ≤ volume (B_near ∪ B_out) + volume B_blaschke := measure_union_le _ _
    _ ≤ volume B_near + volume B_out + volume B_blaschke :=
        add_le_add (measure_union_le _ _) le_rfl
    _ ≤ ENNReal.ofReal ((1 / 4) * ε₀ * (b - a)) + ENNReal.ofReal ((1 / 4) * ε₀ * (b - a)) +
          ENNReal.ofReal ((1 / 4) * ε₀ * (b - a)) :=
        add_le_add (add_le_add hB_near_vol hB_out_vol) hB_bl_vol
    _ = ENNReal.ofReal ((3 / 4) * ε₀ * (b - a)) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (ε₀ * (b - a)) := ENNReal.ofReal_le_ofReal (by linarith)

/-- **Vertical Escape Lemma (existential form)**: for any `α ∈ (0, 1]`, `c₁ > 0`, and `ε₀ > 0`,
there exists a uniform threshold `η ∈ (0, α / 2]` depending only on `(α, c₁, ε₀)` such that for
every holomorphic `f` on `ball (0 : ℂ) R` (`1 < R`) bounded by `1` on `closedBall (0 : ℂ) 1` and
nonvanishing on `sphere (0 : ℂ) 1`, if `α ≤ ‖f (polar r₀ θ₀)‖` and `θ₀ ∈ Icc a b` with
`c₁ * (1 - r₀) ≤ b - a ≤ 2 * (1 - r₀)`, then the set of angles `θ ∈ Icc a b` whose radial ray
`[r₀, 1]` dips below `η` has Lebesgue measure at most `ε₀ * (b - a)`. -/
theorem exists_vertical_escape_threshold {α c₁ ε₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hc₁ : 0 < c₁) (hε₀ : 0 < ε₀) :
    ∃ η : ℝ, 0 < η ∧ η ≤ α / 2 ∧
      ∀ {R r₀ θ₀ a b : ℝ} {f : ℂ → ℂ},
        1 < R → DifferentiableOn ℂ f (ball (0 : ℂ) R) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1) → (∀ z ∈ sphere (0 : ℂ) 1, f z ≠ 0) →
        0 ≤ r₀ → r₀ < 1 → α ≤ ‖f (polar r₀ θ₀)‖ → a < b → θ₀ ∈ Icc a b →
        c₁ * (1 - r₀) ≤ b - a → b - a ≤ 2 * (1 - r₀) →
        volume {θ ∈ Icc a b | ∃ r ∈ Icc r₀ 1, ‖f (polar r θ)‖ < η} ≤
          ENNReal.ofReal (ε₀ * (b - a)) :=
  ⟨escapeEta α c₁ ε₀, escapeEta_pos α c₁ ε₀, escapeEta_le_half hα0 hα1 hc₁ hε₀,
    fun hR hf hbd hne hr₀0 hr₀1 hα hab hθ₀ hba_lo hba_hi ↦
      vertical_escape_measure_bound hR hf hbd hne hα0 hα1 hc₁ hε₀
        hr₀0 hr₀1 hα hab hθ₀ hba_lo hba_hi⟩

end PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEscape
