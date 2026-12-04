module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Univariate Cubic Polynomials and Discriminant Conditions

Elementary differential calculus and complete local-minimum classification for univariate real cubic
polynomials $q_{a, b, c, d}(t) = a t^3 + b t^2 + c t + d$ with derivative discriminant
$\Delta(a, b, c) = b^2 - 3 a c$.

## Main declarations

* `PaperLib.Optimization.univariateCubic`, `PaperLib.Optimization.univariateCubicDiscriminant`,
  `PaperLib.Optimization.univariateCubicInflection`,
  `PaperLib.Optimization.univariateCubicMinPoint`: univariate cubic polynomial, derivative
  discriminant, inflection point, and candidate local minimum.
* `PaperLib.Optimization.hasDerivAt_univariateCubic`,
  `PaperLib.Optimization.deriv_univariateCubic`,
  `PaperLib.Optimization.hasDerivAt_deriv_univariateCubic`,
  `PaperLib.Optimization.deriv_deriv_univariateCubic`,
  `PaperLib.Optimization.contDiff_univariateCubic`: smoothness and first/second derivatives.
* `PaperLib.Optimization.univariateCubic_sub_minPoint_eq`,
  `PaperLib.Optimization.univariateCubic_minPoint_lt`,
  `PaperLib.Optimization.abs_sub_minPoint_ge_of_le`,
  `PaperLib.Optimization.strictLocalMin_univariateCubic_of_ne_zero`,
  `PaperLib.Optimization.isLocalMin_univariateCubic_iff_of_ne_zero`,
  `PaperLib.Optimization.univariateCubicMinPoint_eq_neg_div`,
  `PaperLib.Optimization.abs_univariateCubicMinPoint_sub_inflection`: nondegenerate cubic
  local-minimum criterion, rationalized formula, and inflection-distance separation bound.
* `PaperLib.Optimization.not_isLocalMin_univariateCubic_of_discriminant_eq_zero`,
  `PaperLib.Optimization.not_isLocalMin_univariateCubic_cube`,
  `PaperLib.Optimization.univariateCubic_localMin_trichotomy`: sharpness at $\Delta = 0$ and
  general trichotomy for arbitrary $a, b, c, d \in \mathbb{R}$.

## References

* Jorge Nocedal and Stephen J. Wright, *Numerical Optimization*, Springer, New York, 2006.
  DOI: `10.1007/978-0-387-40065-5`.
* Yurii Nesterov, *Lectures on Convex Optimization*, Springer, Cham, 2018.
  DOI: `10.1007/978-3-319-91578-4`.
* Yurii E. Nesterov and Boris T. Polyak, *Cubic regularization of Newton method and its global
  performance*, Mathematical Programming (2006). DOI: `10.1007/s10107-006-0706-8`.
* Coralia Cartis, Nicholas I. M. Gould, and Philippe L. Toint, *Adaptive cubic regularisation
  methods for unconstrained optimization. Part I: motivation, convergence and numerical results*,
  Mathematical Programming (2009). DOI: `10.1007/s10107-009-0286-5`.
-/

public section

open Filter Set Topology

namespace PaperLib.Optimization

/-! ### Univariate Cubic Definitions and Calculus -/

section Definitions

/-- The univariate cubic polynomial $q_{a,b,c,d}(t) = a t^3 + b t^2 + c t + d$. -/
@[expose]
def univariateCubic (a b c d t : ℝ) : ℝ :=
  a * t ^ 3 + b * t ^ 2 + c * t + d

lemma univariateCubic_def (a b c d t : ℝ) :
    univariateCubic a b c d t = a * t ^ 3 + b * t ^ 2 + c * t + d := rfl

@[simp, grind =]
lemma univariateCubic_zero (a b c d : ℝ) :
    univariateCubic a b c d 0 = d := by
  simp [univariateCubic_def]

lemma univariateCubic_const_eq (d t : ℝ) :
    univariateCubic 0 0 0 d t = d := by
  simp [univariateCubic_def]

/-- The derivative discriminant $\Delta(a, b, c) = b^2 - 3 a c$ of $a t^3 + b t^2 + c t + d$. -/
@[expose]
def univariateCubicDiscriminant (a b c : ℝ) : ℝ :=
  b ^ 2 - 3 * a * c

lemma univariateCubicDiscriminant_def (a b c : ℝ) :
    univariateCubicDiscriminant a b c = b ^ 2 - 3 * a * c := rfl

/-- The inflection point $-b / (3 a)$ of a nondegenerate univariate cubic (`a ≠ 0`). -/
@[expose]
noncomputable def univariateCubicInflection (a b : ℝ) : ℝ :=
  -b / (3 * a)

lemma univariateCubicInflection_def (a b : ℝ) :
    univariateCubicInflection a b = -b / (3 * a) := rfl

/-- Candidate local minimum $(-b + \sqrt{b^2 - 3 a c}) / (3 a)$ of a nondegenerate cubic. -/
@[expose]
noncomputable def univariateCubicMinPoint (a b c : ℝ) : ℝ :=
  (-b + Real.sqrt (univariateCubicDiscriminant a b c)) / (3 * a)

lemma univariateCubicMinPoint_def (a b c : ℝ) :
    univariateCubicMinPoint a b c =
      (-b + Real.sqrt (univariateCubicDiscriminant a b c)) / (3 * a) := rfl

@[fun_prop]
theorem contDiff_univariateCubic (a b c d : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (univariateCubic a b c d) := by
  rw [show univariateCubic a b c d = fun t ↦ a * t ^ 3 + b * t ^ 2 + c * t + d from rfl]
  fun_prop

theorem continuous_univariateCubic (a b c d : ℝ) : Continuous (univariateCubic a b c d) :=
  (contDiff_univariateCubic a b c d (n := 0)).continuous

theorem differentiable_univariateCubic (a b c d : ℝ) :
    Differentiable ℝ (univariateCubic a b c d) :=
  (contDiff_univariateCubic a b c d (n := 1)).differentiable one_ne_zero

/-- First derivative of `univariateCubic a b c d` at `t`. -/
theorem hasDerivAt_univariateCubic (a b c d t : ℝ) :
    HasDerivAt (univariateCubic a b c d) (3 * a * t ^ 2 + 2 * b * t + c) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ a * x ^ 3) (a * (3 * t ^ 2)) t := by
    simpa using (hasDerivAt_pow 3 t).const_mul a
  have h2 : HasDerivAt (fun x : ℝ ↦ b * x ^ 2) (b * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul b
  have h3 : HasDerivAt (fun x : ℝ ↦ c * x) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  exact (((h1.add h2).add h3).add_const d).congr_deriv (by ring)

@[simp, grind =]
theorem deriv_univariateCubic (a b c d t : ℝ) :
    deriv (univariateCubic a b c d) t = 3 * a * t ^ 2 + 2 * b * t + c :=
  (hasDerivAt_univariateCubic a b c d t).deriv

/-- Second derivative of `univariateCubic a b c d` at `t`. -/
theorem hasDerivAt_deriv_univariateCubic (a b c d t : ℝ) :
    HasDerivAt (deriv (univariateCubic a b c d)) (6 * a * t + 2 * b) t := by
  rw [show deriv (univariateCubic a b c d) = fun x ↦ 3 * a * x ^ 2 + 2 * b * x + c from
    funext (deriv_univariateCubic a b c d)]
  have h1 : HasDerivAt (fun x : ℝ ↦ 3 * a * x ^ 2) (3 * a * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul (3 * a)
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * b * x) (2 * b) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * b)
  exact ((h1.add h2).add_const c).congr_deriv (by ring)

@[simp, grind =]
theorem deriv_deriv_univariateCubic (a b c d t : ℝ) :
    deriv (deriv (univariateCubic a b c d)) t = 6 * a * t + 2 * b :=
  (hasDerivAt_deriv_univariateCubic a b c d t).deriv

end Definitions

/-! ### Nondegenerate Cubic Local Minima and Separation Bounds -/

section Nondegenerate

private lemma three_mul_add_eq_sqrt {a b c : ℝ} (ha : a ≠ 0) :
    3 * a * univariateCubicMinPoint a b c + b =
      Real.sqrt (univariateCubicDiscriminant a b c) := by
  rw [univariateCubicMinPoint_def]
  field_simp [ha]
  ring

/-- Exact Taylor increment formula at `univariateCubicMinPoint a b c` whenever `a ≠ 0` and
`0 ≤ univariateCubicDiscriminant a b c`. -/
theorem univariateCubic_sub_minPoint_eq {a b c d : ℝ} (ha : a ≠ 0)
    (hΔ : 0 ≤ univariateCubicDiscriminant a b c) (h : ℝ) :
    univariateCubic a b c d (univariateCubicMinPoint a b c + h) -
        univariateCubic a b c d (univariateCubicMinPoint a b c) =
      h ^ 2 * (Real.sqrt (univariateCubicDiscriminant a b c) + a * h) := by
  set tStar := univariateCubicMinPoint a b c
  set Δ := univariateCubicDiscriminant a b c
  have hlin : 3 * a * tStar + b = Real.sqrt Δ := three_mul_add_eq_sqrt ha
  have hsq : (3 * a * tStar + b) ^ 2 = Δ := by rw [hlin, Real.sq_sqrt hΔ]
  have hcrit : 3 * a * tStar ^ 2 + 2 * b * tStar + c = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (three_ne_zero : (3 : ℝ) ≠ 0) ha)
    have hid : 3 * a * (3 * a * tStar ^ 2 + 2 * b * tStar + c) =
        (3 * a * tStar + b) ^ 2 - (b ^ 2 - 3 * a * c) := by ring
    rw [hid, hsq, show Δ = b ^ 2 - 3 * a * c from rfl, sub_self, mul_zero]
  have hexp : univariateCubic a b c d (tStar + h) - univariateCubic a b c d tStar =
      (3 * a * tStar ^ 2 + 2 * b * tStar + c) * h + (3 * a * tStar + b) * h ^ 2 + a * h ^ 3 := by
    simp only [univariateCubic_def]
    ring
  rw [hexp, hcrit, hlin]
  ring

/-- Strict global-on-disk minimality around `univariateCubicMinPoint a b c` within radius
`√Δ / |a|`. -/
theorem univariateCubic_minPoint_lt {a b c d h : ℝ} (ha : a ≠ 0)
    (hΔ : 0 < univariateCubicDiscriminant a b c) (hh0 : h ≠ 0)
    (hh : |h| < Real.sqrt (univariateCubicDiscriminant a b c) / |a|) :
    univariateCubic a b c d (univariateCubicMinPoint a b c) <
      univariateCubic a b c d (univariateCubicMinPoint a b c + h) := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hmul : |a * h| < Real.sqrt (univariateCubicDiscriminant a b c) := by
    rw [abs_mul, mul_comm]
    exact (lt_div_iff₀ ha_pos).mp hh
  have hpos : 0 < Real.sqrt (univariateCubicDiscriminant a b c) + a * h := by
    linarith [(abs_lt.mp hmul).1]
  have hinc := univariateCubic_sub_minPoint_eq (d := d) ha hΔ.le h
  have hsq : 0 < h ^ 2 := sq_pos_of_ne_zero hh0
  linarith [mul_pos hsq hpos]

/-- Any point achieving value at most that of the strict local minimum `tStar` (other than `tStar`)
lies at distance at least `√Δ / |a|` from `tStar`. -/
theorem abs_sub_minPoint_ge_of_le {a b c d t : ℝ} (ha : a ≠ 0)
    (hΔ : 0 < univariateCubicDiscriminant a b c) (ht : t ≠ univariateCubicMinPoint a b c)
    (hle : univariateCubic a b c d t ≤
      univariateCubic a b c d (univariateCubicMinPoint a b c)) :
    Real.sqrt (univariateCubicDiscriminant a b c) / |a| ≤
      |t - univariateCubicMinPoint a b c| := by
  set tStar := univariateCubicMinPoint a b c
  have hne : t - tStar ≠ 0 := sub_ne_zero.mpr ht
  have hinc := univariateCubic_sub_minPoint_eq (d := d) ha hΔ.le (t - tStar)
  rw [add_sub_cancel] at hinc
  have hnonpos : (t - tStar) ^ 2 *
      (Real.sqrt (univariateCubicDiscriminant a b c) + a * (t - tStar)) ≤ 0 := by linarith
  have hsq : 0 < (t - tStar) ^ 2 := sq_pos_of_ne_zero hne
  have hfac : Real.sqrt (univariateCubicDiscriminant a b c) + a * (t - tStar) ≤ 0 :=
    nonpos_of_mul_nonpos_right hnonpos hsq
  have hbound : Real.sqrt (univariateCubicDiscriminant a b c) ≤ |a| * |t - tStar| := by
    rw [← abs_mul]
    linarith [neg_le_abs (a * (t - tStar))]
  exact (div_le_iff₀ (abs_pos.mpr ha)).mpr (by linarith)

/-- For `a ≠ 0` and `0 < b^2 - 3*a*c`, `univariateCubicMinPoint a b c` is a strict local minimum
of `univariateCubic a b c d`. -/
theorem strictLocalMin_univariateCubic_of_ne_zero {a b c d : ℝ} (ha : a ≠ 0)
    (hΔ : 0 < univariateCubicDiscriminant a b c) :
    ∀ᶠ y in 𝓝[≠] (univariateCubicMinPoint a b c),
      univariateCubic a b c d (univariateCubicMinPoint a b c) < univariateCubic a b c d y := by
  set r : ℝ := Real.sqrt (univariateCubicDiscriminant a b c) / |a|
  have hr : 0 < r := div_pos (Real.sqrt_pos.mpr hΔ) (abs_pos.mpr ha)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨r, hr, fun y hy hne ↦ ?_⟩
  have hne0 : y - univariateCubicMinPoint a b c ≠ 0 := sub_ne_zero.mpr hne
  rw [Real.dist_eq] at hy
  simpa [add_sub_cancel] using univariateCubic_minPoint_lt (d := d) ha hΔ hne0 hy

/-- When `a ≠ 0` and `Δ = 0`, `univariateCubic a b c d` has no local minima on `ℝ`. -/
theorem not_isLocalMin_univariateCubic_of_discriminant_eq_zero {a b c d : ℝ} (ha : a ≠ 0)
    (hΔ : univariateCubicDiscriminant a b c = 0) (t : ℝ) :
    ¬ IsLocalMin (univariateCubic a b c d) t := by
  intro hmin
  have hd : deriv (univariateCubic a b c d) t = 0 := hmin.deriv_eq_zero
  rw [deriv_univariateCubic] at hd
  have hsq : (3 * a * t + b) ^ 2 = 0 := by
    have hid : (3 * a * t + b) ^ 2 - (b ^ 2 - 3 * a * c) =
        3 * a * (3 * a * t ^ 2 + 2 * b * t + c) := by ring
    rw [hd, mul_zero, sub_eq_zero] at hid
    rw [hid, ← univariateCubicDiscriminant_def, hΔ]
  have hlin : 3 * a * t + b = 0 := sq_eq_zero_iff.mp hsq
  have ht : t = univariateCubicMinPoint a b c := by
    rw [univariateCubicMinPoint_def, hΔ, Real.sqrt_zero, add_zero]
    field_simp [ha]
    linarith
  subst ht
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
  obtain ⟨ε, hε, hball⟩ := hmin
  let s : ℝ := if 0 < a then -(ε / 2) else ε / 2
  have hs_abs : |s| < ε := by
    dsimp only [s]
    split_ifs
    · rw [abs_neg, abs_of_pos (half_pos hε)]; linarith
    · rw [abs_of_pos (half_pos hε)]; linarith
  have hle := hball (y := univariateCubicMinPoint a b c + s) (by
    rw [Real.dist_eq, add_sub_cancel_left]; exact hs_abs)
  have hinc := univariateCubic_sub_minPoint_eq (d := d) ha hΔ.ge s
  rw [hΔ, Real.sqrt_zero, zero_add] at hinc
  have hcub_neg : s ^ 2 * (a * s) < 0 := by
    have hs_ne : s ≠ 0 := by
      dsimp only [s]
      split_ifs <;> linarith
    refine mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hs_ne) ?_
    dsimp only [s]
    split_ifs with ha_pos
    · exact mul_neg_of_pos_of_neg ha_pos (neg_lt_zero.mpr (half_pos hε))
    · have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) ha
      exact mul_neg_of_neg_of_pos ha_neg (half_pos hε)
  linarith

/-- Nondegenerate cubic local-minimum characterization (`a ≠ 0`): `t` is a local minimum of
`univariateCubic a b c d` if and only if `0 < b^2 - 3*a*c` and
`t = (-b + √(b^2 - 3*a*c)) / (3*a)`. -/
theorem isLocalMin_univariateCubic_iff_of_ne_zero {a b c d t : ℝ} (ha : a ≠ 0) :
    IsLocalMin (univariateCubic a b c d) t ↔
      0 < univariateCubicDiscriminant a b c ∧ t = univariateCubicMinPoint a b c := by
  constructor
  · intro hmin
    have hd1 : 3 * a * t ^ 2 + 2 * b * t + c = 0 := by
      simpa [deriv_univariateCubic] using hmin.deriv_eq_zero
    have hd2 : 0 ≤ 6 * a * t + 2 * b := by
      simpa [deriv_deriv_univariateCubic] using
        TauCeti.deriv_deriv_nonneg_of_isLocalMin (continuous_univariateCubic a b c d).continuousAt
          hmin
    have hsq : (3 * a * t + b) ^ 2 = univariateCubicDiscriminant a b c := by
      rw [univariateCubicDiscriminant_def]
      have hid : (3 * a * t + b) ^ 2 - (b ^ 2 - 3 * a * c) =
          3 * a * (3 * a * t ^ 2 + 2 * b * t + c) := by ring
      rw [hd1, mul_zero, sub_eq_zero] at hid
      exact hid
    have hΔ_nonneg : 0 ≤ univariateCubicDiscriminant a b c := by
      rw [← hsq]; exact sq_nonneg _
    have hlin_nonneg : 0 ≤ 3 * a * t + b := by linarith
    have hsqrt : 3 * a * t + b = Real.sqrt (univariateCubicDiscriminant a b c) := by
      rw [← hsq, Real.sqrt_sq hlin_nonneg]
    have ht : t = univariateCubicMinPoint a b c := by
      rw [univariateCubicMinPoint_def]
      field_simp [ha]
      linarith
    rcases hΔ_nonneg.eq_or_lt with hΔ0 | hΔ_pos
    · exact False.elim (not_isLocalMin_univariateCubic_of_discriminant_eq_zero ha hΔ0.symm t hmin)
    · exact ⟨hΔ_pos, ht⟩
  · rintro ⟨hΔ, rfl⟩
    have hs := strictLocalMin_univariateCubic_of_ne_zero (d := d) ha hΔ
    rw [eventually_nhdsWithin_iff] at hs
    exact hs.mono fun y hy ↦ by
      by_cases hne : y = univariateCubicMinPoint a b c
      · simp [hne]
      · exact (hy hne).le

/-- Rationalized local-minimum formula `-c / (b + √(b^2 - 3*a*c))` whenever `a ≠ 0`,
`0 ≤ b^2 - 3*a*c`, and `b + √(b^2 - 3*a*c) ≠ 0`. -/
theorem univariateCubicMinPoint_eq_neg_div {a b c : ℝ} (ha : a ≠ 0)
    (hΔ : 0 ≤ univariateCubicDiscriminant a b c)
    (hne : b + Real.sqrt (univariateCubicDiscriminant a b c) ≠ 0) :
    univariateCubicMinPoint a b c =
      -c / (b + Real.sqrt (univariateCubicDiscriminant a b c)) := by
  rw [univariateCubicMinPoint_def]
  have hsq : Real.sqrt (univariateCubicDiscriminant a b c) ^ 2 =
      b ^ 2 - 3 * a * c := Real.sq_sqrt hΔ
  field_simp [ha, hne]
  linarith

/-- Sufficient positivity check `0 < b + √Δ` for the rationalized local-minimum formula. -/
theorem add_sqrt_discriminant_pos_of_pos {a b c : ℝ} (hb : 0 < b) :
    0 < b + Real.sqrt (univariateCubicDiscriminant a b c) :=
  add_pos_of_pos_of_nonneg hb (Real.sqrt_nonneg _)

/-- Sufficient nonvanishing check `b + √Δ ≠ 0` when `a ≠ 0` and `c ≠ 0`. -/
theorem add_sqrt_discriminant_ne_zero_of_ne_zero {a b c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hΔ : 0 ≤ univariateCubicDiscriminant a b c) :
    b + Real.sqrt (univariateCubicDiscriminant a b c) ≠ 0 := by
  intro h0
  have hsqrt : Real.sqrt (univariateCubicDiscriminant a b c) = -b := by linarith
  have hsq : (-b) ^ 2 = b ^ 2 - 3 * a * c := by
    rw [← hsqrt, Real.sq_sqrt hΔ, univariateCubicDiscriminant_def]
  have h3ac : 3 * a * c = 0 := by linarith
  exact mul_ne_zero (mul_ne_zero (three_ne_zero : (3 : ℝ) ≠ 0) ha) hc h3ac

/-- Distance from the inflection point `-b / (3a)` to `univariateCubicMinPoint a b c`. -/
theorem abs_univariateCubicMinPoint_sub_inflection {a b c : ℝ} (ha : a ≠ 0) :
    |univariateCubicMinPoint a b c - univariateCubicInflection a b| =
      |Real.sqrt (univariateCubicDiscriminant a b c) / (3 * a)| := by
  rw [univariateCubicMinPoint_def, univariateCubicInflection_def]
  congr 1
  field_simp [ha]
  ring

/-- Sharpness at $\Delta = 0$: $t \mapsto t^3$ has no local minima on $\mathbb{R}$. -/
theorem not_isLocalMin_univariateCubic_cube :
    ∀ t : ℝ, ¬ IsLocalMin (univariateCubic 1 0 0 0) t :=
  not_isLocalMin_univariateCubic_of_discriminant_eq_zero one_ne_zero
    (by simp [univariateCubicDiscriminant_def])

end Nondegenerate

/-! ### General Univariate Trichotomy -/

section Trichotomy

private lemma not_isLocalMin_quadratic_of_neg {b c d : ℝ} (hb : b < 0) (t : ℝ) :
    ¬ IsLocalMin (univariateCubic 0 b c d) t := by
  intro hmin
  have hd2 : 0 ≤ 6 * (0 : ℝ) * t + 2 * b := by
    simpa [deriv_deriv_univariateCubic] using TauCeti.deriv_deriv_nonneg_of_isLocalMin
      (continuous_univariateCubic 0 b c d).continuousAt hmin
  linarith

private lemma not_isLocalMin_linear_of_ne {c d : ℝ} (hc : c ≠ 0) (t : ℝ) :
    ¬ IsLocalMin (univariateCubic 0 0 c d) t := by
  intro hmin
  have hd : deriv (univariateCubic 0 0 c d) t = 0 := hmin.deriv_eq_zero
  simp only [deriv_univariateCubic, mul_zero, zero_mul, zero_add] at hd
  exact hc hd

private lemma existsUnique_isLocalMin_quadratic_of_pos {b c d : ℝ} (hb : 0 < b) :
    (∃! t : ℝ, IsLocalMin (univariateCubic 0 b c d) t) ∧
      ∀ t : ℝ, IsLocalMin (univariateCubic 0 b c d) t →
        ∀ᶠ y in 𝓝[≠] t, univariateCubic 0 b c d t < univariateCubic 0 b c d y := by
  let t0 : ℝ := -c / (2 * b)
  have hval : ∀ y : ℝ, univariateCubic 0 b c d y - univariateCubic 0 b c d t0 =
      b * (y - t0) ^ 2 := fun y ↦ by
    simp only [univariateCubic_def, zero_mul, zero_add, t0]
    field_simp [hb.ne']
    ring
  have hstrict : ∀ᶠ y in 𝓝[≠] t0,
      univariateCubic 0 b c d t0 < univariateCubic 0 b c d y := by
    rw [eventually_nhdsWithin_iff]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    have hsq : 0 < (y - t0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
    linarith [hval y, mul_pos hb hsq]
  have hmin : IsLocalMin (univariateCubic 0 b c d) t0 :=
    (eventually_nhdsWithin_iff.mp hstrict).mono fun y hy ↦ by
      by_cases hy0 : y = t0
      · simp [hy0]
      · exact (hy hy0).le
  have huniq : ∀ y : ℝ, IsLocalMin (univariateCubic 0 b c d) y → y = t0 := by
    intro y hy_min
    have hd : deriv (univariateCubic 0 b c d) y = 0 := hy_min.deriv_eq_zero
    simp only [deriv_univariateCubic, mul_zero, zero_mul, zero_add] at hd
    dsimp only [t0]
    field_simp [hb.ne']
    linarith
  exact ⟨⟨t0, hmin, huniq⟩, fun y hy ↦ (huniq y hy) ▸ hstrict⟩

/-- **General univariate cubic local-minimum trichotomy**: for arbitrary `a, b, c, d : ℝ`
(allowing `a = 0`), `univariateCubic a b c d` satisfies exactly one of:
1. no local minima on `ℝ`;
2. a unique local minimum on `ℝ`, which is strict; or
3. `a = 0 ∧ b = 0 ∧ c = 0` (constant polynomial), where every point is a non-strict local
   minimum. -/
theorem univariateCubic_localMin_trichotomy (a b c d : ℝ) :
    let q := univariateCubic a b c d
    let R1 := ∀ t : ℝ, ¬ IsLocalMin q t
    let R2 := (∃! t : ℝ, IsLocalMin q t) ∧
      ∀ t : ℝ, IsLocalMin q t → ∀ᶠ y in 𝓝[≠] t, q t < q y
    let R3 :=
      a = 0 ∧ b = 0 ∧ c = 0 ∧ ∀ t : ℝ, IsLocalMin q t ∧ ¬ ∀ᶠ y in 𝓝[≠] t, q t < q y
    (R1 ∧ ¬ R2 ∧ ¬ R3) ∨ (¬ R1 ∧ R2 ∧ ¬ R3) ∨ (¬ R1 ∧ ¬ R2 ∧ R3) := by
  intro q R1 R2 R3
  have not_R1_R2 : R1 → ¬ R2 := fun h1 ⟨⟨t, ht, _⟩, _⟩ ↦ h1 t ht
  have not_R1_R3 : R1 → ¬ R3 := fun h1 ⟨_, _, _, h3⟩ ↦ h1 0 (h3 0).1
  have not_R2_R3 : R2 → ¬ R3 := fun ⟨⟨t, ht, _⟩, hstrict⟩ ⟨_, _, _, h3⟩ ↦
    (h3 t).2 (hstrict t ht)
  by_cases ha : a = 0
  · subst ha
    rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
    · have h1 : R1 := not_isLocalMin_quadratic_of_neg hb_neg
      exact Or.inl ⟨h1, not_R1_R2 h1, not_R1_R3 h1⟩
    · by_cases hc : c = 0
      · subst hc
        have hconst : ∀ t : ℝ, IsLocalMin q t ∧ ¬ ∀ᶠ y in 𝓝[≠] t, q t < q y := fun t ↦ by
          refine ⟨Filter.Eventually.of_forall fun y ↦ ?_, fun hlt ↦ ?_⟩
          · simp [q, univariateCubic_const_eq]
          · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlt
            obtain ⟨r, hr, hball⟩ := hlt
            have hlt' := hball (y := t + r / 2)
              (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]; linarith)
              (by simp [ne_of_gt (half_pos hr)])
            simp [q, univariateCubic_const_eq] at hlt'
        have h3 : R3 := ⟨rfl, rfl, rfl, hconst⟩
        exact Or.inr (Or.inr ⟨fun h1 ↦ not_R1_R3 h1 h3, fun h2 ↦ not_R2_R3 h2 h3, h3⟩)
      · have h1 : R1 := not_isLocalMin_linear_of_ne hc
        exact Or.inl ⟨h1, not_R1_R2 h1, not_R1_R3 h1⟩
    · have h2 : R2 := existsUnique_isLocalMin_quadratic_of_pos hb_pos
      have hn1 : ¬ R1 := fun h1 ↦ not_R1_R2 h1 h2
      exact Or.inr (Or.inl ⟨hn1, h2, not_R2_R3 h2⟩)
  · by_cases hΔ : 0 < univariateCubicDiscriminant a b c
    · have huniq : ∀ t : ℝ, IsLocalMin q t → t = univariateCubicMinPoint a b c :=
        fun t ht ↦ ((isLocalMin_univariateCubic_iff_of_ne_zero ha).mp ht).2
      have h2 : R2 :=
        ⟨⟨univariateCubicMinPoint a b c,
          (isLocalMin_univariateCubic_iff_of_ne_zero ha).mpr ⟨hΔ, rfl⟩, huniq⟩,
          fun t ht ↦ (huniq t ht) ▸ strictLocalMin_univariateCubic_of_ne_zero ha hΔ⟩
      have hn1 : ¬ R1 := fun h1 ↦ not_R1_R2 h1 h2
      exact Or.inr (Or.inl ⟨hn1, h2, not_R2_R3 h2⟩)
    · have h1 : R1 := fun t hmin ↦
        hΔ ((isLocalMin_univariateCubic_iff_of_ne_zero ha).mp hmin).1
      exact Or.inl ⟨h1, not_R1_R2 h1, not_R1_R3 h1⟩

end Trichotomy

end PaperLib.Optimization
