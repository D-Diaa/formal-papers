module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-!
# Stochastic Recursive Momentum (STORM): Analytic & Variance-Recurrence Core

Reusable real-analytic and probabilistic core for adaptive recursive-momentum variance reduction
(Cutkosky–Orabona's STORM algorithm and its Riemannian recursive-momentum counterpart), developed
on arbitrary real inner product / Hilbert spaces and probability spaces without
finite-dimensionality assumptions:

1. **Real-analytic STORM step-size and self-bounding inequalities**:
   logarithmic upper bounds for adaptive step-size sums (`storm_log_sum_le_log_one_add`,
   `storm_log_sum_le`), cube-root identities and increment bound (`rpow_one_third_cubed`,
   `rpow_one_third_sq`, `rpow_one_third_sub_le`), step-size bounds and inverse step-size growth
   control (`storm_eta_pos_and_le`, `storm_inv_eta_sub_le`), concave fractional-power
   subadditivity (`rpow_add_le_of_mem_Ioc`), and self-bounding cubic-root decoupling inequalities
   (`storm_self_bounding`, `storm_final_div_sqrt_le`).
2. **Pointwise/expected descent, product-measure orthogonality, and variance recurrence**:
   inner-product descent identity (`storm_pointwise_descent`, `storm_expect_descent`), genuine
   Fubini/product-measure martingale orthogonality and centered second-moment contraction on
   `Fin (T + 1) → Ξ` equipped with `Measure.pi` (`integral_inner_zero_of_indep_coord`,
   `integrable_norm_sub_mean_sq_of_indep_coord`, `integral_norm_sub_mean_sq_le_of_indep_coord`),
   and the general `L_s`-smooth recursive-momentum variance recurrence (`storm_variance_recurrence`,
   `storm_variance_recurrence_weighted_pi`).
3. **Concrete Rademacher measure and sharpness result**:
   `bernoulliHalf`, `bernoulliHalf_def`, `instIsProbabilityMeasureBernoulliHalf`,
   `integral_bernoulliHalf`, `not_storm_log_sum_le_without_bdd`.

## Main declarations

- **Real-analysis STORM inequalities**: `storm_log_sum_le_log_one_add`, `storm_log_sum_le`,
  `rpow_one_third_cubed`, `rpow_one_third_sq`, `rpow_one_third_sub_le`, `storm_eta_pos_and_le`,
  `storm_inv_eta_sub_le`, `rpow_add_le_of_mem_Ioc`, `storm_self_bounding`,
  `storm_final_div_sqrt_le`.
- **Descent, product-measure orthogonality, and variance recurrence**: `storm_pointwise_descent`,
  `storm_expect_descent`, `integral_inner_zero_of_indep_coord`,
  `integrable_norm_sub_mean_sq_of_indep_coord`, `integral_norm_sub_mean_sq_le_of_indep_coord`,
  `storm_variance_recurrence`, `storm_variance_recurrence_weighted_pi`.
- **Rademacher measure and sharpness**: `bernoulliHalf`, `bernoulliHalf_def`,
  `instIsProbabilityMeasureBernoulliHalf`, `integral_bernoulliHalf`,
  `not_storm_log_sum_le_without_bdd`.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace PaperLib.Optimization.RiemannianRetraction

/-! ### 1. Real-Analysis STORM Inequalities -/

private lemma div_le_log_sub_log {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (v - u) / v ≤ Real.log v - Real.log u := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
  rw [Real.log_div hu.ne' hv.ne'] at h
  have h1 : 1 - u / v = (v - u) / v := by field_simp [hv.ne']
  linarith

/-- Intermediate logarithmic upper bound for adaptive STORM step-size sums: for `G > 0`, any
sequence `g : ℕ → ℝ`, and `T : ℕ`,
`∑ t ∈ Finset.range T, (g (t + 1)) ^ 2 / (G ^ 2 + ∑ i ∈ Finset.range (t + 2), (g i) ^ 2)` is at
most `Real.log (1 + (∑ i ∈ Finset.range (T + 1), (g i) ^ 2) / G ^ 2)`. -/
theorem storm_log_sum_le_log_one_add {G : ℝ} (hG : 0 < G) (g : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        (g (t + 1)) ^ 2 / (G ^ 2 + ∑ i ∈ Finset.range (t + 2), (g i) ^ 2) ≤
      Real.log (1 + (∑ i ∈ Finset.range (T + 1), (g i) ^ 2) / G ^ 2) := by
  have hG2 : 0 < G ^ 2 := sq_pos_of_pos hG
  have htele :
      ∑ t ∈ Finset.range T,
          (g (t + 1)) ^ 2 / (G ^ 2 + ∑ i ∈ Finset.range (t + 2), (g i) ^ 2) ≤
        Real.log (G ^ 2 + ∑ i ∈ Finset.range (T + 1), (g i) ^ 2) -
          Real.log (G ^ 2 + (g 0) ^ 2) := by
    induction T with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, Finset.range_one,
        Finset.sum_singleton, sub_self, le_refl]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      set Sk : ℝ := ∑ i ∈ Finset.range (k + 1), (g i) ^ 2
      have hSk : 0 ≤ Sk := Finset.sum_nonneg fun i _ ↦ sq_nonneg (g i)
      rw [Finset.sum_range_succ (fun i ↦ (g i) ^ 2) (k + 1)]
      have hstep :
          (g (k + 1)) ^ 2 / (G ^ 2 + (Sk + (g (k + 1)) ^ 2)) ≤
            Real.log (G ^ 2 + (Sk + (g (k + 1)) ^ 2)) - Real.log (G ^ 2 + Sk) := by
        have h := div_le_log_sub_log (u := G ^ 2 + Sk)
          (v := G ^ 2 + (Sk + (g (k + 1)) ^ 2)) (by linarith)
          (by linarith [sq_nonneg (g (k + 1))])
        have hsub : G ^ 2 + (Sk + (g (k + 1)) ^ 2) - (G ^ 2 + Sk) = (g (k + 1)) ^ 2 := by ring
        rwa [hsub] at h
      linarith
  have hlog_mono : Real.log (G ^ 2) ≤ Real.log (G ^ 2 + (g 0) ^ 2) :=
    Real.log_le_log hG2 (by linarith [sq_nonneg (g 0)])
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (T + 1), (g i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (g i)
  have hlog_eq :
      Real.log (G ^ 2 + ∑ i ∈ Finset.range (T + 1), (g i) ^ 2) - Real.log (G ^ 2) =
        Real.log (1 + (∑ i ∈ Finset.range (T + 1), (g i) ^ 2) / G ^ 2) := by
    rw [← Real.log_div (by linarith) hG2.ne']
    congr 1; field_simp [hG2.ne']
  linarith

/-- Logarithmic upper bound for adaptive STORM step-size sums: for `G > 0`, `g : ℕ → ℝ` satisfying
`0 ≤ g i ≤ G` for all `i`, and any horizon `T : ℕ`,
`∑ t ∈ Finset.range T, (g (t + 1)) ^ 2 / (G ^ 2 + ∑ i ∈ Finset.range (t + 2), (g i) ^ 2) ≤
Real.log (T + 2)`. -/
theorem storm_log_sum_le {G : ℝ} (hG : 0 < G) {g : ℕ → ℝ} (hg0 : ∀ i, 0 ≤ g i)
    (hgG : ∀ i, g i ≤ G) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        (g (t + 1)) ^ 2 / (G ^ 2 + ∑ i ∈ Finset.range (t + 2), (g i) ^ 2) ≤
      Real.log ((T + 2 : ℝ)) := by
  refine (storm_log_sum_le_log_one_add hG g T).trans ?_
  have hG2 : 0 < G ^ 2 := sq_pos_of_pos hG
  have hsum_le : ∑ i ∈ Finset.range (T + 1), (g i) ^ 2 ≤ ((T : ℝ) + 1) * G ^ 2 := by
    calc
      ∑ i ∈ Finset.range (T + 1), (g i) ^ 2
          ≤ ∑ _i ∈ Finset.range (T + 1), G ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              sq_le_sq.mpr (by rw [abs_of_nonneg (hg0 i), abs_of_pos hG]; exact hgG i)
      _ = ((T : ℝ) + 1) * G ^ 2 := by simp [Nat.cast_add]
  have hdiv_le : 1 + (∑ i ∈ Finset.range (T + 1), (g i) ^ 2) / G ^ 2 ≤ (T + 2 : ℝ) := by
    have h1 : (∑ i ∈ Finset.range (T + 1), (g i) ^ 2) / G ^ 2 ≤ (T : ℝ) + 1 := by
      rwa [div_le_iff₀ hG2]
    linarith
  have hpos : 0 < 1 + (∑ i ∈ Finset.range (T + 1), (g i) ^ 2) / G ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (g i)) hG2.le)
  exact Real.log_le_log hpos hdiv_le

/-- Cubing identity `(u ^ (1 / 3 : ℝ)) ^ 3 = u` for `0 ≤ u`. -/
lemma rpow_one_third_cubed {u : ℝ} (hu : 0 ≤ u) : (u ^ (1 / 3 : ℝ)) ^ 3 = u := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num

/-- Squaring identity `(u ^ (1 / 3 : ℝ)) ^ 2 = u ^ (2 / 3 : ℝ)` for `0 ≤ u`. -/
lemma rpow_one_third_sq {u : ℝ} (hu : 0 ≤ u) : (u ^ (1 / 3 : ℝ)) ^ 2 = u ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num

/-- Concave cube-root increment inequality: for `0 < x` and `0 ≤ y`,
`(x + y) ^ (1 / 3 : ℝ) - x ^ (1 / 3 : ℝ) ≤ y / (3 * x ^ (2 / 3 : ℝ))`. -/
theorem rpow_one_third_sub_le {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    (x + y) ^ (1 / 3 : ℝ) - x ^ (1 / 3 : ℝ) ≤ y / (3 * x ^ (2 / 3 : ℝ)) := by
  set a : ℝ := (x + y) ^ (1 / 3 : ℝ)
  set b : ℝ := x ^ (1 / 3 : ℝ)
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hx (1 / 3 : ℝ)
  have hba : b ≤ a := Real.rpow_le_rpow hx.le (by linarith) (by positivity)
  have ha3 : a ^ 3 = x + y := rpow_one_third_cubed (by linarith)
  have hb3 : b ^ 3 = x := rpow_one_third_cubed hx.le
  have hb2 : b ^ 2 = x ^ (2 / 3 : ℝ) := rpow_one_third_sq hx.le
  have hdiff : (a - b) * (3 * b ^ 2) ≤ y := by
    have hquad : 3 * b ^ 2 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith
    calc
      (a - b) * (3 * b ^ 2) ≤ (a - b) * (a ^ 2 + a * b + b ^ 2) :=
        mul_le_mul_of_nonneg_left hquad (sub_nonneg.mpr hba)
      _ = a ^ 3 - b ^ 3 := by ring
      _ = y := by linarith
  have hden : 0 < 3 * x ^ (2 / 3 : ℝ) := by rw [← hb2]; positivity
  rw [le_div_iff₀ hden, ← hb2]
  exact hdiff

/-- Positivity and `1 / (4 * L)` upper bound for adaptive STORM step sizes: when `L > 0`, `κ > 0`,
`(4 * L * κ) ^ 3 ≤ w`, and `0 ≤ S`, the step size `η = κ / (w + S) ^ (1 / 3 : ℝ)` satisfies
`0 < η` and `η ≤ 1 / (4 * L)`. -/
theorem storm_eta_pos_and_le {L κ w S : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (hw1 : (4 * L * κ) ^ 3 ≤ w) (hS : 0 ≤ S) :
    0 < κ / (w + S) ^ (1 / 3 : ℝ) ∧ κ / (w + S) ^ (1 / 3 : ℝ) ≤ 1 / (4 * L) := by
  have h4Lk_pos : 0 < 4 * L * κ := by positivity
  have hwS_pos : 0 < w + S := by linarith [pow_pos h4Lk_pos 3]
  have hden_pos : 0 < (w + S) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hwS_pos (1 / 3 : ℝ)
  refine ⟨div_pos hκ hden_pos, ?_⟩
  have hcbrt : 4 * L * κ ≤ (w + S) ^ (1 / 3 : ℝ) := by
    have h1 : (((4 * L * κ) ^ 3 : ℝ)) ^ (1 / 3 : ℝ) ≤ (w + S) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have h2 : (((4 * L * κ) ^ 3 : ℝ)) ^ (1 / 3 : ℝ) = 4 * L * κ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h4Lk_pos.le]; norm_num
    rwa [h2] at h1
  rw [div_le_div_iff₀ hden_pos (by positivity)]
  nlinarith

/-- Adaptive STORM step-size bounds and inverse step-size increment inequality: for `L > 0`,
`κ > 0`, `(4 * L * κ) ^ 3 ≤ w`, `2 * G ^ 2 ≤ w`, and `0 ≤ S_prev ≤ S_curr` with
`S_curr - S_prev ≤ G ^ 2`, setting `η_curr = κ / (w + S_curr) ^ (1 / 3 : ℝ)` and
`η_prev = κ / (w + S_prev) ^ (1 / 3 : ℝ)`, one has `0 < η_curr`, `η_curr ≤ 1 / (4 * L)`, and
`η_curr⁻¹ - η_prev⁻¹ ≤ (G ^ 2 / (7 * L * κ ^ 3)) * η_curr`. -/
theorem storm_inv_eta_sub_le {G L κ w S_prev S_curr : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (hw1 : (4 * L * κ) ^ 3 ≤ w) (hw2 : 2 * G ^ 2 ≤ w) (hS0 : 0 ≤ S_prev)
    (hS_mono : S_prev ≤ S_curr) (hS_step : S_curr - S_prev ≤ G ^ 2) :
    let η_curr := κ / (w + S_curr) ^ (1 / 3 : ℝ)
    let η_prev := κ / (w + S_prev) ^ (1 / 3 : ℝ)
    (0 < η_curr ∧ η_curr ≤ 1 / (4 * L)) ∧
      η_curr⁻¹ - η_prev⁻¹ ≤ (G ^ 2 / (7 * L * κ ^ 3)) * η_curr := by
  intro η_curr η_prev
  refine ⟨storm_eta_pos_and_le hL hκ hw1 (hS0.trans hS_mono), ?_⟩
  have h4Lk_pos : 0 < 4 * L * κ := by positivity
  have hw_pos : 0 < w := lt_of_lt_of_le (pow_pos h4Lk_pos 3) hw1
  set u : ℝ := (w + S_prev) ^ (1 / 3 : ℝ)
  set v : ℝ := (w + S_curr) ^ (1 / 3 : ℝ)
  have hv_pos : 0 < v := Real.rpow_pos_of_pos (by linarith) (1 / 3 : ℝ)
  have hinv_diff : η_curr⁻¹ - η_prev⁻¹ = (v - u) / κ := by
    change (κ / v)⁻¹ - (κ / u)⁻¹ = (v - u) / κ
    rw [inv_div, inv_div, sub_div]
  have hstep1 : (v - u) / κ ≤ G ^ 2 / (3 * κ * u ^ 2) := by
    have hcube := rpow_one_third_sub_le (x := w + S_prev) (y := S_curr - S_prev)
      (by linarith) (sub_nonneg.mpr hS_mono)
    rw [show w + S_prev + (S_curr - S_prev) = w + S_curr by ring,
      ← rpow_one_third_sq (by linarith : 0 ≤ w + S_prev)] at hcube
    have hdiv : (v - u) / κ ≤ (S_curr - S_prev) / (3 * u ^ 2) / κ :=
      div_le_div_of_nonneg_right hcube hκ.le
    rw [div_div, show 3 * u ^ 2 * κ = 3 * κ * u ^ 2 by ring] at hdiv
    exact hdiv.trans (div_le_div_of_nonneg_right hS_step (by positivity))
  have hden_cmp : 7 * L * κ * v ≤ 3 * u ^ 2 := by
    have hpow3 : (7 * L * κ * v) ^ 3 ≤ (3 * u ^ 2) ^ 3 := by
      have hu3 : u ^ 3 = w + S_prev := rpow_one_third_cubed (by linarith)
      have hv3 : v ^ 3 = w + S_curr := rpow_one_third_cubed (by linarith)
      have hb1 : 64 * (L * κ) ^ 3 ≤ w + S_prev := by
        have : (4 * L * κ) ^ 3 = 64 * (L * κ) ^ 3 := by ring
        linarith
      have hb2 : 2 * (w + S_curr) ≤ 3 * (w + S_prev) := by linarith
      have hprod := mul_le_mul hb1 hb2 (by linarith) (by linarith)
      rw [show (7 * L * κ * v) ^ 3 = 343 * (L * κ) ^ 3 * v ^ 3 by ring, hv3,
        show (3 * u ^ 2) ^ 3 = 27 * (u ^ 3) ^ 2 by ring, hu3]
      nlinarith [show 0 ≤ (L * κ) ^ 3 by positivity]
    exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hpow3
  have hstep2 : G ^ 2 / (3 * κ * u ^ 2) ≤ (G ^ 2 / (7 * L * κ ^ 3)) * η_curr := by
    change G ^ 2 / (3 * κ * u ^ 2) ≤ (G ^ 2 / (7 * L * κ ^ 3)) * (κ / v)
    rw [show (G ^ 2 / (7 * L * κ ^ 3)) * (κ / v) = G ^ 2 / (7 * L * κ ^ 2 * v) by
      field_simp [hL.ne', hκ.ne', hv_pos.ne']]
    refine div_le_div_of_nonneg_left (sq_nonneg G) (by positivity) ?_
    nlinarith [hden_cmp, hκ]
  rw [hinv_diff]
  exact hstep1.trans hstep2

/-- Subadditivity of `u ↦ u ^ p` for `p ∈ (0, 1]` and nonnegative reals `a, b ≥ 0`:
`(a + b) ^ p ≤ a ^ p + b ^ p`. -/
theorem rpow_add_le_of_mem_Ioc {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp0 : 0 < p)
    (hp1 : p ≤ 1) : (a + b) ^ p ≤ a ^ p + b ^ p := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    simp [Real.zero_rpow hp0.ne']
  · have hunit : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → u ≤ u ^ p := fun hu0 hu1 ↦ by
      rcases eq_or_lt_of_le hu0 with rfl | hu_pos
      · simp [Real.zero_rpow hp0.ne']
      · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 hp1
    have hua := hunit (div_nonneg ha hab_pos.le) (div_le_one_of_le₀ (by linarith) hab_pos.le)
    have hub := hunit (div_nonneg hb hab_pos.le) (div_le_one_of_le₀ (by linarith) hab_pos.le)
    have hsum : 1 ≤ (a ^ p + b ^ p) / (a + b) ^ p := by
      calc
        (1 : ℝ) = a / (a + b) + b / (a + b) := by field_simp [hab_pos.ne']
        _ ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := add_le_add hua hub
        _ = (a ^ p + b ^ p) / (a + b) ^ p := by
          rw [Real.div_rpow ha hab_pos.le p, Real.div_rpow hb hab_pos.le p, add_div]
    rwa [le_div_iff₀ (Real.rpow_pos_of_pos hab_pos p), one_mul] at hsum

/-- Self-bounding STORM fractional-power inequality: if `0 ≤ X`, `0 ≤ M`, `0 ≤ A`, and
`X ^ 2 ≤ M * A ^ (1 / 3 : ℝ) + (2 : ℝ) ^ (1 / 3 : ℝ) * M * X ^ (2 / 3 : ℝ)`, then
`X ≤ Real.sqrt (2 * M) * A ^ (1 / 6 : ℝ) + 2 * M ^ (3 / 4 : ℝ)`. -/
theorem storm_self_bounding {X M A : ℝ} (hX : 0 ≤ X) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hbound : X ^ 2 ≤ M * A ^ (1 / 3 : ℝ) + (2 : ℝ) ^ (1 / 3 : ℝ) * M * X ^ (2 / 3 : ℝ)) :
    X ≤ Real.sqrt (2 * M) * A ^ (1 / 6 : ℝ) + 2 * M ^ (3 / 4 : ℝ) := by
  by_cases hcase : (2 : ℝ) ^ (1 / 3 : ℝ) * M * X ^ (2 / 3 : ℝ) ≤ M * A ^ (1 / 3 : ℝ)
  · have hsqrt : X ≤ Real.sqrt (2 * M * A ^ (1 / 3 : ℝ)) := by
      rw [← Real.sqrt_sq hX]
      exact Real.sqrt_le_sqrt (by linarith)
    have hA_sqrt : Real.sqrt (A ^ (1 / 3 : ℝ)) = A ^ (1 / 6 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hA]; norm_num
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * M), hA_sqrt] at hsqrt
    linarith [show 0 ≤ 2 * M ^ (3 / 4 : ℝ) by positivity]
  · push Not at hcase
    rcases eq_or_lt_of_le hX with rfl | hX_pos
    · positivity
    · have hpow3 := pow_le_pow_left₀ (sq_nonneg X) (by linarith :
        X ^ 2 ≤ 2 * (2 : ℝ) ^ (1 / 3 : ℝ) * M * X ^ (2 / 3 : ℝ)) 3
      have h2_cube : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := rpow_one_third_cubed (by positivity)
      have hX_cube : (X ^ (2 / 3 : ℝ)) ^ 3 = X ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX]; norm_num
      rw [show (2 * (2 : ℝ) ^ (1 / 3 : ℝ) * M * X ^ (2 / 3 : ℝ)) ^ 3 =
        8 * ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 * M ^ 3 * (X ^ (2 / 3 : ℝ)) ^ 3 by ring,
        h2_cube, hX_cube] at hpow3
      have hX4 : X ^ 4 ≤ (2 * M ^ (3 / 4 : ℝ)) ^ 4 := by
        have hX4_raw : X ^ 4 ≤ 16 * M ^ 3 := by
          have hX2_pos : 0 < X ^ 2 := sq_pos_of_pos hX_pos
          nlinarith
        have hM4 : (M ^ (3 / 4 : ℝ)) ^ 4 = M ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM]; norm_num
        calc
          X ^ 4 ≤ 16 * M ^ 3 := hX4_raw
          _ = (2 * M ^ (3 / 4 : ℝ)) ^ 4 := by rw [← hM4]; ring
      have hX_le := le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) hX4
      linarith [show 0 ≤ Real.sqrt (2 * M) * A ^ (1 / 6 : ℝ) by positivity]

/-- Horizon normalization of the STORM self-bounding inequality: if `0 ≤ M`, `0 ≤ w`, `0 ≤ δ`,
`0 < T`, and `X ≤ Real.sqrt (2 * M) * (w + 2 * (T : ℝ) * δ ^ 2) ^ (1 / 6 : ℝ) +
2 * M ^ (3 / 4 : ℝ)`, then
`X / Real.sqrt T ≤ (w ^ (1 / 6 : ℝ) * Real.sqrt (2 * M) + 2 * M ^ (3 / 4 : ℝ)) / Real.sqrt T +
2 * Real.sqrt M * δ ^ (1 / 3 : ℝ) / (T : ℝ) ^ (1 / 3 : ℝ)`. -/
theorem storm_final_div_sqrt_le {X M w δ : ℝ} {T : ℕ} (hM : 0 ≤ M) (hw : 0 ≤ w) (hδ : 0 ≤ δ)
    (hT : 0 < T)
    (hbound : X ≤ Real.sqrt (2 * M) * (w + 2 * (T : ℝ) * δ ^ 2) ^ (1 / 6 : ℝ) +
      2 * M ^ (3 / 4 : ℝ)) :
    X / Real.sqrt T ≤
      (w ^ (1 / 6 : ℝ) * Real.sqrt (2 * M) + 2 * M ^ (3 / 4 : ℝ)) / Real.sqrt T +
        2 * Real.sqrt M * δ ^ (1 / 3 : ℝ) / (T : ℝ) ^ (1 / 3 : ℝ) := by
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hsubadd := rpow_add_le_of_mem_Ioc hw (by positivity : 0 ≤ 2 * (T : ℝ) * δ ^ 2)
    (by positivity : (0 : ℝ) < 1 / 6) (by norm_num)
  have hX_split :
      X ≤ (w ^ (1 / 6 : ℝ) * Real.sqrt (2 * M) + 2 * M ^ (3 / 4 : ℝ)) +
        Real.sqrt (2 * M) * (2 * (T : ℝ) * δ ^ 2) ^ (1 / 6 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hsubadd (Real.sqrt_nonneg (2 * M))
    linarith
  have hdiv1 :
      X / Real.sqrt T ≤
        (w ^ (1 / 6 : ℝ) * Real.sqrt (2 * M) + 2 * M ^ (3 / 4 : ℝ)) / Real.sqrt T +
          Real.sqrt (2 * M) * (2 * (T : ℝ) * δ ^ 2) ^ (1 / 6 : ℝ) / Real.sqrt T := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hX_split hsqrtT_pos.le
  have hfactor :
      (2 * (T : ℝ) * δ ^ 2) ^ (1 / 6 : ℝ) =
        (2 : ℝ) ^ (1 / 6 : ℝ) * (T : ℝ) ^ (1 / 6 : ℝ) * δ ^ (1 / 3 : ℝ) := by
    rw [Real.mul_rpow (by positivity : 0 ≤ 2 * (T : ℝ)) (sq_nonneg δ),
      Real.mul_rpow (by positivity) hT_pos.le,
      show (δ ^ 2) ^ (1 / 6 : ℝ) = δ ^ (1 / 3 : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hδ]; norm_num]
  have hconst_le : Real.sqrt 2 * (2 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
    have hpow6 : (Real.sqrt 2 * (2 : ℝ) ^ (1 / 6 : ℝ)) ^ 6 ≤ (2 : ℝ) ^ 6 := by
      have hsq : (Real.sqrt 2) ^ 6 = 8 := by
        calc
          (Real.sqrt 2) ^ 6 = ((Real.sqrt 2) ^ 2) ^ 3 := by ring
          _ = 8 := by rw [Real.sq_sqrt (by positivity)]; norm_num
      have hr : ((2 : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]; norm_num
      rw [mul_pow, hsq, hr]; norm_num
    exact le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by positivity) hpow6
  have hT_pow : (T : ℝ) ^ (1 / 6 : ℝ) / Real.sqrt T = 1 / (T : ℝ) ^ (1 / 3 : ℝ) := by
    have hsqrt_split : Real.sqrt T = (T : ℝ) ^ (1 / 6 : ℝ) * (T : ℝ) ^ (1 / 3 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT_pos]; norm_num
    rw [hsqrt_split, div_eq_div_iff (mul_pos (Real.rpow_pos_of_pos hT_pos _)
      (Real.rpow_pos_of_pos hT_pos _)).ne' (Real.rpow_pos_of_pos hT_pos _).ne']
    ring
  have htail :
      Real.sqrt (2 * M) * (2 * (T : ℝ) * δ ^ 2) ^ (1 / 6 : ℝ) / Real.sqrt T ≤
        2 * Real.sqrt M * δ ^ (1 / 3 : ℝ) / (T : ℝ) ^ (1 / 3 : ℝ) := by
    rw [hfactor, mul_comm 2 M, Real.sqrt_mul hM 2]
    calc
      Real.sqrt M * Real.sqrt 2 *
          ((2 : ℝ) ^ (1 / 6 : ℝ) * (T : ℝ) ^ (1 / 6 : ℝ) * δ ^ (1 / 3 : ℝ)) / Real.sqrt T
          = (Real.sqrt 2 * (2 : ℝ) ^ (1 / 6 : ℝ)) *
              (Real.sqrt M * δ ^ (1 / 3 : ℝ) * ((T : ℝ) ^ (1 / 6 : ℝ) / Real.sqrt T)) := by ring
      _ = (Real.sqrt 2 * (2 : ℝ) ^ (1 / 6 : ℝ)) *
            (Real.sqrt M * δ ^ (1 / 3 : ℝ) / (T : ℝ) ^ (1 / 3 : ℝ)) := by rw [hT_pow]; ring
      _ ≤ 2 * (Real.sqrt M * δ ^ (1 / 3 : ℝ) / (T : ℝ) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hconst_le (by positivity)
      _ = 2 * Real.sqrt M * δ ^ (1 / 3 : ℝ) / (T : ℝ) ^ (1 / 3 : ℝ) := by ring
  linarith

/-! ### 2. Pointwise & Expected Descent, Product-Measure Orthogonality, and Variance Recurrence -/

section Descent

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Pointwise smoothness descent with inexact search direction: in any real inner product space `F`,
if `ψ_next ≤ ψ_curr - ⟪g, η • d⟫_ℝ + (η ^ 2 * L / 2) * ‖d‖ ^ 2`, `0 ≤ η`, and `η * L ≤ 1`, then
`ψ_next - ψ_curr ≤ -(η / 2) * ‖g‖ ^ 2 + (η / 2) * ‖d - g‖ ^ 2`. -/
theorem storm_pointwise_descent {ψ_next ψ_curr η L : ℝ} {g d : F}
    (hψ : ψ_next ≤ ψ_curr - ⟪g, η • d⟫_ℝ + (η ^ 2 * L / 2) * ‖d‖ ^ 2)
    (hη : 0 ≤ η) (hηL : η * L ≤ 1) :
    ψ_next - ψ_curr ≤ -(η / 2) * ‖g‖ ^ 2 + (η / 2) * ‖d - g‖ ^ 2 := by
  have hnorm : ‖d - g‖ ^ 2 = ‖d‖ ^ 2 - 2 * ⟪g, d⟫_ℝ + ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hsmul : ⟪g, η • d⟫_ℝ = η * ⟪g, d⟫_ℝ := real_inner_smul_right g d η
  have hdrop : (η / 2) * (η * L - 1) * ‖d‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (sq_nonneg ‖d‖)
  have hident :
      -(η / 2) * ‖g‖ ^ 2 + (η / 2) * (‖d‖ ^ 2 - 2 * ⟪g, d⟫_ℝ + ‖g‖ ^ 2) =
        -(η * ⟪g, d⟫_ℝ) + (η ^ 2 * L / 2) * ‖d‖ ^ 2 - η / 2 * (η * L - 1) * ‖d‖ ^ 2 := by
    ring
  rw [hnorm, hident, ← hsmul]
  linarith [hψ, hdrop]

/-- Integrated smoothness descent on a measure space `(Ω, μ)`: pointwise smoothness descent along
`d` with `0 ≤ η ω` and `η ω * L ≤ 1` integrates to
`∫ ω, (ψ_next ω - ψ_curr ω) ∂μ ≤ ∫ ω, (-(η ω / 2) * ‖g ω‖ ^ 2 + (η ω / 2) * ‖d ω - g ω‖ ^ 2) ∂μ`. -/
theorem storm_expect_descent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ψ_next ψ_curr η : Ω → ℝ} {L : ℝ} {g d : Ω → F}
    (hψ : ∀ ω, ψ_next ω ≤ ψ_curr ω - ⟪g ω, η ω • d ω⟫_ℝ + ((η ω) ^ 2 * L / 2) * ‖d ω‖ ^ 2)
    (hη : ∀ ω, 0 ≤ η ω) (hηL : ∀ ω, η ω * L ≤ 1)
    (hint_lhs : Integrable (fun ω ↦ ψ_next ω - ψ_curr ω) μ)
    (hint_rhs : Integrable (fun ω ↦ -(η ω / 2) * ‖g ω‖ ^ 2 + (η ω / 2) * ‖d ω - g ω‖ ^ 2) μ) :
    ∫ ω, (ψ_next ω - ψ_curr ω) ∂μ ≤
      ∫ ω, (-(η ω / 2) * ‖g ω‖ ^ 2 + (η ω / 2) * ‖d ω - g ω‖ ^ 2) ∂μ :=
  integral_mono hint_lhs hint_rhs fun ω ↦ storm_pointwise_descent (hψ ω) (hη ω) (hηL ω)

end Descent

section IndepCoord

private lemma update_insertNth_self {Ξ : Type*} {T : ℕ} (t : Fin (T + 1)) (ξ₀ ξ : Ξ)
    (ω' : Fin T → Ξ) :
    Function.update (Fin.insertNth (α := fun _ ↦ Ξ) t ξ₀ ω') t ξ =
      Fin.insertNth (α := fun _ ↦ Ξ) t ξ ω' := by
  ext j
  rcases eq_or_ne j t with rfl | hj
  · simp [Fin.insertNth_apply_same]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [Fin.insertNth_apply_succAbove]

private lemma norm_integral_sq_le_integral_norm_sq {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {P : Measure α} [IsProbabilityMeasure P]
    {W : α → F} (hW2 : Integrable (fun x ↦ ‖W x‖ ^ 2) P) :
    ‖∫ x, W x ∂P‖ ^ 2 ≤ ∫ x, ‖W x‖ ^ 2 ∂P := by
  have h1 : ‖∫ x, W x ∂P‖ ≤ ∫ x, ‖W x‖ ∂P := norm_integral_le_integral_norm W
  have h_amgm : ∀ x, 2 * (‖∫ y, W y ∂P‖ * ‖W x‖) ≤ ‖∫ y, W y ∂P‖ ^ 2 + ‖W x‖ ^ 2 := fun x ↦ by
    nlinarith [sq_nonneg (‖∫ y, W y ∂P‖ - ‖W x‖)]
  set m : ℝ := ‖∫ x, W x ∂P‖
  by_cases hW_norm : Integrable (fun x ↦ ‖W x‖) P
  · have hlhs : ∫ x, 2 * (m * ‖W x‖) ∂P = 2 * (m * ∫ x, ‖W x‖ ∂P) := by
      rw [integral_const_mul, integral_const_mul]
    have hrhs : ∫ x, (m ^ 2 + ‖W x‖ ^ 2) ∂P = m ^ 2 + ∫ x, ‖W x‖ ^ 2 ∂P := by
      have hadd := integral_add (integrable_const (m ^ 2) (μ := P)) hW2
      simpa [integral_const, probReal_univ] using hadd
    have hint_ineq' : ∫ x, 2 * (m * ‖W x‖) ∂P ≤ ∫ x, (m ^ 2 + ‖W x‖ ^ 2) ∂P :=
      integral_mono ((hW_norm.const_mul m).const_mul 2)
        ((integrable_const (m ^ 2)).add hW2) h_amgm
    rw [hlhs, hrhs] at hint_ineq'
    nlinarith [norm_nonneg (∫ x, W x ∂P)]
  · have hzero : ∫ x, W x ∂P = 0 := integral_undef (mt Integrable.norm hW_norm)
    rw [show m = 0 by simp [m, hzero], zero_pow (by decide : 2 ≠ 0)]
    exact integral_nonneg fun x : α ↦ sq_nonneg ‖W x‖

private lemma integral_norm_sub_integral_sq_le {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {P : Measure α}
    [IsProbabilityMeasure P] {W : α → F} (hW : Integrable W P)
    (hW2 : Integrable (fun x ↦ ‖W x‖ ^ 2) P) :
    ∫ x, ‖W x - ∫ y, W y ∂P‖ ^ 2 ∂P ≤ ∫ x, ‖W x‖ ^ 2 ∂P := by
  set m : F := ∫ y, W y ∂P
  have hexpand : ∀ x, ‖W x - m‖ ^ 2 = (‖W x‖ ^ 2 + ‖m‖ ^ 2) - 2 * ⟪m, W x⟫_ℝ := fun x ↦ by
    rw [norm_sub_sq_real, real_inner_comm]; ring
  have hint_sum : Integrable (fun x ↦ ‖W x‖ ^ 2 + ‖m‖ ^ 2) P :=
    hW2.add (integrable_const (‖m‖ ^ 2))
  have hint_in : Integrable (fun x ↦ 2 * ⟪m, W x⟫_ℝ) P := (hW.const_inner m).const_mul 2
  calc
    ∫ x, ‖W x - m‖ ^ 2 ∂P
        = ∫ x, ((‖W x‖ ^ 2 + ‖m‖ ^ 2) - 2 * ⟪m, W x⟫_ℝ) ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall hexpand)
    _ = (∫ x, (‖W x‖ ^ 2 + ‖m‖ ^ 2) ∂P) - ∫ x, 2 * ⟪m, W x⟫_ℝ ∂P :=
          integral_sub hint_sum hint_in
    _ = (∫ x, ‖W x‖ ^ 2 ∂P) + ‖m‖ ^ 2 - 2 * ‖m‖ ^ 2 := by
          rw [integral_add hW2 (integrable_const _), integral_const, probReal_univ, one_smul,
            integral_const_mul, integral_inner hW m, real_inner_self_eq_norm_sq]
    _ ≤ ∫ x, ‖W x‖ ^ 2 ∂P := by nlinarith [sq_nonneg ‖m‖]

variable {Ξ : Type*} [MeasurableSpace Ξ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Product-measure coordinate orthogonality on `Ω = Fin (T + 1) → Ξ` equipped with
`Measure.pi (fun _ ↦ ν)`: if `Y` does not depend on coordinate `t` and `X` has zero `ν`-mean
along coordinate `t` for every configuration `ω`, then `∫ ω, ⟪X ω, Y ω⟫_ℝ ∂(Measure.pi _) = 0`. -/
theorem integral_inner_zero_of_indep_coord {ν : Measure Ξ} [SigmaFinite ν] {T : ℕ}
    (t : Fin (T + 1)) {X Y : (Fin (T + 1) → Ξ) → F}
    (hY_indep : ∀ (ω : Fin (T + 1) → Ξ) (ξ : Ξ), Y (Function.update ω t ξ) = Y ω)
    (hX_zero : ∀ ω : Fin (T + 1) → Ξ, ∫ ξ, X (Function.update ω t ξ) ∂ν = 0)
    (hX_int : Integrable X (Measure.pi fun _ : Fin (T + 1) ↦ ν))
    (hint_inner : Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) (Measure.pi fun _ : Fin (T + 1) ↦ ν)) :
    ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂(Measure.pi fun _ : Fin (T + 1) ↦ ν) = 0 := by
  rcases isEmpty_or_nonempty Ξ with hΞ | hne
  · have : IsEmpty (Fin (T + 1) → Ξ) := ⟨fun ω ↦ hΞ.false (ω t)⟩
    exact integral_of_isEmpty
  · obtain ⟨ξ₀⟩ := hne
    set μ' : Measure (Fin T → Ξ) := Measure.pi fun _ : Fin T ↦ ν
    set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ Ξ) t).symm
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) ↦ ν) t).symm
    have hint_prod : Integrable (fun p : Ξ × (Fin T → Ξ) ↦ ⟪X (e p), Y (e p)⟫_ℝ) (ν.prod μ') :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint_inner
    have hX_prod : Integrable (fun p : Ξ × (Fin T → Ξ) ↦ X (e p)) (ν.prod μ') :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hX_int
    rw [← hmp.integral_comp', integral_prod_symm _ hint_prod]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hX_prod.prod_left_ae] with ω' hX_slice
    set ω₀ : Fin (T + 1) → Ξ := Fin.insertNth (α := fun _ ↦ Ξ) t ξ₀ ω'
    have he_eq : ∀ ξ : Ξ, e (ξ, ω') = Function.update ω₀ t ξ := fun ξ ↦ by
      change Fin.insertNth (α := fun _ ↦ Ξ) t ξ ω' = Function.update ω₀ t ξ
      exact (update_insertNth_self t ξ₀ ξ ω').symm
    have hX_slice' : Integrable (fun ξ ↦ X (Function.update ω₀ t ξ)) ν := by
      simpa only [he_eq] using hX_slice
    calc
      ∫ ξ, ⟪X (e (ξ, ω')), Y (e (ξ, ω'))⟫_ℝ ∂ν
          = ∫ ξ, ⟪Y ω₀, X (Function.update ω₀ t ξ)⟫_ℝ ∂ν := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
            dsimp only; rw [he_eq ξ, hY_indep ω₀ ξ, real_inner_comm]
      _ = ⟪Y ω₀, ∫ ξ, X (Function.update ω₀ t ξ) ∂ν⟫_ℝ := integral_inner hX_slice' (Y ω₀)
      _ = 0 := by rw [hX_zero ω₀, inner_zero_right]

omit [CompleteSpace F] in
/-- Square-integrability of coordinatewise centered random vectors `Z - μZ` on the product
probability space `Ω = Fin (T + 1) → Ξ` equipped with `Measure.pi (fun _ ↦ ν)`. -/
theorem integrable_norm_sub_mean_sq_of_indep_coord {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {T : ℕ} (t : Fin (T + 1)) {Z μZ : (Fin (T + 1) → Ξ) → F}
    (hμZ : ∀ ω, μZ ω = ∫ ξ, Z (Function.update ω t ξ) ∂ν)
    (hZ_int : Integrable Z (Measure.pi fun _ : Fin (T + 1) ↦ ν))
    (hZ_sq : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) (Measure.pi fun _ : Fin (T + 1) ↦ ν)) :
    Integrable (fun ω ↦ ‖Z ω - μZ ω‖ ^ 2) (Measure.pi fun _ : Fin (T + 1) ↦ ν) := by
  set μ' : Measure (Fin T → Ξ) := Measure.pi fun _ : Fin T ↦ ν
  set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ Ξ) t).symm
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) ↦ ν) t).symm
  rw [← hmp.integrable_comp_emb e.measurableEmbedding]
  have hZ_prod : Integrable (fun p : Ξ × (Fin T → Ξ) ↦ Z (e p)) (ν.prod μ') :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hZ_int
  have hZsq_prod : Integrable (fun p : Ξ × (Fin T → Ξ) ↦ ‖Z (e p)‖ ^ 2) (ν.prod μ') :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hZ_sq
  have hμZ_eq : ∀ p : Ξ × (Fin T → Ξ), μZ (e p) = ∫ ξ', Z (e (ξ', p.2)) ∂ν := by
    rintro ⟨ξ, ω'⟩
    rw [hμZ (e (ξ, ω'))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ' ↦ ?_)
    change Z (Function.update (Fin.insertNth (α := fun _ ↦ Ξ) t ξ ω') t ξ') =
      Z (Fin.insertNth (α := fun _ ↦ Ξ) t ξ' ω')
    rw [update_insertNth_self]
  have hμZ_aesm : AEStronglyMeasurable (fun p : Ξ × (Fin T → Ξ) ↦ μZ (e p)) (ν.prod μ') :=
    (hZ_prod.integral_prod_right.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).congr
      (Filter.Eventually.of_forall fun p ↦ (hμZ_eq p).symm)
  have hdiff_aesm :
      AEStronglyMeasurable (fun p : Ξ × (Fin T → Ξ) ↦ ‖Z (e p) - μZ (e p)‖ ^ 2) (ν.prod μ') :=
    (hZ_prod.aestronglyMeasurable.sub hμZ_aesm).norm.pow 2
  have hdom_int :
      Integrable (fun p : Ξ × (Fin T → Ξ) ↦
        2 * ‖Z (e p)‖ ^ 2 + 2 * ∫ ξ', ‖Z (e (ξ', p.2))‖ ^ 2 ∂ν) (ν.prod μ') :=
    (hZsq_prod.const_mul 2).add ((hZsq_prod.integral_prod_right.comp_snd ν).const_mul 2)
  refine hdom_int.mono' hdiff_aesm ?_
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
    hZsq_prod.prod_left_ae] with p hp_sq
  rw [show ‖((fun ω ↦ ‖Z ω - μZ ω‖ ^ 2) ∘ e) p‖ = ‖Z (e p) - μZ (e p)‖ ^ 2 from
    Real.norm_of_nonneg (sq_nonneg _), hμZ_eq p]
  have hpar : ‖Z (e p) - ∫ ξ', Z (e (ξ', p.2)) ∂ν‖ ^ 2 ≤
      2 * ‖Z (e p)‖ ^ 2 + 2 * ‖∫ ξ', Z (e (ξ', p.2)) ∂ν‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le (Z (e p)) (∫ ξ', Z (e (ξ', p.2)) ∂ν)) 2
    nlinarith [sq_nonneg (‖Z (e p)‖ - ‖∫ ξ', Z (e (ξ', p.2)) ∂ν‖)]
  have hle := norm_integral_sq_le_integral_norm_sq hp_sq
  linarith [hpar, hle]

/-- Coordinatewise variance reduction on `Ω = Fin (T + 1) → Ξ` equipped with the product
probability measure `Measure.pi (fun _ ↦ ν)`: subtracting the `ν`-conditional mean
`μZ ω = ∫ ξ, Z (Function.update ω t ξ) ∂ν` contracts expected squared norm,
`∫ ω, ‖Z ω - μZ ω‖ ^ 2 ∂(Measure.pi _) ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂(Measure.pi _)`. -/
theorem integral_norm_sub_mean_sq_le_of_indep_coord {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {T : ℕ} (t : Fin (T + 1)) {Z μZ : (Fin (T + 1) → Ξ) → F}
    (hμZ : ∀ ω, μZ ω = ∫ ξ, Z (Function.update ω t ξ) ∂ν)
    (hZ_int : Integrable Z (Measure.pi fun _ : Fin (T + 1) ↦ ν))
    (hZ_sq : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) (Measure.pi fun _ : Fin (T + 1) ↦ ν)) :
    ∫ ω, ‖Z ω - μZ ω‖ ^ 2 ∂(Measure.pi fun _ : Fin (T + 1) ↦ ν) ≤
      ∫ ω, ‖Z ω‖ ^ 2 ∂(Measure.pi fun _ : Fin (T + 1) ↦ ν) := by
  set μ' : Measure (Fin T → Ξ) := Measure.pi fun _ : Fin T ↦ ν
  set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ Ξ) t).symm
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) ↦ ν) t).symm
  have hsub_prod : Integrable (fun p : Ξ × (Fin T → Ξ) ↦ ‖Z (e p) - μZ (e p)‖ ^ 2) (ν.prod μ') :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr
      (integrable_norm_sub_mean_sq_of_indep_coord t hμZ hZ_int hZ_sq)
  have hZ_prod : Integrable (fun p : Ξ × (Fin T → Ξ) ↦ Z (e p)) (ν.prod μ') :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hZ_int
  have hZsq_prod : Integrable (fun p : Ξ × (Fin T → Ξ) ↦ ‖Z (e p)‖ ^ 2) (ν.prod μ') :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hZ_sq
  rw [← hmp.integral_comp' (fun ω ↦ ‖Z ω - μZ ω‖ ^ 2), ← hmp.integral_comp' (fun ω ↦ ‖Z ω‖ ^ 2),
    integral_prod_symm _ hsub_prod, integral_prod_symm _ hZsq_prod]
  refine integral_mono_ae hsub_prod.integral_prod_right hZsq_prod.integral_prod_right ?_
  filter_upwards [hZ_prod.prod_left_ae, hZsq_prod.prod_left_ae] with ω' hZ_sl hZsq_sl
  have hμZ_const : ∀ ξ : Ξ, μZ (e (ξ, ω')) = ∫ ξ', Z (e (ξ', ω')) ∂ν := fun ξ ↦ by
    rw [hμZ (e (ξ, ω'))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ' ↦ ?_)
    change Z (Function.update (Fin.insertNth (α := fun _ ↦ Ξ) t ξ ω') t ξ') =
      Z (Fin.insertNth (α := fun _ ↦ Ξ) t ξ' ω')
    rw [update_insertNth_self]
  have hlhs_eq :
      (∫ ξ, ‖Z (e (ξ, ω')) - μZ (e (ξ, ω'))‖ ^ 2 ∂ν) =
        ∫ ξ, ‖Z (e (ξ, ω')) - ∫ ξ', Z (e (ξ', ω')) ∂ν‖ ^ 2 ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by dsimp only; rw [hμZ_const ξ])
  rw [hlhs_eq]
  exact integral_norm_sub_integral_sq_le hZ_sl hZsq_sl

end IndepCoord

section VarianceRecurrence

private lemma norm_add_sq_le_two_mul_add_two_mul {F : Type*} [NormedAddCommGroup F] (u v : F) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Recursive-momentum variance recurrence on a measure space `(Ω, μ)` with real inner product
space `F` and separate stochastic gradient smoothness constant `L_s`: given the centered-increment
decomposition `s_next = a_next • (g_next - μ_next) + (1 - a_next) • (Δ_next - μΔ_next) +
(1 - a_next) • T_prev_s`, vector-transport contraction `‖T_prev_s ω‖ ≤ ‖s_prev ω‖`, stochastic
increment Lipschitz bound `‖Δ_next ω‖ ≤ L_s * η_prev ω * ‖s_prev ω + μ_prev ω‖`, expectation
orthogonality, and centered second-moment contraction, one obtains
`∫ ω, ‖s_next ω‖ ^ 2 ∂μ ≤ ∫ ω, (2 * (a_next ω) ^ 2 * ‖g_next ω‖ ^ 2 +
(1 - a_next ω) ^ 2 * (1 + 4 * L_s ^ 2 * (η_prev ω) ^ 2) * ‖s_prev ω‖ ^ 2 +
4 * (1 - a_next ω) ^ 2 * L_s ^ 2 * (η_prev ω) ^ 2 * ‖μ_prev ω‖ ^ 2) ∂μ`. -/
theorem storm_variance_recurrence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s_next g_next μ_next Δ_next μΔ_next T_prev_s s_prev μ_prev : Ω → F}
    {a_next η_prev : Ω → ℝ} {L_s : ℝ}
    (hs_next : ∀ ω, s_next ω =
      a_next ω • (g_next ω - μ_next ω) + (1 - a_next ω) • (Δ_next ω - μΔ_next ω) +
        (1 - a_next ω) • T_prev_s ω)
    (hT : ∀ ω, ‖T_prev_s ω‖ ≤ ‖s_prev ω‖)
    (hΔ : ∀ ω, ‖Δ_next ω‖ ≤ L_s * η_prev ω * ‖s_prev ω + μ_prev ω‖)
    (horth : ∫ ω, ⟪a_next ω • (g_next ω - μ_next ω) + (1 - a_next ω) • (Δ_next ω - μΔ_next ω),
      (1 - a_next ω) • T_prev_s ω⟫_ℝ ∂μ = 0)
    (hvar : ∫ ω, ‖a_next ω • (g_next ω - μ_next ω) +
        (1 - a_next ω) • (Δ_next ω - μΔ_next ω)‖ ^ 2 ∂μ ≤
      ∫ ω, ‖a_next ω • g_next ω + (1 - a_next ω) • Δ_next ω‖ ^ 2 ∂μ)
    (hint_U : Integrable (fun ω ↦
      ‖a_next ω • (g_next ω - μ_next ω) + (1 - a_next ω) • (Δ_next ω - μΔ_next ω)‖ ^ 2) μ)
    (hint_V : Integrable (fun ω ↦ ‖(1 - a_next ω) • T_prev_s ω‖ ^ 2) μ)
    (hint_inner : Integrable (fun ω ↦
      ⟪a_next ω • (g_next ω - μ_next ω) + (1 - a_next ω) • (Δ_next ω - μΔ_next ω),
        (1 - a_next ω) • T_prev_s ω⟫_ℝ) μ)
    (hint_W : Integrable (fun ω ↦ ‖a_next ω • g_next ω + (1 - a_next ω) • Δ_next ω‖ ^ 2) μ)
    (hint_rhs : Integrable (fun ω ↦
      2 * (a_next ω) ^ 2 * ‖g_next ω‖ ^ 2 +
        (1 - a_next ω) ^ 2 * (1 + 4 * L_s ^ 2 * (η_prev ω) ^ 2) * ‖s_prev ω‖ ^ 2 +
        4 * (1 - a_next ω) ^ 2 * L_s ^ 2 * (η_prev ω) ^ 2 * ‖μ_prev ω‖ ^ 2) μ) :
    ∫ ω, ‖s_next ω‖ ^ 2 ∂μ ≤
      ∫ ω, (2 * (a_next ω) ^ 2 * ‖g_next ω‖ ^ 2 +
        (1 - a_next ω) ^ 2 * (1 + 4 * L_s ^ 2 * (η_prev ω) ^ 2) * ‖s_prev ω‖ ^ 2 +
        4 * (1 - a_next ω) ^ 2 * L_s ^ 2 * (η_prev ω) ^ 2 * ‖μ_prev ω‖ ^ 2) ∂μ := by
  set U : Ω → F := fun ω ↦
    a_next ω • (g_next ω - μ_next ω) + (1 - a_next ω) • (Δ_next ω - μΔ_next ω)
  set V : Ω → F := fun ω ↦ (1 - a_next ω) • T_prev_s ω
  have hexpand : ∀ ω, ‖s_next ω‖ ^ 2 = (‖U ω‖ ^ 2 + ‖V ω‖ ^ 2) + 2 * ⟪U ω, V ω⟫_ℝ := fun ω ↦ by
    rw [hs_next ω, norm_add_sq_real]; ring
  have hsplit : ∫ ω, ‖s_next ω‖ ^ 2 ∂μ = (∫ ω, ‖U ω‖ ^ 2 ∂μ) + ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
    calc
      ∫ ω, ‖s_next ω‖ ^ 2 ∂μ
          = ∫ ω, ((‖U ω‖ ^ 2 + ‖V ω‖ ^ 2) + 2 * ⟪U ω, V ω⟫_ℝ) ∂μ :=
            integral_congr_ae (Filter.Eventually.of_forall hexpand)
      _ = (∫ ω, ‖U ω‖ ^ 2 + ‖V ω‖ ^ 2 ∂μ) + ∫ ω, 2 * ⟪U ω, V ω⟫_ℝ ∂μ :=
            integral_add (hint_U.add hint_V) (hint_inner.const_mul 2)
      _ = (∫ ω, ‖U ω‖ ^ 2 ∂μ) + ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
            rw [integral_add hint_U hint_V, integral_const_mul, horth, mul_zero, add_zero]
  have hvar_step :
      ∫ ω, ‖s_next ω‖ ^ 2 ∂μ ≤
        ∫ ω, (‖a_next ω • g_next ω + (1 - a_next ω) • Δ_next ω‖ ^ 2 + ‖V ω‖ ^ 2) ∂μ := by
    rw [hsplit, integral_add hint_W hint_V]
    exact add_le_add_left hvar _
  refine hvar_step.trans (integral_mono (hint_W.add hint_V) hint_rhs fun ω ↦ ?_)
  have hW_le : ‖a_next ω • g_next ω + (1 - a_next ω) • Δ_next ω‖ ^ 2 ≤
      2 * (a_next ω) ^ 2 * ‖g_next ω‖ ^ 2 + 2 * (1 - a_next ω) ^ 2 * ‖Δ_next ω‖ ^ 2 := by
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc] using
      norm_add_sq_le_two_mul_add_two_mul (a_next ω • g_next ω) ((1 - a_next ω) • Δ_next ω)
  have hΔ_sq : ‖Δ_next ω‖ ^ 2 ≤
      L_s ^ 2 * (η_prev ω) ^ 2 * (2 * ‖s_prev ω‖ ^ 2 + 2 * ‖μ_prev ω‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hΔ ω) 2
    have h2 := norm_add_sq_le_two_mul_add_two_mul (s_prev ω) (μ_prev ω)
    calc
      ‖Δ_next ω‖ ^ 2 ≤ L_s ^ 2 * (η_prev ω) ^ 2 * ‖s_prev ω + μ_prev ω‖ ^ 2 := by
        linarith [show (L_s * η_prev ω * ‖s_prev ω + μ_prev ω‖) ^ 2 =
          L_s ^ 2 * (η_prev ω) ^ 2 * ‖s_prev ω + μ_prev ω‖ ^ 2 by ring]
      _ ≤ L_s ^ 2 * (η_prev ω) ^ 2 * (2 * ‖s_prev ω‖ ^ 2 + 2 * ‖μ_prev ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg L_s) (sq_nonneg (η_prev ω)))
  have hV_le : ‖V ω‖ ^ 2 ≤ (1 - a_next ω) ^ 2 * ‖s_prev ω‖ ^ 2 := by
    change ‖(1 - a_next ω) • T_prev_s ω‖ ^ 2 ≤ (1 - a_next ω) ^ 2 * ‖s_prev ω‖ ^ 2
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hT ω) 2) (sq_nonneg _)
  nlinarith [sq_nonneg (1 - a_next ω)]

/-- Weighted recursive-momentum variance recurrence on the product probability space
`Ω = Fin (T + 1) → Ξ` equipped with `Measure.pi (fun _ ↦ ν)` (for instance with weight
`w_prev ω = (η_prev ω)⁻¹` or `w_prev ω = 1`): when `a_next`, `T_prev_s`, and the nonnegative
weight `w_prev` do not depend on the fresh sample coordinate `t`, both martingale orthogonality
and variance reduction are discharged automatically via Fubini on `Measure.pi`. -/
theorem storm_variance_recurrence_weighted_pi {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] [CompleteSpace F] {T : ℕ} (t : Fin (T + 1))
    {s_next g_next μ_next Δ_next μΔ_next T_prev_s s_prev μ_prev : (Fin (T + 1) → Ξ) → F}
    {a_next η_prev w_prev : (Fin (T + 1) → Ξ) → ℝ} {L_s : ℝ}
    (hs_next : ∀ ω, s_next ω =
      a_next ω • (g_next ω - μ_next ω) + (1 - a_next ω) • (Δ_next ω - μΔ_next ω) +
        (1 - a_next ω) • T_prev_s ω)
    (hw_nonneg : ∀ ω, 0 ≤ w_prev ω)
    (hw_indep : ∀ ω ξ, w_prev (Function.update ω t ξ) = w_prev ω)
    (ha_indep : ∀ ω ξ, a_next (Function.update ω t ξ) = a_next ω)
    (hT_indep : ∀ ω ξ, T_prev_s (Function.update ω t ξ) = T_prev_s ω)
    (hμ_next : ∀ ω, μ_next ω = ∫ ξ, g_next (Function.update ω t ξ) ∂ν)
    (hμΔ_next : ∀ ω, μΔ_next ω = ∫ ξ, Δ_next (Function.update ω t ξ) ∂ν)
    (hg_slice : ∀ ω, Integrable (fun ξ ↦ g_next (Function.update ω t ξ)) ν)
    (hΔ_slice : ∀ ω, Integrable (fun ξ ↦ Δ_next (Function.update ω t ξ)) ν)
    (hT : ∀ ω, ‖T_prev_s ω‖ ≤ ‖s_prev ω‖)
    (hΔ : ∀ ω, ‖Δ_next ω‖ ≤ L_s * η_prev ω * ‖s_prev ω + μ_prev ω‖)
    (hW_int : Integrable (fun ω ↦
      Real.sqrt (w_prev ω) • (a_next ω • g_next ω + (1 - a_next ω) • Δ_next ω))
      (Measure.pi fun _ : Fin (T + 1) ↦ ν))
    (hW_sq : Integrable (fun ω ↦
      w_prev ω * ‖a_next ω • g_next ω + (1 - a_next ω) • Δ_next ω‖ ^ 2)
      (Measure.pi fun _ : Fin (T + 1) ↦ ν))
    (hV_int : Integrable (fun ω ↦ Real.sqrt (w_prev ω) • ((1 - a_next ω) • T_prev_s ω))
      (Measure.pi fun _ : Fin (T + 1) ↦ ν))
    (hV_sq : Integrable (fun ω ↦ w_prev ω * ‖(1 - a_next ω) • T_prev_s ω‖ ^ 2)
      (Measure.pi fun _ : Fin (T + 1) ↦ ν))
    (hint_rhs : Integrable (fun ω ↦ w_prev ω *
      (2 * (a_next ω) ^ 2 * ‖g_next ω‖ ^ 2 +
        (1 - a_next ω) ^ 2 * (1 + 4 * L_s ^ 2 * (η_prev ω) ^ 2) * ‖s_prev ω‖ ^ 2 +
        4 * (1 - a_next ω) ^ 2 * L_s ^ 2 * (η_prev ω) ^ 2 * ‖μ_prev ω‖ ^ 2))
      (Measure.pi fun _ : Fin (T + 1) ↦ ν)) :
    ∫ ω, w_prev ω * ‖s_next ω‖ ^ 2 ∂(Measure.pi fun _ : Fin (T + 1) ↦ ν) ≤
      ∫ ω, w_prev ω * (2 * (a_next ω) ^ 2 * ‖g_next ω‖ ^ 2 +
        (1 - a_next ω) ^ 2 * (1 + 4 * L_s ^ 2 * (η_prev ω) ^ 2) * ‖s_prev ω‖ ^ 2 +
        4 * (1 - a_next ω) ^ 2 * L_s ^ 2 * (η_prev ω) ^ 2 * ‖μ_prev ω‖ ^ 2)
        ∂(Measure.pi fun _ : Fin (T + 1) ↦ ν) := by
  set μ : Measure (Fin (T + 1) → Ξ) := Measure.pi fun _ : Fin (T + 1) ↦ ν
  set r : (Fin (T + 1) → Ξ) → ℝ := fun ω ↦ Real.sqrt (w_prev ω)
  have hr_norm_sq : ∀ (ω) (v : F), ‖r ω • v‖ ^ 2 = w_prev ω * ‖v‖ ^ 2 := fun ω v ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw_nonneg ω)]
  set Z : (Fin (T + 1) → Ξ) → F := fun ω ↦ r ω • (a_next ω • g_next ω + (1 - a_next ω) • Δ_next ω)
  set μZ : (Fin (T + 1) → Ξ) → F := fun ω ↦
    r ω • (a_next ω • μ_next ω + (1 - a_next ω) • μΔ_next ω)
  have hμZ_eq : ∀ ω, μZ ω = ∫ ξ, Z (Function.update ω t ξ) ∂ν := fun ω ↦ by
    have hcongr : ∀ ξ, Z (Function.update ω t ξ) =
        (r ω * a_next ω) • g_next (Function.update ω t ξ) +
          (r ω * (1 - a_next ω)) • Δ_next (Function.update ω t ξ) := fun ξ ↦ by
      dsimp only [Z, r]; rw [hw_indep ω ξ, ha_indep ω ξ, smul_add, smul_smul, smul_smul]
    calc
      μZ ω = (r ω * a_next ω) • (∫ ξ, g_next (Function.update ω t ξ) ∂ν) +
              (r ω * (1 - a_next ω)) • ∫ ξ, Δ_next (Function.update ω t ξ) ∂ν := by
            dsimp only [μZ]; rw [hμ_next ω, hμΔ_next ω, smul_add, smul_smul, smul_smul]
      _ = ∫ ξ, ((r ω * a_next ω) • g_next (Function.update ω t ξ)) ∂ν +
            ∫ ξ, ((r ω * (1 - a_next ω)) • Δ_next (Function.update ω t ξ)) ∂ν := by
            rw [integral_smul, integral_smul]
      _ = ∫ ξ, ((r ω * a_next ω) • g_next (Function.update ω t ξ) +
            (r ω * (1 - a_next ω)) • Δ_next (Function.update ω t ξ)) ∂ν :=
            (integral_add ((hg_slice ω).smul _) ((hΔ_slice ω).smul _)).symm
      _ = ∫ ξ, Z (Function.update ω t ξ) ∂ν :=
            integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ (hcongr ξ).symm)
  have hZ_sq : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ := by simpa only [Z, hr_norm_sq] using hW_sq
  have hsub_sq := integrable_norm_sub_mean_sq_of_indep_coord t hμZ_eq hW_int hZ_sq
  have hvar := integral_norm_sub_mean_sq_le_of_indep_coord t hμZ_eq hW_int hZ_sq
  have hZ_sub_int : Integrable (fun ω ↦ Z ω - μZ ω) μ := by
    set μ' : Measure (Fin T → Ξ) := Measure.pi fun _ : Fin T ↦ ν
    set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ Ξ) t).symm
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) ↦ ν) t).symm
    have hmean_int : Integrable μZ μ := by
      rw [← hmp.integrable_comp_emb e.measurableEmbedding]
      have hcomp : Integrable (fun p : Ξ × (Fin T → Ξ) ↦ ∫ ξ', Z (e (ξ', p.2)) ∂ν) (ν.prod μ') :=
        ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hW_int).integral_prod_right.comp_snd ν
      refine hcomp.congr (Filter.Eventually.of_forall fun ⟨ξ, ω'⟩ ↦ ?_)
      change ∫ ξ', Z (e (ξ', ω')) ∂ν = μZ (e (ξ, ω'))
      rw [hμZ_eq (e (ξ, ω'))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ' ↦ ?_)
      change Z (Fin.insertNth (α := fun _ ↦ Ξ) t ξ' ω') =
        Z (Function.update (Fin.insertNth (α := fun _ ↦ Ξ) t ξ ω') t ξ')
      rw [update_insertNth_self]
    exact hW_int.sub hmean_int
  set V' : (Fin (T + 1) → Ξ) → F := fun ω ↦ Real.sqrt (w_prev ω) • ((1 - a_next ω) • T_prev_s ω)
  have hV'_sq : Integrable (fun ω ↦ ‖V' ω‖ ^ 2) μ := by
    have hv_eq : ∀ ω, ‖V' ω‖ ^ 2 = w_prev ω * ‖(1 - a_next ω) • T_prev_s ω‖ ^ 2 := fun ω ↦ by
      dsimp only [V']; exact hr_norm_sq ω _
    simpa only [hv_eq] using hV_sq
  have hV'_indep : ∀ ω ξ, V' (Function.update ω t ξ) = V' ω := fun ω ξ ↦ by
    dsimp only [V']; rw [hw_indep ω ξ, ha_indep ω ξ, hT_indep ω ξ]
  have hsub_zero : ∀ ω, ∫ ξ, (Z (Function.update ω t ξ) - μZ (Function.update ω t ξ)) ∂ν = 0 :=
    fun ω ↦ by
      have hμZ_const : ∀ ξ, μZ (Function.update ω t ξ) = μZ ω := fun ξ ↦ by
        rw [hμZ_eq (Function.update ω t ξ), hμZ_eq ω]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ' ↦ ?_)
        change Z (Function.update (Function.update ω t ξ) t ξ') = Z (Function.update ω t ξ')
        rw [Function.update_idem]
      have hslice_prod : Integrable (fun ξ ↦ Z (Function.update ω t ξ)) ν := by
        have hcongr : ∀ ξ, Z (Function.update ω t ξ) =
            (r ω * a_next ω) • g_next (Function.update ω t ξ) +
              (r ω * (1 - a_next ω)) • Δ_next (Function.update ω t ξ) := fun ξ ↦ by
          dsimp only [Z, r]; rw [hw_indep ω ξ, ha_indep ω ξ, smul_add, smul_smul, smul_smul]
        refine (((hg_slice ω).smul _).add ((hΔ_slice ω).smul _)).congr
          (Filter.Eventually.of_forall fun ξ ↦ (hcongr ξ).symm)
      calc
        ∫ ξ, (Z (Function.update ω t ξ) - μZ (Function.update ω t ξ)) ∂ν
            = ∫ ξ, (Z (Function.update ω t ξ) - μZ ω) ∂ν :=
              integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
                dsimp only; rw [hμZ_const ξ])
        _ = (∫ ξ, Z (Function.update ω t ξ) ∂ν) - ∫ _ξ, μZ ω ∂ν :=
              integral_sub hslice_prod (integrable_const _)
        _ = 0 := by rw [← hμZ_eq ω, integral_const, probReal_univ, one_smul, sub_self]
  have hint_inner_V' : Integrable (fun ω ↦ ⟪Z ω - μZ ω, V' ω⟫_ℝ) μ := by
    have hprod : Integrable (fun ω ↦ ‖Z ω - μZ ω‖ * ‖V' ω‖) μ :=
      ((memLp_two_iff_integrable_sq_norm hZ_sub_int.aestronglyMeasurable).mpr
        hsub_sq).norm.integrable_mul
        ((memLp_two_iff_integrable_sq_norm hV_int.aestronglyMeasurable).mpr hV'_sq).norm
    refine hprod.mono' (AEStronglyMeasurable.inner hZ_sub_int.aestronglyMeasurable
      hV_int.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
    simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm (Z ω - μZ ω) (V' ω)
  have horth' := integral_inner_zero_of_indep_coord t hV'_indep hsub_zero hZ_sub_int hint_inner_V'
  have hs_eq : ∀ ω, r ω • s_next ω = (Z ω - μZ ω) + V' ω := fun ω ↦ by
    dsimp only [Z, μZ, V']; rw [hs_next ω]; simp only [smul_add, smul_sub, smul_smul]; abel
  have hsplit : ∫ ω, w_prev ω * ‖s_next ω‖ ^ 2 ∂μ =
      (∫ ω, ‖Z ω - μZ ω‖ ^ 2 ∂μ) + ∫ ω, ‖V' ω‖ ^ 2 ∂μ := by
    have hexp : ∀ ω, w_prev ω * ‖s_next ω‖ ^ 2 =
        (‖Z ω - μZ ω‖ ^ 2 + ‖V' ω‖ ^ 2) + 2 * ⟪Z ω - μZ ω, V' ω⟫_ℝ := fun ω ↦ by
      rw [← hr_norm_sq ω, hs_eq ω, norm_add_sq_real]; ring
    calc
      ∫ ω, w_prev ω * ‖s_next ω‖ ^ 2 ∂μ
          = ∫ ω, ((‖Z ω - μZ ω‖ ^ 2 + ‖V' ω‖ ^ 2) + 2 * ⟪Z ω - μZ ω, V' ω⟫_ℝ) ∂μ :=
            integral_congr_ae (Filter.Eventually.of_forall hexp)
      _ = (∫ ω, ‖Z ω - μZ ω‖ ^ 2 + ‖V' ω‖ ^ 2 ∂μ) + ∫ ω, 2 * ⟪Z ω - μZ ω, V' ω⟫_ℝ ∂μ :=
            integral_add (hsub_sq.add hV'_sq) (hint_inner_V'.const_mul 2)
      _ = (∫ ω, ‖Z ω - μZ ω‖ ^ 2 ∂μ) + ∫ ω, ‖V' ω‖ ^ 2 ∂μ := by
            rw [integral_add hsub_sq hV'_sq, integral_const_mul, horth', mul_zero, add_zero]
  have hvar_step :
      ∫ ω, w_prev ω * ‖s_next ω‖ ^ 2 ∂μ ≤ ∫ ω, (‖Z ω‖ ^ 2 + ‖V' ω‖ ^ 2) ∂μ := by
    rw [hsplit, integral_add hZ_sq hV'_sq]
    linarith [hvar]
  refine hvar_step.trans (integral_mono (hZ_sq.add hV'_sq) hint_rhs fun ω ↦ ?_)
  have hW_le : ‖a_next ω • g_next ω + (1 - a_next ω) • Δ_next ω‖ ^ 2 ≤
      2 * (a_next ω) ^ 2 * ‖g_next ω‖ ^ 2 + 2 * (1 - a_next ω) ^ 2 * ‖Δ_next ω‖ ^ 2 := by
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc] using
      norm_add_sq_le_two_mul_add_two_mul (a_next ω • g_next ω) ((1 - a_next ω) • Δ_next ω)
  have hΔ_sq : ‖Δ_next ω‖ ^ 2 ≤
      L_s ^ 2 * (η_prev ω) ^ 2 * (2 * ‖s_prev ω‖ ^ 2 + 2 * ‖μ_prev ω‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hΔ ω) 2
    have h2 := norm_add_sq_le_two_mul_add_two_mul (s_prev ω) (μ_prev ω)
    calc
      ‖Δ_next ω‖ ^ 2 ≤ L_s ^ 2 * (η_prev ω) ^ 2 * ‖s_prev ω + μ_prev ω‖ ^ 2 := by
        linarith [show (L_s * η_prev ω * ‖s_prev ω + μ_prev ω‖) ^ 2 =
          L_s ^ 2 * (η_prev ω) ^ 2 * ‖s_prev ω + μ_prev ω‖ ^ 2 by ring]
      _ ≤ L_s ^ 2 * (η_prev ω) ^ 2 * (2 * ‖s_prev ω‖ ^ 2 + 2 * ‖μ_prev ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg L_s) (sq_nonneg (η_prev ω)))
  have hV_le : ‖(1 - a_next ω) • T_prev_s ω‖ ^ 2 ≤ (1 - a_next ω) ^ 2 * ‖s_prev ω‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hT ω) 2) (sq_nonneg _)
  rw [hr_norm_sq ω _, hr_norm_sq ω _, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1 - a_next ω)]) (hw_nonneg ω)

end VarianceRecurrence

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- Uniform fair-coin probability measure on `Bool`: `1 / 2` weight on `true` and `1 / 2` on
`false`. -/
@[expose] def bernoulliHalf : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `bernoulliHalf`. -/
theorem bernoulliHalf_def :
    bernoulliHalf = (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false :=
  rfl

/-- `bernoulliHalf` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBernoulliHalf : IsProbabilityMeasure bernoulliHalf where
  measure_univ := by
    rw [bernoulliHalf_def]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ .univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- Explicit expectation formula on `Bool` under `bernoulliHalf`. -/
lemma integral_bernoulliHalf (f : Bool → ℝ) :
    ∫ b, f b ∂bernoulliHalf = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have hf_t : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hf_f : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [bernoulliHalf_def, integral_add_measure hf_t hf_f, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

/-- Concrete numerical witness for `storm_log_sum_le`: for `G = 1`, constant `g i = 1`, and
`T = 2`, the LHS equals `1/3 + 1/4 = 7/12 ≤ Real.log 4`. -/
private theorem storm_log_sum_witness :
    ∑ t ∈ Finset.range 2,
        ((1 : ℝ) ^ 2 / (1 ^ 2 + ∑ _i ∈ Finset.range (t + 2), (1 : ℝ) ^ 2)) = 7 / 12 ∧
      (7 / 12 : ℝ) ≤ Real.log ((2 + 2 : ℕ)) := by
  have hsum :
      ∑ t ∈ Finset.range 2,
          ((1 : ℝ) ^ 2 / (1 ^ 2 + ∑ _i ∈ Finset.range (t + 2), (1 : ℝ) ^ 2)) = 7 / 12 := by
    norm_num [Finset.sum_range_succ]
  have hle : (7 / 12 : ℝ) ≤ Real.log ((2 + 2 : ℕ)) := by
    have h := storm_log_sum_le (G := 1) zero_lt_one (g := fun _ ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) 2
    simpa only [hsum, Nat.cast_add, Nat.cast_ofNat] using h
  exact ⟨hsum, hle⟩

/-- Sharpness witness for `storm_log_sum_le`: without the upper bound `g i ≤ G`, the sum can
exceed `Real.log (T + 2)` (for `G = 1`, `g 0 = 0`, `g 1 = 10`, `g 2 = 1000`, `T = 2`, the sum
exceeds `1.98 > Real.log 4`). -/
theorem not_storm_log_sum_le_without_bdd :
    ∃ g : ℕ → ℝ, (∀ i, 0 ≤ g i) ∧
      Real.log ((2 + 2 : ℝ)) <
        ∑ t ∈ Finset.range 2,
          (g (t + 1)) ^ 2 / (1 ^ 2 + ∑ i ∈ Finset.range (t + 2), (g i) ^ 2) := by
  let g : ℕ → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 10 else 1000
  refine ⟨g, fun i ↦ by dsimp only [g]; split_ifs <;> norm_num, ?_⟩
  have hsum :
      ∑ t ∈ Finset.range 2,
          (g (t + 1)) ^ 2 / (1 ^ 2 + ∑ i ∈ Finset.range (t + 2), (g i) ^ 2) =
        100 / 101 + 1000000 / 1000101 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [g]
  have hlog4 : Real.log ((2 + 2 : ℝ)) < 3 / 2 := by
    rw [show (2 + 2 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  rw [hsum]
  linarith

/-- Concrete numerical witness for `storm_inv_eta_sub_le` at `G = 1, L = 1, κ = 1, w = 64,
S_prev = 0, S_curr = 1`. -/
private theorem storm_inv_eta_sub_witness :
    let η_curr := (1 : ℝ) / (64 + 1) ^ (1 / 3 : ℝ)
    let η_prev := (1 : ℝ) / (64 + 0) ^ (1 / 3 : ℝ)
    (0 < η_curr ∧ η_curr ≤ 1 / (4 * 1)) ∧
      η_curr⁻¹ - η_prev⁻¹ ≤ ((1 : ℝ) ^ 2 / (7 * 1 * 1 ^ 3)) * η_curr :=
  storm_inv_eta_sub_le (G := 1) (L := 1) (κ := 1) (w := 64) (S_prev := 0) (S_curr := 1)
    one_pos one_pos (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)

/-- Concrete nontrivial product-measure witness of `integral_inner_zero_of_indep_coord` on
`Fin 2 → Bool` equipped with `Measure.pi (fun _ ↦ bernoulliHalf)`: a Rademacher-like function
`X ω = (if ω 1 then 1 else -1) * (if ω 0 then 2 else 1)` is orthogonal in expectation to
`Y ω = (if ω 0 then 3 else -1)` along coordinate `t = 1`. -/
private theorem indep_coord_orthogonality_bool_witness :
    ∫ ω : Fin 2 → Bool,
        ⟪(if ω 1 then (1 : ℝ) else -1) * (if ω 0 then 2 else 1),
          (if ω 0 then (3 : ℝ) else -1)⟫_ℝ
          ∂(Measure.pi fun _ : Fin 2 ↦ bernoulliHalf) = 0 := by
  refine integral_inner_zero_of_indep_coord (ν := bernoulliHalf) (T := 1) (t := 1)
    (X := fun ω ↦ (if ω 1 then (1 : ℝ) else -1) * (if ω 0 then 2 else 1))
    (Y := fun ω ↦ (if ω 0 then (3 : ℝ) else -1)) ?_ ?_ Integrable.of_finite Integrable.of_finite
  · intro ω ξ
    rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  · intro ω
    rw [integral_bernoulliHalf]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    cases h0 : ω 0 <;> norm_num

end Witnesses

end PaperLib.Optimization.RiemannianRetraction
