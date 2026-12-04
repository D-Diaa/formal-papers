/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Martingale.MatrixFreedman

import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# $L^q$ and $L^3$ Matrix Martingale Moment Inequalities

Non-asymptotic $L^q$ ($q \ge 2$) and $L^3$ Rosenthal-type moment inequalities for bounded symmetric
real matrix martingale difference sequences `D : ℕ → Ω → Matrix d d ℝ`, derived from Tropp's
two-sided Matrix Freedman inequality (`measureReal_exists_le_norm_sum_ge_and_quadVar_le`) and the
layer-cake representation (`lintegral_rpow_eq_lintegral_meas_lt_mul`):

1. **Layer-cake $L^q$ moment bound** (`integral_norm_sum_rpow_le_of_matrixFreedman`):
   `∫ ω, ‖∑ j < N, D j ω‖ ^ q ∂μ ≤ 2 * (4 * v * r) ^ (q / 2) + 3 * ((8 / 3) * R * r) ^ q`
   for `q ≥ 2`, `r ≥ max q (2 * Real.log (Fintype.card d))`, `‖D k‖ ≤ R`, and
   `matrixPredictableQuadVar D ℱ μ N ≤ᵐ v • 1`.
2. **Normalized $L^q$ Rosenthal bound** (`rpow_inv_integral_norm_sum_rpow_le_of_matrixFreedman`):
   `(∫ ω, ‖∑ j < N, D j ω‖ ^ q ∂μ) ^ (1 / q) ≤ 2 * √(e * r) * √v + 4 * e * r * R`.
3. **Cubic ($L^3$) moment inequality** (`integral_norm_sum_cube_le_of_matrixFreedman`):
   `∫ ω, ‖∑ j < N, D j ω‖ ^ 3 ∂μ ≤ 16 * (v * r) ^ (3 / 2) + (512 / 9) * (R * r) ^ 3`.
4. **Non-vacuity witness** (`exists_nontrivial_matrix_martingale_moments`):
   fair-coin `Bool` witness with $2 \times 2$ Pauli increments exhibiting `0 < v`, `0 < R`, and
   strictly positive cubic moment.

## Main declarations

* `MeasureTheory.integral_norm_sum_rpow_le_of_matrixFreedman`
* `MeasureTheory.rpow_inv_integral_norm_sum_rpow_le_of_matrixFreedman`
* `MeasureTheory.integral_norm_sum_cube_le_of_matrixFreedman`
* `MeasureTheory.exists_nontrivial_matrix_martingale_moments`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator MeasureTheory ProbabilityTheory
  Topology

namespace MeasureTheory

/-! ### Internal Layer-Cake and Exponential-Tail Helpers -/

private lemma stronglyMeasurable_sum_range_local {Ω d : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {D : ℕ → Ω → Matrix d d ℝ}
    (hD : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k)) (n : ℕ) :
    StronglyMeasurable[ℱ n] (fun ω ↦ ∑ j ∈ Finset.range n, D j ω) := by
  rw [show (fun ω ↦ ∑ j ∈ Finset.range n, D j ω) = ∑ j ∈ Finset.range n, D j by
    ext ω; simp only [Finset.sum_apply]]
  exact Finset.stronglyMeasurable_sum _ fun j hj ↦
    (hD j).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))

private lemma integrable_norm_sum_rpow {Ω d : Type*} [Fintype d] [DecidableEq d]
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {D : ℕ → Ω → Matrix d d ℝ}
    (hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    {R : ℝ} (hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R) (N : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun ω ↦ ‖∑ j ∈ Finset.range N, D j ω‖ ^ q) μ := by
  have hS_meas := (stronglyMeasurable_sum_range_local hD_meas N).mono (ℱ.le N)
  have hS_rpow :=
    ((Real.continuous_rpow_const hq).comp continuous_norm).comp_stronglyMeasurable hS_meas
  refine Integrable.of_bound hS_rpow.aestronglyMeasurable ((N * R) ^ q) ?_
  filter_upwards [ae_all_iff.mpr hD_bdd] with ω hDb
  have hsum : ‖∑ j ∈ Finset.range N, D j ω‖ ≤ N * R :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ ↦ hDb j).trans_eq <| by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
  exact Real.rpow_le_rpow (norm_nonneg _) hsum hq

private lemma rpow_sub_one_mul_exp_neg_le {p u : ℝ} (hp : 1 ≤ p) (hu : 0 ≤ u) :
    u ^ p * Real.exp (-u) ≤ (2 * p / Real.exp 1) ^ p * Real.exp (-(1 / 2 : ℝ) * u) := by
  have hp0 : 0 < p := by linarith
  have hlin : u / (2 * p) ≤ Real.exp (u / (2 * p) - 1) := by
    linarith [Real.add_one_le_exp (u / (2 * p) - 1)]
  have hrpow := Real.rpow_le_rpow (by positivity) hlin hp0.le
  rw [← Real.exp_mul, Real.div_rpow hu (by positivity),
    show (u / (2 * p) - 1) * p = u / 2 - p by field_simp, Real.exp_sub,
    div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) p)] at hrpow
  have hu_le : u ^ p ≤ (2 * p / Real.exp 1) ^ p * Real.exp (u / 2) := by
    rw [Real.div_rpow (by positivity) (Real.exp_pos 1).le, Real.exp_one_rpow]
    linarith [hrpow, show Real.exp (u / 2) / Real.exp p * (2 * p) ^ p =
      (2 * p) ^ p / Real.exp p * Real.exp (u / 2) by ring]
  calc u ^ p * Real.exp (-u)
      ≤ ((2 * p / Real.exp 1) ^ p * Real.exp (u / 2)) * Real.exp (-u) := by gcongr
    _ = (2 * p / Real.exp 1) ^ p * Real.exp (-(1 / 2 : ℝ) * u) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma two_mul_exp_neg_half_le_one {r : ℝ} (hr : 2 ≤ r) : 2 * Real.exp (-(r / 2)) ≤ 1 := by
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (r / 2)]

private lemma lintegral_Ioc_min_one_rpow_le {t q : ℝ} (ht : 0 < t) (hq : 2 ≤ q) (φ : ℝ → ℝ) :
    ∫⁻ s in Ioc 0 t, ENNReal.ofReal (min 1 (φ s)) * ENNReal.ofReal (s ^ (q - 1)) ≤
      ENNReal.ofReal (t ^ q / q) := by
  have hbound : ∫⁻ s in Ioc 0 t, ENNReal.ofReal (min 1 (φ s)) * ENNReal.ofReal (s ^ (q - 1)) ≤
      ∫⁻ s in Ioc 0 t, ENNReal.ofReal (s ^ (q - 1)) := by
    refine setLIntegral_mono' measurableSet_Ioc fun s _ ↦ ?_
    calc ENNReal.ofReal (min 1 (φ s)) * ENNReal.ofReal (s ^ (q - 1))
        ≤ ENNReal.ofReal 1 * ENNReal.ofReal (s ^ (q - 1)) := by gcongr; exact min_le_left _ _
      _ = ENNReal.ofReal (s ^ (q - 1)) := by rw [ENNReal.ofReal_one, one_mul]
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (q - 1)) (Ioc 0 t) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - 1)).1
  have heval : ∫ s in Ioc 0 t, s ^ (q - 1) = t ^ q / q := by
    rw [← intervalIntegral.integral_of_le ht.le, integral_rpow (Or.inl (by linarith))]
    simp only [sub_add_cancel, Real.zero_rpow (by linarith : q ≠ 0), sub_zero]
  refine hbound.trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact Real.rpow_nonneg hs.1.le _), heval]

private lemma lintegral_tail_split_combine {q A B : ℝ} (hq0 : 0 < q) (hB : 0 ≤ B)
    {g : ℝ → ℝ≥0∞} {t : ℝ} (ht : 0 < t)
    (h1 : ∫⁻ s in Ioc 0 t, g s ≤ ENNReal.ofReal (t ^ q / q))
    (h2 : ∫⁻ s in Ioi t, g s ≤ ENNReal.ofReal B) (hbound : t ^ q + q * B ≤ A) :
    ENNReal.ofReal q * ∫⁻ s in Ioi (0 : ℝ), g s ≤ ENNReal.ofReal A := by
  have hunion : ∫⁻ s in Ioi (0 : ℝ), g s ≤ ENNReal.ofReal (t ^ q / q + B) := by
    rw [← Ioc_union_Ioi_eq_Ioi ht.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    exact (add_le_add h1 h2).trans_eq (ENNReal.ofReal_add (by positivity) hB).symm
  calc ENNReal.ofReal q * ∫⁻ s in Ioi (0 : ℝ), g s
      ≤ ENNReal.ofReal q * ENNReal.ofReal (t ^ q / q + B) := by gcongr
    _ = ENNReal.ofReal (q * (t ^ q / q + B)) := (ENNReal.ofReal_mul hq0.le).symm
    _ ≤ ENNReal.ofReal A := ENNReal.ofReal_le_ofReal <| by
          have hq_ne : q ≠ 0 := hq0.ne'; calc q * (t ^ q / q + B) = t ^ q + q * B := by field_simp
            _ ≤ A := hbound

private lemma freedman_tail_split_le {d_card : ℝ} (hd : 1 ≤ d_card) {v R s r : ℝ}
    (hv : 0 < v) (hR : 0 < R) (hs : 0 ≤ s) (hr_d : 2 * Real.log d_card ≤ r) :
    min 1 (2 * d_card * Real.exp (-(s ^ 2 / 2) / (v + R * s / 3))) ≤
      min 1 (2 * Real.exp (r / 2 - s ^ 2 / (4 * v))) +
        min 1 (2 * Real.exp (r / 2 - 3 * s / (4 * R))) := by
  have h2d : 2 * d_card ≤ 2 * Real.exp (r / 2) := by
    have hd_le : d_card ≤ Real.exp (r / 2) := by
      calc d_card = Real.exp (Real.log d_card) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (r / 2) := Real.exp_le_exp.mpr (by linarith)
    linarith
  by_cases hcase : R * s / 3 ≤ v
  · have hexp : -(s ^ 2 / 2) / (v + R * s / 3) ≤ -(s ^ 2 / (4 * v)) := by
      rw [neg_div, neg_le_neg_iff]
      calc s ^ 2 / (4 * v) = (s ^ 2 / 2) / (2 * v) := by ring
        _ ≤ (s ^ 2 / 2) / (v + R * s / 3) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hbound : 2 * d_card * Real.exp (-(s ^ 2 / 2) / (v + R * s / 3)) ≤
        2 * Real.exp (r / 2 - s ^ 2 / (4 * v)) := by
      calc 2 * d_card * Real.exp (-(s ^ 2 / 2) / (v + R * s / 3))
          ≤ (2 * Real.exp (r / 2)) * Real.exp (-(s ^ 2 / (4 * v))) := by gcongr
        _ = 2 * Real.exp (r / 2 - s ^ 2 / (4 * v)) := by
            rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
    linarith [le_min (min_le_left 1 (2 * d_card * Real.exp (-(s ^ 2 / 2) / (v + R * s / 3))))
      ((min_le_right _ _).trans hbound),
      show 0 ≤ min 1 (2 * Real.exp (r / 2 - 3 * s / (4 * R))) from
        le_min zero_le_one (by positivity)]
  · push Not at hcase
    have hs_pos : 0 < s := by
      by_contra hs0; rw [le_antisymm (not_lt.mp hs0) hs, mul_zero, zero_div] at hcase; linarith
    have hexp : -(s ^ 2 / 2) / (v + R * s / 3) ≤ -(3 * s / (4 * R)) := by
      rw [neg_div, neg_le_neg_iff]
      calc 3 * s / (4 * R) = (s ^ 2 / 2) / (2 * (R * s / 3)) := by field_simp; norm_num
        _ ≤ (s ^ 2 / 2) / (v + R * s / 3) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hbound : 2 * d_card * Real.exp (-(s ^ 2 / 2) / (v + R * s / 3)) ≤
        2 * Real.exp (r / 2 - 3 * s / (4 * R)) := by
      calc 2 * d_card * Real.exp (-(s ^ 2 / 2) / (v + R * s / 3))
          ≤ (2 * Real.exp (r / 2)) * Real.exp (-(3 * s / (4 * R))) := by gcongr
        _ = 2 * Real.exp (r / 2 - 3 * s / (4 * R)) := by
            rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
    linarith [le_min (min_le_left 1 (2 * d_card * Real.exp (-(s ^ 2 / 2) / (v + R * s / 3))))
      ((min_le_right _ _).trans hbound),
      show 0 ≤ min 1 (2 * Real.exp (r / 2 - s ^ 2 / (4 * v))) from
        le_min zero_le_one (by positivity)]

private lemma lintegral_gaussian_tail_split {v q r : ℝ} (hv : 0 < v) (hq : 2 ≤ q) (hr : q ≤ r) :
    ENNReal.ofReal q * ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (min 1 (2 * Real.exp (r / 2 - s ^ 2 / (4 * v)))) *
          ENNReal.ofReal (s ^ (q - 1)) ≤
      ENNReal.ofReal (2 * (4 * v * r) ^ (q / 2)) := by
  have hr0 : 0 < r := by linarith
  let a : ℝ := Real.sqrt (4 * v * r)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = 4 * v * r := Real.sq_sqrt (by positivity)
  have hderiv : ∀ x ∈ Ici a, HasDerivAt
      (fun t : ℝ ↦ -(4 * v) * Real.exp (-(1 / (8 * v)) * t ^ 2))
      (x * Real.exp (-(1 / (8 * v)) * x ^ 2)) x := fun x _ ↦
    (((Real.hasDerivAt_exp _).comp x ((hasDerivAt_pow 2 x).const_mul (-(1 / (8 * v))))).const_mul
      (-(4 * v))).congr_deriv (by field_simp; ring)
  have htend : Tendsto (fun t : ℝ ↦ -(4 * v) * Real.exp (-(1 / (8 * v)) * t ^ 2))
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -(4 * v) * 0 by ring]
    exact tendsto_const_nhds.mul <| Real.tendsto_exp_atBot.comp <|
      tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr (by positivity))
        (tendsto_pow_atTop two_ne_zero)
  have hnn : ∀ t ∈ Ioi a, 0 ≤ t * Real.exp (-(1 / (8 * v)) * t ^ 2) := fun t ht ↦
    mul_nonneg (ha.trans (mem_Ioi.mp ht)).le (Real.exp_nonneg _)
  have hint_sub := integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend
  have heval_sub : ∫ s in Ioi a, s * Real.exp (-(1 / (8 * v)) * s ^ 2) =
      4 * v * Real.exp (-(r / 2)) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend, ha2,
      show -(1 / (8 * v)) * (4 * v * r) = -(r / 2) by field_simp; ring]
    ring
  have hpart2 : ∫⁻ s in Ioi a, ENNReal.ofReal (min 1 (2 * Real.exp (r / 2 - s ^ 2 / (4 * v)))) *
        ENNReal.ofReal (s ^ (q - 1)) ≤
      ENNReal.ofReal (2 * (4 * v * r) ^ (q / 2 - 1) * (4 * v * Real.exp (-(r / 2)))) := by
    have hpt : ∀ s ∈ Ioi a, min 1 (2 * Real.exp (r / 2 - s ^ 2 / (4 * v))) * s ^ (q - 1) ≤
        (2 * (4 * v * r) ^ (q / 2 - 1)) * (s * Real.exp (-(1 / (8 * v)) * s ^ 2)) := by
      intro s hs; have hs0 : 0 < s := ha.trans (mem_Ioi.mp hs)
      have ha_lt_s : 4 * v * r < s ^ 2 :=
        ha2 ▸ pow_lt_pow_left₀ (mem_Ioi.mp hs) ha.le two_ne_zero
      have hfrac : (s ^ 2 / (4 * v * r) - 1) * (q / 2 - 1) ≤ s ^ 2 / (8 * v) - r / 2 := by
        have hq2r : (q / 2 - 1) / r ≤ 1 / 2 := by rw [div_le_iff₀ hr0]; linarith
        have hdiff_nn : 0 ≤ s ^ 2 / (4 * v) - r := by
          rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
        calc (s ^ 2 / (4 * v * r) - 1) * (q / 2 - 1)
            = (s ^ 2 / (4 * v) - r) * ((q / 2 - 1) / r) := by field_simp
          _ ≤ (s ^ 2 / (4 * v) - r) * (1 / 2) := by gcongr
          _ = s ^ 2 / (8 * v) - r / 2 := by ring
      have hadd : s ^ 2 / (4 * v * r) ≤ Real.exp (s ^ 2 / (4 * v * r) - 1) := by
        linarith [Real.add_one_le_exp (s ^ 2 / (4 * v * r) - 1)]
      have hrpow : (s ^ 2 / (4 * v * r)) ^ (q / 2 - 1) ≤ Real.exp (s ^ 2 / (8 * v) - r / 2) :=
        (Real.rpow_le_rpow (by positivity) hadd (by linarith)).trans <| by
          rw [← Real.exp_mul]; exact Real.exp_le_exp.mpr hfrac
      have hmul_s :
          (4 * v * r) ^ (q / 2 - 1) * (s ^ 2 / (4 * v * r)) ^ (q / 2 - 1) = s ^ (q - 2) := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          show 4 * v * r * (s ^ 2 / (4 * v * r)) = s ^ 2 by field_simp,
          ← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le]; congr 1; push_cast; ring
      have hsplit_s : s * s ^ (q - 2) = s ^ (q - 1) := by
        rw [← Real.rpow_one_add' hs0.le (by linarith : 1 + (q - 2) ≠ 0)]; congr 1; ring
      calc min 1 (2 * Real.exp (r / 2 - s ^ 2 / (4 * v))) * s ^ (q - 1)
          ≤ (2 * Real.exp (r / 2 - s ^ 2 / (4 * v))) * (s * s ^ (q - 2)) := by
              rw [hsplit_s]
              exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hs0.le _)
        _ = 2 * s * ((4 * v * r) ^ (q / 2 - 1) * (s ^ 2 / (4 * v * r)) ^ (q / 2 - 1)) *
              Real.exp (r / 2 - s ^ 2 / (4 * v)) := by rw [hmul_s]; ring
        _ ≤ 2 * s * ((4 * v * r) ^ (q / 2 - 1) * Real.exp (s ^ 2 / (8 * v) - r / 2)) *
              Real.exp (r / 2 - s ^ 2 / (4 * v)) := by gcongr
        _ = 2 * (4 * v * r) ^ (q / 2 - 1) * (s * (Real.exp (s ^ 2 / (8 * v) - r / 2) *
              Real.exp (r / 2 - s ^ 2 / (4 * v)))) := by ring
        _ = 2 * (4 * v * r) ^ (q / 2 - 1) * (s * Real.exp (-(1 / (8 * v)) * s ^ 2)) := by
              rw [← Real.exp_add]; congr 3; ring
    have hmono : ∫⁻ s in Ioi a, ENNReal.ofReal (min 1 (2 * Real.exp (r / 2 - s ^ 2 / (4 * v)))) *
          ENNReal.ofReal (s ^ (q - 1)) ≤
        ∫⁻ s in Ioi a, ENNReal.ofReal ((2 * (4 * v * r) ^ (q / 2 - 1)) *
          (s * Real.exp (-(1 / (8 * v)) * s ^ 2))) :=
      setLIntegral_mono' measurableSet_Ioi fun s hs ↦ by
        rw [← ENNReal.ofReal_mul (le_min zero_le_one (by positivity))]
        exact ENNReal.ofReal_le_ofReal (hpt s hs)
    refine hmono.trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_sub.const_mul _) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg (by positivity) (hnn s hs)), integral_const_mul, heval_sub]
  have ha_pow : a ^ q = (4 * v * r) ^ (q / 2) := by
    dsimp only [a]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
  have hmul_pow : (4 * v * r) * (4 * v * r) ^ (q / 2 - 1) = (4 * v * r) ^ (q / 2) := by
    rw [← Real.rpow_one_add' (by positivity) (by linarith : 1 + (q / 2 - 1) ≠ 0)]; congr 1; ring
  have hexp_half := two_mul_exp_neg_half_le_one (hq.trans hr)
  refine lintegral_tail_split_combine (by linarith) (by positivity) ha
    (lintegral_Ioc_min_one_rpow_le ha hq _) hpart2 ?_
  calc a ^ q + q * (2 * (4 * v * r) ^ (q / 2 - 1) * (4 * v * Real.exp (-(r / 2))))
      = (4 * v * r) ^ (q / 2) + (2 * Real.exp (-(r / 2))) *
          (q * (4 * v) * (4 * v * r) ^ (q / 2 - 1)) := by rw [ha_pow]; ring
    _ ≤ (4 * v * r) ^ (q / 2) + 1 * (r * (4 * v) * (4 * v * r) ^ (q / 2 - 1)) := by gcongr
    _ = 2 * (4 * v * r) ^ (q / 2) := by rw [one_mul, ← hmul_pow]; ring

private lemma lintegral_bernstein_tail_split {R q r : ℝ} (hR : 0 < R) (hq : 2 ≤ q) (hr : q ≤ r) :
    ENNReal.ofReal q * ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (min 1 (2 * Real.exp (r / 2 - 3 * s / (4 * R)))) *
          ENNReal.ofReal (s ^ (q - 1)) ≤
      ENNReal.ofReal (3 * ((8 / 3 : ℝ) * R * r) ^ q) := by
  have hr0 : 0 < r := by linarith
  let b : ℝ := (8 / 3 : ℝ) * R * r; let c : ℝ := 3 / (8 * R)
  have hb : 0 < b := by positivity
  have hc : 0 < c := by positivity
  have hcb : c * b = r := by dsimp only [c, b]; field_simp
  have hc_inv : c⁻¹ = (8 / 3 : ℝ) * R := by dsimp only [c]; field_simp
  have hq_exp : (2 * (q - 1) / Real.exp 1) ^ (q - 1) ≤ q ^ (q - 1) := by
    refine Real.rpow_le_rpow (div_nonneg (by linarith) (Real.exp_pos 1).le) ?_ (by linarith)
    rw [div_le_iff₀ (Real.exp_pos 1)]
    linarith [mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le (by positivity : 0 ≤ q)]
  have hint_exp := integrableOn_exp_mul_Ioi (a := -(c / 2)) (by linarith) b
  have heval_exp : ∫ s in Ioi b, Real.exp (-(c / 2) * s) =
      2 * ((8 / 3 : ℝ) * R) * Real.exp (-(r / 2)) := by
    rw [integral_exp_mul_Ioi (by linarith) b, show -(c / 2) * b = -(r / 2) by rw [← hcb]; ring,
      neg_div_neg_eq, div_div_eq_mul_div, mul_comm (Real.exp (-(r / 2))) 2, div_eq_mul_inv, hc_inv]
    ring
  let K : ℝ := 2 * Real.exp (-(r / 2)) * ((8 / 3 : ℝ) * R) ^ (q - 1) * q ^ (q - 1)
  have hpart2 : ∫⁻ s in Ioi b, ENNReal.ofReal (min 1 (2 * Real.exp (r / 2 - 3 * s / (4 * R)))) *
        ENNReal.ofReal (s ^ (q - 1)) ≤
      ENNReal.ofReal (K * (2 * ((8 / 3 : ℝ) * R) * Real.exp (-(r / 2)))) := by
    have hmono : ∫⁻ s in Ioi b, ENNReal.ofReal (min 1 (2 * Real.exp (r / 2 - 3 * s / (4 * R)))) *
          ENNReal.ofReal (s ^ (q - 1)) ≤
        ∫⁻ s in Ioi b, ENNReal.ofReal (K * Real.exp (-(c / 2) * s)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
      have hs0 : 0 < s := hb.trans (mem_Ioi.mp hs)
      rw [← ENNReal.ofReal_mul (le_min zero_le_one (by positivity))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsb : r ≤ c * s := hcb.symm.trans_le (mul_le_mul_of_nonneg_left (mem_Ioi.mp hs).le hc.le)
      have hexp_le : r / 2 - 3 * s / (4 * R) ≤ -(r / 2) - c * s := by
        have h2c : 2 * c * s = 3 * s / (4 * R) := by dsimp only [c]; ring
        linarith
      have hmin : min 1 (2 * Real.exp (r / 2 - 3 * s / (4 * R))) ≤
          2 * Real.exp (-(r / 2)) * Real.exp (-(c * s)) :=
        (min_le_right _ _).trans <|
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two).trans_eq <| by
            rw [sub_eq_add_neg, Real.exp_add]; ring
      have hbern := (rpow_sub_one_mul_exp_neg_le (by linarith) (mul_nonneg hc.le hs0.le)).trans <|
        mul_le_mul_of_nonneg_right hq_exp (Real.exp_nonneg _)
      have hs_eq : s ^ (q - 1) = ((8 / 3 : ℝ) * R) ^ (q - 1) * (c * s) ^ (q - 1) := by
        rw [Real.mul_rpow hc.le hs0.le, ← mul_assoc, ← Real.mul_rpow (by positivity) hc.le,
          ← hc_inv, inv_mul_cancel₀ hc.ne', Real.one_rpow, one_mul]
      calc min 1 (2 * Real.exp (r / 2 - 3 * s / (4 * R))) * s ^ (q - 1)
          ≤ (2 * Real.exp (-(r / 2)) * Real.exp (-(c * s))) * s ^ (q - 1) :=
              mul_le_mul_of_nonneg_right hmin (Real.rpow_nonneg hs0.le _)
        _ = 2 * Real.exp (-(r / 2)) * ((8 / 3 : ℝ) * R) ^ (q - 1) *
              ((c * s) ^ (q - 1) * Real.exp (-(c * s))) := by rw [hs_eq]; ring
        _ ≤ 2 * Real.exp (-(r / 2)) * ((8 / 3 : ℝ) * R) ^ (q - 1) *
              (q ^ (q - 1) * Real.exp (-(1 / 2 : ℝ) * (c * s))) := by gcongr
        _ = K * Real.exp (-(c / 2) * s) := by
              rw [show -(1 / 2 : ℝ) * (c * s) = -(c / 2) * s by ring]; dsimp only [K]; ring
    refine hmono.trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_exp.const_mul K) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      exact mul_nonneg (by positivity) (Real.exp_nonneg _)), integral_const_mul, heval_exp]
  have hexp_half := two_mul_exp_neg_half_le_one (hq.trans hr)
  have h83_pow : ((8 / 3 : ℝ) * R) * ((8 / 3 : ℝ) * R) ^ (q - 1) = ((8 / 3 : ℝ) * R) ^ q := by
    rw [← Real.rpow_one_add' (by positivity) (by linarith : 1 + (q - 1) ≠ 0)]; congr 1; ring
  have hq_pow : q * q ^ (q - 1) = q ^ q := by
    rw [← Real.rpow_one_add' (by linarith) (by linarith : 1 + (q - 1) ≠ 0)]; congr 1; ring
  have hqr_pow : q ^ q ≤ r ^ q := Real.rpow_le_rpow (by linarith) hr (by linarith)
  have hmul_b : ((8 / 3 : ℝ) * R) ^ q * r ^ q = ((8 / 3 : ℝ) * R * r) ^ q :=
    (Real.mul_rpow (by positivity) hr0.le).symm
  refine lintegral_tail_split_combine (by linarith) (by positivity) hb
    (lintegral_Ioc_min_one_rpow_le hb hq _) hpart2 ?_
  have hnn : 0 ≤ ((8 / 3 : ℝ) * R * r) ^ q := by positivity
  calc b ^ q + q * (K * (2 * ((8 / 3 : ℝ) * R) * Real.exp (-(r / 2))))
      = b ^ q + (2 * Real.exp (-(r / 2))) * (2 * Real.exp (-(r / 2))) *
          ((((8 / 3 : ℝ) * R) * ((8 / 3 : ℝ) * R) ^ (q - 1)) * (q * q ^ (q - 1))) := by
            dsimp only [K]; ring
    _ ≤ ((8 / 3 : ℝ) * R * r) ^ q + 1 * 1 * (((8 / 3 : ℝ) * R) ^ q * r ^ q) := by
          rw [h83_pow, hq_pow]; gcongr
    _ = 2 * ((8 / 3 : ℝ) * R * r) ^ q := by rw [hmul_b]; ring
    _ ≤ 3 * ((8 / 3 : ℝ) * R * r) ^ q := by linarith

private lemma integral_norm_sum_rpow_le_of_pos
    {Ω d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {D : ℕ → Ω → Matrix d d ℝ}
    (hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_symm : ∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm)
    {R : ℝ} (hR : 0 < R) (hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R)
    (hD_mean : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0) (N : ℕ) {v : ℝ} (hv : 0 < v)
    (hW : ∀ᵐ ω ∂μ, matrixPredictableQuadVar D ℱ μ N ω ≤ v • (1 : Matrix d d ℝ))
    {q r : ℝ} (hq : 2 ≤ q) (hr_q : q ≤ r) (hr_d : 2 * Real.log (Fintype.card d : ℝ) ≤ r) :
    ∫ ω, ‖∑ j ∈ Finset.range N, D j ω‖ ^ q ∂μ ≤
      2 * (4 * v * r) ^ (q / 2) + 3 * ((8 / 3 : ℝ) * R * r) ^ q := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hS_meas := (stronglyMeasurable_sum_range_local hD_meas N).mono (ℱ.le N)
  have hint_pow := integrable_norm_sum_rpow hD_meas hD_bdd N hq0.le
  have hW_norm : ∀ᵐ ω ∂μ, ‖matrixPredictableQuadVar D ℱ μ N ω‖ ≤ v := by
    filter_upwards [hW, ae_posSemidef_matrixPredictableQuadVar hD_meas hD_symm hD_bdd N] with
      ω hWle hWpsd
    have hWs := Matrix.isHermitian_iff_isSymm.mp hWpsd.isHermitian
    rw [← hWpsd.lambdaMax_eq_norm, hWs.lambdaMax_le_iff_le_smul_one]
    exact hWle
  have htail : ∀ s : ℝ, 0 ≤ s → μ {ω | s < ‖∑ j ∈ Finset.range N, D j ω‖} ≤
      ENNReal.ofReal (min 1 (2 * (Fintype.card d : ℝ) *
        Real.exp (-(s ^ 2 / 2) / (v + R * s / 3)))) := fun s hs ↦ by
    have hfreed := measureReal_exists_le_norm_sum_ge_and_quadVar_le
      hD_meas hD_symm hR.le hD_bdd hD_mean N hs hv
    have hsub : {ω | s < ‖∑ j ∈ Finset.range N, D j ω‖} ≤ᵐ[μ]
        {ω | ∃ k ≤ N, s ≤ ‖∑ j ∈ Finset.range k, D j ω‖ ∧
          ‖matrixPredictableQuadVar D ℱ μ k ω‖ ≤ v} := by
      filter_upwards [hW_norm] with ω hWn hωs; exact ⟨N, le_rfl, hωs.le, hWn⟩
    rw [← ofReal_measureReal (μ := μ) (s := {ω | s < ‖∑ j ∈ Finset.range N, D j ω‖})]
    exact ENNReal.ofReal_le_ofReal <| le_min measureReal_le_one
      ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans hfreed)
  have hlint_eq : ENNReal.ofReal (∫ ω, ‖∑ j ∈ Finset.range N, D j ω‖ ^ q ∂μ) =
      ENNReal.ofReal q * ∫⁻ s in Ioi (0 : ℝ),
        μ {ω | s < ‖∑ j ∈ Finset.range N, D j ω‖} * ENNReal.ofReal (s ^ (q - 1)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_pow
      (ae_of_all μ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
    exact lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all μ fun _ ↦ norm_nonneg _)
      hS_meas.norm.aemeasurable hq0
  have hd_card : (1 : ℝ) ≤ (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos (α := d)
  let g₁ : ℝ → ℝ≥0∞ := fun s ↦
    ENNReal.ofReal (min 1 (2 * Real.exp (r / 2 - s ^ 2 / (4 * v)))) * ENNReal.ofReal (s ^ (q - 1))
  let g₂ : ℝ → ℝ≥0∞ := fun s ↦
    ENNReal.ofReal (min 1 (2 * Real.exp (r / 2 - 3 * s / (4 * R)))) * ENNReal.ofReal (s ^ (q - 1))
  have hg₁_meas : Measurable g₁ :=
    (ENNReal.measurable_ofReal.comp (measurable_const.min (measurable_const.mul
      (Real.measurable_exp.comp
        (measurable_const.sub ((measurable_id.pow_const 2).div_const _)))))).mul
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
  have hsplit_lint : ∫⁻ s in Ioi (0 : ℝ),
      μ {ω | s < ‖∑ j ∈ Finset.range N, D j ω‖} * ENNReal.ofReal (s ^ (q - 1)) ≤
      (∫⁻ s in Ioi (0 : ℝ), g₁ s) + ∫⁻ s in Ioi (0 : ℝ), g₂ s := by
    rw [← lintegral_add_left hg₁_meas]
    refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := mem_Ioi.mp hs
    calc μ {ω | s < ‖∑ j ∈ Finset.range N, D j ω‖} * ENNReal.ofReal (s ^ (q - 1))
        ≤ ENNReal.ofReal (min 1 (2 * (Fintype.card d : ℝ) *
            Real.exp (-(s ^ 2 / 2) / (v + R * s / 3)))) *
            ENNReal.ofReal (s ^ (q - 1)) := by gcongr; exact htail s hs0.le
      _ ≤ (ENNReal.ofReal (min 1 (2 * Real.exp (r / 2 - s ^ 2 / (4 * v)))) +
            ENNReal.ofReal (min 1 (2 * Real.exp (r / 2 - 3 * s / (4 * R))))) *
            ENNReal.ofReal (s ^ (q - 1)) := by
          gcongr
          exact (ENNReal.ofReal_le_ofReal
            (freedman_tail_split_le hd_card hv hR hs0.le hr_d)).trans ENNReal.ofReal_add_le
      _ = g₁ s + g₂ s := add_mul _ _ _
  have hmain_enn : ENNReal.ofReal (∫ ω, ‖∑ j ∈ Finset.range N, D j ω‖ ^ q ∂μ) ≤
      ENNReal.ofReal (2 * (4 * v * r) ^ (q / 2) + 3 * ((8 / 3 : ℝ) * R * r) ^ q) := by
    calc ENNReal.ofReal (∫ ω, ‖∑ j ∈ Finset.range N, D j ω‖ ^ q ∂μ)
        = ENNReal.ofReal q * ∫⁻ s in Ioi (0 : ℝ),
            μ {ω | s < ‖∑ j ∈ Finset.range N, D j ω‖} * ENNReal.ofReal (s ^ (q - 1)) := hlint_eq
      _ ≤ ENNReal.ofReal q * ((∫⁻ s in Ioi (0 : ℝ), g₁ s) + ∫⁻ s in Ioi (0 : ℝ), g₂ s) := by gcongr
      _ = ENNReal.ofReal q * (∫⁻ s in Ioi (0 : ℝ), g₁ s) +
          ENNReal.ofReal q * (∫⁻ s in Ioi (0 : ℝ), g₂ s) := mul_add _ _ _
      _ ≤ ENNReal.ofReal (2 * (4 * v * r) ^ (q / 2)) +
          ENNReal.ofReal (3 * ((8 / 3 : ℝ) * R * r) ^ q) :=
          add_le_add (lintegral_gaussian_tail_split hv hq hr_q)
            (lintegral_bernstein_tail_split hR hq hr_q)
      _ = ENNReal.ofReal (2 * (4 * v * r) ^ (q / 2) + 3 * ((8 / 3 : ℝ) * R * r) ^ q) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmain_enn

/-! ### 1. $L^q$ and Normalized Rosenthal-Type Moment Inequalities -/

/-- **$L^q$ Matrix Martingale Moment Inequality** ($q \ge 2$):
for $(\mathcal{F}_{k+1})$-strongly measurable bounded symmetric matrix martingale differences
`D : ℕ → Ω → Matrix d d ℝ` with `‖D k‖ ≤ R` a.s., `μ[D k | ℱ k] =ᵐ 0`, and predictable
quadratic variation `matrixPredictableQuadVar D ℱ μ N ≤ᵐ v • 1`, every `q ≥ 2` and
`r ≥ max q (2 * Real.log (Fintype.card d))` satisfy
`∫ ω, ‖∑ j < N, D j ω‖ ^ q ∂μ ≤ 2 * (4 * v * r) ^ (q / 2) + 3 * ((8 / 3) * R * r) ^ q`. -/
theorem integral_norm_sum_rpow_le_of_matrixFreedman
    {Ω d : Type*} [Fintype d] [DecidableEq d]
    {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {D : ℕ → Ω → Matrix d d ℝ}
    (hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_symm : ∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm)
    {R : ℝ} (hR : 0 ≤ R) (hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R)
    (hD_mean : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0) (N : ℕ) {v : ℝ} (hv : 0 ≤ v)
    (hW : ∀ᵐ ω ∂μ, matrixPredictableQuadVar D ℱ μ N ω ≤ v • (1 : Matrix d d ℝ))
    {q r : ℝ} (hq : 2 ≤ q) (hr_q : q ≤ r) (hr_d : 2 * Real.log (Fintype.card d : ℝ) ≤ r) :
    ∫ ω, ‖∑ j ∈ Finset.range N, D j ω‖ ^ q ∂μ ≤
      2 * (4 * v * r) ^ (q / 2) + 3 * ((8 / 3 : ℝ) * R * r) ^ q := by
  have hr0 : 0 ≤ r := by linarith
  by_cases hd : Nonempty d
  · have hbound : ∀ ε : ℝ, 0 < ε → ∫ ω, ‖∑ j ∈ Finset.range N, D j ω‖ ^ q ∂μ ≤
        2 * (4 * (v + ε) * r) ^ (q / 2) + 3 * ((8 / 3 : ℝ) * (R + ε) * r) ^ q := fun ε hε ↦ by
      have hD_bdd' : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R + ε := fun k ↦ by
        filter_upwards [hD_bdd k] with ω hω; linarith
      have hW' : ∀ᵐ ω ∂μ, matrixPredictableQuadVar D ℱ μ N ω ≤ (v + ε) • (1 : Matrix d d ℝ) := by
        filter_upwards [hW] with ω hω; refine hω.trans ?_
        rw [Matrix.le_iff, add_smul, add_sub_cancel_left]; exact Matrix.PosSemidef.one.smul hε.le
      exact integral_norm_sum_rpow_le_of_pos hD_meas hD_symm (by linarith) hD_bdd' hD_mean N
        (by linarith) hW' hq hr_q hr_d
    have hcont : Continuous (fun ε : ℝ ↦
        2 * (4 * (v + ε) * r) ^ (q / 2) + 3 * ((8 / 3 : ℝ) * (R + ε) * r) ^ q) :=
      (continuous_const.mul ((Real.continuous_rpow_const (by linarith)).comp (by fun_prop))).add
        (continuous_const.mul ((Real.continuous_rpow_const (by linarith)).comp (by fun_prop)))
    have hlim : Tendsto (fun ε : ℝ ↦
        2 * (4 * (v + ε) * r) ^ (q / 2) + 3 * ((8 / 3 : ℝ) * (R + ε) * r) ^ q)
        (𝓝[>] 0) (𝓝 (2 * (4 * v * r) ^ (q / 2) + 3 * ((8 / 3 : ℝ) * R * r) ^ q)) := by
      simpa only [add_zero] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hbound)
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have hzero : ∀ ω, ‖∑ j ∈ Finset.range N, D j ω‖ ^ q = 0 := fun ω ↦ by
      rw [Subsingleton.elim (∑ j ∈ Finset.range N, D j ω) 0, norm_zero,
        Real.zero_rpow (by linarith)]
    simp only [hzero, integral_zero]; positivity

/-- **Normalized $L^q$ Matrix Martingale Rosenthal Inequality** ($q \ge 2$):
under the hypotheses of `integral_norm_sum_rpow_le_of_matrixFreedman`,
`(∫ ω, ‖∑ j < N, D j ω‖ ^ q ∂μ) ^ (1 / q) ≤ 2 * √(e * r) * √v + 4 * e * r * R`. -/
theorem rpow_inv_integral_norm_sum_rpow_le_of_matrixFreedman
    {Ω d : Type*} [Fintype d] [DecidableEq d]
    {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {D : ℕ → Ω → Matrix d d ℝ}
    (hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_symm : ∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm)
    {R : ℝ} (hR : 0 ≤ R) (hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R)
    (hD_mean : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0) (N : ℕ) {v : ℝ} (hv : 0 ≤ v)
    (hW : ∀ᵐ ω ∂μ, matrixPredictableQuadVar D ℱ μ N ω ≤ v • (1 : Matrix d d ℝ))
    {q r : ℝ} (hq : 2 ≤ q) (hr_q : q ≤ r) (hr_d : 2 * Real.log (Fintype.card d : ℝ) ≤ r) :
    (∫ ω, ‖∑ j ∈ Finset.range N, D j ω‖ ^ q ∂μ) ^ (1 / q) ≤
      2 * Real.sqrt (Real.exp 1 * r) * Real.sqrt v + 4 * Real.exp 1 * r * R := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hmoment := integral_norm_sum_rpow_le_of_matrixFreedman
    hD_meas hD_symm hR hD_bdd hD_mean N hv hW hq hr_q hr_d
  set A : ℝ := 2 * (4 * v * r) ^ (q / 2); set B : ℝ := 3 * ((8 / 3 : ℝ) * R * r) ^ q
  have hInt_nn : 0 ≤ ∫ ω, ‖∑ j ∈ Finset.range N, D j ω‖ ^ q ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q
  have hqinv1 : 1 / q ≤ 1 := div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ q) hq0.le
  have hsubadd : (A + B) ^ (1 / q) ≤ A ^ (1 / q) + B ^ (1 / q) := by
    exact_mod_cast NNReal.rpow_add_le_add_rpow ⟨A, by positivity⟩ ⟨B, by positivity⟩
      (by positivity) hqinv1
  have hA_bound : A ^ (1 / q) ≤ 2 * Real.sqrt (Real.exp 1 * r) * Real.sqrt v := by
    have h2_le : (2 : ℝ) ^ (1 / q) ≤ Real.sqrt (Real.exp 1) := by
      have h2_e : (2 : ℝ) ^ (1 / (2 : ℝ)) ≤ (Real.exp 1) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow zero_le_two Real.exp_one_gt_two.le (by positivity)
      rw [← Real.sqrt_eq_rpow (Real.exp 1)] at h2_e
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (one_div_le_one_div_of_le two_pos hq)).trans h2_e
    have hpow_A : ((4 * v * r) ^ (q / 2)) ^ (1 / q) = 2 * (Real.sqrt r * Real.sqrt v) := by
      rw [← Real.rpow_mul (by positivity), show q / 2 * (1 / q) = (1 / 2 : ℝ) by field_simp,
        ← Real.sqrt_eq_rpow, show 4 * v * r = 4 * (r * v) by ring, Real.sqrt_mul (by positivity),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two, Real.sqrt_mul hr0]
    calc A ^ (1 / q) = (2 : ℝ) ^ (1 / q) * ((4 * v * r) ^ (q / 2)) ^ (1 / q) :=
          Real.mul_rpow zero_le_two (by positivity)
      _ ≤ Real.sqrt (Real.exp 1) * (2 * (Real.sqrt r * Real.sqrt v)) := by rw [hpow_A]; gcongr
      _ = 2 * (Real.sqrt (Real.exp 1) * Real.sqrt r) * Real.sqrt v := by ring
      _ = 2 * Real.sqrt (Real.exp 1 * r) * Real.sqrt v := by
            rw [Real.sqrt_mul (Real.exp_pos 1).le r]
  have hB_bound : B ^ (1 / q) ≤ 4 * Real.exp 1 * r * R := by
    have h3_le : (3 : ℝ) ^ (1 / q) ≤ 3 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hqinv1).trans_eq (Real.rpow_one 3)
    have hpow_B : (((8 / 3 : ℝ) * R * r) ^ q) ^ (1 / q) = (8 / 3 : ℝ) * R * r := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one]
    have he2 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
    calc B ^ (1 / q) = (3 : ℝ) ^ (1 / q) * (((8 / 3 : ℝ) * R * r) ^ q) ^ (1 / q) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 3 * ((8 / 3 : ℝ) * R * r) := by rw [hpow_B]; gcongr
      _ = 4 * 2 * (r * R) := by ring
      _ ≤ 4 * Real.exp 1 * (r * R) := by gcongr
      _ = 4 * Real.exp 1 * r * R := by ring
  calc (∫ ω, ‖∑ j ∈ Finset.range N, D j ω‖ ^ q ∂μ) ^ (1 / q)
      ≤ (A + B) ^ (1 / q) := Real.rpow_le_rpow hInt_nn hmoment (by positivity)
    _ ≤ A ^ (1 / q) + B ^ (1 / q) := hsubadd
    _ ≤ 2 * Real.sqrt (Real.exp 1 * r) * Real.sqrt v + 4 * Real.exp 1 * r * R :=
        add_le_add hA_bound hB_bound

/-! ### 2. Cubic ($L^3$) Matrix Martingale Moment Inequality -/

/-- **$L^3$ Matrix Martingale Moment Inequality**:
specializing `integral_norm_sum_rpow_le_of_matrixFreedman` to `q = 3` gives
`∫ ω, ‖∑ j < N, D j ω‖ ^ 3 ∂μ ≤ 16 * (v * r) ^ (3 / 2) + (512 / 9) * (R * r) ^ 3`
for every `r ≥ max 3 (2 * Real.log (Fintype.card d))`. -/
theorem integral_norm_sum_cube_le_of_matrixFreedman
    {Ω d : Type*} [Fintype d] [DecidableEq d]
    {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {D : ℕ → Ω → Matrix d d ℝ}
    (hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_symm : ∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm)
    {R : ℝ} (hR : 0 ≤ R) (hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R)
    (hD_mean : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0) (N : ℕ) {v : ℝ} (hv : 0 ≤ v)
    (hW : ∀ᵐ ω ∂μ, matrixPredictableQuadVar D ℱ μ N ω ≤ v • (1 : Matrix d d ℝ))
    {r : ℝ} (hr_3 : 3 ≤ r) (hr_d : 2 * Real.log (Fintype.card d : ℝ) ≤ r) :
    ∫ ω, ‖∑ j ∈ Finset.range N, D j ω‖ ^ (3 : ℕ) ∂μ ≤
      16 * (v * r) ^ ((3 : ℝ) / 2) + (512 / 9 : ℝ) * (R * r) ^ (3 : ℕ) := by
  have hr0 : 0 ≤ r := by linarith
  have h3 := integral_norm_sum_rpow_le_of_matrixFreedman
    hD_meas hD_symm hR hD_bdd hD_mean N hv hW (by norm_num : (2 : ℝ) ≤ 3) hr_3 hr_d
  have h_lhs : (fun ω ↦ ‖∑ j ∈ Finset.range N, D j ω‖ ^ (3 : ℕ)) =
      fun ω ↦ ‖∑ j ∈ Finset.range N, D j ω‖ ^ (3 : ℝ) := by
    ext ω; exact (Real.rpow_natCast _ 3).symm
  have h_gauss : 2 * (4 * v * r) ^ ((3 : ℝ) / 2) = 16 * (v * r) ^ ((3 : ℝ) / 2) := by
    have h4 : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul zero_le_two]
      norm_num
    rw [show 4 * v * r = 4 * (v * r) by ring, Real.mul_rpow zero_le_four (by positivity), h4]; ring
  have h_bern : 3 * ((8 / 3 : ℝ) * R * r) ^ (3 : ℝ) = (512 / 9 : ℝ) * (R * r) ^ (3 : ℕ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [h_lhs]; linarith [h3, h_gauss, h_bern]

/-! ### 3. Non-Vacuity Witness on `Bool` -/

private def pauliXMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1

private lemma pauliXMat_isSymm : pauliXMat.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma pauliXMat_sq : pauliXMat ^ 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliXMat, sq, Matrix.mul_apply, Fin.sum_univ_two]

private lemma norm_pauliXMat_eq_one : ‖pauliXMat‖ = 1 := by
  have h1 : pauliXMatᴴ * pauliXMat = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, pauliXMat_isSymm.eq, ← sq, pauliXMat_sq]
  have hsq := Matrix.l2_opNorm_conjTranspose_mul_self pauliXMat; rw [h1] at hsq
  have hle : ‖pauliXMat‖ ≤ 1 := by
    nlinarith [Matrix.l2_opNorm_one_le (n := Fin 2) (𝕜 := ℝ), norm_nonneg pauliXMat]
  have hnorm1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
  have hsq2 : ‖pauliXMat ^ 2‖ ≤ ‖pauliXMat‖ ^ 2 := norm_pow_le' _ two_pos
  rw [pauliXMat_sq, hnorm1] at hsq2
  exact le_antisymm hle (by nlinarith [norm_nonneg pauliXMat])

private def pauliCoinDiff : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ
  | 0, b => fairCoinWalk 1 b • pauliXMat
  | _ + 1, _ => 0

private abbrev fairCoinProb : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

/-- Joint non-vacuity witness for `integral_norm_sum_cube_le_of_matrixFreedman` and
`integral_norm_sum_rpow_le_of_matrixFreedman` on `Bool` with $2 \times 2$ Pauli increments,
exhibiting `0 < v`, `0 < R`, and strictly positive cubic moment `∫ ‖∑ j < 1, D j‖ ^ 3 = 1`. -/
theorem exists_nontrivial_matrix_martingale_moments :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (D : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧
      (∀ k, StronglyMeasurable[ℱ (k + 1)] (D k)) ∧
      (∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm) ∧
      (∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ (1 : ℝ)) ∧
      (∀ k, μ[D k | ℱ k] =ᵐ[μ] 0) ∧
      (∀ᵐ ω ∂μ, matrixPredictableQuadVar D ℱ μ 1 ω ≤ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      D 0 true ≠ D 0 false ∧
      0 < ∫ ω, ‖∑ j ∈ Finset.range 1, D j ω‖ ^ (3 : ℕ) ∂μ ∧
      ∫ ω, ‖∑ j ∈ Finset.range 1, D j ω‖ ^ (3 : ℕ) ∂μ ≤
        16 * ((1 : ℝ) * 3) ^ ((3 : ℝ) / 2) + (512 / 9 : ℝ) * ((1 : ℝ) * 3) ^ (3 : ℕ) := by
  have hD_meas : ∀ k, StronglyMeasurable[fairCoinFiltration (k + 1)] (pauliCoinDiff k) := fun
    | 0 => (martingale_fairCoinWalk.stronglyAdapted 1).smul stronglyMeasurable_const
    | _ + 1 => stronglyMeasurable_const
  have hD_symm : ∀ k, ∀ᵐ b ∂fairCoinProb, (pauliCoinDiff k b).IsSymm := fun k ↦
    ae_of_all _ fun b ↦ by
      cases k with | zero => exact pauliXMat_isSymm.smul _ | succ _ => exact Matrix.isSymm_zero
  have hD_bdd : ∀ k, ∀ᵐ b ∂fairCoinProb, ‖pauliCoinDiff k b‖ ≤ 1 := fun
    | 0 => ae_of_all _ fun b ↦ by
        rw [pauliCoinDiff, norm_smul, Real.norm_eq_abs, norm_pauliXMat_eq_one, mul_one]
        cases b <;> simp
    | _ + 1 => ae_of_all _ fun _ ↦ by simp [pauliCoinDiff]
  have hD_mean : ∀ k, fairCoinProb[pauliCoinDiff k | fairCoinFiltration k] =ᵐ[fairCoinProb] 0 := by
    intro k
    cases k with
    | zero =>
        let L : ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) pauliXMat
        have h0 : fairCoinProb[fairCoinWalk 1 | fairCoinFiltration 0] =ᵐ[fairCoinProb] 0 := by
          filter_upwards [martingale_fairCoinWalk.condExp_ae_eq (Nat.zero_le 1)] with b hb
          simpa only [fairCoinWalk_zero, Pi.zero_apply] using hb
        filter_upwards [(L.comp_condExp_comm (martingale_fairCoinWalk.integrable 1)
          (m := fairCoinFiltration 0)).symm, h0] with b hcb hb0
        change fairCoinProb[L ∘ fairCoinWalk 1 | fairCoinFiltration 0] b = 0
        rw [hcb, Function.comp_apply, hb0, Pi.zero_apply, map_zero]
    | succ m =>
        change fairCoinProb[0 | fairCoinFiltration (m + 1)] =ᵐ[fairCoinProb] 0
        rw [condExp_zero]
  have hW : ∀ᵐ b ∂fairCoinProb, matrixPredictableQuadVar pauliCoinDiff fairCoinFiltration
      fairCoinProb 1 b ≤ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := ae_of_all _ fun b ↦ by
    rw [matrixPredictableQuadVar_succ, matrixPredictableQuadVar_zero, zero_add,
      show (fun ω' : Bool ↦ (pauliCoinDiff 0 ω') ^ 2) = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) by
        ext ω' i j
        have h1 : (pauliCoinDiff 0 ω') ^ 2 = 1 := by
          cases ω' <;> simp [pauliCoinDiff, pauliXMat_sq]
        rw [h1], condExp_const (fairCoinFiltration.le 0), one_smul]
  have hne : pauliCoinDiff 0 true ≠ pauliCoinDiff 0 false := fun h ↦ by
    have := congr_fun₂ h 0 1; simp [pauliCoinDiff, pauliXMat] at this; norm_num at this
  have hnorm_one : ∀ b : Bool, ‖∑ j ∈ Finset.range 1, pauliCoinDiff j b‖ ^ (3 : ℕ) = 1 :=
    fun b ↦ by
      simp only [Finset.sum_range_one, pauliCoinDiff, norm_smul, Real.norm_eq_abs,
        norm_pauliXMat_eq_one, mul_one]
      cases b <;> simp
  have hint_pos :
      0 < ∫ b, ‖∑ j ∈ Finset.range 1, pauliCoinDiff j b‖ ^ (3 : ℕ) ∂fairCoinProb := by
    simp_rw [hnorm_one]; simp [integral_const]
  have hr_d : 2 * Real.log (Fintype.card (Fin 2) : ℝ) ≤ 3 := by
    have hlog2 : Real.log (2 : ℝ) < 1 :=
      (Real.log_lt_log zero_lt_two Real.exp_one_gt_two).trans_eq (Real.log_exp 1)
    rw [Fintype.card_fin]; push_cast; linarith
  exact ⟨fairCoinProb, fairCoinFiltration, pauliCoinDiff, inferInstance,
    hD_meas, hD_symm, hD_bdd, hD_mean, hW, hne, hint_pos,
    integral_norm_sum_cube_le_of_matrixFreedman hD_meas hD_symm zero_le_one hD_bdd hD_mean 1
      zero_le_one hW le_rfl hr_d⟩

end MeasureTheory

end
