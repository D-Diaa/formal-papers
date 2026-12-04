module

public import PaperLib.Analysis.MetricMeasure.DoublingSobolev.StrongSobolev
public import PaperLib.Analysis.MetricMeasure.DoublingSobolev.WeakSobolev

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Abstract $L^{q_0} \to L^\infty$ Moser Iteration on Metric Measure Balls

This module develops abstract $L^{q_0} \to L^\infty$ Moser iteration on balls `Metric.ball z R`
of a Borel metric measure space `(X, d, μ)` of homogeneous dimension `ν > 2`, building on the local
Saloff-Coste `(2, 2ν / (ν - 2))` Sobolev inequality
`MeasureTheory.saloffCoste_sobolev_ball_of_doubling_poincare`.

## Main declarations

* `MeasureTheory.moserExponentSeq`, `MeasureTheory.moserExponentSeq_def`,
  `MeasureTheory.moserExponentSeq_zero`, `MeasureTheory.moserExponentSeq_succ`,
  `MeasureTheory.moserExponentSeq_pos`: geometric Moser exponent sequence `q₀ * χ ^ k` and its
  summability API (`MeasureTheory.summable_inv_moserExponentSeq`,
  `MeasureTheory.tsum_inv_moserExponentSeq`, `MeasureTheory.summable_nat_div_pow`,
  `MeasureTheory.summable_log_one_add_div_moserExponentSeq`).
* `MeasureTheory.moserRadiusSeq`, `MeasureTheory.moserRadiusSeq_def`,
  `MeasureTheory.moserRadiusSeq_zero`, `MeasureTheory.moserRadiusSeq_succ`,
  `MeasureTheory.moserRadiusSeq_sub_succ`, `MeasureTheory.moserRadiusSeq_mem_Icc`,
  `MeasureTheory.moserRadiusSeq_strictAnti`: nested dyadic ball radius sequence
  `R / 2 + R / 2 ^ (k + 1)` shrinking from `R` to `R / 2`.
* `MeasureTheory.moserIterationConst`, `MeasureTheory.moserIterationConst_def`,
  `MeasureTheory.moserIterationConst_pos`: explicit positive constant bounding the infinite Moser
  product via the convergent series `∑' k, k / χ ^ k` and `∑' k, log (1 + β_k) / β_k`.
* `MeasureTheory.continuous_cutoff_mul_rpow_of_tsupport`: continuity helper for localized powers
  `η * u ^ p` from `ContinuousOn u (Metric.ball z R)` and `tsupport η ⊆ Metric.ball z R`.
* `MeasureTheory.moser_iteration_step`: single-step reverse Hölder / Sobolev gain from
  `Metric.ball z (moserRadiusSeq R k)` to `Metric.ball z (moserRadiusSeq R (k + 1))` using a
  cutoff `η` and gradient proxy `g` satisfying a Caccioppoli estimate.
* `MeasureTheory.moser_sup_le_lavg`: full $L^{q_0} \to L^\infty$ Moser iteration bound on
  `Metric.ball z (R / 2)` with the scale-invariant `(1 + A * R ^ 2) ^ (ν / (2 * q₀))` factor.
* `MeasureTheory.exists_moser_sup_le_lavg_witness_real`: concrete `[Nontrivial]` non-vacuity
  witness on `(ℝ, volume)` with `u = const 1` and `ν = 3`.
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff

namespace MeasureTheory

/-! ### 1. Moser Exponent and Radius Sequences (`def:moser-sequences`, `lem:moser-series`) -/

section ExponentAndRadius

/-- Geometric Moser exponent sequence `β_k := q₀ * χ ^ k`. -/
def moserExponentSeq (q₀ χ : ℝ) (k : ℕ) : ℝ := q₀ * χ ^ k

/-- Definitional unfolding of `MeasureTheory.moserExponentSeq`. -/
theorem moserExponentSeq_def (q₀ χ : ℝ) (k : ℕ) :
    moserExponentSeq q₀ χ k = q₀ * χ ^ k := rfl

/-- The initial Moser exponent `moserExponentSeq q₀ χ 0` equals `q₀`. -/
@[simp, grind =]
theorem moserExponentSeq_zero (q₀ χ : ℝ) : moserExponentSeq q₀ χ 0 = q₀ := by
  simp [moserExponentSeq]

/-- Recurrence relation `moserExponentSeq q₀ χ (k + 1) = χ * moserExponentSeq q₀ χ k`. -/
@[simp, grind =]
theorem moserExponentSeq_succ (q₀ χ : ℝ) (k : ℕ) :
    moserExponentSeq q₀ χ (k + 1) = χ * moserExponentSeq q₀ χ k := by
  simp [moserExponentSeq, pow_succ]; ring

/-- Positivity of `MeasureTheory.moserExponentSeq` when `0 < q₀` and `0 < χ`. -/
theorem moserExponentSeq_pos {q₀ χ : ℝ} (hq₀ : 0 < q₀) (hχ : 0 < χ) (k : ℕ) :
    0 < moserExponentSeq q₀ χ k :=
  mul_pos hq₀ (pow_pos hχ k)

/-- Strict monotonicity of `MeasureTheory.moserExponentSeq` when `0 < q₀` and `1 < χ`. -/
theorem moserExponentSeq_strictMono {q₀ χ : ℝ} (hq₀ : 0 < q₀) (hχ : 1 < χ) :
    StrictMono (moserExponentSeq q₀ χ) := by
  intro a b hab
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hχ hab) hq₀

/-- Divergence of `MeasureTheory.moserExponentSeq` to `+∞` when `0 < q₀` and `1 < χ`. -/
theorem tendsto_moserExponentSeq_atTop {q₀ χ : ℝ} (hq₀ : 0 < q₀) (hχ : 1 < χ) :
    Tendsto (moserExponentSeq q₀ χ) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt hχ).const_mul_atTop hq₀

/-- Summability of `k ↦ (moserExponentSeq q₀ χ k)⁻¹` for `1 < χ`. -/
theorem summable_inv_moserExponentSeq (q₀ : ℝ) {χ : ℝ} (hχ : 1 < χ) :
    Summable fun k : ℕ ↦ (moserExponentSeq q₀ χ k)⁻¹ := by
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  have hgeom : Summable fun k : ℕ ↦ q₀⁻¹ * (χ⁻¹) ^ k :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hχ0.le) (inv_lt_one_of_one_lt₀ hχ)).mul_left _
  refine hgeom.congr fun k ↦ ?_
  simp [moserExponentSeq, inv_pow, mul_comm]

/-- Exact sum of `∑' k, (moserExponentSeq q₀ χ k)⁻¹ = χ / ((χ - 1) * q₀)` for `1 < χ` and
`q₀ ≠ 0`. -/
theorem tsum_inv_moserExponentSeq {q₀ χ : ℝ} (hq₀ : q₀ ≠ 0) (hχ : 1 < χ) :
    (∑' k : ℕ, (moserExponentSeq q₀ χ k)⁻¹) = χ / ((χ - 1) * q₀) := by
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  have hsub : 1 - χ⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hχ).ne'
  have heq : (fun k : ℕ ↦ (moserExponentSeq q₀ χ k)⁻¹) = fun k : ℕ ↦ q₀⁻¹ * (χ⁻¹) ^ k :=
    funext fun k ↦ by simp [moserExponentSeq, inv_pow, mul_comm]
  rw [heq, tsum_mul_left,
    tsum_geometric_of_lt_one (inv_nonneg.mpr hχ0.le) (inv_lt_one_of_one_lt₀ hχ)]
  field_simp [hq₀, hχ0.ne', hsub]

/-- Summability of `k ↦ (k : ℝ) / χ ^ k` for `1 < χ`. -/
theorem summable_nat_div_pow {χ : ℝ} (hχ : 1 < χ) :
    Summable fun k : ℕ ↦ (k : ℝ) / χ ^ k := by
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  have hnorm : ‖χ⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hχ0.le)]
    exact inv_lt_one_of_one_lt₀ hχ
  refine (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).congr fun k ↦ ?_
  simp [div_eq_mul_inv, inv_pow]

/-- Exact evaluation `∑' k : ℕ, (k : ℝ) / χ ^ k = χ / (χ - 1) ^ 2` for `1 < χ`. -/
theorem tsum_nat_div_pow {χ : ℝ} (hχ : 1 < χ) :
    (∑' k : ℕ, (k : ℝ) / χ ^ k) = χ / (χ - 1) ^ 2 := by
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  have hnorm : ‖χ⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hχ0.le)]
    exact inv_lt_one_of_one_lt₀ hχ
  have heq : (fun k : ℕ ↦ (k : ℝ) / χ ^ k) = fun k : ℕ ↦ (k : ℝ) * (χ⁻¹) ^ k :=
    funext fun k ↦ by simp [div_eq_mul_inv, inv_pow]
  rw [heq, tsum_coe_mul_geometric_of_norm_lt_one hnorm]
  field_simp [hχ0.ne', (sub_pos.mpr hχ).ne']

/-- Summability of `k ↦ Real.log (1 + moserExponentSeq q₀ χ k) / moserExponentSeq q₀ χ k` for
`0 < q₀` and `1 < χ`. -/
theorem summable_log_one_add_div_moserExponentSeq {q₀ χ : ℝ} (hq₀ : 0 < q₀) (hχ : 1 < χ) :
    Summable fun k : ℕ ↦
      Real.log (1 + moserExponentSeq q₀ χ k) / moserExponentSeq q₀ χ k := by
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  have hgeom : Summable fun k : ℕ ↦ (Real.log (1 + q₀) / q₀) * (χ⁻¹) ^ k :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hχ0.le) (inv_lt_one_of_one_lt₀ hχ)).mul_left _
  have hnat : Summable fun k : ℕ ↦ (Real.log χ / q₀) * ((k : ℝ) / χ ^ k) :=
    (summable_nat_div_pow hχ).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (hgeom.add hnat)
  · have hβ := moserExponentSeq_pos hq₀ hχ0 k
    exact div_nonneg (Real.log_nonneg (by linarith)) hβ.le
  · have hpow1 : (1 : ℝ) ≤ χ ^ k := one_le_pow₀ hχ.le
    have h1 : 1 + moserExponentSeq q₀ χ k ≤ (1 + q₀) * χ ^ k := by
      rw [moserExponentSeq_def]; nlinarith
    have hlog : Real.log (1 + moserExponentSeq q₀ χ k) ≤
        Real.log (1 + q₀) + (k : ℝ) * Real.log χ := by
      calc Real.log (1 + moserExponentSeq q₀ χ k)
          ≤ Real.log ((1 + q₀) * χ ^ k) :=
            Real.log_le_log (by linarith [moserExponentSeq_pos hq₀ hχ0 k]) h1
        _ = Real.log (1 + q₀) + Real.log (χ ^ k) :=
            Real.log_mul (by linarith) (pow_pos hχ0 k).ne'
        _ = Real.log (1 + q₀) + (k : ℝ) * Real.log χ := by
            rw [Real.log_pow]
    rw [moserExponentSeq_def]
    calc Real.log (1 + q₀ * χ ^ k) / (q₀ * χ ^ k)
        ≤ (Real.log (1 + q₀) + (k : ℝ) * Real.log χ) / (q₀ * χ ^ k) :=
          div_le_div_of_nonneg_right hlog (mul_pos hq₀ (pow_pos hχ0 k)).le
      _ = (Real.log (1 + q₀) / q₀) * (χ⁻¹) ^ k + (Real.log χ / q₀) * ((k : ℝ) / χ ^ k) := by
          rw [inv_pow]; field_simp [hq₀.ne', (pow_pos hχ0 k).ne']

/-- Nested dyadic Moser radius sequence `r_k := R / 2 + R / 2 ^ (k + 1)`. -/
noncomputable def moserRadiusSeq (R : ℝ) (k : ℕ) : ℝ := R / 2 + R / (2 : ℝ) ^ (k + 1)

/-- Definitional unfolding of `MeasureTheory.moserRadiusSeq`. -/
theorem moserRadiusSeq_def (R : ℝ) (k : ℕ) :
    moserRadiusSeq R k = R / 2 + R / (2 : ℝ) ^ (k + 1) := rfl

/-- The initial Moser radius `moserRadiusSeq R 0` equals `R`. -/
@[simp, grind =]
theorem moserRadiusSeq_zero (R : ℝ) : moserRadiusSeq R 0 = R := by
  simp [moserRadiusSeq]

/-- Recurrence relation for `MeasureTheory.moserRadiusSeq`. -/
theorem moserRadiusSeq_succ (R : ℝ) (k : ℕ) :
    moserRadiusSeq R (k + 1) = (R / 2 + moserRadiusSeq R k) / 2 := by
  simp only [moserRadiusSeq, pow_succ]
  ring

/-- Exact step decrement `moserRadiusSeq R k - moserRadiusSeq R (k + 1) = R / 2 ^ (k + 2)`. -/
theorem moserRadiusSeq_sub_succ (R : ℝ) (k : ℕ) :
    moserRadiusSeq R k - moserRadiusSeq R (k + 1) = R / (2 : ℝ) ^ (k + 2) := by
  simp only [moserRadiusSeq, pow_succ]
  ring

/-- For `0 ≤ R`, `moserRadiusSeq R k` lies in `Set.Icc (R / 2) R`. -/
theorem moserRadiusSeq_mem_Icc {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    moserRadiusSeq R k ∈ Set.Icc (R / 2) R := by
  refine ⟨?_, ?_⟩
  · have : 0 ≤ R / (2 : ℝ) ^ (k + 1) := div_nonneg hR (by positivity)
    linarith [moserRadiusSeq_def R k]
  · have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_left 1 k)
    have hdiv : R / (2 : ℝ) ^ (k + 1) ≤ R / 2 :=
      div_le_div_of_nonneg_left hR zero_lt_two h2
    linarith [moserRadiusSeq_def R k]

/-- For `0 < R`, `MeasureTheory.moserRadiusSeq R` is strictly decreasing. -/
theorem moserRadiusSeq_strictAnti {R : ℝ} (hR : 0 < R) : StrictAnti (moserRadiusSeq R) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have hsub : 0 < moserRadiusSeq R k - moserRadiusSeq R (k + 1) := by
    rw [moserRadiusSeq_sub_succ]; positivity
  linarith

/-- For `0 < R`, `R / 2 < moserRadiusSeq R k`. -/
theorem moserRadiusSeq_half_lt {R : ℝ} (hR : 0 < R) (k : ℕ) :
    R / 2 < moserRadiusSeq R k := by
  have : 0 < R / (2 : ℝ) ^ (k + 1) := div_pos hR (by positivity)
  linarith [moserRadiusSeq_def R k]

/-- For `0 < R`, `0 < moserRadiusSeq R k`. -/
theorem moserRadiusSeq_pos {R : ℝ} (hR : 0 < R) (k : ℕ) : 0 < moserRadiusSeq R k :=
  lt_trans (half_pos hR) (moserRadiusSeq_half_lt hR k)

/-- For `0 ≤ R`, `moserRadiusSeq R k ≤ R`. -/
theorem moserRadiusSeq_le {R : ℝ} (hR : 0 ≤ R) (k : ℕ) : moserRadiusSeq R k ≤ R :=
  (moserRadiusSeq_mem_Icc hR k).2

/-- For `0 < R`, `moserRadiusSeq R k < 2 * moserRadiusSeq R (k + 1)`. -/
theorem moserRadiusSeq_lt_two_mul_succ {R : ℝ} (hR : 0 < R) (k : ℕ) :
    moserRadiusSeq R k < 2 * moserRadiusSeq R (k + 1) := by
  linarith [moserRadiusSeq_le hR.le k, moserRadiusSeq_half_lt hR (k + 1)]

end ExponentAndRadius

/-! ### 2. Moser Iteration Constant (`lem:moser-series`) -/

section IterationConstant

/-- Explicit positive constant bounding the infinite Moser iteration product, assembled from the
Saloff-Coste Sobolev constant on shrunken balls and the convergent series `∑' k, k / χ ^ k` and
`∑' k, Real.log (1 + β_k) / β_k`. -/
noncomputable def moserIterationConst (ν C_D C_L C_P C_0 m q₀ : ℝ) : ℝ :=
  let χ : ℝ := ν / (ν - 2)
  let C_step : ℝ :=
    max 1 (C_D * saloffCosteSobolevConst ν C_D (C_L / 2 ^ ν) C_P * (16 * max 0 C_0 + 1))
  Real.exp
    (Real.log C_step * (ν / (2 * q₀)) +
      max 0 m * (∑' k : ℕ, Real.log (1 + moserExponentSeq q₀ χ k) / moserExponentSeq q₀ χ k) +
      Real.log 4 * (1 / q₀) * (∑' k : ℕ, (k : ℝ) / χ ^ k))

/-- Definitional unfolding of `MeasureTheory.moserIterationConst`. -/
theorem moserIterationConst_def (ν C_D C_L C_P C_0 m q₀ : ℝ) :
    moserIterationConst ν C_D C_L C_P C_0 m q₀ =
      Real.exp
        (Real.log (max 1
            (C_D * saloffCosteSobolevConst ν C_D (C_L / 2 ^ ν) C_P * (16 * max 0 C_0 + 1))) *
            (ν / (2 * q₀)) +
          max 0 m * (∑' k : ℕ,
            Real.log (1 + moserExponentSeq q₀ (ν / (ν - 2)) k) /
              moserExponentSeq q₀ (ν / (ν - 2)) k) +
          Real.log 4 * (1 / q₀) * (∑' k : ℕ, (k : ℝ) / (ν / (ν - 2)) ^ k)) := rfl

/-- The Moser iteration constant is strictly positive. -/
theorem moserIterationConst_pos (ν C_D C_L C_P C_0 m q₀ : ℝ) :
    0 < moserIterationConst ν C_D C_L C_P C_0 m q₀ :=
  Real.exp_pos _

private lemma sum_inv_moserExponentSeq_le {q₀ ν : ℝ} (hq₀ : 0 < q₀) (hν : 2 < ν) (n : ℕ) :
    ∑ k ∈ Finset.range n, (moserExponentSeq q₀ (ν / (ν - 2)) k)⁻¹ ≤ ν / (2 * q₀) := by
  have hχ : 1 < ν / (ν - 2) := (one_lt_div (by linarith)).mpr (by linarith)
  have hsum := summable_inv_moserExponentSeq q₀ hχ
  have hle := hsum.sum_le_tsum (Finset.range n) (fun k _ ↦
    inv_nonneg.mpr (moserExponentSeq_pos hq₀ (zero_lt_one.trans hχ) k).le)
  refine hle.trans_eq ?_
  rw [tsum_inv_moserExponentSeq hq₀.ne' hχ]
  field_simp [(by linarith : ν - 2 ≠ 0), hq₀.ne']
  ring

private lemma prod_moser_step_le_moserIterationConst {ν C_D C_L C_P C_0 m q₀ : ℝ}
    (hν : 2 < ν) (hCD : 1 ≤ C_D) (hC0 : 0 ≤ C_0) (hm : 0 ≤ m) (hq₀ : 0 < q₀) (n : ℕ) :
    ∏ k ∈ Finset.range n,
      (C_D * saloffCosteSobolevConst ν C_D (C_L / 2 ^ ν) C_P * (16 * C_0 + 1) *
        (1 + moserExponentSeq q₀ (ν / (ν - 2)) k) ^ m * (4 : ℝ) ^ k) ^
        (1 / moserExponentSeq q₀ (ν / (ν - 2)) k) ≤
      moserIterationConst ν C_D C_L C_P C_0 m q₀ := by
  set χ : ℝ := ν / (ν - 2)
  have hχ : 1 < χ := (one_lt_div (by linarith)).mpr (by linarith)
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  set C_sc : ℝ := saloffCosteSobolevConst ν C_D (C_L / 2 ^ ν) C_P
  have hCsc1 : 1 ≤ C_sc := by
    rw [show C_sc = saloffCosteSobolevConst ν C_D (C_L / 2 ^ ν) C_P from rfl,
      saloffCosteSobolevConst_def]
    exact le_max_left 1 _
  set C_step : ℝ := C_D * C_sc * (16 * C_0 + 1)
  have hCstep1 : 1 ≤ C_step := by
    have : 1 ≤ C_D * C_sc := one_le_mul_of_one_le_of_one_le hCD hCsc1
    exact one_le_mul_of_one_le_of_one_le this (by linarith)
  have hmaxC0 : max 0 C_0 = C_0 := max_eq_right hC0
  have hmaxm : max 0 m = m := max_eq_right hm
  have hmaxStep : max 1 C_step = C_step := max_eq_right hCstep1
  have hrew : ∀ k : ℕ,
      (C_step * (1 + moserExponentSeq q₀ χ k) ^ m * (4 : ℝ) ^ k) ^
          (1 / moserExponentSeq q₀ χ k) =
        Real.exp
          (Real.log C_step * (moserExponentSeq q₀ χ k)⁻¹ +
            m * (Real.log (1 + moserExponentSeq q₀ χ k) / moserExponentSeq q₀ χ k) +
            Real.log 4 * (1 / q₀) * ((k : ℝ) / χ ^ k)) := fun k ↦ by
    have hβ := moserExponentSeq_pos hq₀ hχ0 k
    have hpow4 : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have h1β : 0 < 1 + moserExponentSeq q₀ χ k := by linarith
    have hbase : 0 < C_step * (1 + moserExponentSeq q₀ χ k) ^ m * (4 : ℝ) ^ k := by positivity
    rw [Real.rpow_def_of_pos hbase,
      Real.log_mul (mul_pos (by linarith) (Real.rpow_pos_of_pos h1β m)).ne' hpow4.ne',
      Real.log_mul (by linarith) (Real.rpow_pos_of_pos h1β m).ne',
      Real.log_rpow h1β, Real.log_pow]
    congr 1
    rw [moserExponentSeq_def]
    field_simp [hq₀.ne', (pow_pos hχ0 k).ne']
  rw [Finset.prod_congr rfl fun k _ ↦ hrew k, ← Real.exp_sum, moserIterationConst_def]
  simp only [hmaxC0, hmaxm]
  change Real.exp _ ≤ Real.exp _
  rw [show max 1 C_step = C_step from hmaxStep]
  refine Real.exp_le_exp.mpr ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  have hsum1 : Real.log C_step * ∑ k ∈ Finset.range n, (moserExponentSeq q₀ χ k)⁻¹ ≤
      Real.log C_step * (ν / (2 * q₀)) :=
    mul_le_mul_of_nonneg_left (sum_inv_moserExponentSeq_le hq₀ hν n) (Real.log_nonneg hCstep1)
  have hsum2 : m * ∑ k ∈ Finset.range n,
        Real.log (1 + moserExponentSeq q₀ χ k) / moserExponentSeq q₀ χ k ≤
      m * ∑' k : ℕ, Real.log (1 + moserExponentSeq q₀ χ k) / moserExponentSeq q₀ χ k := by
    refine mul_le_mul_of_nonneg_left ?_ hm
    exact (summable_log_one_add_div_moserExponentSeq hq₀ hχ).sum_le_tsum (Finset.range n)
      fun k _ ↦ div_nonneg (Real.log_nonneg (by linarith [moserExponentSeq_pos hq₀ hχ0 k]))
        (moserExponentSeq_pos hq₀ hχ0 k).le
  have hsum3 : Real.log 4 * (1 / q₀) * ∑ k ∈ Finset.range n, (k : ℝ) / χ ^ k ≤
      Real.log 4 * (1 / q₀) * ∑' k : ℕ, (k : ℝ) / χ ^ k := by
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
    exact (summable_nat_div_pow hχ).sum_le_tsum (Finset.range n)
      fun k _ ↦ div_nonneg (Nat.cast_nonneg k) (pow_nonneg hχ0.le k)
  linarith

end IterationConstant

/-! ### 3. Continuity, Measurability, and Sobolev Integrability Helpers -/

section StepHelpers

/-- A continuous cutoff `η` with `tsupport η ⊆ Metric.ball z R` multiplied by `u ^ p` (`0 ≤ p`)
for `u` continuous on `Metric.ball z R` is globally continuous on `X`. -/
theorem continuous_cutoff_mul_rpow_of_tsupport {X : Type*} [MetricSpace X] {z : X} {R p : ℝ}
    {u η : X → ℝ} (hu_cont : ContinuousOn u (Metric.ball z R))
    (hη_cont : Continuous η) (hη_tsupp : tsupport η ⊆ Metric.ball z R) (hp : 0 ≤ p) :
    Continuous (fun x ↦ η x * u x ^ p) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ Metric.ball z R
  · have hu_at : ContinuousAt u x := hu_cont.continuousAt (isOpen_ball.mem_nhds hx)
    exact hη_cont.continuousAt.mul (hu_at.rpow_const (Or.inr hp))
  · have hx_compl : x ∈ (tsupport η)ᶜ := fun hmem ↦ hx (hη_tsupp hmem)
    have h0 : (fun y ↦ η y * u y ^ p) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx_compl] with y hy
      have hη0 : η y = 0 := by
        by_contra hne
        exact hy (subset_tsupport η hne)
      simp [hη0]
    exact continuousAt_const.congr h0.symm

private lemma measure_ball_ne_zero_and_ne_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : 0 < μ.real s) : μ s ≠ 0 ∧ μ s ≠ ⊤ :=
  ⟨fun h0 ↦ by simp [Measure.real, h0] at hs, fun htop ↦ by simp [Measure.real, htop] at hs⟩

private lemma setAverage_nonneg_of_nonneg_on {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {h : X → ℝ} (hs : MeasurableSet s) (hh : ∀ y ∈ s, 0 ≤ h y) :
    0 ≤ ⨍ y in s, h y ∂μ := by
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (setIntegral_nonneg hs hh)

private lemma setAverage_mono_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    {u v : X → ℝ} (hu : IntegrableOn u s μ) (hv : IntegrableOn v s μ)
    (huv : ∀ y, u y ≤ v y) : ⨍ y in s, u y ∂μ ≤ ⨍ y in s, v y ∂μ := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono hu hv huv)
    (inv_nonneg.mpr (@measureReal_nonneg _ _ μ s))

private lemma setAverage_mono_on {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    (hs : MeasurableSet s) {u v : X → ℝ} (hu : IntegrableOn u s μ) (hv : IntegrableOn v s μ)
    (huv : ∀ y ∈ s, u y ≤ v y) : ⨍ y in s, u y ∂μ ≤ ⨍ y in s, v y ∂μ := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on hu hv hs huv)
    (inv_nonneg.mpr (@measureReal_nonneg _ _ μ s))

private lemma aestronglyMeasurable_of_sq_integrableOn_supp {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {z : X} {r₁ r₂ : ℝ} {g : X → ℝ}
    (hg_nn : ∀ x, 0 ≤ g x) (hg_supp : ∀ x ∉ Metric.ball z r₁, g x = 0)
    (hg2_int : IntegrableOn (fun x ↦ g x ^ 2) (Metric.ball z r₁) μ) :
    AEStronglyMeasurable g (μ.restrict (Metric.ball z r₂)) := by
  have hsqrt : AEStronglyMeasurable (fun x ↦ Real.sqrt (g x ^ 2)) (μ.restrict (Metric.ball z r₁)) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hg2_int.1
  have hg_ball : AEStronglyMeasurable g (μ.restrict (Metric.ball z r₁)) :=
    hsqrt.congr (Filter.Eventually.of_forall fun x ↦ Real.sqrt_sq (hg_nn x))
  have hg_ind : g = (Metric.ball z r₁).indicator g := funext fun x ↦ by
    by_cases hx : x ∈ Metric.ball z r₁
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hg_supp x hx]
  have hg_univ : AEStronglyMeasurable g μ :=
    hg_ind ▸ (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr hg_ball
  exact hg_univ.mono_measure Measure.restrict_le_self

private lemma integrableOn_mul_of_le_const {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {φ g : X → ℝ} (hg_int : IntegrableOn g s μ)
    (hφ_meas : AEStronglyMeasurable φ (μ.restrict s)) (hφ_nn : ∀ y, 0 ≤ φ y)
    {C : ℝ} (hφ_le : ∀ y, φ y ≤ C) (hg_nn : ∀ y, 0 ≤ g y) :
    IntegrableOn (fun y ↦ φ y * g y) s μ :=
  Integrable.mono' (hg_int.const_mul C) (hφ_meas.mul hg_int.1)
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hφ_nn y) (hg_nn y))]
      exact mul_le_mul_of_nonneg_right (hφ_le y) (hg_nn y))

private lemma poincare_comp_smoothCutoff {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {z : X} {r C_P M : ℝ} (hCP : 0 < C_P) (hM : 0 < M)
    {f g : X → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_supp : ∀ x ∉ Metric.ball z r, g x = 0)
    (hg_int : IntegrableOn g (Metric.ball z r) μ)
    (hf_diff : ∀ T : ℝ → ℝ, ContDiff ℝ 1 T → (∀ t, 0 ≤ deriv T t) → T 0 = 0 →
      ∀ x ∈ Metric.ball z r, ∀ ρ, 0 < ρ → ρ ≤ 2 * r →
        ⨍ y in Metric.ball x ρ, |T (f y) - ⨍ w in Metric.ball x ρ, T (f w) ∂μ| ∂μ ≤
          C_P * ρ * ⨍ y in Metric.ball x (2 * ρ), deriv T (f y) * g y ∂μ) :
    ∀ T : ℝ → ℝ, ContDiff ℝ 1 T → (∀ t, 0 ≤ deriv T t) → T 0 = 0 →
      ∀ x ∈ Metric.ball z r, ∀ ρ, 0 < ρ → ρ ≤ 2 * r →
        ⨍ y in Metric.ball x ρ,
          |T (smoothCutoff M (f y)) - ⨍ w in Metric.ball x ρ, T (smoothCutoff M (f w)) ∂μ| ∂μ ≤
          C_P * ρ * ⨍ y in Metric.ball x (2 * ρ), deriv T (smoothCutoff M (f y)) * g y ∂μ := by
  intro T hT_cd hT_nn hT0 x hx ρ hρ_pos hρ_le
  let S : ℝ → ℝ := T ∘ smoothCutoff M
  have hMC1 : ContDiff ℝ 1 (smoothCutoff M) := (smoothCutoff_contDiff M).of_le (by simp)
  have hS_cd : ContDiff ℝ 1 S := hT_cd.comp hMC1
  have hS_deriv : ∀ t, deriv S t = deriv T (smoothCutoff M t) * deriv (smoothCutoff M) t :=
    fun t ↦ deriv_comp t (hT_cd.differentiable one_ne_zero _) (hMC1.differentiable one_ne_zero _)
  have hS_nn : ∀ t, 0 ≤ deriv S t := fun t ↦ by
    rw [hS_deriv t]; exact mul_nonneg (hT_nn _) (deriv_smoothCutoff_bounds M t).1
  refine (hf_diff S hS_cd hS_nn (by simp [S, smoothCutoff_zero, hT0]) x hx ρ hρ_pos hρ_le).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCP.le hρ_pos.le))
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * M)).bddAbove_image
    (hT_cd.continuous_deriv le_rfl).continuousOn
  have hg_sub : IntegrableOn g (Metric.ball x (2 * ρ)) μ :=
    (integrable_of_integrableOn_ball_supp hg_int hg_supp).integrableOn
  have hint2 := integrableOn_mul_of_le_const hg_sub
    (((hT_cd.continuous_deriv le_rfl).comp (hMC1.continuous.comp hf_cont)).aestronglyMeasurable)
    (fun _ ↦ hT_nn _) (fun y ↦ (hK ⟨smoothCutoff M (f y),
      ⟨smoothCutoff_nonneg (hf_nn y), smoothCutoff_le_two_mul hM (hf_nn y)⟩, rfl⟩).trans
      (le_max_left K 0)) hg_nn
  have hpt : ∀ y, deriv S (f y) * g y ≤ deriv T (smoothCutoff M (f y)) * g y := fun y ↦ by
    rw [hS_deriv (f y)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (hT_nn _) (deriv_smoothCutoff_bounds M (f y)).2) (hg_nn y)
  have hint1 : IntegrableOn (fun y ↦ deriv S (f y) * g y) (Metric.ball x (2 * ρ)) μ :=
    Integrable.mono' hint2
      ((((hS_cd.continuous_deriv le_rfl).comp hf_cont).aestronglyMeasurable).mul hg_sub.1)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hS_nn _) (hg_nn y))]; exact hpt y)
  exact setAverage_mono_ae hint1 hint2 hpt

private lemma saloffCoste_integrable_and_sobolev_of_poincare {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {z : X} {r ν C_D C_L C_P : ℝ}
    (hr : 0 < r) (hν : 2 < ν) (hCD : 1 ≤ C_D) (hCL : 0 < C_L) (hCP : 0 < C_P)
    (hμr_pos : 0 < μ.real (Metric.ball z r)) (hμ6r_top : μ (Metric.ball z (6 * r)) ≠ ⊤)
    (hμ_pos : ∀ x ∈ Metric.ball z (4 * r), ∀ ρ, 0 < ρ → ρ ≤ 2 * r → 0 < μ.real (Metric.ball x ρ))
    (h_doub : ∀ x ∈ Metric.ball z (4 * r), ∀ ρ, 0 < ρ → ρ ≤ 2 * r →
      μ.real (Metric.ball x (2 * ρ)) ≤ C_D * μ.real (Metric.ball x ρ))
    (h_vol : ∀ x ∈ Metric.ball z (2 * r), ∀ ρ, 0 < ρ → ρ ≤ 2 * r →
      C_L * (ρ / r) ^ ν * μ.real (Metric.ball z r) ≤ μ.real (Metric.ball x ρ))
    {f g : X → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_supp : ∀ x ∉ Metric.ball z r, f x = 0)
    (hf2_int : IntegrableOn (fun x ↦ f x ^ 2) (Metric.ball z r) μ)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_supp : ∀ x ∉ Metric.ball z r, g x = 0)
    (hg2_int : IntegrableOn (fun x ↦ g x ^ 2) (Metric.ball z r) μ)
    (hf_diff : ∀ T : ℝ → ℝ, ContDiff ℝ 1 T → (∀ t, 0 ≤ deriv T t) → T 0 = 0 →
      ∀ x ∈ Metric.ball z r, ∀ ρ, 0 < ρ → ρ ≤ 2 * r →
        ⨍ y in Metric.ball x ρ, |T (f y) - ⨍ w in Metric.ball x ρ, T (f w) ∂μ| ∂μ ≤
          C_P * ρ * ⨍ y in Metric.ball x (2 * ρ), deriv T (f y) * g y ∂μ) :
    IntegrableOn (fun y ↦ f y ^ (2 * ν / (ν - 2))) (Metric.ball z r) μ ∧
      (⨍ y in Metric.ball z r, f y ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) ≤
        saloffCosteSobolevConst ν C_D C_L C_P * r ^ 2 *
          ⨍ y in Metric.ball z r, (g y ^ 2 + r ^ (-2 : ℝ) * f y ^ 2) ∂μ := by
  have : OpensMeasurableSpace X := BorelSpace.opensMeasurable
  have hμr_top : μ (Metric.ball z r) ≠ ⊤ := (measure_ball_ne_zero_and_ne_top hμr_pos).2
  have hg_meas : AEStronglyMeasurable g (μ.restrict (Metric.ball z (4 * r))) :=
    aestronglyMeasurable_of_sq_integrableOn_supp hg_nn hg_supp hg2_int
  have hg_meas_r : AEStronglyMeasurable g (μ.restrict (Metric.ball z r)) :=
    hg_meas.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball (by linarith)) le_rfl)
  have hg_int : IntegrableOn g (Metric.ball z r) μ :=
    Integrable.mono' ((integrableOn_const hμr_top (C := (1 : ℝ))).add hg2_int) hg_meas_r
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hg_nn x)]
        change g x ≤ 1 + g x ^ 2; nlinarith [sq_nonneg (g x - 1)])
  have hν2 : 0 < ν - 2 := by linarith
  set q : ℝ := 2 * ν / (ν - 2)
  have hq_pos : 0 < q := div_pos (by linarith) hν2
  set Csc := saloffCosteSobolevConst ν C_D C_L C_P
  have hCsc_pos : 0 < Csc := saloffCosteSobolevConst_pos ν C_D C_L C_P
  set RHS : ℝ := Csc * r ^ 2 * ⨍ y in Metric.ball z r, (g y ^ 2 + r ^ (-2 : ℝ) * f y ^ 2) ∂μ
  have hRHS_nn : 0 ≤ RHS := mul_nonneg (mul_nonneg hCsc_pos.le (sq_nonneg r))
    (setAverage_nonneg_of_nonneg_on measurableSet_ball fun _ _ ↦ by positivity)
  let fn : ℕ → X → ℝ := fun n x ↦ smoothCutoff (n + 1 : ℝ) (f x)
  have hfn_bound : ∀ n : ℕ,
      ⨍ y in Metric.ball z r, fn n y ^ q ∂μ ≤ RHS ^ (ν / (ν - 2)) := fun n ↦ by
    have hfn_cont : Continuous (fn n) := (smoothCutoff_contDiff (n + 1 : ℝ)).continuous.comp hf_cont
    have hfn_nn : ∀ x, 0 ≤ fn n x := fun x ↦ smoothCutoff_nonneg (hf_nn x)
    have hfn_supp : ∀ x ∉ Metric.ball z r, fn n x = 0 := fun x hx ↦ by
      simp [fn, hf_supp x hx, smoothCutoff_zero]
    have hsc := saloffCoste_sobolev_ball_of_doubling_poincare hr hν hCD hCL hCP
      hμr_pos hμ6r_top hμ_pos h_doub h_vol hfn_cont hfn_nn hfn_supp hg_meas hg_nn hg_supp hg2_int
      (poincare_comp_smoothCutoff hCP (by positivity) hf_cont hf_nn hg_nn hg_supp hg_int hf_diff)
    have hfn2_int : IntegrableOn (fun y ↦ fn n y ^ 2) (Metric.ball z r) μ :=
      integrableOn_of_le_const hμr_top ((hfn_cont.pow 2).aestronglyMeasurable)
        (fun y ↦ sq_nonneg _)
        (fun y ↦ pow_le_pow_left₀ (hfn_nn y) (smoothCutoff_le_two_mul (by positivity) (hf_nn y)) 2)
    have hrhs_le :
        ⨍ y in Metric.ball z r, (g y ^ 2 + r ^ (-2 : ℝ) * fn n y ^ 2) ∂μ ≤
          ⨍ y in Metric.ball z r, (g y ^ 2 + r ^ (-2 : ℝ) * f y ^ 2) ∂μ :=
      setAverage_mono_ae (hg2_int.add (hfn2_int.const_mul (r ^ (-2 : ℝ))))
        (hg2_int.add (hf2_int.const_mul (r ^ (-2 : ℝ)))) fun y ↦ add_le_add_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hfn_nn y) (smoothCutoff_le_self (hf_nn y)) 2) (by positivity)) _
    have h1 : (⨍ y in Metric.ball z r, fn n y ^ q ∂μ) ^ ((ν - 2) / ν) ≤ RHS :=
      hsc.trans (mul_le_mul_of_nonneg_left hrhs_le (mul_nonneg hCsc_pos.le (sq_nonneg r)))
    have hν_exp : 0 ≤ ν / (ν - 2) := div_nonneg (by linarith) hν2.le
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (setAverage_nonneg_of_nonneg_on measurableSet_ball fun y _ ↦
        Real.rpow_nonneg (hfn_nn y) q) _) h1 hν_exp
    rwa [← Real.rpow_mul (setAverage_nonneg_of_nonneg_on measurableSet_ball fun y _ ↦
        Real.rpow_nonneg (hfn_nn y) q),
      show ((ν - 2) / ν) * (ν / (ν - 2)) = 1 by field_simp [(by linarith : ν ≠ 0), hν2.ne'],
      Real.rpow_one] at hpow
  have hfn_int : ∀ n, IntegrableOn (fun y ↦ fn n y ^ q) (Metric.ball z r) μ := fun n ↦
    integrableOn_of_le_const hμr_top
      ((((smoothCutoff_contDiff (n + 1 : ℝ)).continuous.comp hf_cont).rpow_const
        fun _ ↦ Or.inr hq_pos.le).aestronglyMeasurable)
      (fun x ↦ Real.rpow_nonneg (smoothCutoff_nonneg (hf_nn x)) q)
      (fun x ↦ Real.rpow_le_rpow (smoothCutoff_nonneg (hf_nn x))
        (smoothCutoff_le_two_mul (by positivity) (hf_nn x)) hq_pos.le)
  have hmono : ∀ x, Monotone (fun n ↦ ENNReal.ofReal (fn n x ^ q)) := fun x a b hab ↦
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (smoothCutoff_nonneg (hf_nn x))
      (smoothCutoff_mono_param (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hab 1) (hf_nn x)) hq_pos.le)
  have htend : ∀ x, Tendsto (fun n ↦ ENNReal.ofReal (fn n x ^ q)) atTop
      (𝓝 (ENNReal.ofReal (f x ^ q))) := fun x ↦ by
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge (f x)
    refine tendsto_atTop_of_eventually_const (i₀ := N₁) fun n hn ↦ ?_
    congr 2; exact smoothCutoff_eq_self (by positivity) (hf_nn x)
      (hN₁.trans (by exact_mod_cast Nat.le_succ_of_le hn))
  have hlint_le : ∫⁻ x in Metric.ball z r, ENNReal.ofReal (f x ^ q) ∂μ ≤
      ENNReal.ofReal (RHS ^ (ν / (ν - 2)) * μ.real (Metric.ball z r)) := by
    refine le_of_tendsto (lintegral_tendsto_of_tendsto_of_monotone
      (μ := μ.restrict (Metric.ball z r))
      (fun n ↦ (hfn_int n).aemeasurable.ennreal_ofReal) (Filter.Eventually.of_forall hmono)
      (Filter.Eventually.of_forall htend)) (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hfn_int n)
      (Filter.Eventually.of_forall fun y ↦ Real.rpow_nonneg (smoothCutoff_nonneg (hf_nn y)) q)]
    have hm := mul_le_mul_of_nonneg_left (hfn_bound n) hμr_pos.le
    rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ hμr_pos.ne', mul_comm] at hm
    exact ENNReal.ofReal_le_ofReal hm
  have hfq_int : IntegrableOn (fun y ↦ f y ^ q) (Metric.ball z r) μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      ((hf_cont.rpow_const fun _ ↦ Or.inr hq_pos.le).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ Real.rpow_nonneg (hf_nn y) q)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint_le)
  have hint_le : ∫ y in Metric.ball z r, f y ^ q ∂μ ≤
      RHS ^ (ν / (ν - 2)) * μ.real (Metric.ball z r) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hRHS_nn _) hμr_pos.le),
      ofReal_integral_eq_lintegral_ofReal hfq_int
        (Filter.Eventually.of_forall fun y ↦ Real.rpow_nonneg (hf_nn y) q)]
    exact hlint_le
  have havg_le : ⨍ y in Metric.ball z r, f y ^ q ∂μ ≤ RHS ^ (ν / (ν - 2)) := by
    rw [setAverage_eq, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hμr_pos.le)).trans_eq
      (by field_simp [hμr_pos.ne'])
  have hpow := Real.rpow_le_rpow
    (setAverage_nonneg_of_nonneg_on measurableSet_ball fun y _ ↦ Real.rpow_nonneg (hf_nn y) q)
    havg_le (show 0 ≤ (ν - 2) / ν from div_nonneg hν2.le (by linarith))
  refine ⟨hfq_int, ?_⟩
  rwa [← Real.rpow_mul hRHS_nn,
    show (ν / (ν - 2)) * ((ν - 2) / ν) = 1 by field_simp [hν2.ne', (by linarith : ν ≠ 0)],
    Real.rpow_one] at hpow

private lemma localVol_ball_shrink {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {z : X} {R r ν C_D C_L : ℝ}
    (hR : 0 < R) (hr_half : R / 2 < r) (hr_le : r ≤ R) (hν : 0 < ν) (hCL : 0 < C_L)
    (hμR_pos : 0 < μ.real (Metric.ball z R)) (hμ6R_top : μ (Metric.ball z (6 * R)) ≠ ⊤)
    (hμ_pos : ∀ x ∈ Metric.ball z (4 * R), ∀ ρ, 0 < ρ → ρ ≤ 2 * R → 0 < μ.real (Metric.ball x ρ))
    (h_doub : ∀ x ∈ Metric.ball z (4 * R), ∀ ρ, 0 < ρ → ρ ≤ 2 * R →
      μ.real (Metric.ball x (2 * ρ)) ≤ C_D * μ.real (Metric.ball x ρ))
    (h_vol : ∀ x ∈ Metric.ball z (2 * R), ∀ ρ, 0 < ρ → ρ ≤ 2 * R →
      C_L * (ρ / R) ^ ν * μ.real (Metric.ball z R) ≤ μ.real (Metric.ball x ρ)) :
    0 < μ.real (Metric.ball z r) ∧ μ (Metric.ball z (6 * r)) ≠ ⊤ ∧
      (∀ x ∈ Metric.ball z (4 * r), ∀ ρ, 0 < ρ → ρ ≤ 2 * r → 0 < μ.real (Metric.ball x ρ)) ∧
      (∀ x ∈ Metric.ball z (4 * r), ∀ ρ, 0 < ρ → ρ ≤ 2 * r →
        μ.real (Metric.ball x (2 * ρ)) ≤ C_D * μ.real (Metric.ball x ρ)) ∧
      (∀ x ∈ Metric.ball z (2 * r), ∀ ρ, 0 < ρ → ρ ≤ 2 * r →
        (C_L / 2 ^ ν) * (ρ / r) ^ ν * μ.real (Metric.ball z r) ≤ μ.real (Metric.ball x ρ)) := by
  have hr_pos : 0 < r := lt_trans (half_pos hR) hr_half
  have hμR_top : μ (Metric.ball z R) ≠ ⊤ := (measure_ball_ne_zero_and_ne_top hμR_pos).2
  refine ⟨hμ_pos z (Metric.mem_ball_self (by linarith)) r hr_pos (by linarith),
    ne_top_of_le_ne_top hμ6R_top (measure_mono (Metric.ball_subset_ball (by linarith))),
    fun x hx ρ hρ_pos hρ_le ↦
      hμ_pos x (Metric.ball_subset_ball (by linarith) hx) ρ hρ_pos (by linarith),
    fun x hx ρ hρ_pos hρ_le ↦
      h_doub x (Metric.ball_subset_ball (by linarith) hx) ρ hρ_pos (by linarith),
    fun x hx ρ hρ_pos hρ_le ↦ ?_⟩
  have hx2 : x ∈ Metric.ball z (2 * R) := Metric.ball_subset_ball (by linarith) hx
  have hμr_le_R : μ.real (Metric.ball z r) ≤ μ.real (Metric.ball z R) :=
    ENNReal.toReal_mono hμR_top (measure_mono (Metric.ball_subset_ball hr_le))
  have hrat_le : (ρ / r) ^ ν ≤ (2 : ℝ) ^ ν * (ρ / R) ^ ν := by
    have h1 : ρ / r ≤ 2 * (ρ / R) := by
      rw [div_le_iff₀ hr_pos]
      calc ρ ≤ ρ * (2 * r / R) :=
            le_mul_of_one_le_right hρ_pos.le ((one_le_div hR).mpr (by linarith))
        _ = 2 * (ρ / R) * r := by ring
    calc (ρ / r) ^ ν ≤ (2 * (ρ / R)) ^ ν :=
          Real.rpow_le_rpow (div_nonneg hρ_pos.le hr_pos.le) h1 hν.le
      _ = (2 : ℝ) ^ ν * (ρ / R) ^ ν := Real.mul_rpow (by norm_num) (div_nonneg hρ_pos.le hR.le)
  have hbase : (C_L / 2 ^ ν) * (ρ / r) ^ ν * μ.real (Metric.ball z r) ≤
      C_L * (ρ / R) ^ ν * μ.real (Metric.ball z R) := by
    calc (C_L / 2 ^ ν) * (ρ / r) ^ ν * μ.real (Metric.ball z r)
        ≤ (C_L / 2 ^ ν) * ((2 : ℝ) ^ ν * (ρ / R) ^ ν) * μ.real (Metric.ball z r) := by
          refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
          exact mul_le_mul_of_nonneg_left hrat_le (div_nonneg hCL.le (by positivity))
      _ ≤ (C_L / 2 ^ ν) * ((2 : ℝ) ^ ν * (ρ / R) ^ ν) * μ.real (Metric.ball z R) :=
          mul_le_mul_of_nonneg_left hμr_le_R (by positivity)
      _ = C_L * (ρ / R) ^ ν * μ.real (Metric.ball z R) := by
          field_simp [(Real.rpow_pos_of_pos two_pos ν).ne']
  exact hbase.trans (h_vol x hx2 ρ hρ_pos (by linarith))

end StepHelpers

/-! ### 4. Single-Step Moser Iteration (`prop:moser-step`) -/

section MoserStep

private lemma moser_step_algebra {R C_0 m A β C_sc U G2 F2 : ℝ} {k : ℕ}
    (hR : 0 < R) (hC0 : 0 ≤ C_0) (hm : 0 ≤ m) (hA : 0 ≤ A) (hβ : 0 < β) (hCsc : 0 ≤ C_sc)
    (hU : 0 ≤ U) (hF2 : F2 ≤ U)
    (hG2 : G2 ≤ C_0 * (1 + β) ^ m *
      (A + (moserRadiusSeq R k - moserRadiusSeq R (k + 1)) ^ (-2 : ℝ)) * U) :
    C_sc * (moserRadiusSeq R k ^ 2 * G2 + F2) ≤
      C_sc * (16 * C_0 + 1) * (1 + β) ^ m * (1 + A * R ^ 2) * (4 : ℝ) ^ k * U := by
  set r₁ := moserRadiusSeq R k
  set r₂ := moserRadiusSeq R (k + 1)
  have hr₁_pos : 0 < r₁ := moserRadiusSeq_pos hR k
  have hr₁_le : r₁ ≤ R := moserRadiusSeq_le hR.le k
  have hgeom_rad : r₁ ^ 2 * (A + (r₁ - r₂) ^ (-2 : ℝ)) ≤ 16 * (1 + A * R ^ 2) * (4 : ℝ) ^ k := by
    have hr12_le : r₁ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr₁_pos.le hr₁_le 2
    have hdiff : r₁ - r₂ = R / (2 : ℝ) ^ (k + 2) := moserRadiusSeq_sub_succ R k
    have hpow2 : ((2 : ℝ) ^ (k + 2)) ^ 2 = 16 * (4 : ℝ) ^ k := by
      calc ((2 : ℝ) ^ (k + 2)) ^ 2 = (4 * (2 : ℝ) ^ k) ^ 2 := by rw [pow_add]; ring
        _ = 16 * ((2 : ℝ) ^ 2) ^ k := by rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
        _ = 16 * (4 : ℝ) ^ k := by norm_num
    have hinv_diff : R ^ 2 * (R / (2 : ℝ) ^ (k + 2)) ^ (-2 : ℝ) = 16 * (4 : ℝ) ^ k := by
      have hpos : 0 < R / (2 : ℝ) ^ (k + 2) := div_pos hR (by positivity)
      rw [Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        div_pow, inv_div, mul_div_cancel₀ _ (pow_pos hR 2).ne']
      simpa using hpow2
    have h1_le : (1 : ℝ) ≤ 16 * (4 : ℝ) ^ k := by
      have : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith
    have hdiff_pos : 0 < r₁ - r₂ := by rw [hdiff]; positivity
    calc r₁ ^ 2 * (A + (r₁ - r₂) ^ (-2 : ℝ))
        ≤ R ^ 2 * (A + (r₁ - r₂) ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hr12_le (add_nonneg hA (Real.rpow_nonneg hdiff_pos.le _))
      _ = A * R ^ 2 + R ^ 2 * (R / (2 : ℝ) ^ (k + 2)) ^ (-2 : ℝ) := by rw [hdiff]; ring
      _ = A * R ^ 2 + 16 * (4 : ℝ) ^ k := by rw [hinv_diff]
      _ ≤ A * R ^ 2 * (16 * (4 : ℝ) ^ k) + 16 * (4 : ℝ) ^ k :=
          add_le_add (le_mul_of_one_le_right (mul_nonneg hA (sq_nonneg R)) h1_le) le_rfl
      _ = 16 * (1 + A * R ^ 2) * (4 : ℝ) ^ k := by ring
  have h_one_le : (1 : ℝ) ≤ (1 + β) ^ m * (1 + A * R ^ 2) * (4 : ℝ) ^ k :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by linarith) hm) (by nlinarith [sq_nonneg R])) (one_le_pow₀ (by norm_num))
  calc C_sc * (r₁ ^ 2 * G2 + F2)
      ≤ C_sc * (r₁ ^ 2 * (C_0 * (1 + β) ^ m * (A + (r₁ - r₂) ^ (-2 : ℝ)) * U) + U) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hG2 (sq_nonneg r₁)) hF2) hCsc
    _ = C_sc * (C_0 * (1 + β) ^ m * (r₁ ^ 2 * (A + (r₁ - r₂) ^ (-2 : ℝ))) + 1) * U := by ring
    _ ≤ C_sc * (C_0 * (1 + β) ^ m * (16 * (1 + A * R ^ 2) * (4 : ℝ) ^ k) + 1) * U := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hCsc) hU
        exact mul_le_mul_of_nonneg_left hgeom_rad
          (mul_nonneg hC0 (Real.rpow_nonneg (by linarith) m))
    _ ≤ C_sc * (16 * C_0 * ((1 + β) ^ m * (1 + A * R ^ 2) * (4 : ℝ) ^ k) +
          1 * ((1 + β) ^ m * (1 + A * R ^ 2) * (4 : ℝ) ^ k)) * U := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCsc) hU
        have heq : C_0 * (1 + β) ^ m * (16 * (1 + A * R ^ 2) * (4 : ℝ) ^ k) =
            16 * C_0 * ((1 + β) ^ m * (1 + A * R ^ 2) * (4 : ℝ) ^ k) := by ring
        rw [heq, one_mul]
        exact add_le_add le_rfl h_one_le
    _ = C_sc * (16 * C_0 + 1) * (1 + β) ^ m * (1 + A * R ^ 2) * (4 : ℝ) ^ k * U := by ring

/-- Single-step Moser iteration estimate on nested dyadic balls
`Metric.ball z (moserRadiusSeq R (k + 1)) ⊆ Metric.ball z (moserRadiusSeq R k)`.
Given a cutoff `η` equal to `1` on the inner ball and vanishing outside the outer ball, a
nonnegative gradient proxy `g` for `η * u ^ (β_k / 2)` satisfying the `(1, 1)`-Poincaré and
Caccioppoli bounds on the outer ball, Saloff-Coste's Sobolev inequality propagates integrability of
`u ^ β_{k+1}` to the inner ball and bounds its `L^{β_{k+1}}`-average by a quantitative multiple of
the `L^{β_k}`-average on the outer ball. -/
theorem moser_iteration_step {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {z : X} {R ν C_D C_L C_P C_0 m A q₀ : ℝ} (k : ℕ)
    (hR : 0 < R) (hν : 2 < ν) (hCD : 1 ≤ C_D) (hCL : 0 < C_L) (hCP : 0 < C_P)
    (hC0 : 0 ≤ C_0) (hm : 0 ≤ m) (hA : 0 ≤ A) (hq₀ : 0 < q₀)
    (hμR_pos : 0 < μ.real (Metric.ball z R)) (hμ6R_top : μ (Metric.ball z (6 * R)) ≠ ⊤)
    (hμ_pos : ∀ x ∈ Metric.ball z (4 * R), ∀ r, 0 < r → r ≤ 2 * R → 0 < μ.real (Metric.ball x r))
    (h_doub : ∀ x ∈ Metric.ball z (4 * R), ∀ r, 0 < r → r ≤ 2 * R →
      μ.real (Metric.ball x (2 * r)) ≤ C_D * μ.real (Metric.ball x r))
    (h_vol : ∀ x ∈ Metric.ball z (2 * R), ∀ r, 0 < r → r ≤ 2 * R →
      C_L * (r / R) ^ ν * μ.real (Metric.ball z R) ≤ μ.real (Metric.ball x r))
    {u η g : X → ℝ}
    (hu_nn : ∀ x ∈ Metric.ball z (moserRadiusSeq R k), 0 ≤ u x)
    (hu_int : IntegrableOn (fun x ↦ u x ^ moserExponentSeq q₀ (ν / (ν - 2)) k)
      (Metric.ball z (moserRadiusSeq R k)) μ)
    (hη_nn : ∀ x, 0 ≤ η x) (hη_le : ∀ x, η x ≤ 1)
    (hη_one : ∀ x ∈ Metric.ball z (moserRadiusSeq R (k + 1)), η x = 1)
    (hη_supp : ∀ x ∉ Metric.ball z (moserRadiusSeq R k), η x = 0)
    (hf_cont : Continuous (fun x ↦ η x * u x ^ (moserExponentSeq q₀ (ν / (ν - 2)) k / 2)))
    (hg_nn : ∀ x, 0 ≤ g x) (hg_supp : ∀ x ∉ Metric.ball z (moserRadiusSeq R k), g x = 0)
    (hg2_int : IntegrableOn (fun x ↦ g x ^ 2) (Metric.ball z (moserRadiusSeq R k)) μ)
    (hf_diff : ∀ T : ℝ → ℝ, ContDiff ℝ 1 T → (∀ t, 0 ≤ deriv T t) → T 0 = 0 →
      ∀ x ∈ Metric.ball z (moserRadiusSeq R k),
      ∀ r, 0 < r → r ≤ 2 * moserRadiusSeq R k →
        ⨍ y in Metric.ball x r,
          |T (η y * u y ^ (moserExponentSeq q₀ (ν / (ν - 2)) k / 2)) -
            ⨍ w in Metric.ball x r,
              T (η w * u w ^ (moserExponentSeq q₀ (ν / (ν - 2)) k / 2)) ∂μ| ∂μ ≤
          C_P * r * ⨍ y in Metric.ball x (2 * r),
            deriv T (η y * u y ^ (moserExponentSeq q₀ (ν / (ν - 2)) k / 2)) * g y ∂μ)
    (h_cacc : ⨍ y in Metric.ball z (moserRadiusSeq R k), g y ^ 2 ∂μ ≤
      C_0 * (1 + moserExponentSeq q₀ (ν / (ν - 2)) k) ^ m *
        (A + (moserRadiusSeq R k - moserRadiusSeq R (k + 1)) ^ (-2 : ℝ)) *
        ⨍ y in Metric.ball z (moserRadiusSeq R k),
          u y ^ moserExponentSeq q₀ (ν / (ν - 2)) k ∂μ) :
    IntegrableOn (fun y ↦ u y ^ moserExponentSeq q₀ (ν / (ν - 2)) (k + 1))
      (Metric.ball z (moserRadiusSeq R (k + 1))) μ ∧
    (⨍ y in Metric.ball z (moserRadiusSeq R (k + 1)),
      u y ^ moserExponentSeq q₀ (ν / (ν - 2)) (k + 1) ∂μ) ^
      (1 / moserExponentSeq q₀ (ν / (ν - 2)) (k + 1)) ≤
    (C_D * saloffCosteSobolevConst ν C_D (C_L / 2 ^ ν) C_P * (16 * C_0 + 1) *
      (1 + moserExponentSeq q₀ (ν / (ν - 2)) k) ^ m * (1 + A * R ^ 2) * (4 : ℝ) ^ k) ^
      (1 / moserExponentSeq q₀ (ν / (ν - 2)) k) *
    (⨍ y in Metric.ball z (moserRadiusSeq R k),
      u y ^ moserExponentSeq q₀ (ν / (ν - 2)) k ∂μ) ^
      (1 / moserExponentSeq q₀ (ν / (ν - 2)) k) := by
  have : OpensMeasurableSpace X := BorelSpace.opensMeasurable
  set χ : ℝ := ν / (ν - 2)
  set r₁ : ℝ := moserRadiusSeq R k
  set r₂ : ℝ := moserRadiusSeq R (k + 1)
  set β : ℝ := moserExponentSeq q₀ χ k
  set β₁ : ℝ := moserExponentSeq q₀ χ (k + 1)
  have hν2 : 0 < ν - 2 := by linarith
  have hχ1 : 1 < χ := (one_lt_div hν2).mpr (by linarith)
  have hχ0 : 0 < χ := zero_lt_one.trans hχ1
  have hβ_pos : 0 < β := moserExponentSeq_pos hq₀ hχ0 k
  have hr₁_pos : 0 < r₁ := moserRadiusSeq_pos hR k
  have hr₂_pos : 0 < r₂ := moserRadiusSeq_pos hR (k + 1)
  have hsub_ball : Metric.ball z r₂ ⊆ Metric.ball z r₁ :=
    Metric.ball_subset_ball (moserRadiusSeq_strictAnti hR (Nat.lt_succ_self k)).le
  obtain ⟨hμr₁_pos, hμ6r₁_top, hμ_pos_r₁, h_doub_r₁, h_vol_r₁⟩ := localVol_ball_shrink hR
    (moserRadiusSeq_half_lt hR k) (moserRadiusSeq_le hR.le k) (by linarith) hCL hμR_pos hμ6R_top
    hμ_pos h_doub h_vol
  let f : X → ℝ := fun x ↦ η x * u x ^ (β / 2)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ by
    by_cases hx : x ∈ Metric.ball z r₁
    · exact mul_nonneg (hη_nn x) (Real.rpow_nonneg (hu_nn x hx) _)
    · simp [f, hη_supp x hx]
  have hf_supp : ∀ x ∉ Metric.ball z r₁, f x = 0 := fun x hx ↦ by simp [f, hη_supp x hx]
  have hf2_le_u : ∀ x ∈ Metric.ball z r₁, f x ^ 2 ≤ u x ^ β := fun x hx ↦ by
    have hη_sq : η x ^ 2 ≤ 1 := by have := hη_nn x; have := hη_le x; nlinarith
    have hu_sq : (u x ^ (β / 2)) ^ 2 = u x ^ β := by
      rw [← Real.rpow_natCast (u x ^ (β / 2)) 2, ← Real.rpow_mul (hu_nn x hx)]; congr 1; ring
    calc f x ^ 2 = η x ^ 2 * (u x ^ (β / 2)) ^ 2 := by dsimp [f]; ring
      _ ≤ 1 * u x ^ β := mul_le_mul hη_sq hu_sq.le (sq_nonneg _) zero_le_one
      _ = u x ^ β := one_mul _
  have hf2_int : IntegrableOn (fun x ↦ f x ^ 2) (Metric.ball z r₁) μ :=
    Integrable.mono' hu_int ((hf_cont.pow 2).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hf2_le_u x hx)
  obtain ⟨hfq_int, hsob⟩ := saloffCoste_integrable_and_sobolev_of_poincare hr₁_pos hν hCD
    (div_pos hCL (Real.rpow_pos_of_pos two_pos ν)) hCP hμr₁_pos hμ6r₁_top hμ_pos_r₁ h_doub_r₁
    h_vol_r₁ hf_cont hf_nn hf_supp hf2_int hg_nn hg_supp hg2_int hf_diff
  have hfq_inner : ∀ y ∈ Metric.ball z r₂, f y ^ (2 * ν / (ν - 2)) = u y ^ β₁ := fun y hy ↦ by
    have hu_y : 0 ≤ u y := hu_nn y (hsub_ball hy)
    rw [show 2 * ν / (ν - 2) = 2 * χ by dsimp [χ]; ring]
    dsimp [f]; rw [hη_one y hy, one_mul, ← Real.rpow_mul hu_y]
    congr 1; rw [show β₁ = χ * β from moserExponentSeq_succ q₀ χ k]; ring
  have huβ₁_int : IntegrableOn (fun y ↦ u y ^ β₁) (Metric.ball z r₂) μ :=
    (hfq_int.mono_set hsub_ball).congr_fun (fun y hy ↦ hfq_inner y hy) measurableSet_ball
  refine ⟨huβ₁_int, ?_⟩
  have hμr₂_pos : 0 < μ.real (Metric.ball z r₂) := hμ_pos z (Metric.mem_ball_self (by linarith))
    r₂ hr₂_pos (by linarith [moserRadiusSeq_le hR.le (k + 1)])
  have hμ_doub_step : μ.real (Metric.ball z r₁) ≤ C_D * μ.real (Metric.ball z r₂) := by
    have hμ2r₂_top : μ (Metric.ball z (2 * r₂)) ≠ ⊤ := ne_top_of_le_ne_top hμ6R_top
      (measure_mono (Metric.ball_subset_ball (by linarith [moserRadiusSeq_le hR.le (k + 1)])))
    exact (ENNReal.toReal_mono hμ2r₂_top (measure_mono (Metric.ball_subset_ball
      (moserRadiusSeq_lt_two_mul_succ hR k).le))).trans
      (h_doub z (Metric.mem_ball_self (by linarith)) r₂ hr₂_pos
        (by linarith [moserRadiusSeq_le hR.le (k + 1)]))
  have havg_inner_le :
      ⨍ y in Metric.ball z r₂, u y ^ β₁ ∂μ ≤
        C_D * ⨍ y in Metric.ball z r₁, f y ^ (2 * ν / (ν - 2)) ∂μ := by
    have hint_le : ∫ y in Metric.ball z r₂, u y ^ β₁ ∂μ ≤
        ∫ y in Metric.ball z r₁, f y ^ (2 * ν / (ν - 2)) ∂μ :=
      (setIntegral_congr_fun measurableSet_ball fun y hy ↦ (hfq_inner y hy).symm).trans_le
        (setIntegral_mono_set hfq_int
          (Filter.Eventually.of_forall fun y ↦ Real.rpow_nonneg (hf_nn y) _)
          hsub_ball.eventuallySubset)
    have hinv_le : (μ.real (Metric.ball z r₂))⁻¹ ≤ C_D * (μ.real (Metric.ball z r₁))⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hμr₂_pos]
      calc (1 : ℝ) = (μ.real (Metric.ball z r₁))⁻¹ * μ.real (Metric.ball z r₁) :=
            (inv_mul_cancel₀ hμr₁_pos.ne').symm
        _ ≤ (μ.real (Metric.ball z r₁))⁻¹ * (C_D * μ.real (Metric.ball z r₂)) := by gcongr
        _ = C_D * (μ.real (Metric.ball z r₁))⁻¹ * μ.real (Metric.ball z r₂) := by ring
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    calc (μ.real (Metric.ball z r₂))⁻¹ * ∫ y in Metric.ball z r₂, u y ^ β₁ ∂μ
        ≤ (μ.real (Metric.ball z r₂))⁻¹ *
            ∫ y in Metric.ball z r₁, f y ^ (2 * ν / (ν - 2)) ∂μ :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hμr₂_pos.le)
      _ ≤ (C_D * (μ.real (Metric.ball z r₁))⁻¹) *
            ∫ y in Metric.ball z r₁, f y ^ (2 * ν / (ν - 2)) ∂μ :=
          mul_le_mul_of_nonneg_right hinv_le
            (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (hf_nn _) _)
      _ = C_D * ((μ.real (Metric.ball z r₁))⁻¹ *
            ∫ y in Metric.ball z r₁, f y ^ (2 * ν / (ν - 2)) ∂μ) := by ring
  set U := ⨍ y in Metric.ball z r₁, u y ^ β ∂μ
  have hU_nn : 0 ≤ U := setAverage_nonneg_of_nonneg_on measurableSet_ball
    fun y hy ↦ Real.rpow_nonneg (hu_nn y hy) _
  have hrhs_split :
      r₁ ^ 2 * ⨍ y in Metric.ball z r₁, (g y ^ 2 + r₁ ^ (-2 : ℝ) * f y ^ 2) ∂μ =
        r₁ ^ 2 * ⨍ y in Metric.ball z r₁, g y ^ 2 ∂μ + ⨍ y in Metric.ball z r₁, f y ^ 2 ∂μ := by
    have hr12 : r₁ ^ 2 * r₁ ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_natCast r₁ 2, ← Real.rpow_add hr₁_pos]; norm_num
    rw [setAverage_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      integral_add hg2_int (hf2_int.const_mul _), integral_const_mul]
    calc r₁ ^ 2 * ((μ.real (Metric.ball z r₁))⁻¹ *
            (∫ y in Metric.ball z r₁, g y ^ 2 ∂μ +
              r₁ ^ (-2 : ℝ) * ∫ y in Metric.ball z r₁, f y ^ 2 ∂μ))
        = r₁ ^ 2 * ((μ.real (Metric.ball z r₁))⁻¹ * ∫ y in Metric.ball z r₁, g y ^ 2 ∂μ) +
            (r₁ ^ 2 * r₁ ^ (-2 : ℝ)) *
              ((μ.real (Metric.ball z r₁))⁻¹ * ∫ y in Metric.ball z r₁, f y ^ 2 ∂μ) := by ring
      _ = r₁ ^ 2 * ((μ.real (Metric.ball z r₁))⁻¹ * ∫ y in Metric.ball z r₁, g y ^ 2 ∂μ) +
            (μ.real (Metric.ball z r₁))⁻¹ * ∫ y in Metric.ball z r₁, f y ^ 2 ∂μ := by
          rw [hr12, one_mul]
  set C_sc : ℝ := saloffCosteSobolevConst ν C_D (C_L / 2 ^ ν) C_P
  have hCsc_pos : 0 < C_sc := saloffCosteSobolevConst_pos ν C_D (C_L / 2 ^ ν) C_P
  have hsob_bound :
      (⨍ y in Metric.ball z r₁, f y ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) ≤
        C_sc * (16 * C_0 + 1) * (1 + β) ^ m * (1 + A * R ^ 2) * (4 : ℝ) ^ k * U :=
    (hsob.trans_eq (by rw [mul_assoc, hrhs_split])).trans
      (moser_step_algebra hR hC0 hm hA hβ_pos hCsc_pos.le hU_nn
        (setAverage_mono_on measurableSet_ball hf2_int hu_int hf2_le_u) h_cacc)
  have hCD_pow : C_D ^ ((ν - 2) / ν) ≤ C_D :=
    (Real.rpow_le_rpow_of_exponent_le hCD ((div_le_one (by linarith)).mpr (by linarith))).trans_eq
      (Real.rpow_one C_D)
  have huβ₁_avg_nn : 0 ≤ ⨍ y in Metric.ball z r₂, u y ^ β₁ ∂μ :=
    setAverage_nonneg_of_nonneg_on measurableSet_ball
      fun y hy ↦ Real.rpow_nonneg (hu_nn y (hsub_ball hy)) _
  have hfq_avg_nn : 0 ≤ ⨍ y in Metric.ball z r₁, f y ^ (2 * ν / (ν - 2)) ∂μ :=
    setAverage_nonneg_of_nonneg_on measurableSet_ball fun y _ ↦ Real.rpow_nonneg (hf_nn y) _
  have hinner_rpow :
      (⨍ y in Metric.ball z r₂, u y ^ β₁ ∂μ) ^ ((ν - 2) / ν) ≤
        (C_D * C_sc * (16 * C_0 + 1) * (1 + β) ^ m * (1 + A * R ^ 2) * (4 : ℝ) ^ k) * U := by
    calc (⨍ y in Metric.ball z r₂, u y ^ β₁ ∂μ) ^ ((ν - 2) / ν)
        ≤ (C_D * ⨍ y in Metric.ball z r₁, f y ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) :=
          Real.rpow_le_rpow huβ₁_avg_nn havg_inner_le (div_nonneg hν2.le (by linarith))
      _ = C_D ^ ((ν - 2) / ν) *
            (⨍ y in Metric.ball z r₁, f y ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) :=
          Real.mul_rpow (by linarith) hfq_avg_nn
      _ ≤ C_D * (C_sc * (16 * C_0 + 1) * (1 + β) ^ m * (1 + A * R ^ 2) * (4 : ℝ) ^ k * U) :=
          mul_le_mul hCD_pow hsob_bound (Real.rpow_nonneg hfq_avg_nn _) (by linarith)
      _ = (C_D * C_sc * (16 * C_0 + 1) * (1 + β) ^ m * (1 + A * R ^ 2) * (4 : ℝ) ^ k) * U := by
          ring
  have hK_nn : 0 ≤ C_D * C_sc * (16 * C_0 + 1) * (1 + β) ^ m * (1 + A * R ^ 2) * (4 : ℝ) ^ k := by
    have : 0 ≤ (1 + β) ^ m := Real.rpow_nonneg (by linarith) m
    have : 0 ≤ 1 + A * R ^ 2 := by positivity
    positivity
  have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg huβ₁_avg_nn _) hinner_rpow
    (div_nonneg zero_le_one hβ_pos.le)
  rw [← Real.rpow_mul huβ₁_avg_nn, Real.mul_rpow hK_nn hU_nn] at hfinal
  have hexp : ((ν - 2) / ν) * (1 / β) = 1 / β₁ := by
    rw [show β₁ = χ * β from moserExponentSeq_succ q₀ χ k]; dsimp [χ]
    field_simp [hν2.ne', (by linarith : ν ≠ 0), hβ_pos.ne']
  rwa [hexp] at hfinal

end MoserStep

/-! ### 5. Full $L^{q_0} \to L^\infty$ Moser Iteration (`thm:moser-sup-le-lavg`) -/

section MoserSup

private lemma moser_sup_pointwise_of_unif {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {z : X} {R q₀ χ M : ℝ}
    (hR : 0 < R) (hq₀ : 0 < q₀) (hχ1 : 1 < χ) (hM_nn : 0 ≤ M)
    (hμR_pos : 0 < μ.real (Metric.ball z R))
    (hμ_pos : ∀ x ∈ Metric.ball z (4 * R), ∀ r, 0 < r → r ≤ 2 * R → 0 < μ.real (Metric.ball x r))
    {u : X → ℝ} (hu_cont : ContinuousOn u (Metric.ball z R))
    (hu_nn : ∀ x ∈ Metric.ball z R, 0 ≤ u x)
    (h_unif : ∀ n : ℕ,
      IntegrableOn (fun y ↦ u y ^ moserExponentSeq q₀ χ n) (Metric.ball z (moserRadiusSeq R n)) μ ∧
      (⨍ y in Metric.ball z (moserRadiusSeq R n),
        u y ^ moserExponentSeq q₀ χ n ∂μ) ^ (1 / moserExponentSeq q₀ χ n) ≤ M) :
    ∀ y ∈ Metric.ball z (R / 2), u y ≤ M := by
  have hχ0 : 0 < χ := zero_lt_one.trans hχ1
  intro y hy
  by_contra hgt
  push Not at hgt
  set t : ℝ := (M + u y) / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have ht_lt : t < u y := by dsimp [t]; linarith
  have hu_at : ContinuousAt u y :=
    hu_cont.continuousAt (isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hy))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hu_at (u y - t) (sub_pos.mpr ht_lt)
  set δ₀ : ℝ := min δ (R / 2 - dist y z)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ_pos (sub_pos.mpr (Metric.mem_ball.mp hy))
  have hδ₀_le : δ₀ ≤ 2 * R := by
    have : 0 ≤ dist y z := dist_nonneg
    linarith [min_le_right δ (R / 2 - dist y z)]
  have hball_sub_half : Metric.ball y δ₀ ⊆ Metric.ball z (R / 2) := fun x hx ↦ by
    rw [Metric.mem_ball] at hx ⊢
    calc dist x z ≤ dist x y + dist y z := dist_triangle x y z
      _ < δ₀ + dist y z := by linarith
      _ ≤ (R / 2 - dist y z) + dist y z := add_le_add (min_le_right _ _) le_rfl
      _ = R / 2 := by ring
  have hμδ_pos : 0 < μ.real (Metric.ball y δ₀) :=
    hμ_pos y (Metric.ball_subset_ball (by linarith) hy) δ₀ hδ₀_pos hδ₀_le
  set c : ℝ := μ.real (Metric.ball y δ₀) / μ.real (Metric.ball z R)
  have hc_pos : 0 < c := div_pos hμδ_pos hμR_pos
  have hμR_top : μ (Metric.ball z R) ≠ ⊤ := (measure_ball_ne_zero_and_ne_top hμR_pos).2
  have h_lower : ∀ n : ℕ, t * c ^ (1 / moserExponentSeq q₀ χ n) ≤ M := fun n ↦ by
    obtain ⟨hn_int, hn_le⟩ := h_unif n
    have hβ_pos : 0 < moserExponentSeq q₀ χ n := moserExponentSeq_pos hq₀ hχ0 n
    have hsub_n : Metric.ball y δ₀ ⊆ Metric.ball z (moserRadiusSeq R n) :=
      hball_sub_half.trans (Metric.ball_subset_ball (moserRadiusSeq_half_lt hR n).le)
    have hsub_R : Metric.ball z (moserRadiusSeq R n) ⊆ Metric.ball z R :=
      Metric.ball_subset_ball (moserRadiusSeq_le hR.le n)
    have hμn_pos : 0 < μ.real (Metric.ball z (moserRadiusSeq R n)) :=
      hμ_pos z (Metric.mem_ball_self (by linarith)) (moserRadiusSeq R n)
        (moserRadiusSeq_pos hR n) (by linarith [moserRadiusSeq_le hR.le n])
    have hμn_le : μ.real (Metric.ball z (moserRadiusSeq R n)) ≤ μ.real (Metric.ball z R) :=
      ENNReal.toReal_mono hμR_top (measure_mono hsub_R)
    have hμδ_top : μ (Metric.ball y δ₀) ≠ ⊤ :=
      ne_top_of_le_ne_top hμR_top (measure_mono (hsub_n.trans hsub_R))
    have hpt : ∀ x ∈ Metric.ball y δ₀,
        t ^ moserExponentSeq q₀ χ n ≤ u x ^ moserExponentSeq q₀ χ n := fun x hx ↦ by
      have hux : t < u x := by
        have := abs_lt.mp (Real.dist_eq (u x) (u y) ▸
          hδ ((Metric.mem_ball.mp hx).trans_le (min_le_left _ _)))
        linarith
      exact Real.rpow_le_rpow ht_pos.le hux.le hβ_pos.le
    have hint_low : t ^ moserExponentSeq q₀ χ n * μ.real (Metric.ball y δ₀) ≤
        ∫ x in Metric.ball z (moserRadiusSeq R n), u x ^ moserExponentSeq q₀ χ n ∂μ := by
      calc t ^ moserExponentSeq q₀ χ n * μ.real (Metric.ball y δ₀)
          = ∫ _ in Metric.ball y δ₀, t ^ moserExponentSeq q₀ χ n ∂μ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in Metric.ball y δ₀, u x ^ moserExponentSeq q₀ χ n ∂μ :=
            setIntegral_mono_on (integrableOn_const hμδ_top) (hn_int.mono_set hsub_n)
              measurableSet_ball hpt
        _ ≤ ∫ x in Metric.ball z (moserRadiusSeq R n), u x ^ moserExponentSeq q₀ χ n ∂μ :=
            setIntegral_mono_set hn_int
              (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦
                Real.rpow_nonneg (hu_nn x (hsub_R hx)) _) hsub_n.eventuallySubset
    have havg_low : t ^ moserExponentSeq q₀ χ n * c ≤
        ⨍ x in Metric.ball z (moserRadiusSeq R n), u x ^ moserExponentSeq q₀ χ n ∂μ := by
      rw [setAverage_eq, smul_eq_mul]
      calc t ^ moserExponentSeq q₀ χ n * c
          = (μ.real (Metric.ball z R))⁻¹ *
              (t ^ moserExponentSeq q₀ χ n * μ.real (Metric.ball y δ₀)) := by dsimp [c]; ring
        _ ≤ (μ.real (Metric.ball z (moserRadiusSeq R n)))⁻¹ *
              (t ^ moserExponentSeq q₀ χ n * μ.real (Metric.ball y δ₀)) :=
            mul_le_mul_of_nonneg_right (inv_anti₀ hμn_pos hμn_le) (by positivity)
        _ ≤ (μ.real (Metric.ball z (moserRadiusSeq R n)))⁻¹ *
              ∫ x in Metric.ball z (moserRadiusSeq R n), u x ^ moserExponentSeq q₀ χ n ∂μ :=
            mul_le_mul_of_nonneg_left hint_low (inv_nonneg.mpr hμn_pos.le)
    have hrpow_low := Real.rpow_le_rpow (by positivity) havg_low (div_nonneg zero_le_one hβ_pos.le)
    have hlhs_eq : (t ^ moserExponentSeq q₀ χ n * c) ^ (1 / moserExponentSeq q₀ χ n) =
        t * c ^ (1 / moserExponentSeq q₀ χ n) := by
      rw [Real.mul_rpow (Real.rpow_nonneg ht_pos.le _) hc_pos.le, ← Real.rpow_mul ht_pos.le,
        mul_one_div_cancel hβ_pos.ne', Real.rpow_one]
    exact (hlhs_eq ▸ hrpow_low).trans hn_le
  have htend_inv : Tendsto (fun n : ℕ ↦ 1 / moserExponentSeq q₀ χ n) atTop (𝓝 0) := by
    have : (fun n : ℕ ↦ 1 / moserExponentSeq q₀ χ n) = (moserExponentSeq q₀ χ)⁻¹ :=
      funext fun n ↦ one_div _
    rw [this]; exact (tendsto_moserExponentSeq_atTop hq₀ hχ1).inv_tendsto_atTop
  have htend_c : Tendsto (fun n : ℕ ↦ t * c ^ (1 / moserExponentSeq q₀ χ n)) atTop (𝓝 t) := by
    have hlim := ((Real.continuousAt_const_rpow hc_pos.ne').tendsto.comp htend_inv).const_mul t
    simpa [Real.rpow_zero] using hlim
  have ht_le_M : t ≤ M := le_of_tendsto htend_c (Filter.Eventually.of_forall h_lower)
  dsimp [t] at ht_le_M; linarith

/-- Full $L^{q_0} \to L^\infty$ Moser iteration bound on a metric measure ball `Metric.ball z R`.
Under local ball positivity, finiteness, volume doubling `C_D ≥ 1`, relative volume lower bound of
homogeneous dimension `ν > 2`, and a sequence of cutoffs `η k` and gradient proxies `g k` for
`η k * u ^ (β_k / 2)` satisfying the `(1, 1)`-Poincaré and Caccioppoli estimates at each scale
`r_k = moserRadiusSeq R k`, every continuous nonnegative function `u` on `Metric.ball z R` with
`u ^ q₀` integrable on `Metric.ball z R` satisfies the pointwise supremum bound on
`Metric.ball z (R / 2)` with the scale-invariant `(1 + A * R ^ 2) ^ (ν / (2 * q₀))` factor. -/
theorem moser_sup_le_lavg {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {z : X} {R ν C_D C_L C_P C_0 m A q₀ : ℝ}
    (hR : 0 < R) (hν : 2 < ν) (hCD : 1 ≤ C_D) (hCL : 0 < C_L) (hCP : 0 < C_P)
    (hC0 : 0 ≤ C_0) (hm : 0 ≤ m) (hA : 0 ≤ A) (hq₀ : 0 < q₀)
    (hμR_pos : 0 < μ.real (Metric.ball z R)) (hμ6R_top : μ (Metric.ball z (6 * R)) ≠ ⊤)
    (hμ_pos : ∀ x ∈ Metric.ball z (4 * R), ∀ r, 0 < r → r ≤ 2 * R → 0 < μ.real (Metric.ball x r))
    (h_doub : ∀ x ∈ Metric.ball z (4 * R), ∀ r, 0 < r → r ≤ 2 * R →
      μ.real (Metric.ball x (2 * r)) ≤ C_D * μ.real (Metric.ball x r))
    (h_vol : ∀ x ∈ Metric.ball z (2 * R), ∀ r, 0 < r → r ≤ 2 * R →
      C_L * (r / R) ^ ν * μ.real (Metric.ball z R) ≤ μ.real (Metric.ball x r))
    {u : X → ℝ} (hu_cont : ContinuousOn u (Metric.ball z R))
    (hu_nn : ∀ x ∈ Metric.ball z R, 0 ≤ u x)
    (hu_int : IntegrableOn (fun x ↦ u x ^ q₀) (Metric.ball z R) μ)
    {η g : ℕ → X → ℝ}
    (hη_nn : ∀ k x, 0 ≤ η k x) (hη_le : ∀ k x, η k x ≤ 1)
    (hη_one : ∀ k, ∀ x ∈ Metric.ball z (moserRadiusSeq R (k + 1)), η k x = 1)
    (hη_supp : ∀ k, ∀ x ∉ Metric.ball z (moserRadiusSeq R k), η k x = 0)
    (hf_cont : ∀ k, Continuous (fun x ↦ η k x * u x ^ (moserExponentSeq q₀ (ν / (ν - 2)) k / 2)))
    (hg_nn : ∀ k x, 0 ≤ g k x)
    (hg_supp : ∀ k, ∀ x ∉ Metric.ball z (moserRadiusSeq R k), g k x = 0)
    (hg2_int : ∀ k, IntegrableOn (fun x ↦ g k x ^ 2) (Metric.ball z (moserRadiusSeq R k)) μ)
    (hf_diff : ∀ k, ∀ T : ℝ → ℝ, ContDiff ℝ 1 T → (∀ t, 0 ≤ deriv T t) → T 0 = 0 →
      ∀ x ∈ Metric.ball z (moserRadiusSeq R k),
      ∀ r, 0 < r → r ≤ 2 * moserRadiusSeq R k →
        ⨍ y in Metric.ball x r,
          |T (η k y * u y ^ (moserExponentSeq q₀ (ν / (ν - 2)) k / 2)) -
            ⨍ w in Metric.ball x r,
              T (η k w * u w ^ (moserExponentSeq q₀ (ν / (ν - 2)) k / 2)) ∂μ| ∂μ ≤
          C_P * r * ⨍ y in Metric.ball x (2 * r),
            deriv T (η k y * u y ^ (moserExponentSeq q₀ (ν / (ν - 2)) k / 2)) * g k y ∂μ)
    (h_cacc : ∀ k, ⨍ y in Metric.ball z (moserRadiusSeq R k), g k y ^ 2 ∂μ ≤
      C_0 * (1 + moserExponentSeq q₀ (ν / (ν - 2)) k) ^ m *
        (A + (moserRadiusSeq R k - moserRadiusSeq R (k + 1)) ^ (-2 : ℝ)) *
        ⨍ y in Metric.ball z (moserRadiusSeq R k),
          u y ^ moserExponentSeq q₀ (ν / (ν - 2)) k ∂μ) :
    ∀ y ∈ Metric.ball z (R / 2),
      u y ≤ moserIterationConst ν C_D C_L C_P C_0 m q₀ *
        ((1 + A * R ^ 2) ^ (ν / (2 * q₀))) *
        (⨍ x in Metric.ball z R, u x ^ q₀ ∂μ) ^ (1 / q₀) := by
  have : OpensMeasurableSpace X := BorelSpace.opensMeasurable
  set χ : ℝ := ν / (ν - 2)
  have hν2 : 0 < ν - 2 := by linarith
  have hχ1 : 1 < χ := (one_lt_div hν2).mpr (by linarith)
  have hχ0 : 0 < χ := zero_lt_one.trans hχ1
  set C_sc : ℝ := saloffCosteSobolevConst ν C_D (C_L / 2 ^ ν) C_P
  set K₀ : ℝ := C_D * C_sc * (16 * C_0 + 1)
  have hK₀_nn : 0 ≤ K₀ :=
    mul_nonneg (mul_nonneg (by linarith) (saloffCosteSobolevConst_pos ν C_D (C_L / 2 ^ ν) C_P).le)
      (by linarith)
  set Φ₀ : ℝ := (⨍ x in Metric.ball z R, u x ^ q₀ ∂μ) ^ (1 / q₀)
  have hΦ₀_nn : 0 ≤ Φ₀ := Real.rpow_nonneg
    (setAverage_nonneg_of_nonneg_on measurableSet_ball fun x hx ↦
      Real.rpow_nonneg (hu_nn x hx) _) _
  have h_ind : ∀ n : ℕ,
      IntegrableOn (fun y ↦ u y ^ moserExponentSeq q₀ χ n)
        (Metric.ball z (moserRadiusSeq R n)) μ ∧
      (⨍ y in Metric.ball z (moserRadiusSeq R n),
        u y ^ moserExponentSeq q₀ χ n ∂μ) ^ (1 / moserExponentSeq q₀ χ n) ≤
        (1 + A * R ^ 2) ^ (∑ k ∈ Finset.range n, (moserExponentSeq q₀ χ k)⁻¹) *
        (∏ k ∈ Finset.range n,
          (K₀ * (1 + moserExponentSeq q₀ χ k) ^ m * (4 : ℝ) ^ k) ^
            (1 / moserExponentSeq q₀ χ k)) * Φ₀ := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simpa [moserRadiusSeq_zero, moserExponentSeq_zero] using hu_int, ?_⟩
      simp [moserRadiusSeq_zero, moserExponentSeq_zero, Φ₀]
    | succ k ih =>
      obtain ⟨ih_int, ih_le⟩ := ih
      have hu_nn_k : ∀ x ∈ Metric.ball z (moserRadiusSeq R k), 0 ≤ u x := fun x hx ↦
        hu_nn x (Metric.ball_subset_ball (moserRadiusSeq_le hR.le k) hx)
      obtain ⟨h_int_next, h_step⟩ := moser_iteration_step k hR hν hCD hCL hCP hC0 hm hA hq₀
        hμR_pos hμ6R_top hμ_pos h_doub h_vol hu_nn_k ih_int (hη_nn k) (hη_le k) (hη_one k)
        (hη_supp k) (hf_cont k) (hg_nn k) (hg_supp k) (hg2_int k) (hf_diff k) (h_cacc k)
      refine ⟨h_int_next, ?_⟩
      have hβ_pos : 0 < moserExponentSeq q₀ χ k := moserExponentSeq_pos hq₀ hχ0 k
      have h1AR_nn : 0 ≤ 1 + A * R ^ 2 := by positivity
      have hK_step_nn : 0 ≤ K₀ * (1 + moserExponentSeq q₀ χ k) ^ m * (4 : ℝ) ^ k :=
        mul_nonneg (mul_nonneg hK₀_nn (Real.rpow_nonneg (by linarith) m)) (by positivity)
      have hsplit :
          (K₀ * (1 + moserExponentSeq q₀ χ k) ^ m * (1 + A * R ^ 2) * (4 : ℝ) ^ k) ^
              (1 / moserExponentSeq q₀ χ k) =
            (1 + A * R ^ 2) ^ (moserExponentSeq q₀ χ k)⁻¹ *
              (K₀ * (1 + moserExponentSeq q₀ χ k) ^ m * (4 : ℝ) ^ k) ^
                (1 / moserExponentSeq q₀ χ k) := by
        rw [show K₀ * (1 + moserExponentSeq q₀ χ k) ^ m * (1 + A * R ^ 2) * (4 : ℝ) ^ k =
              (1 + A * R ^ 2) * (K₀ * (1 + moserExponentSeq q₀ χ k) ^ m * (4 : ℝ) ^ k) by ring,
          Real.mul_rpow h1AR_nn hK_step_nn, one_div]
      have hstep_nn : 0 ≤ (K₀ * (1 + moserExponentSeq q₀ χ k) ^ m * (1 + A * R ^ 2) *
          (4 : ℝ) ^ k) ^ (1 / moserExponentSeq q₀ χ k) :=
        Real.rpow_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK₀_nn
          (Real.rpow_nonneg (by linarith) m)) h1AR_nn) (by positivity)) _
      calc (⨍ y in Metric.ball z (moserRadiusSeq R (k + 1)),
              u y ^ moserExponentSeq q₀ χ (k + 1) ∂μ) ^ (1 / moserExponentSeq q₀ χ (k + 1))
          ≤ (K₀ * (1 + moserExponentSeq q₀ χ k) ^ m * (1 + A * R ^ 2) * (4 : ℝ) ^ k) ^
                (1 / moserExponentSeq q₀ χ k) *
              (⨍ y in Metric.ball z (moserRadiusSeq R k),
                u y ^ moserExponentSeq q₀ χ k ∂μ) ^ (1 / moserExponentSeq q₀ χ k) := h_step
        _ ≤ (K₀ * (1 + moserExponentSeq q₀ χ k) ^ m * (1 + A * R ^ 2) * (4 : ℝ) ^ k) ^
                (1 / moserExponentSeq q₀ χ k) *
              ((1 + A * R ^ 2) ^ (∑ j ∈ Finset.range k, (moserExponentSeq q₀ χ j)⁻¹) *
                (∏ j ∈ Finset.range k,
                  (K₀ * (1 + moserExponentSeq q₀ χ j) ^ m * (4 : ℝ) ^ j) ^
                    (1 / moserExponentSeq q₀ χ j)) * Φ₀) :=
            mul_le_mul_of_nonneg_left ih_le hstep_nn
        _ = ((1 + A * R ^ 2) ^ (moserExponentSeq q₀ χ k)⁻¹ *
                (1 + A * R ^ 2) ^ (∑ j ∈ Finset.range k, (moserExponentSeq q₀ χ j)⁻¹)) *
              ((K₀ * (1 + moserExponentSeq q₀ χ k) ^ m * (4 : ℝ) ^ k) ^
                  (1 / moserExponentSeq q₀ χ k) *
                ∏ j ∈ Finset.range k,
                  (K₀ * (1 + moserExponentSeq q₀ χ j) ^ m * (4 : ℝ) ^ j) ^
                    (1 / moserExponentSeq q₀ χ j)) * Φ₀ := by rw [hsplit]; ring
        _ = (1 + A * R ^ 2) ^ (∑ j ∈ Finset.range (k + 1), (moserExponentSeq q₀ χ j)⁻¹) *
              (∏ j ∈ Finset.range (k + 1),
                (K₀ * (1 + moserExponentSeq q₀ χ j) ^ m * (4 : ℝ) ^ j) ^
                  (1 / moserExponentSeq q₀ χ j)) * Φ₀ := by
            have h1AR_pos : 0 < 1 + A * R ^ 2 := by positivity
            rw [← Real.rpow_add h1AR_pos, Finset.sum_range_succ, add_comm (∑ j ∈ Finset.range k, _),
              Finset.prod_range_succ, mul_comm (∏ j ∈ Finset.range k, _)]
  set M : ℝ := moserIterationConst ν C_D C_L C_P C_0 m q₀ *
    ((1 + A * R ^ 2) ^ (ν / (2 * q₀))) * Φ₀
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (moserIterationConst_pos _ _ _ _ _ _ _).le
    (Real.rpow_nonneg (by positivity) _)) hΦ₀_nn
  refine moser_sup_pointwise_of_unif hR hq₀ hχ1 hM_nn hμR_pos hμ_pos hu_cont hu_nn fun n ↦ ?_
  obtain ⟨hn_int, hn_le⟩ := h_ind n
  refine ⟨hn_int, hn_le.trans ?_⟩
  have h1AR_ge1 : 1 ≤ 1 + A * R ^ 2 := by nlinarith [sq_nonneg R]
  have hpow_le : (1 + A * R ^ 2) ^ (∑ k ∈ Finset.range n, (moserExponentSeq q₀ χ k)⁻¹) ≤
      (1 + A * R ^ 2) ^ (ν / (2 * q₀)) :=
    Real.rpow_le_rpow_of_exponent_le h1AR_ge1 (sum_inv_moserExponentSeq_le hq₀ hν n)
  have hprod_le := prod_moser_step_le_moserIterationConst (C_L := C_L) (C_P := C_P) hν hCD
    hC0 hm hq₀ n
  have hprod_nn : 0 ≤ ∏ k ∈ Finset.range n,
      (K₀ * (1 + moserExponentSeq q₀ χ k) ^ m * (4 : ℝ) ^ k) ^ (1 / moserExponentSeq q₀ χ k) :=
    Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (mul_nonneg (mul_nonneg hK₀_nn
      (Real.rpow_nonneg (by linarith [moserExponentSeq_pos hq₀ hχ0 k]) m)) (by positivity)) _
  calc (1 + A * R ^ 2) ^ (∑ k ∈ Finset.range n, (moserExponentSeq q₀ χ k)⁻¹) *
          (∏ k ∈ Finset.range n,
            (K₀ * (1 + moserExponentSeq q₀ χ k) ^ m * (4 : ℝ) ^ k) ^
              (1 / moserExponentSeq q₀ χ k)) * Φ₀
      ≤ (1 + A * R ^ 2) ^ (ν / (2 * q₀)) *
          moserIterationConst ν C_D C_L C_P C_0 m q₀ * Φ₀ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hpow_le hprod_le hprod_nn (Real.rpow_nonneg (by positivity) _)) hΦ₀_nn
    _ = M := by ring

end MoserSup

/-! ### 6. Non-Vacuity Witness on the Euclidean Line (`ex:moser-real-witness`) -/

section RealWitness

private lemma real_smooth_poincare_of_contDiff {η : ℝ → ℝ} (hη_cd : ContDiff ℝ 1 η)
    {T₀ : ℝ → ℝ} (hT₀_cd : ContDiff ℝ 1 T₀) (hT₀_nn : ∀ t, 0 ≤ deriv T₀ t)
    {x ρ : ℝ} (hρ : 0 < ρ) :
    ⨍ y in Metric.ball x ρ,
      |T₀ (η y) - ⨍ w in Metric.ball x ρ, T₀ (η w) ∂volume| ∂volume ≤
      4 * ρ * ⨍ y in Metric.ball x (2 * ρ), deriv T₀ (η y) * |deriv η y| ∂volume := by
  have hvol_ball : ∀ (c r₀ : ℝ), 0 < r₀ → volume.real (Metric.ball c r₀) = 2 * r₀ :=
    fun c r₀ hr₀ ↦ by rw [Measure.real, Real.volume_ball, ENNReal.toReal_ofReal (by linarith)]
  let wfn : ℝ → ℝ := T₀ ∘ η
  have hw_cd : ContDiff ℝ 1 wfn := hT₀_cd.comp hη_cd
  have hw_deriv : ∀ s, HasDerivAt wfn (deriv T₀ (η s) * deriv η s) s := fun s ↦
    (hT₀_cd.differentiable one_ne_zero (η s)).hasDerivAt.comp s
      (hη_cd.differentiable one_ne_zero s).hasDerivAt
  have habs_deriv : ∀ s, |deriv T₀ (η s) * deriv η s| = deriv T₀ (η s) * |deriv η s| :=
    fun s ↦ by rw [abs_mul, abs_of_nonneg (hT₀_nn (η s))]
  have hdu_cont : Continuous (fun s ↦ deriv T₀ (η s) * deriv η s) :=
    ((hT₀_cd.continuous_deriv le_rfl).comp hη_cd.continuous).mul (hη_cd.continuous_deriv le_rfl)
  have hhg_cont : Continuous (fun s ↦ deriv T₀ (η s) * |deriv η s|) :=
    ((hT₀_cd.continuous_deriv le_rfl).comp hη_cd.continuous).mul
      (continuous_abs.comp (hη_cd.continuous_deriv le_rfl))
  set I_tot : ℝ := ∫ s in Metric.ball x ρ, deriv T₀ (η s) * |deriv η s| ∂volume
  have hhg_int_2r : IntegrableOn (fun s ↦ deriv T₀ (η s) * |deriv η s|)
      (Metric.ball x (2 * ρ)) volume :=
    hhg_cont.continuousOn.integrableOn_compact (isCompact_closedBall x (2 * ρ))
      |>.mono_set Metric.ball_subset_closedBall
  have hhg_int_r : IntegrableOn (fun s ↦ deriv T₀ (η s) * |deriv η s|)
      (Metric.ball x ρ) volume :=
    hhg_int_2r.mono_set (Metric.ball_subset_ball (by linarith))
  have hw_int_r : IntegrableOn wfn (Metric.ball x ρ) volume :=
    hw_cd.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x ρ)
      |>.mono_set Metric.ball_subset_closedBall
  have hpt_osc : ∀ y ∈ Metric.ball x ρ, ∀ w ∈ Metric.ball x ρ, |wfn y - wfn w| ≤ I_tot := by
    intro y hy w hw
    rw [Real.ball_eq_Ioo x ρ] at hy hw
    have hsub_uIoc : Set.uIoc w y ⊆ Metric.ball x ρ := fun s hs ↦ by
      rw [Real.ball_eq_Ioo x ρ]
      rcases Set.mem_uIoc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hw.1], by linarith [hy.2]⟩
      · exact ⟨by linarith [hy.1], by linarith [hw.2]⟩
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hw_deriv s)
      (hdu_cont.intervalIntegrable w y)]
    have hnorm_le := intervalIntegral.norm_integral_le_integral_norm_uIoc (μ := volume)
      (f := fun s ↦ deriv T₀ (η s) * deriv η s) (a := w) (b := y)
    simp only [Real.norm_eq_abs] at hnorm_le
    exact (hnorm_le.trans_eq (by simp_rw [habs_deriv])).trans (setIntegral_mono_set hhg_int_r
      (Filter.Eventually.of_forall fun s ↦ mul_nonneg (hT₀_nn _) (abs_nonneg _))
      hsub_uIoc.eventuallySubset)
  have hμr_pos : 0 < volume.real (Metric.ball x ρ) := by rw [hvol_ball x ρ hρ]; linarith
  have hμr_top : volume (Metric.ball x ρ) ≠ ⊤ := (measure_ball_ne_zero_and_ne_top hμr_pos).2
  have hosc_avg : ∀ y ∈ Metric.ball x ρ,
      |wfn y - ⨍ w in Metric.ball x ρ, wfn w ∂volume| ≤ I_tot := fun y hy ↦ by
    rw [abs_sub_comm]
    refine (abs_setAverage_sub_const_le hμr_pos hw_int_r (wfn y)).trans ?_
    rw [setAverage_eq, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left
      (setIntegral_mono_on (hw_int_r.sub (integrableOn_const hμr_top)).abs
        (integrableOn_const hμr_top) measurableSet_ball fun w hw ↦ hpt_osc w hw y hy)
      (inv_nonneg.mpr hμr_pos.le)).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, inv_mul_cancel_left₀ hμr_pos.ne']
  have hlhs : ⨍ y in Metric.ball x ρ, |wfn y - ⨍ w in Metric.ball x ρ, wfn w ∂volume| ∂volume ≤
      I_tot := by
    rw [setAverage_eq, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left
      (setIntegral_mono_on (hw_int_r.sub (integrableOn_const hμr_top)).abs
        (integrableOn_const hμr_top) measurableSet_ball hosc_avg)
      (inv_nonneg.mpr hμr_pos.le)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, inv_mul_cancel_left₀ hμr_pos.ne'])
  have hle2 : I_tot ≤ ∫ y in Metric.ball x (2 * ρ), deriv T₀ (η y) * |deriv η y| ∂volume :=
    setIntegral_mono_set hhg_int_2r
      (Filter.Eventually.of_forall fun s ↦ mul_nonneg (hT₀_nn _) (abs_nonneg _))
      (Filter.EventuallySubset.of_subset (Metric.ball_subset_ball (by linarith)))
  refine hlhs.trans (hle2.trans_eq ?_)
  rw [setAverage_eq, smul_eq_mul, hvol_ball x (2 * ρ) (by linarith)]
  field_simp [(by linarith : (4 : ℝ) * ρ ≠ 0)]; ring

private lemma real_moser_caccioppoli {T η : ℝ → ℝ}
    (hT_deriv : ∀ t, 0 ≤ deriv T t ∧ deriv T t ≤ 4) (k : ℕ)
    (hη_deriv : ∀ x, HasDerivAt η
      (deriv T ((moserRadiusSeq 1 k ^ 2 - x ^ 2) /
        (moserRadiusSeq 1 k ^ 2 - moserRadiusSeq 1 (k + 1) ^ 2)) *
        (-2 * x / (moserRadiusSeq 1 k ^ 2 - moserRadiusSeq 1 (k + 1) ^ 2))) x)
    (hg2_int : IntegrableOn (fun x ↦ |deriv η x| ^ 2)
      (Metric.ball (0 : ℝ) (moserRadiusSeq 1 k)) volume) :
    ⨍ y in Metric.ball (0 : ℝ) (moserRadiusSeq 1 k), |deriv η y| ^ 2 ∂volume ≤
      64 * (1 + moserExponentSeq 2 (3 / (3 - 2)) k) ^ (2 : ℝ) *
        (0 + (moserRadiusSeq 1 k - moserRadiusSeq 1 (k + 1)) ^ (-2 : ℝ)) *
        ⨍ _ in Metric.ball (0 : ℝ) (moserRadiusSeq 1 k),
          (1 : ℝ) ^ moserExponentSeq 2 (3 / (3 - 2)) k ∂volume := by
  let r := moserRadiusSeq 1
  let d : ℝ := r k ^ 2 - r (k + 1) ^ 2
  have hrk_pos : 0 < r k := moserRadiusSeq_pos zero_lt_one k
  have hrk_le : r k ≤ 1 := moserRadiusSeq_le zero_le_one k
  have hr_sum_ge1 : 1 ≤ r k + r (k + 1) := by
    linarith [moserRadiusSeq_half_lt zero_lt_one k, moserRadiusSeq_half_lt zero_lt_one (k + 1)]
  have hdiff_pos : 0 < r k - r (k + 1) := by
    have := moserRadiusSeq_strictAnti zero_lt_one (Nat.lt_succ_self k); linarith
  have hd_pos : 0 < d := by
    have hr1 : 0 < r (k + 1) := moserRadiusSeq_pos zero_lt_one (k + 1)
    dsimp [d]; nlinarith
  have hd_ge : r k - r (k + 1) ≤ d := by
    dsimp [d]
    calc r k - r (k + 1) = (r k - r (k + 1)) * 1 := (mul_one _).symm
      _ ≤ (r k - r (k + 1)) * (r k + r (k + 1)) :=
          mul_le_mul_of_nonneg_left hr_sum_ge1 hdiff_pos.le
      _ = r k ^ 2 - r (k + 1) ^ 2 := by ring
  have hg_pt : ∀ y ∈ Metric.ball (0 : ℝ) (r k),
      |deriv η y| ^ 2 ≤ 64 * (r k - r (k + 1)) ^ (-2 : ℝ) := fun y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    have hy_le1 : |y| ≤ 1 := hy.le.trans hrk_le
    have hderiv_le : |deriv T ((r k ^ 2 - y ^ 2) / d)| ≤ 4 := by
      have h04 := hT_deriv ((r k ^ 2 - y ^ 2) / d)
      rw [abs_of_nonneg h04.1]; exact h04.2
    have hfrac_le : |-2 * y / d| ≤ 2 / (r k - r (k + 1)) := by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hd_pos]
      calc 2 * |y| / d ≤ 2 * 1 / d := div_le_div_of_nonneg_right (by linarith) hd_pos.le
        _ ≤ 2 / (r k - r (k + 1)) := by
            rw [mul_one]; exact div_le_div_of_nonneg_left zero_le_two hdiff_pos hd_ge
    have hgy_le : |deriv η y| ≤ 8 / (r k - r (k + 1)) := by
      rw [(hη_deriv y).deriv, abs_mul]
      calc |deriv T ((r k ^ 2 - y ^ 2) / d)| * |-2 * y / d|
          ≤ 4 * (2 / (r k - r (k + 1))) :=
            mul_le_mul hderiv_le hfrac_le (abs_nonneg _) (by norm_num)
        _ = 8 / (r k - r (k + 1)) := by ring
    refine (pow_le_pow_left₀ (abs_nonneg _) hgy_le 2).trans_eq ?_
    rw [div_pow, Real.rpow_neg hdiff_pos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_eq_one_div]
    ring
  have hμrk_pos : 0 < volume.real (Metric.ball (0 : ℝ) (r k)) := by
    rw [Measure.real, Real.volume_ball, ENNReal.toReal_ofReal (by linarith)]; linarith
  have ⟨hμrk_ne0, hμrk_top⟩ := measure_ball_ne_zero_and_ne_top hμrk_pos
  have havg_g : ⨍ y in Metric.ball (0 : ℝ) (r k), |deriv η y| ^ 2 ∂volume ≤
      64 * (r k - r (k + 1)) ^ (-2 : ℝ) := by
    have hle := setAverage_mono_on measurableSet_ball hg2_int (integrableOn_const hμrk_top) hg_pt
    rwa [setAverage_const hμrk_ne0 hμrk_top] at hle
  have hβ_nn : 0 ≤ moserExponentSeq 2 (3 / (3 - 2)) k :=
    (moserExponentSeq_pos two_pos (by norm_num) k).le
  have h1β_sq : (1 : ℝ) ≤ (1 + moserExponentSeq 2 (3 / (3 - 2)) k) ^ (2 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have havg_one : ⨍ _ in Metric.ball (0 : ℝ) (moserRadiusSeq 1 k),
      (1 : ℝ) ^ moserExponentSeq 2 (3 / (3 - 2)) k ∂volume = 1 := by
    simp only [Real.one_rpow]
    exact setAverage_const hμrk_ne0 hμrk_top 1
  rw [havg_one, mul_one, zero_add]
  calc ⨍ y in Metric.ball (0 : ℝ) (r k), |deriv η y| ^ 2 ∂volume
      ≤ 64 * (r k - r (k + 1)) ^ (-2 : ℝ) := havg_g
    _ = 64 * 1 * (r k - r (k + 1)) ^ (-2 : ℝ) := by ring
    _ ≤ 64 * (1 + moserExponentSeq 2 (3 / (3 - 2)) k) ^ (2 : ℝ) *
          (r k - r (k + 1)) ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1β_sq (by norm_num))
          (Real.rpow_nonneg hdiff_pos.le _)

/-- Concrete `[Nontrivial]` non-vacuity witness on `(ℝ, volume)`: with `z = 0`, `R = 1`, `ν = 3`,
`C_D = 2`, `C_L = 1 / 4`, `C_P = 4`, `C_0 = 64`, `m = 2`, `A = 0`, `q₀ = 2`, and `u = const 1`,
all geometric, cutoff, Poincaré, and Caccioppoli hypotheses of `MeasureTheory.moser_sup_le_lavg`
hold simultaneously with strictly positive `L ^ 2` average, yielding the non-trivial pointwise
bound on `Metric.ball (0 : ℝ) (1 / 2)`. -/
theorem exists_moser_sup_le_lavg_witness_real :
    ∃ (η g : ℕ → ℝ → ℝ),
      let u : ℝ → ℝ := fun _ ↦ 1
      let χ : ℝ := (3 : ℝ) / ((3 : ℝ) - 2)
      0 < volume.real (Metric.ball (0 : ℝ) 1) ∧
      volume (Metric.ball (0 : ℝ) (6 * 1)) ≠ ⊤ ∧
      (∀ x ∈ Metric.ball (0 : ℝ) (4 * 1), ∀ r, 0 < r → r ≤ 2 * 1 →
        0 < volume.real (Metric.ball x r)) ∧
      (∀ x ∈ Metric.ball (0 : ℝ) (4 * 1), ∀ r, 0 < r → r ≤ 2 * 1 →
        volume.real (Metric.ball x (2 * r)) ≤ 2 * volume.real (Metric.ball x r)) ∧
      (∀ x ∈ Metric.ball (0 : ℝ) (2 * 1), ∀ r, 0 < r → r ≤ 2 * 1 →
        (1 / 4 : ℝ) * (r / 1) ^ (3 : ℝ) * volume.real (Metric.ball (0 : ℝ) 1) ≤
          volume.real (Metric.ball x r)) ∧
      ContinuousOn u (Metric.ball (0 : ℝ) 1) ∧
      (∀ x ∈ Metric.ball (0 : ℝ) 1, 0 ≤ u x) ∧
      IntegrableOn (fun x ↦ u x ^ (2 : ℝ)) (Metric.ball (0 : ℝ) 1) volume ∧
      (∀ k x, 0 ≤ η k x) ∧ (∀ k x, η k x ≤ 1) ∧
      (∀ k, ∀ x ∈ Metric.ball (0 : ℝ) (moserRadiusSeq 1 (k + 1)), η k x = 1) ∧
      (∀ k, ∀ x ∉ Metric.ball (0 : ℝ) (moserRadiusSeq 1 k), η k x = 0) ∧
      (∀ k, Continuous (fun x ↦ η k x * u x ^ (moserExponentSeq 2 χ k / 2))) ∧
      (∀ k x, 0 ≤ g k x) ∧
      (∀ k, ∀ x ∉ Metric.ball (0 : ℝ) (moserRadiusSeq 1 k), g k x = 0) ∧
      (∀ k, IntegrableOn (fun x ↦ g k x ^ 2)
        (Metric.ball (0 : ℝ) (moserRadiusSeq 1 k)) volume) ∧
      (∀ k, ∀ T : ℝ → ℝ, ContDiff ℝ 1 T → (∀ t, 0 ≤ deriv T t) → T 0 = 0 →
        ∀ x ∈ Metric.ball (0 : ℝ) (moserRadiusSeq 1 k),
        ∀ r, 0 < r → r ≤ 2 * moserRadiusSeq 1 k →
          ⨍ y in Metric.ball x r,
            |T (η k y * u y ^ (moserExponentSeq 2 χ k / 2)) -
              ⨍ w in Metric.ball x r,
                T (η k w * u w ^ (moserExponentSeq 2 χ k / 2)) ∂volume| ∂volume ≤
            4 * r * ⨍ y in Metric.ball x (2 * r),
              deriv T (η k y * u y ^ (moserExponentSeq 2 χ k / 2)) * g k y ∂volume) ∧
      (∀ k, ⨍ y in Metric.ball (0 : ℝ) (moserRadiusSeq 1 k), g k y ^ 2 ∂volume ≤
        64 * (1 + moserExponentSeq 2 χ k) ^ (2 : ℝ) *
          (0 + (moserRadiusSeq 1 k - moserRadiusSeq 1 (k + 1)) ^ (-2 : ℝ)) *
          ⨍ y in Metric.ball (0 : ℝ) (moserRadiusSeq 1 k),
            u y ^ moserExponentSeq 2 χ k ∂volume) ∧
      0 < ⨍ x in Metric.ball (0 : ℝ) 1, u x ^ (2 : ℝ) ∂volume ∧
      ∀ y ∈ Metric.ball (0 : ℝ) (1 / 2),
        u y ≤ moserIterationConst 3 2 (1 / 4) 4 64 2 2 *
          ((1 + 0 * (1 : ℝ) ^ 2) ^ ((3 : ℝ) / (2 * 2))) *
          (⨍ x in Metric.ball (0 : ℝ) 1, u x ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) := by
  obtain ⟨T, hT_cd, hT_le0, hT_ge1, hT_rng, hT_deriv, hT_supp⟩ :=
    exists_smooth_truncation (zero_lt_one : (0 : ℝ) < 1)
  have hT_cd1 : ContDiff ℝ 1 T := hT_cd.of_le (by simp)
  let r : ℕ → ℝ := moserRadiusSeq 1
  let d : ℕ → ℝ := fun k ↦ r k ^ 2 - r (k + 1) ^ 2
  have hd_pos : ∀ k, 0 < d k := fun k ↦ by
    have hr1 : 0 < r (k + 1) := moserRadiusSeq_pos zero_lt_one (k + 1)
    have hlt : r (k + 1) < r k := moserRadiusSeq_strictAnti zero_lt_one (Nat.lt_succ_self k)
    dsimp [d]; nlinarith
  let η : ℕ → ℝ → ℝ := fun k x ↦ T ((r k ^ 2 - x ^ 2) / d k)
  let g : ℕ → ℝ → ℝ := fun k x ↦ |deriv (η k) x|
  have hη_cd : ∀ k, ContDiff ℝ 1 (η k) := fun k ↦
    hT_cd1.comp (((contDiff_const.sub (contDiff_id.pow 2))).div_const (d k))
  have hη_deriv : ∀ k x,
      HasDerivAt (η k) (deriv T ((r k ^ 2 - x ^ 2) / d k) * (-2 * x / d k)) x := fun k x ↦ by
    have hq : HasDerivAt (fun y : ℝ ↦ (r k ^ 2 - y ^ 2) / d k) (-2 * x / d k) x := by
      have hsub := ((hasDerivAt_const x (r k ^ 2)).sub (hasDerivAt_pow 2 x)).div_const (d k)
      rwa [show ((0 : ℝ) - (2 : ℕ) * x ^ (2 - 1)) / d k = -2 * x / d k by
        push_cast; ring] at hsub
    exact (hT_cd1.differentiable one_ne_zero _).hasDerivAt.comp x hq
  have hvol_ball : ∀ (x ρ : ℝ), 0 < ρ → volume.real (Metric.ball x ρ) = 2 * ρ :=
    fun x ρ hρ ↦ by rw [Measure.real, Real.volume_ball, ENNReal.toReal_ofReal (by linarith)]
  have hη_nn : ∀ k x, 0 ≤ η k x := fun k x ↦ (hT_rng _).1
  have hη_le : ∀ k x, η k x ≤ 1 := fun k x ↦ by simpa using (hT_rng _).2
  have hη_one : ∀ k, ∀ x ∈ Metric.ball (0 : ℝ) (r (k + 1)), η k x = 1 := fun k x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    have hx2 : x ^ 2 < r (k + 1) ^ 2 := by nlinarith [abs_lt.mp hx]
    have hge1 : 1 ≤ (r k ^ 2 - x ^ 2) / d k :=
      (one_le_div (hd_pos k)).mpr (by dsimp [d]; linarith)
    simpa using hT_ge1 _ hge1
  have hη_supp : ∀ k, ∀ x ∉ Metric.ball (0 : ℝ) (r k), η k x = 0 := fun k x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, not_lt] at hx
    have hx2 : r k ^ 2 ≤ x ^ 2 := by
      have := moserRadiusSeq_pos zero_lt_one k; nlinarith [sq_abs x]
    exact hT_le0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (hd_pos k).le)
  have hf_cont : ∀ k, Continuous
      (fun x ↦ η k x * (1 : ℝ) ^ (moserExponentSeq 2 (3 / (3 - 2)) k / 2)) :=
    fun k ↦ by simpa using (hη_cd k).continuous
  have hg_nn : ∀ k x, 0 ≤ g k x := fun k x ↦ abs_nonneg _
  have hg_supp : ∀ k, ∀ x ∉ Metric.ball (0 : ℝ) (r k), g k x = 0 := fun k x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, not_lt] at hx
    have hx2 : r k ^ 2 ≤ x ^ 2 := by
      have := moserRadiusSeq_pos zero_lt_one k; nlinarith [sq_abs x]
    have hle0 : (r k ^ 2 - x ^ 2) / d k ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (hd_pos k).le
    have hnot : (r k ^ 2 - x ^ 2) / d k ∉ Set.Ioo (0 : ℝ) 1 := fun hm ↦ by linarith [hm.1]
    simp [g, (hη_deriv k x).deriv, hT_supp _ hnot]
  have hg2_int : ∀ k, IntegrableOn (fun x ↦ g k x ^ 2)
      (Metric.ball (0 : ℝ) (r k)) volume := fun k ↦
    ((continuous_abs.comp ((hη_cd k).continuous_deriv le_rfl)).pow 2).continuousOn
      |>.integrableOn_compact (isCompact_closedBall 0 (r k))
      |>.mono_set Metric.ball_subset_closedBall
  have hf_diff : ∀ k, ∀ T₀ : ℝ → ℝ, ContDiff ℝ 1 T₀ → (∀ t, 0 ≤ deriv T₀ t) → T₀ 0 = 0 →
      ∀ x ∈ Metric.ball (0 : ℝ) (r k), ∀ ρ, 0 < ρ → ρ ≤ 2 * r k →
        ⨍ y in Metric.ball x ρ,
          |T₀ (η k y * (1 : ℝ) ^ (moserExponentSeq 2 (3 / (3 - 2)) k / 2)) -
            ⨍ w in Metric.ball x ρ,
              T₀ (η k w * (1 : ℝ) ^ (moserExponentSeq 2 (3 / (3 - 2)) k / 2)) ∂volume| ∂volume ≤
          4 * ρ * ⨍ y in Metric.ball x (2 * ρ),
            deriv T₀ (η k y * (1 : ℝ) ^ (moserExponentSeq 2 (3 / (3 - 2)) k / 2)) *
              g k y ∂volume := by
    intro k T₀ hT₀_cd hT₀_nn _ x _ ρ hρ _
    simpa only [Real.one_rpow, mul_one] using
      real_smooth_poincare_of_contDiff (hη_cd k) hT₀_cd hT₀_nn hρ
  have h_cacc : ∀ k, ⨍ y in Metric.ball (0 : ℝ) (r k), g k y ^ 2 ∂volume ≤
      64 * (1 + moserExponentSeq 2 (3 / (3 - 2)) k) ^ (2 : ℝ) *
        (0 + (r k - r (k + 1)) ^ (-2 : ℝ)) *
        ⨍ y in Metric.ball (0 : ℝ) (r k),
          (1 : ℝ) ^ moserExponentSeq 2 (3 / (3 - 2)) k ∂volume :=
    fun k ↦ real_moser_caccioppoli hT_deriv k (hη_deriv k) (hg2_int k)
  have hμ1_pos : 0 < volume.real (Metric.ball (0 : ℝ) 1) := by
    rw [hvol_ball 0 1 zero_lt_one]; norm_num
  have hμ6_top : volume (Metric.ball (0 : ℝ) (6 * 1)) ≠ ⊤ := by
    rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
  have hμ_pos_r : ∀ x ∈ Metric.ball (0 : ℝ) (4 * 1), ∀ ρ, 0 < ρ → ρ ≤ 2 * 1 →
      0 < volume.real (Metric.ball x ρ) := fun x _ ρ hρ _ ↦ by
    rw [hvol_ball x ρ hρ]; linarith
  have h_doub_r : ∀ x ∈ Metric.ball (0 : ℝ) (4 * 1), ∀ ρ, 0 < ρ → ρ ≤ 2 * 1 →
      volume.real (Metric.ball x (2 * ρ)) ≤ 2 * volume.real (Metric.ball x ρ) :=
    fun x _ ρ hρ _ ↦ by rw [hvol_ball x (2 * ρ) (by linarith), hvol_ball x ρ hρ]
  have h_vol_r : ∀ x ∈ Metric.ball (0 : ℝ) (2 * 1), ∀ ρ, 0 < ρ → ρ ≤ 2 * 1 →
      (1 / 4 : ℝ) * (ρ / 1) ^ (3 : ℝ) * volume.real (Metric.ball (0 : ℝ) 1) ≤
        volume.real (Metric.ball x ρ) := fun x _ ρ hρ hρ2 ↦ by
    rw [hvol_ball 0 1 zero_lt_one, hvol_ball x ρ hρ, div_one, Real.rpow_ofNat]
    nlinarith [sq_nonneg ρ]
  have hμ1_top : volume (Metric.ball (0 : ℝ) 1) ≠ ⊤ :=
    (measure_ball_ne_zero_and_ne_top hμ1_pos).2
  have hu_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ) ^ (2 : ℝ))
      (Metric.ball (0 : ℝ) 1) volume := by
    simp only [Real.one_rpow]
    exact integrableOn_const hμ1_top
  have havg_pos : 0 < ⨍ _ in Metric.ball (0 : ℝ) 1, (1 : ℝ) ^ (2 : ℝ) ∂volume := by
    have ⟨h0, htop⟩ := measure_ball_ne_zero_and_ne_top hμ1_pos
    simp [setAverage_const h0 htop]
  refine ⟨η, g, hμ1_pos, hμ6_top, hμ_pos_r, h_doub_r, h_vol_r, continuousOn_const,
    fun _ _ ↦ zero_le_one, hu_int, hη_nn, hη_le, hη_one, hη_supp, hf_cont, hg_nn, hg_supp,
    hg2_int, hf_diff, h_cacc, havg_pos, ?_⟩
  exact moser_sup_le_lavg zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (le_refl 0) (by norm_num) hμ1_pos hμ6_top hμ_pos_r h_doub_r
    h_vol_r continuousOn_const (fun _ _ ↦ zero_le_one) hu_int hη_nn hη_le hη_one hη_supp
    hf_cont hg_nn hg_supp hg2_int hf_diff h_cacc

end RealWitness

end MeasureTheory
