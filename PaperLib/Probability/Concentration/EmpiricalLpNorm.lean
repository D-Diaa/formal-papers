/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Concentration.TalagrandCorollaries
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities

/-!
# Concentration and Bias Bounds for Empirical $L_q$ Norms

This module develops under standard Lean axioms the normalized empirical $L_q$ norm
`ProbabilityTheory.empiricalLpNorm` on finite real sample vectors `Fin m → ℝ` (`m ≥ 1`), its
convexity and sharp Euclidean Lipschitz continuity for `q ≥ 2`, two-sided Talagrand sub-Gaussian
tail and variance concentration for bounded independent coordinates, Jensen's upper bound and
quantitative downward bias control for i.i.d. samples, and concrete non-vacuity and sharpness
witnesses on `Fin 2` and `Bool`.

## Main definitions

* `ProbabilityTheory.empiricalLpNorm`: normalized empirical $L_q$ norm on `Fin m → ℝ`.

## Main results

* `ProbabilityTheory.empiricalLpNorm_def`, `ProbabilityTheory.empiricalLpNorm_nonneg`,
  `ProbabilityTheory.empiricalLpNorm_zero`, `ProbabilityTheory.empiricalLpNorm_const`,
  `ProbabilityTheory.empiricalLpNorm_smul`, `ProbabilityTheory.empiricalLpNorm_add_le`,
  `ProbabilityTheory.empiricalLpNorm_le_of_abs_le`: algebraic seminorm and bound API.
* `ProbabilityTheory.convexOn_empiricalLpNorm_nonneg`,
  `ProbabilityTheory.abs_empiricalLpNorm_sub_le_rpow_mul_dist`,
  `ProbabilityTheory.continuous_empiricalLpNorm`,
  `ProbabilityTheory.measurable_empiricalLpNorm`: convexity, sharp `m ^ (-(1 / q))` Euclidean
  Lipschitz bound for `q ≥ 2`, continuity, and measurability.
* `ProbabilityTheory.variance_empiricalLpNorm_le`,
  `ProbabilityTheory.measureReal_abs_empiricalLpNorm_sub_integral_ge_le`,
  `ProbabilityTheory.measureReal_abs_empiricalLpNorm_sub_integral_gt_delta_le`,
  `ProbabilityTheory.one_sub_le_measureReal_abs_empiricalLpNorm_sub_integral_le`: variance,
  two-sided sub-Gaussian tail, and `(1 - δ)` confidence bounds for bounded independent variables.
* `ProbabilityTheory.integral_empiricalLpNorm_le_rpow_integral`,
  `ProbabilityTheory.rpow_integral_sub_integral_empiricalLpNorm_le_two_mul`,
  `ProbabilityTheory.rpow_integral_sub_integral_empiricalLpNorm_le`: Jensen upper bound for `q ≥ 1`
  and `O(M * m ^ (-(1 / q)))` downward bias control for `q ≥ 2`.
* `ProbabilityTheory.empiricalLpNorm_fin2_witness`,
  `ProbabilityTheory.empiricalLpNorm_fin2_lipschitz_eq`,
  `ProbabilityTheory.rpow_integral_sub_integral_empiricalLpNorm_bernoulli_eq`,
  `ProbabilityTheory.rpow_integral_sub_integral_empiricalLpNorm_bernoulli_strict_pos`: concrete
  evaluation, Lipschitz-constant attainment on `Fin 2`, and strict Bernoulli Jensen bias.

## References

* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, doi:10.1093/acprof:oso/9780199535255.001.0001,
  ISBN 978-0-19-953525-5.
* J. C. Duchi and H. Namkoong, *Learning models with uniform performance via distributionally
  robust optimization*, Ann. Statist. 49 (2021), no. 3, 1378–1406.

## Tags

empirical norm, concentration inequality, Talagrand inequality, Jensen bias, sub-Gaussian tail
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal NNReal unitInterval

namespace ProbabilityTheory

/-! ### 1. Empirical $L_q$ norm, convexity, and Euclidean Lipschitz bound -/

/-- Normalized empirical `L_q` norm of a finite vector `z : Fin m → ℝ` at exponent `q : ℝ`,
defined as `((m : ℝ)⁻¹ * ∑ i : Fin m, |z i| ^ q) ^ (1 / q)`. -/
@[expose] def empiricalLpNorm {m : ℕ} (q : ℝ) (z : Fin m → ℝ) : ℝ :=
  ((m : ℝ)⁻¹ * ∑ i : Fin m, |z i| ^ q) ^ (1 / q)

/-- Definitional unfolding of `ProbabilityTheory.empiricalLpNorm`. -/
theorem empiricalLpNorm_def {m : ℕ} (q : ℝ) (z : Fin m → ℝ) :
    empiricalLpNorm q z = ((m : ℝ)⁻¹ * ∑ i : Fin m, |z i| ^ q) ^ (1 / q) := rfl

/-- The empirical `L_q` norm is nonnegative for every dimension `m`, exponent `q`, and vector
`z : Fin m → ℝ`. -/
theorem empiricalLpNorm_nonneg {m : ℕ} (q : ℝ) (z : Fin m → ℝ) :
    0 ≤ empiricalLpNorm q z := by
  rw [empiricalLpNorm_def]
  exact Real.rpow_nonneg
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
      (sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (z i)) q))
    (1 / q)

/-- At the zero vector `0 : Fin m → ℝ`, `empiricalLpNorm q 0 = 0` whenever `q ≠ 0`. -/
@[simp]
theorem empiricalLpNorm_zero {m : ℕ} {q : ℝ} (hq : q ≠ 0) :
    empiricalLpNorm q (0 : Fin m → ℝ) = 0 := by
  rw [empiricalLpNorm_def]
  simp [Real.zero_rpow hq, Real.zero_rpow (inv_ne_zero hq)]

/-- On a constant vector `fun _ : Fin m ↦ c` with `1 ≤ m` and `q ≠ 0`, the empirical `L_q` norm
equals `|c|`. -/
@[simp]
theorem empiricalLpNorm_const {m : ℕ} {q : ℝ} (hm : 1 ≤ m) (hq : q ≠ 0) (c : ℝ) :
    empiricalLpNorm q (fun _ : Fin m ↦ c) = |c| := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  rw [empiricalLpNorm_def, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hm_ne, ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hq,
    Real.rpow_one]

private lemma empiricalLpNorm_eq_rpow_mul {m : ℕ} {q : ℝ} (hm : 1 ≤ m) (z : Fin m → ℝ) :
    empiricalLpNorm q z =
      (m : ℝ) ^ (-(1 / q)) * (∑ i : Fin m, |z i| ^ q) ^ (1 / q) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum_nn : 0 ≤ ∑ i : Fin m, |z i| ^ q :=
    sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (z i)) q
  rw [empiricalLpNorm_def, Real.mul_rpow (inv_nonneg.mpr hm_pos.le) hsum_nn,
    Real.inv_rpow hm_pos.le, Real.rpow_neg hm_pos.le]

/-- Absolute scalar homogeneity of `empiricalLpNorm`: for `q ≠ 0` and `c : ℝ`,
`empiricalLpNorm q (c • z) = |c| * empiricalLpNorm q z`. -/
theorem empiricalLpNorm_smul {m : ℕ} {q : ℝ} (hq : q ≠ 0) (c : ℝ) (z : Fin m → ℝ) :
    empiricalLpNorm q (c • z) = |c| * empiricalLpNorm q z := by
  have hsum_nn : 0 ≤ ∑ i : Fin m, |z i| ^ q :=
    sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (z i)) q
  have hsum_eq : ∑ i : Fin m, |(c • z) i| ^ q = |c| ^ q * ∑ i : Fin m, |z i| ^ q := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (z i))]
  rw [empiricalLpNorm_def, empiricalLpNorm_def, hsum_eq,
    show (m : ℝ)⁻¹ * (|c| ^ q * ∑ i : Fin m, |z i| ^ q) =
      |c| ^ q * ((m : ℝ)⁻¹ * ∑ i : Fin m, |z i| ^ q) by ring,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) q)
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) hsum_nn),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hq, Real.rpow_one]

/-- Minkowski subadditivity for `empiricalLpNorm` when `1 ≤ q`. -/
theorem empiricalLpNorm_add_le {m : ℕ} {q : ℝ} (hq : 1 ≤ q) (z z' : Fin m → ℝ) :
    empiricalLpNorm q (z + z') ≤ empiricalLpNorm q z + empiricalLpNorm q z' := by
  have hinv_nn : 0 ≤ ((m : ℝ)⁻¹) ^ (1 / q) :=
    Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (1 / q)
  have hfactor : ∀ w : Fin m → ℝ,
      empiricalLpNorm q w = ((m : ℝ)⁻¹) ^ (1 / q) * (∑ i : Fin m, |w i| ^ q) ^ (1 / q) :=
    fun w ↦ by
      rw [empiricalLpNorm_def, Real.mul_rpow (inv_nonneg.mpr (Nat.cast_nonneg m))
        (sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (w i)) q)]
  rw [hfactor (z + z'), hfactor z, hfactor z', ← mul_add]
  exact mul_le_mul_of_nonneg_left (Real.Lp_add_le univ z z' hq) hinv_nn

/-- Uniform coordinate bound for `empiricalLpNorm`: if `1 ≤ m`, `0 < q`, and `|z i| ≤ M` for all
`i : Fin m`, then `empiricalLpNorm q z ≤ M`. -/
theorem empiricalLpNorm_le_of_abs_le {m : ℕ} {q M : ℝ} (hm : 1 ≤ m) (hq : 0 < q)
    {z : Fin m → ℝ} (hz : ∀ i, |z i| ≤ M) :
    empiricalLpNorm q z ≤ M := by
  have hM_nn : 0 ≤ M := (abs_nonneg (z ⟨0, hm⟩)).trans (hz ⟨0, hm⟩)
  have hmul_le :
      (m : ℝ)⁻¹ * ∑ i : Fin m, |z i| ^ q ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, M ^ q :=
    mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg (z i)) (hz i) hq.le)
      (inv_nonneg.mpr (Nat.cast_nonneg m))
  calc empiricalLpNorm q z
      ≤ ((m : ℝ)⁻¹ * ∑ _i : Fin m, M ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow
          (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
            (sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (z i)) q))
          hmul_le (by positivity)
    _ = empiricalLpNorm q (fun _ : Fin m ↦ M) := by
        simp [empiricalLpNorm_def, abs_of_nonneg hM_nn]
    _ = M := by rw [empiricalLpNorm_const hm hq.ne', abs_of_nonneg hM_nn]

/-- For `1 ≤ m` and `1 ≤ q`, `empiricalLpNorm q` is convex on the nonnegative orthant
`{z : Fin m → ℝ | ∀ i, 0 ≤ z i}`. -/
theorem convexOn_empiricalLpNorm_nonneg {m : ℕ} {q : ℝ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    ConvexOn ℝ {z : Fin m → ℝ | ∀ i, 0 ≤ z i} (empiricalLpNorm q) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hq_ne : q ≠ 0 := by linarith
  refine ⟨fun z hz z' hz' a b ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hz i)) (mul_nonneg hb (hz' i)),
    fun z hz z' hz' a b ha hb _ ↦ ?_⟩
  have haz : ∀ i, 0 ≤ (a • z) i := fun i ↦ mul_nonneg ha (hz i)
  have hbz' : ∀ i, 0 ≤ (b • z') i := fun i ↦ mul_nonneg hb (hz' i)
  calc empiricalLpNorm q (a • z + b • z')
      = (m : ℝ) ^ (-(1 / q)) * (∑ i : Fin m, ((a • z) i + (b • z') i) ^ q) ^ (1 / q) := by
        rw [empiricalLpNorm_eq_rpow_mul hm]
        congr 2; refine sum_congr rfl fun i _ ↦ ?_
        rw [Pi.add_apply, abs_of_nonneg (add_nonneg (haz i) (hbz' i))]
    _ ≤ (m : ℝ) ^ (-(1 / q)) *
          ((∑ i : Fin m, ((a • z) i) ^ q) ^ (1 / q) +
            (∑ i : Fin m, ((b • z') i) ^ q) ^ (1 / q)) :=
        mul_le_mul_of_nonneg_left
          (Real.Lp_add_le_of_nonneg univ hq (fun i _ ↦ haz i) (fun i _ ↦ hbz' i))
          (Real.rpow_nonneg hm_pos.le _)
    _ = empiricalLpNorm q (a • z) + empiricalLpNorm q (b • z') := by
        rw [mul_add, empiricalLpNorm_eq_rpow_mul hm (a • z),
          empiricalLpNorm_eq_rpow_mul hm (b • z')]
        simp_rw [abs_of_nonneg (haz _), abs_of_nonneg (hbz' _)]
    _ = a * empiricalLpNorm q z + b * empiricalLpNorm q z' := by
        rw [empiricalLpNorm_smul hq_ne, empiricalLpNorm_smul hq_ne, abs_of_nonneg ha,
          abs_of_nonneg hb]

private lemma lq_norm_le_l2_norm {m : ℕ} {q : ℝ} (hq : 2 ≤ q) (w : Fin m → ℝ) :
    (∑ i : Fin m, |w i| ^ q) ^ (1 / q) ≤ Real.sqrt (∑ i : Fin m, w i ^ 2) := by
  have hq_pos : 0 < q := by linarith
  set R : ℝ := Real.sqrt (∑ i : Fin m, w i ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  rcases hR_nn.eq_or_lt with hR0 | hR_pos
  · have hw0 : ∀ i : Fin m, w i = 0 := fun i ↦ by
      have hsq : R ^ 2 = ∑ j : Fin m, w j ^ 2 :=
        Real.sq_sqrt (sum_nonneg fun j _ ↦ sq_nonneg (w j))
      have hsum0 : ∑ j : Fin m, w j ^ 2 = 0 := by linarith [show R ^ 2 = 0 by rw [← hR0]; ring]
      exact sq_eq_zero_iff.mp (le_antisymm
        ((single_le_sum (fun j _ ↦ sq_nonneg (w j)) (mem_univ i)).trans_eq hsum0)
        (sq_nonneg (w i)))
    simp [hw0, Real.zero_rpow hq_pos.ne', Real.zero_rpow (inv_ne_zero hq_pos.ne'), hR_nn]
  · have hR_sq : R ^ 2 = ∑ i : Fin m, w i ^ 2 :=
      Real.sq_sqrt (sum_nonneg fun i _ ↦ sq_nonneg (w i))
    have hcoord_le : ∀ i : Fin m, |w i| / R ≤ 1 := fun i ↦ by
      rw [div_le_one hR_pos, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (single_le_sum (fun j _ ↦ sq_nonneg (w j)) (mem_univ i))
    have hdiv_sum : ∑ i : Fin m, (|w i| / R) ^ q ≤ 1 := by
      calc ∑ i : Fin m, (|w i| / R) ^ q
          ≤ ∑ i : Fin m, (|w i| / R) ^ (2 : ℝ) := sum_le_sum fun i _ ↦
            Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg (w i)) hR_pos.le)
              (hcoord_le i) (by norm_num) hq
        _ = ∑ i : Fin m, w i ^ 2 / R ^ 2 :=
            sum_congr rfl fun i _ ↦ by rw [Real.rpow_two, div_pow, sq_abs]
        _ = (∑ i : Fin m, w i ^ 2) / R ^ 2 := (sum_div univ _ _).symm
        _ = 1 := by rw [← hR_sq, div_self (pow_ne_zero 2 hR_pos.ne')]
    have hsum_le : ∑ i : Fin m, |w i| ^ q ≤ R ^ q := by
      rw [show ∑ i : Fin m, |w i| ^ q = R ^ q * ∑ i : Fin m, (|w i| / R) ^ q by
        rw [mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
        rw [Real.div_rpow (abs_nonneg (w i)) hR_pos.le,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos hR_pos q).ne']]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hR_pos.le q) hdiv_sum
    calc (∑ i : Fin m, |w i| ^ q) ^ (1 / q)
        ≤ (R ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (w i)) q)
            hsum_le (by positivity)
      _ = R := by rw [← Real.rpow_mul hR_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]

private lemma lp_sub_le_of_nonneg {m : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {u v : Fin m → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    (∑ i : Fin m, |u i| ^ q) ^ (1 / q) - (∑ i : Fin m, |v i| ^ q) ^ (1 / q) ≤
      (∑ i : Fin m, |u i - v i| ^ q) ^ (1 / q) := by
  have hle : (∑ i : Fin m, u i ^ q) ^ (1 / q) ≤
      (∑ i : Fin m, (v i + |u i - v i|) ^ q) ^ (1 / q) :=
    Real.rpow_le_rpow (sum_nonneg fun i _ ↦ Real.rpow_nonneg (hu i) q)
      (sum_le_sum fun i _ ↦ Real.rpow_le_rpow (hu i)
        (by linarith [le_abs_self (u i - v i)]) (by linarith))
      (by positivity)
  have htri := hle.trans
    (Real.Lp_add_le_of_nonneg univ hq (fun i _ ↦ hv i) (fun i _ ↦ abs_nonneg _))
  simp_rw [abs_of_nonneg (hu _), abs_of_nonneg (hv _)]
  linarith

/-- **Sharp Euclidean Lipschitz continuity of `empiricalLpNorm` (`q ≥ 2`).** For `1 ≤ m`, `2 ≤ q`,
and nonnegative vectors `z, z' : Fin m → ℝ`,
`|empiricalLpNorm q z - empiricalLpNorm q z'| ≤ m ^ (-(1 / q)) * √(∑ i, (z i - z' i) ^ 2)`. -/
theorem abs_empiricalLpNorm_sub_le_rpow_mul_dist {m : ℕ} {q : ℝ} (hm : 1 ≤ m) (hq : 2 ≤ q)
    {z z' : Fin m → ℝ} (hz : ∀ i, 0 ≤ z i) (hz' : ∀ i, 0 ≤ z' i) :
    |empiricalLpNorm q z - empiricalLpNorm q z'| ≤
      (m : ℝ) ^ (-(1 / q)) * Real.sqrt (∑ i : Fin m, (z i - z' i) ^ 2) := by
  have hq1 : 1 ≤ q := by linarith
  have h1 := lp_sub_le_of_nonneg hq1 hz hz'
  have h2 : (∑ i : Fin m, |z' i| ^ q) ^ (1 / q) - (∑ i : Fin m, |z i| ^ q) ^ (1 / q) ≤
      (∑ i : Fin m, |z i - z' i| ^ q) ^ (1 / q) := by
    simpa [abs_sub_comm] using lp_sub_le_of_nonneg hq1 hz' hz
  rw [empiricalLpNorm_eq_rpow_mul hm z, empiricalLpNorm_eq_rpow_mul hm z', ← mul_sub, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)]
  exact mul_le_mul_of_nonneg_left ((abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (lq_norm_le_l2_norm hq _))
    (Real.rpow_nonneg (Nat.cast_nonneg m) _)

/-- Continuity of `empiricalLpNorm q` on `Fin m → ℝ` for `0 < q`. -/
@[fun_prop]
theorem continuous_empiricalLpNorm {m : ℕ} {q : ℝ} (hq : 0 < q) :
    Continuous (empiricalLpNorm q : (Fin m → ℝ) → ℝ) := by
  unfold empiricalLpNorm
  exact (continuous_const.mul (continuous_finsetSum univ fun i _ ↦
    (continuous_apply i).abs.rpow_const fun _ ↦ Or.inr hq.le)).rpow_const
      fun _ ↦ Or.inr (by positivity)

/-- Borel measurability of `empiricalLpNorm q` on `Fin m → ℝ` for `0 < q`. -/
@[fun_prop]
theorem measurable_empiricalLpNorm {m : ℕ} {q : ℝ} (hq : 0 < q) :
    Measurable (empiricalLpNorm q : (Fin m → ℝ) → ℝ) :=
  (continuous_empiricalLpNorm hq).measurable

/-! ### 2. Empirical $L_q$ norm concentration for bounded independent coordinates -/

section Concentration

private lemma measurePreserving_coordMap {α : Type*} [MeasurableSpace α] {m : ℕ}
    (μ : Fin m → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {g : α → ℝ} (hg_meas : Measurable g) :
    MeasurePreserving (fun (ω : Fin m → α) (i : Fin m) ↦ g (ω i))
      (Measure.pi μ) (Measure.pi fun i ↦ (μ i).map g) := by
  let _ : ∀ i, IsProbabilityMeasure ((μ i).map g) :=
    fun _ ↦ (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr inferInstance
  exact measurePreserving_pi μ (fun i ↦ (μ i).map g) fun _ ↦ ⟨hg_meas, rfl⟩

private lemma ae_mem_Icc_map_of_bdd {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {M : ℝ} {g : α → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ x, 0 ≤ g x ∧ g x ≤ M) :
    ∀ᵐ y ∂ν.map g, y ∈ Set.Icc (0 : ℝ) M := by
  rw [ae_iff]
  change (ν.map g) (Set.Icc (0 : ℝ) M)ᶜ = 0
  rw [Measure.map_apply hg_meas isClosed_Icc.measurableSet.compl]
  convert measure_empty (μ := ν)
  ext x
  simp [Set.mem_Icc, hg_bdd x]

private lemma convexOn_empiricalLpNorm_box {m : ℕ} {q M : ℝ} (hm : 1 ≤ m) (hq : 2 ≤ q) :
    ConvexOn ℝ (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) M) (empiricalLpNorm q) :=
  (convexOn_empiricalLpNorm_nonneg hm (by linarith)).subset
    (fun _ hz i ↦ (hz i (Set.mem_univ i)).1) (convex_pi fun _ _ ↦ convex_Icc 0 M)

private lemma rpow_neg_one_div_sq {m : ℕ} {q : ℝ} :
    ((m : ℝ) ^ (-(1 / q))) ^ 2 = (m : ℝ) ^ (-(2 / q)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
  congr 1; push_cast; ring

/-- **Talagrand variance bound for empirical `L_q` norms (`q ≥ 2`).** For `1 ≤ m`, `2 ≤ q`,
`0 < M`, independent coordinates under `Measure.pi μ`, and a measurable map `g : α → ℝ` taking
values in `[0, M]`, the variance of `ω ↦ empiricalLpNorm q (fun i ↦ g (ω i))` is at most
`16 * M ^ 2 * m ^ (-(2 / q))`. -/
theorem variance_empiricalLpNorm_le {α : Type*} [MeasurableSpace α] {m : ℕ} {q M : ℝ}
    (hm : 1 ≤ m) (hq : 2 ≤ q) (hM : 0 < M)
    (μ : Fin m → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {g : α → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ x, 0 ≤ g x ∧ g x ≤ M) :
    variance (fun ω : Fin m → α ↦ empiricalLpNorm q (fun i ↦ g (ω i))) (Measure.pi μ) ≤
      16 * M ^ 2 * (m : ℝ) ^ (-(2 / q)) := by
  let ν : Fin m → Measure ℝ := fun i ↦ (μ i).map g
  let _ : ∀ i, IsProbabilityMeasure (ν i) :=
    fun _ ↦ (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr inferInstance
  have hmp := measurePreserving_coordMap μ hg_meas
  have hf_meas : Measurable (empiricalLpNorm q : (Fin m → ℝ) → ℝ) :=
    measurable_empiricalLpNorm (by linarith)
  have hvar_eq :
      variance (fun ω : Fin m → α ↦ empiricalLpNorm q (fun i ↦ g (ω i))) (Measure.pi μ) =
        variance (empiricalLpNorm q) (Measure.pi ν) := by
    change variance ((empiricalLpNorm q) ∘ fun ω i ↦ g (ω i)) (Measure.pi μ) = _
    rw [← variance_map hf_meas.aemeasurable hmp.measurable.aemeasurable, hmp.map_eq]
  rw [hvar_eq]
  refine (talagrand_convex_lipschitz_variance_le ν
    (a := fun _ ↦ 0) (b := fun _ ↦ M) (D := M) (L := (m : ℝ) ^ (-(1 / q)))
    (fun i ↦ ae_mem_Icc_map_of_bdd (μ i) hg_meas hg_bdd)
    hM (fun _ ↦ by simp) hf_meas (convexOn_empiricalLpNorm_box hm hq)
    (fun _ hx _ hy ↦ abs_empiricalLpNorm_sub_le_rpow_mul_dist hm hq
      (fun i ↦ (hx i (Set.mem_univ i)).1) (fun i ↦ (hy i (Set.mem_univ i)).1))
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _)).trans_eq ?_
  rw [rpow_neg_one_div_sq]; ring

/-- **Two-sided sub-Gaussian concentration for empirical `L_q` norms (`q ≥ 2`).** For `1 ≤ m`,
`2 ≤ q`, `0 < M`, independent coordinates under `Measure.pi μ`, a measurable observable
`g : α → ℝ` with `0 ≤ g x ≤ M`, and any threshold `0 ≤ s`, the empirical `L_q` norm concentrates
around its expectation with sub-Gaussian variance proxy `32 * M ^ 2 * m ^ (-(2 / q))`. -/
theorem measureReal_abs_empiricalLpNorm_sub_integral_ge_le
    {α : Type*} [MeasurableSpace α] {m : ℕ} {q M : ℝ}
    (hm : 1 ≤ m) (hq : 2 ≤ q) (hM : 0 < M)
    (μ : Fin m → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {g : α → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ x, 0 ≤ g x ∧ g x ≤ M)
    {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi μ).real {ω : Fin m → α |
      s ≤ |empiricalLpNorm q (fun i ↦ g (ω i)) -
        ∫ ω', empiricalLpNorm q (fun i ↦ g (ω' i)) ∂(Measure.pi μ)|} ≤
      4 * Real.exp (-(s ^ 2) / (64 * M ^ 2 * (m : ℝ) ^ (-(2 / q)))) := by
  let ν : Fin m → Measure ℝ := fun i ↦ (μ i).map g
  let _ : ∀ i, IsProbabilityMeasure (ν i) :=
    fun _ ↦ (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr inferInstance
  have hmp := measurePreserving_coordMap μ hg_meas
  have hf_meas : Measurable (empiricalLpNorm q : (Fin m → ℝ) → ℝ) :=
    measurable_empiricalLpNorm (by linarith)
  have hint_eq :
      ∫ ω', empiricalLpNorm q (fun i ↦ g (ω' i)) ∂(Measure.pi μ) =
        ∫ z, empiricalLpNorm q z ∂(Measure.pi ν) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf_meas.aestronglyMeasurable]
  let E : Set (Fin m → ℝ) :=
    {z | s ≤ |empiricalLpNorm q z - ∫ y, empiricalLpNorm q y ∂(Measure.pi ν)|}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (hf_meas.sub measurable_const))
  have hprob_eq :
      (Measure.pi μ).real {ω : Fin m → α |
        s ≤ |empiricalLpNorm q (fun i ↦ g (ω i)) -
          ∫ ω', empiricalLpNorm q (fun i ↦ g (ω' i)) ∂(Measure.pi μ)|} =
        (Measure.pi ν).real E := by
    calc (Measure.pi μ).real {ω : Fin m → α |
          s ≤ |empiricalLpNorm q (fun i ↦ g (ω i)) -
            ∫ ω', empiricalLpNorm q (fun i ↦ g (ω' i)) ∂(Measure.pi μ)|}
        = (Measure.pi μ).real ((fun ω i ↦ g (ω i)) ⁻¹' E) := by
          rw [hint_eq]; rfl
      _ = ((Measure.pi μ).map (fun ω i ↦ g (ω i))).real E :=
          (map_measureReal_apply hmp.measurable hE_meas).symm
      _ = (Measure.pi ν).real E := by rw [hmp.map_eq]
  rw [hprob_eq]
  refine (talagrand_convex_lipschitz_mean_two_sided ν
    (a := fun _ ↦ 0) (b := fun _ ↦ M) (D := M) (L := (m : ℝ) ^ (-(1 / q)))
    (fun i ↦ ae_mem_Icc_map_of_bdd (μ i) hg_meas hg_bdd)
    hM (fun _ ↦ by simp) hf_meas (convexOn_empiricalLpNorm_box hm hq)
    (fun _ hx _ hy ↦ abs_empiricalLpNorm_sub_le_rpow_mul_dist hm hq
      (fun i ↦ (hx i (Set.mem_univ i)).1) (fun i ↦ (hy i (Set.mem_univ i)).1))
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _) hs).trans_eq ?_
  congr 2; rw [rpow_neg_one_div_sq]; ring

/-- **High-probability level-`δ` tail bound for empirical `L_q` norms (`q ≥ 2`).** For `1 ≤ m`,
`2 ≤ q`, `0 < M`, and `0 < δ ≤ 1`, the deviation of `empiricalLpNorm q (fun i ↦ g (ω i))` from its
expectation exceeds `8 * M * m ^ (-(1 / q)) * √(log (4 / δ))` with probability at most `δ`. -/
theorem measureReal_abs_empiricalLpNorm_sub_integral_gt_delta_le
    {α : Type*} [MeasurableSpace α] {m : ℕ} {q M δ : ℝ}
    (hm : 1 ≤ m) (hq : 2 ≤ q) (hM : 0 < M)
    (μ : Fin m → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {g : α → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ x, 0 ≤ g x ∧ g x ≤ M)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi μ).real {ω : Fin m → α |
      8 * M * (m : ℝ) ^ (-(1 / q)) * Real.sqrt (Real.log (4 / δ)) <
        |empiricalLpNorm q (fun i ↦ g (ω i)) -
          ∫ ω', empiricalLpNorm q (fun i ↦ g (ω' i)) ∂(Measure.pi μ)|} ≤ δ := by
  set s : ℝ := 8 * M * (m : ℝ) ^ (-(1 / q)) * Real.sqrt (Real.log (4 / δ))
  have hm_rpow_pos : 0 < (m : ℝ) ^ (-(2 / q)) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _
  have hlog_nn : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hsub :
      {ω : Fin m → α |
        s < |empiricalLpNorm q (fun i ↦ g (ω i)) -
          ∫ ω', empiricalLpNorm q (fun i ↦ g (ω' i)) ∂(Measure.pi μ)|} ⊆
      {ω : Fin m → α |
        s ≤ |empiricalLpNorm q (fun i ↦ g (ω i)) -
          ∫ ω', empiricalLpNorm q (fun i ↦ g (ω' i)) ∂(Measure.pi μ)|} :=
    fun _ hω ↦ le_of_lt (show s < _ from hω)
  calc (Measure.pi μ).real {ω : Fin m → α |
        s < |empiricalLpNorm q (fun i ↦ g (ω i)) -
          ∫ ω', empiricalLpNorm q (fun i ↦ g (ω' i)) ∂(Measure.pi μ)|}
      ≤ (Measure.pi μ).real {ω : Fin m → α |
          s ≤ |empiricalLpNorm q (fun i ↦ g (ω i)) -
            ∫ ω', empiricalLpNorm q (fun i ↦ g (ω' i)) ∂(Measure.pi μ)|} :=
        measureReal_mono hsub
    _ ≤ 4 * Real.exp (-(s ^ 2) / (64 * M ^ 2 * (m : ℝ) ^ (-(2 / q)))) :=
        measureReal_abs_empiricalLpNorm_sub_integral_ge_le hm hq hM μ hg_meas hg_bdd
          (by positivity)
    _ = δ := by
        have hs_sq : s ^ 2 = 64 * M ^ 2 * (m : ℝ) ^ (-(2 / q)) * Real.log (4 / δ) := by
          dsimp [s]
          rw [mul_pow, mul_pow, mul_pow, rpow_neg_one_div_sq, Real.sq_sqrt hlog_nn]; ring
        have hden_ne : 64 * M ^ 2 * (m : ℝ) ^ (-(2 / q)) ≠ 0 := by positivity
        rw [hs_sq, neg_div, mul_div_cancel_left₀ _ hden_ne, Real.exp_neg,
          Real.exp_log (by positivity)]
        field_simp [hδ0.ne']

/-- **High-probability `(1 - δ)` confidence bound for empirical `L_q` norms (`q ≥ 2`).** With
probability at least `1 - δ` under `Measure.pi μ`, the empirical `L_q` norm lies within
`8 * M * m ^ (-(1 / q)) * √(log (4 / δ))` of its expectation. -/
theorem one_sub_le_measureReal_abs_empiricalLpNorm_sub_integral_le
    {α : Type*} [MeasurableSpace α] {m : ℕ} {q M δ : ℝ}
    (hm : 1 ≤ m) (hq : 2 ≤ q) (hM : 0 < M)
    (μ : Fin m → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {g : α → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ x, 0 ≤ g x ∧ g x ≤ M)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi μ).real {ω : Fin m → α |
      |empiricalLpNorm q (fun i ↦ g (ω i)) -
        ∫ ω', empiricalLpNorm q (fun i ↦ g (ω' i)) ∂(Measure.pi μ)| ≤
          8 * M * (m : ℝ) ^ (-(1 / q)) * Real.sqrt (Real.log (4 / δ))} := by
  set s : ℝ := 8 * M * (m : ℝ) ^ (-(1 / q)) * Real.sqrt (Real.log (4 / δ))
  let G : Set (Fin m → α) := {ω |
    |empiricalLpNorm q (fun i ↦ g (ω i)) -
      ∫ ω', empiricalLpNorm q (fun i ↦ g (ω' i)) ∂(Measure.pi μ)| ≤ s}
  have huniv : (1 : ℝ) ≤ (Measure.pi μ).real G + (Measure.pi μ).real Gᶜ := by
    rw [← probReal_univ (μ := Measure.pi μ), ← Set.union_compl_self G]
    exact measureReal_union_le G Gᶜ
  have hcompl :
      Gᶜ = {ω : Fin m → α |
        s < |empiricalLpNorm q (fun i ↦ g (ω i)) -
          ∫ ω', empiricalLpNorm q (fun i ↦ g (ω' i)) ∂(Measure.pi μ)|} := by
    ext ω; simp [G]
  have hbad := measureReal_abs_empiricalLpNorm_sub_integral_gt_delta_le hm hq hM μ hg_meas hg_bdd
    hδ0 hδ1
  rw [← hcompl] at hbad
  linarith

end Concentration

/-! ### 3. Jensen upper bound and downward bias bound for i.i.d. observables -/

section Bias

private lemma integrable_and_integral_empMean {α : Type*} [MeasurableSpace α] {m : ℕ}
    (hm : 1 ≤ m) (μ : Measure α) [IsProbabilityMeasure μ]
    {φ : α → ℝ} (hφ : Integrable φ μ) :
    Integrable (fun ω : Fin m → α ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, φ (ω i))
        (Measure.pi fun _ : Fin m ↦ μ) ∧
      (∫ ω : Fin m → α, ((m : ℝ)⁻¹ * ∑ i : Fin m, φ (ω i))
        ∂(Measure.pi fun _ : Fin m ↦ μ)) = ∫ x, φ x ∂μ := by
  let P : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ μ
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hcoord_int : ∀ i : Fin m, Integrable (fun ω : Fin m → α ↦ φ (ω i)) P := fun i ↦
    ((measurePreserving_eval (fun _ : Fin m ↦ μ) i).integrable_comp
      hφ.aestronglyMeasurable).mpr hφ
  have hcoord_eq : ∀ i : Fin m, (∫ ω : Fin m → α, φ (ω i) ∂P) = ∫ x, φ x ∂μ := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ μ) i
    have hφ_map : AEStronglyMeasurable φ (P.map (Function.eval i)) := by
      rw [hmp.map_eq]; exact hφ.aestronglyMeasurable
    calc ∫ ω : Fin m → α, φ (ω i) ∂P
        = ∫ x, φ x ∂(P.map (Function.eval i)) :=
          (integral_map hmp.measurable.aemeasurable hφ_map).symm
      _ = ∫ x, φ x ∂μ := by rw [hmp.map_eq]
  refine ⟨(integrable_finsetSum univ fun i _ ↦ hcoord_int i).const_mul (m : ℝ)⁻¹, ?_⟩
  rw [integral_const_mul, integral_finsetSum univ fun i _ ↦ hcoord_int i]
  simp_rw [hcoord_eq]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hm_ne]

private lemma rpow_le_one_add {y p : ℝ} (hy : 0 ≤ y) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    y ^ p ≤ 1 + y := by
  rcases le_or_gt y 1 with hy1 | hy1
  · calc y ^ p ≤ 1 ^ p := Real.rpow_le_rpow hy hy1 hp0
      _ = 1 := Real.one_rpow p
      _ ≤ 1 + y := by linarith
  · calc y ^ p ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1.le hp1
      _ = y := Real.rpow_one y
      _ ≤ 1 + y := by linarith

private lemma quadratic_lower_rpow {q t : ℝ} (hq : 1 ≤ q) (ht : 0 ≤ t) :
    1 + (1 / q) * (t - 1) - 2 * (t - 1) ^ 2 ≤ t ^ (1 / q) := by
  set α : ℝ := 1 / q
  have hα0 : 0 < α := one_div_pos.mpr (by linarith)
  have hα1 : α ≤ 1 := div_le_one_of_le₀ hq (by positivity)
  rcases le_or_gt t (1 / 2) with ht_half | ht_half
  · have hpoly : 1 + α * (t - 1) - 2 * (t - 1) ^ 2 ≤ t := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - t by linarith)
        (show 0 ≤ 2 * (1 - t) - 1 + α by linarith)]
    exact hpoly.trans
      (by simpa using Real.rpow_le_rpow_of_exponent_ge' ht (by linarith) hα0.le hα1)
  · have ht_pos : 0 < t := by linarith
    have hden_pos : 0 < t + α * (1 - t) := by
      rw [show t + α * (1 - t) = α + (1 - α) * t by ring]
      exact add_pos_of_pos_of_nonneg hα0 (mul_nonneg (by linarith) ht_pos.le)
    have hamgm : (t ^ α)⁻¹ ≤ (t + α * (1 - t)) / t := by
      calc (t ^ α)⁻¹
          = (t⁻¹) ^ α * (1 : ℝ) ^ (1 - α) := by
            rw [Real.inv_rpow ht_pos.le α, Real.one_rpow, mul_one]
        _ ≤ α * t⁻¹ + (1 - α) * 1 :=
            Real.geom_mean_le_arith_mean2_weighted hα0.le (by linarith)
              (inv_nonneg.mpr ht_pos.le) zero_le_one (by ring)
        _ = (t + α * (1 - t)) / t := by field_simp [ht_pos.ne']; ring
    have hrat_le : t / (t + α * (1 - t)) ≤ t ^ α := by
      refine (inv_le_inv₀ (Real.rpow_pos_of_pos ht_pos α) (div_pos ht_pos hden_pos)).mp ?_
      simpa [inv_div] using hamgm
    have hquad_le : 1 + α * (t - 1) - 2 * (t - 1) ^ 2 ≤ t / (t + α * (1 - t)) := by
      rw [le_div_iff₀ hden_pos]
      have hident :
          t - (1 + α * (t - 1) - 2 * (t - 1) ^ 2) * (t + α * (1 - t)) =
            (t - 1) ^ 2 * (2 - α * (1 - α) + 2 * (1 - α) * (t - 1)) := by ring
      have hfac_nn : 0 ≤ 2 - α * (1 - α) + 2 * (1 - α) * (t - 1) := by
        have hlin : -(1 - α) ≤ 2 * (1 - α) * (t - 1) := by nlinarith
        nlinarith [sq_nonneg α]
      linarith [mul_nonneg (sq_nonneg (t - 1)) hfac_nn]
    exact hquad_le.trans hrat_le

/-- **Jensen's upper bound for empirical `L_q` norms (`q ≥ 1`).** For an i.i.d. sample of size
`m ≥ 1` from a probability measure `μ` and a nonnegative measurable observable `g : α → ℝ` with
`g ^ q` integrable under `μ`, the expected empirical `L_q` norm is at most the population `L_q`
norm `(∫ x, g x ^ q ∂μ) ^ (1 / q)`. -/
theorem integral_empiricalLpNorm_le_rpow_integral
    {α : Type*} [MeasurableSpace α] {m : ℕ} {q : ℝ}
    (hm : 1 ≤ m) (hq : 1 ≤ q) (μ : Measure α) [IsProbabilityMeasure μ]
    {g : α → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable (fun x ↦ g x ^ q) μ) :
    ∫ ω : Fin m → α, empiricalLpNorm q (fun i ↦ g (ω i)) ∂(Measure.pi fun _ : Fin m ↦ μ) ≤
      (∫ x, g x ^ q ∂μ) ^ (1 / q) := by
  let P : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ μ
  have hq_pos : 0 < q := by linarith
  have hα1 : 1 / q ≤ 1 := div_le_one_of_le₀ hq (by positivity)
  let Y : (Fin m → α) → ℝ := fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, g (ω i) ^ q
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
      (sum_nonneg fun i _ ↦ Real.rpow_nonneg (hg_nn (ω i)) q)
  have hY_meas : Measurable Y :=
    measurable_const.mul <| Finset.measurable_sum univ fun i _ ↦
      (hg_meas.comp (measurable_pi_apply i)).pow_const q
  obtain ⟨hY_int, hY_mean⟩ := integrable_and_integral_empMean hm μ hg_int
  have hf_eq : ∀ ω, empiricalLpNorm q (fun i ↦ g (ω i)) = (Y ω) ^ (1 / q) := fun ω ↦ by
    simp [empiricalLpNorm_def, Y, abs_of_nonneg (hg_nn _)]
  have hf_int : Integrable (fun ω ↦ (Y ω) ^ (1 / q)) P := by
    refine ((integrable_const (1 : ℝ)).add hY_int).mono'
      (hY_meas.pow_const (1 / q)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hY_nn ω) (1 / q))]
    exact rpow_le_one_add (hY_nn ω) (by positivity) hα1
  simp_rw [hf_eq]
  calc ∫ ω, (Y ω) ^ (1 / q) ∂P
      ≤ (∫ ω, Y ω ∂P) ^ (1 / q) :=
        ConcaveOn.le_map_integral (Real.concaveOn_rpow (by positivity) hα1)
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity))
          isClosed_Ici (Filter.Eventually.of_forall hY_nn) hY_int hf_int
    _ = (∫ x, g x ^ q ∂μ) ^ (1 / q) := by rw [hY_mean]

private lemma integral_empMean_sub_sq_le {α : Type*} [MeasurableSpace α] {m : ℕ}
    (hm : 1 ≤ m) (μ : Measure α) [IsProbabilityMeasure μ]
    {u : α → ℝ} (hu_meas : Measurable u) (hu_bdd : ∀ x, 0 ≤ u x ∧ u x ≤ 1) :
    ∫ ω : Fin m → α, ((m : ℝ)⁻¹ * ∑ i : Fin m, u (ω i) - ∫ x, u x ∂μ) ^ 2
      ∂(Measure.pi fun _ : Fin m ↦ μ) ≤ (∫ x, u x ∂μ) / (m : ℝ) := by
  let P : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ μ
  let Ubar : (Fin m → α) → ℝ := fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, u (ω i)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hu_lp2 : MemLp u 2 μ :=
    MemLp.of_bound hu_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hu_bdd x).1]; exact (hu_bdd x).2)
  have hu_int : Integrable u μ := hu_lp2.integrable one_le_two
  have hUbar_meas : Measurable Ubar :=
    measurable_const.mul <| Finset.measurable_sum univ fun i _ ↦
      hu_meas.comp (measurable_pi_apply i)
  obtain ⟨_, hUbar_mean⟩ := integrable_and_integral_empMean hm μ hu_int
  have hvar_eq : ∫ ω, (Ubar ω - ∫ x, u x ∂μ) ^ 2 ∂P = variance Ubar P := by
    rw [variance_eq_integral hUbar_meas.aemeasurable, hUbar_mean]
  have hvar_sum : variance Ubar P = (m : ℝ)⁻¹ ^ 2 * ∑ _i : Fin m, variance u μ := by
    dsimp [Ubar]; rw [variance_const_mul]; congr 1
    rw [show (fun ω : Fin m → α ↦ ∑ i : Fin m, u (ω i)) =
        ∑ i : Fin m, fun ω : Fin m → α ↦ u (ω i) by ext ω; simp,
      variance_sum_pi (μ := fun _ : Fin m ↦ μ) (X := fun _ ↦ u) (fun _ ↦ hu_lp2)]
  have hvar_u : variance u μ ≤ ∫ x, u x ∂μ := by
    have hbd := variance_le_sub_mul_sub (μ := μ) (a := 0) (b := 1)
      (Filter.Eventually.of_forall fun x ↦ ⟨(hu_bdd x).1, (hu_bdd x).2⟩)
      hu_meas.aemeasurable
    have hμu_nn : 0 ≤ ∫ x, u x ∂μ := integral_nonneg fun x ↦ (hu_bdd x).1
    have hμu_le1 : ∫ x, u x ∂μ ≤ 1 :=
      (integral_mono hu_int (integrable_const 1) fun x ↦ (hu_bdd x).2).trans_eq (by simp)
    nlinarith [hbd, hμu_nn, hμu_le1]
  rw [hvar_eq, hvar_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * variance u μ)
      ≤ (m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * ∫ x, u x ∂μ) := by gcongr
    _ = (∫ x, u x ∂μ) / (m : ℝ) := by field_simp [hm_pos.ne']

private lemma rpow_integral_sub_integral_rpow_empMean_le {α : Type*} [MeasurableSpace α]
    {m : ℕ} {q : ℝ} (hm : 1 ≤ m) (hq : 1 ≤ q) (μ : Measure α) [IsProbabilityMeasure μ]
    {u : α → ℝ} (hu_meas : Measurable u) (hu_bdd : ∀ x, 0 ≤ u x ∧ u x ≤ 1) :
    (∫ x, u x ∂μ) ^ (1 / q) -
      ∫ ω : Fin m → α, ((m : ℝ)⁻¹ * ∑ i : Fin m, u (ω i)) ^ (1 / q)
        ∂(Measure.pi fun _ : Fin m ↦ μ) ≤
      2 * (m : ℝ) ^ (-(1 / q)) := by
  let P : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ μ
  let Ubar : (Fin m → α) → ℝ := fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, u (ω i)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hu_int : Integrable u μ :=
    (MemLp.of_bound hu_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hu_bdd x).1]; exact (hu_bdd x).2)).integrable one_le_two
  set μu : ℝ := ∫ x, u x ∂μ
  have hμu_nn : 0 ≤ μu := integral_nonneg fun x ↦ (hu_bdd x).1
  have hUbar_nn : ∀ ω, 0 ≤ Ubar ω := fun ω ↦
    mul_nonneg (inv_nonneg.mpr hm_pos.le) (sum_nonneg fun i _ ↦ (hu_bdd (ω i)).1)
  have hUbar_bdd : ∀ ω, Ubar ω ≤ 1 := fun ω ↦ by
    calc (m : ℝ)⁻¹ * ∑ i : Fin m, u (ω i)
        ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ (hu_bdd (ω i)).2)
            (inv_nonneg.mpr hm_pos.le)
      _ = 1 := by simp [hm_pos.ne']
  -- Step 1: Handle the small-mean regime `m * μu ≤ 1` directly by `μu ^ (1 / q) ≤ m ^ (-(1 / q))`.
  by_cases hsmall : (m : ℝ) * μu ≤ 1
  · have hμu_inv : μu ≤ (m : ℝ)⁻¹ := by
      calc μu = ((m : ℝ) * μu) / (m : ℝ) := by field_simp [hm_pos.ne']
        _ ≤ 1 / (m : ℝ) := div_le_div_of_nonneg_right hsmall hm_pos.le
        _ = (m : ℝ)⁻¹ := one_div _
    have hrpow_le : μu ^ (1 / q) ≤ (m : ℝ) ^ (-(1 / q)) := by
      calc μu ^ (1 / q)
          ≤ ((m : ℝ)⁻¹) ^ (1 / q) := Real.rpow_le_rpow hμu_nn hμu_inv (by positivity)
        _ = (m : ℝ) ^ (-(1 / q)) := by rw [Real.inv_rpow hm_pos.le, Real.rpow_neg hm_pos.le]
    have hint_nn : 0 ≤ ∫ ω, (Ubar ω) ^ (1 / q) ∂P :=
      integral_nonneg fun ω ↦ Real.rpow_nonneg (hUbar_nn ω) (1 / q)
    linarith [Real.rpow_pos_of_pos hm_pos (-(1 / q))]
  -- Step 2: When `1 < m * μu`, apply the quadratic lower bound at `Ubar / μu` and integrate.
  · push Not at hsmall
    have hμu_pos : 0 < μu := pos_of_mul_pos_right (zero_lt_one.trans hsmall) hm_pos.le
    have hUbar_meas : Measurable Ubar :=
      measurable_const.mul <| Finset.measurable_sum univ fun i _ ↦
        hu_meas.comp (measurable_pi_apply i)
    obtain ⟨hUbar_int, hUbar_mean⟩ := integrable_and_integral_empMean hm μ hu_int
    have hUbar_lp2 : MemLp Ubar 2 P :=
      MemLp.of_bound hUbar_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hUbar_nn ω)]; exact hUbar_bdd ω)
    have hrpow_int : Integrable (fun ω ↦ (Ubar ω) ^ (1 / q)) P := by
      refine Integrable.of_bound (hUbar_meas.pow_const (1 / q)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hUbar_nn ω) (1 / q))]
      calc (Ubar ω) ^ (1 / q) ≤ (1 : ℝ) ^ (1 / q) :=
            Real.rpow_le_rpow (hUbar_nn ω) (hUbar_bdd ω) (by positivity)
        _ = 1 := Real.one_rpow _
    have hvar_Ubar : ∫ ω, (Ubar ω - μu) ^ 2 ∂P ≤ μu / (m : ℝ) :=
      integral_empMean_sub_sq_le hm μ hu_meas hu_bdd
    set c1 : ℝ := (1 / q) * μu ^ (1 / q - 1)
    set c2 : ℝ := 2 * μu ^ (1 / q - 2)
    have hptwise : ∀ ω,
        μu ^ (1 / q) + c1 * (Ubar ω - μu) - c2 * (Ubar ω - μu) ^ 2 ≤ (Ubar ω) ^ (1 / q) :=
      fun ω ↦ by
        have hquad := quadratic_lower_rpow hq (div_nonneg (hUbar_nn ω) hμu_pos.le)
        have hmul := mul_le_mul_of_nonneg_left hquad (Real.rpow_nonneg hμu_pos.le (1 / q))
        have hrhs : μu ^ (1 / q) * (Ubar ω / μu) ^ (1 / q) = (Ubar ω) ^ (1 / q) := by
          rw [Real.div_rpow (hUbar_nn ω) hμu_pos.le,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hμu_pos (1 / q)).ne']
        have hlhs :
            μu ^ (1 / q) * (1 + 1 / q * (Ubar ω / μu - 1) - 2 * (Ubar ω / μu - 1) ^ 2) =
              μu ^ (1 / q) + c1 * (Ubar ω - μu) - c2 * (Ubar ω - μu) ^ 2 := by
          dsimp [c1, c2]
          rw [Real.rpow_sub hμu_pos, Real.rpow_one, Real.rpow_sub hμu_pos, Real.rpow_two]
          field_simp [hμu_pos.ne']
        linarith
    have hsub_int : Integrable (fun ω ↦ Ubar ω - μu) P := hUbar_int.sub (integrable_const μu)
    have hsq_int : Integrable (fun ω ↦ (Ubar ω - μu) ^ 2) P :=
      (hUbar_lp2.sub (memLp_const μu)).integrable_sq
    have hsum_int : Integrable (fun ω ↦ μu ^ (1 / q) + c1 * (Ubar ω - μu)) P :=
      (integrable_const (μu ^ (1 / q))).add (hsub_int.const_mul c1)
    have hint_le := integral_mono (f := fun ω ↦
        (μu ^ (1 / q) + c1 * (Ubar ω - μu)) - c2 * (Ubar ω - μu) ^ 2)
      (g := fun ω ↦ (Ubar ω) ^ (1 / q))
      (hsum_int.sub (hsq_int.const_mul c2)) hrpow_int hptwise
    rw [integral_sub hsum_int (hsq_int.const_mul c2),
        integral_add (integrable_const _) (hsub_int.const_mul c1),
        integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_sub hUbar_int (integrable_const _),
        integral_const, probReal_univ, one_smul, hUbar_mean, sub_self, mul_zero, add_zero,
        integral_const_mul] at hint_le
    -- Step 3: Simplify `c2 * (μu / m)` and bound using `m⁻¹ ≤ μu`.
    have hdiff_le : μu ^ (1 / q) - ∫ ω, (Ubar ω) ^ (1 / q) ∂P ≤ c2 * (μu / (m : ℝ)) := by
      have hc2_nn : 0 ≤ c2 := by dsimp [c2]; positivity
      linarith [mul_le_mul_of_nonneg_left hvar_Ubar hc2_nn]
    calc μu ^ (1 / q) - ∫ ω, (Ubar ω) ^ (1 / q) ∂P
        ≤ c2 * (μu / (m : ℝ)) := hdiff_le
      _ = 2 * (μu ^ (1 / q - 1) * (m : ℝ)⁻¹) := by
          dsimp [c2]
          have : μu ^ (1 / q - 2) * μu = μu ^ (1 / q - 1) := by
            rw [← Real.rpow_add_one hμu_pos.ne']; congr 1; ring
          calc 2 * μu ^ (1 / q - 2) * (μu / (m : ℝ))
              = 2 * ((μu ^ (1 / q - 2) * μu) * (m : ℝ)⁻¹) := by ring
            _ = 2 * (μu ^ (1 / q - 1) * (m : ℝ)⁻¹) := by rw [this]
      _ ≤ 2 * (((m : ℝ)⁻¹) ^ (1 / q - 1) * (m : ℝ)⁻¹) := by
          have hinv_lt : (m : ℝ)⁻¹ ≤ μu := by
            calc (m : ℝ)⁻¹ = 1 / (m : ℝ) := (one_div _).symm
              _ ≤ ((m : ℝ) * μu) / (m : ℝ) := div_le_div_of_nonneg_right hsmall.le hm_pos.le
              _ = μu := by field_simp [hm_pos.ne']
          have hexp_np : 1 / q - 1 ≤ 0 := by
            linarith [div_le_one_of_le₀ hq (by positivity)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hm_pos) hinv_lt hexp_np)
              (inv_nonneg.mpr hm_pos.le)) (by norm_num)
      _ = 2 * (m : ℝ) ^ (-(1 / q)) := by
          congr 1
          rw [← Real.rpow_add_one (inv_ne_zero hm_pos.ne')]
          rw [show 1 / q - 1 + 1 = 1 / q by ring, Real.inv_rpow hm_pos.le,
            Real.rpow_neg hm_pos.le]

/-- **Sharpened `2 * M * m ^ (-(1 / q))` downward bias bound for empirical `L_q` norms (`q ≥ 1`).**
For an i.i.d. sample of size `m ≥ 1` from `μ` and a measurable observable `g : α → ℝ` taking
values in `[0, M]` (`M > 0`), the downward Jensen bias of the empirical `L_q` norm is at most
`2 * M * m ^ (-(1 / q))`. -/
theorem rpow_integral_sub_integral_empiricalLpNorm_le_two_mul
    {α : Type*} [MeasurableSpace α] {m : ℕ} {q M : ℝ}
    (hm : 1 ≤ m) (hq : 1 ≤ q) (hM : 0 < M) (μ : Measure α) [IsProbabilityMeasure μ]
    {g : α → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ x, 0 ≤ g x ∧ g x ≤ M) :
    (∫ x, g x ^ q ∂μ) ^ (1 / q) -
      ∫ ω : Fin m → α, empiricalLpNorm q (fun i ↦ g (ω i)) ∂(Measure.pi fun _ : Fin m ↦ μ) ≤
      2 * M * (m : ℝ) ^ (-(1 / q)) := by
  let P : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ μ
  have hq_pos : 0 < q := by linarith
  let u : α → ℝ := fun x ↦ (g x / M) ^ q
  have hu_meas : Measurable u := (hg_meas.div_const M).pow_const q
  have hu_bdd : ∀ x, 0 ≤ u x ∧ u x ≤ 1 := fun x ↦ by
    refine ⟨Real.rpow_nonneg (div_nonneg (hg_bdd x).1 hM.le) q, ?_⟩
    calc (g x / M) ^ q ≤ (1 : ℝ) ^ q :=
          Real.rpow_le_rpow (div_nonneg (hg_bdd x).1 hM.le)
            ((div_le_one hM).mpr (hg_bdd x).2) hq_pos.le
      _ = 1 := Real.one_rpow q
  have hpop_eq : (∫ x, g x ^ q ∂μ) ^ (1 / q) = M * (∫ x, u x ∂μ) ^ (1 / q) := by
    have hgq_eq : (fun x ↦ g x ^ q) = fun x ↦ M ^ q * u x := by
      ext x; dsimp [u]
      rw [Real.div_rpow (hg_bdd x).1 hM.le,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hM q).ne']
    rw [hgq_eq, integral_const_mul,
      Real.mul_rpow (Real.rpow_nonneg hM.le q) (integral_nonneg fun x ↦ (hu_bdd x).1),
      ← Real.rpow_mul hM.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  have hemp_eq :
      ∀ ω : Fin m → α, empiricalLpNorm q (fun i ↦ g (ω i)) =
        M * ((m : ℝ)⁻¹ * ∑ i : Fin m, u (ω i)) ^ (1 / q) := fun ω ↦ by
    have hsum_eq : ∑ i : Fin m, |g (ω i)| ^ q = M ^ q * ∑ i : Fin m, u (ω i) := by
      rw [mul_sum]; refine sum_congr rfl fun i _ ↦ ?_; dsimp [u]
      rw [abs_of_nonneg (hg_bdd (ω i)).1, Real.div_rpow (hg_bdd (ω i)).1 hM.le,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hM q).ne']
    have hU_nn : 0 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, u (ω i) :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
        (sum_nonneg fun i _ ↦ (hu_bdd (ω i)).1)
    rw [empiricalLpNorm_def, hsum_eq,
      show (m : ℝ)⁻¹ * (M ^ q * ∑ i : Fin m, u (ω i)) =
        M ^ q * ((m : ℝ)⁻¹ * ∑ i : Fin m, u (ω i)) by ring,
      Real.mul_rpow (Real.rpow_nonneg hM.le q) hU_nn,
      ← Real.rpow_mul hM.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  rw [hpop_eq, show (∫ ω : Fin m → α, empiricalLpNorm q (fun i ↦ g (ω i)) ∂P) =
      M * ∫ ω, ((m : ℝ)⁻¹ * ∑ i : Fin m, u (ω i)) ^ (1 / q) ∂P by
        simp_rw [hemp_eq]; exact integral_const_mul M _]
  rw [← mul_sub, show 2 * M * (m : ℝ) ^ (-(1 / q)) = M * (2 * (m : ℝ) ^ (-(1 / q))) by ring]
  exact mul_le_mul_of_nonneg_left
    (rpow_integral_sub_integral_rpow_empMean_le hm hq μ hu_meas hu_bdd) hM.le

/-- **Downward bias bound for empirical `L_q` norms (`q ≥ 2`).** For an i.i.d. sample of size
`m ≥ 1` from `μ` and a measurable observable `g : α → ℝ` taking values in `[0, M]` (`M > 0`),
`(∫ x, g x ^ q ∂μ) ^ (1 / q) - ∫ ω, empiricalLpNorm q (fun i ↦ g (ω i)) ∂(Measure.pi _) ≤
32 * M * m ^ (-(1 / q))`. -/
theorem rpow_integral_sub_integral_empiricalLpNorm_le
    {α : Type*} [MeasurableSpace α] {m : ℕ} {q M : ℝ}
    (hm : 1 ≤ m) (hq : 2 ≤ q) (hM : 0 < M) (μ : Measure α) [IsProbabilityMeasure μ]
    {g : α → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ x, 0 ≤ g x ∧ g x ≤ M) :
    (∫ x, g x ^ q ∂μ) ^ (1 / q) -
      ∫ ω : Fin m → α, empiricalLpNorm q (fun i ↦ g (ω i)) ∂(Measure.pi fun _ : Fin m ↦ μ) ≤
      32 * M * (m : ℝ) ^ (-(1 / q)) := by
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have htwo := rpow_integral_sub_integral_empiricalLpNorm_le_two_mul hm hq1 hM μ hg_meas hg_bdd
  have hpos : 0 < M * (m : ℝ) ^ (-(1 / q)) :=
    mul_pos hM (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _)
  linarith

end Bias

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 2` evaluation witness: at `q = 2` and `z = ![3, 4]`,
`empiricalLpNorm 2 ![3, 4] = 5 / √2`. -/
theorem empiricalLpNorm_fin2_witness :
    empiricalLpNorm 2 (![3, 4] : Fin 2 → ℝ) = 5 / Real.sqrt 2 := by
  have hval : ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, |(![3, 4] : Fin 2 → ℝ) i| ^ (2 : ℝ) = 25 / 2 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_two]
    norm_num
  rw [empiricalLpNorm_def, hval, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
    show Real.sqrt 25 = 5 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Sharpness of the Euclidean Lipschitz constant `(2 : ℝ) ^ (-(1 / q))` on `Fin 2`: the first
basis vector `![1, 0]` and `0` achieve equality in `abs_empiricalLpNorm_sub_le_rpow_mul_dist` for
every `q ≥ 2`. -/
theorem empiricalLpNorm_fin2_lipschitz_eq {q : ℝ} (hq : 2 ≤ q) :
    |empiricalLpNorm q (![1, 0] : Fin 2 → ℝ) - empiricalLpNorm q (0 : Fin 2 → ℝ)| =
      (2 : ℝ) ^ (-(1 / q)) *
        Real.sqrt (∑ i : Fin 2, ((![1, 0] : Fin 2 → ℝ) i - (0 : Fin 2 → ℝ) i) ^ 2) := by
  have hq_ne : q ≠ 0 := by linarith
  rw [empiricalLpNorm_zero hq_ne, sub_zero, abs_of_nonneg (empiricalLpNorm_nonneg q _),
    empiricalLpNorm_eq_rpow_mul (by norm_num) (![1, 0] : Fin 2 → ℝ), Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp [Real.zero_rpow hq_ne]

/-- Exact Jensen bias identity for a fair Bernoulli observable (`Ber(true, false, 1 / 2)`) at
sample size `m = 1` and exponent `q = 2`: the population-to-empirical `L_2` gap equals
`1 / √2 - 1 / 2`. -/
theorem rpow_integral_sub_integral_empiricalLpNorm_bernoulli_eq :
    let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let g : Bool → ℝ := fun b ↦ if b then 1 else 0
    (∫ b, g b ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) -
      ∫ ω : Fin 1 → Bool, empiricalLpNorm 2 (fun i ↦ g (ω i))
        ∂(Measure.pi fun _ : Fin 1 ↦ μ) = 1 / Real.sqrt 2 - 1 / 2 := by
  intro μ g
  have hpop : (∫ b, g b ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = 1 / Real.sqrt 2 := by
    rw [integral_bernoulliMeasure]
    simp only [g, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, Real.rpow_two]
    rw [show (1 / 2 : ℝ) * 1 ^ 2 + (1 - 1 / 2) * 0 ^ 2 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hemp :
      ∫ ω : Fin 1 → Bool, empiricalLpNorm 2 (fun i ↦ g (ω i))
        ∂(Measure.pi fun _ : Fin 1 ↦ μ) = 1 / 2 := by
    have hfun :
        (fun ω : Fin 1 → Bool ↦ empiricalLpNorm 2 (fun i ↦ g (ω i))) =
          fun ω : Fin 1 → Bool ↦ ((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, g (ω i) := by
      ext ω
      have hconst : (fun i : Fin 1 ↦ g (ω i)) = fun _ : Fin 1 ↦ g (ω 0) := by
        ext i; rw [Subsingleton.elim i 0]
      have hg_nn : 0 ≤ g (ω 0) := by dsimp [g]; split_ifs <;> norm_num
      rw [hconst, empiricalLpNorm_const (by norm_num) (by norm_num), abs_of_nonneg hg_nn]
      simp
    rw [hfun, (integrable_and_integral_empMean (m := 1) le_rfl μ
      (integrable_bernoulliMeasure true false _ g)).2, integral_bernoulliMeasure]
    simp [g]
  rw [hpop, hemp]

/-- Strict downward Jensen bias witness (`Ber(1 / 2)`, `m = 1`, `q = 2`): the population `L_2`
norm strictly exceeds the expected empirical `L_2` norm by `1 / √2 - 1 / 2 > 0`, while all
bounded-concentration and bias hypotheses hold simultaneously on `(Bool, μ, g)` with `M = 1`. -/
theorem rpow_integral_sub_integral_empiricalLpNorm_bernoulli_strict_pos :
    let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let g : Bool → ℝ := fun b ↦ if b then 1 else 0
    Measurable g ∧ (∀ b, 0 ≤ g b ∧ g b ≤ 1) ∧
      (∫ b, g b ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) -
        ∫ ω : Fin 1 → Bool, empiricalLpNorm 2 (fun i ↦ g (ω i))
          ∂(Measure.pi fun _ : Fin 1 ↦ μ) = 1 / Real.sqrt 2 - 1 / 2 ∧
      0 < (∫ b, g b ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) -
        ∫ ω : Fin 1 → Bool, empiricalLpNorm 2 (fun i ↦ g (ω i))
          ∂(Measure.pi fun _ : Fin 1 ↦ μ) := by
  intro μ g
  refine ⟨measurable_of_finite g, fun b ↦ by dsimp [g]; split_ifs <;> norm_num,
    rpow_integral_sub_integral_empiricalLpNorm_bernoulli_eq, ?_⟩
  rw [rpow_integral_sub_integral_empiricalLpNorm_bernoulli_eq]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' zero_lt_two]; norm_num
  linarith [one_div_lt_one_div_of_lt hsqrt2_pos hsqrt2_lt]

end Witnesses

end ProbabilityTheory
