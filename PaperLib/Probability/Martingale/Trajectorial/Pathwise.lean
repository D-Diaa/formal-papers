module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.PartialSups

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Deterministic Trajectorial Doob Inequalities and Running-Maximum Summation by Parts

This module develops the deterministic (`ℕ`-indexed) half of the Acciaio–Beiglböck–Penkner–
Schachermayer–Temme trajectorial approach to Doob's maximal inequalities:

1. The Young–Doob polynomial `ProbabilityTheory.doobYoungPoly`, superhedging multipliers
   `ProbabilityTheory.doobLpMultiplier` and `ProbabilityTheory.doobL1Multiplier`, and the
   $\psi$-inversion map `ProbabilityTheory.doobPsi` (`strictMonoOn_doobPsi`, `doobPsi_two_inv`).
2. Oblój–Yor discrete summation by parts on `partialSups` (`sum_apply_partialSups_mul_sub_eq`),
   $L^2$ Cox–Burkholder–Peškir square completions, deterministic **(Path-$L^p$)** ($1 < p$) and
   repaired **(Path-$L^1$)** inequalities, and an explicit $s_0 = 0$ sharpness counterexample.

## Main declarations

* `ProbabilityTheory.doobYoungPoly`, `ProbabilityTheory.doobYoungPoly_nonneg`,
  `ProbabilityTheory.doobLpMultiplier`, `ProbabilityTheory.doobL1Multiplier`,
  `ProbabilityTheory.doobPsi`, `ProbabilityTheory.strictMonoOn_doobPsi`,
  `ProbabilityTheory.doobPsi_two_inv`, `ProbabilityTheory.doobPsi_two_le_iff`.
* `ProbabilityTheory.sub_apply_partialSups_mul_sub_eq_zero`,
  `ProbabilityTheory.sum_Ico_apply_partialSups_mul_sub_eq`,
  `ProbabilityTheory.sum_apply_partialSups_mul_sub_eq`,
  `ProbabilityTheory.trajectorial_l2_completion_of_squares`,
  `ProbabilityTheory.partialSups_sq_le_four_mul_sq_sub_two_mul_sq_sub_sum`,
  `ProbabilityTheory.partialSups_rpow_le_div_mul_sum_doobLpMultiplier`,
  `ProbabilityTheory.partialSups_rpow_le_sum_doobLpMultiplier`,
  `ProbabilityTheory.partialSups_le_sum_doobL1Multiplier`,
  `ProbabilityTheory.exists_nonneg_seq_zero_initial_not_path_l1`,
  `ProbabilityTheory.exists_path_doob_lp_eq_and_lt`.
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Young–Doob polynomial, pathwise multipliers, and `ψ`-inversion -/

section YoungDoob

/-- The Young–Doob polynomial `(p - 1) - (p^2 / (p - 1)) * c + (p / (p - 1))^p * c^p`. -/
def doobYoungPoly (p c : ℝ) : ℝ :=
  (p - 1) - (p ^ 2 / (p - 1)) * c + (p / (p - 1)) ^ p * c ^ p

theorem doobYoungPoly_def (p c : ℝ) :
    doobYoungPoly p c = (p - 1) - (p ^ 2 / (p - 1)) * c + (p / (p - 1)) ^ p * c ^ p := rfl

@[simp]
theorem doobYoungPoly_critical {p : ℝ} (hp : 1 < p) : doobYoungPoly p ((p - 1) / p) = 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  rw [doobYoungPoly_def, ← Real.mul_rpow (by positivity) (by positivity),
    show (p / (p - 1)) * ((p - 1) / p) = 1 by field_simp, Real.one_rpow]
  field_simp; ring

/-- Nonnegativity of `doobYoungPoly p c` for `1 < p` and `0 ≤ c`. -/
theorem doobYoungPoly_nonneg {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c) : 0 ≤ doobYoungPoly p c := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hy := Real.young_inequality_of_nonneg (a := (p / (p - 1)) * c) (b := 1)
    (mul_nonneg (div_nonneg hp0.le hp1.le) hc) zero_le_one (Real.HolderConjugate.conjExponent hp)
  rw [show Real.conjExponent p = p / (p - 1) from rfl, Real.one_rpow,
    Real.mul_rpow (div_nonneg hp0.le hp1.le) hc] at hy
  have hy_mul := mul_le_mul_of_nonneg_left hy hp0.le
  rw [show p * ((p / (p - 1)) * c * 1) = (p ^ 2 / (p - 1)) * c by ring,
    show p * ((p / (p - 1)) ^ p * c ^ p / p + 1 / (p / (p - 1))) =
      (p / (p - 1)) ^ p * c ^ p + (p - 1) by field_simp] at hy_mul
  rw [doobYoungPoly_def]; linarith

/-- Homogeneous Young–Doob inequality for `0 ≤ u`, `0 ≤ v`, and `1 < p`. -/
theorem doobYoungHomogeneous_nonneg {p u v : ℝ} (hp : 1 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ (p - 1) * u ^ p - (p ^ 2 / (p - 1)) * u ^ (p - 1) * v + (p / (p - 1)) ^ p * v ^ p := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · rw [Real.zero_rpow (zero_lt_one.trans hp).ne', Real.zero_rpow (sub_pos.mpr hp).ne']
    have hq : 0 ≤ (p / (p - 1)) ^ p := Real.rpow_nonneg (by positivity) p
    nlinarith [Real.rpow_nonneg hv p]
  · have hscale : u ^ p * doobYoungPoly p (v / u) =
        (p - 1) * u ^ p - (p ^ 2 / (p - 1)) * u ^ (p - 1) * v + (p / (p - 1)) ^ p * v ^ p := by
      rw [doobYoungPoly_def, Real.div_rpow hv hu_pos.le]
      have h1 : u ^ p * (v / u) = u ^ (p - 1) * v := by rw [Real.rpow_sub_one hu_pos.ne']; ring
      have h2 : u ^ p * (v ^ p / u ^ p) = v ^ p :=
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hu_pos p).ne'
      linear_combination (p / (p - 1)) ^ p * h2 - (p ^ 2 / (p - 1)) * h1
    rw [← hscale]
    exact mul_nonneg (Real.rpow_nonneg hu p) (doobYoungPoly_nonneg hp (div_nonneg hv hu_pos.le))

/-- Pathwise superhedging multiplier for the $L^p$ trajectorial Doob inequality ($1 < p$). -/
def doobLpMultiplier (p x : ℝ) : ℝ := -(p ^ 2 / (p - 1)) * x ^ (p - 1)

theorem doobLpMultiplier_def (p x : ℝ) :
    doobLpMultiplier p x = -(p ^ 2 / (p - 1)) * x ^ (p - 1) := rfl

theorem doobLpMultiplier_two (x : ℝ) : doobLpMultiplier 2 x = -4 * x := by
  rw [doobLpMultiplier_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; norm_num

@[simp]
theorem doobLpMultiplier_zero {p : ℝ} (hp : 1 < p) : doobLpMultiplier p 0 = 0 := by
  rw [doobLpMultiplier_def, Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero]

/-- Nonpositivity of `doobLpMultiplier p x` for `1 < p` and `0 ≤ x`. -/
theorem doobLpMultiplier_nonpos {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    doobLpMultiplier p x ≤ 0 := by
  rw [doobLpMultiplier_def]
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg (sq_nonneg p) (sub_pos.mpr hp).le)) (Real.rpow_nonneg hx _)

/-- Pathwise superhedging multiplier for the $L^1$ trajectorial Doob inequality: `-Real.log x`. -/
def doobL1Multiplier (x : ℝ) : ℝ := -Real.log x

theorem doobL1Multiplier_def (x : ℝ) : doobL1Multiplier x = -Real.log x := rfl

@[simp]
theorem doobL1Multiplier_one : doobL1Multiplier 1 = 0 := by simp [doobL1Multiplier_def]

/-- Nonpositivity of `doobL1Multiplier x` whenever `1 ≤ x`. -/
theorem doobL1Multiplier_nonpos {x : ℝ} (hx : 1 ≤ x) : doobL1Multiplier x ≤ 0 :=
  neg_nonpos.mpr (Real.log_nonneg hx)

/-- The $\psi$-inversion map
`doobPsi p c₀ x = ((p - 1) / p) * x + c₀ ^ p / (p * x ^ (p - 1))`. -/
def doobPsi (p c₀ x : ℝ) : ℝ := ((p - 1) / p) * x + c₀ ^ p / (p * x ^ (p - 1))

theorem doobPsi_def (p c₀ x : ℝ) :
    doobPsi p c₀ x = ((p - 1) / p) * x + c₀ ^ p / (p * x ^ (p - 1)) := rfl

theorem doobPsi_two (c₀ x : ℝ) : doobPsi 2 c₀ x = x / 2 + c₀ ^ 2 / (2 * x) := by
  rw [doobPsi_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]; ring

@[simp]
theorem doobPsi_self {p c₀ : ℝ} (hp : 1 < p) (hc₀ : 0 ≤ c₀) : doobPsi p c₀ c₀ = c₀ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  rw [doobPsi_def]
  rcases hc₀.eq_or_lt with rfl | hc_pos
  · rw [Real.zero_rpow hp0]; ring
  · rw [Real.rpow_sub_one hc_pos.ne']; field_simp; ring

/-- Derivative of `x ↦ doobPsi p c₀ x` at `0 < x`. -/
theorem hasDerivAt_doobPsi {p c₀ x : ℝ} (hp : p ≠ 0) (hx : 0 < x) :
    HasDerivAt (doobPsi p c₀) (((p - 1) / p) * (1 - c₀ ^ p / x ^ p)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ((p - 1) / p) * t) ((p - 1) / p) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul ((p - 1) / p)
  have h2 := ((Real.hasDerivAt_rpow_const (x := x) (p := -(p - 1))
    (Or.inl hx.ne')).const_mul (c₀ ^ p / p)).congr_of_eventuallyEq
      (show (fun t : ℝ ↦ c₀ ^ p / (p * t ^ (p - 1))) =ᶠ[𝓝 x]
          fun t : ℝ ↦ (c₀ ^ p / p) * t ^ (-(p - 1)) by
        filter_upwards [eventually_gt_nhds hx] with t ht
        rw [Real.rpow_neg ht.le]; field_simp)
  rw [show doobPsi p c₀ = fun t ↦ ((p - 1) / p) * t + c₀ ^ p / (p * t ^ (p - 1)) from rfl]
  refine (h1.fun_add h2).congr_deriv ?_
  rw [show -(p - 1) - 1 = -p by ring, Real.rpow_neg hx.le]
  field_simp [(Real.rpow_pos_of_pos hx p).ne']; ring

/-- On `[c₀, ∞)`, `doobPsi p c₀` is strictly monotone for `1 < p` and `0 ≤ c₀`. -/
theorem strictMonoOn_doobPsi {p c₀ : ℝ} (hp : 1 < p) (hc₀ : 0 ≤ c₀) :
    StrictMonoOn (doobPsi p c₀) (Set.Ici c₀) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases hc₀.eq_or_lt with rfl | hc_pos
  · intro x _ y _ hxy
    simp only [doobPsi_def, Real.zero_rpow hp0.ne', zero_div, add_zero]
    exact mul_lt_mul_of_pos_left hxy (div_pos hp1 hp0)
  · refine strictMonoOn_of_deriv_pos (convex_Ici c₀)
      (fun x hx ↦ (hasDerivAt_doobPsi hp0.ne' (hc_pos.trans_le hx)).continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hasDerivAt_doobPsi hp0.ne' (hc_pos.trans hx)).deriv]
    exact mul_pos (div_pos hp1 hp0) (sub_pos.mpr
      ((div_lt_one (Real.rpow_pos_of_pos (hc_pos.trans hx) p)).mpr
        (Real.rpow_lt_rpow hc_pos.le hx hp0)))

/-- Clearing denominators equivalence for `doobPsi p c₀ u ≤ v` when `1 < p` and `0 < u`. -/
theorem doobPsi_le_iff_rpow_le {p c₀ u v : ℝ} (hp : 1 < p) (hu : 0 < u) :
    doobPsi p c₀ u ≤ v ↔
      u ^ p ≤ (p / (p - 1)) * u ^ (p - 1) * v - (1 / (p - 1)) * c₀ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hfac : 0 < (p / (p - 1)) * u ^ (p - 1) :=
    mul_pos (div_pos hp0 hp1) (Real.rpow_pos_of_pos hu _)
  have hlhs :
      (p / (p - 1)) * u ^ (p - 1) * doobPsi p c₀ u = u ^ p + (1 / (p - 1)) * c₀ ^ p := by
    have hu_p : u ^ (p - 1) * u = u ^ p := by rw [← Real.rpow_add_one hu.ne', sub_add_cancel]
    rw [doobPsi_def, mul_add, show (p / (p - 1)) * u ^ (p - 1) * (((p - 1) / p) * u) = u ^ p by
        rw [show (p / (p - 1)) * u ^ (p - 1) * (((p - 1) / p) * u) =
          ((p / (p - 1)) * ((p - 1) / p)) * (u ^ (p - 1) * u) by ring, hu_p]
        field_simp [hp0.ne', hp1.ne'],
      show (p / (p - 1)) * u ^ (p - 1) * (c₀ ^ p / (p * u ^ (p - 1))) =
        (1 / (p - 1)) * c₀ ^ p by field_simp [hp0.ne', hp1.ne', (Real.rpow_pos_of_pos hu _).ne']]
  exact ⟨fun h ↦ by have hm := mul_le_mul_of_nonneg_left h hfac.le; rw [hlhs] at hm; linarith,
    fun h ↦ le_of_mul_le_mul_left (by rw [hlhs]; linarith) hfac⟩

/-- Exact right-branch inverse of `doobPsi 2 c₀` on `[c₀, ∞)` for `0 ≤ c₀ ≤ y`. -/
theorem doobPsi_two_inv {c₀ y : ℝ} (hc₀ : 0 ≤ c₀) (hy : c₀ ≤ y) :
    doobPsi 2 c₀ (y + Real.sqrt (y ^ 2 - c₀ ^ 2)) = y := by
  rcases (hc₀.trans hy).eq_or_lt with hy0 | hy_pos
  · have hc0 : c₀ = 0 := by linarith
    rw [← hy0, hc0, doobPsi_two]; simp
  · set x := y + Real.sqrt (y ^ 2 - c₀ ^ 2)
    have hx_pos : 0 < x := add_pos_of_pos_of_nonneg hy_pos (Real.sqrt_nonneg _)
    have hsq : (x - y) ^ 2 = y ^ 2 - c₀ ^ 2 := by
      rw [show x - y = Real.sqrt (y ^ 2 - c₀ ^ 2) by ring,
        Real.sq_sqrt (sub_nonneg.mpr (by nlinarith))]
    rw [doobPsi_two]; field_simp; linarith

theorem doobPsi_two_le_iff {c₀ x y : ℝ} (hc₀ : 0 ≤ c₀) (hx : c₀ ≤ x) (hy : c₀ ≤ y) :
    doobPsi 2 c₀ x ≤ y ↔ x ≤ y + Real.sqrt (y ^ 2 - c₀ ^ 2) := by
  nth_rw 1 [← doobPsi_two_inv hc₀ hy]
  exact (strictMonoOn_doobPsi one_lt_two hc₀).le_iff_le hx
    (hy.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))

private lemma mul_log_div_le_div_exp_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * Real.log (y / x) ≤ y / Real.exp 1 := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy (mul_pos hx (Real.exp_pos 1)))
  rw [Real.log_div hy.ne' (mul_pos hx (Real.exp_pos 1)).ne',
    Real.log_mul hx.ne' (Real.exp_pos 1).ne', Real.log_exp,
    show Real.log y - (Real.log x + 1) = Real.log (y / x) - 1 by
      rw [Real.log_div hy.ne' hx.ne']; ring] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hx.le
  rw [show x * (y / (x * Real.exp 1) - 1) = y / Real.exp 1 - x by field_simp] at hmul; linarith

end YoungDoob

/-! ### Oblój–Yor discrete summation by parts and deterministic trajectorial inequalities -/

section DeterministicTrajectorial

/-- One-step running-maximum orthogonality identity. -/
theorem sub_apply_partialSups_mul_sub_eq_zero (s : ℕ → ℝ) (h : ℝ → ℝ) (n : ℕ) :
    (h (partialSups s n) - h (partialSups s (n + 1))) *
        (s (n + 1) - partialSups s (n + 1)) = 0 := by
  have hmax : partialSups s (n + 1) = partialSups s n ⊔ s (n + 1) := partialSups_succ s n
  rcases le_total (s (n + 1)) (partialSups s n) with hle | hle
  · rw [hmax, sup_eq_left.mpr hle, sub_self, zero_mul]
  · rw [hmax, sup_eq_right.mpr hle, sub_self, mul_zero]

/-- Discrete Oblój–Yor summation-by-parts identity on `[a, b)`. -/
theorem sum_Ico_apply_partialSups_mul_sub_eq (s : ℕ → ℝ) (h : ℝ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, h (partialSups s i) * (s (i + 1) - s i) =
      ∑ i ∈ Finset.Ico a b, h (partialSups s i) * (partialSups s (i + 1) - partialSups s i) +
        h (partialSups s b) * (s b - partialSups s b) -
        h (partialSups s a) * (s a - partialSups s a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, Finset.sum_Ico_succ_top hak, ih]
    linarith [sub_apply_partialSups_mul_sub_eq_zero s h k]

/-- Discrete Oblój–Yor summation-by-parts identity on `[0, T)`. -/
theorem sum_apply_partialSups_mul_sub_eq (s : ℕ → ℝ) (h : ℝ → ℝ) (T : ℕ) :
    ∑ i ∈ Finset.range T, h (partialSups s i) * (s (i + 1) - s i) =
      ∑ i ∈ Finset.range T, h (partialSups s i) * (partialSups s (i + 1) - partialSups s i) +
        h (partialSups s T) * (s T - partialSups s T) := by
  simpa [Nat.Ico_zero_eq_range, partialSups_zero] using
    sum_Ico_apply_partialSups_mul_sub_eq s h (Nat.zero_le T)

/-- Constant-plateau excursion telescoping lemma on `[a, b)`. -/
theorem sum_Ico_apply_partialSups_mul_sub_of_eq (s : ℕ → ℝ) (h : ℝ → ℝ) {a b : ℕ}
    (hab : a ≤ b) (heq : partialSups s a = partialSups s b) :
    ∑ i ∈ Finset.Ico a b, h (partialSups s i) * (s (i + 1) - s i) =
      h (partialSups s a) * (s b - s a) := by
  rw [sum_Ico_apply_partialSups_mul_sub_eq s h hab, Finset.sum_eq_zero fun i hi ↦ by
    rw [Finset.mem_Ico] at hi
    have h1 := (partialSups s).monotone hi.1
    have h2 := (partialSups s).monotone hi.2
    have h3 := (partialSups s).monotone (Nat.le_succ i)
    rw [le_antisymm (h3.trans (h2.trans heq.symm.le)) h1,
      le_antisymm (h2.trans heq.symm.le) (h1.trans h3), sub_self, mul_zero],
    zero_add, ← heq]; ring

/-- Exact signed $L^2$ completion of squares for arbitrary sequences `s : ℕ → ℝ`. -/
theorem trajectorial_l2_completion_of_squares (s : ℕ → ℝ) (T : ℕ) :
    4 * s T ^ 2 - 2 * s 0 ^ 2 - partialSups s T ^ 2 -
        4 * ∑ i ∈ Finset.range T, partialSups s i * (s (i + 1) - s i) =
      (partialSups s T - 2 * s T) ^ 2 +
        2 * ∑ i ∈ Finset.range T, (partialSups s (i + 1) - partialSups s i) ^ 2 := by
  have hoy := sum_apply_partialSups_mul_sub_eq s id T; simp only [id_eq] at hoy
  have hid : 2 * ∑ i ∈ Finset.range T, partialSups s i * (partialSups s (i + 1) - partialSups s i) +
        ∑ i ∈ Finset.range T, (partialSups s (i + 1) - partialSups s i) ^ 2 =
      partialSups s T ^ 2 - s 0 ^ 2 := by
    rw [← partialSups_zero s, ← Finset.sum_range_sub (fun i ↦ partialSups s i ^ 2) T,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hoy]; linarith

/-- Centered signed $L^2$ completion of squares for arbitrary sequences `s : ℕ → ℝ`. -/
theorem trajectorial_l2_sub_completion (s : ℕ → ℝ) (T : ℕ) :
    (s T - s 0) ^ 2 = (partialSups s T - s T) ^ 2 +
        ∑ i ∈ Finset.range T, (partialSups s (i + 1) - partialSups s i) ^ 2 +
        2 * ∑ i ∈ Finset.range T, (partialSups s i - s 0) * (s (i + 1) - s i) := by
  have hsplit : ∑ i ∈ Finset.range T, (partialSups s i - s 0) * (s (i + 1) - s i) =
      ∑ i ∈ Finset.range T, partialSups s i * (s (i + 1) - s i) - s 0 * (s T - s 0) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_sub s T]
  rw [hsplit]; linarith [trajectorial_l2_completion_of_squares s T]

/-- Signed $L^2$ pathwise bound with the `-2 * s 0 ^ 2` improvement. -/
theorem partialSups_sq_le_four_mul_sq_sub_two_mul_sq_sub_sum (s : ℕ → ℝ) (T : ℕ) :
    partialSups s T ^ 2 ≤
      4 * s T ^ 2 - 2 * s 0 ^ 2 - 4 * ∑ i ∈ Finset.range T, partialSups s i * (s (i + 1) - s i) :=
  by
  have hrhs : 0 ≤ (partialSups s T - 2 * s T) ^ 2 +
      2 * ∑ i ∈ Finset.range T, (partialSups s (i + 1) - partialSups s i) ^ 2 := by positivity
  linarith [trajectorial_l2_completion_of_squares s T]

private lemma trajectorial_lp_core_id {p : ℝ} (hp : 1 < p) {s : ℕ → ℝ} (hs0 : 0 ≤ s 0) (T : ℕ) :
    p * partialSups s T ^ p + (p / (p - 1)) * ∑ i ∈ Finset.range T,
          (partialSups s (i + 1) ^ p - partialSups s i ^ p -
            p * partialSups s i ^ (p - 1) * (partialSups s (i + 1) - partialSups s i)) =
      ∑ i ∈ Finset.range T, doobLpMultiplier p (partialSups s i) * (s (i + 1) - s i) +
        (p ^ 2 / (p - 1)) * partialSups s T ^ (p - 1) * s T - (p / (p - 1)) * s 0 ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hm_pow : partialSups s T ^ (p - 1) * partialSups s T = partialSups s T ^ p := by
    rcases (hs0.trans (le_partialSups_of_le s (Nat.zero_le T))).eq_or_lt with hz | hpos
    · rw [← hz, Real.zero_rpow hp1.ne', mul_zero, Real.zero_rpow hp0.ne']
    · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
  have hsum_mult :
      ∑ i ∈ Finset.range T,
          doobLpMultiplier p (partialSups s i) * (partialSups s (i + 1) - partialSups s i) =
        -(p / (p - 1)) * ∑ i ∈ Finset.range T,
          p * partialSups s i ^ (p - 1) * (partialSups s (i + 1) - partialSups s i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [doobLpMultiplier_def]; ring
  rw [sum_apply_partialSups_mul_sub_eq s (doobLpMultiplier p) T, hsum_mult, doobLpMultiplier_def,
    Finset.sum_sub_distrib, Finset.sum_range_sub (fun i ↦ partialSups s i ^ p) T, partialSups_zero,
    mul_sub]
  have hcoeff : -(p ^ 2 / (p - 1)) * partialSups s T ^ (p - 1) * (s T - partialSups s T) =
      -(p ^ 2 / (p - 1)) * partialSups s T ^ (p - 1) * s T +
        (p ^ 2 / (p - 1)) * partialSups s T ^ p := by
    linear_combination (p ^ 2 / (p - 1)) * hm_pow
  linarith [hcoeff, congrArg (· * partialSups s T ^ p)
    (show p ^ 2 / (p - 1) - p / (p - 1) = p by field_simp [hp1.ne'])]

/-- Exact algebraic deficiency identity for **(Path-$L^p$)** ($1 < p$, `0 ≤ s 0`). -/
theorem trajectorial_lp_deficiency {p : ℝ} (hp : 1 < p) {s : ℕ → ℝ} (hs0 : 0 ≤ s 0) (T : ℕ) :
    (p / (p - 1)) ^ p * s T ^ p - (p / (p - 1)) * s 0 ^ p +
        ∑ i ∈ Finset.range T, doobLpMultiplier p (partialSups s i) * (s (i + 1) - s i) -
        partialSups s T ^ p =
      ((p - 1) * partialSups s T ^ p - (p ^ 2 / (p - 1)) * partialSups s T ^ (p - 1) * s T +
          (p / (p - 1)) ^ p * s T ^ p) +
        (p / (p - 1)) * ∑ i ∈ Finset.range T,
          (partialSups s (i + 1) ^ p - partialSups s i ^ p -
            p * partialSups s i ^ (p - 1) * (partialSups s (i + 1) - partialSups s i)) := by
  linarith [trajectorial_lp_core_id hp hs0 T]

private lemma trajectorial_lp_gap_nonneg {p : ℝ} (hp : 1 < p) {s : ℕ → ℝ} (hs0 : 0 ≤ s 0) (T : ℕ) :
    0 ≤ (p / (p - 1)) * ∑ i ∈ Finset.range T,
      (partialSups s (i + 1) ^ p - partialSups s i ^ p -
        p * partialSups s i ^ (p - 1) * (partialSups s (i + 1) - partialSups s i)) :=
  mul_nonneg (div_nonneg (zero_lt_one.trans hp).le (sub_pos.mpr hp).le)
    (Finset.sum_nonneg fun i _ ↦ by
      linarith [Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow hp.le
        (hs0.trans (le_partialSups_of_le s (Nat.zero_le (i + 1))))
        (hs0.trans (le_partialSups_of_le s (Nat.zero_le i)))])

/-- Intermediate pathwise $L^p$ bound (`1 < p`, `0 ≤ s 0`) isolating
`partialSups s T ^ (p - 1) * s T`. -/
theorem partialSups_rpow_le_div_mul_sum_doobLpMultiplier {p : ℝ} (hp : 1 < p)
    {s : ℕ → ℝ} (T : ℕ) (hs0 : 0 ≤ s 0) :
    partialSups s T ^ p ≤
      (1 / p) * ∑ i ∈ Finset.range T, doobLpMultiplier p (partialSups s i) * (s (i + 1) - s i) +
        (p / (p - 1)) * partialSups s T ^ (p - 1) * s T - (1 / (p - 1)) * s 0 ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpre : p * partialSups s T ^ p ≤
      ∑ i ∈ Finset.range T, doobLpMultiplier p (partialSups s i) * (s (i + 1) - s i) +
        (p ^ 2 / (p - 1)) * partialSups s T ^ (p - 1) * s T - (p / (p - 1)) * s 0 ^ p := by
    linarith [trajectorial_lp_core_id hp hs0 T, trajectorial_lp_gap_nonneg hp hs0 T]
  have hscaled := mul_le_mul_of_nonneg_left hpre (one_div_nonneg.mpr hp0.le)
  linarith [show (1 / p) * (p * partialSups s T ^ p) = partialSups s T ^ p by field_simp [hp0.ne'],
    show (1 / p) * ((p ^ 2 / (p - 1)) * partialSups s T ^ (p - 1) * s T) =
      (p / (p - 1)) * partialSups s T ^ (p - 1) * s T by field_simp [hp0.ne'],
    show (1 / p) * ((p / (p - 1)) * s 0 ^ p) = (1 / (p - 1)) * s 0 ^ p by field_simp [hp0.ne']]

/-- **(Path-$L^p$)**: sharp pathwise $L^p$ maximal inequality (`1 < p`, `0 ≤ s 0`, `0 ≤ s T`, so in
particular whenever `∀ i ≤ T, 0 ≤ s i`). -/
theorem partialSups_rpow_le_sum_doobLpMultiplier {p : ℝ} (hp : 1 < p) {s : ℕ → ℝ} (T : ℕ)
    (hs0 : 0 ≤ s 0) (hsT : 0 ≤ s T) :
    partialSups s T ^ p ≤
      (p / (p - 1)) ^ p * s T ^ p - (p / (p - 1)) * s 0 ^ p +
        ∑ i ∈ Finset.range T, doobLpMultiplier p (partialSups s i) * (s (i + 1) - s i) := by
  linarith [trajectorial_lp_deficiency hp hs0 T, trajectorial_lp_gap_nonneg hp hs0 T,
    doobYoungHomogeneous_nonneg hp (hs0.trans (le_partialSups_of_le s (Nat.zero_le T))) hsT]

/-- **(Path-$L^1$)**: sharp pathwise $L^1$ ($L \log L$) inequality for `0 < s 0` and `0 ≤ s T`. -/
theorem partialSups_le_sum_doobL1Multiplier {s : ℕ → ℝ} (T : ℕ) (hs0 : 0 < s 0)
    (hsT : 0 ≤ s T) :
    partialSups s T ≤ (Real.exp 1 / (Real.exp 1 - 1)) *
      (s T * Real.log (s T) + s 0 - s 0 * Real.log (s 0) +
        ∑ i ∈ Finset.range T, doobL1Multiplier (partialSups s i) * (s (i + 1) - s i)) := by
  have hm_pos : ∀ i, 0 < partialSups s i :=
    fun i ↦ hs0.trans_le (le_partialSups_of_le s (Nat.zero_le i))
  have hsum_step :
      partialSups s T - s 0 + s 0 * Real.log (s 0) - partialSups s T * Real.log (partialSups s T) ≤
        ∑ i ∈ Finset.range T,
          doobL1Multiplier (partialSups s i) * (partialSups s (i + 1) - partialSups s i) := by
    have htel : ∑ i ∈ Finset.range T,
        ((partialSups s (i + 1) - partialSups s (i + 1) * Real.log (partialSups s (i + 1))) -
          (partialSups s i - partialSups s i * Real.log (partialSups s i))) =
        partialSups s T - s 0 + s 0 * Real.log (s 0) -
          partialSups s T * Real.log (partialSups s T) := by
      rw [Finset.sum_range_sub (fun i ↦
        partialSups s i - partialSups s i * Real.log (partialSups s i)) T, partialSups_zero]; ring
    exact htel ▸ Finset.sum_le_sum fun i _ ↦ by
      rw [doobL1Multiplier_def]
      linarith [Real.mul_log_sub_mul_log_ge (hm_pos i) (hm_pos (i + 1)).le]
  have hlog_bd : s T * Real.log (partialSups s T) ≤
      s T * Real.log (s T) + partialSups s T / Real.exp 1 := by
    rcases hsT.eq_or_lt with hz | hsT_pos
    · simp only [← hz, zero_mul, zero_add]; exact div_nonneg (hm_pos T).le (Real.exp_pos 1).le
    · have hmul := mul_log_div_le_div_exp_one hsT_pos (hm_pos T)
      rw [Real.log_div (hm_pos T).ne' hsT_pos.ne', mul_sub] at hmul; linarith
  have hoy_mul : doobL1Multiplier (partialSups s T) * (s T - partialSups s T) =
      -s T * Real.log (partialSups s T) + partialSups s T * Real.log (partialSups s T) := by
    rw [doobL1Multiplier_def]; ring
  have hepos : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hmul := mul_le_mul_of_nonneg_left (show partialSups s T * (1 - (Real.exp 1)⁻¹) ≤
      s T * Real.log (s T) + s 0 - s 0 * Real.log (s 0) +
        ∑ i ∈ Finset.range T, doobL1Multiplier (partialSups s i) * (s (i + 1) - s i) by
    linarith [hsum_step, sum_apply_partialSups_mul_sub_eq s doobL1Multiplier T, hoy_mul, hlog_bd,
      div_eq_mul_inv (partialSups s T) (Real.exp 1)]) (div_pos (Real.exp_pos 1) hepos).le
  rwa [show (Real.exp 1 / (Real.exp 1 - 1)) * (partialSups s T * (1 - (Real.exp 1)⁻¹)) =
    partialSups s T by field_simp [hepos.ne', (Real.exp_pos 1).ne']] at hmul

/-- Zero-sequence boundary case for **(Path-$L^1$)**: if `∀ i ≤ T, s i = 0`, both sides vanish. -/
theorem partialSups_le_sum_doobL1Multiplier_of_forall_eq_zero {s : ℕ → ℝ} {T : ℕ}
    (hs : ∀ i ≤ T, s i = 0) :
    partialSups s T ≤ (Real.exp 1 / (Real.exp 1 - 1)) *
      (s T * Real.log (s T) + s 0 - s 0 * Real.log (s 0) +
        ∑ i ∈ Finset.range T, doobL1Multiplier (partialSups s i) * (s (i + 1) - s i)) := by
  have hmT : partialSups s T = 0 := le_antisymm (partialSups_le s T 0 fun j hj ↦ (hs j hj).le)
    ((hs 0 (Nat.zero_le T)).symm.le.trans (le_partialSups_of_le s (Nat.zero_le T)))
  have hsum0 : ∑ i ∈ Finset.range T, doobL1Multiplier (partialSups s i) * (s (i + 1) - s i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_range] at hi; rw [hs (i + 1) hi, hs i hi.le, sub_self, mul_zero]
  rw [hmT, hs T le_rfl, hs 0 (Nat.zero_le T), hsum0]; simp

/-- Sharpness counterexample for **(Path-$L^1$)**: `0 < s 0` is essential under `Real.log 0 = 0`
(`T = 1`, `s 0 = 0`, `s 1 = 1`). -/
theorem exists_nonneg_seq_zero_initial_not_path_l1 :
    ∃ (T : ℕ) (s : ℕ → ℝ), (∀ i, 0 ≤ s i) ∧ s 0 = 0 ∧
      ¬ (partialSups s T ≤ (Real.exp 1 / (Real.exp 1 - 1)) *
        (s T * Real.log (s T) + s 0 - s 0 * Real.log (s 0) +
          ∑ i ∈ Finset.range T, doobL1Multiplier (partialSups s i) * (s (i + 1) - s i))) := by
  refine ⟨1, fun i ↦ if i = 0 then 0 else 1, fun i ↦ by dsimp only; split_ifs <;> norm_num, rfl, ?_⟩
  have hm1 : partialSups (fun i : ℕ ↦ if i = 0 then (0 : ℝ) else 1) 1 = 1 := by
    change partialSups (fun i : ℕ ↦ if i = 0 then (0 : ℝ) else 1) (Order.succ 0) = 1
    rw [partialSups_succ, partialSups_zero]; norm_num
  rw [hm1]; simp [doobL1Multiplier_def]

/-- Witness exhibiting equality attainment and strict inequality in **(Path-$L^p$)** (`1 < p`). -/
theorem exists_path_doob_lp_eq_and_lt {p : ℝ} (hp : 1 < p) :
    (∃ (T : ℕ) (s : ℕ → ℝ), 0 < s 0 ∧ 0 < s T ∧
      partialSups s T ^ p =
        (p / (p - 1)) ^ p * s T ^ p - (p / (p - 1)) * s 0 ^ p +
          ∑ i ∈ Finset.range T, doobLpMultiplier p (partialSups s i) * (s (i + 1) - s i)) ∧
    (∃ (T : ℕ) (s : ℕ → ℝ), 0 < s 0 ∧ 0 < s T ∧
      partialSups s T ^ p <
        (p / (p - 1)) ^ p * s T ^ p - (p / (p - 1)) * s 0 ^ p +
          ∑ i ∈ Finset.range T, doobLpMultiplier p (partialSups s i) * (s (i + 1) - s i)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : 1 < p / (p - 1) := (one_lt_div hp1).mpr (by linarith)
  refine ⟨⟨1, fun i ↦ if i = 0 then p / (p - 1) else 1, by positivity, by norm_num, ?_⟩,
    ⟨0, fun _ ↦ 1, by norm_num, by norm_num, ?_⟩⟩
  · let s : ℕ → ℝ := fun i ↦ if i = 0 then p / (p - 1) else 1
    have hm1 : partialSups s 1 = p / (p - 1) := by
      change partialSups s (Order.succ 0) = p / (p - 1)
      rw [partialSups_succ, partialSups_zero]; exact sup_eq_left.mpr hpq.le
    change partialSups s 1 ^ p = (p / (p - 1)) ^ p * s 1 ^ p - (p / (p - 1)) * s 0 ^ p +
      ∑ i ∈ Finset.range 1, doobLpMultiplier p (partialSups s i) * (s (i + 1) - s i)
    rw [hm1, Finset.sum_range_one, partialSups_zero, doobLpMultiplier_def]
    simp only [s, ↓reduceIte, one_ne_zero, zero_add, Real.one_rpow, mul_one,
      Real.rpow_sub_one (div_pos hp0 hp1).ne' p]
    field_simp [hp0.ne', hp1.ne']; ring
  · simp only [partialSups_zero, Real.one_rpow, Finset.range_zero, Finset.sum_empty, add_zero]
    have hlt := Real.rpow_add_mul_rpow_sub_one_mul_sub_lt_rpow hp (zero_le_one.trans hpq.le)
      zero_le_one hpq.ne'
    have hfrac : p * (p / (p - 1) - 1) = p / (p - 1) := by field_simp [hp1.ne']; ring
    simp only [Real.one_rpow, mul_one] at hlt; linarith

end DeterministicTrajectorial

end ProbabilityTheory

end
