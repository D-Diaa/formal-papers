module

public import PaperLib.InformationTheory.Entropy.LogDeterminant
public import PaperLib.MeasureTheory.Geometric.ComplexStiefelIntegral
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

/-!
# Gram Method of Types and Asymptotics of Polar Normalization Constants

This module proves Stirling-type asymptotics for the complex Stiefel polar normalization constant
`Matrix.polarIntegralConst k n` and establishes the exponential volume bounds for Gram type sets
`T(n, O) = {X ∈ M_{n×k}(ℂ) | Xᴴ * X ∈ O}` in terms of the log-determinant entropy
`InformationTheory.logDetEntropy` under standard Lean axioms.

## Main declarations

* `Matrix.isBigO_log_polarIntegralConst_sub`, `Matrix.isLittleO_log_polarIntegralConst_sub`,
  `Matrix.tendsto_log_polarIntegralConst_div`,
  `Matrix.isLittleO_log_polarIntegralConst_div_one`,
  `Matrix.tendsto_log_polarIntegralConst_div_one`: Stirling asymptotic expansion of
  `Real.log (Matrix.polarIntegralConst k n)` and rank-one comparison.
* `InformationTheory.gramTypeSet`, `InformationTheory.gramTypeSet_def`,
  `InformationTheory.mem_gramTypeSet_iff`, `InformationTheory.gramTypeSet_mono`: Gram type set
  `{X | Xᴴ * X ∈ O}`.
* `InformationTheory.logDetEntropy_toEuclideanLin_of_posDef`,
  `InformationTheory.logDetEntropy_toEuclideanLin_of_posSemidef_not_posDef`,
  `InformationTheory.logDetEntropy_toEuclideanLin_eq_half_gram`,
  `InformationTheory.gramLogDetEntropy_univ_eq_half`: bridge identities relating
  `InformationTheory.logDetEntropy` and `InformationTheory.gramLogDetEntropy`.
* `InformationTheory.volume_gramTypeSet_lt_top_of_entry_bound`,
  `InformationTheory.volume_gramTypeSet_lt_top_of_isCompact_closure`,
  `InformationTheory.volume_gramTypeSet_pos_of_nhdsWithin`,
  `InformationTheory.gramMethodOfTypes_lower_eventually`,
  `InformationTheory.gramMethodOfTypes_lower_isLittleO`,
  `InformationTheory.gramMethodOfTypes_lower_liminf`,
  `InformationTheory.gramMethodOfTypes_lower_liminf_logDetEntropy`,
  `InformationTheory.gramMethodOfTypes_upper_eventually`: exponential volume bounds for Gram type
  sets.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Asymptotics ComplexConjugate ComplexOrder ENNReal Matrix NNReal MatrixOrder Topology

namespace Matrix

private theorem stirling_log_factorial_bounds {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.log m - m + Real.log m / 2 + Real.log (2 * Real.pi) / 2 ≤
      Real.log m.factorial ∧
    Real.log m.factorial ≤
      (m : ℝ) * Real.log m - m + Real.log (2 * m) / 2 +
        Real.log (Stirling.stirlingSeq 1) + 12⁻¹ := by
  have hm0 : m ≠ 0 := by omega
  refine ⟨Stirling.le_log_factorial_stirling hm0, ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have h1 : Real.log (Stirling.stirlingSeq (r + 1)) ≤ Real.log (Stirling.stirlingSeq 1) :=
    Real.log_le_log (Stirling.stirlingSeq'_pos r) (Stirling.stirlingSeq'_antitone (Nat.zero_le r))
  rw [Nat.succ_eq_add_one]
  have h2 := Stirling.log_stirlingSeq_formula (r + 1)
  have hm_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hlog : Real.log (((r + 1 : ℕ) : ℝ) / Real.exp 1) = Real.log (r + 1 : ℕ) - 1 := by
    rw [Real.log_div hm_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [h2, hlog] at h1
  have h1a : 1 / 2 * Real.log (2 * ((r + 1 : ℕ) : ℝ)) =
      Real.log (2 * ((r + 1 : ℕ) : ℝ)) / 2 := by ring
  have h1b : ((r + 1 : ℕ) : ℝ) * (Real.log (r + 1 : ℕ) - 1) =
      ((r + 1 : ℕ) : ℝ) * Real.log (r + 1 : ℕ) - ((r + 1 : ℕ) : ℝ) := by ring
  push_cast at h1 h1a h1b ⊢
  rw [h1a, h1b] at h1
  linarith [h1]

private theorem abs_sub_log_factorial_le (k : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, 2 * k + 1 ≤ n → ∀ j ∈ Finset.Icc 1 k,
      |Real.log ((n - j).factorial : ℝ) - ((n : ℝ) * Real.log n - n)| ≤
        C + ((k : ℝ) + 1) * Real.log n := by
  let A : ℝ :=
    max (|Real.log (2 * Real.pi) / 2|)
      (|Real.log 2 / 2 + Real.log (Stirling.stirlingSeq 1) + 12⁻¹|)
  refine ⟨2 * (k : ℝ) + (k : ℝ) + A, fun n hn j hj ↦ ?_⟩
  rw [Finset.mem_Icc] at hj
  have hmj : 1 ≤ n - j := by omega
  have hm_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := Nat.cast_pos.mpr hmj
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hmj1 : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast hmj
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlogm_nn : 0 ≤ Real.log (n - j : ℕ) := Real.log_nonneg hmj1
  have hm_le_n : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
  have hm_eq : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
  have hlogm_le : Real.log (n - j : ℕ) ≤ Real.log n := Real.log_le_log hm_pos hm_le_n
  have hdiv : (n : ℝ) / ((n - j : ℕ) : ℝ) = 1 + (j : ℝ) / ((n - j : ℕ) : ℝ) := by
    rw [hm_eq]; field_simp [hm_eq ▸ hm_pos.ne']
    linarith
  have hlog_div_le : Real.log ((n : ℝ) / ((n - j : ℕ) : ℝ)) ≤ (j : ℝ) / ((n - j : ℕ) : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn_pos hm_pos)
    linarith [hdiv]
  have hn_le_2m : (n : ℝ) ≤ 2 * ((n - j : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 2 * (n - j))
  have hratio : (n : ℝ) * ((j : ℝ) / ((n - j : ℕ) : ℝ)) ≤ 2 * (k : ℝ) := by
    have h1 : (j : ℝ) ≤ k := by exact_mod_cast hj.2
    have h2 : (n : ℝ) * ((j : ℝ) / ((n - j : ℕ) : ℝ)) ≤
        (2 * ((n - j : ℕ) : ℝ)) * ((k : ℝ) / ((n - j : ℕ) : ℝ)) := by
      gcongr
    have h3 : (2 * ((n - j : ℕ) : ℝ)) * ((k : ℝ) / ((n - j : ℕ) : ℝ)) = 2 * (k : ℝ) := by
      field_simp [hm_pos.ne']
    linarith
  have hdiff_mul : 0 ≤ (n : ℝ) * Real.log n - ((n - j : ℕ) : ℝ) * Real.log (n - j : ℕ) ∧
      (n : ℝ) * Real.log n - ((n - j : ℕ) : ℝ) * Real.log (n - j : ℕ) ≤
        2 * (k : ℝ) + (k : ℝ) * Real.log n := by
    constructor
    · nlinarith [hm_le_n, hlogm_le, hlogm_nn]
    · have hid : (n : ℝ) * Real.log n - ((n - j : ℕ) : ℝ) * Real.log (n - j : ℕ) =
          (n : ℝ) * Real.log ((n : ℝ) / ((n - j : ℕ) : ℝ)) +
            (j : ℝ) * Real.log (n - j : ℕ) := by
        rw [Real.log_div hn_pos.ne' hm_pos.ne', hm_eq]; ring
      have h1 : (n : ℝ) * Real.log ((n : ℝ) / ((n - j : ℕ) : ℝ)) ≤ 2 * (k : ℝ) := by
        calc (n : ℝ) * Real.log ((n : ℝ) / ((n - j : ℕ) : ℝ))
            ≤ (n : ℝ) * ((j : ℝ) / ((n - j : ℕ) : ℝ)) := by gcongr
          _ ≤ 2 * (k : ℝ) := hratio
      have h2 : (j : ℝ) * Real.log (n - j : ℕ) ≤ (k : ℝ) * Real.log n := by
        have hj_le : (j : ℝ) ≤ k := by exact_mod_cast hj.2
        calc (j : ℝ) * Real.log (n - j : ℕ) ≤ (k : ℝ) * Real.log (n - j : ℕ) := by gcongr
          _ ≤ (k : ℝ) * Real.log n := by gcongr
      linarith
  have hlin : |((n - j : ℕ) : ℝ) - n| ≤ k := by
    rw [hm_eq, show (n : ℝ) - (j : ℝ) - n = -(j : ℝ) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
    exact_mod_cast hj.2
  have hbd := stirling_log_factorial_bounds hmj
  have hlow_err : -(Real.log n / 2 + A) ≤
      Real.log (n - j).factorial - (((n - j : ℕ) : ℝ) * Real.log (n - j : ℕ) - (n - j : ℕ)) := by
    have hA : |Real.log (2 * Real.pi) / 2| ≤ A := le_max_left _ _
    have hneg : -A ≤ Real.log (2 * Real.pi) / 2 := by
      linarith [neg_le_abs (Real.log (2 * Real.pi) / 2)]
    linarith [hbd.1, hlogm_nn]
  have hhigh_err :
      Real.log (n - j).factorial - (((n - j : ℕ) : ℝ) * Real.log (n - j : ℕ) - (n - j : ℕ)) ≤
        Real.log n / 2 + A := by
    have hA : |Real.log 2 / 2 + Real.log (Stirling.stirlingSeq 1) + 12⁻¹| ≤ A := le_max_right _ _
    have hpos : Real.log 2 / 2 + Real.log (Stirling.stirlingSeq 1) + 12⁻¹ ≤ A :=
      le_trans (le_abs_self _) hA
    have hlog2m : Real.log (2 * ((n - j : ℕ) : ℝ)) = Real.log 2 + Real.log (n - j : ℕ) :=
      Real.log_mul (by norm_num) hm_pos.ne'
    linarith [hbd.2, hlog2m, hlogm_le]
  rw [abs_le]
  have hlow_lin : -(k : ℝ) ≤ -(((n - j : ℕ) : ℝ) - n) ∧ -(((n - j : ℕ) : ℝ) - n) ≤ k := by
    have := abs_le.mp hlin; constructor <;> linarith
  constructor
  · linarith [hdiff_mul.2, hlow_err, hlow_lin.1, hlogn_nn]
  · linarith [hdiff_mul.1, hhigh_err, hlow_lin.2, hlogn_nn]

/-- Stirling asymptotic remainder bound for `Real.log (Matrix.polarIntegralConst k n)`:
`log c(k, n) - k * n * log (e * π / n) = O(log n)` as `n → ∞`. -/
theorem isBigO_log_polarIntegralConst_sub (k : ℕ) :
    (fun n : ℕ ↦
        Real.log (polarIntegralConst k n) -
          (k : ℝ) * (n : ℝ) * Real.log (Real.exp 1 * Real.pi / n)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.log n) := by
  by_cases hk : k = 0
  · subst hk
    simp only [polarIntegralConst_zero, Real.log_one, Nat.cast_zero, zero_mul, sub_self]
    exact Asymptotics.isBigO_zero _ _
  obtain ⟨C, hC⟩ := abs_sub_log_factorial_le k
  let D : ℝ := (k : ℝ) * C + |((k * (k - 1) / 2 : ℕ) : ℝ) * Real.log Real.pi|
  let M : ℝ := |D| / Real.log 2 + (k : ℝ) * ((k : ℝ) + 1)
  refine Asymptotics.isBigO_iff.mpr
    ⟨M, Filter.eventually_atTop.mpr ⟨max (2 * k + 1) 2, fun n hn ↦ ?_⟩⟩
  have hn_k : 2 * k + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  have hlogn_pos : 0 < Real.log n := lt_of_lt_of_le hlog2_pos hlogn_ge
  have hprod_pos : 0 < ∏ j ∈ Finset.Icc 1 k, ((n - j).factorial : ℝ) :=
    Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hlog_prod :
      Real.log (∏ j ∈ Finset.Icc 1 k, ((n - j).factorial : ℝ)) =
        ∑ j ∈ Finset.Icc 1 k, Real.log ((n - j).factorial : ℝ) :=
    Real.log_prod fun _ _ ↦ (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  have hlog_const :
      Real.log (polarIntegralConst k n) =
        (n * k : ℝ) * Real.log Real.pi - ((k * (k - 1) / 2 : ℕ) : ℝ) * Real.log Real.pi -
          ∑ j ∈ Finset.Icc 1 k, Real.log ((n - j).factorial : ℝ) := by
    rw [polarIntegralConst_def, Real.log_div (pow_pos Real.pi_pos _).ne'
      (mul_pos (pow_pos Real.pi_pos _) hprod_pos).ne',
      Real.log_mul (pow_pos Real.pi_pos _).ne' hprod_pos.ne',
      Real.log_pow, Real.log_pow, hlog_prod]
    push_cast; ring
  have hmain_log :
      (k : ℝ) * (n : ℝ) * Real.log (Real.exp 1 * Real.pi / n) =
        (n * k : ℝ) * Real.log Real.pi - (k : ℝ) * ((n : ℝ) * Real.log n - n) := by
    rw [Real.log_div (mul_pos (Real.exp_pos 1) Real.pi_pos).ne' hn_pos.ne',
      Real.log_mul (Real.exp_pos 1).ne' Real.pi_pos.ne', Real.log_exp]
    ring
  have hcard : (Finset.Icc 1 k).card = k := by simp
  have hsum_split :
      ∑ j ∈ Finset.Icc 1 k,
        (Real.log ((n - j).factorial : ℝ) - ((n : ℝ) * Real.log n - n)) =
      (∑ j ∈ Finset.Icc 1 k, Real.log ((n - j).factorial : ℝ)) -
        (k : ℝ) * ((n : ℝ) * Real.log n - n) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
  have hdiff_eq :
      Real.log (polarIntegralConst k n) -
        (k : ℝ) * (n : ℝ) * Real.log (Real.exp 1 * Real.pi / n) =
      -((k * (k - 1) / 2 : ℕ) : ℝ) * Real.log Real.pi -
        ∑ j ∈ Finset.Icc 1 k,
          (Real.log ((n - j).factorial : ℝ) - ((n : ℝ) * Real.log n - n)) := by
    rw [hlog_const, hmain_log, hsum_split]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlogn_pos, hdiff_eq]
  have htri :
      |-((k * (k - 1) / 2 : ℕ) : ℝ) * Real.log Real.pi -
          ∑ j ∈ Finset.Icc 1 k, (Real.log ((n - j).factorial : ℝ) - ((n : ℝ) * Real.log n - n))| ≤
        |((k * (k - 1) / 2 : ℕ) : ℝ) * Real.log Real.pi| +
          ∑ j ∈ Finset.Icc 1 k,
            |Real.log ((n - j).factorial : ℝ) - ((n : ℝ) * Real.log n - n)| := by
    calc |-((k * (k - 1) / 2 : ℕ) : ℝ) * Real.log Real.pi -
            ∑ j ∈ Finset.Icc 1 k, (Real.log ((n - j).factorial : ℝ) - ((n : ℝ) * Real.log n - n))|
        ≤ |-((k * (k - 1) / 2 : ℕ) : ℝ) * Real.log Real.pi| +
            |∑ j ∈ Finset.Icc 1 k,
              (Real.log ((n - j).factorial : ℝ) - ((n : ℝ) * Real.log n - n))| :=
          abs_sub _ _
      _ ≤ |((k * (k - 1) / 2 : ℕ) : ℝ) * Real.log Real.pi| +
            ∑ j ∈ Finset.Icc 1 k,
              |Real.log ((n - j).factorial : ℝ) - ((n : ℝ) * Real.log n - n)| := by
          rw [show -((k * (k - 1) / 2 : ℕ) : ℝ) * Real.log Real.pi =
            -(((k * (k - 1) / 2 : ℕ) : ℝ) * Real.log Real.pi) by ring, abs_neg]
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
  have hsum_le :
      ∑ j ∈ Finset.Icc 1 k, |Real.log ((n - j).factorial : ℝ) - ((n : ℝ) * Real.log n - n)| ≤
        (k : ℝ) * (C + ((k : ℝ) + 1) * Real.log n) := by
    calc ∑ j ∈ Finset.Icc 1 k, |Real.log ((n - j).factorial : ℝ) - ((n : ℝ) * Real.log n - n)|
        ≤ ∑ _j ∈ Finset.Icc 1 k, (C + ((k : ℝ) + 1) * Real.log n) :=
          Finset.sum_le_sum fun j hj ↦ hC n hn_k j hj
      _ = (k : ℝ) * (C + ((k : ℝ) + 1) * Real.log n) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hD : |D| ≤ |D| / Real.log 2 * Real.log n := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hlog2_pos]
    calc Real.log 2 * |D| ≤ Real.log n * |D| := by gcongr
      _ = |D| * Real.log n := mul_comm _ _
  calc |-((k * (k - 1) / 2 : ℕ) : ℝ) * Real.log Real.pi -
          ∑ j ∈ Finset.Icc 1 k, (Real.log ((n - j).factorial : ℝ) - ((n : ℝ) * Real.log n - n))|
      ≤ D + (k : ℝ) * ((k : ℝ) + 1) * Real.log n := by linarith
    _ ≤ |D| + (k : ℝ) * ((k : ℝ) + 1) * Real.log n := by linarith [le_abs_self D]
    _ ≤ M * Real.log n := by dsimp only [M]; linarith

/-- Little-o asymptotic for `Real.log (Matrix.polarIntegralConst k n)`:
`log c(k, n) - k * n * log (e * π / n) = o(n)` as `n → ∞`. -/
theorem isLittleO_log_polarIntegralConst_sub (k : ℕ) :
    (fun n : ℕ ↦
        Real.log (polarIntegralConst k n) -
          (k : ℝ) * (n : ℝ) * Real.log (Real.exp 1 * Real.pi / n)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  have hlog : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).comp_tendsto
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h0
  exact (isBigO_log_polarIntegralConst_sub k).trans_isLittleO hlog

/-- Divided-by-`n` convergence for `Real.log (Matrix.polarIntegralConst k n)`:
`log c(k, n) / n - k * log (e * π / n) → 0` as `n → ∞`. -/
theorem tendsto_log_polarIntegralConst_div (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        Real.log (polarIntegralConst k n) / n -
          (k : ℝ) * Real.log (Real.exp 1 * Real.pi / n))
      Filter.atTop (nhds 0) := by
  have h0 := (isLittleO_log_polarIntegralConst_sub k).tendsto_div_nhds_zero
  refine h0.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-- Comparison asymptotic between `c(k, n)` and `k^{kn} c(1, kn)`:
`log c(k, n) - k * n * log k - log c(1, k * n) = o(n)` as `n → ∞`. -/
theorem isLittleO_log_polarIntegralConst_div_one (k : ℕ) :
    (fun n : ℕ ↦
        Real.log (polarIntegralConst k n) - ((k * n : ℕ) : ℝ) * Real.log k -
          Real.log (polarIntegralConst 1 (k * n))) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  by_cases hk : k = 0
  · subst hk
    simp only [polarIntegralConst_zero, zero_mul, polarIntegralConst_one, Nat.zero_sub,
      Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Real.log_one, Nat.cast_zero,
      sub_self]
    exact Asymptotics.isLittleO_zero _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have h1 := isLittleO_log_polarIntegralConst_sub k
  have h2 := (isLittleO_log_polarIntegralConst_sub 1).comp_tendsto
    (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by
      calc N ≤ n := hn
        _ ≤ k * n := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hk)⟩)
  have hk_bigO :
      ((fun n : ℕ ↦ (n : ℝ)) ∘ (k * ·)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨(k : ℝ), Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩⟩
    simp only [Function.comp_apply, Nat.cast_mul, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
    exact le_rfl
  have h2' :
      (fun n : ℕ ↦
          Real.log (polarIntegralConst 1 (k * n)) -
            (k * n : ℝ) * Real.log (Real.exp 1 * Real.pi / (k * n : ℕ))) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ)) := by
    refine (h2.trans_isBigO hk_bigO).congr'
      (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩) Filter.EventuallyEq.rfl
    simp [Function.comp_apply]
  refine (h1.sub h2').congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    Filter.EventuallyEq.rfl
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_eq :
      Real.log (Real.exp 1 * Real.pi / ((k * n : ℕ) : ℝ)) =
        Real.log (Real.exp 1 * Real.pi / n) - Real.log k := by
    push_cast
    rw [show Real.exp 1 * Real.pi / ((k : ℝ) * (n : ℝ)) =
      (Real.exp 1 * Real.pi / n) / k by ring]
    exact Real.log_div (div_pos (mul_pos (Real.exp_pos 1) Real.pi_pos) hn_pos).ne' hk_pos.ne'
  rw [hlog_eq]
  push_cast
  ring

/-- Divided-by-`n` limit comparing `log c(k, n)` with `k * n * log k + log c(1, k * n)`. -/
theorem tendsto_log_polarIntegralConst_div_one (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Real.log (polarIntegralConst k n) - ((k * n : ℕ) : ℝ) * Real.log k -
          Real.log (polarIntegralConst 1 (k * n))) / n)
      Filter.atTop (nhds 0) :=
  (isLittleO_log_polarIntegralConst_div_one k).tendsto_div_nhds_zero

end Matrix

namespace InformationTheory

section GramMethodOfTypes

/-- The Gram type set `T(n, O) = {X ∈ M_{n×k}(ℂ) | Xᴴ * X ∈ O}` of `n × k` complex matrices
whose Gram matrix lies in `O`. -/
def gramTypeSet (n : ℕ) {k : ℕ} (O : Set (Matrix (Fin k) (Fin k) ℂ)) :
    Set (Matrix (Fin n) (Fin k) ℂ) :=
  {X | Xᴴ * X ∈ O}

/-- Definitional unfolding of `InformationTheory.gramTypeSet`. -/
theorem gramTypeSet_def (n : ℕ) {k : ℕ} (O : Set (Matrix (Fin k) (Fin k) ℂ)) :
    gramTypeSet n O = {X | Xᴴ * X ∈ O} := by rfl

/-- Membership characterization for `InformationTheory.gramTypeSet`. -/
@[simp] theorem mem_gramTypeSet_iff {n k : ℕ} {O : Set (Matrix (Fin k) (Fin k) ℂ)}
    (X : Matrix (Fin n) (Fin k) ℂ) :
    X ∈ gramTypeSet n O ↔ Xᴴ * X ∈ O := by rfl

/-- Monotonicity of `InformationTheory.gramTypeSet` in the target set `O`. -/
theorem gramTypeSet_mono {n k : ℕ} {O₁ O₂ : Set (Matrix (Fin k) (Fin k) ℂ)} (h : O₁ ⊆ O₂) :
    gramTypeSet n O₁ ⊆ gramTypeSet n O₂ := fun _ hX ↦ h hX

/-- When `Q` is positive definite, `Q.toEuclideanLin` has finite log-determinant entropy
`Real.log Q.det.re`. -/
theorem logDetEntropy_toEuclideanLin_of_posDef {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℂ}
    (hQ : Q.PosDef) :
    logDetEntropy Q.toEuclideanLin = (Real.log Q.det.re : EReal) := by
  have hinj : Function.Injective Q.toEuclideanLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    have hx_ne : WithLp.ofLp x ≠ 0 := fun h ↦ hx0 (WithLp.ofLp_injective (p := 2) h)
    have hdot : star (WithLp.ofLp x) ⬝ᵥ (Q *ᵥ (WithLp.ofLp x)) = 0 := by
      have hx' : Q *ᵥ (WithLp.ofLp x) = 0 := by
        simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hx
      rw [hx', dotProduct_zero]
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2 hx_ne
    rw [hdot] at hpos
    exact lt_irrefl 0 hpos
  have hdet_im : Q.det.im = 0 := by
    have hstar : star Q.det = Q.det := by rw [← Matrix.det_conjTranspose, hQ.isHermitian.eq]
    have him := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hdet_pos : 0 < Q.det.re := (Complex.pos_iff.mp hQ.det_pos).1
  have habs : absDet Q.toEuclideanLin = Q.det.re := by
    rw [absDet_eq_abs_det, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
    rw [Complex.norm_def, Complex.normSq_apply, hdet_im, mul_zero, add_zero,
      Real.sqrt_mul_self hdet_pos.le]
  rw [logDetEntropy_of_injective hinj, habs]

/-- When `Q` is positive semidefinite and not positive definite, `Q.toEuclideanLin` has
log-determinant entropy `⊥`. -/
theorem logDetEntropy_toEuclideanLin_of_posSemidef_not_posDef {k : ℕ}
    {Q : Matrix (Fin k) (Fin k) ℂ} (hQ : Q.PosSemidef) (hnot : ¬ Q.PosDef) :
    logDetEntropy Q.toEuclideanLin = ⊥ := by
  rw [logDetEntropy_eq_bot_iff]
  intro hinj
  apply hnot
  refine hQ.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det Q).mpr ?_)
  have hdet0 : Q.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hQv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hv_eq : Q.toEuclideanLin (WithLp.toLp 2 v) = Q.toEuclideanLin 0 := by
      apply WithLp.ofLp_injective (p := 2)
      simpa [Matrix.toLpLin_apply] using hQv
    exact hv0 (congrArg WithLp.ofLp (hinj hv_eq))
  exact hdet0.isUnit

/-- Gram-matrix entropy identity for rectangular complex matrices:
`logDetEntropy T.toEuclideanLin = (1 / 2) * logDetEntropy (Tᴴ * T).toEuclideanLin`. -/
theorem logDetEntropy_toEuclideanLin_eq_half_gram {n k : ℕ} (T : Matrix (Fin n) (Fin k) ℂ) :
    logDetEntropy T.toEuclideanLin =
      ((1 / 2 : ℝ) : EReal) * logDetEntropy (Tᴴ * T).toEuclideanLin := by
  rw [logDetEntropy_eq_half_gram T.toEuclideanLin]
  congr 3
  ext i j
  rw [Matrix.of_apply, PiLp.inner_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [Matrix.toEuclideanLin, Matrix.mulVec_single, mul_comm]

/-- On the full index set `Finset.univ`, `InformationTheory.gramLogDetEntropy Q Finset.univ`
equals `(1 / 2) * logDetEntropy Q.toEuclideanLin`. -/
theorem gramLogDetEntropy_univ_eq_half {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℂ}
    (hQ : Q.PosSemidef) :
    gramLogDetEntropy Q Finset.univ = ((1 / 2 : ℝ) : EReal) * logDetEntropy Q.toEuclideanLin := by
  let e : EuclideanSpace ℂ (Fin k) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Finset.univ : Finset (Fin k)) :=
    { toLinearEquiv :=
        { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x.ofLp i.1)
          invFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x.ofLp ⟨i, Finset.mem_univ i⟩)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      norm_map' := fun x ↦ by
        have hsq :
            ‖WithLp.toLp 2 (fun i : (Finset.univ : Finset (Fin k)) ↦ x.ofLp i.1)‖ ^ 2 =
              ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Finset.sum_attach (Finset.univ : Finset (Fin k)) (fun i ↦ ‖x.ofLp i‖ ^ 2)
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hcomp :
      (CFC.sqrt Q).toEuclideanLin =
        (gramSqrtMap Q Finset.univ).comp e.toLinearEquiv.toLinearMap := by
    ext x r
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      gramSqrtMap_apply]
    have hin : x = gramSubsetEmbed Finset.univ (e x) := by
      apply WithLp.ofLp_injective
      ext i
      change x i = gramSubsetEmbed Finset.univ (e x) i
      simp [gramSubsetEmbed_def, e]
      rfl
    rw [← hin]
  have hsqrt_gram : (CFC.sqrt Q)ᴴ * CFC.sqrt Q = Q := by
    have hh : (CFC.sqrt Q).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
    rw [hh.eq, CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
  have h1 : logDetEntropy (CFC.sqrt Q).toEuclideanLin = gramLogDetEntropy Q Finset.univ := by
    rw [hcomp, logDetEntropy_comp_of_surjective _ _ e.surjective,
      logDetEntropy_linearIsometryEquiv, add_zero, gramLogDetEntropy_def]
  rw [← h1, logDetEntropy_toEuclideanLin_eq_half_gram (CFC.sqrt Q), hsqrt_gram]

private def entryBall {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℂ) (r : ℝ) :
    Set (Matrix (Fin k) (Fin k) ℂ) :=
  ⋂ p : Fin k × Fin k, {M | ‖M p.1 p.2 - Q p.1 p.2‖ < r}

private theorem mem_entryBall_iff {k : ℕ} (Q M : Matrix (Fin k) (Fin k) ℂ) (r : ℝ) :
    M ∈ entryBall Q r ↔ ∀ i j : Fin k, ‖M i j - Q i j‖ < r := by
  simp only [entryBall, Set.mem_iInter, Set.mem_ofPred_eq, Prod.forall]

private theorem self_mem_entryBall {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℂ) {r : ℝ} (hr : 0 < r) :
    Q ∈ entryBall Q r := by
  rw [mem_entryBall_iff]; intro i j; simpa using hr

private theorem continuous_matrix_entry {k : ℕ} (i j : Fin k) :
    Continuous (fun M : Matrix (Fin k) (Fin k) ℂ ↦ M i j) :=
  (continuous_apply j).comp (continuous_apply i : Continuous fun M : Matrix (Fin k) (Fin k) ℂ ↦ M i)

private theorem isOpen_entryBall {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℂ) (r : ℝ) :
    IsOpen (entryBall Q r) :=
  isOpen_iInter_of_finite fun p ↦
    isOpen_lt (continuous_norm.comp ((continuous_matrix_entry p.1 p.2).sub continuous_const))
      continuous_const

private theorem entryBall_entry_le {k : ℕ} {Q M : Matrix (Fin k) (Fin k) ℂ} {r : ℝ}
    (hM : M ∈ entryBall Q r) :
    ∀ i j : Fin k, ‖M i j‖ ≤ max r 0 + ∑ p : Fin k × Fin k, ‖Q p.1 p.2‖ := by
  intro i j
  have hij : ‖M i j - Q i j‖ < r := (mem_entryBall_iff Q M r).mp hM i j
  have hq : ‖Q i j‖ ≤ ∑ p : Fin k × Fin k, ‖Q p.1 p.2‖ :=
    Finset.single_le_sum (f := fun p : Fin k × Fin k ↦ ‖Q p.1 p.2‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (i, j))
  calc ‖M i j‖ = ‖(M i j - Q i j) + Q i j‖ := by ring_nf
    _ ≤ ‖M i j - Q i j‖ + ‖Q i j‖ := norm_add_le _ _
    _ ≤ max r 0 + ∑ p : Fin k × Fin k, ‖Q p.1 p.2‖ := by linarith [le_max_left r 0]

private theorem exists_entry_bound_of_isCompact_closure {k : ℕ}
    {O : Set (Matrix (Fin k) (Fin k) ℂ)} (hO : IsCompact (closure O)) :
    ∃ R : ℝ, ∀ M ∈ O, ∀ i j : Fin k, ‖M i j‖ ≤ R := by
  have hex : ∀ p : Fin k × Fin k, ∃ C : ℝ, ∀ M ∈ closure O, ‖M p.1 p.2‖ ≤ C := by
    intro p
    obtain ⟨C, hC⟩ := hO.exists_bound_of_continuousOn
      (continuous_norm.comp (continuous_matrix_entry p.1 p.2)).continuousOn
    exact ⟨C, fun M hM ↦ le_trans (le_abs_self _) (hC M hM)⟩
  choose C hC using hex
  refine ⟨∑ p : Fin k × Fin k, max (C p) 0, fun M hM i j ↦ ?_⟩
  have h1 : ‖M i j‖ ≤ max (C (i, j)) 0 :=
    le_trans (hC (i, j) M (subset_closure hM)) (le_max_left _ _)
  exact le_trans h1 (Finset.single_le_sum (f := fun p : Fin k × Fin k ↦ max (C p) 0)
    (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ (i, j)))

private theorem posDef_add_smul_one {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℂ}
    (hQ : Q.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (Q + (t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hQ.isHermitian.add ?_, fun x hx ↦ ?_⟩
  · ext i j
    by_cases hij : i = j <;> simp [hij, ne_comm, Matrix.conjTranspose_apply]
  · rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    have hre_nn : 0 ≤ star x ⬝ᵥ (Q *ᵥ x) := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ).2 x
    have h1 : 0 ≤ (star x ⬝ᵥ (Q *ᵥ x)).re := (Complex.nonneg_iff.mp hre_nn).1
    have him1 : (star x ⬝ᵥ (Q *ᵥ x)).im = 0 := (Complex.nonneg_iff.mp hre_nn).2.symm
    have h2 : 0 < (star x ⬝ᵥ x).re := by
      have hsum : (star x ⬝ᵥ x).re = ∑ i : Fin k, ‖x i‖ ^ 2 := by
        simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      rw [hsum]
      exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
        ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
    have him2 : (star x ⬝ᵥ x).im = 0 := by
      simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [Complex.pos_iff]
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      linarith [mul_pos ht h2]
    · simp [him1, him2]

private theorem exists_pos_add_smul_one_mem {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℂ}
    {W : Set (Matrix (Fin k) (Fin k) ℂ)} (hWopen : IsOpen W) (hQW : Q ∈ W) :
    ∃ t : ℝ, 0 < t ∧ Q + (t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) ∈ W := by
  let f : ℝ → Matrix (Fin k) (Fin k) ℂ :=
    fun t ↦ Q + (t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)
  have hf : Continuous f :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hnhds : f ⁻¹' W ∈ nhds (0 : ℝ) :=
    (hWopen.preimage hf).mem_nhds (by simpa [f] using hQW)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨δ / 2, half_pos hδ, hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hδ).le]
  exact half_lt_self hδ

private theorem hermitianLebesgue_pos_of_isOpen_nonempty {k : ℕ}
    {U : Set (Matrix.HermitianSpace k)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < Matrix.hermitianLebesgue k U := by
  rw [Matrix.hermitianLebesgue_def,
    Measure.map_apply (Matrix.measurable_hermitianCoordEquiv_symm k) hU.measurableSet]
  have hV : IsOpen ((Matrix.hermitianCoordEquiv k).symm ⁻¹' U) :=
    hU.preimage (Matrix.continuous_hermitianCoordEquiv_symm k)
  obtain ⟨Q, hQ⟩ := hne
  have hVne : ((Matrix.hermitianCoordEquiv k).symm ⁻¹' U).Nonempty :=
    ⟨Matrix.hermitianCoordEquiv k Q, by simpa using hQ⟩
  exact hV.measure_pos volume hVne

private theorem hermitianLebesgue_lt_top_of_entry_bound {k : ℕ}
    {U : Set (Matrix.HermitianSpace k)}
    (hbdd : ∃ R : ℝ, ∀ Q ∈ U, ∀ i j : Fin k, ‖Q.1 i j‖ ≤ R) :
    Matrix.hermitianLebesgue k U < ⊤ := by
  obtain ⟨R, hR⟩ := hbdd
  let R' : ℝ := max R 0
  let B₁ : Set (Fin k → ℝ) := Set.pi Set.univ fun _ ↦ Metric.closedBall 0 R'
  let B₂ : Set ({p : Fin k × Fin k // p.1 < p.2} → ℂ) :=
    Set.pi Set.univ fun _ ↦ Metric.closedBall 0 R'
  have hB : IsCompact (B₁ ×ˢ B₂) :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R').prod
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R')
  have hB_img : IsCompact ((Matrix.hermitianCoordEquiv k).symm '' (B₁ ×ˢ B₂)) :=
    hB.image (Matrix.continuous_hermitianCoordEquiv_symm k)
  have hU_sub : U ⊆ (Matrix.hermitianCoordEquiv k).symm '' (B₁ ×ˢ B₂) := by
    intro Q hQ
    refine ⟨Matrix.hermitianCoordEquiv k Q, ⟨fun i _ ↦ ?_, fun p _ ↦ ?_⟩,
      (Matrix.hermitianCoordEquiv k).symm_apply_apply Q⟩
    · rw [Metric.mem_closedBall, dist_zero_right, Matrix.hermitianCoordEquiv_fst]
      exact le_trans (Complex.abs_re_le_norm (Q.1 i i)) (le_trans (hR Q hQ i i) (le_max_left R 0))
    · rw [Metric.mem_closedBall, dist_zero_right, Matrix.hermitianCoordEquiv_snd]
      exact le_trans (hR Q hQ p.1.1 p.1.2) (le_max_left R 0)
  calc Matrix.hermitianLebesgue k U
      ≤ Matrix.hermitianLebesgue k ((Matrix.hermitianCoordEquiv k).symm '' (B₁ ×ˢ B₂)) :=
        measure_mono hU_sub
    _ = volume ((Matrix.hermitianCoordEquiv k).symm ⁻¹'
          ((Matrix.hermitianCoordEquiv k).symm '' (B₁ ×ˢ B₂))) := by
        rw [Matrix.hermitianLebesgue_def,
          Measure.map_apply (Matrix.measurable_hermitianCoordEquiv_symm k) hB_img.measurableSet]
    _ = volume (B₁ ×ˢ B₂) := by
        rw [Set.preimage_image_eq _ (Matrix.hermitianCoordEquiv k).symm.injective]
    _ < ⊤ := hB.measure_lt_top

private theorem measure_inter_complexGLSet {k n : ℕ} (hkn : k ≤ n)
    (A : Set (Matrix (Fin n) (Fin k) ℂ)) :
    volume (A ∩ Matrix.complexGLSet k n) = volume A := by
  apply le_antisymm (measure_mono Set.inter_subset_left)
  calc volume A ≤ volume ((A ∩ Matrix.complexGLSet k n) ∪ (Matrix.complexGLSet k n)ᶜ) :=
        measure_mono fun x hx ↦ by
          by_cases hgl : x ∈ Matrix.complexGLSet k n
          · exact Or.inl ⟨hx, hgl⟩
          · exact Or.inr hgl
    _ ≤ volume (A ∩ Matrix.complexGLSet k n) + volume (Matrix.complexGLSet k n)ᶜ :=
        measure_union_le _ _
    _ = volume (A ∩ Matrix.complexGLSet k n) := by
        rw [Matrix.volume_complexGLSet_compl hkn, add_zero]

private theorem volume_gram_preimage_eq {k n : ℕ} (hkn : k ≤ n)
    {U : Set (Matrix.HermitianSpace k)} (hUmeas : MeasurableSet U)
    (hUsub : U ⊆ Matrix.hermitianPosDefSet k) :
    volume {T : Matrix (Fin n) (Fin k) ℂ |
      ⟨Tᴴ * T, Matrix.conjTranspose_mul_self_mem_hermitianSpace T⟩ ∈ U} =
    ENNReal.ofReal (Matrix.polarIntegralConst k n) *
      ∫⁻ M in U, ENNReal.ofReal (M.1.det.re ^ (n - k)) ∂Matrix.hermitianLebesgue k := by
  let S : Set (Matrix (Fin n) (Fin k) ℂ) :=
    {T | ⟨Tᴴ * T, Matrix.conjTranspose_mul_self_mem_hermitianSpace T⟩ ∈ U}
  have hgram_meas : Measurable (fun T : Matrix (Fin n) (Fin k) ℂ ↦
      (⟨Tᴴ * T, Matrix.conjTranspose_mul_self_mem_hermitianSpace T⟩ : Matrix.HermitianSpace k)) :=
    (Continuous.subtype_mk ((continuous_id.matrix_conjTranspose).matrix_mul continuous_id)
      _).measurable
  have hSmeas : MeasurableSet S := hUmeas.preimage hgram_meas
  have hgl := Matrix.lintegral_gram_complexGL hkn (g := U.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    (measurable_const.indicator hUmeas)
  have hlhs :
      ∫⁻ T in Matrix.complexGLSet k n,
        U.indicator (fun _ ↦ (1 : ℝ≥0∞))
          ⟨Tᴴ * T, Matrix.conjTranspose_mul_self_mem_hermitianSpace T⟩ ∂volume =
      volume S := by
    have hind :
        (fun T : Matrix (Fin n) (Fin k) ℂ ↦
          U.indicator (fun _ ↦ (1 : ℝ≥0∞))
            ⟨Tᴴ * T, Matrix.conjTranspose_mul_self_mem_hermitianSpace T⟩) =
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext T
      by_cases hT : T ∈ S
      · have hT' : ⟨Tᴴ * T, Matrix.conjTranspose_mul_self_mem_hermitianSpace T⟩ ∈ U := hT
        simp [hT, hT']
      · have hT' : ⟨Tᴴ * T, Matrix.conjTranspose_mul_self_mem_hermitianSpace T⟩ ∉ U := hT
        simp [hT, hT']
    rw [hind, lintegral_indicator_const hSmeas, one_mul,
      Measure.restrict_apply hSmeas, measure_inter_complexGLSet hkn S]
  have hrhs :
      ∫⁻ M in Matrix.hermitianPosDefSet k,
        ENNReal.ofReal (M.1.det.re ^ (n - k)) * U.indicator (fun _ ↦ (1 : ℝ≥0∞)) M
        ∂Matrix.hermitianLebesgue k =
      ∫⁻ M in U, ENNReal.ofReal (M.1.det.re ^ (n - k)) ∂Matrix.hermitianLebesgue k := by
    have hind :
        (fun M : Matrix.HermitianSpace k ↦
          ENNReal.ofReal (M.1.det.re ^ (n - k)) * U.indicator (fun _ ↦ (1 : ℝ≥0∞)) M) =
        U.indicator (fun M ↦ ENNReal.ofReal (M.1.det.re ^ (n - k))) := by
      ext M
      by_cases hM : M ∈ U <;> simp [hM]
    rw [hind, lintegral_indicator hUmeas, Measure.restrict_restrict hUmeas,
      Set.inter_eq_left.mpr hUsub]
  rw [← hlhs, hgl, hrhs]

/-- Finiteness of Gram type volume under a uniform entry bound on `O`. -/
theorem volume_gramTypeSet_lt_top_of_entry_bound {n k : ℕ}
    {O : Set (Matrix (Fin k) (Fin k) ℂ)}
    (hbdd : ∃ R : ℝ, ∀ M ∈ O, ∀ i j : Fin k, ‖M i j‖ ≤ R) :
    MeasureTheory.volume (gramTypeSet n O) < ⊤ := by
  obtain ⟨R, hR⟩ := hbdd
  let S : ℝ := Real.sqrt (max R 0)
  let K : Set (Matrix (Fin n) (Fin k) ℂ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Metric.closedBall 0 S
  have hK : IsCompact K :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 S
  have hsub : gramTypeSet n O ⊆ K := by
    intro X hX r _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hdiag : ((Xᴴ * X) j j).re = ∑ i : Fin n, ‖X i j‖ ^ 2 := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, ← starRingEnd_apply,
        Complex.conj_mul', ← Complex.ofReal_pow]
    have hle1 : ‖X r j‖ ^ 2 ≤ ((Xᴴ * X) j j).re := by
      rw [hdiag]
      exact Finset.single_le_sum (f := fun i : Fin n ↦ ‖X i j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
    have hle2 : ((Xᴴ * X) j j).re ≤ ‖(Xᴴ * X) j j‖ := Complex.re_le_norm _
    have hle3 : ‖(Xᴴ * X) j j‖ ≤ max R 0 := le_trans (hR _ hX j j) (le_max_left R 0)
    have hsq : ‖X r j‖ ^ 2 ≤ S ^ 2 := by
      rw [Real.sq_sqrt (le_max_right R 0)]
      linarith
    nlinarith [norm_nonneg (X r j), Real.sqrt_nonneg (max R 0)]
  have hK_lt : MeasureTheory.volume K < ⊤ := by
    let e := Matrix.ofMeasurableEquiv (Fin n) (Fin k) ℂ
    have hvol : MeasureTheory.volume K =
        ∏ _ : Fin n, ∏ _ : Fin k, MeasureTheory.volume (Metric.closedBall (0 : ℂ) S) := by
      have hmp := Matrix.volume_preserving_ofMeasurableEquiv (Fin n) (Fin k) ℂ
      have h1 : MeasureTheory.volume (e ⁻¹' K) = MeasureTheory.volume K :=
        hmp.measure_preimage_emb e.measurableEmbedding K
      rw [← h1]
      change MeasureTheory.volume
          (Set.pi Set.univ fun _ : Fin n ↦ Set.pi Set.univ fun _ : Fin k ↦
            Metric.closedBall (0 : ℂ) S) = _
      simp only [MeasureTheory.volume_pi_pi]
    rw [hvol]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.prod_lt_top fun _ _ ↦
      (isCompact_closedBall (0 : ℂ) S).measure_lt_top
  exact lt_of_le_of_lt (measure_mono hsub) hK_lt

/-- Finiteness of Gram type volume when `O` has compact closure in `Matrix (Fin k) (Fin k) ℂ`. -/
theorem volume_gramTypeSet_lt_top_of_isCompact_closure {n k : ℕ}
    {O : Set (Matrix (Fin k) (Fin k) ℂ)} (hO : IsCompact (closure O)) :
    MeasureTheory.volume (gramTypeSet n O) < ⊤ :=
  volume_gramTypeSet_lt_top_of_entry_bound (exists_entry_bound_of_isCompact_closure hO)

/-- Strict positivity of Gram type volume for any neighbourhood `O` of a positive-semidefinite
matrix `Q` when `k ≤ n`. -/
theorem volume_gramTypeSet_pos_of_nhdsWithin {n k : ℕ} (hkn : k ≤ n)
    {Q : Matrix (Fin k) (Fin k) ℂ} (hQ : Q.PosSemidef)
    {O : Set (Matrix (Fin k) (Fin k) ℂ)}
    (hO : O ∈ nhdsWithin Q {M : Matrix (Fin k) (Fin k) ℂ | M.PosSemidef}) :
    0 < MeasureTheory.volume (gramTypeSet n O) := by
  obtain ⟨W, hWopen, hQW, hWO⟩ := mem_nhdsWithin.mp hO
  let U : Set (Matrix.HermitianSpace k) :=
    Matrix.hermitianPosDefSet k ∩ (Subtype.val ⁻¹' W)
  have hUopen : IsOpen U :=
    (Matrix.isOpen_hermitianPosDefSet k).inter (hWopen.preimage continuous_subtype_val)
  have hUsub : U ⊆ Matrix.hermitianPosDefSet k := Set.inter_subset_left
  obtain ⟨t, ht, htW⟩ := exists_pos_add_smul_one_mem hWopen hQW
  have hUne : U.Nonempty :=
    ⟨⟨Q + (t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ), (posDef_add_smul_one hQ ht).isHermitian⟩,
      (Matrix.mem_hermitianPosDefSet_iff _).mpr (posDef_add_smul_one hQ ht), htW⟩
  have hpre_sub :
      {T : Matrix (Fin n) (Fin k) ℂ |
        ⟨Tᴴ * T, Matrix.conjTranspose_mul_self_mem_hermitianSpace T⟩ ∈ U} ⊆
      gramTypeSet n O := by
    intro T hT
    have hpd : (Tᴴ * T).PosDef := (Matrix.mem_hermitianPosDefSet_iff _).mp hT.1
    exact hWO ⟨hT.2, hpd.posSemidef⟩
  refine lt_of_lt_of_le ?_ (measure_mono hpre_sub)
  rw [volume_gram_preimage_eq hkn hUopen.measurableSet hUsub]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Matrix.polarIntegralConst_pos k n)).ne'
    (pos_iff_ne_zero.mp ?_)
  have hf_meas : Measurable (fun M : Matrix.HermitianSpace k ↦
      ENNReal.ofReal (M.1.det.re ^ (n - k))) :=
    ENNReal.measurable_ofReal.comp
      ((Complex.continuous_re.comp continuous_subtype_val.matrix_det).measurable.pow_const _)
  rw [setLIntegral_pos_iff hf_meas]
  refine lt_of_lt_of_le (hermitianLebesgue_pos_of_isOpen_nonempty hUopen hUne) (measure_mono ?_)
  intro M hM
  refine ⟨?_, hM⟩
  have hpd : M.1.PosDef := (Matrix.mem_hermitianPosDefSet_iff M).mp hM.1
  have hdet_pos : 0 < M.1.det.re := (Complex.pos_iff.mp hpd.det_pos).1
  exact (ENNReal.ofReal_pos.mpr (pow_pos hdet_pos (n - k))).ne'

/-- **Gram Method of Types (Lower Bound, Eventually)**: for positive-definite `Q`, any
neighbourhood `O` of `Q` in the positive-semidefinite cone, and any `ε > 0`, eventually as
`n → ∞` we have `vol(T(n, O)) / c(k, n) ≥ exp((log det Q - ε) * n)`. -/
theorem gramMethodOfTypes_lower_eventually {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℂ}
    (hQ : Q.PosDef) {O : Set (Matrix (Fin k) (Fin k) ℂ)}
    (hO : O ∈ nhdsWithin Q {M : Matrix (Fin k) (Fin k) ℂ | M.PosSemidef})
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ENNReal.ofReal (Real.exp ((Real.log Q.det.re - ε) * n)) ≤
        MeasureTheory.volume (gramTypeSet n O) /
          ENNReal.ofReal (Matrix.polarIntegralConst k n) := by
  obtain ⟨W, hWopen, hQW, hWO⟩ := mem_nhdsWithin.mp hO
  let thr : ℝ := Real.exp (Real.log Q.det.re - ε / 2)
  let U : Set (Matrix.HermitianSpace k) :=
    Matrix.hermitianPosDefSet k ∩
      ((Subtype.val ⁻¹' W) ∩
        ({M : Matrix.HermitianSpace k | thr < M.1.det.re} ∩ (Subtype.val ⁻¹' entryBall Q 1)))
  have hUopen : IsOpen U :=
    (Matrix.isOpen_hermitianPosDefSet k).inter
      ((hWopen.preimage continuous_subtype_val).inter
        ((isOpen_lt continuous_const
          (Complex.continuous_re.comp continuous_subtype_val.matrix_det)).inter
          ((isOpen_entryBall Q 1).preimage continuous_subtype_val)))
  have hUsub : U ⊆ Matrix.hermitianPosDefSet k := Set.inter_subset_left
  have hQ_det_pos : 0 < Q.det.re := (Complex.pos_iff.mp hQ.det_pos).1
  have hthr_lt : thr < Q.det.re := by
    dsimp only [thr]
    calc Real.exp (Real.log Q.det.re - ε / 2)
        < Real.exp (Real.log Q.det.re) := Real.exp_lt_exp.mpr (by linarith)
      _ = Q.det.re := Real.exp_log hQ_det_pos
  have hUne : U.Nonempty :=
    ⟨⟨Q, hQ.isHermitian⟩, (Matrix.mem_hermitianPosDefSet_iff _).mpr hQ,
      hQW, hthr_lt, self_mem_entryBall Q zero_lt_one⟩
  have hU_pos : 0 < Matrix.hermitianLebesgue k U :=
    hermitianLebesgue_pos_of_isOpen_nonempty hUopen hUne
  have hU_lt_top : Matrix.hermitianLebesgue k U < ⊤ :=
    hermitianLebesgue_lt_top_of_entry_bound
      ⟨max 1 0 + ∑ p : Fin k × Fin k, ‖Q p.1 p.2‖, fun M hM ↦ entryBall_entry_le hM.2.2.2⟩
  let c : ℝ := (Matrix.hermitianLebesgue k U).toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hU_pos.ne' hU_lt_top.ne
  have hlogc : ∃ N : ℕ, k ≤ N ∧
      ∀ n : ℕ, N ≤ n →
        Real.exp ((Real.log Q.det.re - ε) * n) ≤
          c * Real.exp (((n - k : ℕ) : ℝ) * (Real.log Q.det.re - ε / 2)) := by
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
      (Filter.eventually_ge_atTop
        ((-(Real.log c - (k : ℝ) * (Real.log Q.det.re - ε / 2))) / (ε / 2))))
    refine ⟨max N₀ k, le_max_right N₀ k, fun n hn ↦ ?_⟩
    have hn_N₀ : (-(Real.log c - (k : ℝ) * (Real.log Q.det.re - ε / 2))) / (ε / 2) ≤ (n : ℝ) :=
      hN₀ n (le_trans (le_max_left N₀ k) hn)
    have hkn : k ≤ n := le_trans (le_max_right N₀ k) hn
    have hsub_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
    have hexp_le : (Real.log Q.det.re - ε) * (n : ℝ) ≤
        Real.log c + ((n - k : ℕ) : ℝ) * (Real.log Q.det.re - ε / 2) := by
      have hmul : -(Real.log c - (k : ℝ) * (Real.log Q.det.re - ε / 2)) ≤ (ε / 2) * (n : ℝ) := by
        have := (div_le_iff₀ (half_pos hε)).mp hn_N₀
        linarith
      rw [hsub_cast]
      linarith
    calc Real.exp ((Real.log Q.det.re - ε) * n)
        ≤ Real.exp (Real.log c + ((n - k : ℕ) : ℝ) * (Real.log Q.det.re - ε / 2)) :=
          Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (Real.log c) *
            Real.exp (((n - k : ℕ) : ℝ) * (Real.log Q.det.re - ε / 2)) := Real.exp_add _ _
      _ = c * Real.exp (((n - k : ℕ) : ℝ) * (Real.log Q.det.re - ε / 2)) := by
          rw [Real.exp_log hc_pos]
  obtain ⟨N, hkN, hN⟩ := hlogc
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hkn : k ≤ n := le_trans hkN hn
  have hpre_sub :
      {T : Matrix (Fin n) (Fin k) ℂ |
        ⟨Tᴴ * T, Matrix.conjTranspose_mul_self_mem_hermitianSpace T⟩ ∈ U} ⊆
      gramTypeSet n O := by
    intro T hT
    have hpd : (Tᴴ * T).PosDef := (Matrix.mem_hermitianPosDefSet_iff _).mp hT.1
    exact hWO ⟨hT.2.1, hpd.posSemidef⟩
  have hvol_ge :
      ENNReal.ofReal (Matrix.polarIntegralConst k n) *
        ENNReal.ofReal (c * Real.exp (((n - k : ℕ) : ℝ) * (Real.log Q.det.re - ε / 2))) ≤
      MeasureTheory.volume (gramTypeSet n O) := by
    calc ENNReal.ofReal (Matrix.polarIntegralConst k n) *
          ENNReal.ofReal (c * Real.exp (((n - k : ℕ) : ℝ) * (Real.log Q.det.re - ε / 2)))
        = ENNReal.ofReal (Matrix.polarIntegralConst k n) *
            (ENNReal.ofReal (Real.exp (((n - k : ℕ) : ℝ) * (Real.log Q.det.re - ε / 2))) *
              Matrix.hermitianLebesgue k U) := by
          rw [ENNReal.ofReal_mul hc_pos.le, mul_comm (ENNReal.ofReal c),
            ENNReal.ofReal_toReal hU_lt_top.ne]
      _ ≤ ENNReal.ofReal (Matrix.polarIntegralConst k n) *
            ∫⁻ M in U, ENNReal.ofReal (M.1.det.re ^ (n - k)) ∂Matrix.hermitianLebesgue k := by
          gcongr
          rw [← setLIntegral_const U (ENNReal.ofReal
            (Real.exp (((n - k : ℕ) : ℝ) * (Real.log Q.det.re - ε / 2))))]
          refine setLIntegral_mono' hUopen.measurableSet fun M hM ↦ ?_
          apply ENNReal.ofReal_le_ofReal
          have hpow : thr ^ (n - k) ≤ M.1.det.re ^ (n - k) :=
            pow_le_pow_left₀ (Real.exp_pos _).le hM.2.2.1.le (n - k)
          dsimp only [thr] at hpow
          rwa [← Real.exp_nat_mul] at hpow
      _ = volume {T : Matrix (Fin n) (Fin k) ℂ |
            ⟨Tᴴ * T, Matrix.conjTranspose_mul_self_mem_hermitianSpace T⟩ ∈ U} :=
          (volume_gram_preimage_eq hkn hUopen.measurableSet hUsub).symm
      _ ≤ MeasureTheory.volume (gramTypeSet n O) := measure_mono hpre_sub
  rw [ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr (Matrix.polarIntegralConst_pos k n)).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  calc ENNReal.ofReal (Real.exp ((Real.log Q.det.re - ε) * n)) *
        ENNReal.ofReal (Matrix.polarIntegralConst k n)
      = ENNReal.ofReal (Matrix.polarIntegralConst k n) *
          ENNReal.ofReal (Real.exp ((Real.log Q.det.re - ε) * n)) := mul_comm _ _
    _ ≤ ENNReal.ofReal (Matrix.polarIntegralConst k n) *
          ENNReal.ofReal (c * Real.exp (((n - k : ℕ) : ℝ) * (Real.log Q.det.re - ε / 2))) := by
        gcongr
        exact hN n hn
    _ ≤ MeasureTheory.volume (gramTypeSet n O) := hvol_ge

/-- **Gram Method of Types (Lower Bound, `o(n)` Exponent)**: for positive-definite `Q` and any
neighbourhood `O` of `Q` in the positive-semidefinite cone, there exists `f : ℕ → ℝ` with
`f =o[atTop] (fun n ↦ (n : ℝ))` such that `vol(T(n, O)) / c(k, n) ≥ exp(log det Q * n - f n)`
eventually as `n → ∞`. -/
theorem gramMethodOfTypes_lower_isLittleO {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℂ}
    (hQ : Q.PosDef) {O : Set (Matrix (Fin k) (Fin k) ℂ)}
    (hO : O ∈ nhdsWithin Q {M : Matrix (Fin k) (Fin k) ℂ | M.PosSemidef}) :
    ∃ f : ℕ → ℝ, f =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ENNReal.ofReal (Real.exp (Real.log Q.det.re * n - f n)) ≤
          MeasureTheory.volume (gramTypeSet n O) /
            ENNReal.ofReal (Matrix.polarIntegralConst k n) := by
  classical
  have hex : ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ENNReal.ofReal (Real.exp ((Real.log Q.det.re - 1 / ((m : ℝ) + 1)) * n)) ≤
        MeasureTheory.volume (gramTypeSet n O) /
          ENNReal.ofReal (Matrix.polarIntegralConst k n) := by
    intro m
    exact Filter.eventually_atTop.mp
      (gramMethodOfTypes_lower_eventually hQ hO (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
  choose N hN using hex
  let M : ℕ → ℕ := Nat.rec (N 0) (fun m prev ↦ max (prev + 1) (N (m + 1)))
  have hNM : ∀ m : ℕ, N m ≤ M m := by
    intro m; cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have hM_strict : StrictMono M :=
    strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self (M m)) (le_max_left _ _)
  let S : ℕ → Finset ℕ := fun n ↦ @Finset.filter ℕ (fun m ↦ M m ≤ n) (Classical.decPred _)
    (Finset.range (n + 1))
  let idx : ℕ → ℕ := fun n ↦ if h : (S n).Nonempty then (S n).max' h else 0
  have hidx_tendsto : Filter.Tendsto idx Filter.atTop Filter.atTop := by
    rw [tendsto_atTop_atTop]
    intro m
    refine ⟨M m, fun n hn ↦ ?_⟩
    have hm_mem : m ∈ S n := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (le_trans (hM_strict.id_le m) hn), hn⟩
    have hne : (S n).Nonempty := ⟨m, hm_mem⟩
    simp only [idx, dite_eq_left_of_eq_true (eq_true hne)]
    exact Finset.le_max' (S n) m hm_mem
  let c : ℕ → ℝ := fun n ↦ 1 / ((idx n : ℝ) + 1)
  have hc_tendsto : Filter.Tendsto c Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (idx n : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 1
        (tendsto_natCast_atTop_atTop.comp hidx_tendsto)
    simpa [c] using tendsto_const_nhds (x := (1 : ℝ)).div_atTop h1
  let f : ℕ → ℝ := fun n ↦ c n * (n : ℝ)
  refine ⟨f, ?_, Filter.eventually_atTop.mpr ⟨M 0, fun n hn ↦ ?_⟩⟩
  · have hc_o : c =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      Asymptotics.isLittleO_const_iff (one_ne_zero) |>.mpr hc_tendsto
    simpa [f] using hc_o.mul_isBigO (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)) Filter.atTop)
  · have h0_mem : 0 ∈ S n := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.zero_lt_succ n, hn⟩
    have hne : (S n).Nonempty := ⟨0, h0_mem⟩
    have hidx_mem : idx n ∈ S n := by
      simp only [idx, dite_eq_left_of_eq_true (eq_true hne)]
      exact Finset.max'_mem (S n) hne
    simp only [S, Finset.mem_filter] at hidx_mem
    have hM_le : M (idx n) ≤ n := hidx_mem.2
    have hN_le : N (idx n) ≤ n := le_trans (hNM (idx n)) hM_le
    have h_eq : Real.log Q.det.re * (n : ℝ) - f n =
        (Real.log Q.det.re - 1 / ((idx n : ℝ) + 1)) * (n : ℝ) := by
      dsimp only [f, c]; ring
    rw [h_eq]
    exact hN (idx n) n hN_le

private theorem ereal_coe_le_of_forall_sub_pos_le {x : ℝ} {y : EReal}
    (h : ∀ ε : ℝ, 0 < ε → ((x - ε : ℝ) : EReal) ≤ y) :
    (x : EReal) ≤ y := by
  cases y with
  | bot =>
    have h1 := h 1 zero_lt_one
    exact absurd h1 (not_le_of_gt (EReal.bot_lt_coe _))
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    have h1 := EReal.coe_le_coe_iff.mp (h ((x - r) / 2) (half_pos (sub_pos.mpr hlt)))
    linarith

/-- **Gram Method of Types (Lower Bound, `liminf`)**: for positive-definite `Q` and any
neighbourhood `O` of `Q` in the positive-semidefinite cone with compact closure,
`log det Q ≤ liminf_{n → ∞} (1 / n) log(vol(T(n, O)) / c(k, n))` in `EReal`. -/
theorem gramMethodOfTypes_lower_liminf {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℂ}
    (hQ : Q.PosDef) {O : Set (Matrix (Fin k) (Fin k) ℂ)}
    (hO : O ∈ nhdsWithin Q {M : Matrix (Fin k) (Fin k) ℂ | M.PosSemidef})
    (hObdd : IsCompact (closure O)) :
    (Real.log Q.det.re : EReal) ≤
      Filter.liminf
        (fun n : ℕ ↦
          ((Real.log ((MeasureTheory.volume (gramTypeSet n O)).toReal /
            Matrix.polarIntegralConst k n) / n : ℝ) : EReal))
        Filter.atTop := by
  refine ereal_coe_le_of_forall_sub_pos_le fun ε hε ↦ ?_
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [gramMethodOfTypes_lower_eventually hQ hO hε,
    Filter.eventually_ge_atTop (max k 1)] with n hn hnk
  have hkn : k ≤ n := le_trans (le_max_left k 1) hnk
  have hn1 : 1 ≤ n := le_trans (le_max_right k 1) hnk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hvol_pos : 0 < MeasureTheory.volume (gramTypeSet n O) :=
    volume_gramTypeSet_pos_of_nhdsWithin hkn hQ.posSemidef hO
  have hvol_lt_top : MeasureTheory.volume (gramTypeSet n O) < ⊤ :=
    volume_gramTypeSet_lt_top_of_isCompact_closure hObdd
  have hc_pos : 0 < Matrix.polarIntegralConst k n := Matrix.polarIntegralConst_pos k n
  rw [ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr hc_pos).ne') (Or.inl ENNReal.ofReal_ne_top)] at hn
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_toReal hvol_lt_top.ne,
    ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hn
  have hdiv : Real.exp ((Real.log Q.det.re - ε) * n) ≤
      (MeasureTheory.volume (gramTypeSet n O)).toReal / Matrix.polarIntegralConst k n := by
    rw [le_div_iff₀ hc_pos]
    exact hn
  have hlog : (Real.log Q.det.re - ε) * n ≤
      Real.log ((MeasureTheory.volume (gramTypeSet n O)).toReal /
        Matrix.polarIntegralConst k n) := by
    calc (Real.log Q.det.re - ε) * n
        = Real.log (Real.exp ((Real.log Q.det.re - ε) * n)) := (Real.log_exp _).symm
      _ ≤ Real.log ((MeasureTheory.volume (gramTypeSet n O)).toReal /
            Matrix.polarIntegralConst k n) := Real.log_le_log (Real.exp_pos _) hdiv
  rw [EReal.coe_le_coe_iff, le_div_iff₀ hn_pos]
  exact hlog

/-- **Gram Method of Types (Lower Bound in `logDetEntropy`)**: for any positive-semidefinite
matrix `Q` and any neighbourhood `O` of `Q` in the positive-semidefinite cone with compact closure,
`logDetEntropy Q.toEuclideanLin ≤ liminf_{n → ∞} (1 / n) log(vol(T(n, O)) / c(k, n))` in
`EReal`. -/
theorem gramMethodOfTypes_lower_liminf_logDetEntropy {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℂ}
    (hQ : Q.PosSemidef) {O : Set (Matrix (Fin k) (Fin k) ℂ)}
    (hO : O ∈ nhdsWithin Q {M : Matrix (Fin k) (Fin k) ℂ | M.PosSemidef})
    (hObdd : IsCompact (closure O)) :
    logDetEntropy Q.toEuclideanLin ≤
      Filter.liminf
        (fun n : ℕ ↦
          ((Real.log ((MeasureTheory.volume (gramTypeSet n O)).toReal /
            Matrix.polarIntegralConst k n) / n : ℝ) : EReal))
        Filter.atTop := by
  by_cases hQpd : Q.PosDef
  · rw [logDetEntropy_toEuclideanLin_of_posDef hQpd]
    exact gramMethodOfTypes_lower_liminf hQpd hO hObdd
  · rw [logDetEntropy_toEuclideanLin_of_posSemidef_not_posDef hQ hQpd]
    exact bot_le

/-- **Gram Method of Types (Upper Bound)**: for any positive-semidefinite matrix `Q` and any
real `a` with `logDetEntropy Q.toEuclideanLin < a`, there exists a neighbourhood `O` of `Q` in
the positive-semidefinite cone with compact closure such that `0 < vol(T(n, O)) < ∞` for all
`n ≥ k`, `vol(T(n, O)) / c(k, n) ≤ exp(a * n)` eventually as `n → ∞`, and
`limsup_{n → ∞} (1 / n) log(vol(T(n, O)) / c(k, n)) ≤ a` in `EReal`. -/
theorem gramMethodOfTypes_upper_eventually {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℂ}
    (hQ : Q.PosSemidef) {a : ℝ} (ha : logDetEntropy Q.toEuclideanLin < (a : EReal)) :
    ∃ O : Set (Matrix (Fin k) (Fin k) ℂ),
      O ∈ nhdsWithin Q {M : Matrix (Fin k) (Fin k) ℂ | M.PosSemidef} ∧
      IsCompact (closure O) ∧
      (∀ n : ℕ, k ≤ n →
        0 < MeasureTheory.volume (gramTypeSet n O) ∧
          MeasureTheory.volume (gramTypeSet n O) < ⊤) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        MeasureTheory.volume (gramTypeSet n O) /
          ENNReal.ofReal (Matrix.polarIntegralConst k n) ≤
        ENNReal.ofReal (Real.exp (a * n))) ∧
      Filter.limsup
        (fun n : ℕ ↦
          ((Real.log ((MeasureTheory.volume (gramTypeSet n O)).toReal /
            Matrix.polarIntegralConst k n) / n : ℝ) : EReal))
        Filter.atTop ≤ (a : EReal) := by
  have hb_ex : ∃ b : ℝ, b < a ∧ Q.det.re < Real.exp b := by
    by_cases hQpd : Q.PosDef
    · rw [logDetEntropy_toEuclideanLin_of_posDef hQpd, EReal.coe_lt_coe_iff] at ha
      refine ⟨(Real.log Q.det.re + a) / 2, by linarith, ?_⟩
      calc Q.det.re = Real.exp (Real.log Q.det.re) :=
            (Real.exp_log (Complex.pos_iff.mp hQpd.det_pos).1).symm
        _ < Real.exp ((Real.log Q.det.re + a) / 2) := Real.exp_lt_exp.mpr (by linarith)
    · refine ⟨a - 1, by linarith, ?_⟩
      have hdet0 : Q.det = 0 := by
        by_contra hne
        exact hQpd (hQ.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det Q).mpr (Ne.isUnit hne)))
      rw [hdet0, Complex.zero_re]
      exact Real.exp_pos (a - 1)
  obtain ⟨b, hba, hQ_det_lt⟩ := hb_ex
  let W : Set (Matrix (Fin k) (Fin k) ℂ) := {M | M.det.re < Real.exp b} ∩ entryBall Q 1
  have hWopen : IsOpen W :=
    (isOpen_lt (Complex.continuous_re.comp continuous_id.matrix_det) continuous_const).inter
      (isOpen_entryBall Q 1)
  have hQW : Q ∈ W := ⟨hQ_det_lt, self_mem_entryBall Q zero_lt_one⟩
  let O : Set (Matrix (Fin k) (Fin k) ℂ) :=
    {M : Matrix (Fin k) (Fin k) ℂ | M.PosSemidef} ∩ W
  have hO_nhds : O ∈ nhdsWithin Q {M : Matrix (Fin k) (Fin k) ℂ | M.PosSemidef} :=
    _root_.mem_nhdsWithin.mpr ⟨W, hWopen, hQW, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  let R : ℝ := max 1 0 + ∑ p : Fin k × Fin k, ‖Q p.1 p.2‖
  let K : Set (Matrix (Fin k) (Fin k) ℂ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Metric.closedBall 0 R
  have hK : IsCompact K :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R
  have hOK : O ⊆ K := by
    intro M hM i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entryBall_entry_le hM.2.2 i j
  have hO_compact : IsCompact (closure O) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal hOK hK.isClosed)
  have hvol_bounds : ∀ n : ℕ, k ≤ n →
      0 < MeasureTheory.volume (gramTypeSet n O) ∧
        MeasureTheory.volume (gramTypeSet n O) < ⊤ :=
    fun n hkn ↦ ⟨volume_gramTypeSet_pos_of_nhdsWithin hkn hQ hO_nhds,
      volume_gramTypeSet_lt_top_of_isCompact_closure hO_compact⟩
  let U : Set (Matrix.HermitianSpace k) :=
    Matrix.hermitianPosDefSet k ∩ (Subtype.val ⁻¹' W)
  have hUopen : IsOpen U :=
    (Matrix.isOpen_hermitianPosDefSet k).inter (hWopen.preimage continuous_subtype_val)
  have hUsub : U ⊆ Matrix.hermitianPosDefSet k := Set.inter_subset_left
  obtain ⟨t, ht, htW⟩ := exists_pos_add_smul_one_mem hWopen hQW
  have hUne : U.Nonempty :=
    ⟨⟨Q + (t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ), (posDef_add_smul_one hQ ht).isHermitian⟩,
      (Matrix.mem_hermitianPosDefSet_iff _).mpr (posDef_add_smul_one hQ ht), htW⟩
  have hU_pos : 0 < Matrix.hermitianLebesgue k U :=
    hermitianLebesgue_pos_of_isOpen_nonempty hUopen hUne
  have hU_lt_top : Matrix.hermitianLebesgue k U < ⊤ :=
    hermitianLebesgue_lt_top_of_entry_bound ⟨R, fun M hM ↦ entryBall_entry_le hM.2.2⟩
  let c : ℝ := (Matrix.hermitianLebesgue k U).toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hU_pos.ne' hU_lt_top.ne
  have hstep : ∀ n : ℕ, k ≤ n →
      MeasureTheory.volume (gramTypeSet n O) /
        ENNReal.ofReal (Matrix.polarIntegralConst k n) ≤
      ENNReal.ofReal (c * Real.exp (((n - k : ℕ) : ℝ) * b)) := by
    intro n hkn
    have hsub_gl :
        gramTypeSet n O ∩ Matrix.complexGLSet k n ⊆
          {T : Matrix (Fin n) (Fin k) ℂ |
            ⟨Tᴴ * T, Matrix.conjTranspose_mul_self_mem_hermitianSpace T⟩ ∈ U} := by
      intro T ⟨hTO, hTgl⟩
      exact ⟨(Matrix.mem_hermitianPosDefSet_iff _).mpr
        ((Matrix.mem_complexGLSet_iff_posDef T).mp hTgl), hTO.2⟩
    have hvol_le :
        MeasureTheory.volume (gramTypeSet n O) ≤
          ENNReal.ofReal (Matrix.polarIntegralConst k n) *
            ENNReal.ofReal (c * Real.exp (((n - k : ℕ) : ℝ) * b)) := by
      calc MeasureTheory.volume (gramTypeSet n O)
          = volume (gramTypeSet n O ∩ Matrix.complexGLSet k n) :=
            (measure_inter_complexGLSet hkn (gramTypeSet n O)).symm
        _ ≤ volume {T : Matrix (Fin n) (Fin k) ℂ |
              ⟨Tᴴ * T, Matrix.conjTranspose_mul_self_mem_hermitianSpace T⟩ ∈ U} :=
            measure_mono hsub_gl
        _ = ENNReal.ofReal (Matrix.polarIntegralConst k n) *
              ∫⁻ M in U, ENNReal.ofReal (M.1.det.re ^ (n - k)) ∂Matrix.hermitianLebesgue k :=
            volume_gram_preimage_eq hkn hUopen.measurableSet hUsub
        _ ≤ ENNReal.ofReal (Matrix.polarIntegralConst k n) *
              (ENNReal.ofReal (Real.exp (((n - k : ℕ) : ℝ) * b)) *
                Matrix.hermitianLebesgue k U) := by
            gcongr
            rw [← setLIntegral_const U (ENNReal.ofReal (Real.exp (((n - k : ℕ) : ℝ) * b)))]
            refine setLIntegral_mono' hUopen.measurableSet fun M hM ↦ ?_
            apply ENNReal.ofReal_le_ofReal
            have hpd : M.1.PosDef := (Matrix.mem_hermitianPosDefSet_iff M).mp hM.1
            have hdet_nn : 0 ≤ M.1.det.re := (Complex.pos_iff.mp hpd.det_pos).1.le
            have hpow : M.1.det.re ^ (n - k) ≤ (Real.exp b) ^ (n - k) :=
              pow_le_pow_left₀ hdet_nn hM.2.1.le (n - k)
            rwa [← Real.exp_nat_mul] at hpow
        _ = ENNReal.ofReal (Matrix.polarIntegralConst k n) *
              ENNReal.ofReal (c * Real.exp (((n - k : ℕ) : ℝ) * b)) := by
            rw [ENNReal.ofReal_mul hc_pos.le, mul_comm (ENNReal.ofReal c),
              ENNReal.ofReal_toReal hU_lt_top.ne]
    rw [ENNReal.div_le_iff'
      (ENNReal.ofReal_pos.mpr (Matrix.polarIntegralConst_pos k n)).ne'
      ENNReal.ofReal_ne_top]
    exact hvol_le
  have hthresh : ∃ N : ℕ, max k 1 ≤ N ∧
      ∀ n : ℕ, N ≤ n → Real.log c - (k : ℝ) * b ≤ (a - b) * (n : ℝ) := by
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
      (Filter.eventually_ge_atTop ((Real.log c - (k : ℝ) * b) / (a - b))))
    refine ⟨max N₀ (max k 1), le_max_right _ _, fun n hn ↦ ?_⟩
    have hn_N₀ := hN₀ n (le_trans (le_max_left _ _) hn)
    linarith [(div_le_iff₀ (sub_pos.mpr hba)).mp hn_N₀]
  obtain ⟨N, hkN, hN⟩ := hthresh
  have hev_exp : ∀ᶠ n : ℕ in Filter.atTop,
      MeasureTheory.volume (gramTypeSet n O) /
        ENNReal.ofReal (Matrix.polarIntegralConst k n) ≤
      ENNReal.ofReal (Real.exp (a * n)) := by
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hkn : k ≤ n := le_trans (le_trans (le_max_left k 1) hkN) hn
    have hsub_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
    have hexp_le : c * Real.exp (((n - k : ℕ) : ℝ) * b) ≤ Real.exp (a * n) := by
      have hlin : Real.log c + ((n - k : ℕ) : ℝ) * b ≤ a * (n : ℝ) := by
        rw [hsub_cast]; linarith [hN n hn]
      calc c * Real.exp (((n - k : ℕ) : ℝ) * b)
          = Real.exp (Real.log c) * Real.exp (((n - k : ℕ) : ℝ) * b) := by
            rw [Real.exp_log hc_pos]
        _ = Real.exp (Real.log c + ((n - k : ℕ) : ℝ) * b) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (a * n) := Real.exp_le_exp.mpr hlin
    exact le_trans (hstep n hkn) (ENNReal.ofReal_le_ofReal hexp_le)
  refine ⟨O, hO_nhds, hO_compact, hvol_bounds, hev_exp, ?_⟩
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_ge_atTop N, hev_exp] with n hn hdiv_le
  have hkn : k ≤ n := le_trans (le_trans (le_max_left k 1) hkN) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right k 1) hkN) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  obtain ⟨hvol_pos, hvol_lt_top⟩ := hvol_bounds n hkn
  have hc_const_pos : 0 < Matrix.polarIntegralConst k n := Matrix.polarIntegralConst_pos k n
  rw [← ENNReal.ofReal_toReal hvol_lt_top.ne,
    ENNReal.div_le_iff' (ENNReal.ofReal_pos.mpr hc_const_pos).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hc_const_pos.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc_const_pos.le (Real.exp_pos _).le)] at hdiv_le
  have hratio_le :
      (MeasureTheory.volume (gramTypeSet n O)).toReal / Matrix.polarIntegralConst k n ≤
        Real.exp (a * n) := by
    rw [div_le_iff₀ hc_const_pos, mul_comm]
    exact hdiv_le
  have hratio_pos :
      0 < (MeasureTheory.volume (gramTypeSet n O)).toReal / Matrix.polarIntegralConst k n :=
    div_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne) hc_const_pos
  have hlog_le :
      Real.log ((MeasureTheory.volume (gramTypeSet n O)).toReal /
        Matrix.polarIntegralConst k n) ≤ a * n := by
    calc Real.log ((MeasureTheory.volume (gramTypeSet n O)).toReal /
          Matrix.polarIntegralConst k n)
        ≤ Real.log (Real.exp (a * n)) := Real.log_le_log hratio_pos hratio_le
      _ = a * n := Real.log_exp (a * n)
  rw [EReal.coe_le_coe_iff, div_le_iff₀ hn_pos]
  exact hlog_le

end GramMethodOfTypes

end InformationTheory
