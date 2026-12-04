/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.Spacing
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Rényi Order-Statistic Representation, Dirichlet Block Spacings, and Simplex Majorization

This module develops three foundational results on order statistics, uniform-simplex prefix sums,
and integer-parameter Dirichlet distributions under standard Lean axioms:

1. **Rényi's joint exponential order-statistic and simplex prefix-sum representation.** For
   `n : ℕ` and positive rate `r > 0`, sorting `n` independent `expMeasure r` coordinates into
   decreasing order via `TauCeti.decSort` produces the exact same joint law on `Fin n → ℝ` as the
   upper-triangular harmonic tail-sum map
   `renyiExpVector z i = ∑ j : Fin n with i ≤ j, z j / (j + 1)`. Summing the top `k + 1`
   coordinates yields `renyiExpPrefixSum z k = ∑ i, min(1, (k + 1) / (i + 1)) * z i`, and
   normalizing by the coordinate total identifies the ordered prefix sums of the uniform measure
   `dirichletMeasure 1` on the standard simplex with normalized prefix sums of independent
   unit-rate exponentials.
2. **Integer-parameter Dirichlet block spacings from uniform order statistics.** Given positive
   integer weights `α : Fin n → ℕ` (`n ≥ 1`), partitioning the `∑ i, α i` elementary uniform
   spacings of `(∑ i, α i) - 1` independent `uniformMeasure 0 1` points into contiguous blocks of
   sizes `α i` telescopes interior order statistics to `dirichletBlockSpacings α u` and pushes
   the product uniform measure forward to `dirichletMeasure (fun i ↦ (α i : ℝ))`.
3. **Quantitative simplex-majorization rate hypothesis.** We formulate the parameterized
   quantitative rate statement `SimplexMajorizationRateHypothesis κ` bounding the probability that
   two independent uniform points on the `(n - 1)`-simplex (`n ≥ 2`) are comparable under
   `TauCeti.MajorizedBy` by `C * (Real.log n / n) ^ κ`, together with the `κ = 1 / 16`
   specialization `JainKwanMichelenHypothesis` encoding the unrefereed `arXiv`-only preprint
   `arXiv:2406.03335` of V. Jain, M. Kwan, and M. Michelen (unrefereed preprint, 2024), exponent
   monotonicity, unconditional validity for `κ ≤ 0`, sharpness of the threshold `2 ≤ n` at
   `n = 1`, and asymptotic vanishing of the comparability probability for `0 < κ`.

## Main declarations

* `ProbabilityTheory.renyiExpVector`, `ProbabilityTheory.renyiExpPrefixWeight`, and
  `ProbabilityTheory.renyiExpPrefixSum`: Rényi's harmonic tail-sum transformation and its prefix
  weights and sums, with `sum_Iic_renyiExpVector`, `sum_renyiExpVector`, and
  `renyiExpPrefixSum_last`.
* `ProbabilityTheory.map_decSort_pi_expMeasure` and
  `ProbabilityTheory.map_decSort_prefixSum_dirichletMeasure_one`: Rényi's joint distributional
  representation for decreasing exponential order statistics and uniform-simplex ordered prefix
  sums.
* `ProbabilityTheory.dirichletCutpoint`, `ProbabilityTheory.dirichletBlockSpacings`, and
  `ProbabilityTheory.map_dirichletBlockSpacings_pi_uniformMeasure`: telescoping order-statistic
  block spacings and their pushforward law `dirichletMeasure (fun i ↦ (α i : ℝ))`.
* `ProbabilityTheory.SimplexMajorizationRateHypothesis` and
  `ProbabilityTheory.JainKwanMichelenHypothesis`: quantitative simplex-majorization rate
  hypotheses, with `SimplexMajorizationRateHypothesis.mono`,
  `simplexMajorizationRateHypothesis_of_nonpos`, `not_majorizationRateBound_at_one`, and
  `tendsto_majorizationProb_zero_of_simplexMajorizationRateHypothesis`.
-/

public section

noncomputable section

open Finset Function MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Rényi exponential order-statistic and simplex prefix-sum representation -/

/-- The Rényi harmonic tail-sum transformation sending `z : Fin n → ℝ` to the vector with `i`-th
coordinate `∑ j : Fin n with i ≤ j, z j / ((j : ℕ) + 1 : ℝ)`. -/
def renyiExpVector {n : ℕ} (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n with i ≤ j, z j / ((j : ℕ) + 1 : ℝ)

theorem renyiExpVector_def {n : ℕ} (z : Fin n → ℝ) :
    renyiExpVector z = fun i ↦ ∑ j : Fin n with i ≤ j, z j / ((j : ℕ) + 1 : ℝ) := by
  rfl

@[simp]
theorem renyiExpVector_apply {n : ℕ} (z : Fin n → ℝ) (i : Fin n) :
    renyiExpVector z i = ∑ j : Fin n with i ≤ j, z j / ((j : ℕ) + 1 : ℝ) := by
  rfl

/-- `renyiExpVector` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_renyiExpVector {n : ℕ} : Measurable (renyiExpVector (n := n)) := by
  refine Measurable.of_eval fun i ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  exact (measurable_pi_apply j).div_const _

/-- Prefix weight `min(1, (k + 1) / (i + 1))` expressing the `(k + 1)`-term prefix sum of
`renyiExpVector z` as a linear combination of the coordinates `z i`. -/
def renyiExpPrefixWeight {n : ℕ} (k i : Fin n) : ℝ :=
  if i ≤ k then 1 else (((k : ℕ) + 1 : ℝ) / ((i : ℕ) + 1 : ℝ))

theorem renyiExpPrefixWeight_def {n : ℕ} (k : Fin n) :
    renyiExpPrefixWeight k =
      fun i ↦ if i ≤ k then 1 else (((k : ℕ) + 1 : ℝ) / ((i : ℕ) + 1 : ℝ)) := by
  rfl

@[simp]
theorem renyiExpPrefixWeight_apply {n : ℕ} (k i : Fin n) :
    renyiExpPrefixWeight k i =
      if i ≤ k then 1 else (((k : ℕ) + 1 : ℝ) / ((i : ℕ) + 1 : ℝ)) := by
  rfl

/-- Weighted prefix sum `∑ i : Fin n, renyiExpPrefixWeight k i * z i` equal to the sum of the
first `k + 1` coordinates of `renyiExpVector z`. -/
def renyiExpPrefixSum {n : ℕ} (z : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ i : Fin n, renyiExpPrefixWeight k i * z i

theorem renyiExpPrefixSum_def {n : ℕ} (z : Fin n → ℝ) :
    renyiExpPrefixSum z = fun k ↦ ∑ i : Fin n, renyiExpPrefixWeight k i * z i := by
  rfl

@[simp]
theorem renyiExpPrefixSum_apply {n : ℕ} (z : Fin n → ℝ) (k : Fin n) :
    renyiExpPrefixSum z k = ∑ i : Fin n, renyiExpPrefixWeight k i * z i := by
  rfl

/-- `renyiExpPrefixSum` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_renyiExpPrefixSum {n : ℕ} : Measurable (renyiExpPrefixSum (n := n)) := by
  refine Measurable.of_eval fun k ↦ Finset.measurable_sum _ fun i _ ↦ ?_
  exact (measurable_pi_apply i).const_mul _

/-- Summing the first `k + 1` coordinates (`Finset.Iic k`) of `renyiExpVector z` yields
`renyiExpPrefixSum z k`. -/
theorem sum_Iic_renyiExpVector {n : ℕ} (z : Fin n → ℝ) (k : Fin n) :
    (∑ i ∈ Finset.Iic k, renyiExpVector z i) = renyiExpPrefixSum z k := by
  simp only [renyiExpVector_apply, renyiExpPrefixSum_apply, renyiExpPrefixWeight_apply]
  calc
    ∑ i ∈ Finset.Iic k, ∑ j : Fin n with i ≤ j, z j / ((j : ℕ) + 1 : ℝ)
        = ∑ i ∈ Finset.Iic k, ∑ j : Fin n,
            if i ≤ j then z j / ((j : ℕ) + 1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_filter]
    _ = ∑ j : Fin n, ∑ i ∈ Finset.Iic k,
          if i ≤ j then z j / ((j : ℕ) + 1 : ℝ) else 0 := Finset.sum_comm
    _ = ∑ j : Fin n, (if j ≤ k then 1 else (((k : ℕ) + 1 : ℝ) / ((j : ℕ) + 1 : ℝ))) * z j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hj_pos : (((j : ℕ) + 1 : ℝ)) ≠ 0 := (Nat.cast_add_one_pos j).ne'
      by_cases hjk : j ≤ k
      · have hfilt : ({i ∈ Finset.Iic k | i ≤ j} : Finset (Fin n)) = Finset.Iic j := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_Iic]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hjk, h⟩⟩
        rw [hfilt, Fin.card_Iic, ite_eq_left_iff.mpr fun h ↦ (h hjk).elim]
        push_cast
        field_simp
      · have hfilt : ({i ∈ Finset.Iic k | i ≤ j} : Finset (Fin n)) = Finset.Iic k := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_Iic]
          have hkj : k ≤ j := le_of_not_ge hjk
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.trans hkj⟩⟩
        rw [hfilt, Fin.card_Iic, ite_eq_right_iff.mpr fun h ↦ (hjk h).elim]
        push_cast
        ring

/-- The Rényi transformation preserves the total coordinate sum for every `z : Fin n → ℝ`. -/
theorem sum_renyiExpVector {n : ℕ} (z : Fin n → ℝ) :
    ∑ i : Fin n, renyiExpVector z i = ∑ i : Fin n, z i := by
  cases n with
  | zero => simp
  | succ m =>
    have huniv : (Finset.univ : Finset (Fin (m + 1))) = Finset.Iic (Fin.last m) := by
      ext i
      simp [Fin.le_last]
    rw [huniv, sum_Iic_renyiExpVector, ← huniv, renyiExpPrefixSum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.le_last]

/-- At the final index `Fin.last m`, `renyiExpPrefixSum z (Fin.last m)` equals the full sum
`∑ i, z i`. -/
theorem renyiExpPrefixSum_last {m : ℕ} (z : Fin (m + 1) → ℝ) :
    renyiExpPrefixSum z (Fin.last m) = ∑ i, z i := by
  rw [← sum_Iic_renyiExpVector]
  have huniv : Finset.Iic (Fin.last m) = Finset.univ := by
    ext i
    simp [Fin.le_last]
  rw [huniv, sum_renyiExpVector]

/-! #### Internal linear-algebraic and density helpers for Rényi's representation -/

private def renyiExpLinearMap (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi fun i ↦ ∑ j : Fin n with i ≤ j,
    (((j : ℕ) + 1 : ℝ)⁻¹) • LinearMap.proj j

private lemma renyiExpLinearMap_apply {n : ℕ} (z : Fin n → ℝ) :
    renyiExpLinearMap n z = renyiExpVector z := by
  ext i
  simp [renyiExpLinearMap, div_eq_inv_mul]

private lemma prod_harmonic_inv (n : ℕ) :
    (∏ i : Fin n, (((i : ℕ) + 1 : ℝ)⁻¹)) = (n.factorial : ℝ)⁻¹ := by
  rw [Finset.prod_inv_distrib]
  congr 1
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ]
    push_cast
    ring

private lemma det_renyiExpLinearMap (n : ℕ) :
    LinearMap.det (renyiExpLinearMap n) = (n.factorial : ℝ)⁻¹ := by
  classical
  have hmat : LinearMap.toMatrix' (renyiExpLinearMap n) =
      Matrix.of (fun i j : Fin n ↦ if i ≤ j then (((j : ℕ) + 1 : ℝ)⁻¹) else 0) := by
    ext i j
    simp only [LinearMap.toMatrix'_apply, renyiExpLinearMap, LinearMap.pi_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, Pi.single_apply,
      smul_eq_mul, Matrix.of_apply]
    by_cases hij : i ≤ j
    · rw [Finset.sum_eq_single j]
      · simp [hij]
      · intro k _ hkj
        rw [ite_eq_right_iff.mpr fun hjk ↦ (hkj hjk).elim, mul_zero]
      · intro hj_mem
        exact (hj_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)).elim
    · rw [Finset.sum_eq_zero]
      · simp [hij]
      · intro k hk
        have hkj : k ≠ j := by
          rintro rfl
          exact hij (Finset.mem_filter.mp hk).2
        rw [ite_eq_right_iff.mpr fun h ↦ (hkj h).elim, mul_zero]
  rw [← LinearMap.det_toMatrix', hmat]
  have htri : (Matrix.of fun i j : Fin n ↦
      if i ≤ j then (((j : ℕ) + 1 : ℝ)⁻¹) else 0).IsUpperTriangular := by
    intro i j hij
    exact ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt hij hle).elim
  rw [Matrix.det_of_isUpperTriangular htri]
  simp only [Matrix.of_apply, le_rfl, ↓reduceIte]
  exact prod_harmonic_inv n

private def renyiExpLinearEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.equivOfIsUnitDet (f := renyiExpLinearMap n) (by
    rw [det_renyiExpLinearMap]
    exact isUnit_iff_ne_zero.mpr
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))))

private lemma coe_renyiExpLinearEquiv_eq_linearMap (n : ℕ) :
    (renyiExpLinearEquiv n : (Fin n → ℝ) → (Fin n → ℝ)) = renyiExpLinearMap n :=
  congrArg DFunLike.coe (LinearMap.coe_equivOfIsUnitDet _)

private lemma coe_renyiExpLinearEquiv (n : ℕ) :
    (renyiExpLinearEquiv n : (Fin n → ℝ) → (Fin n → ℝ)) = renyiExpVector := by
  rw [coe_renyiExpLinearEquiv_eq_linearMap]
  ext z i
  rw [renyiExpLinearMap_apply]

private def renyiExpInv {n : ℕ} (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((i : ℕ) + 1 : ℝ) * (y i - if h : (i : ℕ) + 1 < n then y ⟨(i : ℕ) + 1, h⟩ else 0)

private lemma renyiExpInv_renyiExpVector {n : ℕ} (z : Fin n → ℝ) :
    renyiExpInv (renyiExpVector z) = z := by
  ext i
  have hi_ne : (((i : ℕ) + 1 : ℝ)) ≠ 0 := (Nat.cast_add_one_pos i).ne'
  simp only [renyiExpInv, renyiExpVector_apply]
  split_ifs with h
  · let i' : Fin n := ⟨(i : ℕ) + 1, h⟩
    have hsplit : ({j : Fin n | i ≤ j} : Finset (Fin n)) =
        insert i ({j : Fin n | i' ≤ j} : Finset (Fin n)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff, i']
      omega
    have hnotmem : i ∉ ({j : Fin n | i' ≤ j} : Finset (Fin n)) := by
      simp [Fin.le_def, i']
    rw [hsplit, Finset.sum_insert hnotmem, add_sub_cancel_right, mul_div_cancel₀ _ hi_ne]
  · have hsingle : ({j : Fin n | i ≤ j} : Finset (Fin n)) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def, Fin.ext_iff]
      have hj := j.isLt
      omega
    rw [hsingle, Finset.sum_singleton, sub_zero, mul_div_cancel₀ _ hi_ne]

private lemma renyiExpLinearEquiv_symm_apply {n : ℕ} (y : Fin n → ℝ) :
    (renyiExpLinearEquiv n).symm y = renyiExpInv y := by
  obtain ⟨z, rfl⟩ := (renyiExpLinearEquiv n).surjective y
  rw [LinearEquiv.symm_apply_apply]
  have hcoe : (renyiExpLinearEquiv n) z = renyiExpVector z :=
    congrFun (coe_renyiExpLinearEquiv n) z
  rw [hcoe, renyiExpInv_renyiExpVector]

private lemma forall_pos_renyiExpInv_iff {n : ℕ} (y : Fin n → ℝ) :
    (∀ i : Fin n, 0 < renyiExpInv y i) ↔ StrictAnti y ∧ ∀ i : Fin n, 0 < y i := by
  constructor
  · intro hy
    have hstep : ∀ (a : ℕ) (ha : a + 1 < n),
        y ⟨a + 1, ha⟩ < y ⟨a, Nat.lt_of_succ_lt ha⟩ := by
      intro a ha
      have hpos := hy ⟨a, Nat.lt_of_succ_lt ha⟩
      simp only [renyiExpInv, ha, ↓reduceDIte] at hpos
      have hc : (0 : ℝ) < (a : ℝ) + 1 := Nat.cast_add_one_pos a
      have hsub : 0 < y ⟨a, Nat.lt_of_succ_lt ha⟩ - y ⟨a + 1, ha⟩ :=
        pos_of_mul_pos_right hpos hc.le
      linarith
    have hanti : StrictAnti y := by
      cases n with
      | zero => exact fun i ↦ Fin.elim0 i
      | succ m =>
        rw [Fin.strictAnti_iff_succ_lt]
        intro i
        exact hstep i.val (Nat.succ_lt_succ i.isLt)
    refine ⟨hanti, fun i ↦ ?_⟩
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      have hlast_pos : 0 < y (Fin.last m) := by
        have hpos := hy (Fin.last m)
        have hnot : ¬ ((Fin.last m : ℕ) + 1 < m + 1) := by simp
        simp only [renyiExpInv, hnot, ↓reduceDIte, sub_zero] at hpos
        exact pos_of_mul_pos_right hpos (Nat.cast_add_one_pos (Fin.last m : ℕ)).le
      exact lt_of_lt_of_le hlast_pos (hanti.antitone (Fin.le_last i))
  · rintro ⟨hanti, hy_pos⟩ i
    have hc : (0 : ℝ) < (i : ℕ) + 1 := Nat.cast_add_one_pos i
    simp only [renyiExpInv]
    split_ifs with h
    · have hlt : i < ⟨(i : ℕ) + 1, h⟩ := by
        rw [Fin.lt_def]
        exact Nat.lt_succ_self i
      exact mul_pos hc (sub_pos.mpr (hanti hlt))
    · rw [sub_zero]
      exact mul_pos hc (hy_pos i)

private lemma pi_expMeasure_eq_withDensity (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin n ↦ expMeasure r) =
      volume.withDensity
        ({x : Fin n → ℝ | ∀ i, 0 < x i}.indicator fun x ↦
          ENNReal.ofReal (r ^ n * Real.exp (-r * ∑ i, x i))) := by
  let f : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator (exponentialPDF r)
  have hf_meas : Measurable f :=
    ((measurable_exponentialPDFReal r).ennreal_ofReal).indicator measurableSet_Ioi
  have hexp_f : expMeasure r = volume.withDensity f := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi,
      withDensity_indicator measurableSet_Ioi]
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let _ : SigmaFinite (volume.withDensity f) := by
    rw [← hexp_f]
    infer_instance
  have hpi : (Measure.pi fun _ : Fin n ↦ expMeasure r) =
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).withDensity
        (fun x ↦ ∏ i : Fin n, f (x i)) := by
    simp_rw [hexp_f]
    exact TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ)) (fun _ ↦ hf_meas)
  rw [hpi]
  change (volume : Measure (Fin n → ℝ)).withDensity (fun x ↦ ∏ i : Fin n, f (x i)) = _
  congr 1
  ext x
  by_cases hx : ∀ i : Fin n, 0 < x i
  · rw [Set.indicator_of_mem hx]
    have hprod : (∏ i : Fin n, f (x i)) =
        ∏ i : Fin n, ENNReal.ofReal (r * Real.exp (-(r * x i))) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hxi : x i ∈ Ioi (0 : ℝ) := hx i
      simp only [f, Set.indicator_of_mem hxi, exponentialPDF_of_nonneg (hx i).le]
    rw [hprod, ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ mul_nonneg hr.le (Real.exp_nonneg _))]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    congr 2
    simp_rw [← neg_mul, ← Finset.mul_sum]
  · rw [Set.indicator_of_notMem hx]
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    have hnot : x i ∉ Ioi (0 : ℝ) := not_lt.mpr hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hnot _)

private lemma strictAnti_iff_strictMono_comp_rev {n : ℕ} (y : Fin n → ℝ) :
    StrictAnti y ↔ StrictMono (y ∘ Fin.rev) := by
  refine ⟨fun hy ↦ hy.comp Fin.rev_strictAnti, fun hx ↦ ?_⟩
  have hcomp : StrictAnti ((y ∘ Fin.rev) ∘ Fin.rev) := hx.comp_strictAnti Fin.rev_strictAnti
  have hid : (y ∘ Fin.rev) ∘ Fin.rev = y := by
    ext i
    simp
  rwa [hid] at hcomp

private lemma measurableSet_setOf_strictAnti (n : ℕ) :
    MeasurableSet {y : Fin n → ℝ | StrictAnti y} := by
  have heq : {y : Fin n → ℝ | StrictAnti y} =
      (fun y : Fin n → ℝ ↦ y ∘ Fin.rev) ⁻¹' {x : Fin n → ℝ | StrictMono x} := by
    ext y
    exact strictAnti_iff_strictMono_comp_rev y
  rw [heq]
  exact TauCeti.measurableSet_setOf_strictMono.preimage
    (Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.rev i))

private lemma measurable_decSort (n : ℕ) :
    Measurable (TauCeti.decSort : (Fin n → ℝ) → (Fin n → ℝ)) := by
  have hinc : (TauCeti.incSort : (Fin n → ℝ) → (Fin n → ℝ)) =
      fun x i ↦ TauCeti.orderStatistic i x := by
    ext x i
    rw [TauCeti.incSort_def, Function.comp_apply, TauCeti.orderStatistic_def]
  have hdec : (TauCeti.decSort : (Fin n → ℝ) → (Fin n → ℝ)) =
      (fun y : Fin n → ℝ ↦ y ∘ Fin.rev) ∘ TauCeti.incSort := by
    ext x i
    simp [TauCeti.decSort_def]
  rw [hdec, hinc]
  exact (Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.rev i)).comp
    (Measurable.of_eval fun i ↦ TauCeti.measurable_orderStatistic i)

private lemma map_decSort_pi_eq_smul_restrict (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin n ↦ expMeasure r).map TauCeti.decSort =
      n.factorial •
        (Measure.pi fun _ : Fin n ↦ expMeasure r).restrict {y | StrictAnti y} := by
  let ρ := Measure.pi fun _ : Fin n ↦ expMeasure r
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let revMap : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ y ∘ Fin.rev
  have hrev_meas : Measurable revMap :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.rev i)
  have hinc_meas : Measurable (fun x : Fin n → ℝ ↦ fun i ↦ TauCeti.orderStatistic i x) :=
    Measurable.of_eval fun i ↦ TauCeti.measurable_orderStatistic i
  have hdec_comp : (TauCeti.decSort : (Fin n → ℝ) → (Fin n → ℝ)) =
      revMap ∘ (fun x i ↦ TauCeti.orderStatistic i x) := by
    ext x i
    simp [revMap, TauCeti.decSort_def, TauCeti.incSort_def, TauCeti.orderStatistic_def]
  rw [hdec_comp, ← Measure.map_map hrev_meas hinc_meas,
    TauCeti.Probability.map_orderStatistics_pi, Measure.map_smul _ hrev_meas.aemeasurable]
  congr 1
  have hpre : revMap ⁻¹' {y : Fin n → ℝ | StrictAnti y} = {x : Fin n → ℝ | StrictMono x} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, revMap, strictAnti_iff_strictMono_comp_rev]
    have hid : (x ∘ Fin.rev) ∘ Fin.rev = x := by
      ext i
      simp
    rw [hid]
  have hmp : MeasurePreserving revMap ρ ρ := by
    convert measurePreserving_piCongrLeft (fun _ : Fin n ↦ expMeasure r) Fin.revPerm.symm using 1
    ext x i
    dsimp [revMap]
    conv_rhs =>
      rw [MeasurableEquiv.coe_piCongrLeft, ← Fin.rev_rev i, ← Fin.revPerm_apply,
        Equiv.piCongrLeft_apply_apply]
  rw [← hpre, ← Measure.restrict_map hrev_meas (measurableSet_setOf_strictAnti n), hmp.map_eq]

/-- **Rényi's joint order-statistic representation.** For any `n : ℕ` and positive rate `0 < r`,
sorting `n` independent `expMeasure r` coordinates into decreasing order via `TauCeti.decSort`
produces the exact same joint distribution on `Fin n → ℝ` as the harmonic tail-sum map
`renyiExpVector`. -/
theorem map_decSort_pi_expMeasure (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin n ↦ expMeasure r).map TauCeti.decSort =
      (Measure.pi fun _ : Fin n ↦ expMeasure r).map renyiExpVector := by
  let g : (Fin n → ℝ) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (r ^ n * Real.exp (-r * ∑ i, x i))
  let Ppos : Set (Fin n → ℝ) := {x | ∀ i, 0 < x i}
  let Apos : Set (Fin n → ℝ) := {y | StrictAnti y ∧ ∀ i, 0 < y i}
  have hPpos_meas : MeasurableSet Ppos := by
    have heq : Ppos = Set.univ.pi fun _ : Fin n ↦ Ioi (0 : ℝ) := by ext x; simp [Ppos]
    rw [heq]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  have hanti_meas : MeasurableSet {y : Fin n → ℝ | StrictAnti y} :=
    measurableSet_setOf_strictAnti n
  have hApos_meas : MeasurableSet Apos := hanti_meas.inter hPpos_meas
  have hlhs : (Measure.pi fun _ : Fin n ↦ expMeasure r).map TauCeti.decSort =
      (n.factorial : ℝ≥0∞) • volume.withDensity (Apos.indicator g) := by
    rw [map_decSort_pi_eq_smul_restrict n hr, pi_expMeasure_eq_withDensity n hr,
      Nat.cast_smul_eq_nsmul]
    congr 1
    ext s hs
    rw [Measure.restrict_apply hs, withDensity_apply _ (hs.inter hanti_meas),
      withDensity_apply _ hs, ← lintegral_indicator (hs.inter hanti_meas),
      ← lintegral_indicator hs]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ s
    · by_cases ha : StrictAnti y
      · have hys : y ∈ s ∩ {y | StrictAnti y} := ⟨hy, ha⟩
        rw [Set.indicator_of_mem hys, Set.indicator_of_mem hy]
        by_cases hp : y ∈ Ppos
        · have hA : y ∈ Apos := ⟨ha, hp⟩
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hA]
        · have hA : y ∉ Apos := fun h ↦ hp h.2
          rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hA]
      · have hys : y ∉ s ∩ {y | StrictAnti y} := fun h ↦ ha h.2
        have hA : y ∉ Apos := fun h ↦ ha h.1
        rw [Set.indicator_of_notMem hys, Set.indicator_of_mem hy, Set.indicator_of_notMem hA]
    · have hys : y ∉ s ∩ {y | StrictAnti y} := fun h ↦ hy h.1
      rw [Set.indicator_of_notMem hys, Set.indicator_of_notMem hy]
  have hrhs : (Measure.pi fun _ : Fin n ↦ expMeasure r).map renyiExpVector =
      (n.factorial : ℝ≥0∞) • volume.withDensity (Apos.indicator g) := by
    rw [pi_expMeasure_eq_withDensity n hr, ← coe_renyiExpLinearEquiv n]
    let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
      (renyiExpLinearEquiv n).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    have he_coe : (e : (Fin n → ℝ) → (Fin n → ℝ)) = renyiExpLinearEquiv n := rfl
    have he_symm : (e.symm : (Fin n → ℝ) → (Fin n → ℝ)) = (renyiExpLinearEquiv n).symm := rfl
    have hdet_ne : LinearMap.det (renyiExpLinearMap n) ≠ 0 := by
      rw [det_renyiExpLinearMap]
      exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    have hvol_map : (volume : Measure (Fin n → ℝ)).map e =
        (n.factorial : ℝ≥0∞) • volume := by
      have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi
        (f := renyiExpLinearMap n) hdet_ne
      rw [det_renyiExpLinearMap, inv_inv, abs_of_nonneg (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast] at hmap
      rwa [he_coe, coe_renyiExpLinearEquiv_eq_linearMap]
    rw [← he_coe]
    ext s hs
    rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
      smul_apply, smul_eq_mul, withDensity_apply _ hs]
    have hcomp : ∀ z : Fin n → ℝ,
        (e ⁻¹' s).indicator (Ppos.indicator g) z =
          (s.indicator (Apos.indicator g)) (e z) := by
      intro z
      by_cases hz : e z ∈ s
      · have hpre_z : z ∈ e ⁻¹' s := hz
        rw [Set.indicator_of_mem hpre_z, Set.indicator_of_mem hz]
        have hmem_iff : z ∈ Ppos ↔ e z ∈ Apos := by
          have hz_eq : z = renyiExpInv (e z) := by
            have hsymm := e.symm_apply_apply z
            rw [he_symm, renyiExpLinearEquiv_symm_apply] at hsymm
            exact hsymm.symm
          change (∀ i, 0 < z i) ↔ StrictAnti (e z) ∧ ∀ i, 0 < (e z) i
          conv_lhs => rw [hz_eq]
          exact forall_pos_renyiExpInv_iff (e z)
        have hsum_eq : g z = g (e z) := by
          simp only [g, he_coe, coe_renyiExpLinearEquiv, sum_renyiExpVector]
        by_cases hP : z ∈ Ppos
        · rw [Set.indicator_of_mem hP, Set.indicator_of_mem (hmem_iff.mp hP), hsum_eq]
        · rw [Set.indicator_of_notMem hP,
            Set.indicator_of_notMem (fun hA ↦ hP (hmem_iff.mpr hA))]
      · have hpre_z : z ∉ e ⁻¹' s := hz
        rw [Set.indicator_of_notMem hpre_z, Set.indicator_of_notMem hz]
    have hphi_meas : Measurable (s.indicator (Apos.indicator g)) := by
      have hg_meas : Measurable g := by
        refine Measurable.ennreal_ofReal ?_
        fun_prop
      exact (hg_meas.indicator hApos_meas).indicator hs
    calc
      ∫⁻ z in e ⁻¹' s, Ppos.indicator g z ∂volume
          = ∫⁻ z, (e ⁻¹' s).indicator (Ppos.indicator g) z ∂volume :=
            (lintegral_indicator (e.measurable hs) _).symm
      _ = ∫⁻ z, (s.indicator (Apos.indicator g)) (e z) ∂volume := lintegral_congr hcomp
      _ = ∫⁻ y, s.indicator (Apos.indicator g) y ∂(volume.map e) :=
        (lintegral_map hphi_meas e.measurable).symm
      _ = (n.factorial : ℝ≥0∞) * ∫⁻ y in s, Apos.indicator g y ∂volume := by
        rw [hvol_map, lintegral_smul_measure, smul_eq_mul, lintegral_indicator hs]
  rw [hlhs, hrhs]

private lemma expMeasure_one_eq_gammaMeasure :
    expMeasure 1 = gammaMeasure 1 1 := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi,
    TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [exponentialPDF_of_nonneg hx.le, gammaPDF_of_nonneg hx.le]
  simp

/-- **Rényi representation for uniform-simplex ordered prefix sums.** For `n ≥ 1`, pushing the
uniform simplex measure `dirichletMeasure (fun _ : Fin n ↦ 1)` forward along the ordered prefix
sums `x ↦ fun k ↦ ∑ i ∈ Finset.Iic k, decSort x i` produces the exact same distribution on
`Fin n → ℝ` as normalizing `renyiExpPrefixSum z` by `∑ i, z i` under independent `expMeasure 1`
coordinates. -/
theorem map_decSort_prefixSum_dirichletMeasure_one (n : ℕ) [NeZero n] :
    (TauCeti.Probability.dirichletMeasure (fun _ : Fin n ↦ (1 : ℝ))).map
        (fun x (k : Fin n) ↦
          ∑ i ∈ Finset.Iic k, TauCeti.decSort (EuclideanSpace.equiv (Fin n) ℝ x) i) =
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).map
        (fun z (k : Fin n) ↦ renyiExpPrefixSum z k / ∑ i : Fin n, z i) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hdir : TauCeti.Probability.dirichletMeasure (fun _ : Fin n ↦ (1 : ℝ)) =
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).map TauCeti.Probability.dirichletNormalize := by
    rw [TauCeti.Probability.dirichletMeasure_of_pos (fun _ : Fin n ↦ zero_lt_one)]
    simp_rw [← expMeasure_one_eq_gammaMeasure]
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun y k ↦ (∑ i ∈ Finset.Iic k, y i) / ∑ m : Fin n, y m
  have hΦ_meas : Measurable Φ := by
    refine Measurable.of_eval fun k ↦ ?_
    exact (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).div
      (Finset.measurable_sum _ fun m _ ↦ measurable_pi_apply m)
  have hpsi_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ fun k : Fin n ↦
      ∑ i ∈ Finset.Iic k, TauCeti.decSort (EuclideanSpace.equiv (Fin n) ℝ x) i) := by
    refine Measurable.of_eval fun k ↦ Finset.measurable_sum _ fun i _ ↦ ?_
    exact ((measurable_pi_apply i).comp (measurable_decSort n)).comp
      (EuclideanSpace.equiv (Fin n) ℝ).continuous.measurable
  rw [hdir, Measure.map_map hpsi_meas TauCeti.Probability.measurable_dirichletNormalize]
  have hae_pos : ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ expMeasure 1), ∀ i : Fin n, 0 < z i := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) i).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_expMeasure 1)
  have hae_eq : ((fun x : EuclideanSpace ℝ (Fin n) ↦ fun k : Fin n ↦
        ∑ i ∈ Finset.Iic k, TauCeti.decSort (EuclideanSpace.equiv (Fin n) ℝ x) i) ∘
        TauCeti.Probability.dirichletNormalize) =ᵐ[Measure.pi fun _ : Fin n ↦ expMeasure 1]
      (Φ ∘ TauCeti.decSort) := by
    filter_upwards [hae_pos] with z hz
    ext k
    simp only [Function.comp_apply, Φ]
    have hsum_pos : 0 < ∑ m : Fin n, z m :=
      Finset.sum_pos (fun m _ ↦ hz m) Finset.univ_nonempty
    have hnorm : EuclideanSpace.equiv (Fin n) ℝ (TauCeti.Probability.dirichletNormalize z) =
        fun j ↦ (∑ m : Fin n, z m)⁻¹ * z j := by
      ext j
      change TauCeti.Probability.dirichletNormalize z j = _
      rw [TauCeti.Probability.dirichletNormalize_apply, div_eq_inv_mul]
    rw [hnorm, TauCeti.decSort_const_mul (inv_nonneg.mpr hsum_pos.le), ← Finset.mul_sum,
      TauCeti.sum_decSort, div_eq_inv_mul]
  rw [Measure.map_congr hae_eq, ← Measure.map_map hΦ_meas (measurable_decSort n),
    map_decSort_pi_expMeasure n one_pos, Measure.map_map hΦ_meas measurable_renyiExpVector]
  congr 1
  ext z k
  rw [Function.comp_apply]
  dsimp only [Φ]
  rw [sum_Iic_renyiExpVector, sum_renyiExpVector]

/-! ### 2. Integer-parameter Dirichlet block spacings from uniform order statistics -/

/-- Cumulative order-statistic cutpoint in `[0, 1]` associated to an integer weight vector
`α : Fin n → ℕ`, sample `u : Fin ((∑ i, α i) - 1) → ℝ`, and cumulative rank `r : ℕ`: equal to `0`
at `r = 0`, the `(r - 1)`-th order statistic of `u` when `0 < r` and `r - 1 < (∑ i, α i) - 1`,
and `1` otherwise. -/
def dirichletCutpoint {n : ℕ} (α : Fin n → ℕ) (u : Fin ((∑ i, α i) - 1) → ℝ) (r : ℕ) : ℝ :=
  if r = 0 then 0
  else if hrm : r - 1 < (∑ i, α i) - 1 then TauCeti.orderStatistic ⟨r - 1, hrm⟩ u
  else 1

theorem dirichletCutpoint_def {n : ℕ} (α : Fin n → ℕ) (u : Fin ((∑ i, α i) - 1) → ℝ) (r : ℕ) :
    dirichletCutpoint α u r =
      if r = 0 then 0
      else if hrm : r - 1 < (∑ i, α i) - 1 then TauCeti.orderStatistic ⟨r - 1, hrm⟩ u
      else 1 := by
  rfl

@[simp]
theorem dirichletCutpoint_zero {n : ℕ} (α : Fin n → ℕ) (u : Fin ((∑ i, α i) - 1) → ℝ) :
    dirichletCutpoint α u 0 = 0 := by
  simp [dirichletCutpoint]

/-- At positive cumulative rank `0 < r` with `r - 1 < (∑ i, α i) - 1`, `dirichletCutpoint α u r`
evaluates to `TauCeti.orderStatistic ⟨r - 1, hrm⟩ u`. -/
theorem dirichletCutpoint_of_lt {n : ℕ} (α : Fin n → ℕ) (u : Fin ((∑ i, α i) - 1) → ℝ)
    {r : ℕ} (hr0 : r ≠ 0) (hrm : r - 1 < (∑ i, α i) - 1) :
    dirichletCutpoint α u r = TauCeti.orderStatistic ⟨r - 1, hrm⟩ u := by
  simp [dirichletCutpoint, hr0, hrm]

/-- At positive cumulative rank `0 < r` with `(∑ i, α i) - 1 ≤ r - 1`, `dirichletCutpoint α u r`
evaluates to the right endpoint `1`. -/
theorem dirichletCutpoint_of_ge {n : ℕ} (α : Fin n → ℕ) (u : Fin ((∑ i, α i) - 1) → ℝ)
    {r : ℕ} (hr0 : r ≠ 0) (hrm : (∑ i, α i) - 1 ≤ r - 1) :
    dirichletCutpoint α u r = 1 := by
  have hnot : ¬ (r - 1 < (∑ i, α i) - 1) := not_lt.mpr hrm
  simp [dirichletCutpoint, hr0, hnot]

/-- Block-spacing vector on `Fin n` attached to integer weights `α : Fin n → ℕ` and sample
`u : Fin ((∑ i, α i) - 1) → ℝ`, defined at coordinate `i` as the increment of
`dirichletCutpoint α u` across the cumulative weight interval
`[∑ j ∈ Finset.Iio i, α j, ∑ j ∈ Finset.Iic i, α j]`. -/
def dirichletBlockSpacings {n : ℕ} (α : Fin n → ℕ) (u : Fin ((∑ i, α i) - 1) → ℝ)
    (i : Fin n) : ℝ :=
  dirichletCutpoint α u (∑ j ∈ Finset.Iic i, α j) -
    dirichletCutpoint α u (∑ j ∈ Finset.Iio i, α j)

theorem dirichletBlockSpacings_def {n : ℕ} (α : Fin n → ℕ) (u : Fin ((∑ i, α i) - 1) → ℝ) :
    dirichletBlockSpacings α u = fun i ↦
      dirichletCutpoint α u (∑ j ∈ Finset.Iic i, α j) -
        dirichletCutpoint α u (∑ j ∈ Finset.Iio i, α j) := by
  rfl

@[simp]
theorem dirichletBlockSpacings_apply {n : ℕ} (α : Fin n → ℕ) (u : Fin ((∑ i, α i) - 1) → ℝ)
    (i : Fin n) :
    dirichletBlockSpacings α u i =
      dirichletCutpoint α u (∑ j ∈ Finset.Iic i, α j) -
        dirichletCutpoint α u (∑ j ∈ Finset.Iio i, α j) := by
  rfl

private lemma measurable_dirichletCutpoint {n : ℕ} (α : Fin n → ℕ) (r : ℕ) :
    Measurable fun u : Fin ((∑ i, α i) - 1) → ℝ ↦ dirichletCutpoint α u r := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [dirichletCutpoint_zero]
    exact measurable_const
  · by_cases hrm : r - 1 < (∑ i, α i) - 1
    · simp only [dirichletCutpoint_of_lt α _ hr0 hrm]
      exact TauCeti.measurable_orderStatistic ⟨r - 1, hrm⟩
    · simp only [dirichletCutpoint_of_ge α _ hr0 (not_lt.mp hrm)]
      exact measurable_const

/-- `dirichletBlockSpacings α` is Borel measurable from `Fin ((∑ i, α i) - 1) → ℝ` to
`Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_dirichletBlockSpacings {n : ℕ} (α : Fin n → ℕ) :
    Measurable (dirichletBlockSpacings α) := by
  refine Measurable.of_eval fun i ↦ ?_
  exact (measurable_dirichletCutpoint α _).sub (measurable_dirichletCutpoint α _)

/-- Telescoping prefix sum of `dirichletBlockSpacings`: for every `k : Fin n`, summing the block
spacings up to `k` recovers the cumulative cutpoint at `∑ i ∈ Finset.Iic k, α i`. -/
theorem sum_Iic_dirichletBlockSpacings {n : ℕ} (α : Fin n → ℕ) (u : Fin ((∑ i, α i) - 1) → ℝ)
    (k : Fin n) :
    ∑ i ∈ Finset.Iic k, dirichletBlockSpacings α u i =
      dirichletCutpoint α u (∑ i ∈ Finset.Iic k, α i) := by
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero =>
    have hIic : Finset.Iic (⟨0, hm⟩ : Fin n) = {⟨0, hm⟩} := by
      ext j
      simp [Fin.le_def, Fin.ext_iff]
    have hIio : Finset.Iio (⟨0, hm⟩ : Fin n) = ∅ := by
      ext j
      simp [Fin.lt_def]
    rw [hIic, Finset.sum_singleton, dirichletBlockSpacings_apply, hIic, Finset.sum_singleton,
      hIio, Finset.sum_empty, dirichletCutpoint_zero, sub_zero]
  | succ m ih =>
    let k' : Fin n := ⟨m, Nat.lt_of_succ_lt hm⟩
    let k1 : Fin n := ⟨m + 1, hm⟩
    have hIic_split : Finset.Iic k1 = insert k1 (Finset.Iic k') := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, k1, k']
      omega
    have hnotmem : k1 ∉ Finset.Iic k' := by
      simp [Fin.le_def, k1, k']
    have hIio_eq : Finset.Iio k1 = Finset.Iic k' := by
      ext j
      simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, k1, k']
      omega
    change ∑ i ∈ Finset.Iic k1, dirichletBlockSpacings α u i =
      dirichletCutpoint α u (∑ i ∈ Finset.Iic k1, α i)
    rw [hIic_split, Finset.sum_insert hnotmem, ih (Nat.lt_of_succ_lt hm),
      dirichletBlockSpacings_apply, hIio_eq, ← hIic_split]
    ring

/-- For strictly positive integer weights `α` and any interior block index `(k : ℕ) + 1 < n`,
the shifted cumulative rank `(∑ i ∈ Finset.Iic k, α i) - 1` lies strictly below `(∑ i, α i) - 1`. -/
theorem dirichletRank_lt {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 0 < α i) {k : Fin n}
    (hk : (k : ℕ) + 1 < n) :
    (∑ i ∈ Finset.Iic k, α i) - 1 < (∑ i, α i) - 1 := by
  have hk_pos : 0 < ∑ i ∈ Finset.Iic k, α i :=
    lt_of_lt_of_le (hα k)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl))
  let k' : Fin n := ⟨(k : ℕ) + 1, hk⟩
  have hk'_notmem : k' ∉ Finset.Iic k := by
    simp [Fin.le_def, k']
  have hsum_lt : ∑ i ∈ Finset.Iic k, α i < ∑ i : Fin n, α i := by
    have hle : ∑ i ∈ insert k' (Finset.Iic k), α i ≤ ∑ i : Fin n, α i :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_insert hk'_notmem] at hle
    have hk'_pos := hα k'
    omega
  omega

/-- At any interior block index `(k : ℕ) + 1 < n` with strictly positive weights `α`, the prefix
sum of `dirichletBlockSpacings α u` up to `k` equals the `((∑ i ≤ k, α i) - 1)`-th order
statistic of `u`. -/
theorem sum_Iic_dirichletBlockSpacings_of_succ_lt {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 0 < α i)
    (u : Fin ((∑ i, α i) - 1) → ℝ) {k : Fin n} (hk : (k : ℕ) + 1 < n) :
    ∑ i ∈ Finset.Iic k, dirichletBlockSpacings α u i =
      TauCeti.orderStatistic ⟨(∑ i ∈ Finset.Iic k, α i) - 1, dirichletRank_lt hα hk⟩ u := by
  rw [sum_Iic_dirichletBlockSpacings]
  have hr_pos : 0 < ∑ i ∈ Finset.Iic k, α i :=
    lt_of_lt_of_le (hα k)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl))
  exact dirichletCutpoint_of_lt α u hr_pos.ne' (dirichletRank_lt hα hk)

/-- For `n ≥ 1` and strictly positive weights `α`, the coordinates of
`dirichletBlockSpacings α u` sum to `1` for every `u`. -/
theorem sum_dirichletBlockSpacings {n : ℕ} [NeZero n] {α : Fin n → ℕ} (hα : ∀ i, 0 < α i)
    (u : Fin ((∑ i, α i) - 1) → ℝ) :
    ∑ i : Fin n, dirichletBlockSpacings α u i = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (NeZero.pos n)
  have huniv : (Finset.univ : Finset (Fin (m + 1))) = Finset.Iic (Fin.last m) := by
    ext i
    simp [Fin.le_last]
  have hM_pos : 0 < ∑ i : Fin (m + 1), α i :=
    lt_of_lt_of_le (hα 0) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0))
  rw [huniv, sum_Iic_dirichletBlockSpacings, ← huniv]
  exact dirichletCutpoint_of_ge α u hM_pos.ne' le_rfl

/-! #### Internal block-aggregation helpers -/

private lemma sum_Ico_succ_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

private lemma dirichletBlockFilter_nonempty {n : ℕ} [NeZero n] {α : Fin n → ℕ}
    (hα : ∀ i, 0 < α i) (q : Fin (((∑ i, α i) - 1) + 1)) :
    (Finset.univ.filter (fun i : Fin n ↦ (q : ℕ) < ∑ j ∈ Finset.Iic i, α j)).Nonempty := by
  have hM_pos : 0 < ∑ i : Fin n, α i :=
    lt_of_lt_of_le (hα ⟨0, NeZero.pos n⟩)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  refine ⟨⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩, ?_⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have hIic : Finset.Iic (⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ : Fin n) =
      Finset.univ := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]
    have hj := j.isLt
    omega
  rw [hIic]
  have hq := q.isLt
  omega

private def dirichletBlockIndex {n : ℕ} [NeZero n] (α : Fin n → ℕ) (hα : ∀ i, 0 < α i)
    (q : Fin (((∑ i, α i) - 1) + 1)) : Fin n :=
  (Finset.univ.filter (fun i : Fin n ↦ (q : ℕ) < ∑ j ∈ Finset.Iic i, α j)).min'
    (dirichletBlockFilter_nonempty hα q)

private lemma dirichletBlockIndex_eq_iff {n : ℕ} [NeZero n] {α : Fin n → ℕ} (hα : ∀ i, 0 < α i)
    (q : Fin (((∑ i, α i) - 1) + 1)) (i : Fin n) :
    dirichletBlockIndex α hα q = i ↔
      ∑ j ∈ Finset.Iio i, α j ≤ (q : ℕ) ∧ (q : ℕ) < ∑ j ∈ Finset.Iic i, α j := by
  rw [dirichletBlockIndex]
  constructor
  · rintro rfl
    set m := (Finset.univ.filter (fun k : Fin n ↦ (q : ℕ) < ∑ j ∈ Finset.Iic k, α j)).min'
      (dirichletBlockFilter_nonempty hα q)
    have hm_mem := Finset.min'_mem _ (dirichletBlockFilter_nonempty hα q)
    have hlt_top : (q : ℕ) < ∑ j ∈ Finset.Iic m, α j := (Finset.mem_filter.mp hm_mem).2
    refine ⟨?_, hlt_top⟩
    by_contra! hlt_prev
    have hpos_m : 0 < (m : ℕ) := by
      by_contra hzero
      have h0 : (m : ℕ) = 0 := Nat.eq_zero_of_not_pos hzero
      have hIio : Finset.Iio m = ∅ := by
        ext j
        simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, Fin.lt_def, h0]
        omega
      rw [hIio, Finset.sum_empty] at hlt_prev
      exact Nat.not_lt_zero _ hlt_prev
    let i' : Fin n := ⟨(m : ℕ) - 1, Nat.lt_trans (Nat.sub_lt hpos_m zero_lt_one) m.isLt⟩
    have hIic_eq : Finset.Iic i' = Finset.Iio m := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_Iio, Fin.le_def, Fin.lt_def, i']
      omega
    have hi'_mem : i' ∈ Finset.univ.filter
        (fun k : Fin n ↦ (q : ℕ) < ∑ j ∈ Finset.Iic k, α j) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hIic_eq.symm ▸ hlt_prev⟩
    have hle : m ≤ i' := Finset.min'_le _ i' hi'_mem
    rw [Fin.le_def] at hle
    change (m : ℕ) ≤ (m : ℕ) - 1 at hle
    omega
  · rintro ⟨hle_prev, hlt_top⟩
    have hi_mem : i ∈ Finset.univ.filter
        (fun k : Fin n ↦ (q : ℕ) < ∑ j ∈ Finset.Iic k, α j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt_top⟩
    apply le_antisymm (Finset.min'_le _ i hi_mem)
    refine Finset.le_min' _ _ i fun k hk ↦ ?_
    by_contra! hki
    have hsub : Finset.Iic k ⊆ Finset.Iio i := by
      intro j hj
      exact Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hj) hki)
    have hsum_le : ∑ j ∈ Finset.Iic k, α j ≤ ∑ j ∈ Finset.Iio i, α j :=
      Finset.sum_le_sum_of_subset hsub
    have hk_gt : (q : ℕ) < ∑ j ∈ Finset.Iic k, α j := (Finset.mem_filter.mp hk).2
    omega

private lemma surjective_dirichletBlockIndex {n : ℕ} [NeZero n] {α : Fin n → ℕ}
    (hα : ∀ i, 0 < α i) :
    Function.Surjective (dirichletBlockIndex α hα) := by
  intro i
  have hIic_eq : Finset.Iic i = insert i (Finset.Iio i) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio, le_iff_eq_or_lt, eq_comm]
  have hsum_add : ∑ j ∈ Finset.Iic i, α j = α i + ∑ j ∈ Finset.Iio i, α j := by
    rw [hIic_eq, Finset.sum_insert (Finset.notMem_Iio_self)]
  have hle_univ : ∑ j ∈ Finset.Iic i, α j ≤ ∑ j : Fin n, α j :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hi_pos := hα i
  have hprev_lt : ∑ j ∈ Finset.Iio i, α j < ((∑ j : Fin n, α j) - 1) + 1 := by omega
  refine ⟨⟨∑ j ∈ Finset.Iio i, α j, hprev_lt⟩, ?_⟩
  rw [dirichletBlockIndex_eq_iff]
  exact ⟨le_rfl, by simp; omega⟩

private lemma tupleSpacings_orderStatistics_eq_cutpoint_sub {n : ℕ} [NeZero n] {α : Fin n → ℕ}
    (hα : ∀ i, 0 < α i) (u : Fin ((∑ i, α i) - 1) → ℝ)
    (q : Fin (((∑ i, α i) - 1) + 1)) :
    TauCeti.tupleSpacings 0 1 (fun r ↦ TauCeti.orderStatistic r u) q =
      dirichletCutpoint α u ((q : ℕ) + 1) - dirichletCutpoint α u (q : ℕ) := by
  let K := (∑ i : Fin n, α i) - 1
  have hM_pos : 0 < ∑ i : Fin n, α i :=
    lt_of_lt_of_le (hα ⟨0, NeZero.pos n⟩)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  have hKM : K + 1 = ∑ i : Fin n, α i := Nat.sub_add_cancel hM_pos
  let y : Fin K → ℝ := fun r ↦ TauCeti.orderStatistic r u
  let w : Fin (K + 2) → ℝ := Fin.cons 0 (Fin.snoc y 1)
  have hw : ∀ (t : Fin (K + 2)), w t = dirichletCutpoint α u (t : ℕ) := by
    intro t
    induction t using Fin.cases with
    | zero => simp [w]
    | succ s =>
      simp only [w, Fin.cons_succ]
      induction s using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.val_succ, Fin.val_last]
        exact (dirichletCutpoint_of_ge α u (Nat.succ_ne_zero _) (by omega)).symm
      | cast r =>
        simp only [Fin.snoc_castSucc, Fin.val_succ, Fin.val_castSucc]
        have hr_lt : (r : ℕ) < (∑ i : Fin n, α i) - 1 := r.isLt
        rw [dirichletCutpoint_of_lt α u (Nat.succ_ne_zero _) (by simpa using hr_lt)]
        simp [y]
  rw [TauCeti.tupleSpacings_apply]
  change w q.succ - w q.castSucc = _
  rw [hw q.succ, hw q.castSucc, Fin.val_succ, Fin.val_castSucc]

private lemma sum_fiber_dirichletBlockIndex {n : ℕ} [NeZero n] {α : Fin n → ℕ}
    (hα : ∀ i, 0 < α i) (g : ℕ → ℝ) (i : Fin n) :
    (∑ q : Fin (((∑ j, α j) - 1) + 1) with dirichletBlockIndex α hα q = i, g (q : ℕ)) =
      ∑ k ∈ Finset.Ico (∑ j ∈ Finset.Iio i, α j) (∑ j ∈ Finset.Iic i, α j), g k := by
  have hM_pos : 0 < ∑ k : Fin n, α k :=
    lt_of_lt_of_le (hα ⟨0, NeZero.pos n⟩)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  have hle_univ : ∑ j ∈ Finset.Iic i, α j ≤ ∑ j : Fin n, α j :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  refine Finset.sum_bij (fun q _ ↦ (q : ℕ)) ?_ ?_ ?_ ?_
  · intro q hq
    have hq_iff := (dirichletBlockIndex_eq_iff hα q i).mp (Finset.mem_filter.mp hq).2
    exact Finset.mem_Ico.mpr hq_iff
  · intro q₁ _ q₂ _ hval
    exact Fin.ext hval
  · intro k hk
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hk
    have hk_lt : k < ((∑ j : Fin n, α j) - 1) + 1 := by omega
    refine ⟨⟨k, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [dirichletBlockIndex_eq_iff]
    exact ⟨hlo, hhi⟩
  · intro _ _
    rfl

/-- **Dirichlet block-spacing representation from uniform order statistics.** For `n ≥ 1` and
strictly positive integer weights `α : Fin n → ℕ`, pushing the `((∑ i, α i) - 1)`-fold product
of `uniformMeasure 0 1` forward along `dirichletBlockSpacings α` (viewed in
`EuclideanSpace ℝ (Fin n)`) produces `dirichletMeasure (fun i ↦ (α i : ℝ))`. -/
theorem map_dirichletBlockSpacings_pi_uniformMeasure {n : ℕ} [NeZero n] {α : Fin n → ℕ}
    (hα : ∀ i, 0 < α i) :
    (Measure.pi fun _ : Fin ((∑ i, α i) - 1) ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun u ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (dirichletBlockSpacings α u)) =
      TauCeti.Probability.dirichletMeasure (fun i ↦ (α i : ℝ)) := by
  let K := (∑ i : Fin n, α i) - 1
  have hunit := TauCeti.Probability.map_tupleSpacings_orderStatistics_pi_uniformMeasure K
  have hagg := TauCeti.Probability.map_euclideanFiberSum_dirichletMeasure
    (f := dirichletBlockIndex α hα) (surjective_dirichletBlockIndex hα)
    (a := fun _ : Fin (K + 1) ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  have hparam : (fun i : Fin n ↦
      ∑ q : Fin (K + 1) with dirichletBlockIndex α hα q = i, (1 : ℝ)) =
      fun i : Fin n ↦ (α i : ℝ) := by
    ext i
    rw [sum_fiber_dirichletBlockIndex hα (fun _ ↦ (1 : ℝ)) i, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, mul_one]
    have hIic_eq : Finset.Iic i = insert i (Finset.Iio i) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio, le_iff_eq_or_lt, eq_comm]
    rw [hIic_eq, Finset.sum_insert (Finset.notMem_Iio_self), Nat.add_sub_cancel]
  rw [hparam] at hagg
  rw [← hagg, ← hunit]
  have hmeas_inner : Measurable (fun u : Fin K → ℝ ↦
      (EuclideanSpace.equiv (Fin (K + 1)) ℝ).symm
        (TauCeti.tupleSpacings 0 1 (fun r ↦ TauCeti.orderStatistic r u))) :=
    (EuclideanSpace.equiv (Fin (K + 1)) ℝ).symm.continuous.measurable.comp
      ((TauCeti.measurable_tupleSpacings 0 1).comp
        (Measurable.of_eval fun r ↦ TauCeti.measurable_orderStatistic r))
  rw [Measure.map_map (TauCeti.measurable_euclideanFiberSum (dirichletBlockIndex α hα))
    hmeas_inner]
  congr 1
  ext u i
  simp only [Function.comp_apply, TauCeti.euclideanFiberSum_apply]
  change dirichletBlockSpacings α u i =
    ∑ q : Fin (K + 1) with dirichletBlockIndex α hα q = i,
      TauCeti.tupleSpacings 0 1 (fun r ↦ TauCeti.orderStatistic r u) q
  simp_rw [tupleSpacings_orderStatistics_eq_cutpoint_sub hα u]
  rw [sum_fiber_dirichletBlockIndex hα
    (fun k ↦ dirichletCutpoint α u (k + 1) - dirichletCutpoint α u k) i]
  have hlo_le_hi : ∑ j ∈ Finset.Iio i, α j ≤ ∑ j ∈ Finset.Iic i, α j :=
    Finset.sum_le_sum_of_subset Finset.Iio_subset_Iic_self
  rw [sum_Ico_succ_sub (dirichletCutpoint α u) hlo_le_hi, dirichletBlockSpacings_apply]

/-! ### 3. Quantitative simplex-majorization rate hypothesis -/

/-- Quantitative simplex-majorization rate hypothesis at exponent `κ : ℝ`: there exists a
positive constant `C > 0` such that for every dimension `n ≥ 2`, two independent uniform points
on the standard `(n - 1)`-simplex (`dirichletMeasure (fun _ : Fin n ↦ 1)`) satisfy
`TauCeti.MajorizedBy` with probability at most `C * (Real.log n / n) ^ κ`. -/
def SimplexMajorizationRateHypothesis (κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ((TauCeti.Probability.dirichletMeasure fun _ : Fin n ↦ (1 : ℝ)).prod
      (TauCeti.Probability.dirichletMeasure fun _ : Fin n ↦ (1 : ℝ))).real
      {p | TauCeti.MajorizedBy
        (EuclideanSpace.equiv (Fin n) ℝ p.1)
        (EuclideanSpace.equiv (Fin n) ℝ p.2)} ≤
      C * (Real.log (n : ℝ) / (n : ℝ)) ^ κ

theorem simplexMajorizationRateHypothesis_def (κ : ℝ) :
    SimplexMajorizationRateHypothesis κ =
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
        ((TauCeti.Probability.dirichletMeasure fun _ : Fin n ↦ (1 : ℝ)).prod
          (TauCeti.Probability.dirichletMeasure fun _ : Fin n ↦ (1 : ℝ))).real
          {p | TauCeti.MajorizedBy
            (EuclideanSpace.equiv (Fin n) ℝ p.1)
            (EuclideanSpace.equiv (Fin n) ℝ p.2)} ≤
          C * (Real.log (n : ℝ) / (n : ℝ)) ^ κ) := by
  rfl

@[simp]
theorem simplexMajorizationRateHypothesis_iff (κ : ℝ) :
    SimplexMajorizationRateHypothesis κ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
        ((TauCeti.Probability.dirichletMeasure fun _ : Fin n ↦ (1 : ℝ)).prod
          (TauCeti.Probability.dirichletMeasure fun _ : Fin n ↦ (1 : ℝ))).real
          {p | TauCeti.MajorizedBy
            (EuclideanSpace.equiv (Fin n) ℝ p.1)
            (EuclideanSpace.equiv (Fin n) ℝ p.2)} ≤
          C * (Real.log (n : ℝ) / (n : ℝ)) ^ κ := by
  rfl

/-- Explicit `Prop` hypothesis encoding the quantitative simplex-majorization rate bound at
exponent `κ = 1 / 16` from the unrefereed `arXiv`-only preprint of V. Jain, M. Kwan, and
M. Michelen, *"Entangled states are typically incomparable"*, `arXiv:2406.03335` (unrefereed
preprint, 2024). -/
def JainKwanMichelenHypothesis : Prop :=
  SimplexMajorizationRateHypothesis (1 / 16 : ℝ)

theorem jainKwanMichelenHypothesis_def :
    JainKwanMichelenHypothesis = SimplexMajorizationRateHypothesis (1 / 16 : ℝ) := by
  rfl

@[simp]
theorem jainKwanMichelenHypothesis_iff :
    JainKwanMichelenHypothesis ↔ SimplexMajorizationRateHypothesis (1 / 16 : ℝ) := by
  rfl

private lemma log_div_self_mem_Ioc {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) / (n : ℝ) ∈ Ioc (0 : ℝ) 1 := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn1
  refine ⟨div_pos (Real.log_pos hn1) hn0, ?_⟩
  rw [div_le_one hn0]
  linarith [Real.log_le_sub_one_of_pos hn0]

/-- Decreasing the exponent `κ₁ ≤ κ₂` weakens `SimplexMajorizationRateHypothesis`, since
`0 < Real.log n / n ≤ 1` for every `n ≥ 2`. -/
theorem SimplexMajorizationRateHypothesis.mono {κ₁ κ₂ : ℝ}
    (h : SimplexMajorizationRateHypothesis κ₂) (hκ : κ₁ ≤ κ₂) :
    SimplexMajorizationRateHypothesis κ₁ := by
  obtain ⟨C, hC_pos, hbound⟩ := h
  refine ⟨C, hC_pos, fun n hn ↦ (hbound n hn).trans ?_⟩
  obtain ⟨hpos, hle1⟩ := log_div_self_mem_Ioc hn
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hpos hle1 hκ) hC_pos.le

/-- For every nonpositive exponent `κ ≤ 0`, `SimplexMajorizationRateHypothesis κ` holds
unconditionally with constant `C = 1`. -/
theorem simplexMajorizationRateHypothesis_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) :
    SimplexMajorizationRateHypothesis κ := by
  refine ⟨1, zero_lt_one, fun n hn ↦ ?_⟩
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (lt_of_lt_of_le (by decide : 0 < 2) hn)
  let _ : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure fun _ : Fin n ↦ (1 : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (fun _ : Fin n ↦ zero_lt_one)
  obtain ⟨hpos, hle1⟩ := log_div_self_mem_Ioc hn
  rw [one_mul]
  have hprob : ((TauCeti.Probability.dirichletMeasure fun _ : Fin n ↦ (1 : ℝ)).prod
      (TauCeti.Probability.dirichletMeasure fun _ : Fin n ↦ (1 : ℝ))).real
      {p | TauCeti.MajorizedBy
        (EuclideanSpace.equiv (Fin n) ℝ p.1)
        (EuclideanSpace.equiv (Fin n) ℝ p.2)} ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  exact hprob.trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos hle1 hκ)

/-- At `n = 1`, the majorization rate bound `≤ C * (Real.log 1 / 1) ^ κ` fails for every
`0 < κ` and every `C : ℝ`, showing that the dimension threshold `2 ≤ n` in
`SimplexMajorizationRateHypothesis` is sharp. -/
theorem not_majorizationRateBound_at_one {κ : ℝ} (hκ : 0 < κ) (C : ℝ) :
    ¬ (((TauCeti.Probability.dirichletMeasure fun _ : Fin 1 ↦ (1 : ℝ)).prod
        (TauCeti.Probability.dirichletMeasure fun _ : Fin 1 ↦ (1 : ℝ))).real
        {p | TauCeti.MajorizedBy
          (EuclideanSpace.equiv (Fin 1) ℝ p.1)
          (EuclideanSpace.equiv (Fin 1) ℝ p.2)} ≤
      C * (Real.log (1 : ℝ) / (1 : ℝ)) ^ κ) := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
  have hdirac : TauCeti.Probability.dirichletMeasure (fun _ : Fin 1 ↦ (1 : ℝ)) =
      Measure.dirac x₀ :=
    TauCeti.Probability.dirichletMeasure_eq_dirac_of_card_eq_one
      (fun _ : Fin 1 ↦ zero_lt_one) (Fintype.card_fin 1)
  rw [hdirac, Measure.dirac_prod_dirac]
  have hmem : (x₀, x₀) ∈ {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
      TauCeti.MajorizedBy
        (EuclideanSpace.equiv (Fin 1) ℝ p.1)
        (EuclideanSpace.equiv (Fin 1) ℝ p.2)} := by
    rw [Set.mem_ofPred_eq, TauCeti.majorizedBy_def]
    exact ⟨TauCeti.WeaklySupermajorizedBy.refl _, rfl⟩
  rw [measureReal_def, Measure.dirac_apply_of_mem hmem, ENNReal.toReal_one, Real.log_one,
    zero_div, Real.zero_rpow hκ.ne', mul_zero]
  norm_num

/-- Under `SimplexMajorizationRateHypothesis κ` with positive exponent `0 < κ`, the probability
that two independent uniform simplex points satisfy `TauCeti.MajorizedBy` tends to `0` as
`n → ∞`. -/
theorem tendsto_majorizationProb_zero_of_simplexMajorizationRateHypothesis {κ : ℝ}
    (hκ : 0 < κ) (h : SimplexMajorizationRateHypothesis κ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((TauCeti.Probability.dirichletMeasure fun _ : Fin n ↦ (1 : ℝ)).prod
          (TauCeti.Probability.dirichletMeasure fun _ : Fin n ↦ (1 : ℝ))).real
          {p | TauCeti.MajorizedBy
            (EuclideanSpace.equiv (Fin n) ℝ p.1)
            (EuclideanSpace.equiv (Fin n) ℝ p.2)})
      Filter.atTop (nhds 0) := by
  obtain ⟨C, _, hbound⟩ := h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun n : ℕ ↦ C * (Real.log (n : ℝ) / (n : ℝ)) ^ κ) ?_
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Filter.eventually_atTop.mpr ⟨2, hbound⟩)
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have hreal : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hreal.comp tendsto_natCast_atTop_atTop
  have hrpow : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ)) ^ κ)
      Filter.atTop (nhds 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ κ) 0 :=
      Real.continuousAt_rpow_const 0 κ (Or.inr hκ.le)
    have hcomp : Filter.Tendsto ((fun t : ℝ ↦ t ^ κ) ∘ fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ))
        Filter.atTop (nhds ((0 : ℝ) ^ κ)) :=
      hcont.tendsto.comp hlog
    rwa [Real.zero_rpow hκ.ne'] at hcomp
  simpa only [mul_zero] using hrpow.const_mul C

end ProbabilityTheory
