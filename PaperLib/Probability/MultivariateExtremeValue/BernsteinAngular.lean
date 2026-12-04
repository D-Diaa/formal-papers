module

public import PaperLib.Probability.MultivariateExtremeValue.AngularMeasure
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Dirichlet.Basic

import Mathlib.Algebra.Order.Antidiag.Pi
import TauCeti.Probability.Distributions.Dirichlet.Moments

/-!
# Bernstein–Dirichlet Mixture Angular Measures on the Standard Simplex

This module develops the finite-dimensional Bernstein–Dirichlet mixture model for angular
probability measures on the unit simplex in `Fin d → ℝ`, following the multivariate extreme-value
construction of Hanson, de Carvalho, and Chen (2017).

## Main declarations

- `ProbabilityTheory.PosMultiIndex`, `ProbabilityTheory.posMultiIndexFinset`,
  `ProbabilityTheory.instFintypePosMultiIndex`, `ProbabilityTheory.posMultiIndex_mem_Icc`,
  `ProbabilityTheory.nonempty_posMultiIndex`, `ProbabilityTheory.posMultiIndexFinTwoEquiv`:
  positive multi-indices `α : Fin d → ℕ` of total degree `J` with finite enumeration and bounds.
- `ProbabilityTheory.dirichletSimplexMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_dirichletSimplexMeasure`,
  `ProbabilityTheory.ae_mem_stdSimplex_dirichletSimplexMeasure`,
  `ProbabilityTheory.integral_eval_dirichletSimplexMeasure`,
  `ProbabilityTheory.dirichletSimplexPDFReal`,
  `ProbabilityTheory.dirichletSimplexPDFReal_finTwo_of_sum_eq_one`,
  `ProbabilityTheory.dirichletSimplexPDFReal_finTwo_cons`:
  simplex Dirichlet measures and densities on `Fin d → ℝ`, and the two-dimensional Beta bridge.
- `ProbabilityTheory.bernsteinAngularMeasure`, `ProbabilityTheory.bernsteinAngularPDF`,
  `ProbabilityTheory.IsBernsteinAngularWeights`,
  `ProbabilityTheory.IsBernsteinAngularWeights.dim_le_deg`, `ProbabilityTheory.bernsteinAngular`,
  `ProbabilityTheory.measure_bernsteinAngular`,
  `ProbabilityTheory.isBernsteinAngularWeights_iff_bernsteinAngularMeasure`,
  `ProbabilityTheory.bernsteinAngular_finTwo_eq_ofBivariateDensityAngularMeasure`,
  `ProbabilityTheory.intervalIntegral_bernsteinAngularPDF_finTwo`,
  `ProbabilityTheory.intervalIntegral_mul_bernsteinAngularPDF_finTwo`:
  Bernstein–Dirichlet mixture angular measures, densities, bundled `AngularMeasure` realization,
  the Hanson–de Carvalho–Chen angular moment characterization, and the two-dimensional Beta-mixture
  bridge.
- `ProbabilityTheory.bernsteinWeightsFinTwoFour`,
  `ProbabilityTheory.isBernsteinAngularWeights_bernsteinWeightsFinTwoFour`,
  `ProbabilityTheory.bernsteinWeightsFinThreeFour`,
  `ProbabilityTheory.isBernsteinAngularWeights_bernsteinWeightsFinThreeFour`,
  `ProbabilityTheory.badBernsteinWeightsFinTwoThree`,
  `ProbabilityTheory.not_isBernsteinAngularWeights_badBernsteinWeightsFinTwoThree`:
  non-uniform and higher-dimensional positive witnesses alongside a moment-constraint
  counterexample.
-/

@[expose] public section

open Convexity Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### 1. Positive multi-indices of total degree `J` in dimension `d` -/

section PosMultiIndex

/-- Positive multi-indices in dimension `d` of total degree `J`: tuples `α : Fin d → ℕ` with
every coordinate at least `1` and coordinate sum equal to `J`. -/
abbrev PosMultiIndex (d J : ℕ) : Type :=
  {α : Fin d → ℕ // (∀ i, 1 ≤ α i) ∧ ∑ i, α i = J}

/-- The finite set of all tuples `α : Fin d → ℕ` with positive entries summing to `J`. -/
def posMultiIndexFinset (d J : ℕ) : Finset (Fin d → ℕ) :=
  (Finset.finAntidiagonal d J).filter fun α ↦ ∀ i, 1 ≤ α i

/-- Membership in `ProbabilityTheory.posMultiIndexFinset` unfolds to coordinate positivity and
total degree `J`. -/
@[simp]
theorem mem_posMultiIndexFinset {d J : ℕ} {α : Fin d → ℕ} :
    α ∈ posMultiIndexFinset d J ↔ (∀ i, 1 ≤ α i) ∧ ∑ i, α i = J := by
  simp [posMultiIndexFinset, and_comm]

/-- Finite enumeration of `ProbabilityTheory.PosMultiIndex d J`. -/
instance instFintypePosMultiIndex (d J : ℕ) : Fintype (PosMultiIndex d J) :=
  Fintype.subtype (posMultiIndexFinset d J) fun _ ↦ mem_posMultiIndexFinset

/-- Every coordinate of a positive multi-index is at least `1`. -/
theorem posMultiIndex_pos {d J : ℕ} (α : PosMultiIndex d J) (i : Fin d) : 1 ≤ α.1 i := α.2.1 i

/-- The coordinates of a positive multi-index of degree `J` sum to `J`. -/
theorem sum_posMultiIndex {d J : ℕ} (α : PosMultiIndex d J) : ∑ i, α.1 i = J := α.2.2

/-- The real-cast coordinates of a positive multi-index of degree `J` sum to `J`. -/
theorem sum_posMultiIndex_cast {d J : ℕ} (α : PosMultiIndex d J) : ∑ i, (α.1 i : ℝ) = (J : ℝ) :=
  by exact_mod_cast α.2.2

/-- Every coordinate of a positive multi-index in `PosMultiIndex d J` lies in
`Finset.Icc 1 (J - d + 1)`. -/
theorem posMultiIndex_mem_Icc {d J : ℕ} (α : PosMultiIndex d J) (j : Fin d) :
    α.1 j ∈ Finset.Icc 1 (J - d + 1) := by
  rw [Finset.mem_Icc]
  refine ⟨α.2.1 j, ?_⟩
  have hsplit : ∑ i, α.1 i = α.1 j + ∑ i ∈ Finset.univ.erase j, α.1 i :=
    (Finset.add_sum_erase Finset.univ α.1 (Finset.mem_univ j)).symm
  have hrest : d - 1 ≤ ∑ i ∈ Finset.univ.erase j, α.1 i := by
    calc
      d - 1 = ∑ _i ∈ Finset.univ.erase j, 1 := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
      _ ≤ ∑ i ∈ Finset.univ.erase j, α.1 i := Finset.sum_le_sum fun i _ ↦ α.2.1 i
  have hd : 1 ≤ d := Nat.succ_le_of_lt (Fin.pos j)
  have hsum := α.2.2
  omega

/-- When `d > 0` and `d ≤ J`, the type `ProbabilityTheory.PosMultiIndex d J` is nonempty. -/
theorem nonempty_posMultiIndex {d J : ℕ} [NeZero d] (hdJ : d ≤ J) :
    Nonempty (PosMultiIndex d J) := by
  refine ⟨⟨fun i : Fin d ↦ if i = 0 then J - d + 1 else 1,
    fun i ↦ by dsimp only; split_ifs <;> omega, ?_⟩⟩
  have hsplit : (∑ i : Fin d, if i = 0 then J - d + 1 else 1) = (J - d + 1) +
      ∑ i ∈ Finset.univ.erase (0 : Fin d), if i = 0 then J - d + 1 else 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin d))]; simp
  have hrest :
      (∑ i ∈ Finset.univ.erase (0 : Fin d), if i = 0 then J - d + 1 else 1) = d - 1 := by
    calc _ = ∑ _i ∈ Finset.univ.erase (0 : Fin d), 1 :=
          Finset.sum_congr rfl fun i hi ↦ ite_eq_right fun h ↦ absurd h (Finset.ne_of_mem_erase hi)
      _ = d - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin d))]
  have hd : 1 ≤ d := NeZero.pos d
  rw [hsplit, hrest]; omega

/-- In dimension `d = 2` with `2 ≤ J`, `ProbabilityTheory.PosMultiIndex 2 J` is equivalent to
`Fin (J - 1)` via `k ↦ ![k + 1, J - (k + 1)]`. -/
def posMultiIndexFinTwoEquiv {J : ℕ} (hJ : 2 ≤ J) : PosMultiIndex 2 J ≃ Fin (J - 1) where
  toFun α := ⟨α.1 0 - 1, by
    have h0 := α.2.1 0; have h1 := α.2.1 1
    have hs : α.1 0 + α.1 1 = J := by simpa [Fin.sum_univ_two] using α.2.2
    omega⟩
  invFun k := ⟨![k.1 + 1, J - (k.1 + 1)],
    Fin.forall_fin_two.mpr (by
      have hk := k.isLt; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by omega, by omega⟩),
    by
      have hk := k.isLt; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      omega⟩
  left_inv α := by
    ext i
    have h0 := α.2.1 0
    have hs : α.1 0 + α.1 1 = J := by simpa [Fin.sum_univ_two] using α.2.2
    fin_cases i <;> simp <;> omega
  right_inv k := by ext; simp

/-- Evaluating `ProbabilityTheory.posMultiIndexFinTwoEquiv` at index `k`. -/
@[simp]
theorem posMultiIndexFinTwoEquiv_symm_apply {J : ℕ} (hJ : 2 ≤ J) (k : Fin (J - 1)) :
    ((posMultiIndexFinTwoEquiv hJ).symm k).1 = ![k.1 + 1, J - (k.1 + 1)] := rfl

end PosMultiIndex

/-! ### 2. Simplex Dirichlet measure and density on `Fin d → ℝ` -/

noncomputable section

section DirichletSimplex

/-- The Dirichlet probability measure with integer concentration vector `α : Fin d → ℕ`, pushed
forward from `EuclideanSpace ℝ (Fin d)` to `Fin d → ℝ`. When `d = 0` or any `α i = 0`, it
equals the zero measure. -/
def dirichletSimplexMeasure {d : ℕ} (α : Fin d → ℕ) : Measure (Fin d → ℝ) :=
  (TauCeti.Probability.dirichletMeasure (fun i ↦ (α i : ℝ))).map
    (EuclideanSpace.equiv (Fin d) ℝ)

/-- Unfolding formula for `ProbabilityTheory.dirichletSimplexMeasure`. -/
theorem dirichletSimplexMeasure_def {d : ℕ} (α : Fin d → ℕ) :
    dirichletSimplexMeasure α =
      (TauCeti.Probability.dirichletMeasure (fun i ↦ (α i : ℝ))).map
        (EuclideanSpace.equiv (Fin d) ℝ) := rfl

/-- Outside the positive-dimension, positive-parameter regime, `dirichletSimplexMeasure` is `0`. -/
@[simp]
theorem dirichletSimplexMeasure_eq_zero_of_invalid {d : ℕ} {α : Fin d → ℕ}
    (h : ¬(0 < d ∧ ∀ i, 1 ≤ α i)) : dirichletSimplexMeasure α = 0 := by
  have hinvalid : ¬(Nonempty (Fin d) ∧ ∀ i, (0 : ℝ) < (α i : ℝ)) := fun ⟨hne, hpos⟩ ↦
    h ⟨Fin.pos_iff_nonempty.mpr hne, fun i ↦ Nat.cast_pos.mp (hpos i)⟩
  rw [dirichletSimplexMeasure_def, TauCeti.Probability.dirichletMeasure_eq_zero_of_invalid hinvalid,
    Measure.map_zero]

/-- For positive dimension `d` and strictly positive integer concentration vector `α`,
`ProbabilityTheory.dirichletSimplexMeasure α` is a probability measure. -/
theorem isProbabilityMeasure_dirichletSimplexMeasure {d : ℕ} [NeZero d] {α : Fin d → ℕ}
    (hα : ∀ i, 1 ≤ α i) : IsProbabilityMeasure (dirichletSimplexMeasure α) := by
  have hpos : ∀ i : Fin d, (0 : ℝ) < (α i : ℝ) := fun i ↦ Nat.cast_pos.mpr (hα i)
  have : Nonempty (Fin d) := ⟨0⟩
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure (fun i ↦ (α i : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hpos
  rw [dirichletSimplexMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable.aemeasurable).mpr inferInstance

/-- `ProbabilityTheory.dirichletSimplexMeasure α` is a probability measure if and only if
`0 < d` and every coordinate `α i` is at least `1`. -/
@[simp]
theorem isProbabilityMeasure_dirichletSimplexMeasure_iff {d : ℕ} {α : Fin d → ℕ} :
    IsProbabilityMeasure (dirichletSimplexMeasure α) ↔ 0 < d ∧ ∀ i, 1 ≤ α i := by
  refine ⟨fun h ↦ ?_, fun ⟨hd, hα⟩ ↦ ?_⟩
  · by_contra hinvalid
    rw [dirichletSimplexMeasure_eq_zero_of_invalid hinvalid] at h
    exact not_isProbabilityMeasure_zero h
  · have : NeZero d := ⟨hd.ne'⟩
    exact isProbabilityMeasure_dirichletSimplexMeasure hα

/-- Under `ProbabilityTheory.dirichletSimplexMeasure α`, vectors almost surely lie in the
standard simplex `Convexity.StdSimplex ℝ (Fin d)`. -/
theorem ae_mem_stdSimplex_dirichletSimplexMeasure {d : ℕ} (α : Fin d → ℕ) :
    ∀ᵐ w ∂dirichletSimplexMeasure α,
      w ∈ Set.range (fun p : StdSimplex ℝ (Fin d) ↦ (p.weights : Fin d → ℝ)) := by
  have hm : MeasurableSet
      {w : Fin d → ℝ | w ∈ Set.range (fun p : StdSimplex ℝ (Fin d) ↦ (p.weights : Fin d → ℝ))} :=
    (StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (Fin d)).isClosed_range.measurableSet
  rw [dirichletSimplexMeasure_def,
    ae_map_iff (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable.aemeasurable hm]
  exact TauCeti.Probability.ae_mem_stdSimplex_dirichletMeasure

/-- Under `ProbabilityTheory.dirichletSimplexMeasure α`, every coordinate is almost surely
strictly positive. -/
theorem ae_pos_dirichletSimplexMeasure {d : ℕ} (α : Fin d → ℕ) :
    ∀ᵐ w ∂dirichletSimplexMeasure α, ∀ i, 0 < w i := by
  have hm : MeasurableSet {w : Fin d → ℝ | ∀ i, 0 < w i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
  rw [dirichletSimplexMeasure_def,
    ae_map_iff (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable.aemeasurable hm]
  filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure
    (a := fun i : Fin d ↦ (α i : ℝ))] with x hx i
  exact hx i

/-- Under `ProbabilityTheory.dirichletSimplexMeasure α`, coordinates almost surely sum to `1`. -/
theorem ae_sum_eq_one_dirichletSimplexMeasure {d : ℕ} (α : Fin d → ℕ) :
    ∀ᵐ w ∂dirichletSimplexMeasure α, ∑ i, w i = 1 := by
  filter_upwards [ae_mem_stdSimplex_dirichletSimplexMeasure α] with w ⟨p, hp⟩
  have hwp : ∀ i, w i = p.weights i := fun i ↦ (congrFun hp i).symm
  simp [hwp]

/-- Every coordinate projection is `MemLp` of every order under `dirichletSimplexMeasure α`. -/
theorem memLp_eval_dirichletSimplexMeasure {d : ℕ} (α : Fin d → ℕ) (j : Fin d) (p : ℝ≥0∞) :
    MemLp (fun w : Fin d → ℝ ↦ w j) p (dirichletSimplexMeasure α) := by
  by_cases hv : 0 < d ∧ ∀ i, 1 ≤ α i
  · have : NeZero d := ⟨hv.1.ne'⟩
    have : IsProbabilityMeasure (dirichletSimplexMeasure α) :=
      isProbabilityMeasure_dirichletSimplexMeasure hv.2
    refine MemLp.of_bound (continuous_apply j).aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_stdSimplex_dirichletSimplexMeasure α] with w ⟨q, hq⟩
    have hwq : w j = q.weights j := (congrFun hq j).symm
    rw [hwq, Real.norm_eq_abs, abs_of_nonneg (q.weights_nonneg j)]
    exact q.weights_apply_le_one j
  · rw [dirichletSimplexMeasure_eq_zero_of_invalid hv]
    simp

/-- Every coordinate projection is integrable under `dirichletSimplexMeasure α`. -/
theorem integrable_eval_dirichletSimplexMeasure {d : ℕ} (α : Fin d → ℕ) (j : Fin d) :
    Integrable (fun w : Fin d → ℝ ↦ w j) (dirichletSimplexMeasure α) :=
  memLp_one_iff_integrable.mp (memLp_eval_dirichletSimplexMeasure α j 1)

/-- The mean of coordinate `j` under `ProbabilityTheory.dirichletSimplexMeasure α` is
`(α j : ℝ) / (∑ i, α i : ℝ)`. -/
@[simp]
theorem integral_eval_dirichletSimplexMeasure {d : ℕ} [NeZero d] {α : Fin d → ℕ}
    (hα : ∀ i, 1 ≤ α i) (j : Fin d) :
    ∫ w, w j ∂dirichletSimplexMeasure α = (α j : ℝ) / (∑ i, α i : ℝ) := by
  have : Nonempty (Fin d) := ⟨0⟩
  have hpos : ∀ i : Fin d, (0 : ℝ) < (α i : ℝ) := fun i ↦ Nat.cast_pos.mpr (hα i)
  rw [dirichletSimplexMeasure_def,
    integral_map (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable.aemeasurable
      (continuous_apply j).aestronglyMeasurable]
  change ∫ x : EuclideanSpace ℝ (Fin d), x j
      ∂TauCeti.Probability.dirichletMeasure (fun i ↦ (α i : ℝ)) = _
  rw [TauCeti.Probability.integral_eval_dirichletMeasure hpos j]

/-- The real-valued Dirichlet simplex density on `Fin d → ℝ`:
`(Γ(∑ i, α i) / ∏ i, Γ(α i)) * ∏ i, w i ^ (α i - 1)` when every `w i > 0` and `∑ i, w i = 1`,
and `0` otherwise. -/
def dirichletSimplexPDFReal {d : ℕ} (α : Fin d → ℕ) (w : Fin d → ℝ) : ℝ :=
  @ite ℝ ((∀ i, 0 < w i) ∧ ∑ i, w i = 1) (Classical.propDecidable _)
    ((Real.Gamma (∑ i, (α i : ℝ)) / ∏ i, Real.Gamma (α i : ℝ)) * ∏ i, w i ^ (α i - 1)) 0

/-- Unfolding formula for `ProbabilityTheory.dirichletSimplexPDFReal`. -/
theorem dirichletSimplexPDFReal_def {d : ℕ} (α : Fin d → ℕ) (w : Fin d → ℝ) :
    dirichletSimplexPDFReal α w =
      @ite ℝ ((∀ i, 0 < w i) ∧ ∑ i, w i = 1) (Classical.propDecidable _)
        ((Real.Gamma (∑ i, (α i : ℝ)) / ∏ i, Real.Gamma (α i : ℝ)) * ∏ i, w i ^ (α i - 1))
        0 := rfl

/-- Evaluation of `ProbabilityTheory.dirichletSimplexPDFReal` on the open standard simplex. -/
@[simp]
theorem dirichletSimplexPDFReal_of_mem {d : ℕ} (α : Fin d → ℕ) {w : Fin d → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) :
    dirichletSimplexPDFReal α w =
      (Real.Gamma (∑ i, (α i : ℝ)) / ∏ i, Real.Gamma (α i : ℝ)) * ∏ i, w i ^ (α i - 1) := by
  rw [dirichletSimplexPDFReal_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hw_pos, hw_sum⟩ h

/-- `ProbabilityTheory.dirichletSimplexPDFReal` vanishes outside the open standard simplex. -/
@[simp]
theorem dirichletSimplexPDFReal_of_notMem {d : ℕ} (α : Fin d → ℕ) {w : Fin d → ℝ}
    (hw : ¬((∀ i, 0 < w i) ∧ ∑ i, w i = 1)) : dirichletSimplexPDFReal α w = 0 := by
  rw [dirichletSimplexPDFReal_def]; split_ifs; rfl

/-- `ProbabilityTheory.dirichletSimplexPDFReal` is everywhere nonnegative. -/
theorem dirichletSimplexPDFReal_nonneg {d : ℕ} (α : Fin d → ℕ) (w : Fin d → ℝ) :
    0 ≤ dirichletSimplexPDFReal α w := by
  classical
  rw [dirichletSimplexPDFReal_def]
  split_ifs with hw
  · exact mul_nonneg (div_nonneg
      (Real.Gamma_nonneg_of_nonneg (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _))
      (Finset.prod_nonneg fun i _ ↦ Real.Gamma_nonneg_of_nonneg (Nat.cast_nonneg _)))
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hw.1 i).le _)
  · exact le_rfl

/-- `ProbabilityTheory.dirichletSimplexPDFReal α` is measurable on `Fin d → ℝ`. -/
@[fun_prop]
theorem measurable_dirichletSimplexPDFReal {d : ℕ} (α : Fin d → ℕ) :
    Measurable (dirichletSimplexPDFReal α) := by
  classical
  have hs : MeasurableSet {w : Fin d → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i = 1} := by
    rw [Set.ofPred_and, Set.ofPred_forall]
    refine (MeasurableSet.iInter fun i ↦
      measurableSet_lt measurable_const (measurable_pi_apply i)).inter ?_
    exact (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i)
      continuous_const).measurableSet
  refine Measurable.ite hs ?_ measurable_const
  exact measurable_const.mul
    (Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply i).pow_const _)

/-- For `d = 2` and any vector `w : Fin 2 → ℝ` with `w 0 + w 1 = 1`,
`ProbabilityTheory.dirichletSimplexPDFReal α w` equals `ProbabilityTheory.betaPDFReal` at
`(α 0, α 1)` evaluated at `w 0`. -/
theorem dirichletSimplexPDFReal_finTwo_of_sum_eq_one (α : Fin 2 → ℕ) {w : Fin 2 → ℝ}
    (hw : w 0 + w 1 = 1) :
    dirichletSimplexPDFReal α w = betaPDFReal (α 0 : ℝ) (α 1 : ℝ) (w 0) := by
  by_cases hα : ∀ i, 1 ≤ α i
  · by_cases hw0 : 0 < w 0 ∧ w 0 < 1
    · have hpos : ∀ i : Fin 2, 0 < w i := Fin.forall_fin_two.mpr ⟨hw0.1, by linarith⟩
      have hsum : ∑ i : Fin 2, w i = 1 := by simpa [Fin.sum_univ_two] using hw
      rw [dirichletSimplexPDFReal_of_mem α hpos hsum, betaPDFReal]
      split_ifs
      simp only [Fin.sum_univ_two, Fin.prod_univ_two]
      rw [beta, one_div_div, ← Real.rpow_natCast (w 0), ← Real.rpow_natCast (w 1),
        Nat.cast_sub (hα 0), Nat.cast_sub (hα 1), Nat.cast_one, show w 1 = 1 - w 0 by linarith]
      ring
    · have hnot : ¬((∀ i : Fin 2, 0 < w i) ∧ ∑ i : Fin 2, w i = 1) :=
        fun ⟨hpos, _⟩ ↦ hw0 ⟨hpos 0, by linarith [hpos 1]⟩
      rw [dirichletSimplexPDFReal_of_notMem α hnot, betaPDFReal]
      split_ifs
      rfl
  · have hzero_prod : (∏ i : Fin 2, Real.Gamma (α i : ℝ)) = 0 := by
      simp only [Fin.prod_univ_two]
      have : α 0 = 0 ∨ α 1 = 0 := by
        by_contra hne; push Not at hne
        exact hα (Fin.forall_fin_two.mpr ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne.1),
          Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne.2)⟩)
      rcases this with h | h <;> simp [h]
    have hbeta_zero : beta (α 0 : ℝ) (α 1 : ℝ) = 0 := by
      have hprod' : Real.Gamma (α 0 : ℝ) * Real.Gamma (α 1 : ℝ) = 0 := by
        simpa [Fin.prod_univ_two] using hzero_prod
      rw [beta, hprod', zero_div]
    by_cases hmem : (∀ i : Fin 2, 0 < w i) ∧ ∑ i : Fin 2, w i = 1
    · rw [dirichletSimplexPDFReal_of_mem α hmem.1 hmem.2, hzero_prod, div_zero, zero_mul]
      simp [betaPDFReal, hbeta_zero]
    · rw [dirichletSimplexPDFReal_of_notMem α hmem]
      simp [betaPDFReal, hbeta_zero]

/-- In two dimensions, `ProbabilityTheory.dirichletSimplexPDFReal α ![x, 1 - x]` equals
`ProbabilityTheory.betaPDFReal (α 0 : ℝ) (α 1 : ℝ) x` for every real `x`. -/
theorem dirichletSimplexPDFReal_finTwo_cons (α : Fin 2 → ℕ) (x : ℝ) :
    dirichletSimplexPDFReal α ![x, 1 - x] = betaPDFReal (α 0 : ℝ) (α 1 : ℝ) x := by
  simpa using dirichletSimplexPDFReal_finTwo_of_sum_eq_one α (w := ![x, 1 - x]) (by simp)

end DirichletSimplex

/-! ### 3. Bernstein–Dirichlet mixture angular measure and moment characterization -/

section BernsteinAngular

/-- The Bernstein–Dirichlet mixture angular measure on `Fin d → ℝ` of total degree `J` with
weight vector `v : PosMultiIndex d J → ℝ`. -/
def bernsteinAngularMeasure {d J : ℕ} (v : PosMultiIndex d J → ℝ) : Measure (Fin d → ℝ) :=
  ∑ α : PosMultiIndex d J, ENNReal.ofReal (v α) • dirichletSimplexMeasure α.1

/-- Unfolding formula for `ProbabilityTheory.bernsteinAngularMeasure`. -/
theorem bernsteinAngularMeasure_def {d J : ℕ} (v : PosMultiIndex d J → ℝ) :
    bernsteinAngularMeasure v =
      ∑ α : PosMultiIndex d J, ENNReal.ofReal (v α) • dirichletSimplexMeasure α.1 := rfl

/-- The real-valued Bernstein–Dirichlet angular mixture density on `Fin d → ℝ`. -/
def bernsteinAngularPDF {d J : ℕ} (v : PosMultiIndex d J → ℝ) (w : Fin d → ℝ) : ℝ :=
  ∑ α : PosMultiIndex d J, v α * dirichletSimplexPDFReal α.1 w

/-- Unfolding formula for `ProbabilityTheory.bernsteinAngularPDF`. -/
theorem bernsteinAngularPDF_def {d J : ℕ} (v : PosMultiIndex d J → ℝ) (w : Fin d → ℝ) :
    bernsteinAngularPDF v w = ∑ α : PosMultiIndex d J, v α * dirichletSimplexPDFReal α.1 w := rfl

/-- `ProbabilityTheory.bernsteinAngularPDF` vanishes outside the open standard simplex. -/
@[simp]
theorem bernsteinAngularPDF_of_notMem {d J : ℕ} (v : PosMultiIndex d J → ℝ) {w : Fin d → ℝ}
    (hw : ¬((∀ i, 0 < w i) ∧ ∑ i, w i = 1)) : bernsteinAngularPDF v w = 0 := by
  simp [bernsteinAngularPDF_def, dirichletSimplexPDFReal_of_notMem _ hw]

/-- `ProbabilityTheory.bernsteinAngularPDF` is nonnegative whenever all mixture weights are
nonnegative. -/
theorem bernsteinAngularPDF_nonneg {d J : ℕ} {v : PosMultiIndex d J → ℝ}
    (hv : ∀ α, 0 ≤ v α) (w : Fin d → ℝ) : 0 ≤ bernsteinAngularPDF v w :=
  Finset.sum_nonneg fun α _ ↦ mul_nonneg (hv α) (dirichletSimplexPDFReal_nonneg α.1 w)

/-- `ProbabilityTheory.bernsteinAngularPDF v` is measurable on `Fin d → ℝ`. -/
@[fun_prop]
theorem measurable_bernsteinAngularPDF {d J : ℕ} (v : PosMultiIndex d J → ℝ) :
    Measurable (bernsteinAngularPDF v) := by
  rw [show bernsteinAngularPDF v = fun w ↦ ∑ α : PosMultiIndex d J,
      v α * dirichletSimplexPDFReal α.1 w from rfl]
  exact Finset.measurable_sum _ fun α _ ↦
    measurable_const.mul (measurable_dirichletSimplexPDFReal α.1)

/-- In dimension `2`, evaluating `ProbabilityTheory.bernsteinAngularPDF v` at `![x, 1 - x]` gives
a finite mixture of Beta densities. -/
theorem bernsteinAngularPDF_finTwo_cons {J : ℕ} (v : PosMultiIndex 2 J → ℝ) (x : ℝ) :
    bernsteinAngularPDF v ![x, 1 - x] =
      ∑ α : PosMultiIndex 2 J, v α * betaPDFReal (α.1 0 : ℝ) (α.1 1 : ℝ) x := by
  simp [bernsteinAngularPDF_def, dirichletSimplexPDFReal_finTwo_cons]

/-- The Hanson–de Carvalho–Chen angular weight condition in dimension `d` and degree `J`: weights
`v : PosMultiIndex d J → ℝ` are nonnegative, sum to `1`, and satisfy the marginal moment condition
`∑ i ∈ Icc 1 (J - d + 1), i * ∑_{α_j = i} v α = J / d` for every coordinate `j : Fin d`. -/
def IsBernsteinAngularWeights {d J : ℕ} (v : PosMultiIndex d J → ℝ) : Prop :=
  (∀ α, 0 ≤ v α) ∧ (∑ α, v α = 1) ∧
    ∀ j : Fin d,
      ∑ i ∈ Finset.Icc 1 (J - d + 1),
        (i : ℝ) * ∑ α : PosMultiIndex d J with α.1 j = i, v α = (J : ℝ) / (d : ℝ)

/-- Unfolding formula for `ProbabilityTheory.IsBernsteinAngularWeights`. -/
theorem isBernsteinAngularWeights_def {d J : ℕ} (v : PosMultiIndex d J → ℝ) :
    IsBernsteinAngularWeights v =
      ((∀ α, 0 ≤ v α) ∧ (∑ α, v α = 1) ∧
        ∀ j : Fin d,
          ∑ i ∈ Finset.Icc 1 (J - d + 1),
            (i : ℝ) * ∑ α : PosMultiIndex d J with α.1 j = i, v α = (J : ℝ) / (d : ℝ)) := rfl

/-- Characterization of `ProbabilityTheory.IsBernsteinAngularWeights`. -/
@[simp, grind =]
theorem isBernsteinAngularWeights_iff {d J : ℕ} {v : PosMultiIndex d J → ℝ} :
    IsBernsteinAngularWeights v ↔
      (∀ α, 0 ≤ v α) ∧ (∑ α, v α = 1) ∧
        ∀ j : Fin d,
          ∑ i ∈ Finset.Icc 1 (J - d + 1),
            (i : ℝ) * ∑ α : PosMultiIndex d J with α.1 j = i, v α = (J : ℝ) / (d : ℝ) := Iff.rfl

/-- Pointwise nonnegativity of weights satisfying `IsBernsteinAngularWeights`. -/
theorem IsBernsteinAngularWeights.nonneg {d J : ℕ} {v : PosMultiIndex d J → ℝ}
    (hv : IsBernsteinAngularWeights v) (α : PosMultiIndex d J) : 0 ≤ v α := hv.1 α

/-- Unit sum of weights satisfying `IsBernsteinAngularWeights`. -/
theorem IsBernsteinAngularWeights.sum_eq_one {d J : ℕ} {v : PosMultiIndex d J → ℝ}
    (hv : IsBernsteinAngularWeights v) : ∑ α, v α = 1 := hv.2.1

/-- Marginal moment identity for weights satisfying `IsBernsteinAngularWeights`. -/
theorem IsBernsteinAngularWeights.moment_eq {d J : ℕ} {v : PosMultiIndex d J → ℝ}
    (hv : IsBernsteinAngularWeights v) (j : Fin d) :
    ∑ i ∈ Finset.Icc 1 (J - d + 1),
      (i : ℝ) * ∑ α : PosMultiIndex d J with α.1 j = i, v α = (J : ℝ) / (d : ℝ) := hv.2.2 j

/-- Under any `ProbabilityTheory.bernsteinAngularMeasure v`, vectors almost surely lie in the
standard simplex `Convexity.StdSimplex ℝ (Fin d)`. -/
theorem ae_mem_stdSimplex_bernsteinAngularMeasure {d J : ℕ} (v : PosMultiIndex d J → ℝ) :
    ∀ᵐ w ∂bernsteinAngularMeasure v,
      w ∈ Set.range (fun p : StdSimplex ℝ (Fin d) ↦ (p.weights : Fin d → ℝ)) := by
  rw [bernsteinAngularMeasure_def, ae_finsetSum_measure_iff]
  exact fun α _ ↦ Measure.ae_smul_measure (ae_mem_stdSimplex_dirichletSimplexMeasure α.1) _

private lemma bernsteinAngularMeasure_univ_of_nonneg {d J : ℕ} [NeZero d]
    {v : PosMultiIndex d J → ℝ} (hv : ∀ α, 0 ≤ v α) :
    bernsteinAngularMeasure v Set.univ = ENNReal.ofReal (∑ α, v α) := by
  rw [bernsteinAngularMeasure_def, sum_apply]
  have hterm : ∀ α : PosMultiIndex d J,
      (ENNReal.ofReal (v α) • dirichletSimplexMeasure α.1) Set.univ = ENNReal.ofReal (v α) := by
    intro α
    have : IsProbabilityMeasure (dirichletSimplexMeasure α.1) :=
      isProbabilityMeasure_dirichletSimplexMeasure α.2.1
    simp [smul_apply, smul_eq_mul, measure_univ]
  simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg (fun α _ ↦ hv α)]

private lemma fiberwise_mul_eq_sum {d J : ℕ} (v : PosMultiIndex d J → ℝ) (j : Fin d) :
    ∑ i ∈ Finset.Icc 1 (J - d + 1),
        (i : ℝ) * ∑ α : PosMultiIndex d J with α.1 j = i, v α =
      ∑ α : PosMultiIndex d J, (α.1 j : ℝ) * v α := by
  calc
    ∑ i ∈ Finset.Icc 1 (J - d + 1),
        (i : ℝ) * ∑ α : PosMultiIndex d J with α.1 j = i, v α
        = ∑ i ∈ Finset.Icc 1 (J - d + 1),
            ∑ α ∈ Finset.univ.filter (fun α : PosMultiIndex d J ↦ α.1 j = i),
              (α.1 j : ℝ) * v α := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun α hα ↦ by rw [(Finset.mem_filter.mp hα).2]
    _ = ∑ α : PosMultiIndex d J, (α.1 j : ℝ) * v α :=
          Finset.sum_fiberwise_of_maps_to
            (fun α _ ↦ posMultiIndex_mem_Icc α j) (fun α ↦ (α.1 j : ℝ) * v α)

private lemma integral_eval_bernsteinAngularMeasure_of_nonneg {d J : ℕ} [NeZero d]
    {v : PosMultiIndex d J → ℝ} (hv : ∀ α, 0 ≤ v α) (j : Fin d) :
    ∫ w, w j ∂bernsteinAngularMeasure v =
      (∑ i ∈ Finset.Icc 1 (J - d + 1),
        (i : ℝ) * ∑ α : PosMultiIndex d J with α.1 j = i, v α) / (J : ℝ) := by
  have hint : ∀ α ∈ (Finset.univ : Finset (PosMultiIndex d J)),
      Integrable (fun w : Fin d → ℝ ↦ w j) (ENNReal.ofReal (v α) • dirichletSimplexMeasure α.1) :=
    fun α _ ↦ (integrable_eval_dirichletSimplexMeasure α.1 j).smul_measure ENNReal.ofReal_ne_top
  rw [bernsteinAngularMeasure_def, integral_finsetSum_measure hint]
  have hterm : ∀ α : PosMultiIndex d J,
      ∫ w, w j ∂(ENNReal.ofReal (v α) • dirichletSimplexMeasure α.1) =
        v α * ((α.1 j : ℝ) / (J : ℝ)) := fun α ↦ by
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hv α),
      integral_eval_dirichletSimplexMeasure α.2.1 j, sum_posMultiIndex_cast α]
  simp_rw [hterm]
  rw [fiberwise_mul_eq_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun α _ ↦ by ring

/-- **Hanson–de Carvalho–Chen Exact Equivalence Theorem**: for `d > 0` and `d ≤ J`, a weight vector
`v : PosMultiIndex d J → ℝ` satisfies `IsBernsteinAngularWeights v` if and only if
`bernsteinAngularMeasure v` is a probability measure supported on the standard simplex, all weights
are nonnegative, and every coordinate has equal expectation `1 / d`. -/
theorem isBernsteinAngularWeights_iff_bernsteinAngularMeasure {d J : ℕ} [NeZero d]
    (hdJ : d ≤ J) {v : PosMultiIndex d J → ℝ} :
    IsBernsteinAngularWeights v ↔
      IsProbabilityMeasure (bernsteinAngularMeasure v) ∧
        (∀ᵐ w ∂bernsteinAngularMeasure v,
          w ∈ Set.range (fun p : StdSimplex ℝ (Fin d) ↦ (p.weights : Fin d → ℝ))) ∧
        (∀ α, 0 ≤ v α) ∧
        ∀ j : Fin d, ∫ w, w j ∂bernsteinAngularMeasure v = (d : ℝ)⁻¹ := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (NeZero.pos d) hdJ)
  constructor
  · intro hv
    have hprob : IsProbabilityMeasure (bernsteinAngularMeasure v) :=
      ⟨by rw [bernsteinAngularMeasure_univ_of_nonneg hv.nonneg, hv.sum_eq_one, ENNReal.ofReal_one]⟩
    refine ⟨hprob, ae_mem_stdSimplex_bernsteinAngularMeasure v, hv.nonneg, fun j ↦ ?_⟩
    rw [integral_eval_bernsteinAngularMeasure_of_nonneg hv.nonneg j, hv.moment_eq j,
      div_div_cancel_left₀ hJ_pos.ne']
  · rintro ⟨hprob, -, hv_nonneg, hmean⟩
    refine ⟨hv_nonneg, ?_, fun j ↦ ?_⟩
    · have huniv : bernsteinAngularMeasure v Set.univ = 1 := measure_univ
      rw [bernsteinAngularMeasure_univ_of_nonneg hv_nonneg] at huniv
      exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun α _ ↦ hv_nonneg α)
        zero_le_one).mp (by simpa using huniv)
    · have hj := hmean j
      rw [integral_eval_bernsteinAngularMeasure_of_nonneg hv_nonneg j] at hj
      calc
        ∑ i ∈ Finset.Icc 1 (J - d + 1),
            (i : ℝ) * ∑ α : PosMultiIndex d J with α.1 j = i, v α
            = ((∑ i ∈ Finset.Icc 1 (J - d + 1),
                (i : ℝ) * ∑ α : PosMultiIndex d J with α.1 j = i, v α) / (J : ℝ)) *
                (J : ℝ) := (div_mul_cancel₀ _ hJ_pos.ne').symm
        _ = (d : ℝ)⁻¹ * (J : ℝ) := by rw [hj]
        _ = (J : ℝ) / (d : ℝ) := by rw [mul_comm, div_eq_mul_inv]

private lemma integrable_betaPDFReal_unit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (betaPDFReal a b) := by
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (betaMeasure a b) := by
    have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
    exact integrable_const 1
  rw [TauCeti.Probability.integrable_betaMeasure_iff ha hb] at h1
  simpa only [smul_eq_mul, mul_one] using h1

private lemma integrable_mul_betaPDFReal_unit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ x * betaPDFReal a b x) := by
  have hx : Integrable (fun x : ℝ ↦ x) (betaMeasure a b) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_betaMeasure ha hb 1
  rw [TauCeti.Probability.integrable_betaMeasure_iff ha hb] at hx
  simpa only [smul_eq_mul, mul_comm] using hx

private lemma intervalIntegral_betaPDFReal_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ w in (0 : ℝ)..1, betaPDFReal a b w = 1 := by
  have hind : (Ioc (0 : ℝ) 1).indicator (betaPDFReal a b) = betaPDFReal a b := by
    ext x
    by_cases hx : x ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, betaPDFReal]
      split_ifs with hmem
      · exact absurd ⟨hmem.1, hmem.2.le⟩ hx
      · rfl
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc, hind]
  have htr := TauCeti.Probability.integral_betaMeasure_eq ha hb (fun _ : ℝ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at htr
  exact htr.symm

private lemma intervalIntegral_mul_betaPDFReal_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ w in (0 : ℝ)..1, w * betaPDFReal a b w = a / (a + b) := by
  have hind : (Ioc (0 : ℝ) 1).indicator (fun w ↦ w * betaPDFReal a b w) =
      fun w ↦ w * betaPDFReal a b w := by
    ext x
    by_cases hx : x ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, betaPDFReal]
      split_ifs with hmem
      · exact absurd ⟨hmem.1, hmem.2.le⟩ hx
      · simp
  rw [intervalIntegral.integral_of_le zero_le_one,
    ← integral_indicator measurableSet_Ioc, hind]
  have htr := TauCeti.Probability.integral_betaMeasure_eq ha hb (fun w : ℝ ↦ w)
  simp only [smul_eq_mul, mul_comm (betaPDFReal a b _)] at htr
  rw [← htr, TauCeti.Probability.integral_id_betaMeasure ha hb]

/-- In dimension `d = 2`, the Bernstein–Dirichlet angular density of valid weights integrates to `1`
over `[0, 1]`. -/
theorem intervalIntegral_bernsteinAngularPDF_finTwo {J : ℕ} {v : PosMultiIndex 2 J → ℝ}
    (hv : IsBernsteinAngularWeights v) :
    ∫ w in (0 : ℝ)..1, bernsteinAngularPDF v ![w, 1 - w] = 1 := by
  simp_rw [bernsteinAngularPDF_finTwo_cons]
  have hint : ∀ α ∈ (Finset.univ : Finset (PosMultiIndex 2 J)),
      IntervalIntegrable (fun w : ℝ ↦ v α * betaPDFReal (α.1 0 : ℝ) (α.1 1 : ℝ) w)
        volume 0 1 := fun α _ ↦
    ((integrable_betaPDFReal_unit (Nat.cast_pos.mpr (α.2.1 0))
      (Nat.cast_pos.mpr (α.2.1 1))).intervalIntegrable).const_mul (v α)
  rw [intervalIntegral.integral_finsetSum hint]
  have hterm : ∀ α : PosMultiIndex 2 J,
      (∫ w in (0 : ℝ)..1, v α * betaPDFReal (α.1 0 : ℝ) (α.1 1 : ℝ) w) = v α := fun α ↦ by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_betaPDFReal_eq_one (Nat.cast_pos.mpr (α.2.1 0))
        (Nat.cast_pos.mpr (α.2.1 1)), mul_one]
  simp_rw [hterm]
  exact hv.sum_eq_one

/-- In dimension `d = 2` with `J ≥ 2`, the first moment `∫ w in 0..1, w * bernsteinAngularPDF v
![w, 1 - w]` of valid Bernstein angular weights equals `1 / 2`. -/
theorem intervalIntegral_mul_bernsteinAngularPDF_finTwo {J : ℕ} (hJ : 2 ≤ J)
    {v : PosMultiIndex 2 J → ℝ} (hv : IsBernsteinAngularWeights v) :
    ∫ w in (0 : ℝ)..1, w * bernsteinAngularPDF v ![w, 1 - w] = 1 / 2 := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by positivity
  simp_rw [bernsteinAngularPDF_finTwo_cons, Finset.mul_sum]
  have hint : ∀ α ∈ (Finset.univ : Finset (PosMultiIndex 2 J)),
      IntervalIntegrable (fun w : ℝ ↦ w * (v α * betaPDFReal (α.1 0 : ℝ) (α.1 1 : ℝ) w))
        volume 0 1 := fun α _ ↦ by
    have heq : (fun w : ℝ ↦ w * (v α * betaPDFReal (α.1 0 : ℝ) (α.1 1 : ℝ) w)) =
        fun w : ℝ ↦ v α * (w * betaPDFReal (α.1 0 : ℝ) (α.1 1 : ℝ) w) := by funext w; ring
    rw [heq]
    exact ((integrable_mul_betaPDFReal_unit (Nat.cast_pos.mpr (α.2.1 0))
      (Nat.cast_pos.mpr (α.2.1 1))).intervalIntegrable).const_mul (v α)
  rw [intervalIntegral.integral_finsetSum hint]
  have hterm : ∀ α : PosMultiIndex 2 J,
      (∫ w in (0 : ℝ)..1, w * (v α * betaPDFReal (α.1 0 : ℝ) (α.1 1 : ℝ) w)) =
        (α.1 0 : ℝ) * v α / (J : ℝ) := fun α ↦ by
    have hab : (α.1 0 : ℝ) + (α.1 1 : ℝ) = (J : ℝ) := by
      have hs : α.1 0 + α.1 1 = J := by simpa [Fin.sum_univ_two] using α.2.2
      exact_mod_cast hs
    have heq : (fun w : ℝ ↦ w * (v α * betaPDFReal (α.1 0 : ℝ) (α.1 1 : ℝ) w)) =
        fun w : ℝ ↦ v α * (w * betaPDFReal (α.1 0 : ℝ) (α.1 1 : ℝ) w) := by funext w; ring
    rw [heq, intervalIntegral.integral_const_mul,
      intervalIntegral_mul_betaPDFReal_eq (Nat.cast_pos.mpr (α.2.1 0))
        (Nat.cast_pos.mpr (α.2.1 1)), hab]
    ring
  simp_rw [hterm, ← Finset.sum_div, ← fiberwise_mul_eq_sum v 0, hv.moment_eq 0]
  field_simp
  norm_num

/-- Valid Bernstein angular weights in dimension `d` and degree `J` automatically force `d ≤ J`
(since `PosMultiIndex d J` must be nonempty for the weights to sum to `1`). -/
theorem IsBernsteinAngularWeights.dim_le_deg {d J : ℕ} {v : PosMultiIndex d J → ℝ}
    (hv : IsBernsteinAngularWeights v) : d ≤ J := by
  by_contra hlt
  have hempty : IsEmpty (PosMultiIndex d J) := ⟨fun α ↦ by
    have hle : d ≤ ∑ i : Fin d, α.1 i :=
      calc
        d = ∑ _i : Fin d, 1 := by simp
        _ ≤ ∑ i : Fin d, α.1 i := Finset.sum_le_sum fun i _ ↦ α.2.1 i
    omega⟩
  have hs := hv.sum_eq_one
  simp [Finset.univ_eq_empty] at hs

/-- Bundled `AngularMeasure d` determined by valid Hanson–de Carvalho–Chen Bernstein weights
`v : PosMultiIndex d J → ℝ` (`[NeZero d]`). -/
def bernsteinAngular {d J : ℕ} [NeZero d] {v : PosMultiIndex d J → ℝ}
    (hv : IsBernsteinAngularWeights v) : AngularMeasure d where
  measure := bernsteinAngularMeasure v
  isAngularMeasure := by
    have heq := (isBernsteinAngularWeights_iff_bernsteinAngularMeasure hv.dim_le_deg).mp hv
    refine @IsAngularMeasure.mk d (bernsteinAngularMeasure v) heq.1 ?_ heq.2.2.2
    exact heq.2.1.mono fun w ⟨p, hp⟩ ↦ mem_simplexSet_iff.mpr
      ⟨fun i ↦ hp ▸ p.weights_nonneg i, by simp [← hp]⟩

/-- Underlying measure of `ProbabilityTheory.bernsteinAngular`. -/
@[simp]
theorem measure_bernsteinAngular {d J : ℕ} [NeZero d] {v : PosMultiIndex d J → ℝ}
    (hv : IsBernsteinAngularWeights v) :
    (bernsteinAngular hv).measure = bernsteinAngularMeasure v := rfl

private lemma dirichletSimplexMeasure_finTwo_eq_map_beta (α : Fin 2 → ℕ)
    (hα : ∀ i, 1 ≤ α i) :
    dirichletSimplexMeasure α =
      (betaMeasure (α 0 : ℝ) (α 1 : ℝ)).map (fun w : ℝ ↦ ![w, 1 - w]) := by
  have hφ : Measurable (fun w : ℝ ↦ ![w, 1 - w]) :=
    measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop
  have hproj : (fun w : Fin 2 → ℝ ↦ ![w 0, 1 - w 0]) =ᵐ[dirichletSimplexMeasure α] id := by
    filter_upwards [ae_sum_eq_one_dirichletSimplexMeasure α] with w hw
    rw [Fin.sum_univ_two] at hw
    ext i
    fin_cases i
    · simp
    · simp; linarith
  have hmap : (dirichletSimplexMeasure α).map (fun w : Fin 2 → ℝ ↦ w 0) =
      betaMeasure (α 0 : ℝ) (α 1 : ℝ) := by
    rw [dirichletSimplexMeasure_def, Measure.map_map (measurable_pi_apply 0)
      (EuclideanSpace.equiv (Fin 2) ℝ).continuous.measurable]
    exact TauCeti.Probability.map_eval_zero_dirichletMeasure_fin_two
      (fun i ↦ Nat.cast_pos.mpr (hα i))
  calc
    dirichletSimplexMeasure α = (dirichletSimplexMeasure α).map id := Measure.map_id.symm
    _ = (dirichletSimplexMeasure α).map (fun w : Fin 2 → ℝ ↦ ![w 0, 1 - w 0]) :=
        Measure.map_congr hproj.symm
    _ = ((dirichletSimplexMeasure α).map (fun w : Fin 2 → ℝ ↦ w 0)).map
          (fun w : ℝ ↦ ![w, 1 - w]) :=
        (Measure.map_map hφ (measurable_pi_apply 0)).symm
    _ = (betaMeasure (α 0 : ℝ) (α 1 : ℝ)).map (fun w : ℝ ↦ ![w, 1 - w]) := by rw [hmap]

/-- In dimension `2`, `ProbabilityTheory.bernsteinAngular hv` coincides identically with
`ProbabilityTheory.ofBivariateDensityAngularMeasure` applied to the Bernstein–Beta mixture density
`w ↦ bernsteinAngularPDF v ![w, 1 - w]`. -/
theorem bernsteinAngular_finTwo_eq_ofBivariateDensityAngularMeasure {J : ℕ}
    {v : PosMultiIndex 2 J → ℝ} (hv : IsBernsteinAngularWeights v) :
    bernsteinAngular hv =
      ofBivariateDensityAngularMeasure (fun w : ℝ ↦ bernsteinAngularPDF v ![w, 1 - w])
        ((measurable_bernsteinAngularPDF v).comp
          (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop))
        (fun w _ ↦ bernsteinAngularPDF_nonneg hv.nonneg ![w, 1 - w])
        (by
          rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le
            zero_le_one]
          exact intervalIntegral_bernsteinAngularPDF_finTwo hv)
        (by
          rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le
            zero_le_one]
          exact intervalIntegral_mul_bernsteinAngularPDF_finTwo hv.dim_le_deg hv) := by
  let φ : ℝ → Fin 2 → ℝ := fun w ↦ ![w, 1 - w]
  have hφ : Measurable φ := measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop
  ext1
  rw [measure_bernsteinAngular, measure_ofBivariateDensityAngularMeasure]
  refine Measure.ext fun s hs ↦ ?_
  rw [bernsteinAngularMeasure_def, sum_apply,
    Measure.map_apply hφ hs, withDensity_apply _ (hφ hs)]
  have hterm : ∀ α : PosMultiIndex 2 J,
      (ENNReal.ofReal (v α) • dirichletSimplexMeasure α.1) s =
        ∫⁻ w in φ ⁻¹' s, ENNReal.ofReal (v α) * betaPDF (α.1 0 : ℝ) (α.1 1 : ℝ) w ∂volume := by
    intro α
    have hbm : Measurable (betaPDF (α.1 0 : ℝ) (α.1 1 : ℝ)) :=
      (measurable_betaPDFReal _ _).ennreal_ofReal
    rw [smul_apply, smul_eq_mul, dirichletSimplexMeasure_finTwo_eq_map_beta α.1 α.2.1,
      Measure.map_apply hφ hs, betaMeasure, withDensity_apply _ (hφ hs),
      ← lintegral_const_mul _ hbm]
  simp_rw [hterm]
  rw [← lintegral_finsetSum _ fun α _ ↦
    ((measurable_betaPDFReal _ _).ennreal_ofReal :
      Measurable (betaPDF (α.1 0 : ℝ) (α.1 1 : ℝ))).const_mul _]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  have hnull : ({(0 : ℝ), 1} : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    exact (Set.toFinite {(0 : ℝ), 1}).countable.measure_zero volume
  filter_upwards [hnull] with w hw
  have hw0 : w ≠ 0 := fun h ↦ hw (Or.inl h)
  have hw1 : w ≠ 1 := fun h ↦ hw (Or.inr h)
  by_cases hIoo : w ∈ Set.Ioo (0 : ℝ) 1
  · have hIcc : w ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hIoo
    rw [ite_eq_left hIcc, bernsteinAngularPDF_finTwo_cons,
      ENNReal.ofReal_sum_of_nonneg fun α _ ↦ mul_nonneg (hv.nonneg α)
        (betaPDFReal_pos hIoo.1 hIoo.2 (Nat.cast_pos.mpr (α.2.1 0))
          (Nat.cast_pos.mpr (α.2.1 1))).le]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [betaPDF, ENNReal.ofReal_mul (hv.nonneg α)]
  · have hIcc : w ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ hIoo
      ⟨lt_of_le_of_ne h.1 hw0.symm, lt_of_le_of_ne h.2 hw1⟩
    rw [ite_eq_right hIcc, ENNReal.ofReal_zero]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [betaPDF, betaPDFReal, ite_eq_right (by simpa [Set.mem_Ioo] using hIoo),
      ENNReal.ofReal_zero, mul_zero]

end BernsteinAngular

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma sum_filter_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (p : A → Prop) [DecidablePred p] (f : A → ℝ) :
    (∑ a : A with p a, f a) = ∑ b : B, if p (e.symm b) then f (e.symm b) else 0 := by
  rw [Finset.sum_filter, ← e.symm.sum_comp]

/-- Explicit non-uniform positive weight vector for `d = 2, J = 4`, assigning weights
`(1/4, 1/2, 1/4)` to `(1, 3), (2, 2), (3, 1)`. -/
def bernsteinWeightsFinTwoFour (α : PosMultiIndex 2 4) : ℝ :=
  if α.1 0 = 2 then 1 / 2 else 1 / 4

/-- Unfolding formula for `ProbabilityTheory.bernsteinWeightsFinTwoFour`. -/
theorem bernsteinWeightsFinTwoFour_def (α : PosMultiIndex 2 4) :
    bernsteinWeightsFinTwoFour α = if α.1 0 = 2 then 1 / 2 else 1 / 4 := rfl

/-- Strict positivity of `ProbabilityTheory.bernsteinWeightsFinTwoFour`. -/
theorem bernsteinWeightsFinTwoFour_pos (α : PosMultiIndex 2 4) :
    0 < bernsteinWeightsFinTwoFour α := by
  rw [bernsteinWeightsFinTwoFour_def]; split_ifs <;> norm_num

/-- `ProbabilityTheory.bernsteinWeightsFinTwoFour` evaluates to `1 / 4, 1 / 2, 1 / 4` at
`(1, 3), (2, 2), (3, 1)`, and is therefore non-uniform on `PosMultiIndex 2 4`. -/
theorem bernsteinWeightsFinTwoFour_nonuniform :
    ∃ α β : PosMultiIndex 2 4, bernsteinWeightsFinTwoFour α ≠ bernsteinWeightsFinTwoFour β := by
  refine ⟨⟨![1, 3], Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, by simp [Fin.sum_univ_two]⟩,
    ⟨![2, 2], Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, by simp [Fin.sum_univ_two]⟩, ?_⟩
  norm_num [bernsteinWeightsFinTwoFour_def]

/-- Exact values of `ProbabilityTheory.bernsteinWeightsFinTwoFour` on `(1, 3)`, `(2, 2)`, and
`(3, 1)`. -/
theorem bernsteinWeightsFinTwoFour_values :
    bernsteinWeightsFinTwoFour
        ⟨![1, 3], Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, by simp [Fin.sum_univ_two]⟩ = 1 / 4 ∧
      bernsteinWeightsFinTwoFour
        ⟨![2, 2], Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, by simp [Fin.sum_univ_two]⟩ = 1 / 2 ∧
      bernsteinWeightsFinTwoFour
        ⟨![3, 1], Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, by simp [Fin.sum_univ_two]⟩ =
        1 / 4 := by
  norm_num [bernsteinWeightsFinTwoFour_def]

/-- `ProbabilityTheory.bernsteinWeightsFinTwoFour` satisfies `IsBernsteinAngularWeights`. -/
theorem isBernsteinAngularWeights_bernsteinWeightsFinTwoFour :
    IsBernsteinAngularWeights bernsteinWeightsFinTwoFour := by
  let e := posMultiIndexFinTwoEquiv (J := 4) (by omega)
  refine ⟨fun α ↦ (bernsteinWeightsFinTwoFour_pos α).le, ?_, fun j ↦ ?_⟩
  · rw [← e.symm.sum_comp, Fin.sum_univ_three]
    norm_num [bernsteinWeightsFinTwoFour_def, e]
  · rw [show Finset.Icc 1 (4 - 2 + 1) = ({1, 2, 3} : Finset ℕ) from by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    simp_rw [sum_filter_equiv e (fun α ↦ α.1 j = _) bernsteinWeightsFinTwoFour]
    simp only [bernsteinWeightsFinTwoFour_def, e, posMultiIndexFinTwoEquiv_symm_apply]
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Nat.reduceSub, Fin.sum_univ_three] <;>
      norm_num

private def posMultiIndexFinThreeFourEquiv : PosMultiIndex 3 4 ≃ Fin 3 where
  toFun α := if α.1 0 = 2 then 0 else if α.1 1 = 2 then 1 else 2
  invFun k := ⟨fun i : Fin 3 ↦ if i = k then 2 else 1,
    fun i ↦ by dsimp only; split_ifs <;> omega,
    by fin_cases k <;> simp [Fin.sum_univ_three]⟩
  left_inv α := by
    ext i
    have h0 := α.2.1 0; have h1 := α.2.1 1; have h2 := α.2.1 2
    have hs : α.1 0 + α.1 1 + α.1 2 = 4 := by
      simpa [Fin.sum_univ_three, add_assoc] using α.2.2
    fin_cases i <;> simp <;> split_ifs <;> omega
  right_inv k := by fin_cases k <;> simp

/-- Explicit uniform weight vector `1 / 3` on `PosMultiIndex 3 4`, supported on
`(2, 1, 1), (1, 2, 1), (1, 1, 2)`. -/
def bernsteinWeightsFinThreeFour : PosMultiIndex 3 4 → ℝ := fun _ ↦ 1 / 3

/-- Unfolding formula for `ProbabilityTheory.bernsteinWeightsFinThreeFour`. -/
theorem bernsteinWeightsFinThreeFour_def (α : PosMultiIndex 3 4) :
    bernsteinWeightsFinThreeFour α = 1 / 3 := rfl

/-- `ProbabilityTheory.bernsteinWeightsFinThreeFour` satisfies `IsBernsteinAngularWeights`. -/
theorem isBernsteinAngularWeights_bernsteinWeightsFinThreeFour :
    IsBernsteinAngularWeights bernsteinWeightsFinThreeFour := by
  refine ⟨fun _ ↦ by norm_num [bernsteinWeightsFinThreeFour_def], ?_, fun j ↦ ?_⟩
  · rw [← posMultiIndexFinThreeFourEquiv.symm.sum_comp, Fin.sum_univ_three]
    norm_num [bernsteinWeightsFinThreeFour_def]
  · rw [show Finset.Icc 1 (4 - 3 + 1) = ({1, 2} : Finset ℕ) from by decide]
    simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, sum_filter_equiv posMultiIndexFinThreeFourEquiv
        (fun α ↦ α.1 j = _) bernsteinWeightsFinThreeFour]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.sum_univ_three, posMultiIndexFinThreeFourEquiv, Equiv.coe_fn_symm_mk] <;>
      norm_num [bernsteinWeightsFinThreeFour_def]

/-- Negative witness in `d = 2, J = 3` assigning weights `1 / 3` to `(1, 2)` and `2 / 3` to
`(2, 1)`: a genuine probability distribution on `PosMultiIndex 2 3` that violates the angular
moment condition. -/
def badBernsteinWeightsFinTwoThree (α : PosMultiIndex 2 3) : ℝ :=
  if α.1 0 = 1 then 1 / 3 else 2 / 3

/-- Unfolding formula for `ProbabilityTheory.badBernsteinWeightsFinTwoThree`. -/
theorem badBernsteinWeightsFinTwoThree_def (α : PosMultiIndex 2 3) :
    badBernsteinWeightsFinTwoThree α = if α.1 0 = 1 then 1 / 3 else 2 / 3 := rfl

/-- `ProbabilityTheory.badBernsteinWeightsFinTwoThree` gives a valid probability measure on the
simplex (nonnegative weights summing to `1`). -/
theorem badBernsteinWeightsFinTwoThree_isProbabilityMeasure :
    IsProbabilityMeasure (bernsteinAngularMeasure badBernsteinWeightsFinTwoThree) := by
  let e := posMultiIndexFinTwoEquiv (J := 3) (by omega)
  have hv_nonneg : ∀ α, 0 ≤ badBernsteinWeightsFinTwoThree α := fun α ↦ by
    rw [badBernsteinWeightsFinTwoThree_def]; split_ifs <;> norm_num
  have hv_sum : ∑ α, badBernsteinWeightsFinTwoThree α = 1 := by
    rw [← e.symm.sum_comp, Fin.sum_univ_two]
    norm_num [badBernsteinWeightsFinTwoThree_def, e]
  exact ⟨by rw [bernsteinAngularMeasure_univ_of_nonneg hv_nonneg, hv_sum, ENNReal.ofReal_one]⟩

/-- Sharpness of the Hanson–de Carvalho–Chen moment condition:
`ProbabilityTheory.badBernsteinWeightsFinTwoThree` violates `IsBernsteinAngularWeights`. -/
theorem not_isBernsteinAngularWeights_badBernsteinWeightsFinTwoThree :
    ¬ IsBernsteinAngularWeights badBernsteinWeightsFinTwoThree := by
  intro hv
  let e := posMultiIndexFinTwoEquiv (J := 3) (by omega)
  have hm := hv.moment_eq 0
  rw [show Finset.Icc 1 (3 - 2 + 1) = ({1, 2} : Finset ℕ) from by decide] at hm
  simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton] at hm
  simp_rw [sum_filter_equiv e (fun α ↦ α.1 0 = _) badBernsteinWeightsFinTwoThree] at hm
  simp only [badBernsteinWeightsFinTwoThree_def, e, posMultiIndexFinTwoEquiv_symm_apply] at hm
  simp only [Nat.reduceSub, Fin.sum_univ_two] at hm
  norm_num at hm

end Witnesses

end

end ProbabilityTheory
