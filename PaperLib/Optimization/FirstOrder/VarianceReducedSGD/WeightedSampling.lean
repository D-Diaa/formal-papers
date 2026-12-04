/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.FairAggregation.Owa
public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted AB Sampling, Weighted Smoothness Constants, and Sampling Composition

Foundational probability and smoothness infrastructure for variance-reduced stochastic gradient
methods with arbitrary weighted sampling on real Hilbert spaces:

1. **Simplex weights**: nonnegativity and strict positivity predicates
   `PaperLib.Optimization.IsSimplexWeights` and `PaperLib.Optimization.IsPosSimplexWeights`,
   together with uniform weights `PaperLib.Optimization.uniformSimplexWeights`.
2. **Hilbert-space variance decomposition**: bias-variance identity
   `PaperLib.ProbabilityTheory.integral_norm_sub_eq_variance_add_norm_sq` and second-moment
   decomposition `PaperLib.ProbabilityTheory.integral_norm_sq_eq_variance_add_norm_sq` for
   square-integrable Hilbert random variables.
3. **Weighted AB sampling and support cardinality**: the weighted `(A, B)` second-moment
   condition `PaperLib.Optimization.IsWeightedABSampling` (including `B ≤ A` on nontrivial Hilbert
   spaces via `PaperLib.Optimization.IsWeightedABSampling.le_of_nontrivial`), sampling support
   `PaperLib.Optimization.IsSamplingSupport`, and expected active-set cardinality
   `PaperLib.Optimization.samplingCardinality`.
4. **Weighted local smoothness and Hessian variance**:
   `PaperLib.Optimization.IsWeightedLocalSmooth`, `PaperLib.Optimization.IsUniformLocalSmooth`,
   `PaperLib.Optimization.IsWeightedHessianVariance`,
   `PaperLib.Optimization.IsUniformHessianVariance`, the weighted Jensen bound
   `PaperLib.Optimization.weighted_sum_norm_sq_ge_norm_avg_sq`, explicit `L_+` and `L_±` bounds
   from componentwise Lipschitz gradients
   (`PaperLib.Optimization.isWeightedLocalSmooth_sqrt_avg_sq`,
   `PaperLib.Optimization.isWeightedHessianVariance_sqrt_avg_sq`,
   `PaperLib.Optimization.sq_sqrt_weighted_avg_sq`), and finite-sum global smoothness bridges
   (`PaperLib.Optimization.hasLipschitzGrad_finiteSum_of_local`,
   `PaperLib.Optimization.hasLipschitzGrad_finiteSum_of_uniformLocalSmooth`).
5. **Optimal importance weights**: Cauchy–Schwarz lower bound
   `PaperLib.Optimization.simplex_weighted_inv_sq_le` and exact attainment by
   `PaperLib.Optimization.optimalSimplexWeights`
   (`PaperLib.Optimization.isPosSimplexWeights_optimalSimplexWeights`,
   `PaperLib.Optimization.simplex_weighted_inv_sq_eq_optimal`).
6. **Two-level composition of samplings**: `PaperLib.Optimization.composedSampling`, continuity
   (`PaperLib.Optimization.continuous_composedSampling`), square-integrability
   (`PaperLib.Optimization.memLp_composedSampling`), unbiasedness
   (`PaperLib.Optimization.integral_composedSampling`), and the composed weighted `(A, B)`
   variance inequality (`PaperLib.Optimization.composedSampling_variance_le`,
   `PaperLib.Optimization.composedSampling_variance_le_of_le_one`).

## Main declarations

* `PaperLib.Optimization.IsPosSimplexWeights`, `PaperLib.Optimization.uniformSimplexWeights`,
  `PaperLib.Optimization.isPosSimplexWeights_uniformSimplexWeights`.
* `PaperLib.ProbabilityTheory.integral_norm_sub_eq_variance_add_norm_sq`,
  `PaperLib.ProbabilityTheory.integral_norm_sq_eq_variance_add_norm_sq`,
  `PaperLib.ProbabilityTheory.integral_pi_smul_sum_norm_sq`.
* `PaperLib.Optimization.IsWeightedABSampling`,
  `PaperLib.Optimization.IsWeightedABSampling.le_of_nontrivial`,
  `PaperLib.Optimization.IsSamplingSupport`, `PaperLib.Optimization.samplingCardinality`,
  `PaperLib.Optimization.samplingCardinality_nonneg`,
  `PaperLib.Optimization.samplingCardinality_le_of_ae`.
* `PaperLib.Optimization.IsWeightedLocalSmooth`, `PaperLib.Optimization.IsUniformLocalSmooth`,
  `PaperLib.Optimization.IsWeightedHessianVariance`,
  `PaperLib.Optimization.IsUniformHessianVariance`,
  `PaperLib.Optimization.weighted_sum_norm_sq_ge_norm_avg_sq`,
  `PaperLib.Optimization.isWeightedLocalSmooth_sqrt_avg_sq`,
  `PaperLib.Optimization.isWeightedHessianVariance_sqrt_avg_sq`,
  `PaperLib.Optimization.sq_sqrt_weighted_avg_sq`,
  `PaperLib.Optimization.IsWeightedLocalSmooth.isWeightedHessianVariance`,
  `PaperLib.Optimization.hasLipschitzGrad_finiteSum_of_local`,
  `PaperLib.Optimization.hasLipschitzGrad_finiteSum_of_uniformLocalSmooth`.
* `PaperLib.Optimization.simplex_weighted_inv_sq_le`,
  `PaperLib.Optimization.optimalSimplexWeights`,
  `PaperLib.Optimization.isPosSimplexWeights_optimalSimplexWeights`,
  `PaperLib.Optimization.simplex_weighted_inv_sq_eq_optimal`.
* `PaperLib.Optimization.composedSampling`,
  `PaperLib.Optimization.continuous_composedSampling`,
  `PaperLib.Optimization.memLp_composedSampling`,
  `PaperLib.Optimization.integral_composedSampling`,
  `PaperLib.Optimization.composedSampling_variance_split_le`,
  `PaperLib.Optimization.composedSampling_variance_le`,
  `PaperLib.Optimization.composedSampling_variance_le_of_le_one`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### Hilbert-space variance decomposition -/

private lemma memLp_two_integrable_norm_sq {α F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F] {f : α → F} (hf : MemLp f 2 μ) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

/-- Bias-variance decomposition for a square-integrable Hilbert-space random variable `ξ` and a
deterministic reference vector `c`:
`∫ ω, ‖ξ ω - c‖ ^ 2 ∂μ = ∫ ω, ‖ξ ω - ∫ ω', ξ ω' ∂μ‖ ^ 2 ∂μ + ‖(∫ ω, ξ ω ∂μ) - c‖ ^ 2`. -/
theorem integral_norm_sub_eq_variance_add_norm_sq {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ξ : Ω → H} (hξ : MemLp ξ 2 μ) (c : H) :
    ∫ ω, ‖ξ ω - c‖ ^ 2 ∂μ =
      (∫ ω, ‖ξ ω - ∫ ω', ξ ω' ∂μ‖ ^ 2 ∂μ) + ‖(∫ ω, ξ ω ∂μ) - c‖ ^ 2 := by
  set m : H := ∫ ω', ξ ω' ∂μ
  have hξ_int : Integrable ξ μ := hξ.integrable one_le_two
  have hsub_int : Integrable (fun ω ↦ ξ ω - m) μ := hξ_int.sub (integrable_const m)
  have h_zero : ∫ ω, (ξ ω - m) ∂μ = 0 := by
    rw [integral_sub hξ_int (integrable_const m), integral_const, probReal_univ, one_smul,
      sub_self]
  have h_cross : ∫ ω, ⟪ξ ω - m, m - c⟫ ∂μ = 0 := by
    have hcomm : (fun ω ↦ ⟪ξ ω - m, m - c⟫) = fun ω ↦ ⟪m - c, ξ ω - m⟫ :=
      funext fun ω ↦ real_inner_comm (m - c) (ξ ω - m)
    rw [hcomm, integral_inner hsub_int (m - c), h_zero, inner_zero_right]
  have h1 : Integrable (fun ω ↦ ‖ξ ω - m‖ ^ 2) μ :=
    memLp_two_integrable_norm_sq (hξ.sub (memLp_const m))
  have h2 : Integrable (fun ω ↦ 2 * ⟪ξ ω - m, m - c⟫) μ :=
    (hsub_int.inner_const (m - c)).const_mul 2
  have h12 : Integrable (fun ω ↦ ‖ξ ω - m‖ ^ 2 + 2 * ⟪ξ ω - m, m - c⟫) μ := h1.add h2
  have h3 : Integrable (fun _ : Ω ↦ ‖m - c‖ ^ 2) μ := integrable_const _
  have h_pt : (fun ω ↦ ‖ξ ω - c‖ ^ 2) =
      fun ω ↦ ‖ξ ω - m‖ ^ 2 + 2 * ⟪ξ ω - m, m - c⟫ + ‖m - c‖ ^ 2 := by
    ext ω
    have hsplit : ξ ω - c = (ξ ω - m) + (m - c) := by abel
    rw [hsplit, norm_add_sq_real]
  rw [h_pt, integral_add h12 h3, integral_add h1 h2, integral_const_mul, h_cross,
    mul_zero, add_zero, integral_const, probReal_univ, one_smul]

/-- Second-moment decomposition for a square-integrable Hilbert-space random variable `ξ`:
`∫ ω, ‖ξ ω‖ ^ 2 ∂μ = ∫ ω, ‖ξ ω - ∫ ω', ξ ω' ∂μ‖ ^ 2 ∂μ + ‖∫ ω, ξ ω ∂μ‖ ^ 2`. -/
theorem integral_norm_sq_eq_variance_add_norm_sq {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ξ : Ω → H} (hξ : MemLp ξ 2 μ) :
    ∫ ω, ‖ξ ω‖ ^ 2 ∂μ =
      (∫ ω, ‖ξ ω - ∫ ω', ξ ω' ∂μ‖ ^ 2 ∂μ) + ‖∫ ω, ξ ω ∂μ‖ ^ 2 := by
  simpa using integral_norm_sub_eq_variance_add_norm_sq hξ 0

private lemma memLp_eval_pi {n : ℕ} {Ωi : Fin n → Type*} [∀ i, MeasurableSpace (Ωi i)]
    {H : Type*} [NormedAddCommGroup H] (μi : ∀ i : Fin n, Measure (Ωi i))
    [∀ i, IsProbabilityMeasure (μi i)] {Y : ∀ i : Fin n, Ωi i → H}
    (hY : ∀ i, MemLp (Y i) 2 (μi i)) (i : Fin n) :
    MemLp (fun ωin : ∀ k : Fin n, Ωi k ↦ Y i (ωin i)) 2 (Measure.pi μi) :=
  (memLp_two_iff_integrable_sq_norm
    ((hY i).aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval μi i))).2
    (integrable_comp_eval (memLp_two_integrable_norm_sq (hY i)))

private lemma integral_pi_off_diag_inner_eq_zero {n : ℕ} {Ωi : Fin n → Type*}
    [∀ i, MeasurableSpace (Ωi i)] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (μi : ∀ i : Fin n, Measure (Ωi i)) [∀ i, IsProbabilityMeasure (μi i)]
    {Y : ∀ i : Fin n, Ωi i → H} (hY_lp : ∀ i, MemLp (Y i) 2 (μi i))
    (hY_zero : ∀ i, ∫ ωi, Y i ωi ∂(μi i) = 0) {i k : Fin n} (hik : i ≠ k) :
    ∫ ωin : ∀ j : Fin n, Ωi j, ⟪Y i (ωin i), Y k (ωin k)⟫ ∂(Measure.pi μi) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (fun hm0 ↦ hik (Fin.elim0 (hm0 ▸ i)))
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik.symm
  rw [← ((measurePreserving_piFinSuccAbove μi i).symm).integral_comp']
  simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  let ν : Measure (∀ r : Fin m, Ωi (i.succAbove r)) := Measure.pi (fun r ↦ μi (i.succAbove r))
  have hY1_meas : AEStronglyMeasurable (fun p : Ωi i × (∀ r : Fin m, Ωi (i.succAbove r)) ↦
      Y i p.1) ((μi i).prod ν) :=
    (hY_lp i).aestronglyMeasurable.comp_fst
  have hY2_pi : AEStronglyMeasurable
      (fun y : ∀ r : Fin m, Ωi (i.succAbove r) ↦ Y (i.succAbove j) (y j)) ν :=
    (hY_lp (i.succAbove j)).aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (fun r ↦ μi (i.succAbove r)) j)
  have hY2_meas : AEStronglyMeasurable (fun p : Ωi i × (∀ r : Fin m, Ωi (i.succAbove r)) ↦
      Y (i.succAbove j) (p.2 j)) ((μi i).prod ν) :=
    hY2_pi.comp_snd
  have h_int : Integrable (fun p : Ωi i × (∀ r : Fin m, Ωi (i.succAbove r)) ↦
      ⟪Y i p.1, Y (i.succAbove j) (p.2 j)⟫) ((μi i).prod ν) := by
    let B : Ωi i × (∀ r : Fin m, Ωi (i.succAbove r)) → ℝ := fun p ↦
      (‖Y i p.1‖ ^ 2 + ‖Y (i.succAbove j) (p.2 j)‖ ^ 2) / 2
    have hB_int : Integrable B ((μi i).prod ν) := by
      have h1 : Integrable (fun p : Ωi i × (∀ r : Fin m, Ωi (i.succAbove r)) ↦
          ‖Y i p.1‖ ^ 2) ((μi i).prod ν) :=
        (memLp_two_integrable_norm_sq (hY_lp i)).comp_fst ν
      have h2_pi : Integrable (fun y : ∀ r : Fin m, Ωi (i.succAbove r) ↦
          ‖Y (i.succAbove j) (y j)‖ ^ 2) ν :=
        integrable_comp_eval (μ := fun r : Fin m ↦ μi (i.succAbove r))
          (memLp_two_integrable_norm_sq (hY_lp (i.succAbove j)))
      have h2 : Integrable (fun p : Ωi i × (∀ r : Fin m, Ωi (i.succAbove r)) ↦
          ‖Y (i.succAbove j) (p.2 j)‖ ^ 2) ((μi i).prod ν) :=
        h2_pi.comp_snd (μi i)
      exact (h1.add h2).div_const 2
    refine hB_int.mono' (continuous_inner.comp_aestronglyMeasurable (hY1_meas.prodMk hY2_meas))
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (Y i p.1) (Y (i.succAbove j) (p.2 j))
    have ham : ‖Y i p.1‖ * ‖Y (i.succAbove j) (p.2 j)‖ ≤
        (‖Y i p.1‖ ^ 2 + ‖Y (i.succAbove j) (p.2 j)‖ ^ 2) / 2 := by
      have hsq : 0 ≤ (‖Y i p.1‖ - ‖Y (i.succAbove j) (p.2 j)‖) ^ 2 := sq_nonneg _
      linarith
    exact hcs.trans ham
  rw [integral_prod_symm _ h_int]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hcomm : (fun x₁ ↦ ⟪Y i x₁, Y (i.succAbove j) (y j)⟫) =
      fun x₁ ↦ ⟪Y (i.succAbove j) (y j), Y i x₁⟫ :=
    funext fun x₁ ↦ real_inner_comm _ _
  rw [hcomm, integral_inner ((hY_lp i).integrable one_le_two), hY_zero i, inner_zero_right]
  rfl

/-- Product-measure orthogonality identity for square-integrable zero-mean coordinate random
vectors `Y i : Ωi i → H`:
`∫ ωin, ‖c • ∑ i, Y i (ωin i)‖ ^ 2 ∂(Measure.pi μi) = c ^ 2 * ∑ i, ∫ ωi, ‖Y i ωi‖ ^ 2 ∂(μi i)`. -/
theorem integral_pi_smul_sum_norm_sq {m : ℕ} {Ωi : Fin m → Type*}
    [∀ i, MeasurableSpace (Ωi i)] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (μi : ∀ i : Fin m, Measure (Ωi i)) [∀ i, IsProbabilityMeasure (μi i)]
    (c : ℝ) {Y : ∀ i : Fin m, Ωi i → H} (hY_lp : ∀ i, MemLp (Y i) 2 (μi i))
    (hY_zero : ∀ i, ∫ ωi, Y i ωi ∂(μi i) = 0) :
    ∫ ωin : ∀ i : Fin m, Ωi i, ‖c • ∑ i : Fin m, Y i (ωin i)‖ ^ 2 ∂(Measure.pi μi) =
      c ^ 2 * ∑ i : Fin m, ∫ ωi : Ωi i, ‖Y i ωi‖ ^ 2 ∂(μi i) := by
  have hY_pi_lp : ∀ i : Fin m, MemLp (fun ωin : ∀ k : Fin m, Ωi k ↦ Y i (ωin i))
      2 (Measure.pi μi) :=
    memLp_eval_pi μi hY_lp
  have h_pt : (fun ωin : ∀ i : Fin m, Ωi i ↦ ‖c • ∑ i : Fin m, Y i (ωin i)‖ ^ 2) =
      fun ωin ↦ c ^ 2 * ∑ i : Fin m, ∑ k : Fin m, ⟪Y i (ωin i), Y k (ωin k)⟫ := by
    ext ωin
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq, sum_inner]
    exact congrArg (c ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _)
  have hint_ik : ∀ i k : Fin m, Integrable
      (fun ωin : ∀ r : Fin m, Ωi r ↦ ⟪Y i (ωin i), Y k (ωin k)⟫) (Measure.pi μi) := by
    intro i k
    let B : (∀ r : Fin m, Ωi r) → ℝ := fun ωin ↦
      (‖Y i (ωin i)‖ ^ 2 + ‖Y k (ωin k)‖ ^ 2) / 2
    have hB_int : Integrable B (Measure.pi μi) :=
      ((memLp_two_integrable_norm_sq (hY_pi_lp i)).add
        (memLp_two_integrable_norm_sq (hY_pi_lp k))).div_const 2
    refine hB_int.mono' (continuous_inner.comp_aestronglyMeasurable
      ((hY_pi_lp i).aestronglyMeasurable.prodMk (hY_pi_lp k).aestronglyMeasurable))
      (Eventually.of_forall fun ωin ↦ ?_)
    rw [Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (Y i (ωin i)) (Y k (ωin k))
    have ham : ‖Y i (ωin i)‖ * ‖Y k (ωin k)‖ ≤
        (‖Y i (ωin i)‖ ^ 2 + ‖Y k (ωin k)‖ ^ 2) / 2 := by
      have hsq : 0 ≤ (‖Y i (ωin i)‖ - ‖Y k (ωin k)‖) ^ 2 := sq_nonneg _
      linarith
    exact hcs.trans ham
  rw [h_pt, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hint_ik i k]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hint_ik i k, Finset.sum_eq_single i]
  · simp_rw [real_inner_self_eq_norm_sq]
    have haesm_sq := (memLp_two_integrable_norm_sq (hY_lp i)).aestronglyMeasurable
    exact integral_comp_eval haesm_sq
  · intro k _ hki
    exact integral_pi_off_diag_inner_eq_zero μi hY_lp hY_zero hki.symm
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

end PaperLib.ProbabilityTheory

namespace PaperLib.Optimization

/-! ### Simplex weights -/

/-- Strictly positive probability simplex weights on `Fin n`. -/
@[expose] def IsPosSimplexWeights {n : ℕ} (w : Fin n → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ ∑ i, w i = 1

/-- Defining condition for `PaperLib.Optimization.IsPosSimplexWeights`. -/
theorem isPosSimplexWeights_def {n : ℕ} (w : Fin n → ℝ) :
    IsPosSimplexWeights w = ((∀ i, 0 < w i) ∧ ∑ i, w i = 1) := rfl

/-- Characterization of `PaperLib.Optimization.IsPosSimplexWeights`. -/
@[grind =]
theorem isPosSimplexWeights_iff {n : ℕ} {w : Fin n → ℝ} :
    IsPosSimplexWeights w ↔ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 := Iff.rfl

namespace IsPosSimplexWeights

/-- Every coordinate of positive simplex weights is strictly positive. -/
theorem pos {n : ℕ} {w : Fin n → ℝ} (hw : IsPosSimplexWeights w) (i : Fin n) : 0 < w i :=
  hw.1 i

/-- Every coordinate of positive simplex weights is nonnegative. -/
theorem nonneg {n : ℕ} {w : Fin n → ℝ} (hw : IsPosSimplexWeights w) (i : Fin n) : 0 ≤ w i :=
  (hw.pos i).le

/-- Positive simplex weights sum to `1`. -/
theorem sum_eq {n : ℕ} {w : Fin n → ℝ} (hw : IsPosSimplexWeights w) : ∑ i, w i = 1 :=
  hw.2

/-- Coercion from positive simplex weights to simplex weights. -/
theorem isSimplexWeights {n : ℕ} {w : Fin n → ℝ} (hw : IsPosSimplexWeights w) :
    IsSimplexWeights w :=
  ⟨hw.nonneg, hw.sum_eq⟩

/-- Every coordinate of positive simplex weights is at most `1`. -/
theorem le_one {n : ℕ} {w : Fin n → ℝ} (hw : IsPosSimplexWeights w) (i : Fin n) : w i ≤ 1 :=
  hw.isSimplexWeights.le_one i

/-- Any index type carrying positive simplex weights is nonempty (`0 < n`). -/
theorem pos_card {n : ℕ} {w : Fin n → ℝ} (hw : IsPosSimplexWeights w) : 0 < n :=
  hw.isSimplexWeights.pos_card

end IsPosSimplexWeights

/-- Uniform simplex weights `i ↦ (n : ℝ)⁻¹` on `Fin n`. -/
@[expose] def uniformSimplexWeights (n : ℕ) : Fin n → ℝ :=
  fun _ ↦ (n : ℝ)⁻¹

/-- Defining formula for `PaperLib.Optimization.uniformSimplexWeights`. -/
theorem uniformSimplexWeights_def (n : ℕ) :
    uniformSimplexWeights n = fun _ ↦ (n : ℝ)⁻¹ := rfl

/-- Coordinate evaluation of `PaperLib.Optimization.uniformSimplexWeights`. -/
@[simp, grind =]
theorem uniformSimplexWeights_apply (n : ℕ) (i : Fin n) :
    uniformSimplexWeights n i = (n : ℝ)⁻¹ := rfl

/-- Uniform weights on `Fin n` are strictly positive simplex weights whenever `0 < n`. -/
theorem isPosSimplexWeights_uniformSimplexWeights {n : ℕ} (hn : 0 < n) :
    IsPosSimplexWeights (uniformSimplexWeights n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨fun _ ↦ inv_pos.2 hn_pos, ?_⟩
  simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']

/-! ### Weighted AB sampling inequality and sampling cardinality -/

/-- Weighted `(A, B)` sampling condition for a random unbiased estimator `S : Ω → (Fin n → H) → H`
with respect to measure `μ` and positive simplex weights `w`. -/
@[expose] def IsWeightedABSampling {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (μ : Measure Ω)
    (S : Ω → (Fin n → H) → H) (A B : ℝ) (w : Fin n → ℝ) : Prop :=
  0 ≤ A ∧ 0 ≤ B ∧ IsPosSimplexWeights w ∧ (∀ ω, Continuous (S ω)) ∧
    (∀ a : Fin n → H, MemLp (fun ω ↦ S ω a) 2 μ) ∧
    (∀ a : Fin n → H, ∫ ω, S ω a ∂μ = (n : ℝ)⁻¹ • ∑ i : Fin n, a i) ∧
    ∀ a : Fin n → H,
      ∫ ω, ‖S ω a - (n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2 ∂μ ≤
        A * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖a i‖ ^ 2) -
          B * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2

/-- Defining condition for `PaperLib.Optimization.IsWeightedABSampling`. -/
theorem isWeightedABSampling_def {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (μ : Measure Ω)
    (S : Ω → (Fin n → H) → H) (A B : ℝ) (w : Fin n → ℝ) :
    IsWeightedABSampling μ S A B w =
      (0 ≤ A ∧ 0 ≤ B ∧ IsPosSimplexWeights w ∧ (∀ ω, Continuous (S ω)) ∧
        (∀ a : Fin n → H, MemLp (fun ω ↦ S ω a) 2 μ) ∧
        (∀ a : Fin n → H, ∫ ω, S ω a ∂μ = (n : ℝ)⁻¹ • ∑ i : Fin n, a i) ∧
        ∀ a : Fin n → H,
          ∫ ω, ‖S ω a - (n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2 ∂μ ≤
            A * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖a i‖ ^ 2) -
              B * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2) := rfl

/-- Characterization of `PaperLib.Optimization.IsWeightedABSampling`. -/
theorem isWeightedABSampling_iff {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (μ : Measure Ω)
    (S : Ω → (Fin n → H) → H) (A B : ℝ) (w : Fin n → ℝ) :
    IsWeightedABSampling μ S A B w ↔
      0 ≤ A ∧ 0 ≤ B ∧ IsPosSimplexWeights w ∧ (∀ ω, Continuous (S ω)) ∧
        (∀ a : Fin n → H, MemLp (fun ω ↦ S ω a) 2 μ) ∧
        (∀ a : Fin n → H, ∫ ω, S ω a ∂μ = (n : ℝ)⁻¹ • ∑ i : Fin n, a i) ∧
        ∀ a : Fin n → H,
          ∫ ω, ‖S ω a - (n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2 ∂μ ≤
            A * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖a i‖ ^ 2) -
              B * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2 := Iff.rfl

namespace IsWeightedABSampling

/-- The first parameter `A` of a weighted `(A, B)` sampling is nonnegative. -/
theorem A_nonneg {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {μ : Measure Ω}
    {S : Ω → (Fin n → H) → H} {A B : ℝ} {w : Fin n → ℝ}
    (h : IsWeightedABSampling μ S A B w) : 0 ≤ A := h.1

/-- The second parameter `B` of a weighted `(A, B)` sampling is nonnegative. -/
theorem B_nonneg {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {μ : Measure Ω}
    {S : Ω → (Fin n → H) → H} {A B : ℝ} {w : Fin n → ℝ}
    (h : IsWeightedABSampling μ S A B w) : 0 ≤ B := h.2.1

/-- The weight vector `w` of a weighted `(A, B)` sampling is positive simplex weights. -/
theorem weights {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {μ : Measure Ω}
    {S : Ω → (Fin n → H) → H} {A B : ℝ} {w : Fin n → ℝ}
    (h : IsWeightedABSampling μ S A B w) : IsPosSimplexWeights w := h.2.2.1

/-- Each realization `S ω` of a weighted `(A, B)` sampling is continuous. -/
theorem continuous {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {μ : Measure Ω}
    {S : Ω → (Fin n → H) → H} {A B : ℝ} {w : Fin n → ℝ}
    (h : IsWeightedABSampling μ S A B w) (ω : Ω) : Continuous (S ω) := h.2.2.2.1 ω

/-- Every evaluation `ω ↦ S ω a` belongs to `L^2(μ)`. -/
theorem memLp {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {μ : Measure Ω}
    {S : Ω → (Fin n → H) → H} {A B : ℝ} {w : Fin n → ℝ}
    (h : IsWeightedABSampling μ S A B w) (a : Fin n → H) :
    MemLp (fun ω ↦ S ω a) 2 μ := h.2.2.2.2.1 a

/-- A weighted `(A, B)` sampling is unbiased for the uniform average `(n : ℝ)⁻¹ • ∑ i, a i`. -/
theorem unbiased {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {μ : Measure Ω}
    {S : Ω → (Fin n → H) → H} {A B : ℝ} {w : Fin n → ℝ}
    (h : IsWeightedABSampling μ S A B w) (a : Fin n → H) :
    ∫ ω, S ω a ∂μ = (n : ℝ)⁻¹ • ∑ i : Fin n, a i := h.2.2.2.2.2.1 a

/-- Variance bound of a weighted `(A, B)` sampling. -/
theorem variance_le {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {μ : Measure Ω}
    {S : Ω → (Fin n → H) → H} {A B : ℝ} {w : Fin n → ℝ}
    (h : IsWeightedABSampling μ S A B w) (a : Fin n → H) :
    ∫ ω, ‖S ω a - (n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2 ∂μ ≤
      A * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖a i‖ ^ 2) -
        B * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2 := h.2.2.2.2.2.2 a

/-- On a nontrivial real inner product space, any weighted `(A, B)` sampling satisfies `B ≤ A`,
proved by testing `a i = w i • v` for `v ≠ 0`. -/
theorem le_of_nontrivial {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {μ : Measure Ω}
    [Nontrivial H] {S : Ω → (Fin n → H) → H}
    {A B : ℝ} {w : Fin n → ℝ} (h : IsWeightedABSampling μ S A B w) : B ≤ A := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let a : Fin n → H := fun i ↦ w i • v
  have havg : (n : ℝ)⁻¹ • ∑ i : Fin n, a i = (n : ℝ)⁻¹ • v := by
    simp [a, ← Finset.sum_smul, h.weights.sum_eq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 h.weights.pos_card
  have hvar_nn : 0 ≤ ∫ ω, ‖S ω a - (n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hle := hvar_nn.trans (h.variance_le a)
  rw [havg] at hle
  have hsum : (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖a i‖ ^ 2 =
      (n : ℝ)⁻¹ ^ 2 * ‖v‖ ^ 2 := by
    have hterm : ∀ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖a i‖ ^ 2 = (n : ℝ)⁻¹ * w i * ‖v‖ ^ 2 := by
      intro i
      have hwi : 0 < w i := h.weights.pos i
      rw [norm_smul, Real.norm_of_nonneg hwi.le, mul_pow]
      field_simp [hn_pos.ne', hwi.ne']
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, h.weights.sum_eq]
    ring
  have hnorm_avg : ‖(n : ℝ)⁻¹ • v‖ ^ 2 = (n : ℝ)⁻¹ ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le), mul_pow]
  rw [hsum, hnorm_avg] at hle
  have hpos_scale : 0 < (n : ℝ)⁻¹ ^ 2 * ‖v‖ ^ 2 :=
    mul_pos (sq_pos_of_pos (inv_pos.2 hn_pos)) (sq_pos_of_pos (norm_pos_iff.2 hv))
  have hsub : 0 ≤ (A - B) * ((n : ℝ)⁻¹ ^ 2 * ‖v‖ ^ 2) := by linarith
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left hsub hpos_scale)

end IsWeightedABSampling

/-- Support predicate stating that `S ω a` depends only on coordinates `i ∈ activeSet ω`. -/
@[expose] def IsSamplingSupport {Ω H : Type*} {n : ℕ} (S : Ω → (Fin n → H) → H)
    (activeSet : Ω → Finset (Fin n)) : Prop :=
  ∀ ω a b, (∀ i ∈ activeSet ω, a i = b i) → S ω a = S ω b

/-- Defining condition for `PaperLib.Optimization.IsSamplingSupport`. -/
theorem isSamplingSupport_def {Ω H : Type*} {n : ℕ} (S : Ω → (Fin n → H) → H)
    (activeSet : Ω → Finset (Fin n)) :
    IsSamplingSupport S activeSet =
      (∀ ω a b, (∀ i ∈ activeSet ω, a i = b i) → S ω a = S ω b) := rfl

/-- Characterization of `PaperLib.Optimization.IsSamplingSupport`. -/
theorem isSamplingSupport_iff {Ω H : Type*} {n : ℕ} (S : Ω → (Fin n → H) → H)
    (activeSet : Ω → Finset (Fin n)) :
    IsSamplingSupport S activeSet ↔
      ∀ ω a b, (∀ i ∈ activeSet ω, a i = b i) → S ω a = S ω b := Iff.rfl

/-- Expected active-set cardinality `∫ ω, ((activeSet ω).card : ℝ) ∂μ`. -/
@[expose] def samplingCardinality {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (activeSet : Ω → Finset (Fin n)) : ℝ :=
  ∫ ω, ((activeSet ω).card : ℝ) ∂μ

/-- Defining formula for `PaperLib.Optimization.samplingCardinality`. -/
theorem samplingCardinality_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (activeSet : Ω → Finset (Fin n)) :
    samplingCardinality μ activeSet = ∫ ω, ((activeSet ω).card : ℝ) ∂μ := rfl

/-- Expected sampling cardinality is nonnegative. -/
theorem samplingCardinality_nonneg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (activeSet : Ω → Finset (Fin n)) :
    0 ≤ samplingCardinality μ activeSet :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Upper bound on `PaperLib.Optimization.samplingCardinality` from an almost-everywhere bound on
active-set cardinality under a probability measure. -/
theorem samplingCardinality_le_of_ae {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (activeSet : Ω → Finset (Fin n))
    {C : ℝ} (hC : ∀ᵐ ω ∂μ, ((activeSet ω).card : ℝ) ≤ C) :
    samplingCardinality μ activeSet ≤ C := by
  rw [samplingCardinality_def]
  by_cases hint : Integrable (fun ω ↦ ((activeSet ω).card : ℝ)) μ
  · calc ∫ ω, ((activeSet ω).card : ℝ) ∂μ
        ≤ ∫ _ : Ω, C ∂μ := integral_mono_ae hint (integrable_const C) hC
      _ = C := by simp
  · rw [integral_undef hint]
    obtain ⟨ω, hω⟩ := hC.exists
    exact (Nat.cast_nonneg _).trans hω

/-! ### Weighted local smoothness and Hessian variance constants -/

/-- Weighted local smoothness constant `Lplus` for component operators `g` and weights `w`. -/
@[expose] def IsWeightedLocalSmooth {H : Type*} [SeminormedAddCommGroup H] {n : ℕ}
    (Lplus : ℝ) (w : Fin n → ℝ) (g : Fin n → H → H) : Prop :=
  0 ≤ Lplus ∧
    ∀ x y : H,
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖g i x - g i y‖ ^ 2 ≤
        Lplus ^ 2 * ‖x - y‖ ^ 2

/-- Defining condition for `PaperLib.Optimization.IsWeightedLocalSmooth`. -/
theorem isWeightedLocalSmooth_def {H : Type*} [SeminormedAddCommGroup H] {n : ℕ}
    (Lplus : ℝ) (w : Fin n → ℝ) (g : Fin n → H → H) :
    IsWeightedLocalSmooth Lplus w g =
      (0 ≤ Lplus ∧
        ∀ x y : H,
          (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖g i x - g i y‖ ^ 2 ≤
            Lplus ^ 2 * ‖x - y‖ ^ 2) := rfl

/-- Characterization of `PaperLib.Optimization.IsWeightedLocalSmooth`. -/
theorem isWeightedLocalSmooth_iff {H : Type*} [SeminormedAddCommGroup H] {n : ℕ}
    (Lplus : ℝ) (w : Fin n → ℝ) (g : Fin n → H → H) :
    IsWeightedLocalSmooth Lplus w g ↔
      0 ≤ Lplus ∧
        ∀ x y : H,
          (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖g i x - g i y‖ ^ 2 ≤
            Lplus ^ 2 * ‖x - y‖ ^ 2 := Iff.rfl

private lemma weighted_uniform_sum_eq {n : ℕ} (a : Fin n → ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * uniformSimplexWeights n i)⁻¹ * a i =
      (n : ℝ)⁻¹ * ∑ i : Fin n, a i := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_inv_cancel₀ hnR]

/-- Uniform local smoothness constant `Lplus` for component operators `g`. -/
@[expose] def IsUniformLocalSmooth {H : Type*} [SeminormedAddCommGroup H] {n : ℕ}
    (Lplus : ℝ) (g : Fin n → H → H) : Prop :=
  IsWeightedLocalSmooth Lplus (uniformSimplexWeights n) g

/-- Defining condition for `PaperLib.Optimization.IsUniformLocalSmooth`. -/
theorem isUniformLocalSmooth_def {H : Type*} [SeminormedAddCommGroup H] {n : ℕ}
    (Lplus : ℝ) (g : Fin n → H → H) :
    IsUniformLocalSmooth Lplus g =
      IsWeightedLocalSmooth Lplus (uniformSimplexWeights n) g := rfl

/-- Characterization of `PaperLib.Optimization.IsUniformLocalSmooth` via unweighted average squared
differences `(n : ℝ)⁻¹ * ∑ i, ‖g i x - g i y‖ ^ 2`. -/
theorem isUniformLocalSmooth_iff {H : Type*} [SeminormedAddCommGroup H] {n : ℕ}
    (Lplus : ℝ) (g : Fin n → H → H) :
    IsUniformLocalSmooth Lplus g ↔
      0 ≤ Lplus ∧
        ∀ x y : H,
          (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2 ≤ Lplus ^ 2 * ‖x - y‖ ^ 2 := by
  rw [isUniformLocalSmooth_def, isWeightedLocalSmooth_iff]
  simp_rw [weighted_uniform_sum_eq]

/-- Weighted Hessian variance constant `Lpm` for component operators `g` and weights `w`. -/
@[expose] def IsWeightedHessianVariance {H : Type*} [SeminormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (Lpm : ℝ) (w : Fin n → ℝ) (g : Fin n → H → H) : Prop :=
  0 ≤ Lpm ∧
    ∀ x y : H,
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖g i x - g i y‖ ^ 2 -
        ‖TauCeti.finiteSumGrad g x - TauCeti.finiteSumGrad g y‖ ^ 2 ≤
        Lpm ^ 2 * ‖x - y‖ ^ 2

/-- Defining condition for `PaperLib.Optimization.IsWeightedHessianVariance`. -/
theorem isWeightedHessianVariance_def {H : Type*} [SeminormedAddCommGroup H] [Module ℝ H]
    {n : ℕ} (Lpm : ℝ) (w : Fin n → ℝ) (g : Fin n → H → H) :
    IsWeightedHessianVariance Lpm w g =
      (0 ≤ Lpm ∧
        ∀ x y : H,
          (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖g i x - g i y‖ ^ 2 -
            ‖TauCeti.finiteSumGrad g x - TauCeti.finiteSumGrad g y‖ ^ 2 ≤
            Lpm ^ 2 * ‖x - y‖ ^ 2) := rfl

/-- Characterization of `PaperLib.Optimization.IsWeightedHessianVariance`. -/
theorem isWeightedHessianVariance_iff {H : Type*} [SeminormedAddCommGroup H] [Module ℝ H]
    {n : ℕ} (Lpm : ℝ) (w : Fin n → ℝ) (g : Fin n → H → H) :
    IsWeightedHessianVariance Lpm w g ↔
      0 ≤ Lpm ∧
        ∀ x y : H,
          (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖g i x - g i y‖ ^ 2 -
            ‖TauCeti.finiteSumGrad g x - TauCeti.finiteSumGrad g y‖ ^ 2 ≤
            Lpm ^ 2 * ‖x - y‖ ^ 2 := Iff.rfl

/-- Uniform Hessian variance constant `Lpm` for component operators `g`. -/
@[expose] def IsUniformHessianVariance {H : Type*} [SeminormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (Lpm : ℝ) (g : Fin n → H → H) : Prop :=
  IsWeightedHessianVariance Lpm (uniformSimplexWeights n) g

/-- Defining condition for `PaperLib.Optimization.IsUniformHessianVariance`. -/
theorem isUniformHessianVariance_def {H : Type*} [SeminormedAddCommGroup H] [Module ℝ H]
    {n : ℕ} (Lpm : ℝ) (g : Fin n → H → H) :
    IsUniformHessianVariance Lpm g =
      IsWeightedHessianVariance Lpm (uniformSimplexWeights n) g := rfl

/-- Characterization of `PaperLib.Optimization.IsUniformHessianVariance`. -/
theorem isUniformHessianVariance_iff {H : Type*} [SeminormedAddCommGroup H] [Module ℝ H]
    {n : ℕ} (Lpm : ℝ) (g : Fin n → H → H) :
    IsUniformHessianVariance Lpm g ↔
      0 ≤ Lpm ∧
        ∀ x y : H,
          (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ ^ 2 -
            ‖TauCeti.finiteSumGrad g x - TauCeti.finiteSumGrad g y‖ ^ 2 ≤
            Lpm ^ 2 * ‖x - y‖ ^ 2 := by
  rw [isUniformHessianVariance_def, isWeightedHessianVariance_iff]
  simp_rw [weighted_uniform_sum_eq]

/-- Weighted Jensen inequality for positive simplex weights `w`:
`‖(n : ℝ)⁻¹ • ∑ i, a i‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i, ((n : ℝ) * w i)⁻¹ * ‖a i‖ ^ 2`. -/
theorem weighted_sum_norm_sq_ge_norm_avg_sq {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] {n : ℕ} {w : Fin n → ℝ} (hw : IsPosSimplexWeights w) (a : Fin n → H) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖a i‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hw.pos_card
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n ↦ Real.sqrt (w i))
    (fun i : Fin n ↦ (Real.sqrt (w i))⁻¹ * ‖a i‖)
  have hsum_w : ∑ i : Fin n, Real.sqrt (w i) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (hw.nonneg _), hw.sum_eq]
  have hsum_prod : ∑ i : Fin n, Real.sqrt (w i) * ((Real.sqrt (w i))⁻¹ * ‖a i‖) =
      ∑ i : Fin n, ‖a i‖ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.2 (hw.pos i)).ne'
    rw [← mul_assoc, mul_inv_cancel₀ hsq, one_mul]
  have hsum_rhs : ∑ i : Fin n, ((Real.sqrt (w i))⁻¹ * ‖a i‖) ^ 2 =
      ∑ i : Fin n, (w i)⁻¹ * ‖a i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt (hw.nonneg _)]
  rw [hsum_prod, hsum_w, one_mul, hsum_rhs] at hcs
  have hnorm_avg : ‖(n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖a i‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hn_pos.le)
  calc ‖(n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2
      ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖a i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_avg 2
    _ = (n : ℝ)⁻¹ ^ 2 * (∑ i : Fin n, ‖a i‖) ^ 2 := by ring
    _ ≤ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, (w i)⁻¹ * ‖a i‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖a i‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hwi : (w i) ≠ 0 := (hw.pos i).ne'
        field_simp [hn_pos.ne', hwi]

private lemma weighted_avg_sq_nonneg {n : ℕ} {L w : Fin n → ℝ} (hw : IsPosSimplexWeights w) :
    0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * L i ^ 2 :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg n) (hw.nonneg i))) (sq_nonneg _))

/-- Exact square identity for the weighted root-mean-square Lipschitz constant. -/
theorem sq_sqrt_weighted_avg_sq {n : ℕ} {L w : Fin n → ℝ} (hw : IsPosSimplexWeights w) :
    (Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * L i ^ 2)) ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * L i ^ 2 :=
  Real.sq_sqrt (weighted_avg_sq_nonneg hw)

/-- Explicit weighted local smoothness bound from componentwise `TauCeti.HasLipschitzGrad`. -/
theorem isWeightedLocalSmooth_sqrt_avg_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {L : Fin n → ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    {w : Fin n → ℝ} (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hw : IsPosSimplexWeights w) :
    IsWeightedLocalSmooth
      (Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * L i ^ 2)) w g := by
  refine ⟨Real.sqrt_nonneg _, fun x y ↦ ?_⟩
  rw [sq_sqrt_weighted_avg_sq hw]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖g i x - g i y‖ ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * (L i * ‖x - y‖) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
          (inv_nonneg.2 (Nat.cast_nonneg n))
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) ((hsmooth i).lipschitz x y) 2)
          (inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg n) (hw.nonneg i)))
    _ = ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * L i ^ 2) * ‖x - y‖ ^ 2 := by
        simp_rw [mul_pow, ← mul_assoc]
        rw [← Finset.sum_mul, mul_assoc]

/-- Any weighted local smoothness constant `Lplus` also bounds the weighted Hessian variance. -/
theorem IsWeightedLocalSmooth.isWeightedHessianVariance {H : Type*}
    [SeminormedAddCommGroup H] [Module ℝ H] {n : ℕ} {Lplus : ℝ} {w : Fin n → ℝ}
    {g : Fin n → H → H} (h : IsWeightedLocalSmooth Lplus w g) :
    IsWeightedHessianVariance Lplus w g :=
  ⟨h.1, fun x y ↦ (sub_le_self _ (sq_nonneg _)).trans (h.2 x y)⟩

/-- Explicit weighted Hessian variance bound from componentwise `TauCeti.HasLipschitzGrad`. -/
theorem isWeightedHessianVariance_sqrt_avg_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {L : Fin n → ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    {w : Fin n → ℝ} (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hw : IsPosSimplexWeights w) :
    IsWeightedHessianVariance
      (Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * L i ^ 2)) w g :=
  (isWeightedLocalSmooth_sqrt_avg_sq hsmooth hw).isWeightedHessianVariance

private lemma hasFDerivAt_finiteSumObj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hf : ∀ i : Fin n, ∀ x : H, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) (x : H) :
    HasFDerivAt (TauCeti.finiteSumObj f) (innerSL ℝ (TauCeti.finiteSumGrad g x)) x := by
  have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hf i x
  refine ((hsum.const_smul (n : ℝ)⁻¹).congr_fderiv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ by simp [TauCeti.finiteSumObj_def])
  ext v
  simp [TauCeti.finiteSumGrad_def]

/-- Global smoothness of `TauCeti.finiteSumObj f` with constant `(n : ℝ)⁻¹ * ∑ i, L i` from
componentwise `TauCeti.HasLipschitzGrad` when `0 < n`. -/
theorem hasLipschitzGrad_finiteSum_of_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) :
    TauCeti.HasLipschitzGrad ((n : ℝ)⁻¹ * ∑ i : Fin n, L i)
      (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) := by
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_pos.2 hn).le
  refine ⟨mul_nonneg hn_nonneg (Finset.sum_nonneg fun i _ ↦ (hsmooth i).nonneg),
    hasFDerivAt_finiteSumObj fun i x ↦ (hsmooth i).hasFDerivAt x, fun x y ↦ ?_⟩
  rw [TauCeti.finiteSumGrad_def, TauCeti.finiteSumGrad_def, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg hn_nonneg]
  have hsum : ‖∑ i : Fin n, (g i x - g i y)‖ ≤ (∑ i : Fin n, L i) * ‖x - y‖ :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ (hsmooth i).lipschitz x y).trans_eq
      (Finset.sum_mul _ _ _).symm)
  exact (mul_le_mul_of_nonneg_left hsum hn_nonneg).trans_eq (mul_assoc _ _ _).symm

/-- Global smoothness of `TauCeti.finiteSumObj f` with constant `Lplus` from uniform local
smoothness `IsUniformLocalSmooth Lplus g`. -/
theorem hasLipschitzGrad_finiteSum_of_uniformLocalSmooth {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {Lplus : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hf : ∀ i : Fin n, ∀ x : H, HasFDerivAt (f i) (innerSL ℝ (g i x)) x)
    (hplus : IsUniformLocalSmooth Lplus g) :
    TauCeti.HasLipschitzGrad Lplus (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) := by
  refine ⟨hplus.1, hasFDerivAt_finiteSumObj hf, fun x y ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn
    simp only [TauCeti.finiteSumGrad_def, Finset.univ_eq_empty, Finset.sum_empty, smul_zero,
      sub_self, norm_zero]
    exact mul_nonneg hplus.1 (norm_nonneg _)
  · have hw := isPosSimplexWeights_uniformSimplexWeights (Nat.pos_of_ne_zero hn)
    have hsq : ‖TauCeti.finiteSumGrad g x - TauCeti.finiteSumGrad g y‖ ^ 2 ≤
        (Lplus * ‖x - y‖) ^ 2 := by
      rw [TauCeti.finiteSumGrad_def, TauCeti.finiteSumGrad_def, ← smul_sub,
        ← Finset.sum_sub_distrib]
      calc ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (g i x - g i y)‖ ^ 2
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
              ((n : ℝ) * uniformSimplexWeights n i)⁻¹ * ‖g i x - g i y‖ ^ 2 :=
            weighted_sum_norm_sq_ge_norm_avg_sq hw (fun i ↦ g i x - g i y)
        _ ≤ Lplus ^ 2 * ‖x - y‖ ^ 2 := hplus.2 x y
        _ = (Lplus * ‖x - y‖) ^ 2 := (mul_pow _ _ _).symm
    exact le_of_sq_le_sq hsq (mul_nonneg hplus.1 (norm_nonneg _))

/-! ### Optimal importance simplex weights -/

/-- Weighted harmonic-mean inequality on the positive simplex:
`((n : ℝ)⁻¹ * ∑ i, L i) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i, ((n : ℝ) * w i)⁻¹ * L i ^ 2`. -/
theorem simplex_weighted_inv_sq_le {n : ℕ} {L w : Fin n → ℝ}
    (hL : ∀ i : Fin n, 0 ≤ L i) (hw : IsPosSimplexWeights w) :
    ((n : ℝ)⁻¹ * ∑ i : Fin n, L i) ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * L i ^ 2 := by
  have h := weighted_sum_norm_sq_ge_norm_avg_sq hw L
  have havg_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, L i :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ hL i)
  simp only [smul_eq_mul, Real.norm_of_nonneg havg_nn, Real.norm_of_nonneg (hL _)] at h
  exact h

/-- Optimal importance weights `i ↦ L i / ∑ j, L j` minimizing the weighted smoothness constant. -/
@[expose] def optimalSimplexWeights {n : ℕ} (L : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ L i / ∑ j : Fin n, L j

/-- Defining formula for `PaperLib.Optimization.optimalSimplexWeights`. -/
theorem optimalSimplexWeights_def {n : ℕ} (L : Fin n → ℝ) :
    optimalSimplexWeights L = fun i ↦ L i / ∑ j : Fin n, L j := rfl

/-- Coordinate evaluation of `PaperLib.Optimization.optimalSimplexWeights`. -/
@[simp, grind =]
theorem optimalSimplexWeights_apply {n : ℕ} (L : Fin n → ℝ) (i : Fin n) :
    optimalSimplexWeights L i = L i / ∑ j : Fin n, L j := rfl

/-- Optimal importance weights form positive simplex weights whenever `0 < n` and `∀ i, 0 < L i`. -/
theorem isPosSimplexWeights_optimalSimplexWeights {n : ℕ} (hn : 0 < n)
    {L : Fin n → ℝ} (hL : ∀ i : Fin n, 0 < L i) :
    IsPosSimplexWeights (optimalSimplexWeights L) := by
  have hsum_pos : 0 < ∑ j : Fin n, L j :=
    lt_of_lt_of_le (hL ⟨0, hn⟩)
      (Finset.single_le_sum (fun j _ ↦ (hL j).le) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  refine ⟨fun i ↦ div_pos (hL i) hsum_pos, ?_⟩
  simp only [optimalSimplexWeights_apply, ← Finset.sum_div, div_self hsum_pos.ne']

/-- Exact attainment of the lower bound in `PaperLib.Optimization.simplex_weighted_inv_sq_le` by
`PaperLib.Optimization.optimalSimplexWeights`. -/
theorem simplex_weighted_inv_sq_eq_optimal {n : ℕ} (L : Fin n → ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * optimalSimplexWeights L i)⁻¹ * L i ^ 2 =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, L i) ^ 2 := by
  set S : ℝ := ∑ j : Fin n, L j
  by_cases hn : n = 0
  · subst hn; simp
  · by_cases hS : S = 0
    · simp [optimalSimplexWeights_apply, S, hS]
    · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
      have hterm : ∀ i : Fin n,
          ((n : ℝ) * optimalSimplexWeights L i)⁻¹ * L i ^ 2 = (n : ℝ)⁻¹ * S * L i := by
        intro i
        by_cases hLi : L i = 0
        · simp [optimalSimplexWeights_apply, hLi]
        · simp only [optimalSimplexWeights_apply, S]
          field_simp [hnR, hS, hLi]
      simp_rw [hterm, ← Finset.mul_sum]
      have hS_eq : ∑ i : Fin n, L i = S := rfl
      rw [hS_eq]
      ring

/-! ### Two-level composition of samplings -/

/-- Two-level composition of an outer sampling `S` on `Fin n` with inner samplings `S_inner i`
on `Fin (m i)`. -/
@[expose] def composedSampling {Ω₀ : Type*} {n : ℕ} {Ωi : Fin n → Type*} {m : Fin n → ℕ}
    {H : Type*} (S : Ω₀ → (Fin n → H) → H)
    (S_inner : ∀ i : Fin n, Ωi i → (Fin (m i) → H) → H) :
    (Ω₀ × ∀ i : Fin n, Ωi i) → (∀ i : Fin n, Fin (m i) → H) → H :=
  fun ω a ↦ S ω.1 (fun i ↦ S_inner i (ω.2 i) (a i))

/-- Defining formula for `PaperLib.Optimization.composedSampling`. -/
theorem composedSampling_def {Ω₀ : Type*} {n : ℕ} {Ωi : Fin n → Type*} {m : Fin n → ℕ}
    {H : Type*} (S : Ω₀ → (Fin n → H) → H)
    (S_inner : ∀ i : Fin n, Ωi i → (Fin (m i) → H) → H) :
    composedSampling S S_inner =
      fun ω a ↦ S ω.1 (fun i ↦ S_inner i (ω.2 i) (a i)) := rfl

/-- Evaluation of `PaperLib.Optimization.composedSampling`. -/
@[simp, grind =]
theorem composedSampling_apply {Ω₀ : Type*} {n : ℕ} {Ωi : Fin n → Type*} {m : Fin n → ℕ}
    {H : Type*} (S : Ω₀ → (Fin n → H) → H)
    (S_inner : ∀ i : Fin n, Ωi i → (Fin (m i) → H) → H)
    (ω : Ω₀ × ∀ i : Fin n, Ωi i) (a : ∀ i : Fin n, Fin (m i) → H) :
    composedSampling S S_inner ω a = S ω.1 (fun i ↦ S_inner i (ω.2 i) (a i)) := rfl

/-- Pointwise continuity of `PaperLib.Optimization.composedSampling` in the input array `a`. -/
theorem continuous_composedSampling {Ω₀ : Type*} {n : ℕ} {Ωi : Fin n → Type*}
    {m : Fin n → ℕ} {H : Type*} [TopologicalSpace H]
    {S : Ω₀ → (Fin n → H) → H}
    {S_inner : ∀ i : Fin n, Ωi i → (Fin (m i) → H) → H}
    (hS : ∀ ω₀, Continuous (S ω₀))
    (hS_in : ∀ i ωi, Continuous (S_inner i ωi))
    (ω : Ω₀ × ∀ i : Fin n, Ωi i) :
    Continuous (composedSampling S S_inner ω) :=
  (hS ω.1).comp (continuous_pi fun i ↦ (hS_in i (ω.2 i)).comp (continuous_apply i))

private lemma aestronglyMeasurable_caratheodory_comp {Ω₀ Ω₁ E H : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] (μ₀ : Measure Ω₀) (μ₁ : Measure Ω₁)
    [MetricSpace E] [TopologicalSpace.SeparableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H]
    {f : Ω₀ → E → H} (hcont : ∀ ω₀, Continuous (f ω₀))
    (hmeas : ∀ x : E, AEStronglyMeasurable (fun ω₀ ↦ f ω₀ x) μ₀)
    {Y : Ω₁ → E} (hY : StronglyMeasurable Y) :
    AEStronglyMeasurable (fun ω : Ω₀ × Ω₁ ↦ f ω.1 (Y ω.2)) (μ₀.prod μ₁) := by
  classical
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have hD_sub_count : Countable D := hD_count.to_subtype
  have hD_ae : ∀ᵐ ω₀ ∂μ₀, ∀ d : D, f ω₀ d.1 = (hmeas d.1).mk (fun ω ↦ f ω d.1) ω₀ :=
    ae_all_iff.2 fun d ↦ (hmeas d.1).ae_eq_mk
  set N : Set Ω₀ :=
    toMeasurable μ₀ {ω₀ | ¬ ∀ d : D, f ω₀ d.1 = (hmeas d.1).mk (fun ω ↦ f ω d.1) ω₀}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_zero : μ₀ N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hD_ae
  let f' : E → Ω₀ → H := fun x ω₀ ↦ if ω₀ ∈ N then 0 else f ω₀ x
  have hf'_cont : ∀ ω₀, Continuous (fun x : E ↦ f' x ω₀) := by
    intro ω₀
    by_cases hω : ω₀ ∈ N
    · simp only [f', hω]; exact continuous_const
    · simp only [f', hω]; exact hcont ω₀
  have hf'_meas : ∀ x : E, StronglyMeasurable (f' x) := by
    intro x
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.1 (hD_dense x)
    let g : ℕ → Ω₀ → H := fun k ω₀ ↦
      if ω₀ ∈ N then 0 else (hmeas (u k)).mk (fun ω ↦ f ω (u k)) ω₀
    have hg_meas : ∀ k, StronglyMeasurable (g k) := fun k ↦
      StronglyMeasurable.ite hN_meas stronglyMeasurable_const (hmeas (u k)).stronglyMeasurable_mk
    refine stronglyMeasurable_of_tendsto atTop hg_meas (tendsto_pi_nhds.2 fun ω₀ ↦ ?_)
    by_cases hω : ω₀ ∈ N
    · simp [g, f', hω]
    · have hnot : ∀ d : D, f ω₀ d.1 = (hmeas d.1).mk (fun ω ↦ f ω d.1) ω₀ := by
        by_contra hcon
        exact hω (subset_toMeasurable _ _ hcon)
      have hgk : ∀ k, g k ω₀ = f ω₀ (u k) := fun k ↦ by
        simp only [g, hω, ↓reduceIte]
        exact (hnot ⟨u k, hu_mem k⟩).symm
      have hf' : ∀ y, f' y ω₀ = f ω₀ y := fun y ↦ ite_eq_right hω
      have h_tend : Tendsto (fun k ↦ f' (u k) ω₀) atTop (𝓝 (f' x ω₀)) := by
        simp_rw [hf']
        exact ((hcont ω₀).tendsto x).comp hu_tend
      exact h_tend.congr fun k ↦ (hf' (u k)).trans (hgk k).symm
  have h_uncurry : StronglyMeasurable (Function.uncurry f') :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hf'_cont hf'_meas
  have h_comp : StronglyMeasurable (fun ω : Ω₀ × Ω₁ ↦ f' (Y ω.2) ω.1) :=
    h_uncurry.comp_measurable ((hY.measurable.comp measurable_snd).prodMk measurable_fst)
  refine ⟨fun ω : Ω₀ × Ω₁ ↦ f' (Y ω.2) ω.1, h_comp, ?_⟩
  have hN_ae : ∀ᵐ ω₀ ∂μ₀, ω₀ ∉ N := ae_iff.2 (by simpa using hN_zero)
  have hfst : ∀ᵐ ω : Ω₀ × Ω₁ ∂(μ₀.prod μ₁), ω.1 ∉ N :=
    (Measure.quasiMeasurePreserving_fst (μ := μ₀) (ν := μ₁)).ae hN_ae
  filter_upwards [hfst] with ω hω
  simp [f', hω]

private lemma aestronglyMeasurable_composedSampling {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {n : ℕ} {Ωi : Fin n → Type*} [∀ i, MeasurableSpace (Ωi i)] {m : Fin n → ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ₀ : Measure Ω₀} {μi : ∀ i : Fin n, Measure (Ωi i)} [∀ i, IsProbabilityMeasure (μi i)]
    {S : Ω₀ → (Fin n → H) → H} {A B : ℝ} {w : Fin n → ℝ}
    {S_inner : ∀ i : Fin n, Ωi i → (Fin (m i) → H) → H} {A_i B_i : Fin n → ℝ}
    {w_i : ∀ i : Fin n, Fin (m i) → ℝ}
    (hS : IsWeightedABSampling μ₀ S A B w)
    (hS_in : ∀ i : Fin n, IsWeightedABSampling (μi i) (S_inner i) (A_i i) (B_i i) (w_i i))
    (a : ∀ i : Fin n, Fin (m i) → H) :
    AEStronglyMeasurable (fun ω ↦ composedSampling S S_inner ω a) (μ₀.prod (Measure.pi μi)) := by
  let X : ∀ i : Fin n, Ωi i → H := fun i ωi ↦ S_inner i ωi (a i)
  have hX_meas : ∀ i : Fin n, AEStronglyMeasurable (X i) (μi i) :=
    fun i ↦ ((hS_in i).memLp (a i)).aestronglyMeasurable
  let Y : ∀ i : Fin n, Ωi i → H := fun i ↦ (hX_meas i).mk (X i)
  have hY_sm : ∀ i : Fin n, StronglyMeasurable (Y i) :=
    fun i ↦ (hX_meas i).stronglyMeasurable_mk
  have hY_ae : ∀ i : Fin n, X i =ᵐ[μi i] Y i :=
    fun i ↦ (hX_meas i).ae_eq_mk
  borelize H
  let E_sub : Fin n → Type _ := fun i ↦ ↥(Set.range (Y i))
  have h_sep : ∀ i : Fin n, TopologicalSpace.SeparableSpace (E_sub i) :=
    fun i ↦ (hY_sm i).isSeparable_range.separableSpace
  let E := ∀ i : Fin n, E_sub i
  have hE_sc : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  let Y_pi : (∀ i : Fin n, Ωi i) → E := fun ωin i ↦ ⟨Y i (ωin i), Set.mem_range_self _⟩
  have hY_pi_sm : StronglyMeasurable Y_pi :=
    Measurable.stronglyMeasurable
      (Measurable.of_eval fun i ↦ (hY_sm i).measurable.subtype_mk.comp (measurable_pi_apply i))
  have h_car := aestronglyMeasurable_caratheodory_comp μ₀ (Measure.pi μi)
    (f := fun ω₀ (b : E) ↦ S ω₀ (fun i ↦ (b i).1))
    (fun ω₀ ↦ (hS.continuous ω₀).comp
      (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)))
    (fun b ↦ (hS.memLp (fun i ↦ (b i).1)).aestronglyMeasurable)
    hY_pi_sm
  refine h_car.congr ?_
  have h_pi_ae : ∀ᵐ ωin ∂(Measure.pi μi), ∀ i : Fin n, X i (ωin i) = Y i (ωin i) :=
    ae_all_iff.2 fun i ↦ (Measure.quasiMeasurePreserving_eval μi i).ae_eq_comp (hY_ae i)
  have h_prod_ae : ∀ᵐ ω : Ω₀ × (∀ i : Fin n, Ωi i) ∂(μ₀.prod (Measure.pi μi)),
      ∀ i : Fin n, X i (ω.2 i) = Y i (ω.2 i) :=
    Measure.quasiMeasurePreserving_snd.ae h_pi_ae
  filter_upwards [h_prod_ae] with ω hω
  simp only [composedSampling_apply, Y_pi]
  congr 1
  ext i
  exact (hω i).symm

/-- Square-integrability (`MemLp · 2`) of `PaperLib.Optimization.composedSampling` with respect to
the product probability measure `μ₀.prod (Measure.pi μi)`. -/
theorem memLp_composedSampling {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {n : ℕ} {Ωi : Fin n → Type*} [∀ i, MeasurableSpace (Ωi i)] {m : Fin n → ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {μi : ∀ i : Fin n, Measure (Ωi i)} [∀ i, IsProbabilityMeasure (μi i)]
    {S : Ω₀ → (Fin n → H) → H} {A B : ℝ} {w : Fin n → ℝ}
    {S_inner : ∀ i : Fin n, Ωi i → (Fin (m i) → H) → H} {A_i B_i : Fin n → ℝ}
    {w_i : ∀ i : Fin n, Fin (m i) → ℝ}
    (hS : IsWeightedABSampling μ₀ S A B w)
    (hS_in : ∀ i : Fin n,
      IsWeightedABSampling (μi i) (S_inner i) (A_i i) (B_i i) (w_i i))
    (a : ∀ i : Fin n, Fin (m i) → H) :
    MemLp (fun ω ↦ composedSampling S S_inner ω a) 2 (μ₀.prod (Measure.pi μi)) := by
  have haesm := aestronglyMeasurable_composedSampling hS hS_in a
  refine (memLp_two_iff_integrable_sq_norm haesm).2 ?_
  have haesm_sq : AEStronglyMeasurable
      (fun ω : Ω₀ × (∀ i : Fin n, Ωi i) ↦ ‖composedSampling S S_inner ω a‖ ^ 2)
      (μ₀.prod (Measure.pi μi)) :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable haesm
  rw [integrable_prod_iff' haesm_sq]
  refine ⟨Eventually.of_forall fun ωin ↦ ?_, ?_⟩
  · exact PaperLib.ProbabilityTheory.memLp_two_integrable_norm_sq
      (hS.memLp (fun i ↦ S_inner i (ωin i) (a i)))
  · have h_int_meas : AEStronglyMeasurable
        (fun ωin : ∀ i : Fin n, Ωi i ↦
          ∫ ω₀, ‖‖S ω₀ (fun i ↦ S_inner i (ωin i) (a i))‖ ^ 2‖ ∂μ₀)
        (Measure.pi μi) :=
      haesm_sq.norm.prod_swap.integral_prod_right'
    let G : (∀ i : Fin n, Ωi i) → ℝ := fun ωin ↦
      (A + 1) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖S_inner i (ωin i) (a i)‖ ^ 2)
    have hG_int : Integrable G (Measure.pi μi) := by
      refine Integrable.const_mul (Integrable.const_mul (integrable_finsetSum _ fun i _ ↦ ?_) _) _
      exact Integrable.const_mul
        (integrable_comp_eval
          (PaperLib.ProbabilityTheory.memLp_two_integrable_norm_sq ((hS_in i).memLp (a i)))) _
    refine hG_int.mono' h_int_meas (Eventually.of_forall fun ωin ↦ ?_)
    let x : Fin n → H := fun i ↦ S_inner i (ωin i) (a i)
    have h_inner_eq : (∫ ω₀, ‖‖composedSampling S S_inner (ω₀, ωin) a‖ ^ 2‖ ∂μ₀) =
        ∫ ω₀, ‖S ω₀ x‖ ^ 2 ∂μ₀ := by
      refine integral_congr_ae (Eventually.of_forall fun ω₀ ↦ ?_)
      simp only [composedSampling_apply, Real.norm_of_nonneg (sq_nonneg _), x]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), h_inner_eq,
      PaperLib.ProbabilityTheory.integral_norm_sq_eq_variance_add_norm_sq (hS.memLp x),
      hS.unbiased x]
    have hvar := hS.variance_le x
    have hjen := weighted_sum_norm_sq_ge_norm_avg_sq hS.weights x
    have h1B : 1 - B ≤ 1 := sub_le_self 1 hS.B_nonneg
    have havg_nn : 0 ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, x i‖ ^ 2 := sq_nonneg _
    have hterm2 : (1 - B) * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, x i‖ ^ 2 ≤
        1 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖x i‖ ^ 2) := by
      calc (1 - B) * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, x i‖ ^ 2
          ≤ 1 * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, x i‖ ^ 2 := mul_le_mul_of_nonneg_right h1B havg_nn
        _ ≤ 1 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖x i‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hjen zero_le_one
    linarith

/-- Unbiasedness of `PaperLib.Optimization.composedSampling` with respect to
`μ₀.prod (Measure.pi μi)`. -/
theorem integral_composedSampling {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {n : ℕ} {Ωi : Fin n → Type*} [∀ i, MeasurableSpace (Ωi i)] {m : Fin n → ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {μi : ∀ i : Fin n, Measure (Ωi i)} [∀ i, IsProbabilityMeasure (μi i)]
    {S : Ω₀ → (Fin n → H) → H} {A B : ℝ} {w : Fin n → ℝ}
    {S_inner : ∀ i : Fin n, Ωi i → (Fin (m i) → H) → H} {A_i B_i : Fin n → ℝ}
    {w_i : ∀ i : Fin n, Fin (m i) → ℝ}
    (hS : IsWeightedABSampling μ₀ S A B w)
    (hS_in : ∀ i : Fin n,
      IsWeightedABSampling (μi i) (S_inner i) (A_i i) (B_i i) (w_i i))
    (a : ∀ i : Fin n, Fin (m i) → H) :
    ∫ ω, composedSampling S S_inner ω a ∂(μ₀.prod (Measure.pi μi)) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (m i : ℝ)⁻¹ • ∑ j : Fin (m i), a i j := by
  have hint := (memLp_composedSampling hS hS_in a).integrable one_le_two
  rw [integral_prod_symm _ hint]
  have h_inner : ∀ ωin : ∀ i : Fin n, Ωi i,
      (∫ ω₀, composedSampling S S_inner (ω₀, ωin) a ∂μ₀) =
        (n : ℝ)⁻¹ • ∑ i : Fin n, S_inner i (ωin i) (a i) :=
    fun ωin ↦ hS.unbiased (fun i ↦ S_inner i (ωin i) (a i))
  simp_rw [h_inner]
  have hint_i : ∀ i : Fin n,
      Integrable (fun ωin : ∀ k : Fin n, Ωi k ↦ S_inner i (ωin i) (a i)) (Measure.pi μi) :=
    fun i ↦ integrable_comp_eval (((hS_in i).memLp (a i)).integrable one_le_two)
  rw [integral_smul, integral_finsetSum _ fun i _ ↦ hint_i i]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_comp_eval ((hS_in i).memLp (a i)).aestronglyMeasurable, (hS_in i).unbiased (a i)]

private lemma composedSampling_variance_le_inner_integral {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {n : ℕ} {Ωi : Fin n → Type*} [∀ i, MeasurableSpace (Ωi i)] {m : Fin n → ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {μi : ∀ i : Fin n, Measure (Ωi i)} [∀ i, IsProbabilityMeasure (μi i)]
    {S : Ω₀ → (Fin n → H) → H} {A B : ℝ} {w : Fin n → ℝ}
    {S_inner : ∀ i : Fin n, Ωi i → (Fin (m i) → H) → H} {A_i B_i : Fin n → ℝ}
    {w_i : ∀ i : Fin n, Fin (m i) → ℝ}
    (hS : IsWeightedABSampling μ₀ S A B w)
    (hS_in : ∀ i : Fin n,
      IsWeightedABSampling (μi i) (S_inner i) (A_i i) (B_i i) (w_i i))
    (a : ∀ i : Fin n, Fin (m i) → H) :
    let abar : Fin n → H := fun i ↦ (m i : ℝ)⁻¹ • ∑ j : Fin (m i), a i j
    let atot : H := (n : ℝ)⁻¹ • ∑ i : Fin n, abar i
    ∫ ω, ‖composedSampling S S_inner ω a - atot‖ ^ 2 ∂(μ₀.prod (Measure.pi μi)) ≤
      (∑ i : Fin n, (n : ℝ)⁻¹ * ((n : ℝ) * w i)⁻¹ *
        ((A + (1 - B) * w i) * ∫ ωi, ‖S_inner i ωi (a i) - abar i‖ ^ 2 ∂(μi i) +
          A * ‖abar i‖ ^ 2)) -
        B * ‖atot‖ ^ 2 := by
  intro abar atot
  let X : ∀ i : Fin n, Ωi i → H := fun i ωi ↦ S_inner i ωi (a i)
  let Y : ∀ i : Fin n, Ωi i → H := fun i ωi ↦ X i ωi - abar i
  have hY_lp : ∀ i : Fin n, MemLp (Y i) 2 (μi i) :=
    fun i ↦ ((hS_in i).memLp (a i)).sub (memLp_const (abar i))
  have hY_zero : ∀ i : Fin n, ∫ ωi, Y i ωi ∂(μi i) = 0 := by
    intro i
    rw [integral_sub (((hS_in i).memLp (a i)).integrable one_le_two) (integrable_const _),
      (hS_in i).unbiased (a i), integral_const, probReal_univ, one_smul, sub_self]
  have hF_lp : MemLp (fun ω : Ω₀ × (∀ i : Fin n, Ωi i) ↦
      composedSampling S S_inner ω a - atot) 2 (μ₀.prod (Measure.pi μi)) :=
    (memLp_composedSampling hS hS_in a).sub (memLp_const atot)
  rw [integral_prod_symm _ (PaperLib.ProbabilityTheory.memLp_two_integrable_norm_sq hF_lp)]
  let M : (∀ i : Fin n, Ωi i) → H := fun ωin ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, X i (ωin i)
  have hM_sub : ∀ ωin : ∀ i : Fin n, Ωi i,
      M ωin - atot = (n : ℝ)⁻¹ • ∑ i : Fin n, Y i (ωin i) := by
    intro ωin
    simp only [M, atot, Y, Finset.sum_sub_distrib, smul_sub]
  have hM_lp : MemLp M 2 (Measure.pi μi) := by
    have hsum_lp := (memLp_finsetSum' Finset.univ fun i _ ↦
      PaperLib.ProbabilityTheory.memLp_eval_pi μi
        (fun j ↦ (hS_in j).memLp (a j)) i).const_smul (n : ℝ)⁻¹
    refine hsum_lp.ae_eq (Eventually.of_forall fun ωin ↦ ?_)
    simp only [M, Pi.smul_apply, Finset.sum_apply, X]
  have hM_mean : ∫ ωin, M ωin ∂(Measure.pi μi) = atot := by
    have hint_X : ∀ i : Fin n,
        Integrable (fun ωin : ∀ k : Fin n, Ωi k ↦ X i (ωin i)) (Measure.pi μi) :=
      fun i ↦ integrable_comp_eval (((hS_in i).memLp (a i)).integrable one_le_two)
    simp only [M]
    rw [integral_smul, integral_finsetSum _ fun i _ ↦ hint_X i]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_comp_eval ((hS_in i).memLp (a i)).aestronglyMeasurable, (hS_in i).unbiased (a i)]
  let G : (∀ i : Fin n, Ωi i) → ℝ := fun ωin ↦
    A * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖X i (ωin i)‖ ^ 2) -
      B * ‖M ωin‖ ^ 2 + ‖M ωin - atot‖ ^ 2
  have hint_X_sq : ∀ i : Fin n,
      Integrable (fun ωin : ∀ k : Fin n, Ωi k ↦ ‖X i (ωin i)‖ ^ 2) (Measure.pi μi) :=
    fun i ↦ integrable_comp_eval
      (PaperLib.ProbabilityTheory.memLp_two_integrable_norm_sq ((hS_in i).memLp (a i)))
  have h1_int : Integrable (fun ωin : ∀ k : Fin n, Ωi k ↦
      A * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖X i (ωin i)‖ ^ 2))
      (Measure.pi μi) :=
    (integrable_finsetSum _ fun i _ ↦ (hint_X_sq i).const_mul _).const_mul _ |>.const_mul _
  have h2_int : Integrable (fun ωin ↦ B * ‖M ωin‖ ^ 2) (Measure.pi μi) :=
    (PaperLib.ProbabilityTheory.memLp_two_integrable_norm_sq hM_lp).const_mul B
  have h12_int : Integrable (fun ωin ↦
      A * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖X i (ωin i)‖ ^ 2) -
        B * ‖M ωin‖ ^ 2) (Measure.pi μi) :=
    h1_int.sub h2_int
  have h3_int : Integrable (fun ωin ↦ ‖M ωin - atot‖ ^ 2) (Measure.pi μi) :=
    PaperLib.ProbabilityTheory.memLp_two_integrable_norm_sq (hM_lp.sub (memLp_const atot))
  have hG_int : Integrable G (Measure.pi μi) := h12_int.add h3_int
  have h_pt_le : ∀ ωin : ∀ i : Fin n, Ωi i,
      (∫ ω₀, ‖composedSampling S S_inner (ω₀, ωin) a - atot‖ ^ 2 ∂μ₀) ≤ G ωin := by
    intro ωin
    let x : Fin n → H := fun i ↦ X i (ωin i)
    have hx_mem : MemLp (fun ω₀ ↦ S ω₀ x) 2 μ₀ := hS.memLp x
    rw [show (fun ω₀ ↦ ‖composedSampling S S_inner (ω₀, ωin) a - atot‖ ^ 2) =
        fun ω₀ ↦ ‖S ω₀ x - atot‖ ^ 2 from rfl,
      PaperLib.ProbabilityTheory.integral_norm_sub_eq_variance_add_norm_sq hx_mem atot,
      hS.unbiased x]
    change (∫ ω₀, ‖S ω₀ x - (n : ℝ)⁻¹ • ∑ i : Fin n, x i‖ ^ 2 ∂μ₀) +
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, x i - atot‖ ^ 2 ≤
      A * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖x i‖ ^ 2) -
        B * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, x i‖ ^ 2 + ‖(n : ℝ)⁻¹ • ∑ i : Fin n, x i - atot‖ ^ 2
    gcongr
    exact hS.variance_le x
  have h_step1 : (∫ ωin, ∫ ω₀, ‖composedSampling S S_inner (ω₀, ωin) a - atot‖ ^ 2 ∂μ₀
      ∂(Measure.pi μi)) ≤ ∫ ωin, G ωin ∂(Measure.pi μi) :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      hG_int (Eventually.of_forall h_pt_le)
  have hG_eq : ∫ ωin, G ωin ∂(Measure.pi μi) =
      (∑ i : Fin n, (n : ℝ)⁻¹ * ((n : ℝ) * w i)⁻¹ *
        ((A + (1 - B) * w i) * ∫ ωi, ‖Y i ωi‖ ^ 2 ∂(μi i) + A * ‖abar i‖ ^ 2)) -
        B * ‖atot‖ ^ 2 := by
    simp only [G]
    rw [integral_add h12_int h3_int, integral_sub h1_int h2_int]
    have h_term1 : (∫ ωin : ∀ k : Fin n, Ωi k,
        A * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖X i (ωin i)‖ ^ 2)
        ∂(Measure.pi μi)) =
        ∑ i : Fin n, (n : ℝ)⁻¹ * ((n : ℝ) * w i)⁻¹ *
          (A * ((∫ ωi, ‖Y i ωi‖ ^ 2 ∂(μi i)) + ‖abar i‖ ^ 2)) := by
      rw [integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun i _ ↦ (hint_X_sq i).const_mul _]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hint_sq_i :=
        PaperLib.ProbabilityTheory.memLp_two_integrable_norm_sq ((hS_in i).memLp (a i))
      rw [integral_const_mul, integral_comp_eval hint_sq_i.aestronglyMeasurable,
        PaperLib.ProbabilityTheory.integral_norm_sq_eq_variance_add_norm_sq ((hS_in i).memLp (a i)),
        (hS_in i).unbiased (a i)]
      ring
    have h_M_sq : ∫ ωin, ‖M ωin‖ ^ 2 ∂(Measure.pi μi) =
        (∫ ωin, ‖M ωin - atot‖ ^ 2 ∂(Measure.pi μi)) + ‖atot‖ ^ 2 := by
      have hm2 := PaperLib.ProbabilityTheory.integral_norm_sq_eq_variance_add_norm_sq hM_lp
      rwa [hM_mean] at hm2
    have h_M_var : ∫ ωin, ‖M ωin - atot‖ ^ 2 ∂(Measure.pi μi) =
        (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∫ ωi, ‖Y i ωi‖ ^ 2 ∂(μi i) := by
      simp_rw [hM_sub]
      exact PaperLib.ProbabilityTheory.integral_pi_smul_sum_norm_sq μi (n : ℝ)⁻¹ hY_lp hY_zero
    rw [h_term1, integral_const_mul, h_M_sq, h_M_var]
    have h_var_split : (1 - B) * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∫ ωi, ‖Y i ωi‖ ^ 2 ∂(μi i)) =
        ∑ i : Fin n, (n : ℝ)⁻¹ * ((n : ℝ) * w i)⁻¹ *
          ((1 - B) * w i * ∫ ωi, ‖Y i ωi‖ ^ 2 ∂(μi i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hwi : w i ≠ 0 := (hS.weights.pos i).ne'
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hS.weights.pos_card
      field_simp [hn_pos.ne', hwi]
    calc (∑ i : Fin n, (n : ℝ)⁻¹ * ((n : ℝ) * w i)⁻¹ *
            (A * ((∫ ωi, ‖Y i ωi‖ ^ 2 ∂(μi i)) + ‖abar i‖ ^ 2))) -
          B * ((n : ℝ)⁻¹ ^ 2 * (∑ i : Fin n, ∫ ωi, ‖Y i ωi‖ ^ 2 ∂(μi i)) + ‖atot‖ ^ 2) +
          (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∫ ωi, ‖Y i ωi‖ ^ 2 ∂(μi i)
        = (∑ i : Fin n, (n : ℝ)⁻¹ * ((n : ℝ) * w i)⁻¹ *
            (A * ((∫ ωi, ‖Y i ωi‖ ^ 2 ∂(μi i)) + ‖abar i‖ ^ 2))) +
          (1 - B) * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∫ ωi, ‖Y i ωi‖ ^ 2 ∂(μi i)) -
          B * ‖atot‖ ^ 2 := by ring
      _ = (∑ i : Fin n, (n : ℝ)⁻¹ * ((n : ℝ) * w i)⁻¹ *
            ((A + (1 - B) * w i) * ∫ ωi, ‖Y i ωi‖ ^ 2 ∂(μi i) + A * ‖abar i‖ ^ 2)) -
          B * ‖atot‖ ^ 2 := by
        rw [h_var_split, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
  exact h_step1.trans_eq hG_eq

/-- Sharp split variance bound for `PaperLib.Optimization.composedSampling` of weighted `(A, B)`
samplings when `B ≤ 1`, separating the inner client-sampling variance terms from the outer sampling
variance terms. -/
theorem composedSampling_variance_split_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {n : ℕ} {Ωi : Fin n → Type*} [∀ i, MeasurableSpace (Ωi i)] {m : Fin n → ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {μi : ∀ i : Fin n, Measure (Ωi i)} [∀ i, IsProbabilityMeasure (μi i)]
    {S : Ω₀ → (Fin n → H) → H} {A B : ℝ} {w : Fin n → ℝ}
    {S_inner : ∀ i : Fin n, Ωi i → (Fin (m i) → H) → H} {A_i B_i : Fin n → ℝ}
    {w_i : ∀ i : Fin n, Fin (m i) → ℝ}
    (hS : IsWeightedABSampling μ₀ S A B w) (hB1 : B ≤ 1)
    (hS_in : ∀ i : Fin n,
      IsWeightedABSampling (μi i) (S_inner i) (A_i i) (B_i i) (w_i i))
    (a : ∀ i : Fin n, Fin (m i) → H) :
    let abar : Fin n → H := fun i ↦ (m i : ℝ)⁻¹ • ∑ j : Fin (m i), a i j
    let atot : H := (n : ℝ)⁻¹ • ∑ i : Fin n, abar i
    ∫ ω, ‖composedSampling S S_inner ω a - atot‖ ^ 2 ∂(μ₀.prod (Measure.pi μi)) ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, (A * ((n : ℝ) * w i)⁻¹ + (1 - B) * (n : ℝ)⁻¹) *
        (A_i i * ((m i : ℝ)⁻¹ * ∑ j : Fin (m i), ((m i : ℝ) * w_i i j)⁻¹ * ‖a i j‖ ^ 2) -
          B_i i * ‖abar i‖ ^ 2) +
        A * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖abar i‖ ^ 2) -
        B * ‖atot‖ ^ 2 := by
  intro abar atot
  have h_base := composedSampling_variance_le_inner_integral hS hS_in a
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hS.weights.pos_card
  have h_sum_le :
      (∑ i : Fin n, (n : ℝ)⁻¹ * ((n : ℝ) * w i)⁻¹ *
        ((A + (1 - B) * w i) * ∫ ωi, ‖S_inner i ωi (a i) - abar i‖ ^ 2 ∂(μi i) +
          A * ‖abar i‖ ^ 2)) ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, (A * ((n : ℝ) * w i)⁻¹ + (1 - B) * (n : ℝ)⁻¹) *
        (A_i i * ((m i : ℝ)⁻¹ * ∑ j : Fin (m i), ((m i : ℝ) * w_i i j)⁻¹ * ‖a i j‖ ^ 2) -
          B_i i * ‖abar i‖ ^ 2) +
        A * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * w i)⁻¹ * ‖abar i‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hwi : w i ≠ 0 := (hS.weights.pos i).ne'
    have h_coeff_nn : 0 ≤ A + (1 - B) * w i :=
      add_nonneg hS.A_nonneg (mul_nonneg (sub_nonneg.2 hB1) (hS.weights.nonneg i))
    have h_outer_nn : 0 ≤ (n : ℝ)⁻¹ * ((n : ℝ) * w i)⁻¹ :=
      mul_nonneg (inv_nonneg.2 hn_pos.le)
        (inv_nonneg.2 (mul_nonneg hn_pos.le (hS.weights.nonneg i)))
    have h_var_i := (hS_in i).variance_le (a i)
    have h_term_le :
        (n : ℝ)⁻¹ * ((n : ℝ) * w i)⁻¹ *
          ((A + (1 - B) * w i) * ∫ ωi, ‖S_inner i ωi (a i) - abar i‖ ^ 2 ∂(μi i) +
            A * ‖abar i‖ ^ 2) ≤
        (n : ℝ)⁻¹ * ((n : ℝ) * w i)⁻¹ *
          ((A + (1 - B) * w i) *
            (A_i i * ((m i : ℝ)⁻¹ * ∑ j : Fin (m i), ((m i : ℝ) * w_i i j)⁻¹ * ‖a i j‖ ^ 2) -
              B_i i * ‖abar i‖ ^ 2) +
            A * ‖abar i‖ ^ 2) := by
      gcongr
    refine h_term_le.trans_eq ?_
    field_simp [hn_pos.ne', hwi]
  linarith

/-- Variance bound for the two-level composition `PaperLib.Optimization.composedSampling` of
weighted `(A, B)` samplings when `B ≤ 1`. -/
theorem composedSampling_variance_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {n : ℕ} {Ωi : Fin n → Type*} [∀ i, MeasurableSpace (Ωi i)] {m : Fin n → ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {μi : ∀ i : Fin n, Measure (Ωi i)} [∀ i, IsProbabilityMeasure (μi i)]
    {S : Ω₀ → (Fin n → H) → H} {A B : ℝ} {w : Fin n → ℝ}
    {S_inner : ∀ i : Fin n, Ωi i → (Fin (m i) → H) → H} {A_i B_i : Fin n → ℝ}
    {w_i : ∀ i : Fin n, Fin (m i) → ℝ}
    (hS : IsWeightedABSampling μ₀ S A B w) (hB1 : B ≤ 1)
    (hS_in : ∀ i : Fin n,
      IsWeightedABSampling (μi i) (S_inner i) (A_i i) (B_i i) (w_i i))
    (a : ∀ i : Fin n, Fin (m i) → H) :
    ∫ ω, ‖composedSampling S S_inner ω a -
        (n : ℝ)⁻¹ • ∑ i : Fin n, (m i : ℝ)⁻¹ • ∑ j : Fin (m i), a i j‖ ^ 2
        ∂(μ₀.prod (Measure.pi μi)) ≤
      (∑ i : Fin n, (n : ℝ)⁻¹ * ((n : ℝ) * w i)⁻¹ *
        ((A + (1 - B) * w i) * A_i i +
          max (A * (1 - B_i i) - (1 - B) * w i * B_i i) 0) *
        ((m i : ℝ)⁻¹ * ∑ j : Fin (m i), ((m i : ℝ) * w_i i j)⁻¹ * ‖a i j‖ ^ 2)) -
        B * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (m i : ℝ)⁻¹ • ∑ j : Fin (m i), a i j‖ ^ 2 := by
  let abar : Fin n → H := fun i ↦ (m i : ℝ)⁻¹ • ∑ j : Fin (m i), a i j
  refine (composedSampling_variance_le_inner_integral hS hS_in a).trans ?_
  refine sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ ?_) _
  let Q : ℝ := (m i : ℝ)⁻¹ * ∑ j : Fin (m i), ((m i : ℝ) * w_i i j)⁻¹ * ‖a i j‖ ^ 2
  have h_coeff_nn : 0 ≤ A + (1 - B) * w i :=
    add_nonneg hS.A_nonneg (mul_nonneg (sub_nonneg.2 hB1) (hS.weights.nonneg i))
  have h_outer_nn : 0 ≤ (n : ℝ)⁻¹ * ((n : ℝ) * w i)⁻¹ :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
      (inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg n) (hS.weights.nonneg i)))
  rw [mul_assoc ((n : ℝ)⁻¹ * ((n : ℝ) * w i)⁻¹) _ Q]
  refine mul_le_mul_of_nonneg_left ?_ h_outer_nn
  have h_var_i : ∫ ωi, ‖S_inner i ωi (a i) - abar i‖ ^ 2 ∂(μi i) ≤
      A_i i * Q - B_i i * ‖abar i‖ ^ 2 :=
    (hS_in i).variance_le (a i)
  have h_jen_i : ‖abar i‖ ^ 2 ≤ Q :=
    weighted_sum_norm_sq_ge_norm_avg_sq (hS_in i).weights (a i)
  let c : ℝ := A * (1 - B_i i) - (1 - B) * w i * B_i i
  calc (A + (1 - B) * w i) * ∫ ωi, ‖S_inner i ωi (a i) - abar i‖ ^ 2 ∂(μi i) + A * ‖abar i‖ ^ 2
      ≤ (A + (1 - B) * w i) * (A_i i * Q - B_i i * ‖abar i‖ ^ 2) + A * ‖abar i‖ ^ 2 := by
        gcongr
    _ = (A + (1 - B) * w i) * A_i i * Q + c * ‖abar i‖ ^ 2 := by
        simp only [c]; ring
    _ ≤ (A + (1 - B) * w i) * A_i i * Q + max c 0 * ‖abar i‖ ^ 2 := by
        gcongr
        exact le_max_left c 0
    _ ≤ (A + (1 - B) * w i) * A_i i * Q + max c 0 * Q := by
        gcongr
    _ = ((A + (1 - B) * w i) * A_i i + max c 0) * Q := by ring

/-- Simplified variance bound for `PaperLib.Optimization.composedSampling` when each inner sampling
satisfies `B_i i ≤ 1`. -/
theorem composedSampling_variance_le_of_le_one {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {n : ℕ} {Ωi : Fin n → Type*} [∀ i, MeasurableSpace (Ωi i)] {m : Fin n → ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {μi : ∀ i : Fin n, Measure (Ωi i)} [∀ i, IsProbabilityMeasure (μi i)]
    {S : Ω₀ → (Fin n → H) → H} {A B : ℝ} {w : Fin n → ℝ}
    {S_inner : ∀ i : Fin n, Ωi i → (Fin (m i) → H) → H} {A_i B_i : Fin n → ℝ}
    {w_i : ∀ i : Fin n, Fin (m i) → ℝ}
    (hS : IsWeightedABSampling μ₀ S A B w) (hB1 : B ≤ 1)
    (hS_in : ∀ i : Fin n,
      IsWeightedABSampling (μi i) (S_inner i) (A_i i) (B_i i) (w_i i))
    (hBi1 : ∀ i : Fin n, B_i i ≤ 1)
    (a : ∀ i : Fin n, Fin (m i) → H) :
    ∫ ω, ‖composedSampling S S_inner ω a -
        (n : ℝ)⁻¹ • ∑ i : Fin n, (m i : ℝ)⁻¹ • ∑ j : Fin (m i), a i j‖ ^ 2
        ∂(μ₀.prod (Measure.pi μi)) ≤
      (∑ i : Fin n, (n : ℝ)⁻¹ * ((n : ℝ) * w i)⁻¹ *
        ((A + (1 - B) * w i) * A_i i + A * (1 - B_i i)) *
        ((m i : ℝ)⁻¹ * ∑ j : Fin (m i), ((m i : ℝ) * w_i i j)⁻¹ * ‖a i j‖ ^ 2)) -
        B * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (m i : ℝ)⁻¹ • ∑ j : Fin (m i), a i j‖ ^ 2 := by
  refine (composedSampling_variance_le hS hB1 hS_in a).trans ?_
  refine sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ ?_) _
  have h_outer_nn : 0 ≤ (n : ℝ)⁻¹ * ((n : ℝ) * w i)⁻¹ :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
      (inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg n) (hS.weights.nonneg i)))
  have hQ_nn : 0 ≤ (m i : ℝ)⁻¹ *
      ∑ j : Fin (m i), ((m i : ℝ) * w_i i j)⁻¹ * ‖a i j‖ ^ 2 :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg (m i)))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg (m i)) ((hS_in i).weights.nonneg j)))
        (sq_nonneg _))
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h_outer_nn) hQ_nn
  have h_sub_nn : 0 ≤ (1 - B) * w i * B_i i :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 hB1) (hS.weights.nonneg i)) (hS_in i).B_nonneg
  have h_A1B_nn : 0 ≤ A * (1 - B_i i) :=
    mul_nonneg hS.A_nonneg (sub_nonneg.2 (hBi1 i))
  have hmax : max (A * (1 - B_i i) - (1 - B) * w i * B_i i) 0 ≤ A * (1 - B_i i) :=
    max_le (sub_le_self _ h_sub_nn) h_A1B_nn
  linarith

end PaperLib.Optimization

end
