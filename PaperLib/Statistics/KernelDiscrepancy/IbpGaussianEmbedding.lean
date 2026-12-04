module

public import PaperLib.Statistics.KernelDiscrepancy.IbpGaussianKernel
public import PaperLib.Probability.EmpiricalProcess.CubeContinuousApprox
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Bounded `L²(ℝ^d)` Nuclear IBP Embedding of Empirical Process Functions

This module lifts the pointwise multivariate integration-by-parts (IBP) kernel embedding
`ProbabilityTheory.ibpGaussianEval` to a bounded linear operator
`ProbabilityTheory.ibpGaussianL2Op` from `lp (fun _ : Cube01 d ↦ ℝ) ⊤` into
`Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))`:

1. **Nuclear Taylor-series decomposition and Hahn--Banach extension**: decomposes the derivative
   kernel factor on `[0, 1]^d × ℝ^d` into an absolutely summable rank-one product series, extends
   each slice functional from the measurable subspace to all of `ℓ^∞(Cube01 d)` via Hahn--Banach,
   and sums the operator series in `ℓ^∞(Cube01 d) →L[ℝ] L²(ℝ^d)`.
2. **Almost-everywhere pointwise identification** (`ProbabilityTheory.ibpGaussianL2Op_ae_eq`,
   `ProbabilityTheory.ibpGaussianL2Op_ae_eq_of_measurable`, `ProbabilityTheory.ibpGaussianL2OpCont`,
   `ProbabilityTheory.ibpGaussianL2OpCont_ae_eq`): shows that on functions with measurable
   coordinate slices, `ibpGaussianL2Op σ hσ D` agrees `volume`-a.e. with
   `(σ * √(π / 2))⁻¹ ^ (d / 2) * ibpGaussianEval d σ w D`.
3. **MMD Hilbert-norm identity** (`ProbabilityTheory.norm_sq_ibpGaussianL2Op_cubeCdf_sub`,
   `ProbabilityTheory.ibpGaussianL2Op_cubeCdf_sub_ne_zero`): identifies
   `‖ibpGaussianL2Op σ hσ (cubeCdf ν₁ - cubeCdf ν₂)‖^2` with
   `gaussianMmdSq (√2 * σ) (ν₁.map (toEuclideanCube d)) (ν₂.map (toEuclideanCube d))`.

## Main declarations

- `ProbabilityTheory.ibpGaussianL2Op`, `ProbabilityTheory.ibpGaussianL2Op_ae_eq`,
  `ProbabilityTheory.ibpGaussianL2Op_ae_eq_of_measurable`
- `ProbabilityTheory.ibpGaussianL2OpCont`, `ProbabilityTheory.ibpGaussianL2OpCont_def`,
  `ProbabilityTheory.ibpGaussianL2OpCont_ae_eq`
- `ProbabilityTheory.norm_sq_ibpGaussianL2Op_cubeCdf_sub`,
  `ProbabilityTheory.ibpGaussianL2Op_cubeCdf_sub_ne_zero`
-/

public section

noncomputable section

open Filter Finset MeasureTheory InnerProductSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

section IbpGaussianL2Section

private lemma continuous_finset_prod_prop {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def ibpScale (d : ℕ) (σ : ℝ) : ℝ :=
  (Real.sqrt (σ * Real.sqrt (Real.pi / 2)))⁻¹ ^ d

private lemma sq_ibpScale {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    (ibpScale d σ) ^ 2 = (σ * Real.sqrt (Real.pi / 2))⁻¹ ^ d := by
  have hpos : 0 ≤ σ * Real.sqrt (Real.pi / 2) := by positivity
  rw [ibpScale, ← pow_mul, mul_comm d 2, pow_mul, inv_pow, Real.sq_sqrt hpos]

private def ibpTermU (σ : ℝ) : ℕ → ℝ → ℝ
  | 0, u => (-2 * u / σ ^ 2) * Real.exp (-u ^ 2 / σ ^ 2)
  | k + 1, u =>
    ((2 / σ ^ 2) ^ (k + 1) / (k.factorial : ℝ) * u ^ k -
      (2 / σ ^ 2) ^ (k + 2) / ((k + 1).factorial : ℝ) * u ^ (k + 2)) *
      Real.exp (-u ^ 2 / σ ^ 2)

private def ibpTermW (σ : ℝ) (k : ℕ) (w : ℝ) : ℝ :=
  w ^ k * Real.exp (-w ^ 2 / σ ^ 2)

private def ibpBoundU (σ : ℝ) : ℕ → ℝ
  | 0 => 2 / σ ^ 2
  | k + 1 =>
    (2 / σ ^ 2) ^ (k + 1) / (k.factorial : ℝ) +
      (2 / σ ^ 2) ^ (k + 2) / ((k + 1).factorial : ℝ)

private def ibpBoundW (σ : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (Real.pi * σ ^ 2)) * σ ^ k * Real.sqrt (k.factorial : ℝ)

private lemma ibpBoundU_nonneg {σ : ℝ} (k : ℕ) : 0 ≤ ibpBoundU σ k := by
  cases k <;> simp only [ibpBoundU] <;> positivity

private lemma ibpBoundW_nonneg {σ : ℝ} (hσ : 0 < σ) (k : ℕ) : 0 ≤ ibpBoundW σ k := by
  simp only [ibpBoundW]; positivity

private lemma abs_ibpTermU_le {σ : ℝ} (hσ : 0 < σ) (k : ℕ) (u : unitInterval) :
    |ibpTermU σ k (u : ℝ)| ≤ ibpBoundU σ k := by
  have hu0 : 0 ≤ (u : ℝ) := u.2.1
  have hu1 : (u : ℝ) ≤ 1 := u.2.2
  have hexp : Real.exp (-(u : ℝ) ^ 2 / σ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff, show -(u : ℝ) ^ 2 / σ ^ 2 = -((u : ℝ) ^ 2 / σ ^ 2) by ring]
    exact neg_nonpos.mpr (by positivity)
  have hexp0 : 0 ≤ Real.exp (-(u : ℝ) ^ 2 / σ ^ 2) := (Real.exp_pos _).le
  cases k with
  | zero =>
    simp only [ibpTermU, ibpBoundU, abs_mul, abs_of_nonneg hexp0]
    have habs : |-2 * (u : ℝ) / σ ^ 2| = 2 * (u : ℝ) / σ ^ 2 := by
      rw [show -2 * (u : ℝ) / σ ^ 2 = -(2 * (u : ℝ) / σ ^ 2) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
    rw [habs]
    simpa only [mul_one] using mul_le_mul (by gcongr : 2 * (u : ℝ) / σ ^ 2 ≤ 2 * 1 / σ ^ 2)
      hexp hexp0 (by positivity)
  | succ k =>
    simp only [ibpTermU, ibpBoundU, abs_mul, abs_of_nonneg hexp0]
    have hsub : |(2 / σ ^ 2) ^ (k + 1) / (k.factorial : ℝ) * (u : ℝ) ^ k -
        (2 / σ ^ 2) ^ (k + 2) / ((k + 1).factorial : ℝ) * (u : ℝ) ^ (k + 2)| ≤
        (2 / σ ^ 2) ^ (k + 1) / (k.factorial : ℝ) +
          (2 / σ ^ 2) ^ (k + 2) / ((k + 1).factorial : ℝ) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hu0 hu1)
      · rw [abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hu0 hu1)
    simpa only [mul_one] using mul_le_mul hsub hexp hexp0 (by positivity)

private lemma ibpTermW_sq_le {σ : ℝ} (hσ : 0 < σ) (k : ℕ) (w : ℝ) :
    (ibpTermW σ k w) ^ 2 ≤
      (σ ^ (2 * k) * (k.factorial : ℝ)) * Real.exp (-(1 / σ ^ 2) * w ^ 2) := by
  have hexp := Real.pow_div_factorial_le_exp (x := w ^ 2 / σ ^ 2) (by positivity) k
  have hmul := mul_le_mul_of_nonneg_right hexp
    (by positivity : 0 ≤ σ ^ (2 * k) * (k.factorial : ℝ) * Real.exp (-2 * w ^ 2 / σ ^ 2))
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hσne : σ ≠ 0 := hσ.ne'
  have hlhs : (w ^ 2 / σ ^ 2) ^ k / (k.factorial : ℝ) *
      (σ ^ (2 * k) * (k.factorial : ℝ) * Real.exp (-2 * w ^ 2 / σ ^ 2)) =
      (ibpTermW σ k w) ^ 2 := by
    have h1 : (w ^ (2 * k) / σ ^ (2 * k)) / (k.factorial : ℝ) *
        (σ ^ (2 * k) * (k.factorial : ℝ)) = w ^ (2 * k) := by field_simp [hfac, hσne]
    calc (w ^ 2 / σ ^ 2) ^ k / (k.factorial : ℝ) *
          (σ ^ (2 * k) * (k.factorial : ℝ) * Real.exp (-2 * w ^ 2 / σ ^ 2))
        = ((w ^ 2 / σ ^ 2) ^ k / (k.factorial : ℝ) *
            (σ ^ (2 * k) * (k.factorial : ℝ))) * Real.exp (-2 * w ^ 2 / σ ^ 2) := by ring
      _ = ((w ^ (2 * k) / σ ^ (2 * k)) / (k.factorial : ℝ) *
            (σ ^ (2 * k) * (k.factorial : ℝ))) * Real.exp (-2 * w ^ 2 / σ ^ 2) := by
            rw [div_pow, ← pow_mul, ← pow_mul]
      _ = w ^ (2 * k) * Real.exp (-2 * w ^ 2 / σ ^ 2) := by rw [h1]
      _ = (ibpTermW σ k w) ^ 2 := by
            simp only [ibpTermW, mul_pow, ← Real.exp_nat_mul, ← pow_mul, mul_comm k 2]
            congr 2; ring
  have hrhs : Real.exp (w ^ 2 / σ ^ 2) *
      (σ ^ (2 * k) * (k.factorial : ℝ) * Real.exp (-2 * w ^ 2 / σ ^ 2)) =
      σ ^ (2 * k) * (k.factorial : ℝ) * Real.exp (-(1 / σ ^ 2) * w ^ 2) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  linarith [hlhs, hrhs, hmul]

private lemma memLp_ibpTermW {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    MemLp (ibpTermW σ k) 2 volume := by
  have hcont : Continuous (ibpTermW σ k) := by
    change Continuous fun w ↦ w ^ k * Real.exp (-w ^ 2 / σ ^ 2)
    fun_prop
  have hint_sq : Integrable (fun w : ℝ ↦ (ibpTermW σ k w) ^ 2) volume := by
    have hdom : Integrable (fun w : ℝ ↦
        (σ ^ (2 * k) * (k.factorial : ℝ)) * Real.exp (-(1 / σ ^ 2) * w ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / σ ^ 2)).const_mul _
    refine hdom.mono' (hcont.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact ibpTermW_sq_le hσ k w
  exact (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr hint_sq

private lemma integral_sq_ibpTermW_le {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ∫ w : ℝ, (ibpTermW σ k w) ^ 2 ≤ (ibpBoundW σ k) ^ 2 := by
  have hint_sq : Integrable (fun w : ℝ ↦ (ibpTermW σ k w) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (memLp_ibpTermW hσ k).aestronglyMeasurable).mp
      (memLp_ibpTermW hσ k)
  have hdom : Integrable (fun w : ℝ ↦
      (σ ^ (2 * k) * (k.factorial : ℝ)) * Real.exp (-(1 / σ ^ 2) * w ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / σ ^ 2)).const_mul _
  calc ∫ w : ℝ, (ibpTermW σ k w) ^ 2
      ≤ ∫ w : ℝ, (σ ^ (2 * k) * (k.factorial : ℝ)) * Real.exp (-(1 / σ ^ 2) * w ^ 2) :=
        integral_mono hint_sq hdom (ibpTermW_sq_le hσ k)
    _ = (σ ^ (2 * k) * (k.factorial : ℝ)) * √(Real.pi / (1 / σ ^ 2)) := by
        rw [integral_const_mul, integral_gaussian]
    _ = (ibpBoundW σ k) ^ 2 := by
        simp only [ibpBoundW, mul_pow]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← pow_mul, mul_comm k 2,
          show Real.pi / (1 / σ ^ 2) = Real.pi * σ ^ 2 by rw [div_eq_mul_inv, one_div, inv_inv]]
        ring

private lemma sum_ibpTermU_mul_ibpTermW (σ u w : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), ibpTermU σ k u * ibpTermW σ k w =
      (-2 * u / σ ^ 2) * Real.exp (-u ^ 2 / σ ^ 2) * Real.exp (-w ^ 2 / σ ^ 2) *
        (∑ k ∈ Finset.range (N + 1), (2 * u * w / σ ^ 2) ^ k / (k.factorial : ℝ)) +
      (2 * w / σ ^ 2) * Real.exp (-u ^ 2 / σ ^ 2) * Real.exp (-w ^ 2 / σ ^ 2) *
        (∑ k ∈ Finset.range N, (2 * u * w / σ ^ 2) ^ k / (k.factorial : ℝ)) := by
  induction N with
  | zero => simp [ibpTermU, ibpTermW]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := N + 1),
      Finset.sum_range_succ (n := N)]
    simp only [ibpTermU, ibpTermW]
    ring

private lemma hasSum_ibpTermU_mul_ibpTermW (σ u w : ℝ) :
    HasSum (fun k ↦ ibpTermU σ k u * ibpTermW σ k w)
        ((-2 * (u - w) / σ ^ 2) * Real.exp (-(u - w) ^ 2 / σ ^ 2)) ∧
      Summable (fun k ↦ |ibpTermU σ k u * ibpTermW σ k w|) := by
  have hsum : HasSum (fun k : ℕ ↦ (2 * u * w / σ ^ 2) ^ k / (k.factorial : ℝ))
      (Real.exp (2 * u * w / σ ^ 2)) := by
    have hs := Real.summable_pow_div_factorial (2 * u * w / σ ^ 2)
    have hts : ∑' k : ℕ, (2 * u * w / σ ^ 2) ^ k / (k.factorial : ℝ) =
        Real.exp (2 * u * w / σ ^ 2) := by
      have he := congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (2 * u * w / σ ^ 2)
      simpa only [Real.exp_eq_exp_ℝ] using he.symm
    exact hts ▸ hs.hasSum
  have ht1 := (hsum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have ht2 := hsum.tendsto_sum_nat
  have ht_sum : Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1), ibpTermU σ k u * ibpTermW σ k w)
      atTop (𝓝 ((-2 * (u - w) / σ ^ 2) * Real.exp (-(u - w) ^ 2 / σ ^ 2))) := by
    have hlim : ((-2 * u / σ ^ 2) * Real.exp (-u ^ 2 / σ ^ 2) * Real.exp (-w ^ 2 / σ ^ 2) *
          Real.exp (2 * u * w / σ ^ 2) +
        (2 * w / σ ^ 2) * Real.exp (-u ^ 2 / σ ^ 2) * Real.exp (-w ^ 2 / σ ^ 2) *
          Real.exp (2 * u * w / σ ^ 2)) =
        (-2 * (u - w) / σ ^ 2) * Real.exp (-(u - w) ^ 2 / σ ^ 2) := by
      have hexp_mul : Real.exp (-u ^ 2 / σ ^ 2) * Real.exp (-w ^ 2 / σ ^ 2) *
          Real.exp (2 * u * w / σ ^ 2) = Real.exp (-(u - w) ^ 2 / σ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc (-2 * u / σ ^ 2) * Real.exp (-u ^ 2 / σ ^ 2) * Real.exp (-w ^ 2 / σ ^ 2) *
              Real.exp (2 * u * w / σ ^ 2) +
            (2 * w / σ ^ 2) * Real.exp (-u ^ 2 / σ ^ 2) * Real.exp (-w ^ 2 / σ ^ 2) *
              Real.exp (2 * u * w / σ ^ 2)
          = (-2 * u / σ ^ 2 + 2 * w / σ ^ 2) *
              (Real.exp (-u ^ 2 / σ ^ 2) * Real.exp (-w ^ 2 / σ ^ 2) *
                Real.exp (2 * u * w / σ ^ 2)) := by ring
        _ = (-2 * (u - w) / σ ^ 2) * Real.exp (-(u - w) ^ 2 / σ ^ 2) := by
            rw [hexp_mul]; ring
    rw [← hlim]
    refine Filter.Tendsto.congr (fun N ↦ (sum_ibpTermU_mul_ibpTermW σ u w N).symm) ?_
    exact (tendsto_const_nhds.mul ht1).add (tendsto_const_nhds.mul ht2)
  have hsumm_abs : Summable (fun k ↦ |ibpTermU σ k u * ibpTermW σ k w|) := by
    have hexp_abs := Real.summable_pow_div_factorial (|2 * u * w / σ ^ 2|)
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
      ((hexp_abs.mul_left (|2 * u / σ ^ 2| * Real.exp (-u ^ 2 / σ ^ 2) *
          Real.exp (-w ^ 2 / σ ^ 2) * |2 * u * w / σ ^ 2|)).add
        (hexp_abs.mul_left (|2 * w / σ ^ 2| * Real.exp (-u ^ 2 / σ ^ 2) *
          Real.exp (-w ^ 2 / σ ^ 2))))
    have hsplit : ibpTermU σ (k + 1) u * ibpTermW σ (k + 1) w =
        ((-2 * u / σ ^ 2) * Real.exp (-u ^ 2 / σ ^ 2) * Real.exp (-w ^ 2 / σ ^ 2)) *
          ((2 * u * w / σ ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) +
        ((2 * w / σ ^ 2) * Real.exp (-u ^ 2 / σ ^ 2) * Real.exp (-w ^ 2 / σ ^ 2)) *
          ((2 * u * w / σ ^ 2) ^ k / (k.factorial : ℝ)) := by
      simp only [ibpTermU, ibpTermW]; ring
    rw [hsplit]
    have hexp1 : |Real.exp (-u ^ 2 / σ ^ 2)| = Real.exp (-u ^ 2 / σ ^ 2) :=
      abs_of_pos (Real.exp_pos _)
    have hexp2 : |Real.exp (-w ^ 2 / σ ^ 2)| = Real.exp (-w ^ 2 / σ ^ 2) :=
      abs_of_pos (Real.exp_pos _)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ k)
      have hdiv_le : |2 * u * w / σ ^ 2| ^ (k + 1) / ((k + 1).factorial : ℝ) ≤
          |2 * u * w / σ ^ 2| * (|2 * u * w / σ ^ 2| ^ k / (k.factorial : ℝ)) := by
        rw [pow_succ', mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _) (by positivity) hfac)
          (abs_nonneg _)
      have hneg_u : |-2 * u / σ ^ 2| = |2 * u / σ ^ 2| := by
        rw [show -2 * u / σ ^ 2 = -(2 * u / σ ^ 2) by ring, abs_neg]
      have hfac_abs : |((k + 1).factorial : ℝ)| = ((k + 1).factorial : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      have h1 : |(-2 * u / σ ^ 2) * Real.exp (-u ^ 2 / σ ^ 2) * Real.exp (-w ^ 2 / σ ^ 2)| =
          |2 * u / σ ^ 2| * Real.exp (-u ^ 2 / σ ^ 2) * Real.exp (-w ^ 2 / σ ^ 2) := by
        rw [abs_mul, abs_mul, hneg_u, hexp1, hexp2]
      have h2 : |(2 * u * w / σ ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ)| =
          |2 * u * w / σ ^ 2| ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        rw [abs_div, abs_pow, hfac_abs]
      rw [abs_mul, h1, h2]
      calc (|2 * u / σ ^ 2| * Real.exp (-u ^ 2 / σ ^ 2) * Real.exp (-w ^ 2 / σ ^ 2)) *
            (|2 * u * w / σ ^ 2| ^ (k + 1) / ((k + 1).factorial : ℝ))
          ≤ (|2 * u / σ ^ 2| * Real.exp (-u ^ 2 / σ ^ 2) * Real.exp (-w ^ 2 / σ ^ 2)) *
              (|2 * u * w / σ ^ 2| * (|2 * u * w / σ ^ 2| ^ k / (k.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = _ := by ring
    · have hfac_abs : |(k.factorial : ℝ)| = (k.factorial : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      have h1 : |(2 * w / σ ^ 2) * Real.exp (-u ^ 2 / σ ^ 2) * Real.exp (-w ^ 2 / σ ^ 2)| =
          |2 * w / σ ^ 2| * Real.exp (-u ^ 2 / σ ^ 2) * Real.exp (-w ^ 2 / σ ^ 2) := by
        rw [abs_mul, abs_mul, hexp1, hexp2]
      have h2 : |(2 * u * w / σ ^ 2) ^ k / (k.factorial : ℝ)| =
          |2 * u * w / σ ^ 2| ^ k / (k.factorial : ℝ) := by
        rw [abs_div, abs_pow, hfac_abs]
      rw [abs_mul, h1, h2]
  have hsumm : Summable (fun k ↦ ibpTermU σ k u * ibpTermW σ k w) := hsumm_abs.of_norm
  have ht0 : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ibpTermU σ k u * ibpTermW σ k w)
      atTop (𝓝 ((-2 * (u - w) / σ ^ 2) * Real.exp (-(u - w) ^ 2 / σ ^ 2))) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact ht_sum
  exact ⟨(tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat ht0) ▸ hsumm.hasSum, hsumm_abs⟩

private lemma summable_ibpBoundU_mul_ibpBoundW {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun k ↦ ibpBoundU σ k * ibpBoundW σ k) := by
  let c : ℝ := 2 / σ
  have hc : 0 < c := by positivity
  let g : ℕ → ℝ := fun k ↦ c ^ k * (k + 1 : ℝ) / Real.sqrt (k.factorial : ℝ)
  have hg_pos (k : ℕ) : 0 < g k := by positivity
  have hg_sum : Summable g := by
    refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
    let M : ℕ := Nat.ceil ((8 * c) ^ 2) + 1
    rw [eventually_atTop]
    refine ⟨M, fun k hk ↦ ?_⟩
    rw [Real.norm_of_nonneg (hg_pos _).le, Real.norm_of_nonneg (hg_pos _).le]
    have hM_le : (8 * c) ^ 2 ≤ (k + 1 : ℝ) :=
      (Nat.le_ceil _).trans
        (by exact_mod_cast (Nat.le_add_right _ 1).trans (hk.trans (Nat.le_succ k)))
    have hsqrt_ge : 8 * c ≤ Real.sqrt (k + 1 : ℝ) :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr hM_le
    have hfac : g (k + 1) = c * ((k + 2 : ℝ) / (k + 1 : ℝ)) / Real.sqrt (k + 1 : ℝ) * g k := by
      simp only [g, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
      have hs1 : Real.sqrt ((k : ℝ) + 1) ≠ 0 := by positivity
      have hs2 : Real.sqrt (k.factorial : ℝ) ≠ 0 := by positivity
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hs1, hs2, hk1]; ring
    have hk2_le : (k + 2 : ℝ) / (k + 1 : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hratio : c * ((k + 2 : ℝ) / (k + 1 : ℝ)) / Real.sqrt (k + 1 : ℝ) ≤ 1 / 2 := by
      calc c * ((k + 2 : ℝ) / (k + 1 : ℝ)) / Real.sqrt (k + 1 : ℝ)
          ≤ c * 2 / (8 * c) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hk2_le hc.le)
              (by positivity) hsqrt_ge
        _ = 1 / 4 := by field_simp [hc.ne']; ring
        _ ≤ 1 / 2 := by norm_num
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hratio (hg_pos k).le
  rw [← summable_nat_add_iff 1]
  let C₀ : ℝ := Real.sqrt (Real.sqrt (Real.pi * σ ^ 2))
  let C₁ : ℝ := C₀ * (c + c ^ 2 / σ)
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (ibpBoundU_nonneg _) (ibpBoundW_nonneg hσ _))
    (fun k ↦ ?_) (hg_sum.mul_left C₁)
  have hsqrt_k1 : Real.sqrt ((k + 1 : ℕ).factorial : ℝ) =
      Real.sqrt (k + 1 : ℝ) * Real.sqrt (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
    push_cast; rfl
  have hle1 : Real.sqrt (k + 1 : ℝ) ≤ k + 1 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hpow_mul : (2 / σ ^ 2) ^ (k + 1) * σ ^ (k + 1) = c ^ (k + 1) := by
    rw [← mul_pow]; congr 1; simp only [c]; field_simp [hσ.ne']
  have hsq2 : Real.sqrt (k.factorial : ℝ) * Real.sqrt (k.factorial : ℝ) = (k.factorial : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hs2 : Real.sqrt (k.factorial : ℝ) ≠ 0 := by positivity
  have h1 : (2 / σ ^ 2) ^ (k + 1) / (k.factorial : ℝ) * ibpBoundW σ (k + 1) ≤ C₀ * c * g k := by
    have hfac_eq : (2 / σ ^ 2) ^ (k + 1) / (k.factorial : ℝ) * ibpBoundW σ (k + 1) =
        C₀ * c * (c ^ k * Real.sqrt (k + 1 : ℝ) / Real.sqrt (k.factorial : ℝ)) := by
      calc (2 / σ ^ 2) ^ (k + 1) / (k.factorial : ℝ) * ibpBoundW σ (k + 1)
          = C₀ * ((2 / σ ^ 2) ^ (k + 1) * σ ^ (k + 1)) *
              ((Real.sqrt (k + 1 : ℝ) * Real.sqrt (k.factorial : ℝ)) /
                (Real.sqrt (k.factorial : ℝ) * Real.sqrt (k.factorial : ℝ))) := by
            simp only [ibpBoundW, C₀]; rw [hsqrt_k1, hsq2]; ring
        _ = C₀ * c ^ (k + 1) * (Real.sqrt (k + 1 : ℝ) / Real.sqrt (k.factorial : ℝ)) := by
            rw [hpow_mul, mul_div_mul_right _ _ hs2]
        _ = C₀ * c * (c ^ k * Real.sqrt (k + 1 : ℝ) / Real.sqrt (k.factorial : ℝ)) := by
            rw [pow_succ' c k]; ring
    rw [hfac_eq]
    simp only [g]
    gcongr
  have h2 : (2 / σ ^ 2) ^ (k + 2) / ((k + 1).factorial : ℝ) * ibpBoundW σ (k + 1) ≤
      C₀ * (c ^ 2 / σ) * g k := by
    have hfac_pos : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; rfl
    have hsq1 : Real.sqrt (k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ) = (k + 1 : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hs1 : Real.sqrt (k + 1 : ℝ) ≠ 0 := by positivity
    have h2c : (2 / σ ^ 2) * c ^ (k + 1) = (c ^ 2 / σ) * c ^ k := by
      rw [pow_succ' c k, ← mul_assoc]
      congr 1
      simp only [c]
      field_simp [hσ.ne']
    have hfac_eq : (2 / σ ^ 2) ^ (k + 2) / ((k + 1).factorial : ℝ) * ibpBoundW σ (k + 1) =
        C₀ * (c ^ 2 / σ) * (c ^ k * (1 / Real.sqrt (k + 1 : ℝ)) / Real.sqrt (k.factorial : ℝ)) := by
      calc (2 / σ ^ 2) ^ (k + 2) / ((k + 1).factorial : ℝ) * ibpBoundW σ (k + 1)
          = C₀ * ((2 / σ ^ 2) * ((2 / σ ^ 2) ^ (k + 1) * σ ^ (k + 1))) *
              ((Real.sqrt (k + 1 : ℝ) * Real.sqrt (k.factorial : ℝ)) /
                ((Real.sqrt (k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ)) *
                  (Real.sqrt (k.factorial : ℝ) * Real.sqrt (k.factorial : ℝ)))) := by
            simp only [ibpBoundW, C₀]
            rw [hsqrt_k1, hfac_pos, hsq1, hsq2, pow_succ' (2 / σ ^ 2) (k + 1)]
            ring
        _ = C₀ * ((c ^ 2 / σ) * c ^ k) *
              (1 / Real.sqrt (k + 1 : ℝ) / Real.sqrt (k.factorial : ℝ)) := by
            rw [hpow_mul, h2c]
            congr 1
            field_simp [hs1, hs2]
        _ = C₀ * (c ^ 2 / σ) *
              (c ^ k * (1 / Real.sqrt (k + 1 : ℝ)) / Real.sqrt (k.factorial : ℝ)) := by ring
    rw [hfac_eq]
    have hinv_le : 1 / Real.sqrt (k + 1 : ℝ) ≤ (k + 1 : ℝ) := by
      have hge1 : (1 : ℝ) ≤ Real.sqrt (k + 1 : ℝ) :=
        Real.one_le_sqrt.mpr (by linarith [k.cast_nonneg (α := ℝ)])
      calc 1 / Real.sqrt (k + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
        _ ≤ k + 1 := by linarith [k.cast_nonneg (α := ℝ)]
    simp only [g]
    gcongr
  calc ibpBoundU σ (k + 1) * ibpBoundW σ (k + 1)
      = (2 / σ ^ 2) ^ (k + 1) / (k.factorial : ℝ) * ibpBoundW σ (k + 1) +
          (2 / σ ^ 2) ^ (k + 2) / ((k + 1).factorial : ℝ) * ibpBoundW σ (k + 1) := by
        simp only [ibpBoundU]; ring
    _ ≤ C₀ * c * g k + C₀ * (c ^ 2 / σ) * g k := add_le_add h1 h2
    _ = C₁ * g k := by simp only [C₁]; ring

private lemma summable_prod_of_nonneg {ι κ : Type*} {u : ι → ℝ} {v : κ → ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (hv0 : ∀ j, 0 ≤ v j) (hu : Summable u) (hv : Summable v) :
    Summable (fun p : ι × κ ↦ u p.1 * v p.2) := by
  classical
  refine summable_of_sum_le (c := (∑' i, u i) * (∑' j, v j))
    (fun (p : ι × κ) ↦ mul_nonneg (hu0 p.1) (hv0 p.2)) fun s ↦ ?_
  calc ∑ p ∈ s, u p.1 * v p.2
      ≤ ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd, u p.1 * v p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩)
          fun p _ _ ↦ mul_nonneg (hu0 p.1) (hv0 p.2)
    _ = (∑ i ∈ s.image Prod.fst, u i) * (∑ j ∈ s.image Prod.snd, v j) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ (∑' i, u i) * (∑' j, v j) :=
        mul_le_mul (hu.sum_le_tsum _ fun _ _ ↦ hu0 _)
          (hv.sum_le_tsum _ fun _ _ ↦ hv0 _)
          (Finset.sum_nonneg fun _ _ ↦ hv0 _) (tsum_nonneg hu0)

private lemma hasSum_fin_prod_nat :
    ∀ {m : ℕ} (g : Fin m → ℕ → ℝ) (L : Fin m → ℝ),
      (∀ r, HasSum (g r) (L r)) → (∀ r, Summable fun n ↦ |g r n|) →
      HasSum (fun k : Fin m → ℕ ↦ ∏ r : Fin m, g r (k r)) (∏ r : Fin m, L r) ∧
        Summable (fun k : Fin m → ℕ ↦ |∏ r : Fin m, g r (k r)|)
  | 0, g, L, _, _ => by
    refine ⟨?_, (hasSum_fintype _).summable⟩
    simp [Finset.prod_empty]
  | m + 1, g, L, hg, hgn => by
    have ih := hasSum_fin_prod_nat (fun r : Fin m ↦ g r.succ) (fun r : Fin m ↦ L r.succ)
      (fun r ↦ hg r.succ) (fun r ↦ hgn r.succ)
    let e : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) :=
      { toFun := fun k ↦ (k 0, fun r ↦ k r.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun k ↦ funext (Fin.cases rfl fun _ ↦ rfl)
        right_inv := fun p ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
    have hprod_eq (k : Fin (m + 1) → ℕ) :
        (∏ r : Fin (m + 1), g r (k r)) = g 0 (e k).1 * ∏ r : Fin m, g r.succ ((e k).2 r) :=
      Fin.prod_univ_succ fun r ↦ g r (k r)
    have hsumm_abs : Summable (fun p : ℕ × (Fin m → ℕ) ↦
        |g 0 p.1 * ∏ r : Fin m, g r.succ (p.2 r)|) := by
      have heq : (fun p : ℕ × (Fin m → ℕ) ↦ |g 0 p.1 * ∏ r : Fin m, g r.succ (p.2 r)|) =
          fun p ↦ |g 0 p.1| * |∏ r : Fin m, g r.succ (p.2 r)| := funext fun p ↦ abs_mul _ _
      rw [heq]
      exact summable_prod_of_nonneg (u := fun n ↦ |g 0 n|)
        (v := fun q : Fin m → ℕ ↦ |∏ r : Fin m, g r.succ (q r)|)
        (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (hgn 0) ih.2
    have hhas : HasSum (fun p : ℕ × (Fin m → ℕ) ↦ g 0 p.1 * ∏ r : Fin m, g r.succ (p.2 r))
        (∏ r : Fin (m + 1), L r) := by
      rw [Fin.prod_univ_succ]
      exact (hg 0).mul ih.1 hsumm_abs.of_norm
    have h1 : (fun k : Fin (m + 1) → ℕ ↦ ∏ r : Fin (m + 1), g r (k r)) =
        (fun p : ℕ × (Fin m → ℕ) ↦ g 0 p.1 * ∏ r : Fin m, g r.succ (p.2 r)) ∘ e :=
      funext hprod_eq
    have h2 : (fun k : Fin (m + 1) → ℕ ↦ |∏ r : Fin (m + 1), g r (k r)|) =
        (fun p : ℕ × (Fin m → ℕ) ↦ |g 0 p.1 * ∏ r : Fin m, g r.succ (p.2 r)|) ∘ e :=
      funext fun k ↦ congrArg abs (hprod_eq k)
    rw [h1, h2]
    exact ⟨e.hasSum_iff.mpr hhas, e.summable_iff.mpr hsumm_abs⟩

private lemma hasSum_pi_finset_nat {d : ℕ} (t : Finset (Fin d)) (g : Fin d → ℕ → ℝ)
    (L : Fin d → ℝ) (hg : ∀ r, HasSum (g r) (L r)) (hgn : ∀ r, Summable fun n ↦ |g r n|) :
    HasSum (fun k : t → ℕ ↦ ∏ r : t, g r.1 (k r)) (∏ r ∈ t, L r) ∧
      Summable (fun k : t → ℕ ↦ |∏ r : t, g r.1 (k r)|) := by
  let eFin : t ≃ Fin (Fintype.card t) := Fintype.equivFin t
  let ePi : (t → ℕ) ≃ (Fin (Fintype.card t) → ℕ) := Equiv.piCongrLeft' (fun _ ↦ ℕ) eFin
  have hmain := hasSum_fin_prod_nat (fun j : Fin (Fintype.card t) ↦ g (eFin.symm j).1)
    (fun j : Fin (Fintype.card t) ↦ L (eFin.symm j).1)
    (fun j ↦ hg (eFin.symm j).1) (fun j ↦ hgn (eFin.symm j).1)
  have hL_eq : (∏ j : Fin (Fintype.card t), L (eFin.symm j).1) = ∏ r ∈ t, L r := by
    rw [← Finset.prod_coe_sort t]
    exact Fintype.prod_equiv eFin.symm (fun j ↦ L (eFin.symm j).1) (fun r ↦ L r.1) fun _ ↦ rfl
  have hprod_eq (k : t → ℕ) :
      (∏ r : t, g r.1 (k r)) = ∏ j : Fin (Fintype.card t), g (eFin.symm j).1 (ePi k j) := by
    refine (Fintype.prod_equiv eFin.symm (fun j ↦ g (eFin.symm j).1 (ePi k j))
      (fun r ↦ g r.1 (k r)) fun j ↦ ?_).symm
    simp [ePi, Equiv.piCongrLeft']
  have h1 : (fun k : t → ℕ ↦ ∏ r : t, g r.1 (k r)) =
      (fun q : Fin (Fintype.card t) → ℕ ↦ ∏ j, g (eFin.symm j).1 (q j)) ∘ ePi :=
    funext hprod_eq
  have h2 : (fun k : t → ℕ ↦ |∏ r : t, g r.1 (k r)|) =
      (fun q : Fin (Fintype.card t) → ℕ ↦ |∏ j, g (eFin.symm j).1 (q j)|) ∘ ePi :=
    funext fun k ↦ congrArg abs (hprod_eq k)
  rw [← hL_eq, h1, h2]
  exact ⟨ePi.hasSum_iff.mpr hmain.1, ePi.summable_iff.mpr hmain.2⟩

private lemma integrable_euclid_prod {d : ℕ} (f : Fin d → ℝ → ℝ)
    (hf : ∀ r, Integrable (f r) volume) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ ∏ r : Fin d, f r (w r)) volume := by
  have hpi : Integrable (fun x : Fin d → ℝ ↦ ∏ r : Fin d, f r (x r))
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) := Integrable.fintype_prod hf
  let e := (toEuclidean d).symm.toHomeomorph
  have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦ ∏ r : Fin d, f r (w r)) =
      (fun x : Fin d → ℝ ↦ ∏ r : Fin d, f r (x r)) ∘ e := by
    ext w; simp [e, toEuclidean_symm_apply]
  rw [heq]
  exact ((volume_preserving_toEuclidean_symm d).integrable_comp_emb
    e.isClosedEmbedding.measurableEmbedding).mpr hpi

private lemma integral_euclid_prod {d : ℕ} (f : Fin d → ℝ → ℝ) :
    ∫ w : EuclideanSpace ℝ (Fin d), (∏ r : Fin d, f r (w r)) = ∏ r : Fin d, ∫ t : ℝ, f r t := by
  let e := (toEuclidean d).symm.toHomeomorph
  have hme := e.isClosedEmbedding.measurableEmbedding
  have hmp := (volume_preserving_toEuclidean_symm d).map_eq
  have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦ ∏ r : Fin d, f r (w r)) =
      (fun x : Fin d → ℝ ↦ ∏ r : Fin d, f r (x r)) ∘ e := by
    ext w; simp [e, toEuclidean_symm_apply]
  rw [heq]
  calc ∫ w : EuclideanSpace ℝ (Fin d), ((fun x : Fin d → ℝ ↦ ∏ r : Fin d, f r (x r)) ∘ e) w
      = ∫ x : Fin d → ℝ, ∏ r : Fin d, f r (x r) ∂(volume.map (toEuclidean d).symm) :=
        (hme.integral_map (fun x : Fin d → ℝ ↦ ∏ r : Fin d, f r (x r))).symm
    _ = ∫ x : Fin d → ℝ, ∏ r : Fin d, f r (x r) := by rw [hmp]
    _ = ∏ r : Fin d, ∫ t : ℝ, f r t := by
        change ∫ x : Fin d → ℝ, ∏ r : Fin d, f r (x r)
            ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) = _
        exact integral_fintype_prod_eq_prod (E := fun _ : Fin d ↦ ℝ) f

private def ibpProdU (d : ℕ) (σ : ℝ) (S : Finset (Fin d)) (k : S → ℕ) (u : Cube01 d) : ℝ :=
  ∏ r : S, ibpTermU σ (k r) (u r.1 : ℝ)

private def ibpProdW (d : ℕ) (σ : ℝ) (S : Finset (Fin d)) (k : S → ℕ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∏ r ∈ Sᶜ, Real.exp (-(1 - w r) ^ 2 / σ ^ 2)) * (∏ r : S, ibpTermW σ (k r) (w r.1))

private def ibpProdBound (d : ℕ) (σ : ℝ) (S : Finset (Fin d)) (k : S → ℕ) : ℝ :=
  (Real.sqrt (σ * Real.sqrt (Real.pi / 2))) ^ Sᶜ.card *
    ∏ r : S, (ibpBoundU σ (k r) * ibpBoundW σ (k r))

private def ibpKernelProd (σ : ℝ) {d : ℕ} (S : Finset (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (u : Cube01 d) : ℝ :=
  (∏ r ∈ Sᶜ, Real.exp (-(1 - w r) ^ 2 / σ ^ 2)) *
    (∏ r ∈ S, (-2 * ((u r : ℝ) - w r) / σ ^ 2) * Real.exp (-((u r : ℝ) - w r) ^ 2 / σ ^ 2))

private lemma abs_ibpProdU_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (S : Finset (Fin d)) (k : S → ℕ)
    (u : Cube01 d) : |ibpProdU d σ S k u| ≤ ∏ r : S, ibpBoundU σ (k r) := by
  simp only [ibpProdU, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
    (fun r _ ↦ abs_ibpTermU_le hσ (k r) (u r.1))

private lemma memLp_exp_sub_one_sq {σ : ℝ} (hσ : 0 < σ) :
    MemLp (fun t : ℝ ↦ Real.exp (-(1 - t) ^ 2 / σ ^ 2)) 2 volume := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-(1 - t) ^ 2 / σ ^ 2)) := by fun_prop
  have hint : Integrable (fun t : ℝ ↦ (Real.exp (-(1 - t) ^ 2 / σ ^ 2)) ^ 2) volume := by
    have h0 : Integrable (fun t : ℝ ↦ Real.exp (-(2 / σ ^ 2) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity : 0 < 2 / σ ^ 2)
    have h1 := (Measure.measurePreserving_sub_left volume (1 : ℝ)).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding (MeasurableEquiv.subLeft 1)) |>.mpr h0
    refine h1.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_def]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  exact (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr hint

private lemma integral_sq_exp_sub_one {σ : ℝ} (hσ : 0 < σ) :
    ∫ t : ℝ, (Real.exp (-(1 - t) ^ 2 / σ ^ 2)) ^ 2 = σ * Real.sqrt (Real.pi / 2) := by
  have heq : (fun t : ℝ ↦ (Real.exp (-(1 - t) ^ 2 / σ ^ 2)) ^ 2) =
      fun t ↦ Real.exp (-(2 / σ ^ 2) * (1 - t) ^ 2) :=
    funext fun t ↦ by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [heq]
  have h1 : ∫ t : ℝ, Real.exp (-(2 / σ ^ 2) * (1 - t) ^ 2) =
      ∫ t : ℝ, Real.exp (-(2 / σ ^ 2) * t ^ 2) := by
    have hme := (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding
    have hmp := (Measure.measurePreserving_sub_left volume (1 : ℝ)).map_eq
    calc ∫ t : ℝ, Real.exp (-(2 / σ ^ 2) * (1 - t) ^ 2)
        = ∫ t : ℝ, Real.exp (-(2 / σ ^ 2) * t ^ 2) ∂(volume.map (fun t : ℝ ↦ 1 - t)) :=
          (hme.integral_map (fun t : ℝ ↦ Real.exp (-(2 / σ ^ 2) * t ^ 2))).symm
      _ = ∫ t : ℝ, Real.exp (-(2 / σ ^ 2) * t ^ 2) := by rw [hmp]
  rw [h1, integral_gaussian]
  have hpi : Real.pi / (2 / σ ^ 2) = (Real.pi / 2) * σ ^ 2 := by
    rw [div_div_eq_mul_div]; ring
  rw [hpi, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, mul_comm]

private lemma ibpProdW_eq_prod_fin {d : ℕ} (σ : ℝ) (S : Finset (Fin d)) (k : S → ℕ)
    (w : EuclideanSpace ℝ (Fin d)) :
    ibpProdW d σ S k w =
      ∏ r : Fin d, (if hr : r ∈ S then ibpTermW σ (k ⟨r, hr⟩) (w r)
        else Real.exp (-(1 - w r) ^ 2 / σ ^ 2)) := by
  have h1 : (∏ r : Fin d, (if hr : r ∈ S then ibpTermW σ (k ⟨r, hr⟩) (w r)
        else Real.exp (-(1 - w r) ^ 2 / σ ^ 2))) =
      (∏ r ∈ Sᶜ, Real.exp (-(1 - w r) ^ 2 / σ ^ 2)) *
        (∏ r ∈ S, (if hr : r ∈ S then ibpTermW σ (k ⟨r, hr⟩) (w r)
          else Real.exp (-(1 - w r) ^ 2 / σ ^ 2))) := by
    rw [← Finset.prod_compl_mul_prod S]
    congr 1
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_compl] at hr
    exact dite_eq_right_iff.mpr fun h ↦ absurd h hr
  rw [h1, ibpProdW]
  congr 1
  rw [← Finset.prod_coe_sort S]
  exact Finset.prod_congr rfl fun r _ ↦ (dite_eq_left_iff.mpr fun h ↦ absurd r.2 h).symm

private lemma memLp_ibpProdW {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (S : Finset (Fin d)) (k : S → ℕ) :
    MemLp (ibpProdW d σ S k) 2 volume := by
  let g1 : Fin d → ℝ → ℝ := fun r t ↦
    if hr : r ∈ S then ibpTermW σ (k ⟨r, hr⟩) t else Real.exp (-(1 - t) ^ 2 / σ ^ 2)
  have hcont : Continuous (ibpProdW d σ S k) := by
    rw [show ibpProdW d σ S k = fun w ↦ ∏ r : Fin d, g1 r (w r) from
      funext (ibpProdW_eq_prod_fin σ S k)]
    have hgc (r : Fin d) : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ g1 r (w r)) := by
      by_cases hr : r ∈ S
      · simp only [g1, hr, ↓reduceDIte, ibpTermW]
        exact ((PiLp.continuous_apply 2 _ r).pow _).mul (by fun_prop)
      · simp only [g1, hr, ↓reduceDIte]
        exact (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(1 - t) ^ 2 / σ ^ 2)).comp
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r)
    exact continuous_finset_prod_prop Finset.univ fun r _ ↦ hgc r
  have hint_sq_coord (r : Fin d) : Integrable (fun t : ℝ ↦ (g1 r t) ^ 2) volume := by
    by_cases hr : r ∈ S
    · simp only [g1, hr, ↓reduceDIte]
      exact (memLp_two_iff_integrable_sq (memLp_ibpTermW hσ (k ⟨r, hr⟩)).aestronglyMeasurable).mp
        (memLp_ibpTermW hσ (k ⟨r, hr⟩))
    · simp only [g1, hr, ↓reduceDIte]
      exact (memLp_two_iff_integrable_sq
        (memLp_exp_sub_one_sq hσ).aestronglyMeasurable).mp (memLp_exp_sub_one_sq hσ)
  have hint_w : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ (ibpProdW d σ S k w) ^ 2)
      volume := by
    have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦ (ibpProdW d σ S k w) ^ 2) =
        fun w ↦ ∏ r : Fin d, (g1 r (w r)) ^ 2 :=
      funext fun w ↦ by rw [ibpProdW_eq_prod_fin, Finset.prod_pow]
    rw [heq]
    exact integrable_euclid_prod (fun r t ↦ (g1 r t) ^ 2) hint_sq_coord
  exact (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr hint_w

private lemma norm_toLp_ibpProdW_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (S : Finset (Fin d))
    (k : S → ℕ) :
    ‖(memLp_ibpProdW hσ S k).toLp (ibpProdW d σ S k)‖ ≤
      (Real.sqrt (σ * Real.sqrt (Real.pi / 2))) ^ Sᶜ.card * ∏ r : S, ibpBoundW σ (k r) := by
  let g1 : Fin d → ℝ → ℝ := fun r t ↦
    if hr : r ∈ S then ibpTermW σ (k ⟨r, hr⟩) t else Real.exp (-(1 - t) ^ 2 / σ ^ 2)
  have hnorm_sq : ‖(memLp_ibpProdW hσ S k).toLp (ibpProdW d σ S k)‖ ^ 2 =
      ∫ w : EuclideanSpace ℝ (Fin d), (ibpProdW d σ S k w) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_ibpProdW hσ S k).coeFn_toLp] with w hw
    rw [hw, RCLike.inner_apply, conj_trivial, sq]
  have hint_eq : ∫ w : EuclideanSpace ℝ (Fin d), (ibpProdW d σ S k w) ^ 2 =
      ∏ r : Fin d, ∫ t : ℝ, (g1 r t) ^ 2 := by
    have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦ (ibpProdW d σ S k w) ^ 2) =
        fun w ↦ ∏ r : Fin d, (g1 r (w r)) ^ 2 :=
      funext fun w ↦ by rw [ibpProdW_eq_prod_fin, Finset.prod_pow]
    rw [heq]
    exact integral_euclid_prod (fun r t ↦ (g1 r t) ^ 2)
  have hle_sq : ‖(memLp_ibpProdW hσ S k).toLp (ibpProdW d σ S k)‖ ^ 2 ≤
      ((Real.sqrt (σ * Real.sqrt (Real.pi / 2))) ^ Sᶜ.card * ∏ r : S, ibpBoundW σ (k r)) ^ 2 := by
    rw [hnorm_sq, hint_eq, ← Finset.prod_compl_mul_prod S]
    have hc1 : (∏ r ∈ Sᶜ, ∫ t : ℝ, (g1 r t) ^ 2) = (σ * Real.sqrt (Real.pi / 2)) ^ Sᶜ.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_compl] at hr
      simp only [g1, hr, ↓reduceDIte]
      exact integral_sq_exp_sub_one hσ
    have hc2 : (∏ r ∈ S, ∫ t : ℝ, (g1 r t) ^ 2) = ∏ r : S, ∫ t : ℝ, (ibpTermW σ (k r) t) ^ 2 := by
      rw [← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp only [g1, r.2, ↓reduceDIte]
    have hsq_c : (Real.sqrt (σ * Real.sqrt (Real.pi / 2)) ^ Sᶜ.card) ^ 2 =
        (σ * Real.sqrt (Real.pi / 2)) ^ Sᶜ.card := by
      rw [← pow_mul, mul_comm Sᶜ.card 2, pow_mul, Real.sq_sqrt (by positivity)]
    rw [hc1, hc2, mul_pow (Real.sqrt (σ * Real.sqrt (Real.pi / 2)) ^ Sᶜ.card), hsq_c,
      ← Finset.prod_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun r _ ↦ integral_sq_ibpTermW_le hσ (k r))
  exact le_of_sq_le_sq hle_sq
    (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
      (Finset.prod_nonneg fun _ _ ↦ ibpBoundW_nonneg hσ _))

private def ibpMeasSub (d : ℕ) (S : Finset (Fin d)) :
    Submodule ℝ (lp (fun _ : Cube01 d ↦ ℝ) ⊤) where
  carrier := {D | AEStronglyMeasurable (fun u : Cube01 d ↦ D (fun r ↦ if r ∈ S then u r else 1))
    volume}
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := aestronglyMeasurable_const
  smul_mem' c _ h := h.const_smul c

private lemma continuous_ibpProdU {d : ℕ} (σ : ℝ) (S : Finset (Fin d)) (k : S → ℕ) :
    Continuous (ibpProdU d σ S k) := by
  have hc1 (r : S) : Continuous (fun u : Cube01 d ↦ ibpTermU σ (k r) (u r.1 : ℝ)) := by
    have hc := (continuous_subtype_val.comp (continuous_apply r.1) :
      Continuous fun u : Cube01 d ↦ (u r.1 : ℝ))
    cases hk : k r <;> simp only [ibpTermU] <;> fun_prop
  change Continuous fun u : Cube01 d ↦ ∏ r : S, ibpTermU σ (k r) (u r.1 : ℝ)
  exact continuous_finset_prod_prop Finset.univ fun r _ ↦ hc1 r

private lemma integrable_cube_slice_mul {d : ℕ} {S : Finset (Fin d)}
    {K : Cube01 d → ℝ} (hK : Continuous K) {D : Cube01 d → ℝ}
    (hD : AEStronglyMeasurable (fun u : Cube01 d ↦ D (fun r ↦ if r ∈ S then u r else 1)) volume)
    {B : ℝ} (hB : ∀ x, |D x| ≤ B) :
    Integrable (fun u : Cube01 d ↦ K u * D (fun r ↦ if r ∈ S then u r else 1)) volume := by
  obtain ⟨M, hM⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Cube01 d))).exists_bound_of_continuousOn
      hK.continuousOn
  refine Integrable.of_bound (hK.aestronglyMeasurable.mul hD) (max M 0 * max B 0)
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hu := hM u (Set.mem_univ u)
  rw [Real.norm_eq_abs] at hu
  exact mul_le_mul (hu.trans (le_max_left M 0)) ((hB _).trans (le_max_left B 0))
    (abs_nonneg _) (le_max_right M 0)

private lemma ibpFuncSub_norm_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (S : Finset (Fin d)) (k : S → ℕ)
    (Dfn : Cube01 d → ℝ) (B : ℝ) (hB : ∀ u, |Dfn u| ≤ B) :
    ‖∫ u : Cube01 d, ibpProdU d σ S k u * Dfn (fun r ↦ if r ∈ S then u r else 1)‖ ≤
      (∏ r : S, ibpBoundU σ (k r)) * B := by
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (integrable_const ((∏ r : S, ibpBoundU σ (k r)) * B))
    (Filter.Eventually.of_forall fun u ↦ ?_)).trans ?_
  · dsimp only
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_ibpProdU_le hσ S k u) (hB _) (abs_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ ibpBoundU_nonneg _)
  · rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

private def ibpFuncSub (d : ℕ) (σ : ℝ) (hσ : 0 < σ) (S : Finset (Fin d)) (k : S → ℕ) :
    StrongDual ℝ (ibpMeasSub d S) :=
  LinearMap.mkContinuous
    { toFun := fun D ↦ ∫ u : Cube01 d, ibpProdU d σ S k u * D.1 (fun r ↦ if r ∈ S then u r else 1)
      map_add' := fun D₁ D₂ ↦ by
        have hint (D : ibpMeasSub d S) :=
          integrable_cube_slice_mul (continuous_ibpProdU σ S k) D.2
            (fun u ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero D.1 u)
        have heq : (fun u : Cube01 d ↦ ibpProdU d σ S k u *
            ((D₁ + D₂ : ibpMeasSub d S).1 (fun r ↦ if r ∈ S then u r else 1))) =
            fun u ↦ ibpProdU d σ S k u * D₁.1 (fun r ↦ if r ∈ S then u r else 1) +
              ibpProdU d σ S k u * D₂.1 (fun r ↦ if r ∈ S then u r else 1) := by
          ext u
          change ibpProdU d σ S k u *
            (D₁.1 (fun r ↦ if r ∈ S then u r else 1) + D₂.1 (fun r ↦ if r ∈ S then u r else 1)) = _
          ring
        rw [heq, integral_add (hint D₁) (hint D₂)]
      map_smul' := fun c D ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, SetLike.val_smul, lp.coeFn_smul, Pi.smul_apply]
        have heq : (fun u : Cube01 d ↦ ibpProdU d σ S k u *
            (c * D.1 (fun r ↦ if r ∈ S then u r else 1))) =
            fun u ↦ c * (ibpProdU d σ S k u * D.1 (fun r ↦ if r ∈ S then u r else 1)) :=
          funext fun u ↦ by ring
        rw [heq, integral_const_mul] }
    (∏ r : S, ibpBoundU σ (k r)) fun D ↦
      ibpFuncSub_norm_le hσ S k (fun u ↦ D.1 u) ‖D‖
        (fun u ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero D.1 u)

private def ibpFuncExt (d : ℕ) (σ : ℝ) (hσ : 0 < σ) (S : Finset (Fin d)) (k : S → ℕ) :
    StrongDual ℝ (lp (fun _ : Cube01 d ↦ ℝ) ⊤) :=
  (exists_extension_norm_eq (ibpMeasSub d S) (ibpFuncSub d σ hσ S k)).choose

private lemma ibpFuncExt_apply_mem {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (S : Finset (Fin d)) (k : S → ℕ)
    {D : lp (fun _ : Cube01 d ↦ ℝ) ⊤}
    (hD : AEStronglyMeasurable (fun u : Cube01 d ↦ D (fun r ↦ if r ∈ S then u r else 1))
      volume) :
    ibpFuncExt d σ hσ S k D =
      ∫ u : Cube01 d, ibpProdU d σ S k u * D (fun r ↦ if r ∈ S then u r else 1) :=
  (exists_extension_norm_eq (ibpMeasSub d S) (ibpFuncSub d σ hσ S k)).choose_spec.1 ⟨D, hD⟩

private lemma norm_ibpFuncExt_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (S : Finset (Fin d)) (k : S → ℕ) :
    ‖ibpFuncExt d σ hσ S k‖ ≤ ∏ r : S, ibpBoundU σ (k r) := by
  dsimp only [ibpFuncExt]
  rw [(exists_extension_norm_eq (ibpMeasSub d S) (ibpFuncSub d σ hσ S k)).choose_spec.2]
  exact LinearMap.mkContinuous_norm_le _ (Finset.prod_nonneg fun _ _ ↦ ibpBoundU_nonneg _) _

private def ibpTermOp (d : ℕ) (σ : ℝ) (hσ : 0 < σ) (S : Finset (Fin d)) (k : S → ℕ) :
    lp (fun _ : Cube01 d ↦ ℝ) ⊤ →L[ℝ] Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (ibpFuncExt d σ hσ S k).smulRight ((memLp_ibpProdW hσ S k).toLp (ibpProdW d σ S k))

private lemma summable_ibpProdBound {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (S : Finset (Fin d)) :
    Summable (ibpProdBound d σ S) := by
  change Summable fun k : S → ℕ ↦ (Real.sqrt (σ * Real.sqrt (Real.pi / 2))) ^ Sᶜ.card *
    ∏ r : S, (ibpBoundU σ (k r) * ibpBoundW σ (k r))
  refine Summable.mul_left _ ?_
  have h1d := summable_ibpBoundU_mul_ibpBoundW hσ
  have hprod := (hasSum_pi_finset_nat S (fun _ n ↦ ibpBoundU σ n * ibpBoundW σ n)
    (fun _ ↦ ∑' n, ibpBoundU σ n * ibpBoundW σ n) (fun _ ↦ h1d.hasSum)
    (fun _ ↦ h1d.congr (fun n ↦ (abs_of_nonneg
      (mul_nonneg (ibpBoundU_nonneg _) (ibpBoundW_nonneg hσ _))).symm))).2
  exact hprod.congr fun k ↦ by
    rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦
      mul_nonneg (ibpBoundU_nonneg _) (ibpBoundW_nonneg hσ _))]

private lemma summable_ibpTermOp {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (S : Finset (Fin d)) :
    Summable (ibpTermOp d σ hσ S) := by
  refine Summable.of_norm_bounded (g := ibpProdBound d σ S) (summable_ibpProdBound hσ S) fun k ↦ ?_
  have hop : ‖ibpTermOp d σ hσ S k‖ ≤
      ‖ibpFuncExt d σ hσ S k‖ * ‖(memLp_ibpProdW hσ S k).toLp (ibpProdW d σ S k)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun D ↦ ?_
    change ‖ibpFuncExt d σ hσ S k D • (memLp_ibpProdW hσ S k).toLp (ibpProdW d σ S k)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    calc |ibpFuncExt d σ hσ S k D| * ‖(memLp_ibpProdW hσ S k).toLp (ibpProdW d σ S k)‖
        ≤ (‖ibpFuncExt d σ hσ S k‖ * ‖D‖) *
            ‖(memLp_ibpProdW hσ S k).toLp (ibpProdW d σ S k)‖ :=
          mul_le_mul_of_nonneg_right ((ibpFuncExt d σ hσ S k).le_opNorm D) (norm_nonneg _)
      _ = (‖ibpFuncExt d σ hσ S k‖ * ‖(memLp_ibpProdW hσ S k).toLp (ibpProdW d σ S k)‖) *
            ‖D‖ := by ring
  calc ‖ibpTermOp d σ hσ S k‖
      ≤ ‖ibpFuncExt d σ hσ S k‖ * ‖(memLp_ibpProdW hσ S k).toLp (ibpProdW d σ S k)‖ := hop
    _ ≤ (∏ r : S, ibpBoundU σ (k r)) *
          ((Real.sqrt (σ * Real.sqrt (Real.pi / 2))) ^ Sᶜ.card *
            ∏ r : S, ibpBoundW σ (k r)) :=
        mul_le_mul (norm_ibpFuncExt_le hσ S k) (norm_toLp_ibpProdW_le hσ S k)
          (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ ibpBoundU_nonneg _)
    _ = ibpProdBound d σ S k := by simp only [ibpProdBound, Finset.prod_mul_distrib]; ring

/-- Bounded linear Gaussian MMD embedding operator
`lp (fun _ : Cube01 d ↦ ℝ) ⊤ →L[ℝ] Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))`
extending the multivariate integration-by-parts kernel embedding `ibpGaussianEval`. -/
def ibpGaussianL2Op {d : ℕ} (σ : ℝ) (hσ : 0 < σ) :
    lp (fun _ : Cube01 d ↦ ℝ) ⊤ →L[ℝ] Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  ibpScale d σ • ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card • ∑' k : S → ℕ, ibpTermOp d σ hσ S k

private lemma continuous_ibpKernelProd {d : ℕ} (σ : ℝ) (S : Finset (Fin d)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × Cube01 d ↦ ibpKernelProd σ S p.1 p.2) := by
  have hc1 (r : Fin d) : Continuous (fun p : EuclideanSpace ℝ (Fin d) × Cube01 d ↦
      Real.exp (-(1 - p.1 r) ^ 2 / σ ^ 2)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(1 - t) ^ 2 / σ ^ 2)).comp
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r).comp continuous_fst)
  have hc2 (r : Fin d) : Continuous (fun p : EuclideanSpace ℝ (Fin d) × Cube01 d ↦
      (-2 * ((p.2 r : ℝ) - p.1 r) / σ ^ 2) *
        Real.exp (-((p.2 r : ℝ) - p.1 r) ^ 2 / σ ^ 2)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ (-2 * t / σ ^ 2) * Real.exp (-t ^ 2 / σ ^ 2)).comp
      ((continuous_subtype_val.comp ((continuous_apply r).comp continuous_snd)).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r).comp continuous_fst))
  change Continuous (fun p : EuclideanSpace ℝ (Fin d) × Cube01 d ↦
    (∏ r ∈ Sᶜ, Real.exp (-(1 - p.1 r) ^ 2 / σ ^ 2)) *
      (∏ r ∈ S, (-2 * ((p.2 r : ℝ) - p.1 r) / σ ^ 2) *
        Real.exp (-((p.2 r : ℝ) - p.1 r) ^ 2 / σ ^ 2)))
  exact (continuous_finset_prod_prop Sᶜ fun r _ ↦ hc1 r).mul
    (continuous_finset_prod_prop S fun r _ ↦ hc2 r)

private lemma continuous_ibpKernelProd_right {d : ℕ} (σ : ℝ) (S : Finset (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : Continuous (fun u : Cube01 d ↦ ibpKernelProd σ S w u) := by
  have hc (r : Fin d) : Continuous (fun u : Cube01 d ↦
      (-2 * ((u r : ℝ) - w r) / σ ^ 2) * Real.exp (-((u r : ℝ) - w r) ^ 2 / σ ^ 2)) :=
    (by fun_prop : Continuous fun t : ℝ ↦
        (-2 * (t - w r) / σ ^ 2) * Real.exp (-(t - w r) ^ 2 / σ ^ 2)).comp
      (continuous_subtype_val.comp (continuous_apply r))
  exact continuous_const.mul (continuous_finset_prod_prop S fun r _ ↦ hc r)

private lemma integrable_sq_ibpKernelProd {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (S : Finset (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × Cube01 d ↦ (ibpKernelProd σ S p.1 p.2) ^ 2)
      (volume.prod (volume : Measure (Cube01 d))) := by
  have hf1_int : Integrable (fun s : ℝ ↦
      ((-2 * s / σ ^ 2) * Real.exp (-s ^ 2 / σ ^ 2)) ^ 2) volume := by
    have hm := (memLp_two_iff_integrable_sq (memLp_ibpTermW hσ 1).aestronglyMeasurable).mp
      (memLp_ibpTermW hσ 1)
    have heq : (fun s : ℝ ↦ ((-2 * s / σ ^ 2) * Real.exp (-s ^ 2 / σ ^ 2)) ^ 2) =
        fun s ↦ (2 / σ ^ 2) ^ 2 * (ibpTermW σ 1 s) ^ 2 :=
      funext fun s ↦ by simp [ibpTermW]; ring
    rw [heq]
    exact hm.const_mul _
  let C1 := ∫ s : ℝ, ((-2 * s / σ ^ 2) * Real.exp (-s ^ 2 / σ ^ 2)) ^ 2
  have hK_sq_u (u : Cube01 d) :
      Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ (ibpKernelProd σ S w u) ^ 2) volume ∧
        ∫ w : EuclideanSpace ℝ (Fin d), (ibpKernelProd σ S w u) ^ 2 =
          (σ * Real.sqrt (Real.pi / 2)) ^ Sᶜ.card * C1 ^ S.card := by
    let g : Fin d → ℝ → ℝ := fun r t ↦
      if r ∈ S then (-2 * ((u r : ℝ) - t) / σ ^ 2) * Real.exp (-((u r : ℝ) - t) ^ 2 / σ ^ 2)
      else Real.exp (-(1 - t) ^ 2 / σ ^ 2)
    have hKu (w : EuclideanSpace ℝ (Fin d)) :
        (ibpKernelProd σ S w u) ^ 2 = ∏ r : Fin d, (g r (w r)) ^ 2 := by
      rw [ibpKernelProd, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow,
        ← Finset.prod_compl_mul_prod S (fun r ↦ (g r (w r)) ^ 2)]
      congr 1
      · refine Finset.prod_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_compl] at hr
        simp [g, hr]
      · refine Finset.prod_congr rfl fun r hr ↦ ?_
        simp [g, hr]
    have hg_int (r : Fin d) : Integrable (fun t : ℝ ↦ (g r t) ^ 2) volume := by
      by_cases hr : r ∈ S
      · simp only [g, hr, ↓reduceIte]
        exact ((Measure.measurePreserving_sub_left volume (u r : ℝ)).integrable_comp_emb
          (MeasurableEquiv.subLeft (u r : ℝ)).measurableEmbedding).mpr hf1_int
      · simp only [g, hr, ↓reduceIte]
        exact (memLp_two_iff_integrable_sq
          (memLp_exp_sub_one_sq hσ).aestronglyMeasurable).mp (memLp_exp_sub_one_sq hσ)
    refine ⟨?_, ?_⟩
    · simp_rw [hKu]
      exact integrable_euclid_prod (fun r t ↦ (g r t) ^ 2) hg_int
    · simp_rw [hKu]
      rw [integral_euclid_prod (fun r t ↦ (g r t) ^ 2),
        ← Finset.prod_compl_mul_prod S (fun r ↦ ∫ t : ℝ, (g r t) ^ 2)]
      congr 1
      · rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_compl] at hr
        simp only [g, hr, ↓reduceIte]
        exact integral_sq_exp_sub_one hσ
      · rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        simp only [g, hr, ↓reduceIte]
        let fsq : ℝ → ℝ := fun s ↦ ((-2 * s / σ ^ 2) * Real.exp (-s ^ 2 / σ ^ 2)) ^ 2
        have hme2 := (MeasurableEquiv.subLeft (u r : ℝ)).measurableEmbedding
        have hmp2 : volume.map (MeasurableEquiv.subLeft (u r : ℝ)) = volume :=
          (Measure.measurePreserving_sub_left volume (u r : ℝ)).map_eq
        change ∫ t : ℝ, fsq ((MeasurableEquiv.subLeft (u r : ℝ)) t) = C1
        rw [← hme2.integral_map fsq, hmp2]
  have hcont_sq : Continuous (fun p : EuclideanSpace ℝ (Fin d) × Cube01 d ↦
      (ibpKernelProd σ S p.1 p.2) ^ 2) := (continuous_ibpKernelProd σ S).pow 2
  rw [integrable_prod_iff' hcont_sq.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun u ↦ (hK_sq_u u).1, ?_⟩
  simp_rw [Real.norm_of_nonneg (sq_nonneg _), (hK_sq_u _).2]
  exact integrable_const _

private lemma memLp_ibpEval_term {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (S : Finset (Fin d))
    (D : Cube01 d → ℝ)
    (hD : AEStronglyMeasurable (fun u : Cube01 d ↦ D (fun r ↦ if r ∈ S then u r else 1)) volume)
    (B : ℝ) (hB : ∀ u, |D u| ≤ B) :
    MemLp (fun w : EuclideanSpace ℝ (Fin d) ↦
      ∫ u : Cube01 d, ibpKernelProd σ S w u * D (fun r ↦ if r ∈ S then u r else 1)) 2 volume := by
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    ∫ u : Cube01 d, ibpKernelProd σ S w u * D (fun r ↦ if r ∈ S then u r else 1)
  have hmeas_F : AEStronglyMeasurable F volume :=
    ((continuous_ibpKernelProd σ S).aestronglyMeasurable.mul
      (hD.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).integral_prod_right'
  have hK_sq_int := integrable_sq_ibpKernelProd hσ S
  have hint_F_sq : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ (F w) ^ 2) volume := by
    have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        (B ^ 2) * ∫ u : Cube01 d, (ibpKernelProd σ S w u) ^ 2) volume :=
      hK_sq_int.integral_prod_left.const_mul (B ^ 2)
    refine hdom.mono' (hmeas_F.pow 2) (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hKw_cont := continuous_ibpKernelProd_right σ S w
    have hKw_int : Integrable (fun u : Cube01 d ↦ ibpKernelProd σ S w u) volume :=
      hKw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hF_le : |F w| ≤ B * ∫ u : Cube01 d, |ibpKernelProd σ S w u| := by
      have hint_ku := integrable_cube_slice_mul hKw_cont hD hB
      calc |F w| = ‖∫ u : Cube01 d, ibpKernelProd σ S w u * D (fun r ↦ if r ∈ S then u r else 1)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ u : Cube01 d, ‖ibpKernelProd σ S w u * D (fun r ↦ if r ∈ S then u r else 1)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u : Cube01 d, B * |ibpKernelProd σ S w u| := by
            refine integral_mono hint_ku.norm (hKw_int.abs.const_mul B) fun u ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, mul_comm B]
            exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
        _ = B * ∫ u : Cube01 d, |ibpKernelProd σ S w u| := integral_const_mul B _
    have hcs : (∫ u : Cube01 d, |ibpKernelProd σ S w u|) ^ 2 ≤
        ∫ u : Cube01 d, (ibpKernelProd σ S w u) ^ 2 := by
      have h1 : MemLp (fun _ : Cube01 d ↦ (1 : ℝ)) 2 volume := memLp_const 1
      have h2 : MemLp (fun u : Cube01 d ↦ |ibpKernelProd σ S w u|) 2 volume :=
        hKw_cont.abs.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hinner : ⟪h1.toLp _, h2.toLp _⟫_ℝ = ∫ u : Cube01 d, |ibpKernelProd σ S w u| := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with u hu1 hu2
        rw [hu1, hu2, RCLike.inner_apply, conj_trivial, mul_one]
      have hn1 : ‖h1.toLp (fun _ ↦ 1)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hcon : (fun u : Cube01 d ↦
            ⟪(h1.toLp (fun _ ↦ 1)) u, (h1.toLp (fun _ ↦ 1)) u⟫_ℝ) =ᵐ[volume]
            fun _ ↦ (1 : ℝ) := by
          filter_upwards [h1.coeFn_toLp] with u hu
          rw [hu, RCLike.inner_apply, conj_trivial, mul_one]
        rw [integral_congr_ae hcon, integral_const, probReal_univ, smul_eq_mul, mul_one]
      have hn2 : ‖h2.toLp (fun u ↦ |ibpKernelProd σ S w u|)‖ ^ 2 =
          ∫ u : Cube01 d, (ibpKernelProd σ S w u) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [h2.coeFn_toLp] with u hu
        rw [hu, RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
      have hcs0 : |⟪h1.toLp _, h2.toLp _⟫_ℝ| ≤ ‖h1.toLp _‖ * ‖h2.toLp _‖ :=
        abs_real_inner_le_norm _ _
      calc (∫ u : Cube01 d, |ibpKernelProd σ S w u|) ^ 2 = |⟪h1.toLp _, h2.toLp _⟫_ℝ| ^ 2 := by
            rw [hinner, sq_abs]
        _ ≤ (‖h1.toLp _‖ * ‖h2.toLp _‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs0 2
        _ = ‖h1.toLp _‖ ^ 2 * ‖h2.toLp _‖ ^ 2 := mul_pow _ _ 2
        _ = ∫ u : Cube01 d, (ibpKernelProd σ S w u) ^ 2 := by rw [hn1, hn2, one_mul]
    calc (F w) ^ 2 = |F w| ^ 2 := (sq_abs _).symm
      _ ≤ (B * ∫ u : Cube01 d, |ibpKernelProd σ S w u|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hF_le 2
      _ = B ^ 2 * (∫ u : Cube01 d, |ibpKernelProd σ S w u|) ^ 2 := by ring
      _ ≤ B ^ 2 * ∫ u : Cube01 d, (ibpKernelProd σ S w u) ^ 2 :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg B)
  exact (memLp_two_iff_integrable_sq hmeas_F).mpr hint_F_sq

private lemma memLp_ibpGaussianEval_aux {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Dfn : Cube01 d → ℝ) (B : ℝ) (hB : ∀ u, |Dfn u| ≤ B)
    (hD : ∀ S : Finset (Fin d),
      AEStronglyMeasurable (fun u : Cube01 d ↦ Dfn (fun r ↦ if r ∈ S then u r else 1)) volume) :
    MemLp (fun w : EuclideanSpace ℝ (Fin d) ↦ ibpScale d σ * ibpGaussianEval d σ w Dfn)
      2 volume := by
  have hterm (S : Finset (Fin d)) :
      MemLp (fun w : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ) ^ S.card *
        ∫ u : Cube01 d, ibpKernelProd σ S w u * Dfn (fun r ↦ if r ∈ S then u r else 1))
        2 volume :=
    (memLp_ibpEval_term hσ S Dfn (hD S) B hB).const_mul _
  have hsum : MemLp (fun w : EuclideanSpace ℝ (Fin d) ↦ ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
      ∫ u : Cube01 d, ibpKernelProd σ S w u * Dfn (fun r ↦ if r ∈ S then u r else 1)) 2 volume :=
    (memLp_finsetSum' Finset.univ fun S _ ↦ hterm S).ae_eq
      (Filter.Eventually.of_forall fun w ↦ Finset.sum_apply w _ _)
  refine (hsum.const_smul (ibpScale d σ)).ae_eq (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [ibpGaussianEval_def]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [mul_assoc]
  congr 1
  simp only [ibpKernelProd, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  ring

private lemma abs_integral_mul_le_norm_L2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) {h : α → ℝ} (hh : MemLp h 2 μ) :
    ∫ x, |f x * h x| ∂μ ≤ ‖f‖ * ‖hh.toLp h‖ := by
  let fa := (Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖)
  let ha := hh.norm.toLp (fun x ↦ ‖h x‖)
  have hinner : ⟪fa, ha⟫_ℝ = ∫ x, |f x * h x| ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, hh.norm.coeFn_toLp] with x hfx hhx
    rw [hfx, hhx, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, mul_comm]
  have hn1 : ‖fa‖ = ‖f‖ := by
    have hsq : ‖fa‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp f).norm.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial,
        Real.norm_eq_abs, ← sq, ← sq, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hn2 : ‖ha‖ = ‖hh.toLp h‖ := by
    have hsq : ‖ha‖ ^ 2 = ‖hh.toLp h‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hh.norm.coeFn_toLp, hh.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial,
        Real.norm_eq_abs, ← sq, ← sq, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  calc ∫ x, |f x * h x| ∂μ = |⟪fa, ha⟫_ℝ| := by
        rw [hinner, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    _ ≤ ‖fa‖ * ‖ha‖ := abs_real_inner_le_norm fa ha
    _ = ‖f‖ * ‖hh.toLp h‖ := by rw [hn1, hn2]

private lemma hasSum_ibpProdU_mul_ibpProdW {d : ℕ} (σ : ℝ) (S : Finset (Fin d))
    (u : Cube01 d) (w : EuclideanSpace ℝ (Fin d)) :
    HasSum (fun k : S → ℕ ↦ ibpProdU d σ S k u * ibpProdW d σ S k w)
      (ibpKernelProd σ S w u) := by
  have h1d (r : Fin d) := hasSum_ibpTermU_mul_ibpTermW σ (u r : ℝ) (w r)
  have hpi := (hasSum_pi_finset_nat S (fun r n ↦ ibpTermU σ n (u r : ℝ) * ibpTermW σ n (w r))
    (fun r ↦ (-2 * ((u r : ℝ) - w r) / σ ^ 2) * Real.exp (-((u r : ℝ) - w r) ^ 2 / σ ^ 2))
    (fun r ↦ (h1d r).1) (fun r ↦ (h1d r).2)).1
  have heq (k : S → ℕ) :
      ibpProdU d σ S k u * ibpProdW d σ S k w =
        (∏ r ∈ Sᶜ, Real.exp (-(1 - w r) ^ 2 / σ ^ 2)) *
          ∏ r : S, (ibpTermU σ (k r) (u r.1 : ℝ) * ibpTermW σ (k r) (w r.1)) := by
    simp only [ibpProdU, ibpProdW, Finset.prod_mul_distrib]
    ring
  simp_rw [heq]
  exact hpi.mul_left _

private lemma ibp_tsum_integral_eq {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (S : Finset (Fin d))
    (Dfn : Cube01 d → ℝ) (B : ℝ) (hB : ∀ u, |Dfn u| ≤ B)
    (hD : AEStronglyMeasurable (fun u : Cube01 d ↦ Dfn (fun r ↦ if r ∈ S then u r else 1)) volume)
    (g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∑' k : S → ℕ, ∫ p : Cube01 d × EuclideanSpace ℝ (Fin d),
        (ibpProdU d σ S k p.1 * Dfn (fun r ↦ if r ∈ S then p.1 r else 1)) *
          (g p.2 * ibpProdW d σ S k p.2)
        ∂((volume : Measure (Cube01 d)).prod volume) =
      ∫ w : EuclideanSpace ℝ (Fin d), g w *
        ∫ u : Cube01 d, ibpKernelProd σ S w u * Dfn (fun r ↦ if r ∈ S then u r else 1) := by
  have hg_int (k : S → ℕ) :
      Integrable (fun p : Cube01 d × EuclideanSpace ℝ (Fin d) ↦
        (ibpProdU d σ S k p.1 * Dfn (fun r ↦ if r ∈ S then p.1 r else 1)) *
          (g p.2 * ibpProdW d σ S k p.2))
        ((volume : Measure (Cube01 d)).prod volume) := by
    have h1 : Integrable (fun u : Cube01 d ↦
        ibpProdU d σ S k u * Dfn (fun r ↦ if r ∈ S then u r else 1)) volume :=
      integrable_cube_slice_mul (continuous_ibpProdU σ S k) hD hB
    have h2 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ g w * ibpProdW d σ S k w) volume :=
      (Lp.memLp g).integrable_mul (memLp_ibpProdW hσ S k)
    exact h1.mul_prod h2
  have hnorm_sum : Summable (fun k : S → ℕ ↦
      ∫ p : Cube01 d × EuclideanSpace ℝ (Fin d),
        ‖(ibpProdU d σ S k p.1 * Dfn (fun r ↦ if r ∈ S then p.1 r else 1)) *
          (g p.2 * ibpProdW d σ S k p.2)‖
        ∂((volume : Measure (Cube01 d)).prod volume)) := by
    have hbound : Summable (fun k : S → ℕ ↦ (B * ‖g‖) * ibpProdBound d σ S k) :=
      (summable_ibpProdBound hσ S).mul_left (B * ‖g‖)
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hbound
    have heq : (fun p : Cube01 d × EuclideanSpace ℝ (Fin d) ↦
        ‖(ibpProdU d σ S k p.1 * Dfn (fun r ↦ if r ∈ S then p.1 r else 1)) *
          (g p.2 * ibpProdW d σ S k p.2)‖) =
        fun p ↦ |ibpProdU d σ S k p.1 * Dfn (fun r ↦ if r ∈ S then p.1 r else 1)| *
          |g p.2 * ibpProdW d σ S k p.2| := by
      ext p; simp [Real.norm_eq_abs, abs_mul]
    rw [heq, integral_prod_mul
      (fun u ↦ |ibpProdU d σ S k u * Dfn (fun r ↦ if r ∈ S then u r else 1)|)
      (fun w ↦ |g w * ibpProdW d σ S k w|)]
    have h_u : ∫ u : Cube01 d, |ibpProdU d σ S k u * Dfn (fun r ↦ if r ∈ S then u r else 1)| ≤
        B * ∏ r : S, ibpBoundU σ (k r) := by
      refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (integrable_const (B * ∏ r : S, ibpBoundU σ (k r)))
        (Filter.Eventually.of_forall fun u ↦ ?_)).trans ?_
      · dsimp only
        rw [abs_mul, mul_comm B]
        exact mul_le_mul (abs_ibpProdU_le hσ S k u) (hB _) (abs_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ ibpBoundU_nonneg _)
      · rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h_w : ∫ w : EuclideanSpace ℝ (Fin d), |g w * ibpProdW d σ S k w| ≤
        ‖g‖ * ((Real.sqrt (σ * Real.sqrt (Real.pi / 2))) ^ Sᶜ.card *
          ∏ r : S, ibpBoundW σ (k r)) :=
      (abs_integral_mul_le_norm_L2 g (memLp_ibpProdW hσ S k)).trans
        (mul_le_mul_of_nonneg_left (norm_toLp_ibpProdW_le hσ S k) (norm_nonneg _))
    calc (∫ u : Cube01 d, |ibpProdU d σ S k u * Dfn (fun r ↦ if r ∈ S then u r else 1)|) *
          ∫ w : EuclideanSpace ℝ (Fin d), |g w * ibpProdW d σ S k w|
        ≤ (B * ∏ r : S, ibpBoundU σ (k r)) *
            (‖g‖ * ((Real.sqrt (σ * Real.sqrt (Real.pi / 2))) ^ Sᶜ.card *
              ∏ r : S, ibpBoundW σ (k r))) :=
          mul_le_mul h_u h_w (integral_nonneg fun _ ↦ abs_nonneg _)
            (mul_nonneg ((abs_nonneg _).trans (hB (fun _ ↦ 1)))
              (Finset.prod_nonneg fun _ _ ↦ ibpBoundU_nonneg _))
      _ = (B * ‖g‖) * ibpProdBound d σ S k := by
          simp only [ibpProdBound, Finset.prod_mul_distrib]; ring
  rw [integral_tsum_of_summable_integral_norm hg_int hnorm_sum]
  have hpoint (p : Cube01 d × EuclideanSpace ℝ (Fin d)) :
      ∑' k : S → ℕ, (ibpProdU d σ S k p.1 * Dfn (fun r ↦ if r ∈ S then p.1 r else 1)) *
          (g p.2 * ibpProdW d σ S k p.2) =
        g p.2 * (ibpKernelProd σ S p.2 p.1 * Dfn (fun r ↦ if r ∈ S then p.1 r else 1)) := by
    have hfac (k : S → ℕ) :
        (ibpProdU d σ S k p.1 * Dfn (fun r ↦ if r ∈ S then p.1 r else 1)) *
            (g p.2 * ibpProdW d σ S k p.2) =
          (Dfn (fun r ↦ if r ∈ S then p.1 r else 1) * g p.2) *
            (ibpProdU d σ S k p.1 * ibpProdW d σ S k p.2) := by ring
    simp_rw [hfac]
    rw [((hasSum_ibpProdU_mul_ibpProdW σ S p.1 p.2).mul_left _).tsum_eq]
    ring
  have hint_prod :
      Integrable (fun p : Cube01 d × EuclideanSpace ℝ (Fin d) ↦
        g p.2 * (ibpKernelProd σ S p.2 p.1 * Dfn (fun r ↦ if r ∈ S then p.1 r else 1)))
        ((volume : Measure (Cube01 d)).prod volume) := by
    have hg_sq : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ (g w) ^ 2) volume :=
      (memLp_two_iff_integrable_sq (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
    have hprod_g : Integrable (fun p : Cube01 d × EuclideanSpace ℝ (Fin d) ↦ (g p.2) ^ 2)
        ((volume : Measure (Cube01 d)).prod volume) := by
      simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod hg_sq
    have hprod_K : Integrable (fun p : Cube01 d × EuclideanSpace ℝ (Fin d) ↦
        (ibpKernelProd σ S p.2 p.1) ^ 2) ((volume : Measure (Cube01 d)).prod volume) := by
      have hme := (MeasurableEquiv.prodComm :
        Cube01 d × EuclideanSpace ℝ (Fin d) ≃ᵐ
          EuclideanSpace ℝ (Fin d) × Cube01 d).measurableEmbedding
      exact ((Measure.measurePreserving_swap).integrable_comp_emb hme).mpr
        (integrable_sq_ibpKernelProd hσ S)
    have hmeas_gK : AEStronglyMeasurable (fun p : Cube01 d × EuclideanSpace ℝ (Fin d) ↦
        g p.2 * (ibpKernelProd σ S p.2 p.1 * Dfn (fun r ↦ if r ∈ S then p.1 r else 1)))
        ((volume : Measure (Cube01 d)).prod volume) := by
      have hm1 : AEStronglyMeasurable (fun p : Cube01 d × EuclideanSpace ℝ (Fin d) ↦ g p.2)
          ((volume : Measure (Cube01 d)).prod volume) :=
        (Lp.memLp g).aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      have hm2 : AEStronglyMeasurable (fun p : Cube01 d × EuclideanSpace ℝ (Fin d) ↦
          ibpKernelProd σ S p.2 p.1) ((volume : Measure (Cube01 d)).prod volume) :=
        ((continuous_ibpKernelProd σ S).comp continuous_swap).aestronglyMeasurable
      have hm3 : AEStronglyMeasurable (fun p : Cube01 d × EuclideanSpace ℝ (Fin d) ↦
          Dfn (fun r ↦ if r ∈ S then p.1 r else 1))
          ((volume : Measure (Cube01 d)).prod volume) :=
        hD.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      exact hm1.mul (hm2.mul hm3)
    refine ((hprod_g.add hprod_K).const_mul B).mono' hmeas_gK
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have h_young : |g p.2 * ibpKernelProd σ S p.2 p.1| ≤
        (g p.2) ^ 2 + (ibpKernelProd σ S p.2 p.1) ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|g p.2| - |ibpKernelProd σ S p.2 p.1|),
        sq_abs (g p.2), sq_abs (ibpKernelProd σ S p.2 p.1)]
    calc ‖g p.2 * (ibpKernelProd σ S p.2 p.1 * Dfn (fun r ↦ if r ∈ S then p.1 r else 1))‖
        = |g p.2 * ibpKernelProd σ S p.2 p.1| * |Dfn (fun r ↦ if r ∈ S then p.1 r else 1)| := by
          rw [Real.norm_eq_abs, ← mul_assoc, abs_mul]
      _ ≤ ((g p.2) ^ 2 + (ibpKernelProd σ S p.2 p.1) ^ 2) * B :=
          mul_le_mul h_young (hB _) (abs_nonneg _) (by positivity)
      _ = B * ((g p.2) ^ 2 + (ibpKernelProd σ S p.2 p.1) ^ 2) := by ring
  calc ∫ p : Cube01 d × EuclideanSpace ℝ (Fin d),
        ∑' k : S → ℕ, (ibpProdU d σ S k p.1 * Dfn (fun r ↦ if r ∈ S then p.1 r else 1)) *
          (g p.2 * ibpProdW d σ S k p.2)
        ∂((volume : Measure (Cube01 d)).prod volume)
      = ∫ p : Cube01 d × EuclideanSpace ℝ (Fin d),
          g p.2 * (ibpKernelProd σ S p.2 p.1 * Dfn (fun r ↦ if r ∈ S then p.1 r else 1))
          ∂((volume : Measure (Cube01 d)).prod volume) :=
        integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = ∫ w : EuclideanSpace ℝ (Fin d), ∫ u : Cube01 d,
          g w * (ibpKernelProd σ S w u * Dfn (fun r ↦ if r ∈ S then u r else 1)) :=
        integral_prod_symm _ hint_prod
    _ = ∫ w : EuclideanSpace ℝ (Fin d), g w *
          ∫ u : Cube01 d, ibpKernelProd σ S w u * Dfn (fun r ↦ if r ∈ S then u r else 1) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
        exact integral_const_mul (g w) _

private lemma ibpGaussianL2Op_ae_eq_aux {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (D : lp (fun _ : Cube01 d ↦ ℝ) ⊤) (Dfn : Cube01 d → ℝ) (hDfn : ∀ u, Dfn u = D u)
    (hD : ∀ S : Finset (Fin d),
      AEStronglyMeasurable (fun u : Cube01 d ↦ Dfn (fun r ↦ if r ∈ S then u r else 1)) volume) :
    (ibpGaussianL2Op σ hσ D : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun w ↦ ibpScale d σ * ibpGaussianEval d σ w Dfn := by
  have hB : ∀ u, |Dfn u| ≤ ‖D‖ := fun u ↦ by
    rw [hDfn u]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero D u
  have hmem := memLp_ibpGaussianEval_aux hσ Dfn ‖D‖ hB hD
  suffices hlp : ibpGaussianL2Op σ hσ D = hmem.toLp _ by
    rw [hlp]
    exact hmem.coeFn_toLp
  refine ext_inner_left ℝ fun g ↦ ?_
  have hterm_eq (S : Finset (Fin d)) :
      ⟪g, (∑' k : S → ℕ, ibpTermOp d σ hσ S k) D⟫_ℝ =
        ∫ w : EuclideanSpace ℝ (Fin d), g w *
          ∫ u : Cube01 d, ibpKernelProd σ S w u * Dfn (fun r ↦ if r ∈ S then u r else 1) := by
    have happly : (∑' k : S → ℕ, ibpTermOp d σ hσ S k) D =
        ∑' k : S → ℕ, ibpTermOp d σ hσ S k D :=
      ((summable_ibpTermOp hσ S).hasSum.map (ContinuousLinearMap.apply ℝ _ D)
        (ContinuousLinearMap.apply ℝ _ D).continuous).tsum_eq.symm
    rw [happly]
    have hsumD : Summable (fun k : S → ℕ ↦ ibpTermOp d σ hσ S k D) :=
      ((summable_ibpTermOp hσ S).hasSum.map (ContinuousLinearMap.apply ℝ _ D)
        (ContinuousLinearMap.apply ℝ _ D).continuous).summable
    have hinner_tsum : ⟪g, ∑' k : S → ℕ, ibpTermOp d σ hσ S k D⟫_ℝ =
        ∑' k : S → ℕ, ⟪g, ibpTermOp d σ hσ S k D⟫_ℝ :=
      ((hsumD.hasSum.map (innerSL ℝ g) (innerSL ℝ g).continuous).tsum_eq).symm
    rw [hinner_tsum]
    have hD_meas : AEStronglyMeasurable
        (fun u : Cube01 d ↦ D (fun r ↦ if r ∈ S then u r else 1)) volume := by
      refine (hD S).congr (Filter.Eventually.of_forall fun u ↦ ?_)
      exact hDfn _
    have hterm_inner (k : S → ℕ) :
        ⟪g, ibpTermOp d σ hσ S k D⟫_ℝ =
          ∫ p : Cube01 d × EuclideanSpace ℝ (Fin d),
            (ibpProdU d σ S k p.1 * Dfn (fun r ↦ if r ∈ S then p.1 r else 1)) *
              (g p.2 * ibpProdW d σ S k p.2)
            ∂((volume : Measure (Cube01 d)).prod volume) := by
      change ⟪g, ibpFuncExt d σ hσ S k D • (memLp_ibpProdW hσ S k).toLp (ibpProdW d σ S k)⟫_ℝ = _
      rw [real_inner_smul_right, ibpFuncExt_apply_mem hσ S k hD_meas,
        L2.inner_toLp g (memLp_ibpProdW hσ S k)]
      have heq_u : (∫ u : Cube01 d, ibpProdU d σ S k u * D (fun r ↦ if r ∈ S then u r else 1)) =
          ∫ u : Cube01 d, ibpProdU d σ S k u * Dfn (fun r ↦ if r ∈ S then u r else 1) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only
        congr 1
        exact (hDfn _).symm
      rw [heq_u]
      simp_rw [RCLike.inner_apply, conj_trivial, mul_comm (ibpProdW d σ S k _) (g _)]
      exact (integral_prod_mul _ _).symm
    simp_rw [hterm_inner]
    exact ibp_tsum_integral_eq hσ S Dfn ‖D‖ hB (hD S) g
  have hint_g (S : Finset (Fin d)) :
      Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ) ^ S.card * (g w *
        ∫ u : Cube01 d, ibpKernelProd σ S w u * Dfn (fun r ↦ if r ∈ S then u r else 1)))
        volume := by
    have hm := (Lp.memLp g).integrable_mul (memLp_ibpEval_term hσ S Dfn (hD S) ‖D‖ hB)
    exact hm.const_mul ((-1 : ℝ) ^ S.card)
  calc ⟪g, ibpGaussianL2Op σ hσ D⟫_ℝ
      = ibpScale d σ * ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
          ⟪g, (∑' k : S → ℕ, ibpTermOp d σ hσ S k) D⟫_ℝ := by
        simp only [ibpGaussianL2Op, smul_apply, sum_apply, real_inner_smul_right, inner_sum]
    _ = ibpScale d σ * ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
          ∫ w : EuclideanSpace ℝ (Fin d), g w *
            ∫ u : Cube01 d, ibpKernelProd σ S w u * Dfn (fun r ↦ if r ∈ S then u r else 1) := by
        congr 1
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [hterm_eq S]
    _ = ibpScale d σ * ∑ S : Finset (Fin d),
          ∫ w : EuclideanSpace ℝ (Fin d), (-1 : ℝ) ^ S.card * (g w *
            ∫ u : Cube01 d, ibpKernelProd σ S w u * Dfn (fun r ↦ if r ∈ S then u r else 1)) := by
        congr 1
        refine Finset.sum_congr rfl fun S _ ↦ (integral_const_mul _ _).symm
    _ = ibpScale d σ * ∫ w : EuclideanSpace ℝ (Fin d), ∑ S : Finset (Fin d),
          (-1 : ℝ) ^ S.card * (g w *
            ∫ u : Cube01 d, ibpKernelProd σ S w u * Dfn (fun r ↦ if r ∈ S then u r else 1)) := by
        rw [← integral_finsetSum Finset.univ fun S _ ↦ hint_g S]
    _ = ∫ w : EuclideanSpace ℝ (Fin d), g w * (ibpScale d σ * ibpGaussianEval d σ w Dfn) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
        dsimp only
        rw [ibpGaussianEval_def]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp only [ibpKernelProd, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
        dsimp only
        ring
    _ = ⟪g, hmem.toLp _⟫_ℝ := by
        rw [L2.inner_toLp g hmem]
        refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
        dsimp only
        rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Almost-everywhere pointwise identification of `ibpGaussianL2Op σ hσ D` with
`ibpScale d σ * ibpGaussianEval d σ w D` whenever all coordinate-slice restrictions of `D` are
`AEStronglyMeasurable`. -/
theorem ibpGaussianL2Op_ae_eq {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (D : lp (fun _ : Cube01 d ↦ ℝ) ⊤)
    (hD : ∀ S : Finset (Fin d),
      AEStronglyMeasurable (fun u : Cube01 d ↦ D (fun r ↦ if r ∈ S then u r else 1)) volume) :
    (ibpGaussianL2Op σ hσ D : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun w ↦ (Real.sqrt (σ * Real.sqrt (Real.pi / 2)))⁻¹ ^ d * ibpGaussianEval d σ w D :=
  ibpGaussianL2Op_ae_eq_aux hσ D (fun u ↦ D u) (fun _ ↦ rfl) hD

/-- Pointwise a.e. identification of `ibpGaussianL2Op σ hσ D` when `D` is Borel measurable on
`Cube01 d`. -/
theorem ibpGaussianL2Op_ae_eq_of_measurable {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (D : lp (fun _ : Cube01 d ↦ ℝ) ⊤) (hD : Measurable (D : Cube01 d → ℝ)) :
    (ibpGaussianL2Op σ hσ D : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun w ↦ (Real.sqrt (σ * Real.sqrt (Real.pi / 2)))⁻¹ ^ d * ibpGaussianEval d σ w D := by
  refine ibpGaussianL2Op_ae_eq hσ D fun S ↦ ?_
  have hslice : Continuous (fun u : Cube01 d ↦ (fun r ↦ if r ∈ S then u r else 1)) := by
    refine continuous_pi fun r ↦ ?_
    by_cases hr : r ∈ S
    · simp only [hr, ↓reduceIte]; exact continuous_apply r
    · simp only [hr, ↓reduceIte]; exact continuous_const
  exact (hD.comp hslice.measurable).aestronglyMeasurable

/-- Restriction of `ibpGaussianL2Op σ hσ` to continuous functions `C(Cube01 d, ℝ)`. -/
def ibpGaussianL2OpCont {d : ℕ} (σ : ℝ) (hσ : 0 < σ) :
    C(Cube01 d, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (ibpGaussianL2Op σ hσ).comp (cubeContinuousToLInf d).toContinuousLinearMap

theorem ibpGaussianL2OpCont_def {d : ℕ} (σ : ℝ) (hσ : 0 < σ) (f : C(Cube01 d, ℝ)) :
    ibpGaussianL2OpCont σ hσ f = ibpGaussianL2Op σ hσ (cubeContinuousToLInf d f) := by
  rfl

theorem ibpGaussianL2OpCont_ae_eq {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (f : C(Cube01 d, ℝ)) :
    (ibpGaussianL2OpCont σ hσ f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun w ↦ (Real.sqrt (σ * Real.sqrt (Real.pi / 2)))⁻¹ ^ d * ibpGaussianEval d σ w f := by
  have heq : (cubeContinuousToLInf d f : Cube01 d → ℝ) = f :=
    funext (cubeContinuousToLInf_apply d f)
  refine (ibpGaussianL2Op_ae_eq_of_measurable hσ (cubeContinuousToLInf d f) ?_).trans ?_
  · rw [heq]
    exact f.continuous.measurable
  · refine Filter.Eventually.of_forall fun w ↦ ?_
    dsimp only
    rw [ibpGaussianEval_congr σ w (cubeContinuousToLInf_apply d f)]

/-- **MMD Hilbert-norm identity**: for any probability measures `ν₁, ν₂` on `Cube01 d` and
`σ > 0`, the squared `L²(ℝ^d)` norm of `ibpGaussianL2Op σ hσ (cubeCdf ν₁ - cubeCdf ν₂)` equals
`gaussianMmdSq (√2 * σ) (ν₁.map (toEuclideanCube d)) (ν₂.map (toEuclideanCube d))`. -/
theorem norm_sq_ibpGaussianL2Op_cubeCdf_sub {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (ν₁ ν₂ : Measure (Cube01 d)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    ‖ibpGaussianL2Op σ hσ
        (cubeBoundedFunToLInf (fun u ↦ cubeCdf ν₁ u - cubeCdf ν₂ u)
          (abs_cubeCdf_sub_le_one ν₁ ν₂))‖ ^ 2 =
      gaussianMmdSq (√2 * σ) (ν₁.map (toEuclideanCube d)) (ν₂.map (toEuclideanCube d)) := by
  let D := cubeBoundedFunToLInf (fun u ↦ cubeCdf ν₁ u - cubeCdf ν₂ u)
    (abs_cubeCdf_sub_le_one ν₁ ν₂)
  have hD_meas : Measurable (D : Cube01 d → ℝ) := by
    have heq : (D : Cube01 d → ℝ) = fun u ↦ cubeCdf ν₁ u - cubeCdf ν₂ u :=
      funext fun u ↦ cubeBoundedFunToLInf_apply _ _ u
    rw [heq]
    exact (measurable_cubeCdf ν₁).sub (measurable_cubeCdf ν₂)
  have hae := ibpGaussianL2Op_ae_eq_of_measurable hσ D hD_meas
  have heval_eq (w : EuclideanSpace ℝ (Fin d)) :
      ibpGaussianEval d σ w D =
        (∫ u, RKHS.gaussianKernel σ u w ∂(ν₁.map (toEuclideanCube d))) -
          (∫ u, RKHS.gaussianKernel σ u w ∂(ν₂.map (toEuclideanCube d))) := by
    have hD_fun : ibpGaussianEval d σ w D =
        ibpGaussianEval d σ w (fun u ↦ cubeCdf ν₁ u - cubeCdf ν₂ u) :=
      ibpGaussianEval_congr σ w (cubeBoundedFunToLInf_apply _ _)
    have hsub : ibpGaussianEval d σ w (fun u ↦ cubeCdf ν₁ u - cubeCdf ν₂ u) =
        ibpGaussianEval d σ w (cubeCdf ν₁) - ibpGaussianEval d σ w (cubeCdf ν₂) := by
      refine ibpGaussianEval_sub σ w ?_ ?_ ⟨1, fun u ↦ ?_⟩ ⟨1, fun u ↦ ?_⟩
      · intro S
        refine ((measurable_cubeCdf ν₁).comp ?_).aestronglyMeasurable
        exact Continuous.measurable (continuous_pi fun r ↦ by
          by_cases hr : r ∈ S <;> simp [hr, continuous_apply, continuous_const])
      · intro S
        refine ((measurable_cubeCdf ν₂).comp ?_).aestronglyMeasurable
        exact Continuous.measurable (continuous_pi fun r ↦ by
          by_cases hr : r ∈ S <;> simp [hr, continuous_apply, continuous_const])
      · rw [abs_of_nonneg (cubeCdf_nonneg ν₁ u)]; exact cubeCdf_le_one ν₁ u
      · rw [abs_of_nonneg (cubeCdf_nonneg ν₂ u)]; exact cubeCdf_le_one ν₂ u
    have hme := measurableEmbedding_toEuclideanCube d
    rw [hD_fun, hsub, ibpGaussianEval_cubeCdf_eq, ibpGaussianEval_cubeCdf_eq,
      hme.integral_map, hme.integral_map]
  have hnorm_sq : ‖ibpGaussianL2Op σ hσ D‖ ^ 2 =
      ∫ w : EuclideanSpace ℝ (Fin d),
        ((ibpGaussianL2Op σ hσ D : EuclideanSpace ℝ (Fin d) → ℝ) w) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, sq]
  have hae_sq : (fun w : EuclideanSpace ℝ (Fin d) ↦
      ((ibpGaussianL2Op σ hσ D : EuclideanSpace ℝ (Fin d) → ℝ) w) ^ 2) =ᵐ[volume]
      fun w ↦ (ibpScale d σ) ^ 2 *
        (∫ u, RKHS.gaussianKernel σ u w ∂(ν₁.map (toEuclideanCube d)) -
          ∫ u, RKHS.gaussianKernel σ u w ∂(ν₂.map (toEuclideanCube d))) ^ 2 := by
    filter_upwards [hae] with w hw
    rw [hw, ← heval_eq w, ibpScale, mul_pow]
  rw [hnorm_sq, integral_congr_ae hae_sq, integral_const_mul, sq_ibpScale hσ,
    gaussianMmdSq_eq_integral_sq_mean hσ]

/-- Nonvanishing of `ibpGaussianL2Op σ hσ (cubeCdf ν₁ - cubeCdf ν₂)` whenever `ν₁ ≠ ν₂`. -/
theorem ibpGaussianL2Op_cubeCdf_sub_ne_zero {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {ν₁ ν₂ : Measure (Cube01 d)} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hne : ν₁ ≠ ν₂) :
    ibpGaussianL2Op σ hσ
        (cubeBoundedFunToLInf (fun u ↦ cubeCdf ν₁ u - cubeCdf ν₂ u)
          (abs_cubeCdf_sub_le_one ν₁ ν₂)) ≠ 0 := by
  intro hzero
  have hmap_ne : ν₁.map (toEuclideanCube d) ≠ ν₂.map (toEuclideanCube d) := by
    intro hmap
    exact hne ((measurableEmbedding_toEuclideanCube d).map_injective hmap)
  have hmmd_ne : gaussianMmdSq (√2 * σ)
      (ν₁.map (toEuclideanCube d)) (ν₂.map (toEuclideanCube d)) ≠ 0 := by
    rw [ne_eq, gaussianMmdSq_eq_zero_iff (by positivity : 0 < √2 * σ)]
    exact hmap_ne
  have hnorm := norm_sq_ibpGaussianL2Op_cubeCdf_sub hσ ν₁ ν₂
  rw [hzero, norm_zero, zero_pow two_ne_zero] at hnorm
  exact hmmd_ne hnorm.symm

end IbpGaussianL2Section

end ProbabilityTheory
