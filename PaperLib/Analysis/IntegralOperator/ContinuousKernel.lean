/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Continuous-Kernel Integral Operators, Drift-Integral Uniqueness, and Weak Operator Metrics

Develops three functional-analytic results for bounded linear operators on `C(X, ℝ)`:

1. **Weighted continuous-kernel integral and drift operators**: for `ρ ∈ L¹(μ)` and
   `K : C(X × X, ℝ)` on a compact first-countable space `X`,
   `(T f) x = ∫ y, K (x, y) * f y * ρ y ∂μ` and `(L f) x = ∫ y, K (x, y) * (f x - f y) * ρ y ∂μ`
   define bounded operators on `C(X, ℝ)` with explicit norm and bilinear perturbation bounds.
2. **Atomless diagonal-minus-integral separation and `C(X, ℝ)`-integral uniqueness**: on a `T₁`
   space with `HasOuterApproxClosed`, outer-approximation spikes separate `a * f x` from an
   atomless integral (sharp by a Dirac counterexample on `ℝ`). Combined with Borel uniqueness,
   this characterizes equality of finite Borel measures, `L¹` densities, and weighted integral and
   drift operators under `[NullSingletonClass μ]`.
3. **Countable pointwise-dense weak operator metric on `C(X, ℝ) →L[ℝ] C(X, ℝ)`**: `weakEvalDist`
   equips `WeakEvalCLM fSeq zSeq` with a bounded pseudometric dominated by `min 1 ‖S - T‖` when
   `‖fSeq m‖ ≤ 1`, upgrading to a `MetricSpace` for a separating `WeakEvalBasis X` (existing on
   every nonempty compact metrizable space). Its topology equals the product topology of countable
   evaluation coordinates, yielding second-countability, Borel measurability iff coordinatewise
   measurability, and compact topological embedding transfer.

## Main declarations

- `MeasureTheory.integrable_weightedContinuousKernel_mul`,
  `MeasureTheory.continuous_weightedContinuousKernel_integral`,
  `MeasureTheory.weightedContinuousKernelCLM`, `MeasureTheory.weightedContinuousKernelCLM_apply`,
  `MeasureTheory.norm_weightedContinuousKernelCLM_le`,
  `MeasureTheory.weightedContinuousKernelCLM_sub_kernel`,
  `MeasureTheory.weightedContinuousKernelCLM_sub_density`,
  `MeasureTheory.norm_weightedContinuousKernelCLM_sub_le`,
  `MeasureTheory.weightedKernelDriftCLM`, `MeasureTheory.weightedKernelDriftCLM_apply`,
  `MeasureTheory.weightedKernelDriftCLM_apply_eq_sub`, `MeasureTheory.weightedKernelDriftCLM_one`,
  `MeasureTheory.norm_weightedKernelDriftCLM_le`,
  `MeasureTheory.norm_weightedKernelDriftCLM_sub_le`.
- `MeasureTheory.eq_of_forall_continuousMap_sub_integral_eq`,
  `MeasureTheory.eq_of_forall_continuousMap_sub_integral_mul_eq`,
  `MeasureTheory.exists_dirac_diagonal_integral_collision`,
  `MeasureTheory.measure_eq_iff_forall_continuousMap_integral_eq`,
  `MeasureTheory.ae_eq_iff_forall_continuousMap_integral_mul_eq`,
  `MeasureTheory.weightedContinuousKernelCLM_eq_iff`,
  `MeasureTheory.weightedKernelDriftCLM_eq_iff_weightedContinuousKernelCLM_eq`,
  `MeasureTheory.weightedKernelDriftCLM_eq_iff`, `MeasureTheory.unitIccWeightedKernel_witness`.
- `ContinuousLinearMap.WeakEvalBasis`, `ContinuousLinearMap.WeakEvalBasis.exists_of_compact`,
  `ContinuousLinearMap.weakEvalDist`, `ContinuousLinearMap.weakEvalDist_def`,
  `ContinuousLinearMap.summable_weakEvalTerm_prod`, `ContinuousLinearMap.weakEvalDist_eq_tsum_prod`,
  `ContinuousLinearMap.weakEvalDist_nonneg`, `ContinuousLinearMap.weakEvalDist_le_one`,
  `ContinuousLinearMap.weakEvalDist_self`, `ContinuousLinearMap.weakEvalDist_comm`,
  `ContinuousLinearMap.weakEvalDist_triangle`, `ContinuousLinearMap.weakEvalTerm_le_weakEvalDist`,
  `ContinuousLinearMap.tendsto_weakEvalDist_zero_iff`,
  `ContinuousLinearMap.weakEvalDist_le_min_one_norm`, `ContinuousLinearMap.weakEvalDist_le_norm`,
  `ContinuousLinearMap.weakEvalDist_eq_zero_iff`, `ContinuousLinearMap.WeakEvalCLM`,
  `ContinuousLinearMap.WeakEvalCLM.equiv`, `ContinuousLinearMap.WeakEvalCLM.coordMap`,
  `ContinuousLinearMap.WeakEvalCLM.dist_eq`, `ContinuousLinearMap.WeakEvalCLM.metricSpaceOfDense`,
  `ContinuousLinearMap.WeakEvalCLM.topologicalSpace_eq_induced`,
  `ContinuousLinearMap.WeakEvalCLM.measurable_iff_coords`,
  `ContinuousLinearMap.WeakEvalCLM.continuous_mk`,
  `ContinuousLinearMap.WeakEvalCLM.lipschitzWith_one_mk`,
  `ContinuousLinearMap.WeakEvalCLM.isClosedEmbedding_mk_comp`,
  `ContinuousLinearMap.WeakEvalCLM.isEmbedding_mk_comp`,
  `ContinuousLinearMap.unitIccWeakEvalBasis_witness`.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Section 1: Weighted continuous-kernel integral and drift operators on `C(X, ℝ)` -/

namespace MeasureTheory

section ContinuousKernelOperators

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private theorem norm_kernel_mul_le (K : C(X × X, ℝ)) (f : C(X, ℝ)) (ρ : X → ℝ) (x y : X) :
    ‖K (x, y) * f y * ρ y‖ ≤ ‖K‖ * ‖f‖ * ‖ρ y‖ := by
  rw [norm_mul, norm_mul]
  gcongr
  · exact ContinuousMap.norm_coe_le_norm K (x, y)
  · exact ContinuousMap.norm_coe_le_norm f y

variable [MeasurableSpace X] [OpensMeasurableSpace X]

/-- For a continuous kernel `K : C(X × X, ℝ)`, a continuous function `f : C(X, ℝ)`, and an
integrable weight `ρ : X → ℝ`, the slice `y ↦ K (x, y) * f y * ρ y` is integrable for every `x`. -/
theorem integrable_weightedContinuousKernel_mul {μ : Measure X} {ρ : X → ℝ}
    (hρ : Integrable ρ μ) (K : C(X × X, ℝ)) (f : C(X, ℝ)) (x : X) :
    Integrable (fun y ↦ K (x, y) * f y * ρ y) μ :=
  Integrable.mono' ((hρ.norm).const_mul (‖K‖ * ‖f‖))
    (((K.continuous.comp (continuous_const.prodMk continuous_id)).mul f.continuous).measurable
      |>.aestronglyMeasurable.mul hρ.aestronglyMeasurable)
    (.of_forall fun y ↦ norm_kernel_mul_le K f ρ x y)

private theorem integrable_kernel_slice {μ : Measure X} {ρ : X → ℝ} (hρ : Integrable ρ μ)
    (K : C(X × X, ℝ)) (x : X) : Integrable (fun y ↦ K (x, y) * ρ y) μ := by
  simpa only [ContinuousMap.one_apply, mul_one] using
    integrable_weightedContinuousKernel_mul hρ K 1 x

/-- Dominated continuity of `x ↦ ∫ y, K (x, y) * f y * ρ y ∂μ`. -/
theorem continuous_weightedContinuousKernel_integral [FirstCountableTopology X]
    {μ : Measure X} {ρ : X → ℝ} (hρ : Integrable ρ μ) (K : C(X × X, ℝ)) (f : C(X, ℝ)) :
    Continuous (fun x ↦ ∫ y, K (x, y) * f y * ρ y ∂μ) :=
  continuous_of_dominated
    (bound := fun y ↦ ‖K‖ * ‖f‖ * ‖ρ y‖)
    (fun x ↦ (integrable_weightedContinuousKernel_mul hρ K f x).aestronglyMeasurable)
    (fun x ↦ .of_forall fun y ↦ norm_kernel_mul_le K f ρ x y)
    ((hρ.norm).const_mul (‖K‖ * ‖f‖))
    (.of_forall fun _ ↦
      ((K.continuous.comp (continuous_id.prodMk continuous_const)).mul continuous_const).mul
        continuous_const)

variable [FirstCountableTopology X]

/-- Bounded linear integral operator on `C(X, ℝ)` associated to a continuous kernel
`K : C(X × X, ℝ)` and an integrable weight `ρ : X → ℝ`, acting by
`f ↦ (x ↦ ∫ y, K (x, y) * f y * ρ y ∂μ)`. -/
def weightedContinuousKernelCLM (μ : Measure X) (ρ : X → ℝ) (hρ : Integrable ρ μ)
    (K : C(X × X, ℝ)) : C(X, ℝ) →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun f := ⟨fun x ↦ ∫ y, K (x, y) * f y * ρ y ∂μ,
        continuous_weightedContinuousKernel_integral hρ K f⟩
      map_add' f g := by
        ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        rw [← integral_add (integrable_weightedContinuousKernel_mul hρ K f x)
          (integrable_weightedContinuousKernel_mul hρ K g x)]
        congr 1; ext y; ring
      map_smul' c f := by
        ext x; simp only [ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.smul_apply,
          smul_eq_mul]
        rw [← integral_const_mul]; congr 1; ext y; ring }
    (‖K‖ * ∫ y, ‖ρ y‖ ∂μ)
    fun f ↦ by
      have hC : 0 ≤ ‖K‖ * ∫ y, ‖ρ y‖ ∂μ :=
        mul_nonneg (norm_nonneg K) (integral_nonneg fun _ ↦ norm_nonneg _)
      refine (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg f))).mpr fun x ↦ ?_
      change ‖∫ y, K (x, y) * f y * ρ y ∂μ‖ ≤ (‖K‖ * ∫ y, ‖ρ y‖ ∂μ) * ‖f‖
      calc ‖∫ y, K (x, y) * f y * ρ y ∂μ‖
          ≤ ∫ y, ‖K (x, y) * f y * ρ y‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ y, (‖K‖ * ‖f‖) * ‖ρ y‖ ∂μ :=
            integral_mono (integrable_weightedContinuousKernel_mul hρ K f x).norm
              ((hρ.norm).const_mul (‖K‖ * ‖f‖)) fun y ↦ norm_kernel_mul_le K f ρ x y
        _ = (‖K‖ * ‖f‖) * ∫ y, ‖ρ y‖ ∂μ := integral_const_mul _ _
        _ = (‖K‖ * ∫ y, ‖ρ y‖ ∂μ) * ‖f‖ := by ring

@[simp, grind =]
theorem weightedContinuousKernelCLM_apply (μ : Measure X) (ρ : X → ℝ) (hρ : Integrable ρ μ)
    (K : C(X × X, ℝ)) (f : C(X, ℝ)) (x : X) :
    (weightedContinuousKernelCLM μ ρ hρ K f) x = ∫ y, K (x, y) * f y * ρ y ∂μ := by rfl

/-- Operator-norm bound for `weightedContinuousKernelCLM`. -/
theorem norm_weightedContinuousKernelCLM_le (μ : Measure X) (ρ : X → ℝ) (hρ : Integrable ρ μ)
    (K : C(X × X, ℝ)) :
    ‖weightedContinuousKernelCLM μ ρ hρ K‖ ≤ ‖K‖ * ∫ y, ‖ρ y‖ ∂μ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (norm_nonneg K) (integral_nonneg fun _ ↦ norm_nonneg _)) _

/-- Difference of two `weightedContinuousKernelCLM` operators with the same density equals the
operator of the kernel difference. -/
theorem weightedContinuousKernelCLM_sub_kernel (μ : Measure X) (ρ : X → ℝ) (hρ : Integrable ρ μ)
    (K₁ K₂ : C(X × X, ℝ)) :
    weightedContinuousKernelCLM μ ρ hρ K₁ - weightedContinuousKernelCLM μ ρ hρ K₂ =
      weightedContinuousKernelCLM μ ρ hρ (K₁ - K₂) := by
  ext f x; simp only [sub_apply, ContinuousMap.sub_apply, weightedContinuousKernelCLM_apply]
  rw [← integral_sub (integrable_weightedContinuousKernel_mul hρ K₁ f x)
    (integrable_weightedContinuousKernel_mul hρ K₂ f x)]
  congr 1; ext y; ring

/-- Difference of two `weightedContinuousKernelCLM` operators with the same kernel equals the
operator of the density difference. -/
theorem weightedContinuousKernelCLM_sub_density (μ : Measure X) {ρ₁ ρ₂ : X → ℝ}
    (hρ₁ : Integrable ρ₁ μ) (hρ₂ : Integrable ρ₂ μ) (K : C(X × X, ℝ)) :
    weightedContinuousKernelCLM μ ρ₁ hρ₁ K - weightedContinuousKernelCLM μ ρ₂ hρ₂ K =
      weightedContinuousKernelCLM μ (ρ₁ - ρ₂) (hρ₁.sub hρ₂) K := by
  ext f x; simp only [sub_apply, ContinuousMap.sub_apply, weightedContinuousKernelCLM_apply,
    Pi.sub_apply]
  rw [← integral_sub (integrable_weightedContinuousKernel_mul hρ₁ K f x)
    (integrable_weightedContinuousKernel_mul hρ₂ K f x)]
  congr 1; ext y; ring

/-- Bilinear perturbation bound for `weightedContinuousKernelCLM` under simultaneous changes in
the continuous kernel `K` and the `L¹` density `ρ`. -/
theorem norm_weightedContinuousKernelCLM_sub_le (μ : Measure X) {ρ₁ ρ₂ : X → ℝ}
    (hρ₁ : Integrable ρ₁ μ) (hρ₂ : Integrable ρ₂ μ) (K₁ K₂ : C(X × X, ℝ)) :
    ‖weightedContinuousKernelCLM μ ρ₁ hρ₁ K₁ - weightedContinuousKernelCLM μ ρ₂ hρ₂ K₂‖ ≤
      ‖K₁ - K₂‖ * (∫ y, ‖ρ₁ y‖ ∂μ) + ‖K₂‖ * (∫ y, ‖ρ₁ y - ρ₂ y‖ ∂μ) := by
  have hsplit :
      weightedContinuousKernelCLM μ ρ₁ hρ₁ K₁ - weightedContinuousKernelCLM μ ρ₂ hρ₂ K₂ =
        weightedContinuousKernelCLM μ ρ₁ hρ₁ (K₁ - K₂) +
          weightedContinuousKernelCLM μ (ρ₁ - ρ₂) (hρ₁.sub hρ₂) K₂ := by
    rw [← weightedContinuousKernelCLM_sub_kernel μ ρ₁ hρ₁ K₁ K₂,
      ← weightedContinuousKernelCLM_sub_density μ hρ₁ hρ₂ K₂]; abel
  rw [hsplit]
  exact (norm_add_le _ _).trans <| add_le_add
    (norm_weightedContinuousKernelCLM_le μ ρ₁ hρ₁ (K₁ - K₂))
    (norm_weightedContinuousKernelCLM_le μ (ρ₁ - ρ₂) (hρ₁.sub hρ₂) K₂)

/-- Unnormalized kernel drift (Laplacian) operator on `C(X, ℝ)` associated to a continuous kernel
`K : C(X × X, ℝ)` and an integrable weight `ρ : X → ℝ`, acting by
`f ↦ (x ↦ ∫ y, K (x, y) * (f x - f y) * ρ y ∂μ)`. -/
def weightedKernelDriftCLM (μ : Measure X) (ρ : X → ℝ) (hρ : Integrable ρ μ)
    (K : C(X × X, ℝ)) : C(X, ℝ) →L[ℝ] C(X, ℝ) :=
  ContinuousLinearMap.mul ℝ C(X, ℝ) (weightedContinuousKernelCLM μ ρ hρ K 1) -
    weightedContinuousKernelCLM μ ρ hρ K

/-- Exact diagonal-minus-integral decomposition of `weightedKernelDriftCLM`. -/
theorem weightedKernelDriftCLM_apply_eq_sub (μ : Measure X) (ρ : X → ℝ) (hρ : Integrable ρ μ)
    (K : C(X × X, ℝ)) (f : C(X, ℝ)) (x : X) :
    (weightedKernelDriftCLM μ ρ hρ K f) x =
      (weightedContinuousKernelCLM μ ρ hρ K 1) x * f x -
        (weightedContinuousKernelCLM μ ρ hρ K f) x := by rfl

@[simp, grind =]
theorem weightedKernelDriftCLM_apply (μ : Measure X) (ρ : X → ℝ) (hρ : Integrable ρ μ)
    (K : C(X × X, ℝ)) (f : C(X, ℝ)) (x : X) :
    (weightedKernelDriftCLM μ ρ hρ K f) x = ∫ y, K (x, y) * (f x - f y) * ρ y ∂μ := by
  rw [weightedKernelDriftCLM_apply_eq_sub, weightedContinuousKernelCLM_apply,
    weightedContinuousKernelCLM_apply, ← integral_mul_const]
  rw [← integral_sub ((integrable_weightedContinuousKernel_mul hρ K 1 x).mul_const (f x))
    (integrable_weightedContinuousKernel_mul hρ K f x)]
  congr 1; ext y; simp only [ContinuousMap.one_apply]; ring

@[simp]
theorem weightedKernelDriftCLM_one (μ : Measure X) (ρ : X → ℝ) (hρ : Integrable ρ μ)
    (K : C(X × X, ℝ)) : weightedKernelDriftCLM μ ρ hρ K 1 = 0 := by
  ext x; simp [weightedKernelDriftCLM_apply]

/-- Operator-norm bound for `weightedKernelDriftCLM`. -/
theorem norm_weightedKernelDriftCLM_le (μ : Measure X) (ρ : X → ℝ) (hρ : Integrable ρ μ)
    (K : C(X × X, ℝ)) :
    ‖weightedKernelDriftCLM μ ρ hρ K‖ ≤ 2 * ‖K‖ * ∫ y, ‖ρ y‖ ∂μ := by
  set T := weightedContinuousKernelCLM μ ρ hρ K
  have hT : ‖T‖ ≤ ‖K‖ * ∫ y, ‖ρ y‖ ∂μ := norm_weightedContinuousKernelCLM_le μ ρ hρ K
  have h1 : ‖(1 : C(X, ℝ))‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp
  have hT1 : ‖T 1‖ ≤ ‖T‖ :=
    (T.le_opNorm 1).trans ((mul_le_mul_of_nonneg_left h1 (norm_nonneg T)).trans_eq (mul_one _))
  have hmul : ‖ContinuousLinearMap.mul ℝ C(X, ℝ) (T 1)‖ ≤ ‖T 1‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (T 1)) fun f ↦ by
      simpa only [ContinuousLinearMap.mul_apply'] using norm_mul_le (T 1) f
  have hsub : ‖weightedKernelDriftCLM μ ρ hρ K‖ ≤ ‖T 1‖ + ‖T‖ :=
    (norm_sub_le (ContinuousLinearMap.mul ℝ C(X, ℝ) (T 1)) T).trans (add_le_add_left hmul ‖T‖)
  linarith

/-- Bilinear perturbation bound for `weightedKernelDriftCLM` under simultaneous changes in
the continuous kernel `K` and the `L¹` density `ρ`. -/
theorem norm_weightedKernelDriftCLM_sub_le (μ : Measure X) {ρ₁ ρ₂ : X → ℝ}
    (hρ₁ : Integrable ρ₁ μ) (hρ₂ : Integrable ρ₂ μ) (K₁ K₂ : C(X × X, ℝ)) :
    ‖weightedKernelDriftCLM μ ρ₁ hρ₁ K₁ - weightedKernelDriftCLM μ ρ₂ hρ₂ K₂‖ ≤
      2 * (‖K₁ - K₂‖ * (∫ y, ‖ρ₁ y‖ ∂μ) + ‖K₂‖ * (∫ y, ‖ρ₁ y - ρ₂ y‖ ∂μ)) := by
  have hsplit :
      weightedKernelDriftCLM μ ρ₁ hρ₁ K₁ - weightedKernelDriftCLM μ ρ₂ hρ₂ K₂ =
        weightedKernelDriftCLM μ ρ₁ hρ₁ (K₁ - K₂) +
          weightedKernelDriftCLM μ (ρ₁ - ρ₂) (hρ₁.sub hρ₂) K₂ := by
    ext f x
    simp only [sub_apply, add_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
      weightedKernelDriftCLM_apply_eq_sub,
      ← weightedContinuousKernelCLM_sub_kernel μ ρ₁ hρ₁ K₁ K₂,
      ← weightedContinuousKernelCLM_sub_density μ hρ₁ hρ₂ K₂]
    ring
  rw [hsplit]
  have h1 := norm_weightedKernelDriftCLM_le μ ρ₁ hρ₁ (K₁ - K₂)
  have h2 : ‖weightedKernelDriftCLM μ (ρ₁ - ρ₂) (hρ₁.sub hρ₂) K₂‖ ≤
      2 * ‖K₂‖ * ∫ y, ‖ρ₁ y - ρ₂ y‖ ∂μ :=
    norm_weightedKernelDriftCLM_le μ (ρ₁ - ρ₂) (hρ₁.sub hρ₂) K₂
  have h3 := norm_add_le (weightedKernelDriftCLM μ ρ₁ hρ₁ (K₁ - K₂))
    (weightedKernelDriftCLM μ (ρ₁ - ρ₂) (hρ₁.sub hρ₂) K₂)
  linarith

end ContinuousKernelOperators

/-! ### Section 2: Atomless diagonal-minus-integral separation and `C(X, ℝ)`-integral uniqueness -/

section SingletonSpikes

variable {X : Type*} [TopologicalSpace X] [T1Space X] [HasOuterApproxClosed X]

private def singletonSpike (x : X) (n : ℕ) : C(X, ℝ) :=
  ⟨fun y ↦ ((isClosed_singleton (x := x)).apprSeq n y : ℝ),
    NNReal.continuous_coe.comp ((isClosed_singleton (x := x)).apprSeq n).continuous⟩

private theorem singletonSpike_self (x : X) (n : ℕ) : singletonSpike x n x = 1 := by
  change (((isClosed_singleton (x := x)).apprSeq n x : ℝ≥0) : ℝ) = 1
  rw [HasOuterApproxClosed.apprSeq_apply_eq_one isClosed_singleton n rfl, NNReal.coe_one]

private theorem norm_singletonSpike_le_one (x : X) (n : ℕ) (y : X) :
    ‖singletonSpike x n y‖ ≤ 1 := by
  change ‖(((isClosed_singleton (x := x)).apprSeq n y : ℝ≥0) : ℝ)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
  exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one isClosed_singleton n y

private theorem tendsto_singletonSpike_of_ne {x y : X} (hyx : y ≠ x) :
    Tendsto (fun n ↦ singletonSpike x n y) atTop (𝓝 0) := by
  have ht := (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq
    (isClosed_singleton (x := x)))) y
  rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hyx)] at ht
  exact (NNReal.continuous_coe.tendsto 0).comp ht

end SingletonSpikes

section Uniqueness

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

private theorem tendsto_integral_singletonSpike_mul [T1Space X] [HasOuterApproxClosed X]
    [OpensMeasurableSpace X] {μ : Measure X} {ρ : X → ℝ} (hρ : Integrable ρ μ)
    {x : X} (hμx : μ {x} = 0) :
    Tendsto (fun n ↦ ∫ y, singletonSpike x n y * ρ y ∂μ) atTop (𝓝 0) := by
  have hzero : ∫ _ : X, (0 : ℝ) ∂μ = 0 := integral_zero _ _
  rw [← hzero]
  refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖ρ y‖)
    (fun n ↦ (singletonSpike x n).continuous.measurable.aestronglyMeasurable.mul
      hρ.aestronglyMeasurable)
    hρ.norm
    (fun n ↦ .of_forall fun y ↦ by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (norm_singletonSpike_le_one x n y) (norm_nonneg _)).trans_eq
        (one_mul _)) ?_
  have hne : ∀ᵐ y ∂μ, y ≠ x := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_eq_eq_singleton] using hμx
  exact hne.mono fun y hy ↦ by
    simpa only [zero_mul] using (tendsto_singletonSpike_of_ne hy).mul_const (ρ y)

/-- **Atomless diagonal-minus-integral separation for finite Borel measures**:
if `ν₁ {x} = 0` and `ν₂ {x} = 0` and `a₁ * f x - ∫ y, f y ∂ν₁ = a₂ * f x - ∫ y, f y ∂ν₂` for
every `f : C(X, ℝ)`, then `a₁ = a₂` and `∫ y, f y ∂ν₁ = ∫ y, f y ∂ν₂` for every `f : C(X, ℝ)`. -/
theorem eq_of_forall_continuousMap_sub_integral_eq [T1Space X] [HasOuterApproxClosed X]
    [OpensMeasurableSpace X] {ν₁ ν₂ : Measure X} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {x : X} (hν₁ : ν₁ {x} = 0) (hν₂ : ν₂ {x} = 0) {a₁ a₂ : ℝ}
    (h : ∀ f : C(X, ℝ), a₁ * f x - ∫ y, f y ∂ν₁ = a₂ * f x - ∫ y, f y ∂ν₂) :
    a₁ = a₂ ∧ ∀ f : C(X, ℝ), ∫ y, f y ∂ν₁ = ∫ y, f y ∂ν₂ := by
  have ht₁ : Tendsto (fun n ↦ ∫ y, singletonSpike x n y ∂ν₁) atTop (𝓝 0) := by
    simpa only [mul_one] using tendsto_integral_singletonSpike_mul (integrable_const (1 : ℝ)) hν₁
  have ht₂ : Tendsto (fun n ↦ ∫ y, singletonSpike x n y ∂ν₂) atTop (𝓝 0) := by
    simpa only [mul_one] using tendsto_integral_singletonSpike_mul (integrable_const (1 : ℝ)) hν₂
  have hL : Tendsto (fun n ↦ a₁ * singletonSpike x n x - ∫ y, singletonSpike x n y ∂ν₁)
      atTop (𝓝 a₁) := by
    simpa only [singletonSpike_self, mul_one, sub_zero] using tendsto_const_nhds.sub ht₁
  have hR : Tendsto (fun n ↦ a₂ * singletonSpike x n x - ∫ y, singletonSpike x n y ∂ν₂)
      atTop (𝓝 a₂) := by
    simpa only [singletonSpike_self, mul_one, sub_zero] using tendsto_const_nhds.sub ht₂
  have ha : a₁ = a₂ := tendsto_nhds_unique hL (by simpa only [← h] using hR)
  exact ⟨ha, fun f ↦ by have hf := h f; rw [ha] at hf; linarith⟩

/-- **Atomless diagonal-minus-integral separation for signed `L¹` weights**:
if `μ {x} = 0`, `ρ₁, ρ₂ ∈ L¹(μ)`, and
`a₁ * f x - ∫ y, f y * ρ₁ y ∂μ = a₂ * f x - ∫ y, f y * ρ₂ y ∂μ` for every `f : C(X, ℝ)`,
then `a₁ = a₂` and `∫ y, f y * ρ₁ y ∂μ = ∫ y, f y * ρ₂ y ∂μ` for every `f : C(X, ℝ)`. -/
theorem eq_of_forall_continuousMap_sub_integral_mul_eq [T1Space X] [HasOuterApproxClosed X]
    [OpensMeasurableSpace X] {μ : Measure X} {ρ₁ ρ₂ : X → ℝ}
    (hρ₁ : Integrable ρ₁ μ) (hρ₂ : Integrable ρ₂ μ) {x : X} (hμx : μ {x} = 0) {a₁ a₂ : ℝ}
    (h : ∀ f : C(X, ℝ), a₁ * f x - ∫ y, f y * ρ₁ y ∂μ = a₂ * f x - ∫ y, f y * ρ₂ y ∂μ) :
    a₁ = a₂ ∧ ∀ f : C(X, ℝ), ∫ y, f y * ρ₁ y ∂μ = ∫ y, f y * ρ₂ y ∂μ := by
  have hL : Tendsto (fun n ↦ a₁ * singletonSpike x n x - ∫ y, singletonSpike x n y * ρ₁ y ∂μ)
      atTop (𝓝 a₁) := by
    simpa only [singletonSpike_self, mul_one, sub_zero] using
      tendsto_const_nhds.sub (tendsto_integral_singletonSpike_mul hρ₁ hμx)
  have hR : Tendsto (fun n ↦ a₂ * singletonSpike x n x - ∫ y, singletonSpike x n y * ρ₂ y ∂μ)
      atTop (𝓝 a₂) := by
    simpa only [singletonSpike_self, mul_one, sub_zero] using
      tendsto_const_nhds.sub (tendsto_integral_singletonSpike_mul hρ₂ hμx)
  have ha : a₁ = a₂ := tendsto_nhds_unique hL (by simpa only [← h] using hR)
  exact ⟨ha, fun f ↦ by have hf := h f; rw [ha] at hf; linarith⟩

/-- Sharpness counterexample showing that the atomless hypothesis `ν₁ {x} = 0` cannot be dropped
from `eq_of_forall_continuousMap_sub_integral_eq`: on `ℝ` at `x = 0`, `(1, Measure.dirac 0)` and
`(0, 0)` induce identical functionals on `C(ℝ, ℝ)`. -/
theorem exists_dirac_diagonal_integral_collision :
    (∀ f : C(ℝ, ℝ), (1 : ℝ) * f 0 - ∫ y, f y ∂(Measure.dirac (0 : ℝ)) =
      (0 : ℝ) * f 0 - ∫ y, f y ∂(0 : Measure ℝ)) ∧
    (1 : ℝ) ≠ 0 ∧ (Measure.dirac (0 : ℝ) : Measure ℝ) ≠ 0 := by
  refine ⟨fun f ↦ by simp, one_ne_zero, fun h ↦ ?_⟩
  have h1 : (Measure.dirac (0 : ℝ) : Measure ℝ) Set.univ = 0 := by simp [h]
  simp at h1

/-- Two finite Borel measures on a space with `HasOuterApproxClosed` are equal if and only if they
have the same integral against every continuous function `f : C(X, ℝ)`. -/
theorem measure_eq_iff_forall_continuousMap_integral_eq [HasOuterApproxClosed X] [BorelSpace X]
    {ν₁ ν₂ : Measure X} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    (∀ f : C(X, ℝ), ∫ y, f y ∂ν₁ = ∫ y, f y ∂ν₂) ↔ ν₁ = ν₂ :=
  ⟨fun h ↦ ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ h f.toContinuousMap,
    by rintro rfl _; rfl⟩

/-- Two `L¹(μ)` densities on a Borel space with `HasOuterApproxClosed` agree `μ`-almost everywhere
if and only if their integrals against every continuous function `f : C(X, ℝ)` agree. -/
theorem ae_eq_iff_forall_continuousMap_integral_mul_eq [HasOuterApproxClosed X] [BorelSpace X]
    {μ : Measure X} {ρ₁ ρ₂ : X → ℝ} (hρ₁ : Integrable ρ₁ μ) (hρ₂ : Integrable ρ₂ μ) :
    (∀ f : C(X, ℝ), ∫ y, f y * ρ₁ y ∂μ = ∫ y, f y * ρ₂ y ∂μ) ↔ ρ₁ =ᵐ[μ] ρ₂ := by
  refine ⟨fun h ↦ ?_, fun hae f ↦ integral_congr_ae (hae.mono fun _ hy ↦ by dsimp only; rw [hy])⟩
  let δp : X → ℝ := fun y ↦ max (ρ₁ y - ρ₂ y) 0
  let δm : X → ℝ := fun y ↦ max (-(ρ₁ y - ρ₂ y)) 0
  have hδp : Integrable δp μ := (hρ₁.sub hρ₂).pos_part
  have hδm : Integrable δm μ := (hρ₁.sub hρ₂).neg.pos_part
  have hlt : ∀ {g : X → ℝ}, Integrable g μ → ∫⁻ y, ENNReal.ofReal (g y) ∂μ < ∞ := fun {g} hg ↦
    (lintegral_mono fun y ↦ (ofReal_norm (g y)).symm ▸
      ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt hg.hasFiniteIntegral
  have hfin : ∀ {g : X → ℝ}, Integrable g μ →
      IsFiniteMeasure (μ.withDensity (fun y ↦ ENNReal.ofReal (g y))) := fun hg ↦
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hlt hg⟩
  have hmul : ∀ (f : X →ᵇ ℝ) {g : X → ℝ}, Integrable g μ → Integrable (fun y ↦ f y * g y) μ :=
    fun f _ hg ↦ Integrable.mono' ((hg.norm).const_mul ‖f‖)
      (f.continuous.measurable.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (.of_forall fun y ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm y) (norm_nonneg _))
  have hwith : ∀ (f : X →ᵇ ℝ) {g : X → ℝ}, Integrable g μ → (∀ y, 0 ≤ g y) →
      ∫ y, f y ∂(μ.withDensity fun y ↦ ENNReal.ofReal (g y)) = ∫ y, f y * g y ∂μ :=
    fun f _ hg hgn ↦ by
      rw [integral_withDensity_eq_integral_toReal_smul₀
        hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal (.of_forall fun _ ↦ by simp)]
      exact integral_congr_ae (.of_forall fun y ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hgn y), smul_eq_mul, mul_comm])
  have := hfin hδp; have := hfin hδm
  have hνeq : μ.withDensity (fun y ↦ ENNReal.ofReal (δp y)) =
      μ.withDensity (fun y ↦ ENNReal.ofReal (δm y)) := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    rw [hwith f hδp fun _ ↦ le_max_right _ _, hwith f hδm fun _ ↦ le_max_right _ _]
    have hdiff : ∫ y, f y * δp y ∂μ - ∫ y, f y * δm y ∂μ = 0 := by
      rw [← integral_sub (hmul f hδp) (hmul f hδm),
        show (fun y ↦ f y * δp y - f y * δm y) = fun y ↦ f y * ρ₁ y - f y * ρ₂ y from
          funext fun y ↦ by
            dsimp only [δp, δm]
            rcases le_total (ρ₁ y - ρ₂ y) 0 with hle | hge
            · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
            · rw [max_eq_left hge, max_eq_right (by linarith)]; ring,
        integral_sub (hmul f hρ₁) (hmul f hρ₂), sub_eq_zero]
      exact h f.toContinuousMap
    linarith
  filter_upwards [(withDensity_eq_iff hδp.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    hδm.aestronglyMeasurable.aemeasurable.ennreal_ofReal (hlt hδp).ne).mp hνeq] with y hy
  have hpm : δp y = δm y :=
    (ENNReal.ofReal_eq_ofReal_iff (le_max_right _ 0) (le_max_right _ 0)).mp hy
  dsimp only [δp, δm] at hpm
  rcases le_total (ρ₁ y - ρ₂ y) 0 with hle | hge
  · rw [max_eq_right hle, max_eq_left (by linarith)] at hpm; linarith
  · rw [max_eq_left hge, max_eq_right (by linarith)] at hpm; linarith

section OperatorUniqueness

variable [CompactSpace X] [FirstCountableTopology X] [HasOuterApproxClosed X] [BorelSpace X]

/-- Equality characterization for `weightedContinuousKernelCLM`: two weighted continuous-kernel
operators coincide if and only if for every `x : X`, `y ↦ K₁ (x, y) * ρ₁ y` and
`y ↦ K₂ (x, y) * ρ₂ y` agree `μ`-almost everywhere. -/
theorem weightedContinuousKernelCLM_eq_iff {μ : Measure X} {ρ₁ ρ₂ : X → ℝ}
    (hρ₁ : Integrable ρ₁ μ) (hρ₂ : Integrable ρ₂ μ) (K₁ K₂ : C(X × X, ℝ)) :
    weightedContinuousKernelCLM μ ρ₁ hρ₁ K₁ = weightedContinuousKernelCLM μ ρ₂ hρ₂ K₂ ↔
      ∀ x : X, (fun y ↦ K₁ (x, y) * ρ₁ y) =ᵐ[μ] (fun y ↦ K₂ (x, y) * ρ₂ y) := by
  constructor
  · intro heq x
    refine (ae_eq_iff_forall_continuousMap_integral_mul_eq (integrable_kernel_slice hρ₁ K₁ x)
      (integrable_kernel_slice hρ₂ K₂ x)).mp fun f ↦ ?_
    have hfx := congrArg (fun T : C(X, ℝ) →L[ℝ] C(X, ℝ) ↦ T f x) heq
    simp only [weightedContinuousKernelCLM_apply] at hfx
    simpa only [show ∀ (K : C(X × X, ℝ)) (ρ : X → ℝ) (y : X),
        f y * (K (x, y) * ρ y) = K (x, y) * f y * ρ y from fun _ _ _ ↦ by ring] using hfx
  · intro hae; ext f x; simp only [weightedContinuousKernelCLM_apply]
    refine integral_congr_ae ((hae x).mono fun y hy ↦ ?_)
    dsimp only at hy ⊢
    calc K₁ (x, y) * f y * ρ₁ y = f y * (K₁ (x, y) * ρ₁ y) := by ring
      _ = f y * (K₂ (x, y) * ρ₂ y) := by rw [hy]
      _ = K₂ (x, y) * f y * ρ₂ y := by ring

/-- Under `[NullSingletonClass μ]`, two weighted kernel drift operators coincide if and only if
their underlying weighted continuous-kernel integral operators coincide. -/
theorem weightedKernelDriftCLM_eq_iff_weightedContinuousKernelCLM_eq [T1Space X]
    {μ : Measure X} [NullSingletonClass μ] {ρ₁ ρ₂ : X → ℝ}
    (hρ₁ : Integrable ρ₁ μ) (hρ₂ : Integrable ρ₂ μ) (K₁ K₂ : C(X × X, ℝ)) :
    weightedKernelDriftCLM μ ρ₁ hρ₁ K₁ = weightedKernelDriftCLM μ ρ₂ hρ₂ K₂ ↔
      weightedContinuousKernelCLM μ ρ₁ hρ₁ K₁ = weightedContinuousKernelCLM μ ρ₂ hρ₂ K₂ := by
  constructor
  · intro heq
    have hpt : ∀ x : X, ∀ f : C(X, ℝ),
        ∫ y, f y * (K₁ (x, y) * ρ₁ y) ∂μ = ∫ y, f y * (K₂ (x, y) * ρ₂ y) ∂μ := fun x ↦
      (eq_of_forall_continuousMap_sub_integral_mul_eq (integrable_kernel_slice hρ₁ K₁ x)
        (integrable_kernel_slice hρ₂ K₂ x) (measure_singleton x) fun f ↦ by
          have hfx := congrArg (fun T : C(X, ℝ) →L[ℝ] C(X, ℝ) ↦ T f x) heq
          simp only [weightedKernelDriftCLM_apply_eq_sub, weightedContinuousKernelCLM_apply] at hfx
          simpa only [show ∀ (K : C(X × X, ℝ)) (ρ : X → ℝ) (y : X),
              f y * (K (x, y) * ρ y) = K (x, y) * f y * ρ y from fun _ _ _ ↦ by ring] using hfx).2
    ext f x; simp only [weightedContinuousKernelCLM_apply]
    simpa only [show ∀ (K : C(X × X, ℝ)) (ρ : X → ℝ) (y : X),
        f y * (K (x, y) * ρ y) = K (x, y) * f y * ρ y from fun _ _ _ ↦ by ring] using hpt x f
  · intro heq; ext f x; simp only [weightedKernelDriftCLM_apply_eq_sub, heq]

/-- Under `[NullSingletonClass μ]`, two weighted kernel drift operators coincide if and only if
for every `x : X`, `y ↦ K₁ (x, y) * ρ₁ y` and `y ↦ K₂ (x, y) * ρ₂ y` agree `μ`-almost everywhere. -/
theorem weightedKernelDriftCLM_eq_iff [T1Space X] {μ : Measure X} [NullSingletonClass μ]
    {ρ₁ ρ₂ : X → ℝ} (hρ₁ : Integrable ρ₁ μ) (hρ₂ : Integrable ρ₂ μ) (K₁ K₂ : C(X × X, ℝ)) :
    weightedKernelDriftCLM μ ρ₁ hρ₁ K₁ = weightedKernelDriftCLM μ ρ₂ hρ₂ K₂ ↔
      ∀ x : X, (fun y ↦ K₁ (x, y) * ρ₁ y) =ᵐ[μ] (fun y ↦ K₂ (x, y) * ρ₂ y) :=
  (weightedKernelDriftCLM_eq_iff_weightedContinuousKernelCLM_eq hρ₁ hρ₂ K₁ K₂).trans
    (weightedContinuousKernelCLM_eq_iff hρ₁ hρ₂ K₁ K₂)

end OperatorUniqueness
end Uniqueness

end MeasureTheory

/-! ### Section 3: Countable pointwise-dense weak operator metric on `C(X, ℝ) →L[ℝ] C(X, ℝ)` -/

namespace ContinuousLinearMap

/-- A countable separating evaluation basis for `C(X, ℝ)`: a sequence `fSeq` in the closed unit
ball whose range is dense in `Metric.closedBall (0 : C(X, ℝ)) 1`, together with a dense sequence
`zSeq` in `X`. -/
structure WeakEvalBasis (X : Type*) [TopologicalSpace X] [CompactSpace X] where
  /-- Test sequence in the closed unit ball of `C(X, ℝ)`. -/
  fSeq : ℕ → C(X, ℝ)
  /-- Dense evaluation sequence in `X`. -/
  zSeq : ℕ → X
  /-- Uniform unit-ball bound on `fSeq`. -/
  norm_fSeq_le_one : ∀ m, ‖fSeq m‖ ≤ 1
  /-- Density of `zSeq` in `X`. -/
  denseRange_zSeq : DenseRange zSeq
  /-- Density of `fSeq` in the closed unit ball of `C(X, ℝ)`. -/
  closedBall_subset_closure_range_fSeq :
    Metric.closedBall (0 : C(X, ℝ)) 1 ⊆ closure (Set.range fSeq)

section WeakEvalMetric

private def weakEvalWeight (p : ℕ × ℕ) : ℝ := (1 / 2 : ℝ) ^ (p.1 + p.2 + 2)

private theorem weakEvalWeight_eq_mul (p : ℕ × ℕ) :
    weakEvalWeight p = (1 / 2 : ℝ) ^ (p.1 + 1) * (1 / 2 : ℝ) ^ (p.2 + 1) := by
  unfold weakEvalWeight; rw [← pow_add]; congr 1; omega

private theorem summable_half_pow_succ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
  (summable_geometric_two).mul_left (1 / 2 : ℝ) |>.congr fun n ↦ by rw [pow_succ']

private theorem tsum_half_pow_succ : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
  rw [show (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n from
    funext fun n ↦ pow_succ' _ n, tsum_mul_left, tsum_geometric_two]
  norm_num

private theorem summable_weakEvalWeight : Summable weakEvalWeight := by
  rw [show weakEvalWeight = fun p : ℕ × ℕ ↦ (1 / 2 : ℝ) ^ (p.1 + 1) * (1 / 2 : ℝ) ^ (p.2 + 1) from
    funext weakEvalWeight_eq_mul]
  exact summable_half_pow_succ.mul_of_nonneg summable_half_pow_succ
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)

private theorem tsum_weakEvalWeight : ∑' p : ℕ × ℕ, weakEvalWeight p = 1 := by
  rw [summable_weakEvalWeight.tsum_prod]
  simp_rw [weakEvalWeight_eq_mul, tsum_mul_left, tsum_half_pow_succ, mul_one]
  exact tsum_half_pow_succ

variable {X : Type*} [TopologicalSpace X]

/-- Countable pointwise-evaluation weak operator pseudometric on `C(X, ℝ) →L[ℝ] C(X, ℝ)`
associated to test sequences `fSeq : ℕ → C(X, ℝ)` and `zSeq : ℕ → X`. -/
def weakEvalDist (fSeq : ℕ → C(X, ℝ)) (zSeq : ℕ → X) (S T : C(X, ℝ) →L[ℝ] C(X, ℝ)) : ℝ :=
  ∑' m : ℕ, ∑' q : ℕ,
    (1 / 2 : ℝ) ^ (m + q + 2) * min 1 |(S (fSeq m)) (zSeq q) - (T (fSeq m)) (zSeq q)|

/-- Definitional unfolding lemma for `weakEvalDist`. -/
theorem weakEvalDist_def (fSeq : ℕ → C(X, ℝ)) (zSeq : ℕ → X) (S T : C(X, ℝ) →L[ℝ] C(X, ℝ)) :
    weakEvalDist fSeq zSeq S T = ∑' m : ℕ, ∑' q : ℕ,
      (1 / 2 : ℝ) ^ (m + q + 2) * min 1 |(S (fSeq m)) (zSeq q) - (T (fSeq m)) (zSeq q)| := by rfl

/-- Summability over `ℕ × ℕ` of the weighted evaluation terms defining `weakEvalDist`. -/
theorem summable_weakEvalTerm_prod (fSeq : ℕ → C(X, ℝ)) (zSeq : ℕ → X)
    (S T : C(X, ℝ) →L[ℝ] C(X, ℝ)) :
    Summable (fun p : ℕ × ℕ ↦ (1 / 2 : ℝ) ^ (p.1 + p.2 + 2) *
      min 1 |(S (fSeq p.1)) (zSeq p.2) - (T (fSeq p.1)) (zSeq p.2)|) :=
  summable_weakEvalWeight.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (by positivity) (le_min zero_le_one (abs_nonneg _)))
    (fun _ ↦ (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (mul_one _))

/-- Equality of the iterated series `weakEvalDist` with the single `ℕ × ℕ` `tsum`. -/
theorem weakEvalDist_eq_tsum_prod (fSeq : ℕ → C(X, ℝ)) (zSeq : ℕ → X)
    (S T : C(X, ℝ) →L[ℝ] C(X, ℝ)) :
    weakEvalDist fSeq zSeq S T = ∑' p : ℕ × ℕ, (1 / 2 : ℝ) ^ (p.1 + p.2 + 2) *
      min 1 |(S (fSeq p.1)) (zSeq p.2) - (T (fSeq p.1)) (zSeq p.2)| :=
  ((summable_weakEvalTerm_prod fSeq zSeq S T).tsum_prod).symm

/-- Nonnegativity of `weakEvalDist`. -/
theorem weakEvalDist_nonneg (fSeq : ℕ → C(X, ℝ)) (zSeq : ℕ → X) (S T : C(X, ℝ) →L[ℝ] C(X, ℝ)) :
    0 ≤ weakEvalDist fSeq zSeq S T := by
  rw [weakEvalDist_eq_tsum_prod]
  exact tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (le_min zero_le_one (abs_nonneg _))

/-- Uniform upper bound `weakEvalDist fSeq zSeq S T ≤ 1`. -/
theorem weakEvalDist_le_one (fSeq : ℕ → C(X, ℝ)) (zSeq : ℕ → X) (S T : C(X, ℝ) →L[ℝ] C(X, ℝ)) :
    weakEvalDist fSeq zSeq S T ≤ 1 := by
  rw [weakEvalDist_eq_tsum_prod]
  exact ((summable_weakEvalTerm_prod fSeq zSeq S T).tsum_le_tsum (fun _ ↦
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (mul_one _))
    summable_weakEvalWeight).trans_eq tsum_weakEvalWeight

@[simp]
theorem weakEvalDist_self (fSeq : ℕ → C(X, ℝ)) (zSeq : ℕ → X) (S : C(X, ℝ) →L[ℝ] C(X, ℝ)) :
    weakEvalDist fSeq zSeq S S = 0 := by simp [weakEvalDist]

/-- Symmetry of `weakEvalDist`. -/
theorem weakEvalDist_comm (fSeq : ℕ → C(X, ℝ)) (zSeq : ℕ → X) (S T : C(X, ℝ) →L[ℝ] C(X, ℝ)) :
    weakEvalDist fSeq zSeq S T = weakEvalDist fSeq zSeq T S := by
  simp only [weakEvalDist_eq_tsum_prod, abs_sub_comm]

/-- Triangle inequality for `weakEvalDist`. -/
theorem weakEvalDist_triangle (fSeq : ℕ → C(X, ℝ)) (zSeq : ℕ → X)
    (S T U : C(X, ℝ) →L[ℝ] C(X, ℝ)) :
    weakEvalDist fSeq zSeq S U ≤ weakEvalDist fSeq zSeq S T + weakEvalDist fSeq zSeq T U := by
  rw [weakEvalDist_eq_tsum_prod, weakEvalDist_eq_tsum_prod, weakEvalDist_eq_tsum_prod,
    ← (summable_weakEvalTerm_prod fSeq zSeq S T).tsum_add
      (summable_weakEvalTerm_prod fSeq zSeq T U)]
  refine (summable_weakEvalTerm_prod fSeq zSeq S U).tsum_le_tsum (fun p ↦ ?_)
    ((summable_weakEvalTerm_prod fSeq zSeq S T).add (summable_weakEvalTerm_prod fSeq zSeq T U))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have htri := abs_sub_le ((S (fSeq p.1)) (zSeq p.2)) ((T (fSeq p.1)) (zSeq p.2))
    ((U (fSeq p.1)) (zSeq p.2))
  rcases le_total 1 |(S (fSeq p.1)) (zSeq p.2) - (T (fSeq p.1)) (zSeq p.2)| with ha | ha <;>
    rcases le_total 1 |(T (fSeq p.1)) (zSeq p.2) - (U (fSeq p.1)) (zSeq p.2)| with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]; exact (min_le_left _ _).trans (by norm_num)
  · rw [min_eq_left ha, min_eq_right hb]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
  · rw [min_eq_right ha, min_eq_left hb]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left (abs_nonneg _))
  · rw [min_eq_right ha, min_eq_right hb]; exact (min_le_right _ _).trans htri

/-- Each individual `(m, q)` weighted evaluation term is bounded above by `weakEvalDist`. -/
theorem weakEvalTerm_le_weakEvalDist (fSeq : ℕ → C(X, ℝ)) (zSeq : ℕ → X)
    (S T : C(X, ℝ) →L[ℝ] C(X, ℝ)) (m q : ℕ) :
    (1 / 2 : ℝ) ^ (m + q + 2) * min 1 |(S (fSeq m)) (zSeq q) - (T (fSeq m)) (zSeq q)| ≤
      weakEvalDist fSeq zSeq S T := by
  rw [weakEvalDist_eq_tsum_prod]
  exact (summable_weakEvalTerm_prod fSeq zSeq S T).le_tsum (m, q) fun _ _ ↦
    mul_nonneg (by positivity) (le_min zero_le_one (abs_nonneg _))

/-- Dominated series convergence for `weakEvalDist` along any filter `l`: `weakEvalDist` tends to
`0` if and only if `(S i (fSeq m)) (zSeq q) → (T (fSeq m)) (zSeq q)` for every `m, q : ℕ`. -/
theorem tendsto_weakEvalDist_zero_iff {ι : Type*} {l : Filter ι}
    (fSeq : ℕ → C(X, ℝ)) (zSeq : ℕ → X)
    {S : ι → C(X, ℝ) →L[ℝ] C(X, ℝ)} {T : C(X, ℝ) →L[ℝ] C(X, ℝ)} :
    Tendsto (fun i ↦ weakEvalDist fSeq zSeq (S i) T) l (𝓝 0) ↔
      ∀ m q : ℕ, Tendsto (fun i ↦ (S i (fSeq m)) (zSeq q)) l (𝓝 ((T (fSeq m)) (zSeq q))) := by
  constructor
  · intro ht m q
    have hw_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + q + 2) := by positivity
    have hterm : Tendsto (fun i ↦ (1 / 2 : ℝ) ^ (m + q + 2) *
        min 1 |(S i (fSeq m)) (zSeq q) - (T (fSeq m)) (zSeq q)|) l (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ ↦ mul_nonneg hw_pos.le (le_min zero_le_one (abs_nonneg _)))
        (fun i ↦ weakEvalTerm_le_weakEvalDist fSeq zSeq (S i) T m q)
    have hmin : Tendsto (fun i ↦ min 1 |(S i (fSeq m)) (zSeq q) - (T (fSeq m)) (zSeq q)|)
        l (𝓝 0) := by
      simpa only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hw_pos.ne', one_mul] using
        hterm.const_mul (((1 / 2 : ℝ) ^ (m + q + 2))⁻¹)
    have habs : Tendsto (fun i ↦ |(S i (fSeq m)) (zSeq q) - (T (fSeq m)) (zSeq q)|) l (𝓝 0) := by
      refine hmin.congr' ?_
      filter_upwards [hmin.eventually (gt_mem_nhds (zero_lt_one' ℝ))] with i hi
      refine min_eq_right ?_
      by_contra hnot; push Not at hnot
      have : min 1 |(S i (fSeq m)) (zSeq q) - (T (fSeq m)) (zSeq q)| = 1 := min_eq_left hnot.le
      linarith
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)
  · intro hcoords
    simp_rw [weakEvalDist_eq_tsum_prod]
    rw [show (0 : ℝ) = ∑' _ : ℕ × ℕ, (0 : ℝ) from tsum_zero.symm]
    refine tendsto_tsum_of_dominated_convergence summable_weakEvalWeight (fun p ↦ ?_)
      (.of_forall fun _ _ ↦ ?_)
    · have habs : Tendsto (fun i ↦ |(S i (fSeq p.1)) (zSeq p.2) - (T (fSeq p.1)) (zSeq p.2)|)
          l (𝓝 0) := by
        simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp (hcoords p.1 p.2)
      have hmin : Tendsto (fun i ↦ min 1 |(S i (fSeq p.1)) (zSeq p.2) - (T (fSeq p.1)) (zSeq p.2)|)
          l (𝓝 0) := by
        simpa only [min_eq_right zero_le_one] using (tendsto_const_nhds (x := (1 : ℝ))).min habs
      simpa only [mul_zero] using hmin.const_mul ((1 / 2 : ℝ) ^ (p.1 + p.2 + 2))
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (le_min zero_le_one (abs_nonneg _)))]
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (mul_one _)

/-- Type wrapper equipping `C(X, ℝ) →L[ℝ] C(X, ℝ)` with the countable pointwise-evaluation weak
operator pseudometric `weakEvalDist fSeq zSeq`. -/
@[ext]
structure WeakEvalCLM (fSeq : ℕ → C(X, ℝ)) (zSeq : ℕ → X) where
  /-- The underlying continuous linear operator on `C(X, ℝ)`. -/
  ofWeakEval : C(X, ℝ) →L[ℝ] C(X, ℝ)

namespace WeakEvalCLM

variable {fSeq : ℕ → C(X, ℝ)} {zSeq : ℕ → X}

/-- Equivalence between `WeakEvalCLM fSeq zSeq` and `C(X, ℝ) →L[ℝ] C(X, ℝ)`. -/
def equiv (fSeq : ℕ → C(X, ℝ)) (zSeq : ℕ → X) :
    WeakEvalCLM fSeq zSeq ≃ (C(X, ℝ) →L[ℝ] C(X, ℝ)) :=
  ⟨WeakEvalCLM.ofWeakEval, WeakEvalCLM.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem equiv_apply (T : WeakEvalCLM fSeq zSeq) : equiv fSeq zSeq T = T.ofWeakEval := by rfl

@[simp, grind =]
theorem equiv_symm_apply (T : C(X, ℝ) →L[ℝ] C(X, ℝ)) : (equiv fSeq zSeq).symm T = ⟨T⟩ := by rfl

/-- Countable evaluation coordinate map `T ↦ ((m, q) ↦ (T (fSeq m)) (zSeq q))` into `ℕ × ℕ → ℝ`. -/
def coordMap (fSeq : ℕ → C(X, ℝ)) (zSeq : ℕ → X) (T : WeakEvalCLM fSeq zSeq) (p : ℕ × ℕ) : ℝ :=
  (T.ofWeakEval (fSeq p.1)) (zSeq p.2)

@[simp, grind =]
theorem coordMap_apply (T : WeakEvalCLM fSeq zSeq) (p : ℕ × ℕ) :
    coordMap fSeq zSeq T p = (T.ofWeakEval (fSeq p.1)) (zSeq p.2) := by rfl

/-- Unconditional `PseudoMetricSpace` on `WeakEvalCLM fSeq zSeq` given by `weakEvalDist`. -/
instance instPseudoMetricSpace : PseudoMetricSpace (WeakEvalCLM fSeq zSeq) where
  dist S T := weakEvalDist fSeq zSeq S.ofWeakEval T.ofWeakEval
  dist_self S := weakEvalDist_self fSeq zSeq S.ofWeakEval
  dist_comm S T := weakEvalDist_comm fSeq zSeq S.ofWeakEval T.ofWeakEval
  dist_triangle S T U := weakEvalDist_triangle fSeq zSeq S.ofWeakEval T.ofWeakEval U.ofWeakEval

@[simp, grind =]
theorem dist_eq (S T : WeakEvalCLM fSeq zSeq) :
    dist S T = weakEvalDist fSeq zSeq S.ofWeakEval T.ofWeakEval := rfl

/-- The weak evaluation topology on `WeakEvalCLM fSeq zSeq` equals the initial topology induced by
the countable coordinate map `coordMap fSeq zSeq : WeakEvalCLM fSeq zSeq → (ℕ × ℕ → ℝ)`. -/
theorem topologicalSpace_eq_induced (fSeq : ℕ → C(X, ℝ)) (zSeq : ℕ → X) :
    (inferInstance : TopologicalSpace (WeakEvalCLM fSeq zSeq)) =
      TopologicalSpace.induced (coordMap fSeq zSeq) Pi.topologicalSpace := by
  refine TopologicalSpace.ext_nhds fun T ↦ ?_
  rw [nhds_induced]
  refine le_antisymm ?_ ?_
  · rw [← tendsto_iff_comap, tendsto_pi_nhds]
    intro p
    exact (tendsto_weakEvalDist_zero_iff fSeq zSeq).mp
      (tendsto_iff_dist_tendsto_zero.mp tendsto_id) p.1 p.2
  · change Tendsto id (Filter.comap (coordMap fSeq zSeq) (𝓝 (coordMap fSeq zSeq T))) (𝓝 T)
    refine tendsto_iff_dist_tendsto_zero.mpr <|
      (tendsto_weakEvalDist_zero_iff fSeq zSeq).mpr fun m q ↦ ?_
    have hc : Tendsto (coordMap fSeq zSeq)
        (Filter.comap (coordMap fSeq zSeq) (𝓝 (coordMap fSeq zSeq T)))
        (𝓝 (coordMap fSeq zSeq T)) := tendsto_comap
    exact (tendsto_pi_nhds.mp hc) (m, q)

/-- `WeakEvalCLM fSeq zSeq` is always second-countable (and hence separable). -/
instance instSecondCountableTopology : SecondCountableTopology (WeakEvalCLM fSeq zSeq) :=
  let hind : IsInducing (coordMap fSeq zSeq) := ⟨topologicalSpace_eq_induced fSeq zSeq⟩
  hind.secondCountableTopology

/-- Borel measurable space on `WeakEvalCLM fSeq zSeq`. -/
instance instMeasurableSpace : MeasurableSpace (WeakEvalCLM fSeq zSeq) :=
  borel (WeakEvalCLM fSeq zSeq)

/-- `WeakEvalCLM fSeq zSeq` is a Borel space with respect to its weak evaluation topology. -/
instance instBorelSpace : BorelSpace (WeakEvalCLM fSeq zSeq) := ⟨rfl⟩

/-- Borel measurability characterization: `F : Ω → WeakEvalCLM fSeq zSeq` is Borel measurable if
and only if each evaluation coordinate `ω ↦ ((F ω).ofWeakEval (fSeq m)) (zSeq q)` is measurable. -/
theorem measurable_iff_coords {Ω : Type*} [MeasurableSpace Ω] {F : Ω → WeakEvalCLM fSeq zSeq} :
    Measurable F ↔ ∀ m q : ℕ, Measurable (fun ω ↦ ((F ω).ofWeakEval (fSeq m)) (zSeq q)) := by
  have hborel : (instMeasurableSpace (fSeq := fSeq) (zSeq := zSeq)) =
      MeasurableSpace.comap (coordMap fSeq zSeq) MeasurableSpace.pi := by
    change @borel _ (inferInstance : TopologicalSpace (WeakEvalCLM fSeq zSeq)) = _
    rw [topologicalSpace_eq_induced fSeq zSeq, borel_comap, ← BorelSpace.measurable_eq]
  rw [measurable_iff_comap_le, hborel, MeasurableSpace.comap_comp, ← measurable_iff_comap_le,
    measurable_pi_iff]
  exact ⟨fun h m q ↦ h (m, q), fun h ⟨m, q⟩ ↦ h m q⟩

end WeakEvalCLM

section CompactDomain

variable [CompactSpace X]

/-- The canonical identity map from operator norm into `WeakEvalCLM fSeq zSeq` is continuous. -/
theorem WeakEvalCLM.continuous_mk {fSeq : ℕ → C(X, ℝ)} {zSeq : ℕ → X} :
    Continuous (WeakEvalCLM.mk (fSeq := fSeq) (zSeq := zSeq)) := by
  rw [continuous_iff_continuousAt]
  intro T
  refine tendsto_iff_dist_tendsto_zero.mpr <|
    (tendsto_weakEvalDist_zero_iff fSeq zSeq).mpr fun m q ↦ ?_
  exact ((continuous_eval_const (zSeq q)).comp
    (ContinuousLinearMap.apply ℝ C(X, ℝ) (fSeq m)).continuous).continuousAt

/-- Norm domination: when `‖fSeq m‖ ≤ 1` for all `m`, `weakEvalDist` is at most `min 1 ‖S - T‖`. -/
theorem weakEvalDist_le_min_one_norm {fSeq : ℕ → C(X, ℝ)} (hf : ∀ m, ‖fSeq m‖ ≤ 1)
    (zSeq : ℕ → X) (S T : C(X, ℝ) →L[ℝ] C(X, ℝ)) :
    weakEvalDist fSeq zSeq S T ≤ min 1 ‖S - T‖ := by
  rw [weakEvalDist_eq_tsum_prod]
  calc ∑' p : ℕ × ℕ, (1 / 2 : ℝ) ^ (p.1 + p.2 + 2) *
          min 1 |(S (fSeq p.1)) (zSeq p.2) - (T (fSeq p.1)) (zSeq p.2)|
      ≤ ∑' p : ℕ × ℕ, weakEvalWeight p * min 1 ‖S - T‖ := by
        refine (summable_weakEvalTerm_prod fSeq zSeq S T).tsum_le_tsum (fun p ↦ ?_)
          (summable_weakEvalWeight.mul_right _)
        refine mul_le_mul_of_nonneg_left (min_le_min_left 1 ?_) (by positivity)
        have hsub : |(S (fSeq p.1)) (zSeq p.2) - (T (fSeq p.1)) (zSeq p.2)| =
            ‖((S - T) (fSeq p.1)) (zSeq p.2)‖ := by simp [Real.norm_eq_abs]
        rw [hsub]
        calc ‖((S - T) (fSeq p.1)) (zSeq p.2)‖
            ≤ ‖(S - T) (fSeq p.1)‖ := ContinuousMap.norm_coe_le_norm _ _
          _ ≤ ‖S - T‖ * ‖fSeq p.1‖ := (S - T).le_opNorm _
          _ ≤ ‖S - T‖ * 1 := mul_le_mul_of_nonneg_left (hf p.1) (norm_nonneg _)
          _ = ‖S - T‖ := mul_one _
    _ = (∑' p : ℕ × ℕ, weakEvalWeight p) * min 1 ‖S - T‖ := tsum_mul_right
    _ = min 1 ‖S - T‖ := by rw [tsum_weakEvalWeight, one_mul]

/-- Operator-norm domination `weakEvalDist fSeq zSeq S T ≤ ‖S - T‖` whenever `‖fSeq m‖ ≤ 1`. -/
theorem weakEvalDist_le_norm {fSeq : ℕ → C(X, ℝ)} (hf : ∀ m, ‖fSeq m‖ ≤ 1)
    (zSeq : ℕ → X) (S T : C(X, ℝ) →L[ℝ] C(X, ℝ)) :
    weakEvalDist fSeq zSeq S T ≤ ‖S - T‖ :=
  (weakEvalDist_le_min_one_norm hf zSeq S T).trans (min_le_right _ _)

/-- Separation criterion: when `zSeq` is dense in `X` and `fSeq` is dense in the closed unit ball
of `C(X, ℝ)`, `weakEvalDist fSeq zSeq S T = 0` if and only if `S = T`. -/
theorem weakEvalDist_eq_zero_iff {fSeq : ℕ → C(X, ℝ)} {zSeq : ℕ → X} (hz : DenseRange zSeq)
    (hf : Metric.closedBall (0 : C(X, ℝ)) 1 ⊆ closure (Set.range fSeq))
    (S T : C(X, ℝ) →L[ℝ] C(X, ℝ)) :
    weakEvalDist fSeq zSeq S T = 0 ↔ S = T := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h]⟩
  have hterm : ∀ m q : ℕ, (S (fSeq m)) (zSeq q) = (T (fSeq m)) (zSeq q) := fun m q ↦ by
    have hle := weakEvalTerm_le_weakEvalDist fSeq zSeq S T m q
    rw [h0] at hle
    have hprod : (1 / 2 : ℝ) ^ (m + q + 2) *
        min 1 |(S (fSeq m)) (zSeq q) - (T (fSeq m)) (zSeq q)| = 0 :=
      le_antisymm hle (mul_nonneg (by positivity) (le_min zero_le_one (abs_nonneg _)))
    have hmin : min 1 |(S (fSeq m)) (zSeq q) - (T (fSeq m)) (zSeq q)| = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (by positivity)
    have habs : |(S (fSeq m)) (zSeq q) - (T (fSeq m)) (zSeq q)| = 0 := by
      rcases min_cases (1 : ℝ) |(S (fSeq m)) (zSeq q) - (T (fSeq m)) (zSeq q)| with
        ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  have hseq : ∀ m : ℕ, S (fSeq m) = T (fSeq m) := fun m ↦ by
    ext x
    exact congrFun (hz.equalizer (S (fSeq m)).continuous (T (fSeq m)).continuous
      (funext (hterm m))) x
  have hball : ∀ g ∈ Metric.closedBall (0 : C(X, ℝ)) 1, S g = T g := fun g hg ↦
    closure_minimal (by rintro _ ⟨m, rfl⟩; exact hseq m)
      (isClosed_eq S.continuous T.continuous) (hf hg)
  ext g x
  by_cases hg0 : g = 0
  · simp [hg0]
  · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    have hu : ‖g‖⁻¹ • g ∈ Metric.closedBall (0 : C(X, ℝ)) 1 := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm]
      rw [inv_mul_cancel₀ hgn.ne']
    rw [show S g = T g by rw [← smul_inv_smul₀ hgn.ne' g, map_smul S, map_smul T, hball _ hu]]

/-- Every nonempty compact metrizable space admits a countable separating evaluation basis
`WeakEvalBasis X`. -/
theorem WeakEvalBasis.exists_of_compact [TopologicalSpace.MetrizableSpace X] [Nonempty X] :
    Nonempty (WeakEvalBasis X) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨zSeq, hz⟩ := TopologicalSpace.exists_dense_seq X
  have : Nonempty (Metric.closedBall (0 : C(X, ℝ)) 1) := ⟨⟨0, by simp⟩⟩
  obtain ⟨uSeq, hu⟩ := TopologicalSpace.exists_dense_seq (Metric.closedBall (0 : C(X, ℝ)) 1)
  refine ⟨⟨fun m ↦ (uSeq m).1, zSeq, fun m ↦ ?_, hz, fun g hg ↦ ?_⟩⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right] using (uSeq m).2
  · have hmem : (⟨g, hg⟩ : Metric.closedBall (0 : C(X, ℝ)) 1) ∈ closure (Set.range uSeq) :=
      hu.closure_eq ▸ Set.mem_univ _
    have hrange : Subtype.val '' Set.range uSeq = Set.range (fun m ↦ (uSeq m).1) := by ext y; simp
    exact hrange ▸ image_closure_subset_closure_image continuous_subtype_val ⟨⟨g, hg⟩, hmem, rfl⟩

/-- When `‖fSeq m‖ ≤ 1` for all `m`, the canonical map from operator norm into
`WeakEvalCLM fSeq zSeq` is `1`-Lipschitz. -/
theorem WeakEvalCLM.lipschitzWith_one_mk {fSeq : ℕ → C(X, ℝ)} {zSeq : ℕ → X}
    (hf : ∀ m, ‖fSeq m‖ ≤ 1) :
    LipschitzWith 1 (WeakEvalCLM.mk (fSeq := fSeq) (zSeq := zSeq)) :=
  LipschitzWith.of_dist_le_mul fun S T ↦ by
    simpa only [NNReal.coe_one, one_mul, WeakEvalCLM.dist_eq, dist_eq_norm] using
      weakEvalDist_le_norm hf zSeq S T

/-- Upgrade `WeakEvalCLM fSeq zSeq` to a `MetricSpace` when `zSeq` is dense in `X` and `fSeq`
is dense in the closed unit ball of `C(X, ℝ)`. -/
@[instance_reducible]
def WeakEvalCLM.metricSpaceOfDense {fSeq : ℕ → C(X, ℝ)} {zSeq : ℕ → X} (hz : DenseRange zSeq)
    (hf : Metric.closedBall (0 : C(X, ℝ)) 1 ⊆ closure (Set.range fSeq)) :
    MetricSpace (WeakEvalCLM fSeq zSeq) :=
  { toPseudoMetricSpace := WeakEvalCLM.instPseudoMetricSpace
    eq_of_dist_eq_zero := fun {S T} h ↦
      WeakEvalCLM.ext ((weakEvalDist_eq_zero_iff hz hf S.ofWeakEval T.ofWeakEval).mp h) }

/-- Canonical `MetricSpace` instance on `WeakEvalCLM B.fSeq B.zSeq` for any `WeakEvalBasis X`. -/
instance WeakEvalCLM.instMetricSpace (B : WeakEvalBasis X) :
    MetricSpace (WeakEvalCLM B.fSeq B.zSeq) :=
  WeakEvalCLM.metricSpaceOfDense B.denseRange_zSeq B.closedBall_subset_closure_range_fSeq

/-- Compact topological embedding transfer into `WeakEvalCLM`: any operator-norm continuous
injective map from a compact space `Θ` into `C(X, ℝ) →L[ℝ] C(X, ℝ)` induces a closed topological
embedding into `WeakEvalCLM B.fSeq B.zSeq` for any `WeakEvalBasis X`. -/
theorem WeakEvalCLM.isClosedEmbedding_mk_comp {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    (B : WeakEvalBasis X) {Φ : Θ → (C(X, ℝ) →L[ℝ] C(X, ℝ))}
    (hcont : Continuous Φ) (hinj : Function.Injective Φ) :
    IsClosedEmbedding (fun θ ↦ WeakEvalCLM.mk (fSeq := B.fSeq) (zSeq := B.zSeq) (Φ θ)) := by
  let _ : MetricSpace (WeakEvalCLM B.fSeq B.zSeq) := WeakEvalCLM.instMetricSpace B
  have hcomp : Continuous (fun θ ↦ WeakEvalCLM.mk (fSeq := B.fSeq) (zSeq := B.zSeq) (Φ θ)) :=
    WeakEvalCLM.continuous_mk.comp hcont
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap hcomp
    (fun _ _ h ↦ hinj (congrArg WeakEvalCLM.ofWeakEval h)) fun _ hC ↦
      (hC.isCompact.image hcomp).isClosed

/-- Topological embedding form of `WeakEvalCLM.isClosedEmbedding_mk_comp`. -/
theorem WeakEvalCLM.isEmbedding_mk_comp {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    (B : WeakEvalBasis X) {Φ : Θ → (C(X, ℝ) →L[ℝ] C(X, ℝ))}
    (hcont : Continuous Φ) (hinj : Function.Injective Φ) :
    IsEmbedding (fun θ ↦ WeakEvalCLM.mk (fSeq := B.fSeq) (zSeq := B.zSeq) (Φ θ)) :=
  (WeakEvalCLM.isClosedEmbedding_mk_comp B hcont hinj).isEmbedding

end CompactDomain
end WeakEvalMetric

end ContinuousLinearMap

/-! ### Section 4: Nontrivial witnesses on `[0, 1]` -/

section Witnesses

open MeasureTheory ContinuousLinearMap

/-- Concrete positive witness on the compact nontrivial metric space `[0, 1]` equipped with
Lebesgue measure: the constant-one kernel and density yield nonzero weighted integral and drift
operators on `C([0, 1], ℝ)`. -/
theorem MeasureTheory.unitIccWeightedKernel_witness :
    let μ : Measure (Set.Icc (0 : ℝ) 1) := (volume : Measure ℝ).comap Subtype.val
    ∃ (hρ : Integrable (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)) μ),
      NullSingletonClass μ ∧
      weightedContinuousKernelCLM μ (fun _ ↦ 1) hρ 1 ≠ 0 ∧
      weightedKernelDriftCLM μ (fun _ ↦ 1) hρ 1 ≠ 0 := by
  intro μ
  have hemb := MeasurableEmbedding.subtype_coe (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
  have hμ_univ : μ Set.univ = 1 := by
    rw [Measure.comap_apply _ Subtype.val_injective (fun _ hs ↦ hemb.measurableSet_image.mpr hs)
      _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe, Real.volume_Icc]; norm_num
  have : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.one_lt_top⟩
  have hno : NullSingletonClass μ := ⟨fun x ↦ by
    rw [Measure.comap_apply _ Subtype.val_injective (fun _ hs ↦ hemb.measurableSet_image.mpr hs)
      _ (measurableSet_singleton x), Set.image_singleton, Real.volume_singleton]⟩
  refine ⟨integrable_const (1 : ℝ), hno, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hval := congrArg (fun T : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) ↦
      T 1 ⟨0, by norm_num⟩) h0
    simp only [weightedContinuousKernelCLM_apply, ContinuousMap.one_apply, mul_one, zero_apply,
      ContinuousMap.zero_apply, integral_const, smul_eq_mul, Measure.real, hμ_univ,
      ENNReal.toReal_one] at hval
    exact one_ne_zero hval
  · let f : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    have hval0 := congrArg (fun T : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) ↦
      T f ⟨0, by norm_num⟩) h0
    have hval1 := congrArg (fun T : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) ↦
      T f ⟨1, by norm_num⟩) h0
    simp only [weightedKernelDriftCLM_apply_eq_sub, weightedContinuousKernelCLM_apply,
      ContinuousMap.one_apply, mul_one, zero_apply, ContinuousMap.zero_apply, integral_const,
      smul_eq_mul, Measure.real, hμ_univ, ENNReal.toReal_one, one_mul] at hval0 hval1
    have hf0 : f ⟨0, by norm_num⟩ = 0 := rfl; have hf1 : f ⟨1, by norm_num⟩ = 1 := rfl
    rw [hf0] at hval0; rw [hf1] at hval1; linarith

/-- Nontrivial witness on `[0, 1]`: there exists a separating `WeakEvalBasis (Set.Icc (0 : ℝ) 1)`
assigning strictly positive `weakEvalDist` between the identity and zero operators. -/
theorem ContinuousLinearMap.unitIccWeakEvalBasis_witness :
    ∃ B : WeakEvalBasis (Set.Icc (0 : ℝ) 1),
      0 < weakEvalDist B.fSeq B.zSeq (ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ)) 0 := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨B⟩ := WeakEvalBasis.exists_of_compact (X := Set.Icc (0 : ℝ) 1)
  refine ⟨B, lt_of_le_of_ne (weakEvalDist_nonneg _ _ _ _) fun h0 ↦ ?_⟩
  have hid := (weakEvalDist_eq_zero_iff B.denseRange_zSeq
    B.closedBall_subset_closure_range_fSeq _ _).mp h0.symm
  have h1 := congrArg (fun T : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) ↦
    T 1 ⟨0, by norm_num⟩) hid
  simp at h1

end Witnesses
