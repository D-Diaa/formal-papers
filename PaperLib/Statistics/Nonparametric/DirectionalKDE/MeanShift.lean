module

public import PaperLib.Statistics.Nonparametric.DirectionalKDE.KernelDensity
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ClusterPt

import PaperLib.Dynamics.Hyperbolic.LocalInvariantManifold
import PaperLib.Optimization.FirstOrder.SimplexMixture.Zangwill
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Directional Mean Shift: Convexity Ascent, Zangwill Convergence, and Saddle Escape

This module develops directional mean shift for `PaperLib.ProbabilityTheory.directionalKDE` on
unit spheres:
1. **Operator**: `dmsRawVec`, `dmsStep`, normalized gradient alignment, and continuity away
   from zeros of `dmsRawVec`.
2. **Convexity ascent**: quantitative quadratic ascent for convex kernels on `[0, ∞)`, strict
   ascent outside `IsSphereStationaryPoint`, and orbit density convergence.
3. **Zangwill and Lyapunov convergence**: cluster points lie in `IsSphereStationaryPoint`, step
   distances vanish, finite stationary sets yield orbit convergence, and isolated local modes
   trap orbits.
4. **Jacobian and linear rate**: `normalizeField`, `normalizeFieldJacobian`, Fréchet derivative,
   tangential projection and symmetry at fixed points, and local linear convergence rate.
5. **Saddle escape**: measure-zero local stable basins at split-hyperbolic fixed points with
   nontrivial unstable space and almost-everywhere convergence to local modes.

## Main declarations

- Operator: `PaperLib.ProbabilityTheory.dmsRawVec`, `PaperLib.ProbabilityTheory.dmsStep`,
  `PaperLib.ProbabilityTheory.directionalKDEGrad_eq_smul_dmsRawVec`,
  `PaperLib.ProbabilityTheory.gradient_directionalKDE_eq_smul_dmsRawVec`,
  `PaperLib.ProbabilityTheory.dmsStep_eq_normalize_gradient`,
  `PaperLib.ProbabilityTheory.continuousAt_dmsStep_of_dmsRawVec_ne_zero`.
- Ascent & convergence: `PaperLib.ProbabilityTheory.directionalKDE_le_dmsStep_of_convex`,
  `PaperLib.ProbabilityTheory.directionalKDE_le_dmsStep`,
  `PaperLib.ProbabilityTheory.directionalKDE_lt_dmsStep_of_not_isSphereStationaryPoint`,
  `PaperLib.ProbabilityTheory.monotone_directionalKDE_iterate_dmsStep`,
  `PaperLib.ProbabilityTheory.tendsto_directionalKDE_iterate_dmsStep`.
- Zangwill & Lyapunov trapping:
  `PaperLib.ProbabilityTheory.mapClusterPt_isSphereStationaryPoint_iterate_dmsStep`,
  `PaperLib.ProbabilityTheory.tendsto_dist_succ_iterate_dmsStep_zero`,
  `PaperLib.ProbabilityTheory.tendsto_iterate_dmsStep_of_finite_stationary`,
  `PaperLib.ProbabilityTheory.IsSphereLocalMode.isStrictSphereLocalMode_of_isolated_stationary`,
  `PaperLib.ProbabilityTheory.tendsto_iterate_dmsStep_of_isStrictSphereLocalMode_clusterPt`.
- Jacobian & linear rate: `PaperLib.ProbabilityTheory.normalizeField`,
  `PaperLib.ProbabilityTheory.normalizeFieldJacobian`,
  `PaperLib.ProbabilityTheory.hasFDerivAt_normalizeField`,
  `PaperLib.ProbabilityTheory.hasFDerivAt_normalizeField_directionalKDEGrad`,
  `PaperLib.ProbabilityTheory.normalizeFieldJacobian_at_fixedPoint`,
  `PaperLib.ProbabilityTheory.inner_normalizeFieldJacobian_tangential_symm`,
  `PaperLib.ProbabilityTheory.isSelfAdjoint_normalizeFieldJacobian_iff`,
  `PaperLib.ProbabilityTheory.dms_linear_convergence_bound`.
- Saddle escape:
  `PaperLib.ProbabilityTheory.measure_toSphere_localStable_eq_zero_of_splitHyperbolic`,
  `PaperLib.ProbabilityTheory.ae_tendsto_localMode_of_finite_stationary`.

## References

- Yikun Zhang and Yen-Chi Chen, *Kernel Smoothing, Mean Shift, and Their Learning Theory with
  Directional Data*, 2020, DOI `10.48550/arxiv.2010.13523`.
- Kanti V. Mardia and Peter E. Jupp, *Directional Statistics*, Wiley, 1999,
  DOI `10.1002/9780470316979`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Real Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

private lemma continuous_sum_univ {α F : Type*} [TopologicalSpace α] [TopologicalSpace F]
    [AddCommMonoid F] [ContinuousAdd F] {n : ℕ} {f : Fin n → α → F}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : Fin n, f i x) := by
  induction n with
  | zero => simpa using (continuous_const : Continuous (fun _ : α ↦ (0 : F)))
  | succ n ih => simp only [Fin.sum_univ_succ]; exact (hf 0).add (ih fun i ↦ hf i.succ)

/-! ### Section 1: Directional mean shift operator -/

/-- Raw directional mean shift vector `-∑ i, L' ((1 - ⟪x, X i⟫) / h ^ 2) • X i` at `x : E`. -/
@[expose] def dmsRawVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L' : ℝ → ℝ) (h : ℝ) (X : Fin n → Metric.sphere (0 : E) 1) (x : E) : E :=
  -∑ i : Fin n, L' ((1 - ⟪x, (X i : E)⟫) / h ^ 2) • (X i : E)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.dmsRawVec`. -/
theorem dmsRawVec_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L' : ℝ → ℝ) (h : ℝ) (X : Fin n → Metric.sphere (0 : E) 1) (x : E) :
    dmsRawVec L' h X x = -∑ i : Fin n, L' ((1 - ⟪x, (X i : E)⟫) / h ^ 2) • (X i : E) := rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.dmsRawVec`. -/
@[grind =]
theorem dmsRawVec_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L' : ℝ → ℝ) (h : ℝ) (X : Fin n → Metric.sphere (0 : E) 1) (x : E) :
    dmsRawVec L' h X x = -∑ i : Fin n, L' ((1 - ⟪x, (X i : E)⟫) / h ^ 2) • (X i : E) := rfl

/-- Relation between `PaperLib.ProbabilityTheory.directionalKDEGrad` and
`PaperLib.ProbabilityTheory.dmsRawVec`. -/
theorem directionalKDEGrad_eq_smul_dmsRawVec
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L' : ℝ → ℝ) (h : ℝ) (X : Fin n → Metric.sphere (0 : E) 1) (c : ℝ) (x : E) :
    directionalKDEGrad L' h X c x = (c / (n * h ^ 2)) • dmsRawVec L' h X x := by
  rw [directionalKDEGrad_apply, dmsRawVec_apply, neg_smul, smul_neg]

/-- Relation between `gradient (directionalKDE L h X c) x` and
`PaperLib.ProbabilityTheory.dmsRawVec`. -/
theorem gradient_directionalKDE_eq_smul_dmsRawVec
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}
    {L L' : ℝ → ℝ} {h : ℝ} (hh : h ≠ 0) (X : Fin n → Metric.sphere (0 : E) 1) (c : ℝ) {x : E}
    (hL : ∀ i : Fin n,
      HasDerivAt L (L' ((1 - ⟪x, (X i : E)⟫) / h ^ 2)) ((1 - ⟪x, (X i : E)⟫) / h ^ 2)) :
    gradient (directionalKDE L h X c) x = (c / (n * h ^ 2)) • dmsRawVec L' h X x := by
  rw [gradient_directionalKDE hh X c hL, directionalKDEGrad_eq_smul_dmsRawVec]

/-- Directional mean shift update map on `Metric.sphere (0 : E) 1`. -/
@[expose] def dmsStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L' : ℝ → ℝ) (h : ℝ) (X : Fin n → Metric.sphere (0 : E) 1)
    (x : Metric.sphere (0 : E) 1) : Metric.sphere (0 : E) 1 :=
  @dite _ (dmsRawVec L' h X (x : E) = 0) (Classical.propDecidable _)
    (fun _ ↦ x)
    (fun hg ↦ ⟨‖dmsRawVec L' h X (x : E)‖⁻¹ • dmsRawVec L' h X (x : E), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]⟩)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.dmsStep`. -/
theorem dmsStep_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L' : ℝ → ℝ) (h : ℝ) (X : Fin n → Metric.sphere (0 : E) 1) (x : Metric.sphere (0 : E) 1) :
    dmsStep L' h X x =
      @dite _ (dmsRawVec L' h X (x : E) = 0) (Classical.propDecidable _)
        (fun _ ↦ x)
        (fun hg ↦ ⟨‖dmsRawVec L' h X (x : E)‖⁻¹ • dmsRawVec L' h X (x : E), by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]⟩) := rfl

/-- Ambient vector evaluation of `PaperLib.ProbabilityTheory.dmsStep`. -/
@[simp, grind =]
theorem dmsStep_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L' : ℝ → ℝ) (h : ℝ) (X : Fin n → Metric.sphere (0 : E) 1) (x : Metric.sphere (0 : E) 1) :
    (dmsStep L' h X x : E) =
      @ite _ (dmsRawVec L' h X (x : E) = 0) (Classical.propDecidable _)
        (x : E) (‖dmsRawVec L' h X (x : E)‖⁻¹ • dmsRawVec L' h X (x : E)) := by
  classical
  rw [dmsStep_def]
  split_ifs <;> rfl

/-- When `dmsRawVec L' h X (x : E) = 0`, `dmsStep L' h X x = x`. -/
theorem dmsStep_eq_self_of_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L' : ℝ → ℝ) (h : ℝ) (X : Fin n → Metric.sphere (0 : E) 1)
    {x : Metric.sphere (0 : E) 1} (hg : dmsRawVec L' h X (x : E) = 0) :
    dmsStep L' h X x = x := by
  classical
  ext
  rw [dmsStep_apply, ite_eq_left_iff]
  exact fun h0 ↦ False.elim (h0 hg)

/-- When `dmsRawVec L' h X (x : E) ≠ 0`, `dmsStep L' h X x` is the unit normalization of
`dmsRawVec L' h X (x : E)`. -/
theorem dmsStep_eq_normalize_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L' : ℝ → ℝ) (h : ℝ) (X : Fin n → Metric.sphere (0 : E) 1)
    {x : Metric.sphere (0 : E) 1} (hg : dmsRawVec L' h X (x : E) ≠ 0) :
    (dmsStep L' h X x : E) = ‖dmsRawVec L' h X (x : E)‖⁻¹ • dmsRawVec L' h X (x : E) := by
  classical
  rw [dmsStep_apply, ite_eq_right_iff]
  exact fun h0 ↦ False.elim (hg h0)

/-- Alignment of `dmsStep L' h X x` with the normalized ambient gradient of `directionalKDE`. -/
theorem dmsStep_eq_normalize_gradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}
    {L L' : ℝ → ℝ} {h c : ℝ} (hh : h ≠ 0) (hc : 0 < c)
    (X : Fin n → Metric.sphere (0 : E) 1) {x : Metric.sphere (0 : E) 1}
    (hL : ∀ i : Fin n,
      HasDerivAt L (L' ((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2)) ((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2))
    (hgrad : gradient (directionalKDE L h X c) (x : E) ≠ 0) :
    (dmsStep L' h X x : E) =
      ‖gradient (directionalKDE L h X c) (x : E)‖⁻¹ •
        gradient (directionalKDE L h X c) (x : E) := by
  have hgrad_eq := gradient_directionalKDE_eq_smul_dmsRawVec hh X c hL
  have hg_ne : dmsRawVec L' h X (x : E) ≠ 0 := fun h0 ↦ hgrad (by rw [hgrad_eq, h0, smul_zero])
  have hn_ne : (n : ℝ) ≠ 0 := fun h0 ↦ hgrad (by rw [hgrad_eq, h0, zero_mul, div_zero, zero_smul])
  have hcoef_pos : 0 < c / ((n : ℝ) * h ^ 2) :=
    div_pos hc (mul_pos (lt_of_le_of_ne (Nat.cast_nonneg n) hn_ne.symm) (sq_pos_of_ne_zero hh))
  rw [dmsStep_eq_normalize_of_ne_zero L' h X hg_ne, hgrad_eq, norm_smul,
    Real.norm_of_nonneg hcoef_pos.le, mul_inv, smul_smul]
  refine congrArg (fun r : ℝ ↦ r • dmsRawVec L' h X (x : E)) ?_
  field_simp [hn_ne, hh, hc.ne']

private lemma continuous_dmsRawVec_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {L' : ℝ → ℝ} (hL' : ContinuousOn L' (Set.Ici 0)) (h : ℝ)
    (X : Fin n → Metric.sphere (0 : E) 1) :
    Continuous (fun y : Metric.sphere (0 : E) 1 ↦ dmsRawVec L' h X (y : E)) := by
  simp only [dmsRawVec_apply]
  refine Continuous.neg (continuous_sum_univ fun i ↦ ?_)
  refine (hL'.comp_continuous (by fun_prop) fun y ↦ ?_).smul continuous_const
  exact div_nonneg (sub_nonneg.mpr (real_inner_le_one_of_norm_eq_one
    (norm_eq_of_mem_sphere y) (norm_eq_of_mem_sphere (X i)))) (sq_nonneg h)

/-- Continuity of `dmsStep L' h X` away from zeros of `dmsRawVec L' h X`. -/
theorem continuousAt_dmsStep_of_dmsRawVec_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {L' : ℝ → ℝ} (hL' : ContinuousOn L' (Set.Ici 0)) (h : ℝ)
    (X : Fin n → Metric.sphere (0 : E) 1) {x : Metric.sphere (0 : E) 1}
    (hg : dmsRawVec L' h X (x : E) ≠ 0) :
    ContinuousAt (dmsStep L' h X) x := by
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  have hraw := (continuous_dmsRawVec_sphere hL' h X).continuousAt (x := x)
  have hnorm : ContinuousAt (fun v : E ↦ ‖v‖⁻¹ • v) (dmsRawVec L' h X (x : E)) :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hg)).smul continuousAt_id
  refine (ContinuousAt.comp (x := x) hnorm hraw).congr_of_eventuallyEq ?_
  filter_upwards [hraw.tendsto (isOpen_ne.mem_nhds hg)] with y hy
  exact dmsStep_eq_normalize_of_ne_zero L' h X hy

/-! ### Section 2: Convexity ascent inequality and monotone convergence -/

private lemma convexOn_Ici_sub_ge_mul_deriv
    {L L' : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 0) L)
    (hderiv : ∀ r ≥ 0, HasDerivAt L (L' r) r) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    L' r₁ * (r₂ - r₁) ≤ L r₂ - L r₁ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have hslope := hconv.le_slope_of_hasDerivAt hr₁ hr₂ hlt (hderiv r₁ hr₁)
    rw [slope_def_field] at hslope; exact (le_div_iff₀ (sub_pos.mpr hlt)).mp hslope
  · simp
  · have hslope := hconv.slope_le_of_hasDerivAt hr₂ hr₁ hgt (hderiv r₁ hr₁)
    rw [slope_def_field] at hslope; linarith [(div_le_iff₀ (sub_pos.mpr hgt)).mp hslope]

private lemma inner_sub_sphere_eq_half_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : Metric.sphere (0 : E) 1) :
    ⟪(y : E), (y : E) - (x : E)⟫ = (1 / 2 : ℝ) * ‖(y : E) - (x : E)‖ ^ 2 := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y,
    norm_sub_sq_real, norm_eq_of_mem_sphere y, norm_eq_of_mem_sphere x]
  ring

private lemma sub_directionalKDE_ge_inner_dmsRawVec
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n)
    {L L' : ℝ → ℝ} {h c : ℝ} (hh : h ≠ 0) (hc : 0 ≤ c)
    (X : Fin n → Metric.sphere (0 : E) 1) (hconv : ConvexOn ℝ (Set.Ici 0) L)
    (hderiv : ∀ r ≥ 0, HasDerivAt L (L' r) r) (x y : Metric.sphere (0 : E) 1) :
    (c / ((n : ℝ) * h ^ 2)) * ⟪dmsRawVec L' h X (x : E), (y : E) - (x : E)⟫ ≤
      directionalKDE L h X c (y : E) - directionalKDE L h X c (x : E) := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hterm : ∀ i : Fin n,
      (h ^ 2)⁻¹ * ⟪-(L' ((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2) • (X i : E)),
          (y : E) - (x : E)⟫ ≤
        L ((1 - ⟪(y : E), (X i : E)⟫) / h ^ 2) -
          L ((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2) := fun i ↦ by
    have hr₁ : 0 ≤ (1 - ⟪(x : E), (X i : E)⟫) / h ^ 2 :=
      div_nonneg (sub_nonneg.mpr (real_inner_le_one_of_norm_eq_one
        (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere (X i)))) hh2.le
    have hr₂ : 0 ≤ (1 - ⟪(y : E), (X i : E)⟫) / h ^ 2 :=
      div_nonneg (sub_nonneg.mpr (real_inner_le_one_of_norm_eq_one
        (norm_eq_of_mem_sphere y) (norm_eq_of_mem_sphere (X i)))) hh2.le
    have hconv_i := convexOn_Ici_sub_ge_mul_deriv hconv hderiv hr₁ hr₂
    have hlin :
        (h ^ 2)⁻¹ * ⟪-(L' ((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2) • (X i : E)),
            (y : E) - (x : E)⟫ =
          L' ((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2) *
            ((1 - ⟪(y : E), (X i : E)⟫) / h ^ 2 - (1 - ⟪(x : E), (X i : E)⟫) / h ^ 2) := by
      rw [inner_neg_left, inner_smul_left, RCLike.conj_to_real, inner_sub_right,
        real_inner_comm (X i : E) (y : E), real_inner_comm (X i : E) (x : E)]
      ring
    rwa [hlin]
  have hsum :
      (h ^ 2)⁻¹ * ⟪dmsRawVec L' h X (x : E), (y : E) - (x : E)⟫ ≤
        (∑ i : Fin n, L ((1 - ⟪(y : E), (X i : E)⟫) / h ^ 2)) -
          ∑ i : Fin n, L ((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2) := by
    rw [← Finset.sum_sub_distrib, dmsRawVec_apply, ← Finset.sum_neg_distrib, sum_inner,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg hc hn_pos.le)
  convert hmul using 1
  · ring
  · simp only [directionalKDE_apply]; ring

/-- **Quantitative convexity ascent inequality** for directional mean shift. -/
theorem directionalKDE_le_dmsStep_of_convex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n)
    {L L' : ℝ → ℝ} {h c : ℝ} (hh : h ≠ 0) (hc : 0 ≤ c)
    (X : Fin n → Metric.sphere (0 : E) 1) (hconv : ConvexOn ℝ (Set.Ici 0) L)
    (hderiv : ∀ r ≥ 0, HasDerivAt L (L' r) r) (x : Metric.sphere (0 : E) 1) :
    (c / (2 * (n : ℝ) * h ^ 2)) * ‖dmsRawVec L' h X (x : E)‖ *
        ‖(dmsStep L' h X x : E) - (x : E)‖ ^ 2 ≤
      directionalKDE L h X c (dmsStep L' h X x : E) - directionalKDE L h X c (x : E) := by
  have hge := sub_directionalKDE_ge_inner_dmsRawVec hn hh hc X hconv hderiv x (dmsStep L' h X x)
  have hinner :
      ⟪dmsRawVec L' h X (x : E), (dmsStep L' h X x : E) - (x : E)⟫ =
        (1 / 2 : ℝ) * ‖dmsRawVec L' h X (x : E)‖ *
          ‖(dmsStep L' h X x : E) - (x : E)‖ ^ 2 := by
    by_cases hg : dmsRawVec L' h X (x : E) = 0
    · rw [hg, inner_zero_left, norm_zero, mul_zero, zero_mul]
    · have hraw : dmsRawVec L' h X (x : E) =
          ‖dmsRawVec L' h X (x : E)‖ • (dmsStep L' h X x : E) := by
        rw [dmsStep_eq_normalize_of_ne_zero L' h X hg, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg), one_smul]
      conv_lhs => rw [hraw]
      rw [inner_smul_left, RCLike.conj_to_real,
        inner_sub_sphere_eq_half_norm_sq x (dmsStep L' h X x)]
      ring
  rw [hinner] at hge
  convert hge using 1
  ring

/-- **Monotonicity of a single directional mean shift step**. -/
theorem directionalKDE_le_dmsStep
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {L L' : ℝ → ℝ} {h c : ℝ} (hh : h ≠ 0) (hc : 0 ≤ c)
    (X : Fin n → Metric.sphere (0 : E) 1) (hconv : ConvexOn ℝ (Set.Ici 0) L)
    (hderiv : ∀ r ≥ 0, HasDerivAt L (L' r) r) (x : Metric.sphere (0 : E) 1) :
    directionalKDE L h X c (x : E) ≤ directionalKDE L h X c (dmsStep L' h X x : E) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [directionalKDE_apply]
  · have hge := directionalKDE_le_dmsStep_of_convex hn hh hc X hconv hderiv x
    have hnonneg :
        0 ≤ (c / (2 * (n : ℝ) * h ^ 2)) * ‖dmsRawVec L' h X (x : E)‖ *
          ‖(dmsStep L' h X x : E) - (x : E)‖ ^ 2 := by positivity
    linarith

/-- **Strict ascent outside sphere stationary points**. -/
theorem directionalKDE_lt_dmsStep_of_not_isSphereStationaryPoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}
    {L L' : ℝ → ℝ} {h c : ℝ} (hh : h ≠ 0) (hc : 0 < c)
    (X : Fin n → Metric.sphere (0 : E) 1) (hconv : ConvexOn ℝ (Set.Ici 0) L)
    (hderiv : ∀ r ≥ 0, HasDerivAt L (L' r) r) {x : Metric.sphere (0 : E) 1}
    (hx : ¬ IsSphereStationaryPoint (directionalKDE L h X c) x) :
    dmsRawVec L' h X (x : E) ≠ 0 ∧
      dmsStep L' h X x ≠ x ∧
      directionalKDE L h X c (x : E) < directionalKDE L h X c (dmsStep L' h X x : E) := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hL_x : ∀ i : Fin n,
      HasDerivAt L (L' ((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2))
        ((1 - ⟪(x : E), (X i : E)⟫) / h ^ 2) := fun i ↦
    hderiv _ (div_nonneg (sub_nonneg.mpr (real_inner_le_one_of_norm_eq_one
      (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere (X i)))) hh2.le)
  have hgrad := hasGradientAt_directionalKDE hh X c hL_x
  have hgrad_eq := gradient_directionalKDE_eq_smul_dmsRawVec hh X c hL_x
  have hg_ne : dmsRawVec L' h X (x : E) ≠ 0 := fun hg0 ↦ hx ⟨hgrad.differentiableAt, by
    rw [hgrad_eq, hg0, smul_zero, sphereTanProj_apply, inner_zero_left, zero_smul, sub_zero]⟩
  have hn : 0 < n := by
    by_contra! hn0; obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn0
    exact hg_ne (by simp [dmsRawVec_apply])
  have hstep_ne : dmsStep L' h X x ≠ x := fun hstep_eq ↦ by
    apply hx
    rw [isSphereStationaryPoint_iff_gradient_eq_smul]
    refine ⟨hgrad.differentiableAt, (c / ((n : ℝ) * h ^ 2)) * ‖dmsRawVec L' h X (x : E)‖, ?_⟩
    have hcoe : (dmsStep L' h X x : E) = (x : E) := congrArg Subtype.val hstep_eq
    rw [dmsStep_eq_normalize_of_ne_zero L' h X hg_ne] at hcoe
    have hraw : dmsRawVec L' h X (x : E) = ‖dmsRawVec L' h X (x : E)‖ • (x : E) := calc
      dmsRawVec L' h X (x : E)
        = (‖dmsRawVec L' h X (x : E)‖ * ‖dmsRawVec L' h X (x : E)‖⁻¹) •
            dmsRawVec L' h X (x : E) := by
            rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg_ne), one_smul]
      _ = ‖dmsRawVec L' h X (x : E)‖ • (x : E) := by rw [mul_smul, hcoe]
    rw [hgrad_eq]
    conv_lhs => rw [hraw, smul_smul]
  have hge := directionalKDE_le_dmsStep_of_convex hn hh hc.le X hconv hderiv x
  have hdiff_ne : (dmsStep L' h X x : E) - (x : E) ≠ 0 :=
    sub_ne_zero.mpr (Subtype.coe_injective.ne hstep_ne)
  have hpos_lb :
      0 < (c / (2 * (n : ℝ) * h ^ 2)) * ‖dmsRawVec L' h X (x : E)‖ *
        ‖(dmsStep L' h X x : E) - (x : E)‖ ^ 2 := by positivity
  exact ⟨hg_ne, hstep_ne, by linarith⟩

/-- **Monotonicity of density values along directional mean shift orbits**. -/
theorem monotone_directionalKDE_iterate_dmsStep
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {L L' : ℝ → ℝ} {h c : ℝ} (hh : h ≠ 0) (hc : 0 ≤ c)
    (X : Fin n → Metric.sphere (0 : E) 1) (hconv : ConvexOn ℝ (Set.Ici 0) L)
    (hderiv : ∀ r ≥ 0, HasDerivAt L (L' r) r) (x₀ : Metric.sphere (0 : E) 1) :
    Monotone (fun t : ℕ ↦ directionalKDE L h X c ((dmsStep L' h X)^[t] x₀ : E)) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [Function.iterate_succ_apply']
  exact directionalKDE_le_dmsStep hh hc X hconv hderiv _

private lemma continuous_directionalKDE_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {L : ℝ → ℝ} (hL : ContinuousOn L (Set.Ici 0)) (h : ℝ)
    (X : Fin n → Metric.sphere (0 : E) 1) (c : ℝ) :
    Continuous (fun y : Metric.sphere (0 : E) 1 ↦ directionalKDE L h X c (y : E)) := by
  simp only [directionalKDE_apply]
  refine continuous_const.mul (continuous_sum_univ fun i ↦ ?_)
  refine hL.comp_continuous (by fun_prop) fun y ↦ ?_
  exact div_nonneg (sub_nonneg.mpr (real_inner_le_one_of_norm_eq_one
    (norm_eq_of_mem_sphere y) (norm_eq_of_mem_sphere (X i)))) (sq_nonneg h)

/-- **Convergence of density values along directional mean shift orbits**. -/
theorem tendsto_directionalKDE_iterate_dmsStep
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    {L L' : ℝ → ℝ} {h c : ℝ} (hh : h ≠ 0) (hc : 0 ≤ c)
    (X : Fin n → Metric.sphere (0 : E) 1) (hconv : ConvexOn ℝ (Set.Ici 0) L)
    (hderiv : ∀ r ≥ 0, HasDerivAt L (L' r) r) (x₀ : Metric.sphere (0 : E) 1) :
    Filter.Tendsto (fun t : ℕ ↦ directionalKDE L h X c ((dmsStep L' h X)^[t] x₀ : E))
      Filter.atTop
      (𝓝 (⨆ t : ℕ, directionalKDE L h X c ((dmsStep L' h X)^[t] x₀ : E))) := by
  have hf_cont := continuous_directionalKDE_sphere
    (fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt) h X c
  have hcomp_sph : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  obtain ⟨M, hM⟩ := (isCompact_univ.image hf_cont).bddAbove
  exact tendsto_atTop_ciSup (monotone_directionalKDE_iterate_dmsStep hh hc X hconv hderiv x₀)
    ⟨M, by rintro _ ⟨t, rfl⟩; exact hM ⟨_, Set.mem_univ _, rfl⟩⟩

/-! ### Section 3: Zangwill cluster-point convergence and isolated-mode trapping -/

private lemma isClosed_setOf_isSphereStationaryPoint_directionalKDE
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}
    {L L' : ℝ → ℝ} {h c : ℝ} (hh : h ≠ 0) (X : Fin n → Metric.sphere (0 : E) 1)
    (hderiv : ∀ r ≥ 0, HasDerivAt L (L' r) r) (hL' : ContinuousOn L' (Set.Ici 0)) :
    IsClosed
      {z : Metric.sphere (0 : E) 1 | IsSphereStationaryPoint (directionalKDE L h X c) z} := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hset :
      {z : Metric.sphere (0 : E) 1 | IsSphereStationaryPoint (directionalKDE L h X c) z} =
        {z : Metric.sphere (0 : E) 1 |
          sphereTanProj (z : E) (directionalKDEGrad L' h X c (z : E)) = 0} := by
    ext z
    change IsSphereStationaryPoint (directionalKDE L h X c) z ↔
      sphereTanProj (z : E) (directionalKDEGrad L' h X c (z : E)) = 0
    have hgrad := hasGradientAt_directionalKDE hh X c fun i ↦ hderiv _ (div_nonneg
      (sub_nonneg.mpr (real_inner_le_one_of_norm_eq_one
        (norm_eq_of_mem_sphere z) (norm_eq_of_mem_sphere (X i)))) hh2.le)
    rw [isSphereStationaryPoint_def, hgrad.gradient]
    exact and_iff_right hgrad.differentiableAt
  have hgrad_cont :
      Continuous (fun z : Metric.sphere (0 : E) 1 ↦ directionalKDEGrad L' h X c (z : E)) := by
    have heq : (fun z : Metric.sphere (0 : E) 1 ↦ directionalKDEGrad L' h X c (z : E)) =
        fun z : Metric.sphere (0 : E) 1 ↦
          (c / ((n : ℝ) * h ^ 2)) • dmsRawVec L' h X (z : E) :=
      funext fun z ↦ directionalKDEGrad_eq_smul_dmsRawVec L' h X c (z : E)
    rw [heq]; exact continuous_const.smul (continuous_dmsRawVec_sphere hL' h X)
  rw [hset]
  refine isClosed_singleton.preimage ?_
  simp only [sphereTanProj_apply]
  exact hgrad_cont.sub ((hgrad_cont.inner continuous_subtype_val).smul continuous_subtype_val)

/-- **Zangwill global cluster-point convergence** on `Metric.sphere (0 : E) 1`. -/
theorem mapClusterPt_isSphereStationaryPoint_iterate_dmsStep
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    {L L' : ℝ → ℝ} {h c : ℝ} (hh : h ≠ 0) (hc : 0 < c)
    (X : Fin n → Metric.sphere (0 : E) 1) (hconv : ConvexOn ℝ (Set.Ici 0) L)
    (hderiv : ∀ r ≥ 0, HasDerivAt L (L' r) r) (hL' : ContinuousOn L' (Set.Ici 0))
    (x₀ : Metric.sphere (0 : E) 1) {z : Metric.sphere (0 : E) 1}
    (hz : MapClusterPt z Filter.atTop (fun t ↦ (dmsStep L' h X)^[t] x₀)) :
    IsSphereStationaryPoint (directionalKDE L h X c) z := by
  classical
  let Ω : Set (Metric.sphere (0 : E) 1) :=
    {y : Metric.sphere (0 : E) 1 | IsSphereStationaryPoint (directionalKDE L h X c) y}
  let A : Metric.sphere (0 : E) 1 → Set (Metric.sphere (0 : E) 1) :=
    fun y ↦ if y ∈ Ω then Set.univ else {dmsStep L' h X y}
  have hΩ_closed : IsClosed Ω :=
    isClosed_setOf_isSphereStationaryPoint_directionalKDE hh X hderiv hL'
  have hA_closed :
      IsClosed {p : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 |
        p.1 ∈ (Set.univ : Set (Metric.sphere (0 : E) 1)) ∧
        p.2 ∈ (Set.univ : Set (Metric.sphere (0 : E) 1)) ∧ p.2 ∈ A p.1} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨a, b⟩ hab
    have ha_not_Ω : a ∉ Ω := fun haΩ ↦ hab ⟨Set.mem_univ a, Set.mem_univ b, by simp [A, haΩ]⟩
    have hb_ne : b ≠ dmsStep L' h X a := fun hbeq ↦
      hab ⟨Set.mem_univ a, Set.mem_univ b, by simp [A, ha_not_Ω, hbeq]⟩
    have ha_not_stat : ¬ IsSphereStationaryPoint (directionalKDE L h X c) a := ha_not_Ω
    have hg_ne : dmsRawVec L' h X (a : E) ≠ 0 :=
      (directionalKDE_lt_dmsStep_of_not_isSphereStationaryPoint hh hc X hconv hderiv ha_not_stat).1
    obtain ⟨V, W, hV_open, hW_open, haV, hbW, hVW⟩ := t2_separation hb_ne.symm
    obtain ⟨U₀, hU₀_sub, hU₀_open, haU₀⟩ := _root_.mem_nhds_iff.mp
      ((continuousAt_dmsStep_of_dmsRawVec_ne_zero hL' h X hg_ne).tendsto (hV_open.mem_nhds haV))
    refine _root_.mem_nhds_iff.mpr ⟨(U₀ ∩ Ωᶜ) ×ˢ W, ?_,
      (hU₀_open.inter hΩ_closed.isOpen_compl).prod hW_open, ⟨⟨haU₀, ha_not_Ω⟩, hbW⟩⟩
    rintro ⟨a', b'⟩ ⟨⟨ha'U₀, ha'Ω⟩, hb'W⟩ hmem
    have ha'Ω' : a' ∉ Ω := ha'Ω
    have hb'_mem := hmem.2.2
    simp only [A, ha'Ω', ↓reduceIte, Set.mem_singleton_iff] at hb'_mem
    exact Set.disjoint_left.mp hVW (hU₀_sub ha'U₀) (hb'_mem ▸ hb'W)
  have hf_cont : ContinuousOn
      (fun y : Metric.sphere (0 : E) 1 ↦ directionalKDE L h X c (y : E)) Set.univ :=
    (continuous_directionalKDE_sphere
      (fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt) h X c).continuousOn
  have hcomp_sph : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hstrict :
      ∀ a ∈ (Set.univ : Set (Metric.sphere (0 : E) 1)), a ∉ Ω → ∀ b ∈ A a,
        directionalKDE L h X c (a : E) < directionalKDE L h X c (b : E) := by
    intro a _ haΩ b hb
    have haΩ' : a ∉ Ω := haΩ
    simp only [A, haΩ', ↓reduceIte, Set.mem_singleton_iff] at hb
    rw [hb]
    exact (directionalKDE_lt_dmsStep_of_not_isSphereStationaryPoint hh hc X hconv hderiv haΩ).2.2
  have hx_step : ∀ᶠ s in Filter.atTop,
      (dmsStep L' h X)^[s + 1] x₀ ∈ A ((dmsStep L' h X)^[s] x₀) :=
    Filter.Eventually.of_forall fun s ↦ by
      rw [Function.iterate_succ_apply']
      by_cases hs : (dmsStep L' h X)^[s] x₀ ∈ Ω <;> simp [A, hs]
  exact PaperLib.Optimization.SimplexMixture.zangwill_clusterPt_of_isCompact
    (K := Set.univ) (Ω := Ω) isCompact_univ A
    (fun y : Metric.sphere (0 : E) 1 ↦ directionalKDE L h X c (y : E))
    hA_closed hf_cont hstrict (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
    hx_step (monotone_directionalKDE_iterate_dmsStep hh hc.le X hconv hderiv x₀)
    (Set.mem_univ z) hz

/-- **Asymptotic step-size decay** along directional mean shift orbits. -/
theorem tendsto_dist_succ_iterate_dmsStep_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    {L L' : ℝ → ℝ} {h c : ℝ} (hh : h ≠ 0) (hc : 0 < c)
    (X : Fin n → Metric.sphere (0 : E) 1) (hconv : ConvexOn ℝ (Set.Ici 0) L)
    (hderiv : ∀ r ≥ 0, HasDerivAt L (L' r) r) (hL' : ContinuousOn L' (Set.Ici 0))
    (x₀ : Metric.sphere (0 : E) 1) :
    Filter.Tendsto
      (fun t : ℕ ↦ dist ((dmsStep L' h X)^[t + 1] x₀) ((dmsStep L' h X)^[t] x₀))
      Filter.atTop (𝓝 0) := by
  let x : ℕ → Metric.sphere (0 : E) 1 := fun t ↦ (dmsStep L' h X)^[t] x₀
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show (fun t : ℕ ↦ dist (x (t + 1)) (x t)) = fun _ ↦ 0 from funext fun t ↦ by
      dsimp [x]
      rw [dmsStep_eq_self_of_eq_zero L' h X (by simp [dmsRawVec_apply]), dist_self]]
    exact tendsto_const_nhds
  · by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hcomp_sph : CompactSpace (Metric.sphere (0 : E) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
    have hfreq' : ∃ᶠ t in Filter.atTop, ε ≤ dist (x (t + 1)) (x t) :=
      Filter.frequently_atTop.mpr fun N ↦ by
        obtain ⟨t, ht, hdist⟩ := hfreq N
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hdist
        exact ⟨t, ht, hdist⟩
    have := Filter.frequently_iff_neBot.mp hfreq'
    obtain ⟨u, hu_sub⟩ := Filter.exists_ultrafilter_le
      (Filter.atTop ⊓ Filter.principal {t : ℕ | ε ≤ dist (x (t + 1)) (x t)})
    have hu_le : (u : Filter ℕ) ≤ Filter.atTop := hu_sub.trans inf_le_left
    have hu_ev : ∀ᶠ t in u, ε ≤ dist (x (t + 1)) (x t) :=
      hu_sub.trans inf_le_right (Filter.mem_principal_self _)
    obtain ⟨z, _, hz_lim⟩ := isCompact_univ.ultrafilter_le_nhds' (u.map x)
      (Filter.Eventually.of_forall fun y : Metric.sphere (0 : E) 1 ↦ Set.mem_univ y)
    have hf_cont := continuous_directionalKDE_sphere
      (fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt) h X c
    have hf_lim := tendsto_directionalKDE_iterate_dmsStep hh hc.le X hconv hderiv x₀
    have hu_f : Filter.Tendsto (fun t ↦ directionalKDE L h X c (x t : E)) u
        (𝓝 (directionalKDE L h X c (z : E))) := hf_cont.continuousAt.tendsto.comp hz_lim
    by_cases hg : dmsRawVec L' h X (z : E) = 0
    · have hz_min : directionalKDE L h X c (z : E) ≤ directionalKDE L h X c (x 0 : E) := by
        have hge := sub_directionalKDE_ge_inner_dmsRawVec hn hh hc.le X hconv hderiv z (x 0)
        rw [hg, inner_zero_left, mul_zero] at hge; linarith
      have hmono := monotone_directionalKDE_iterate_dmsStep hh hc.le X hconv hderiv x₀
      have hfx₁_le_z := ge_of_tendsto hu_f
        (hu_le ((Filter.eventually_ge_atTop 1).mono fun t ht ↦ hmono ht))
      have hfx₀_eq : directionalKDE L h X c (x 1 : E) = directionalKDE L h X c (x 0 : E) :=
        le_antisymm (by linarith) (hmono zero_le_one)
      have hquad := directionalKDE_le_dmsStep_of_convex hn hh hc.le X hconv hderiv (x 0)
      change (c / (2 * (n : ℝ) * h ^ 2)) * ‖dmsRawVec L' h X (x 0 : E)‖ *
          ‖(x 1 : E) - (x 0 : E)‖ ^ 2 ≤
        directionalKDE L h X c (x 1 : E) - directionalKDE L h X c (x 0 : E) at hquad
      rw [hfx₀_eq, sub_self] at hquad
      have hx₁_eq : dmsStep L' h X x₀ = x₀ := by
        by_contra hx₁_ne
        have hdiff_ne : (x 1 : E) - (x 0 : E) ≠ 0 :=
          sub_ne_zero.mpr (Subtype.coe_injective.ne hx₁_ne)
        have hg₀_ne : dmsRawVec L' h X (x 0 : E) ≠ 0 := fun hg₀ ↦
          hx₁_ne (dmsStep_eq_self_of_eq_zero L' h X hg₀)
        have hpos : 0 < (c / (2 * (n : ℝ) * h ^ 2)) * ‖dmsRawVec L' h X (x 0 : E)‖ *
            ‖(x 1 : E) - (x 0 : E)‖ ^ 2 := by positivity
        linarith
      obtain ⟨t, _⟩ := hu_ev.exists
      have hdist0 : dist (x (t + 1)) (x t) = 0 := by dsimp [x]; rw [hx₁_eq, dist_self]
      linarith
    · have hcont_z := continuousAt_dmsStep_of_dmsRawVec_ne_zero hL' h X hg
      have hu_tend1 : Filter.Tendsto (fun t ↦ x (t + 1)) u (𝓝 (dmsStep L' h X z)) := by
        rw [show (fun t ↦ x (t + 1)) = fun t ↦ dmsStep L' h X (x t) from
          funext fun t ↦ Function.iterate_succ_apply' (dmsStep L' h X) t x₀]
        exact hcont_z.tendsto.comp hz_lim
      have hfz_eq := tendsto_nhds_unique hu_f (hf_lim.mono_left hu_le)
      have hfz1_eq := tendsto_nhds_unique (hf_cont.continuousAt.tendsto.comp hu_tend1)
        ((hf_lim.comp (Filter.tendsto_add_atTop_nat 1)).mono_left hu_le)
      have hquad := directionalKDE_le_dmsStep_of_convex hn hh hc.le X hconv hderiv z
      rw [hfz_eq, hfz1_eq, sub_self] at hquad
      have hstep_z : dmsStep L' h X z = z := by
        by_contra hne
        have hdiff_ne : (dmsStep L' h X z : E) - (z : E) ≠ 0 :=
          sub_ne_zero.mpr (Subtype.coe_injective.ne hne)
        have hpos : 0 < (c / (2 * (n : ℝ) * h ^ 2)) * ‖dmsRawVec L' h X (z : E)‖ *
            ‖(dmsStep L' h X z : E) - (z : E)‖ ^ 2 := by positivity
        linarith
      have hdist_tend : Filter.Tendsto (fun t ↦ dist (x (t + 1)) (x t)) u (𝓝 (dist z z)) :=
        (hstep_z ▸ hu_tend1).dist hz_lim
      rw [dist_self] at hdist_tend
      obtain ⟨t, hlt, _⟩ := ((hdist_tend.eventually (Iio_mem_nhds hε)).and hu_ev).exists
      linarith

/-- **Global convergence under finite stationary set**. -/
theorem tendsto_iterate_dmsStep_of_finite_stationary
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    {L L' : ℝ → ℝ} {h c : ℝ} (hh : h ≠ 0) (hc : 0 < c)
    (X : Fin n → Metric.sphere (0 : E) 1) (hconv : ConvexOn ℝ (Set.Ici 0) L)
    (hderiv : ∀ r ≥ 0, HasDerivAt L (L' r) r) (hL' : ContinuousOn L' (Set.Ici 0))
    (hS_fin :
      {z : Metric.sphere (0 : E) 1 | IsSphereStationaryPoint (directionalKDE L h X c) z}.Finite)
    (x₀ : Metric.sphere (0 : E) 1) :
    ∃ xStar : Metric.sphere (0 : E) 1,
      IsSphereStationaryPoint (directionalKDE L h X c) xStar ∧
      Filter.Tendsto (fun t : ℕ ↦ (dmsStep L' h X)^[t] x₀) Filter.atTop (𝓝 xStar) := by
  have hcomp_sph : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  exact
    PaperLib.Optimization.SimplexMixture.tendsto_of_isCompact_dist_tendsto_zero_of_finite_clusterPt
    (K := Set.univ) isCompact_univ hS_fin
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
    (tendsto_dist_succ_iterate_dmsStep_zero hh hc X hconv hderiv hL' x₀)
    (fun z _ hz ↦ mapClusterPt_isSphereStationaryPoint_iterate_dmsStep
      hh hc X hconv hderiv hL' x₀ hz)

/-- **Strictness of isolated local modes**. -/
theorem IsSphereLocalMode.isStrictSphereLocalMode_of_isolated_stationary
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {mStar : Metric.sphere (0 : E) 1}
    (hm : IsSphereLocalMode f mStar)
    (hf : ∀ᶠ y : Metric.sphere (0 : E) 1 in 𝓝 mStar, DifferentiableAt ℝ f (y : E))
    (hiso : ∀ᶠ y : Metric.sphere (0 : E) 1 in 𝓝 mStar,
      IsSphereStationaryPoint f y → y = mStar) :
    IsStrictSphereLocalMode f mStar := by
  obtain ⟨U₀, hU₀, hmax⟩ := hm
  obtain ⟨U, hU_sub, hU_open, hmU⟩ :=
    _root_.mem_nhds_iff.mp (Filter.inter_mem hU₀ (Filter.inter_mem hf hiso))
  refine ⟨U, hU_open.mem_nhds hmU, fun y hy hy_ne ↦ ?_⟩
  refine lt_of_le_of_ne (hmax y (hU_sub hy).1) fun heq ↦ hy_ne ?_
  have hym : IsSphereLocalMode f y :=
    ⟨U, hU_open.mem_nhds hy, fun z hz ↦ (hmax z (hU_sub hz).1).trans_eq heq.symm⟩
  exact (hU_sub hy).2.2 (hym.isSphereStationaryPoint (hU_sub hy).2.1)

/-- **Strictness of local modes when the stationary set is finite**. -/
theorem IsSphereLocalMode.isStrictSphereLocalMode_of_finite_stationary
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {mStar : Metric.sphere (0 : E) 1}
    (hm : IsSphereLocalMode f mStar)
    (hf : ∀ᶠ y : Metric.sphere (0 : E) 1 in 𝓝 mStar, DifferentiableAt ℝ f (y : E))
    (hS_fin : {z : Metric.sphere (0 : E) 1 | IsSphereStationaryPoint f z}.Finite) :
    IsStrictSphereLocalMode f mStar := by
  have hS₀_closed :
      IsClosed ({z : Metric.sphere (0 : E) 1 | IsSphereStationaryPoint f z} \ {mStar}) :=
    (hS_fin.sdiff :
      ({z : Metric.sphere (0 : E) 1 | IsSphereStationaryPoint f z} \ {mStar}).Finite).isClosed
  refine hm.isStrictSphereLocalMode_of_isolated_stationary hf ?_
  filter_upwards [hS₀_closed.isOpen_compl.mem_nhds (fun h ↦ h.2 rfl)] with y hy hstat
  by_contra hne; exact hy ⟨hstat, hne⟩

private lemma sphere_eq_or_neg_of_finrank_lt_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : Module.finrank ℝ E < 2) (mStar y : Metric.sphere (0 : E) 1) :
    y = mStar ∨ y = -mStar := by
  have hm_ne : (mStar : E) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero mStar
  have : Nontrivial E := ⟨⟨(mStar : E), 0, hm_ne⟩⟩
  have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have h1 : Module.finrank ℝ (ℝ ∙ (mStar : E)) = 1 := finrank_span_singleton hm_ne
  have hspan_top : (ℝ ∙ (mStar : E)) = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hspan_top ▸ Submodule.mem_top (x := (y : E)))
  have ha_abs : |a| = 1 := by
    have hnorm : ‖(y : E)‖ = 1 := norm_eq_of_mem_sphere y
    rwa [← ha, norm_smul, norm_eq_of_mem_sphere mStar, mul_one, Real.norm_eq_abs] at hnorm
  rcases abs_eq zero_le_one |>.mp ha_abs with rfl | rfl
  · left; ext; simpa using ha.symm
  · right; ext; simpa using ha.symm

private lemma dmsRawVec_ne_zero_of_isStrictSphereLocalMode
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    {L L' : ℝ → ℝ} {h c : ℝ} (hh : h ≠ 0) (hc : 0 < c)
    (X : Fin n → Metric.sphere (0 : E) 1) (hconv : ConvexOn ℝ (Set.Ici 0) L)
    (hderiv : ∀ r ≥ 0, HasDerivAt L (L' r) r)
    (hd : 2 ≤ Module.finrank ℝ E) {mStar : Metric.sphere (0 : E) 1}
    (hm : IsStrictSphereLocalMode (directionalKDE L h X c) mStar) :
    dmsRawVec L' h X (mStar : E) ≠ 0 := by
  have hm_ne : (mStar : E) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero mStar
  have hdim_sum := (ℝ ∙ (mStar : E)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hm_ne] at hdim_sum
  have horth_pos : 0 < Module.finrank ℝ (ℝ ∙ (mStar : E))ᗮ := by omega
  have : Nontrivial (ℝ ∙ (mStar : E))ᗮ := Module.nontrivial_of_finrank_pos horth_pos
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : (ℝ ∙ (mStar : E))ᗮ)
  have hv_pos : 0 < ‖(v : E)‖ := norm_pos_iff.mpr (Subtype.coe_injective.ne hv_ne)
  let u : E := ‖(v : E)‖⁻¹ • (v : E)
  have hu_norm : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
  have hmu : ⟪(mStar : E), u⟫ = 0 := by
    rw [real_inner_smul_right, v.2 (mStar : E) (Submodule.mem_span_singleton_self (mStar : E)),
      mul_zero]
  intro hg0
  obtain ⟨U₀, hU₀, hlt⟩ := hm
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU₀
  let θ : ℝ := min (r₀ / 2) 1
  have hθ_pos : 0 < θ := lt_min (half_pos hr₀) zero_lt_one
  let y : Metric.sphere (0 : E) 1 := ⟨Real.cos θ • (mStar : E) + Real.sin θ • u, by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real,
      norm_smul, norm_smul, norm_eq_of_mem_sphere mStar, hu_norm, mul_one, mul_one,
      real_inner_smul_left, real_inner_smul_right, hmu]
    simp only [Real.norm_eq_abs, sq_abs, mul_zero, add_zero, one_pow]
    exact Real.cos_sq_add_sin_sq θ⟩
  have hy_ne : y ≠ mStar := fun hyeq ↦ by
    have hinner : ⟪(y : E), u⟫ = ⟪(mStar : E), u⟫ := congrArg (⟪·, u⟫) (congrArg Subtype.val hyeq)
    simp only [y, inner_add_left, inner_smul_left, RCLike.conj_to_real, hmu, mul_zero, zero_add,
      real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one] at hinner
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos
      (by linarith [min_le_right (r₀ / 2) 1, Real.two_le_pi])
    linarith
  have hy_dist : dist y mStar < r₀ := by
    rw [Subtype.dist_eq, dist_eq_norm]
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], by linarith [min_le_right (r₀ / 2) 1, Real.two_le_pi]⟩
    have hsin_sq : 1 - Real.cos θ ≤ θ ^ 2 := by
      have h1 : 1 - Real.cos θ ≤ (1 - Real.cos θ) * (1 + Real.cos θ) :=
        le_mul_of_one_le_right (sub_nonneg.mpr (Real.cos_le_one θ)) (by linarith)
      have h2 : (1 - Real.cos θ) * (1 + Real.cos θ) = Real.sin θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      have hsin_abs : |Real.sin θ| ≤ θ := by
        simpa only [abs_of_pos hθ_pos] using (Real.abs_sin_le_abs (x := θ))
      have h3 : Real.sin θ ^ 2 ≤ θ ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hθ_pos]; exact hsin_abs)
      linarith
    have hnorm_sq : ‖(y : E) - (mStar : E)‖ ^ 2 ≤ 2 * θ ^ 2 := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere y, norm_eq_of_mem_sphere mStar]
      have hum : ⟪u, (mStar : E)⟫ = 0 := real_inner_comm u (mStar : E) ▸ hmu
      have him : ⟪(y : E), (mStar : E)⟫ = Real.cos θ := by
        rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere mStar,
          one_pow, mul_one, hum, mul_zero, add_zero]
      linarith
    have hθ_lt : 2 * θ ^ 2 < r₀ ^ 2 := by have h1 : θ ≤ r₀ / 2 := min_le_left _ _; nlinarith
    exact abs_lt_of_sq_lt_sq' (by linarith) hr₀.le |>.2
  have hlt_y := hlt y (hr₀_sub hy_dist) hy_ne
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [directionalKDE_apply] at hlt_y
  · have hge := sub_directionalKDE_ge_inner_dmsRawVec hn hh hc.le X hconv hderiv mStar y
    rw [hg0, inner_zero_left, mul_zero] at hge; linarith

/-- **Lyapunov trapping at a strict local mode**. -/
theorem tendsto_iterate_dmsStep_of_isStrictSphereLocalMode_clusterPt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    {L L' : ℝ → ℝ} {h c : ℝ} (hh : h ≠ 0) (hc : 0 < c)
    (X : Fin n → Metric.sphere (0 : E) 1) (hconv : ConvexOn ℝ (Set.Ici 0) L)
    (hderiv : ∀ r ≥ 0, HasDerivAt L (L' r) r) (hL' : ContinuousOn L' (Set.Ici 0))
    {mStar : Metric.sphere (0 : E) 1}
    (hm : IsStrictSphereLocalMode (directionalKDE L h X c) mStar)
    (x₀ : Metric.sphere (0 : E) 1)
    (hcluster : MapClusterPt mStar Filter.atTop (fun t ↦ (dmsStep L' h X)^[t] x₀)) :
    Filter.Tendsto (fun t : ℕ ↦ (dmsStep L' h X)^[t] x₀) Filter.atTop (𝓝 mStar) := by
  let x : ℕ → Metric.sphere (0 : E) 1 := fun t ↦ (dmsStep L' h X)^[t] x₀
  have hmono := monotone_directionalKDE_iterate_dmsStep hh hc.le X hconv hderiv x₀
  have hf_cont := continuous_directionalKDE_sphere
    (fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt) h X c
  rcases lt_or_ge (Module.finrank ℝ E) 2 with hd1 | hd2
  · have hopen_sing : IsOpen ({mStar} : Set (Metric.sphere (0 : E) 1)) := by
      have heq : ({mStar} : Set (Metric.sphere (0 : E) 1)) = {-mStar}ᶜ := by
        ext y; simp only [Set.mem_singleton_iff, Set.mem_compl_iff]
        refine ⟨fun h ↦ h ▸ ne_neg_of_mem_unit_sphere ℝ mStar, fun hne ↦ ?_⟩
        rcases sphere_eq_or_neg_of_finrank_lt_two hd1 mStar y with rfl | rfl
        · rfl
        · exact False.elim (hne rfl)
      rw [heq]; exact isOpen_compl_singleton
    have hfreq : ∃ᶠ t in Filter.atTop, x t = mStar := by
      simpa only [Set.mem_singleton_iff] using hcluster.frequently (hopen_sing.mem_nhds rfl)
    obtain ⟨t₀, ht₀⟩ := hfreq.exists
    have hstep_m : dmsStep L' h X mStar = mStar := by
      rcases sphere_eq_or_neg_of_finrank_lt_two hd1 mStar (dmsStep L' h X mStar) with heq | hneg
      · exact heq
      · exfalso
        have hne_neg : -mStar ≠ mStar := (ne_neg_of_mem_unit_sphere ℝ mStar).symm
        have hg_ne : dmsRawVec L' h X (mStar : E) ≠ 0 := fun hg0 ↦
          hne_neg (by rw [← hneg, dmsStep_eq_self_of_eq_zero L' h X hg0])
        have hn : 0 < n := by
          by_contra! hn0; obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn0
          exact hg_ne (by simp [dmsRawVec_apply])
        have hquad := directionalKDE_le_dmsStep_of_convex hn hh hc.le X hconv hderiv mStar
        rw [hneg] at hquad
        have hdiff_ne : ((-mStar : Metric.sphere (0 : E) 1) : E) - (mStar : E) ≠ 0 :=
          sub_ne_zero.mpr (Subtype.coe_injective.ne hne_neg)
        have hpos :
            0 < (c / (2 * (n : ℝ) * h ^ 2)) * ‖dmsRawVec L' h X (mStar : E)‖ *
              ‖((-mStar : Metric.sphere (0 : E) 1) : E) - (mStar : E)‖ ^ 2 := by positivity
        obtain ⟨t₁, ht₁, hxt₁⟩ :=
          (hfreq.and_eventually (Filter.eventually_ge_atTop (t₀ + 1))).exists
        have hx_succ : x (t₀ + 1) = -mStar := by
          dsimp only [x]; rw [Function.iterate_succ_apply']
          change dmsStep L' h X (x t₀) = -mStar; rw [ht₀, hneg]
        have hle_t₁ : directionalKDE L h X c (x (t₀ + 1) : E) ≤
            directionalKDE L h X c (x t₁ : E) := hmono hxt₁
        rw [hx_succ, ht₁] at hle_t₁; linarith
    rw [Metric.tendsto_atTop]
    refine fun ε hε ↦ ⟨t₀, fun t ht ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hfix : (dmsStep L' h X)^[t₀ + k] x₀ = mStar := by
      rw [add_comm, Function.iterate_add_apply]
      change (dmsStep L' h X)^[k] (x t₀) = mStar; rw [ht₀]
      exact Function.iterate_fixed hstep_m k
    change dist ((dmsStep L' h X)^[t₀ + k] x₀) mStar < ε
    rw [hfix, dist_self]; exact hε
  · have hg_ne := dmsRawVec_ne_zero_of_isStrictSphereLocalMode hh hc X hconv hderiv hd2 hm
    have hcont_m := continuousAt_dmsStep_of_dmsRawVec_ne_zero hL' h X hg_ne
    have hstep_m : dmsStep L' h X mStar = mStar := by
      obtain ⟨u_filt, hu_le, hu_lim⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
      have hu_tend1 : Filter.Tendsto (fun t ↦ x (t + 1)) u_filt (𝓝 (dmsStep L' h X mStar)) := by
        have hstep_eq : (fun t ↦ x (t + 1)) = fun t ↦ dmsStep L' h X (x t) :=
          funext fun t ↦ Function.iterate_succ_apply' (dmsStep L' h X) t x₀
        rw [hstep_eq]; exact hcont_m.tendsto.comp hu_lim
      have hf_lim := tendsto_directionalKDE_iterate_dmsStep hh hc.le X hconv hderiv x₀
      have hfm_eq := tendsto_nhds_unique (hf_cont.continuousAt.tendsto.comp hu_lim)
        (hf_lim.mono_left hu_le)
      have hfm1_eq := tendsto_nhds_unique (hf_cont.continuousAt.tendsto.comp hu_tend1)
        ((hf_lim.comp (Filter.tendsto_add_atTop_nat 1)).mono_left hu_le)
      have hn : 0 < n := by
        by_contra! hn0; obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn0
        exact hg_ne (by simp [dmsRawVec_apply])
      have hquad := directionalKDE_le_dmsStep_of_convex hn hh hc.le X hconv hderiv mStar
      rw [hfm_eq, hfm1_eq, sub_self] at hquad
      by_contra hne
      have hdiff_ne : (dmsStep L' h X mStar : E) - (mStar : E) ≠ 0 :=
        sub_ne_zero.mpr (Subtype.coe_injective.ne hne)
      have hpos :
          0 < (c / (2 * (n : ℝ) * h ^ 2)) * ‖dmsRawVec L' h X (mStar : E)‖ *
            ‖(dmsStep L' h X mStar : E) - (mStar : E)‖ ^ 2 := by positivity
      linarith
    obtain ⟨U₀, hU₀, hlt_strict⟩ := hm
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hU₀
    let r : ℝ := r₁ / 2
    have hr : 0 < r := half_pos hr₁
    have hclosed_strict : ∀ y ∈ closedBall mStar r, y ≠ mStar →
        directionalKDE L h X c (y : E) < directionalKDE L h X c (mStar : E) := fun y hy hne ↦
      hlt_strict y (hr₁_sub ((closedBall_subset_ball (half_lt_self hr₁)) hy)) hne
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨η₀, hη₀, hη₀_sub⟩ := Metric.mem_nhds_iff.mp
      (hcont_m.tendsto (by rw [hstep_m]; exact closedBall_mem_nhds mStar hr))
    let η : ℝ := min η₀ (min ε r)
    have hη_pos : 0 < η := lt_min hη₀ (lt_min hε hr)
    have hη_step : ∀ y ∈ ball mStar η, dmsStep L' h X y ∈ closedBall mStar r := fun y hy ↦
      hη₀_sub (ball_subset_ball (min_le_left _ _) hy)
    let A : Set (Metric.sphere (0 : E) 1) := closedBall mStar r \ ball mStar η
    have hcomp_sph : CompactSpace (Metric.sphere (0 : E) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
    have hM_exists : ∃ M : ℝ, M < directionalKDE L h X c (mStar : E) ∧
        ∀ y ∈ A, directionalKDE L h X c (y : E) ≤ M := by
      rcases A.eq_empty_or_nonempty with hA_empty | hA_ne
      · exact ⟨directionalKDE L h X c (mStar : E) - 1, by linarith,
          fun y hy ↦ False.elim (by rw [hA_empty] at hy; exact hy)⟩
      · obtain ⟨y₀, hy₀A, hy₀_max⟩ :=
          ((isCompact_closedBall mStar r).diff isOpen_ball).exists_isMaxOn
            hA_ne hf_cont.continuousOn
        exact ⟨directionalKDE L h X c (y₀ : E),
          hclosed_strict y₀ hy₀A.1 (by rintro rfl; exact hy₀A.2 (mem_ball_self hη_pos)), hy₀_max⟩
    obtain ⟨M, hM_lt, hM_max⟩ := hM_exists
    obtain ⟨t₀, ht₀_ball, ht₀_val⟩ := (hcluster.frequently
      ((isOpen_ball.inter (isOpen_lt continuous_const hf_cont)).mem_nhds
        ⟨mem_ball_self hη_pos, hM_lt⟩)).exists
    have hstay : ∀ k : ℕ, x (t₀ + k) ∈ ball mStar η := fun k ↦ by
      induction k with
      | zero => simpa using ht₀_ball
      | succ k ih =>
          have hx_succ_closed : x (t₀ + k + 1) ∈ closedBall mStar r := by
            dsimp only [x]; rw [Function.iterate_succ_apply']; exact hη_step _ ih
          have hval_gt : M < directionalKDE L h X c (x (t₀ + k + 1) : E) :=
            lt_of_lt_of_le ht₀_val (hmono (by omega : t₀ ≤ t₀ + k + 1))
          by_contra hnot_ball; have := hM_max _ ⟨hx_succ_closed, hnot_ball⟩; linarith
    refine ⟨t₀, fun t ht ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact (mem_ball.mp (hstay k)).trans_le ((min_le_right _ _).trans (min_le_left _ _))

/-- **Lyapunov trapping at an isolated local mode**. -/
theorem tendsto_iterate_dmsStep_of_isSphereLocalMode_isolated_clusterPt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    {L L' : ℝ → ℝ} {h c : ℝ} (hh : h ≠ 0) (hc : 0 < c)
    (X : Fin n → Metric.sphere (0 : E) 1) (hconv : ConvexOn ℝ (Set.Ici 0) L)
    (hderiv : ∀ r ≥ 0, HasDerivAt L (L' r) r) (hL' : ContinuousOn L' (Set.Ici 0))
    {mStar : Metric.sphere (0 : E) 1}
    (hm : IsSphereLocalMode (directionalKDE L h X c) mStar)
    (hiso : ∀ᶠ y : Metric.sphere (0 : E) 1 in 𝓝 mStar,
      IsSphereStationaryPoint (directionalKDE L h X c) y → y = mStar)
    (x₀ : Metric.sphere (0 : E) 1)
    (hcluster : MapClusterPt mStar Filter.atTop (fun t ↦ (dmsStep L' h X)^[t] x₀)) :
    Filter.Tendsto (fun t : ℕ ↦ (dmsStep L' h X)^[t] x₀) Filter.atTop (𝓝 mStar) := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hdiff : ∀ y : Metric.sphere (0 : E) 1,
      DifferentiableAt ℝ (directionalKDE L h X c) (y : E) := fun y ↦
    (hasGradientAt_directionalKDE hh X c fun i ↦ hderiv _ (div_nonneg
      (sub_nonneg.mpr (real_inner_le_one_of_norm_eq_one
        (norm_eq_of_mem_sphere y) (norm_eq_of_mem_sphere (X i)))) hh2.le)).differentiableAt
  exact tendsto_iterate_dmsStep_of_isStrictSphereLocalMode_clusterPt hh hc X hconv hderiv hL'
    (hm.isStrictSphereLocalMode_of_isolated_stationary (Filter.Eventually.of_forall hdiff) hiso)
    x₀ hcluster

/-! ### Section 4: Jacobian formula, tangential symmetry, and linear convergence rate -/

/-- Radial normalization `‖G x‖⁻¹ • G x` of a vector field `G : E → E`. -/
@[expose] def normalizeField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (x : E) : E := ‖G x‖⁻¹ • G x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.normalizeField`. -/
theorem normalizeField_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (x : E) : normalizeField G x = ‖G x‖⁻¹ • G x := rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.normalizeField`. -/
@[grind =]
theorem normalizeField_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (x : E) : normalizeField G x = ‖G x‖⁻¹ • G x := rfl

/-- Jacobian operator `v ↦ ‖G x‖⁻¹ • DG v - (⟪G x, DG v⟫ / ‖G x‖ ^ 3) • G x` of
`normalizeField G`. -/
@[expose] def normalizeFieldJacobian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E → E) (DG : E →L[ℝ] E) (x : E) : E →L[ℝ] E :=
  ‖G x‖⁻¹ • DG - ((‖G x‖ ^ 3)⁻¹ • ((innerSL ℝ (G x)).comp DG)).smulRight (G x)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.normalizeFieldJacobian`. -/
theorem normalizeFieldJacobian_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E → E) (DG : E →L[ℝ] E) (x : E) :
    normalizeFieldJacobian G DG x =
      ‖G x‖⁻¹ • DG - ((‖G x‖ ^ 3)⁻¹ • ((innerSL ℝ (G x)).comp DG)).smulRight (G x) := rfl

/-- Application of `PaperLib.ProbabilityTheory.normalizeFieldJacobian` to a tangent vector
`v : E`. -/
@[simp, grind =]
theorem normalizeFieldJacobian_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E → E) (DG : E →L[ℝ] E) (x v : E) :
    normalizeFieldJacobian G DG x v =
      ‖G x‖⁻¹ • DG v - (⟪G x, DG v⟫ / ‖G x‖ ^ 3) • G x := by
  simp [normalizeFieldJacobian, div_eq_inv_mul]

/-- Fréchet derivative of `normalizeField G` at `x` when `HasFDerivAt G DG x` and `G x ≠ 0`. -/
theorem hasFDerivAt_normalizeField
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : E → E} {DG : E →L[ℝ] E} {x : E}
    (hG : HasFDerivAt G DG x) (hx : G x ≠ 0) :
    HasFDerivAt (normalizeField G) (normalizeFieldJacobian G DG x) x := by
  have hnorm_pos : 0 < ‖G x‖ := norm_pos_iff.mpr hx
  have hrpow := HasDerivAt.rpow_const (p := (-1 / 2 : ℝ))
    (hasDerivAt_id' (‖G x‖ ^ 2)) (Or.inl (sq_pos_of_pos hnorm_pos).ne')
  have hinv_norm : HasFDerivAt (fun y : E ↦ ‖G y‖⁻¹)
      ((-(‖G x‖ ^ 3)⁻¹) • ((innerSL ℝ (G x)).comp DG)) x := by
    have hcomp := hrpow.comp_hasFDerivAt x hG.norm_sq
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · dsimp [Function.comp]
      rw [← Real.rpow_two ‖G y‖, ← Real.rpow_mul (norm_nonneg (G y)),
        show (2 : ℝ) * (-1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
    · ext w
      have hpow3 : (‖G x‖ ^ 2) ^ ((-1 / 2 : ℝ) - 1) = (‖G x‖ ^ 3)⁻¹ := by
        rw [← Real.rpow_two ‖G x‖, ← Real.rpow_mul hnorm_pos.le,
          show (2 : ℝ) * ((-1 / 2 : ℝ) - 1) = -3 by ring,
          Real.rpow_neg hnorm_pos.le, Real.rpow_ofNat]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, coe_innerSL_apply, smul_eq_mul]
      rw [hpow3]; ring
  refine (hinv_norm.smul hG).congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, coe_innerSL_apply, normalizeFieldJacobian_apply,
    div_eq_inv_mul]
  rw [neg_mul, neg_smul, sub_eq_add_neg]

/-- Fréchet derivative of `normalizeField (directionalKDEGrad L' h X c)` at `x`. -/
theorem hasFDerivAt_normalizeField_directionalKDEGrad
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {L' L'' : ℝ → ℝ} {h : ℝ} (hh : h ≠ 0) (X : Fin n → Metric.sphere (0 : E) 1)
    (c : ℝ) {x : E}
    (hL'' : ∀ i : Fin n,
      HasDerivAt L' (L'' ((1 - ⟪x, (X i : E)⟫) / h ^ 2)) ((1 - ⟪x, (X i : E)⟫) / h ^ 2))
    (hx : directionalKDEGrad L' h X c x ≠ 0) :
    HasFDerivAt (normalizeField (directionalKDEGrad L' h X c))
      (normalizeFieldJacobian (directionalKDEGrad L' h X c) (directionalKDEHessian L'' h X c x) x)
      x := hasFDerivAt_normalizeField (hasFDerivAt_directionalKDEGrad hh X c hL'') hx

private lemma normalizeFieldJacobian_at_fixedPoint_of_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E → E) (DG : E →L[ℝ] E) {m : Metric.sphere (0 : E) 1}
    (hfix : normalizeField G (m : E) = (m : E)) (v : E) :
    normalizeFieldJacobian G DG (m : E) v =
      ‖G (m : E)‖⁻¹ • sphereTanProj (m : E) (DG v) := by
  have hG_ne : G (m : E) ≠ 0 := fun h0 ↦ by
    have hm0 : (0 : E) = (m : E) := by simpa [normalizeField_apply, h0] using hfix
    have hnorm : ‖(m : E)‖ = 1 := norm_eq_of_mem_sphere m
    rw [← hm0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hnorm_pos : 0 < ‖G (m : E)‖ := norm_pos_iff.mpr hG_ne
  have hG_eq : G (m : E) = ‖G (m : E)‖ • (m : E) := by
    calc
      G (m : E) = ‖G (m : E)‖ • (‖G (m : E)‖⁻¹ • G (m : E)) := by
        rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      _ = ‖G (m : E)‖ • (m : E) := by rw [← normalizeField_apply, hfix]
  rw [normalizeFieldJacobian_apply, sphereTanProj_apply, smul_sub]
  congr 1
  conv_lhs => rw [hG_eq]
  rw [inner_smul_left, RCLike.conj_to_real, norm_smul, norm_eq_of_mem_sphere m, mul_one,
    Real.norm_of_nonneg hnorm_pos.le, smul_smul, smul_smul, real_inner_comm (m : E) (DG v)]
  refine congrArg (fun r : ℝ ↦ r • (m : E)) ?_
  field_simp [hnorm_pos.ne']

/-- Tangential projection formula for `normalizeFieldJacobian` at a fixed point. -/
theorem normalizeFieldJacobian_at_fixedPoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L' : ℝ → ℝ) (h : ℝ) (X : Fin n → Metric.sphere (0 : E) 1) (c : ℝ)
    (DG : E →L[ℝ] E) {m : Metric.sphere (0 : E) 1}
    (_hG : directionalKDEGrad L' h X c (m : E) ≠ 0)
    (hfix : normalizeField (directionalKDEGrad L' h X c) (m : E) = (m : E)) (v : E) :
    normalizeFieldJacobian (directionalKDEGrad L' h X c) DG (m : E) v =
      ‖directionalKDEGrad L' h X c (m : E)‖⁻¹ • sphereTanProj (m : E) (DG v) :=
  normalizeFieldJacobian_at_fixedPoint_of_eq (directionalKDEGrad L' h X c) DG hfix v

/-- Left radial annihilation at a fixed point of `normalizeField G`. -/
theorem inner_self_normalizeFieldJacobian_at_fixedPoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E → E) (DG : E →L[ℝ] E) {m : Metric.sphere (0 : E) 1}
    (hfix : normalizeField G (m : E) = (m : E)) (v : E) :
    ⟪(m : E), normalizeFieldJacobian G DG (m : E) v⟫ = 0 := by
  rw [normalizeFieldJacobian_at_fixedPoint_of_eq G DG hfix v, inner_smul_right,
    inner_self_sphereTanProj, mul_zero]

/-- **Tangential symmetry** of `normalizeFieldJacobian G DG (m : E)` on `T_m S^q = (ℝ m)ᗮ`. -/
theorem inner_normalizeFieldJacobian_tangential_symm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E → E) {DG : E →L[ℝ] E} (hDG : DG.IsSymmetric)
    {m : Metric.sphere (0 : E) 1} (hfix : normalizeField G (m : E) = (m : E))
    {u v : E} (hu : ⟪(m : E), u⟫ = 0) (hv : ⟪(m : E), v⟫ = 0) :
    ⟪normalizeFieldJacobian G DG (m : E) u, v⟫ =
      ⟪u, normalizeFieldJacobian G DG (m : E) v⟫ := by
  rw [normalizeFieldJacobian_at_fixedPoint_of_eq G DG hfix u,
    normalizeFieldJacobian_at_fixedPoint_of_eq G DG hfix v,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  congr 1
  simp only [sphereTanProj_apply, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  have hvm : ⟪u, (m : E)⟫ = 0 := by rw [real_inner_comm]; exact hu
  rw [hv, hvm, mul_zero, mul_zero, sub_zero, sub_zero]
  exact hDG u v

/-- **Ambient self-adjointness characterization** at a fixed point of `normalizeField G`. -/
theorem isSelfAdjoint_normalizeFieldJacobian_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (G : E → E) {DG : E →L[ℝ] E} (hDG : DG.IsSymmetric)
    {m : Metric.sphere (0 : E) 1} (hfix : normalizeField G (m : E) = (m : E)) :
    IsSelfAdjoint (normalizeFieldJacobian G DG (m : E)) ↔ ∃ μ : ℝ, DG (m : E) = μ • (m : E) := by
  have hG_ne : G (m : E) ≠ 0 := fun h0 ↦ by
    have hm0 : (0 : E) = (m : E) := by simpa [normalizeField_apply, h0] using hfix
    have hnorm : ‖(m : E)‖ = 1 := norm_eq_of_mem_sphere m
    rw [← hm0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hα_pos : 0 < ‖G (m : E)‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hG_ne)
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  have hdiff : ∀ u v : E,
      ⟪(normalizeFieldJacobian G DG (m : E) : E →ₗ[ℝ] E) u, v⟫ -
          ⟪u, (normalizeFieldJacobian G DG (m : E) : E →ₗ[ℝ] E) v⟫ =
        ‖G (m : E)‖⁻¹ *
          (⟪DG (m : E), v⟫ * ⟪(m : E), u⟫ - ⟪DG (m : E), u⟫ * ⟪(m : E), v⟫) := fun u v ↦ by
    change ⟪normalizeFieldJacobian G DG (m : E) u, v⟫ -
        ⟪u, normalizeFieldJacobian G DG (m : E) v⟫ = _
    rw [normalizeFieldJacobian_at_fixedPoint_of_eq G DG hfix u,
      normalizeFieldJacobian_at_fixedPoint_of_eq G DG hfix v]
    simp only [sphereTanProj_apply, inner_smul_left, inner_smul_right, inner_sub_left,
      inner_sub_right, RCLike.conj_to_real]
    have huv : ⟪DG u, v⟫ = ⟪u, DG v⟫ := hDG u v
    have hum : ⟪DG u, (m : E)⟫ = ⟪DG (m : E), u⟫ := by simpa [real_inner_comm] using hDG u (m : E)
    have hvm : ⟪DG v, (m : E)⟫ = ⟪DG (m : E), v⟫ := by simpa [real_inner_comm] using hDG v (m : E)
    rw [huv, hum, hvm, real_inner_comm u (m : E)]; ring
  constructor
  · intro hsymm
    refine ⟨⟪DG (m : E), (m : E)⟫, ext_inner_right ℝ fun v ↦ ?_⟩
    have h0 := sub_eq_zero.mpr (hsymm (m : E) v)
    rw [hdiff (m : E) v, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere m, one_pow, mul_one,
      mul_eq_zero] at h0
    rcases h0 with hα0 | hsub0
    · exact False.elim (hα_pos.ne' hα0)
    · rw [inner_smul_left, RCLike.conj_to_real]; linarith
  · rintro ⟨μ, hμ⟩ u v; rw [← sub_eq_zero, hdiff u v, hμ]
    simp only [inner_smul_left, RCLike.conj_to_real]; ring

/-- Symmetry of `directionalKDEHessian L'' h X c x` as a linear map on `E`. -/
theorem isSymmetric_directionalKDEHessian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L'' : ℝ → ℝ) (h : ℝ) (X : Fin n → Metric.sphere (0 : E) 1) (c : ℝ) (x : E) :
    (directionalKDEHessian L'' h X c x).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, directionalKDEHessian_apply, inner_smul_left,
    inner_smul_right, sum_inner, inner_sum, RCLike.conj_to_real]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [real_inner_comm u (X i : E)]; ring

/-- Quadratic Taylor remainder bound `Ftilde y - Ftilde x₀ - DF (y - x₀) = O(‖y - x₀‖ ^ 2)`. -/
theorem isBigO_taylor_sub_sq_of_contDiffAt_two
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ftilde : E → F} {DF : E →L[ℝ] F} {x₀ : E}
    (hC2 : ContDiffAt ℝ 2 Ftilde x₀) (hFD : HasFDerivAt Ftilde DF x₀) :
    (fun y : E ↦ Ftilde y - Ftilde x₀ - DF (y - x₀)) =O[𝓝 x₀] (fun y : E ↦ ‖y - x₀‖ ^ 2) := by
  have hbigO_df : (fun y : E ↦ fderiv ℝ Ftilde y - DF) =O[𝓝 x₀] (fun y : E ↦ y - x₀) := by
    simpa only [hFD.fderiv] using
      (hC2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
        one_ne_zero |>.isBigO_sub
  rw [Asymptotics.isBigO_iff] at hbigO_df ⊢
  obtain ⟨C₀, hC₀_ev⟩ := hbigO_df
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (((hC2.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)).and hC₀_ev)
  refine ⟨max C₀ 0, eventually_nhds_iff_ball.mpr ⟨r, hr, fun y hy ↦ ?_⟩⟩
  have hseg_sub : segment ℝ x₀ y ⊆ ball x₀ r :=
    (convex_ball x₀ r).segment_subset (mem_ball_self hr) hy
  have hbound : ∀ z ∈ segment ℝ x₀ y, ‖fderiv ℝ Ftilde z - DF‖ ≤ max C₀ 0 * ‖y - x₀‖ ^ 1 :=
    fun z hz ↦ by
      rw [pow_one]
      exact ((hr_sub (hseg_sub hz)).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (norm_nonneg (z - x₀)))).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) (le_max_right C₀ 0))
  have hmvt := (convex_segment x₀ y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z ↦ Ftilde z - DF (z - x₀))
    (fun z hz ↦ ((hr_sub (hseg_sub hz)).1.hasFDerivAt.sub (by
      simpa only [map_sub] using DF.hasFDerivAt.sub_const (DF x₀))).hasFDerivWithinAt)
    hbound (left_mem_segment ℝ x₀ y) (right_mem_segment ℝ x₀ y)
  rw [show (Ftilde y - DF (y - x₀)) - (Ftilde x₀ - DF (x₀ - x₀)) =
      Ftilde y - Ftilde x₀ - DF (y - x₀)
    from by simp only [sub_self, map_zero, sub_zero]; abel] at hmvt
  rw [Real.norm_of_nonneg (sq_nonneg _), sq, ← mul_assoc]
  simpa only [pow_one] using hmvt

/-- **Local linear convergence rate** of directional mean shift around a fixed point `m` on
`Metric.sphere (0 : E) 1`. -/
theorem dms_linear_convergence_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ftilde : E → E} {DF : E →L[ℝ] E} {m : Metric.sphere (0 : E) 1} {ρ : ℝ}
    (hRem : (fun y : E ↦ Ftilde y - Ftilde (m : E) - DF (y - (m : E)))
      =O[𝓝 (m : E)] (fun y ↦ ‖y - (m : E)‖ ^ 2))
    (hFm : Ftilde (m : E) = (m : E))
    (horth : ∀ v : E, ⟪(m : E), DF v⟫ = 0)
    (hbound : ∀ v : E, ⟪(m : E), v⟫ = 0 → ‖sphereTanProj (m : E) (DF v)‖ ≤ ρ * ‖v‖)
    {x : ℕ → Metric.sphere (0 : E) 1} (hx : Filter.Tendsto x Filter.atTop (𝓝 m)) :
    (fun t : ℕ ↦ max (‖Ftilde (x t : E) - (m : E)‖ - ρ * ‖(x t : E) - (m : E)‖) 0)
      =O[Filter.atTop] (fun t : ℕ ↦ ‖(x t : E) - (m : E)‖ ^ 2) := by
  rw [Asymptotics.isBigO_iff] at hRem ⊢
  obtain ⟨C₀, hC₀_ev⟩ := hRem
  let C₁ : ℝ := max C₀ 0
  let C : ℝ := (1 / 2 : ℝ) * ‖DF (m : E)‖ + C₁
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, ?_⟩
  have hx_coe : Filter.Tendsto (fun t : ℕ ↦ (x t : E)) Filter.atTop (𝓝 (m : E)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hx
  have hev_ball : ∀ᶠ t : ℕ in Filter.atTop, ‖(x t : E) - (m : E)‖ < 2 :=
    (hx_coe.eventually (Metric.ball_mem_nhds (m : E) two_pos)).mono fun t ht ↦ by
      simpa [Metric.mem_ball, dist_eq_norm] using ht
  filter_upwards [hx_coe.eventually hC₀_ev, hev_ball] with t hrem_t hlt2
  let e : E := (x t : E) - (m : E)
  let α : ℝ := ⟪(m : E), e⟫
  let v : E := sphereTanProj (m : E) e
  have hα_eq : α = -(1 / 2 : ℝ) * ‖e‖ ^ 2 := by
    have h1 := inner_sub_sphere_eq_half_norm_sq (x t) m
    rw [show (m : E) - (x t : E) = -e from by dsimp [e]; abel, inner_neg_right, norm_neg] at h1
    dsimp [α]; linarith
  have he_decomp : e = v + α • (m : E) := by simp [v, α, sphereTanProj_apply, real_inner_comm]
  have hv_ortho : ⟪(m : E), v⟫ = 0 := inner_self_sphereTanProj m e
  have hv_le_e : ‖v‖ ≤ ‖e‖ := by
    have hvm : ⟪v, (m : E)⟫ = 0 := by rw [real_inner_comm]; exact hv_ortho
    have hsq : ‖e‖ ^ 2 = ‖v‖ ^ 2 + α ^ 2 := by
      conv_lhs => rw [he_decomp]
      rw [norm_add_sq_real, norm_smul, norm_eq_of_mem_sphere m, mul_one,
        real_inner_smul_right, hvm, mul_zero, mul_zero, add_zero, Real.norm_eq_abs, sq_abs]
    exact abs_le_of_sq_le_sq' (by linarith [sq_nonneg α]) (norm_nonneg e) |>.2
  have hDF_proj : ∀ w : E, DF w = sphereTanProj (m : E) (DF w) := fun w ↦ by
    rw [sphereTanProj_apply, real_inner_comm, horth w, zero_smul, sub_zero]
  have hDFv_le : ‖DF v‖ ≤ ρ * ‖e‖ := by
    by_cases hv0 : v = 0
    · have he_norm : ‖e‖ = (1 / 2 : ℝ) * ‖e‖ ^ 2 := by
        calc ‖e‖ = ‖α • (m : E)‖ := by rw [he_decomp, hv0, zero_add]
          _ = |α| := by rw [norm_smul, norm_eq_of_mem_sphere m, mul_one, Real.norm_eq_abs]
          _ = (1 / 2 : ℝ) * ‖e‖ ^ 2 := by
              rw [hα_eq, abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg _)]
      have he0 : ‖e‖ = 0 := by nlinarith [norm_nonneg e]
      rw [hv0, map_zero, norm_zero, he0, mul_zero]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hbd := (hDF_proj v ▸ hbound v hv_ortho : ‖DF v‖ ≤ ρ * ‖v‖)
      have hρ_nn : 0 ≤ ρ := by nlinarith [norm_nonneg (DF v)]
      exact hbd.trans (mul_le_mul_of_nonneg_left hv_le_e hρ_nn)
  have hDFe_le : ‖DF e‖ ≤ ρ * ‖e‖ + (1 / 2 : ℝ) * ‖DF (m : E)‖ * ‖e‖ ^ 2 := by
    have hα_abs : |α| = (1 / 2 : ℝ) * ‖e‖ ^ 2 := by
      rw [hα_eq, abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg _)]
    calc ‖DF e‖ = ‖DF v + α • DF (m : E)‖ := by rw [he_decomp, map_add, map_smul]
      _ ≤ ‖DF v‖ + ‖α • DF (m : E)‖ := norm_add_le _ _
      _ = ‖DF v‖ + |α| * ‖DF (m : E)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ρ * ‖e‖ + (1 / 2 : ℝ) * ‖DF (m : E)‖ * ‖e‖ ^ 2 := by rw [hα_abs]; linarith
  have hrem_norm : ‖Ftilde (x t : E) - (m : E) - DF e‖ ≤ C₁ * ‖e‖ ^ 2 := by
    change ‖Ftilde (x t : E) - Ftilde (m : E) - DF ((x t : E) - (m : E))‖ ≤
      C₀ * ‖‖(x t : E) - (m : E)‖ ^ 2‖ at hrem_t
    rw [hFm, Real.norm_of_nonneg (sq_nonneg _)] at hrem_t
    exact hrem_t.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (sq_nonneg _))
  have hF_le : ‖Ftilde (x t : E) - (m : E)‖ ≤ ρ * ‖e‖ + C * ‖e‖ ^ 2 := by
    calc ‖Ftilde (x t : E) - (m : E)‖
        = ‖DF e + (Ftilde (x t : E) - (m : E) - DF e)‖ := by congr 1; dsimp [e]; abel
      _ ≤ ‖DF e‖ + ‖Ftilde (x t : E) - (m : E) - DF e‖ := norm_add_le _ _
      _ ≤ (ρ * ‖e‖ + (1 / 2 : ℝ) * ‖DF (m : E)‖ * ‖e‖ ^ 2) + C₁ * ‖e‖ ^ 2 :=
          add_le_add hDFe_le hrem_norm
      _ = ρ * ‖e‖ + C * ‖e‖ ^ 2 := by dsimp [C]; ring
  rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg (sq_nonneg _)]
  exact max_le (by linarith) (mul_nonneg hC_nn (sq_nonneg _))

/-- Eventually-quadratic upper bound form of
`PaperLib.ProbabilityTheory.dms_linear_convergence_bound`. -/
theorem eventually_norm_sub_le_of_dms_linear_convergence
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ftilde : E → E} {DF : E →L[ℝ] E} {m : Metric.sphere (0 : E) 1} {ρ : ℝ}
    (hRem : (fun y : E ↦ Ftilde y - Ftilde (m : E) - DF (y - (m : E)))
      =O[𝓝 (m : E)] (fun y ↦ ‖y - (m : E)‖ ^ 2))
    (hFm : Ftilde (m : E) = (m : E))
    (horth : ∀ v : E, ⟪(m : E), DF v⟫ = 0)
    (hbound : ∀ v : E, ⟪(m : E), v⟫ = 0 → ‖sphereTanProj (m : E) (DF v)‖ ≤ ρ * ‖v‖)
    {x : ℕ → Metric.sphere (0 : E) 1} (hx : Filter.Tendsto x Filter.atTop (𝓝 m)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℕ in Filter.atTop,
      ‖Ftilde (x t : E) - (m : E)‖ ≤
        ρ * ‖(x t : E) - (m : E)‖ + C * ‖(x t : E) - (m : E)‖ ^ 2 := by
  have hbigO := dms_linear_convergence_bound hRem hFm horth hbound hx
  rw [Asymptotics.isBigO_iff] at hbigO; obtain ⟨C, hC_ev⟩ := hbigO
  refine ⟨max C 0, le_max_right C 0, hC_ev.mono fun t ht ↦ ?_⟩
  rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg (sq_nonneg _)] at ht
  have hle_max : C * ‖(x t : E) - (m : E)‖ ^ 2 ≤ max C 0 * ‖(x t : E) - (m : E)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _)
  linarith [le_max_left (‖Ftilde (x t : E) - (m : E)‖ - ρ * ‖(x t : E) - (m : E)‖) 0]

/-- Local linear convergence rate when `Ftilde` is `C²` at `m` (`ContDiffAt ℝ 2 Ftilde (m : E)`). -/
theorem dms_linear_convergence_bound_of_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ftilde : E → E} {DF : E →L[ℝ] E} {m : Metric.sphere (0 : E) 1} {ρ : ℝ}
    (hC2 : ContDiffAt ℝ 2 Ftilde (m : E))
    (hFD : HasFDerivAt Ftilde DF (m : E))
    (hFm : Ftilde (m : E) = (m : E))
    (horth : ∀ v : E, ⟪(m : E), DF v⟫ = 0)
    (hbound : ∀ v : E, ⟪(m : E), v⟫ = 0 → ‖sphereTanProj (m : E) (DF v)‖ ≤ ρ * ‖v‖)
    {x : ℕ → Metric.sphere (0 : E) 1} (hx : Filter.Tendsto x Filter.atTop (𝓝 m)) :
    (fun t : ℕ ↦ max (‖Ftilde (x t : E) - (m : E)‖ - ρ * ‖(x t : E) - (m : E)‖) 0)
      =O[Filter.atTop] (fun t : ℕ ↦ ‖(x t : E) - (m : E)‖ ^ 2) :=
  dms_linear_convergence_bound (isBigO_taylor_sub_sq_of_contDiffAt_two hC2 hFD)
    hFm horth hbound hx

/-! ### Section 5: Local stable manifold measure-zero escape and a.e. mode convergence -/

/-- **Local stable manifold measure-zero escape** at a split-hyperbolic fixed point on
`Metric.sphere (0 : E) 1`. -/
theorem measure_toSphere_localStable_eq_zero_of_splitHyperbolic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {q : ℕ} [Fact (Module.finrank ℝ E = q + 1)]
    (F : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) (p : Metric.sphere (0 : E) 1)
    (hFp : F p = p)
    {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es] [CompleteSpace Es]
    [MeasurableSpace Es] [BorelSpace Es]
    [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [CompleteSpace Eu] [Nontrivial Eu]
    [MeasurableSpace Eu] [BorelSpace Eu]
    (Φ : (Es × Eu) ≃L[ℝ] EuclideanSpace ℝ (Fin q))
    {As : Es ≃L[ℝ] Es} {Au : Eu ≃L[ℝ] Eu}
    {Fhat : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    (hFhat_eq : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin q)),
      Fhat y = chartAt (EuclideanSpace ℝ (Fin q)) p
        (F ((chartAt (EuclideanSpace ℝ (Fin q)) p).symm y)))
    (hFhat0 : Fhat 0 = 0)
    (hFhatD : HasStrictFDerivAt Fhat
      ((Φ : (Es × Eu) →L[ℝ] EuclideanSpace ℝ (Fin q)).comp
        (((As : Es →L[ℝ] Es).prodMap (Au : Eu →L[ℝ] Eu)).comp
          (Φ.symm : EuclideanSpace ℝ (Fin q) →L[ℝ] Es × Eu))) 0)
    (hAs : ‖(As : Es →L[ℝ] Es)‖ < 1)
    (hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ < 1) :
    ∃ W ∈ nhds p, (volume : Measure E).toSphere {x ∈ W | ∀ t : ℕ, F^[t] x ∈ W} = 0 := by
  classical
  let φ := chartAt (EuclideanSpace ℝ (Fin q)) p
  have hφ_eq : φ = stereographic' q (-p) := TauCeti.chartAt_sphere p
  have hφ_src : φ.source = {-p}ᶜ := by rw [hφ_eq, stereographic'_source]
  have hφ_tgt : φ.target = Set.univ := by rw [hφ_eq, stereographic'_target]
  have hφ_p : φ p = 0 := by simpa [φ] using TauCeti.extChartAt_sphere_apply_self p
  have hφ_symm_zero : φ.symm 0 = p := by
    rw [← hφ_p]; exact φ.left_inv (mem_chart_source (EuclideanSpace ℝ (Fin q)) p)
  have hφ_neg_p : φ (-p) = 0 := by
    rw [hφ_eq, stereographic', OpenPartialHomeomorph.trans_apply, stereographic_apply,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (-p), one_pow, sub_self, div_zero,
      zero_smul, Homeomorph.toOpenPartialHomeomorph_apply, LinearIsometryEquiv.coe_toHomeomorph,
      map_zero]
  let Lclm : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    Φ.symm.trans ((As.prodCongr Au).trans Φ)
  let Linv : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    (Φ.symm.trans ((As.prodCongr Au).trans Φ)).symm
  have hL_coe : Lclm =
      (Φ : (Es × Eu) →L[ℝ] EuclideanSpace ℝ (Fin q)).comp
        (((As : Es →L[ℝ] Es).prodMap (Au : Eu →L[ℝ] Eu)).comp
          (Φ.symm : EuclideanSpace ℝ (Fin q) →L[ℝ] Es × Eu)) := by ext z i; rfl
  have hFhat_ne_zero : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin q)), y ≠ 0 → Fhat y ≠ 0 := by
    let Cinv : ℝ := ‖Linv‖ + 1
    have hCinv_pos : 0 < Cinv := by positivity
    let cL : ℝ := 1 / Cinv
    have hcL : 0 < cL := by positivity
    have hlim : Filter.Tendsto
        (fun y : EuclideanSpace ℝ (Fin q) ↦ ‖y‖⁻¹ * ‖Fhat y - Lclm y‖) (𝓝 0) (𝓝 0) := by
      have hfd := hFhatD.hasFDerivAt
      rw [← hL_coe, hasFDerivAt_iff_tendsto] at hfd; simpa only [hFhat0, sub_zero] using hfd
    filter_upwards [hlim (Iio_mem_nhds (half_pos hcL))] with y hy hy_ne
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
    have hrem_le : ‖Fhat y - Lclm y‖ ≤ (cL / 2) * ‖y‖ :=
      ((inv_mul_lt_iff₀ hy_pos).mp hy).le.trans_eq (mul_comm _ _)
    have hLy_ge : cL * ‖y‖ ≤ ‖Lclm y‖ := by
      have h1 : ‖y‖ ≤ Cinv * ‖Lclm y‖ := calc
        ‖y‖ = ‖Linv (Lclm y)‖ := by simp [Linv, Lclm]
        _ ≤ ‖Linv‖ * ‖Lclm y‖ := Linv.le_opNorm (Lclm y)
        _ ≤ Cinv * ‖Lclm y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (Lclm y))
      dsimp [cL]; rw [one_div_mul_eq_div, div_le_iff₀ hCinv_pos, mul_comm]; exact h1
    have htri : ‖Lclm y‖ ≤ ‖Fhat y‖ + ‖Fhat y - Lclm y‖ := by
      calc ‖Lclm y‖ = ‖Fhat y - (Fhat y - Lclm y)‖ := by congr 1; abel
        _ ≤ ‖Fhat y‖ + ‖Fhat y - Lclm y‖ := norm_sub_le _ _
    exact norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (half_pos hcL) hy_pos) (by linarith))
  have hev_conj : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin q)), F (φ.symm y) = φ.symm (Fhat y) := by
    filter_upwards [hFhat_eq, hFhat_ne_zero] with y hy_eq hy_ne
    have hsrc : F (φ.symm y) ∈ φ.source := by
      rw [hφ_src, Set.mem_compl_iff, Set.mem_singleton_iff]
      rcases eq_or_ne y 0 with rfl | hy0
      · rw [hφ_symm_zero, hFp]; exact ne_neg_of_mem_unit_sphere ℝ p
      · intro hneg; exact (hy_ne hy0) (by rw [hy_eq, hneg, hφ_neg_p])
    rw [hy_eq]; exact (φ.left_inv hsrc).symm
  obtain ⟨δ, hδ, hδ_conj⟩ := Metric.mem_nhds_iff.mp hev_conj
  obtain ⟨τ, r, _, hr, _, _, hτ_lip, _, _, _, _, huniq⟩ :=
    Dynamics.exists_localStableGraph_at Φ hFhat0 hFhatD hAs hAu zero_lt_one le_rfl
  let Φclm : (Es × Eu) →L[ℝ] EuclideanSpace ℝ (Fin q) := Φ
  let CΦ : ℝ := ‖Φclm‖ + 1
  have hCΦ_pos : 0 < CΦ := by positivity
  let r₀ : ℝ := min r (δ / (2 * CΦ))
  have hr₀_pos : 0 < r₀ := lt_min hr (by positivity)
  have hΦ_ball : ∀ z ∈ closedBall (0 : Es × Eu) r₀,
      Φ z ∈ ball (0 : EuclideanSpace ℝ (Fin q)) δ := fun z hz ↦ by
    rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]
    have hle1 : ‖Φ z‖ ≤ CΦ * ‖z‖ :=
      (Φclm.le_opNorm z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))
    have hle2 : CΦ * ‖z‖ ≤ CΦ * r₀ := mul_le_mul_of_nonneg_left hz hCΦ_pos.le
    have hle3 : CΦ * r₀ ≤ δ / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hCΦ_pos.le).trans_eq
        (by field_simp [hCΦ_pos.ne'])
    linarith [half_lt_self hδ]
  let W : Set (Metric.sphere (0 : E) 1) := φ.symm '' (Φ '' ball (0 : Es × Eu) r₀)
  have hW_open : IsOpen W := (φ.symm.isOpenEmbedding (by simp [hφ_tgt])).isOpenMap _
    (Φ.toHomeomorph.isOpen_image.mpr isOpen_ball)
  refine ⟨W, hW_open.mem_nhds ⟨0, ⟨0, mem_ball_self hr₀_pos, map_zero Φ⟩, hφ_symm_zero⟩, ?_⟩
  let B : Set (EuclideanSpace ℝ (Fin q)) :=
    Φ '' (Dynamics.stableLipGraph τ ∩ closedBall (0 : Es × Eu) r₀)
  let K_sph : Set (Metric.sphere (0 : E) 1) := φ.symm '' B
  have hS_sub : {x ∈ W | ∀ t : ℕ, F^[t] x ∈ W} ⊆ K_sph := by
    rintro x ⟨hx_W0, hx_orbit⟩
    let u : ℕ → EuclideanSpace ℝ (Fin q) := fun t ↦ φ (F^[t] x)
    have hu_mem : ∀ t : ℕ, Φ.symm (u t) ∈ ball (0 : Es × Eu) r₀ := fun t ↦ by
      obtain ⟨y, hyV, hy_eq⟩ := hx_orbit t
      have hu_eq : u t = y := by dsimp [u]; rw [← hy_eq, φ.right_inv (hφ_tgt ▸ Set.mem_univ y)]
      obtain ⟨z, hz_ball, rfl⟩ := hyV; simpa [hu_eq] using hz_ball
    have hu_closed : ∀ t : ℕ, Φ.symm (u t - 0) ∈ closedBall (0 : Es × Eu) r := fun t ↦ by
      rw [sub_zero]
      exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_left _ _)))
        (hu_mem t)
    have hu_step : ∀ t : ℕ, Fhat (u t) = u (t + 1) := fun t ↦ by
      have hu_ball_δ : u t ∈ ball (0 : EuclideanSpace ℝ (Fin q)) δ := by
        simpa using hΦ_ball _ (ball_subset_closedBall (hu_mem t))
      have hFt_eq : φ.symm (u t) = F^[t] x := by
        obtain ⟨y, _, hy_eq⟩ := hx_orbit t
        dsimp [u]; rw [← hy_eq, φ.right_inv (hφ_tgt ▸ Set.mem_univ y), hy_eq]
      have h1 : F (F^[t] x) = φ.symm (Fhat (u t)) := by rw [← hFt_eq, hδ_conj hu_ball_δ]
      dsimp only [u]; rw [Function.iterate_succ_apply', h1, φ.right_inv (hφ_tgt ▸ Set.mem_univ _)]
    have hu0_graph : Φ.symm (u 0) ∈ Dynamics.stableLipGraph τ := by
      simpa using huniq u hu_closed hu_step 0
    obtain ⟨y₀, _, hy₀_eq⟩ := hx_W0
    have hu0_eq : u 0 = y₀ := by
      dsimp [u]; simp only [← hy₀_eq, φ.right_inv (hφ_tgt ▸ Set.mem_univ y₀)]
    exact ⟨u 0, ⟨Φ.symm (u 0), ⟨hu0_graph, ball_subset_closedBall (hu_mem 0)⟩,
      Φ.apply_symm_apply (u 0)⟩, by rw [hu0_eq, hy₀_eq]⟩
  have hfin_prod : FiniteDimensional ℝ (Es × Eu) := Module.Finite.equiv Φ.symm.toLinearEquiv
  have hfin_Es : FiniteDimensional ℝ Es :=
    Module.Finite.of_injective (LinearMap.inl ℝ Es Eu) LinearMap.inl_injective
  have hfin_Eu : FiniteDimensional ℝ Eu :=
    Module.Finite.of_injective (LinearMap.inr ℝ Es Eu) LinearMap.inr_injective
  let bEs := Module.Basis.ofVectorSpace ℝ Es
  let bEu := Module.Basis.ofVectorSpace ℝ Eu
  have hgraph_closed : IsClosed (Dynamics.stableLipGraph τ) := by
    rw [show Dynamics.stableLipGraph τ = {z : Es × Eu | z.2 = τ z.1} from
      Set.ext fun z ↦ Dynamics.mem_stableLipGraph_iff]
    exact isClosed_eq continuous_snd (hτ_lip.continuous.comp continuous_fst)
  have hgraph_null : (bEs.prod bEu).addHaar (Dynamics.stableLipGraph τ) = 0 := by
    rw [Module.Basis.prod_addHaar, Measure.prod_apply hgraph_closed.measurableSet]
    have hslice : ∀ a : Es, bEu.addHaar (Prod.mk a ⁻¹' Dynamics.stableLipGraph τ) = 0 := fun a ↦ by
      rw [show Prod.mk a ⁻¹' Dynamics.stableLipGraph τ = {τ a} from by
        ext b; simp [Dynamics.mem_stableLipGraph_iff], measure_singleton]
    simp [hslice]
  have hB_haus_null : (μHE[q] : Measure (EuclideanSpace ℝ (Fin q))) B = 0 := by
    have hvol := InnerProductSpace.euclideanHausdorffMeasure_eq_volume
      (V := EuclideanSpace ℝ (Fin q))
    rw [finrank_euclideanSpace_fin] at hvol; rw [hvol]
    exact Φclm.lipschitzWith.lipschitzOnWith.addHaar_image_eq_zero
      (bEs.prod bEu).addHaar (volume : Measure (EuclideanSpace ℝ (Fin q)))
      Φ.toLinearEquiv.finrank_eq.le (measure_mono_null Set.inter_subset_left hgraph_null)
  let ψ : EuclideanSpace ℝ (Fin q) → E := ((↑) : Metric.sphere (0 : E) 1 → E) ∘ φ.symm
  have hψ_contDiff : ContDiff ℝ 1 ψ := by
    dsimp [ψ]; rw [hφ_eq]; exact TauCeti.contDiff_coe_comp_stereographic'_symm (-p)
  obtain ⟨K_real, hK_bound⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin q)) δ).exists_bound_of_continuousOn
      (hψ_contDiff.continuous_fderiv one_ne_zero).continuousOn
  have hψ_lip_B : LipschitzOnWith ⟨max K_real 0, le_max_right _ _⟩ ψ B := by
    refine ((convex_closedBall (0 : EuclideanSpace ℝ (Fin q)) δ).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y _ ↦ hψ_contDiff.differentiable one_ne_zero y) fun y hy ↦
      (hK_bound y hy).trans (le_max_left _ _)).mono ?_
    rintro _ ⟨z, ⟨_, hz_closed⟩, rfl⟩; exact ball_subset_closedBall (hΦ_ball z hz_closed)
  have hψB_haus_null : (μHE[q] : Measure E) (ψ '' B) = 0 := by
    have hle := hψ_lip_B.euclideanHausdorffMeasure_image_le q
    rw [hB_haus_null, mul_zero] at hle; exact nonpos_iff_eq_zero.mp hle
  have hK_sph_null : (volume : Measure E).toSphere K_sph = 0 := by
    rw [TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure]
    have hdim_sub : Module.finrank ℝ E - 1 = q := by
      have hdim := Fact.out (p := Module.finrank ℝ E = q + 1); omega
    rw [hdim_sub, (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).comap_apply
      (μHE[q] : Measure E) K_sph]
    rwa [show ((↑) : Metric.sphere (0 : E) 1 → E) '' K_sph = ψ '' B from by
      dsimp [K_sph]; rw [Set.image_image]; rfl]
  exact measure_mono_null hS_sub hK_sph_null

/-- **Almost-everywhere convergence to local modes**. -/
theorem ae_tendsto_localMode_of_finite_stationary
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ}
    {L L' : ℝ → ℝ} {h c : ℝ} (hh : h ≠ 0) (hc : 0 < c)
    (X : Fin n → Metric.sphere (0 : E) 1) (hconv : ConvexOn ℝ (Set.Ici 0) L)
    (hderiv : ∀ r ≥ 0, HasDerivAt L (L' r) r) (hL' : ContinuousOn L' (Set.Ici 0))
    (hS_fin :
      {z : Metric.sphere (0 : E) 1 | IsSphereStationaryPoint (directionalKDE L h X c) z}.Finite)
    (hsaddle : ∀ p ∈
        {z : Metric.sphere (0 : E) 1 | IsSphereStationaryPoint (directionalKDE L h X c) z},
      ¬ IsSphereLocalMode (directionalKDE L h X c) p →
      ∃ W ∈ nhds p,
        (volume : Measure E).toSphere {x ∈ W | ∀ t : ℕ, (dmsStep L' h X)^[t] x ∈ W} = 0)
    (hnull : ∀ s : Set (Metric.sphere (0 : E) 1),
      (volume : Measure E).toSphere s = 0 →
      (volume : Measure E).toSphere (dmsStep L' h X ⁻¹' s) = 0) :
    ∀ᵐ x₀ ∂(volume : Measure E).toSphere,
      ∃ mStar : Metric.sphere (0 : E) 1,
        IsSphereLocalMode (directionalKDE L h X c) mStar ∧
        Filter.Tendsto (fun t : ℕ ↦ (dmsStep L' h X)^[t] x₀) Filter.atTop (𝓝 mStar) := by
  classical
  let μ : Measure (Metric.sphere (0 : E) 1) := (volume : Measure E).toSphere
  let F : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 := dmsStep L' h X
  let S_bad : Set (Metric.sphere (0 : E) 1) :=
    {p ∈ {z | IsSphereStationaryPoint (directionalKDE L h X c) z} |
      ¬ IsSphereLocalMode (directionalKDE L h X c) p}
  have hS_bad_fin : S_bad.Finite := hS_fin.subset (Set.sep_subset _ _)
  choose W hW_nhds hW_null using fun p (hp : p ∈ S_bad) ↦ hsaddle p hp.1 hp.2
  let B : ∀ p ∈ S_bad, Set (Metric.sphere (0 : E) 1) :=
    fun p hp ↦ {x ∈ W p hp | ∀ t : ℕ, F^[t] x ∈ W p hp}
  have hiter_null : ∀ (s : Set (Metric.sphere (0 : E) 1)), μ s = 0 →
      ∀ k : ℕ, μ ((F^[k]) ⁻¹' s) = 0 := fun s hs k ↦ by
    induction k with
    | zero => simpa using hs
    | succ k ih =>
        rw [show (F^[k + 1]) ⁻¹' s = F ⁻¹' ((F^[k]) ⁻¹' s) from by
          ext x; simp only [Set.mem_preimage, Function.iterate_succ_apply]]
        exact hnull _ ih
  have hunion_null :
      μ (⋃ p ∈ S_bad, ⋃ k : ℕ, (F^[k]) ⁻¹' (if hp : p ∈ S_bad then B p hp else ∅)) = 0 := by
    refine (measure_biUnion_null_iff hS_bad_fin.countable).mpr fun p hp ↦
      measure_iUnion_null fun k ↦ ?_
    simp only [hp, ↓reduceDIte]; exact hiter_null (B p hp) (hW_null p hp) k
  rw [ae_iff]
  refine measure_mono_null (fun x₀ hx₀ ↦ ?_) hunion_null
  obtain ⟨p, hpS, hp_tend⟩ :=
    tendsto_iterate_dmsStep_of_finite_stationary hh hc X hconv hderiv hL' hS_fin x₀
  have hp_bad : p ∈ S_bad := ⟨hpS, fun hp_mode ↦ hx₀ ⟨p, hp_mode, hp_tend⟩⟩
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (hp_tend (hW_nhds p hp_bad))
  refine Set.mem_biUnion hp_bad (Set.mem_iUnion.mpr ⟨k, ?_⟩)
  simp only [Set.mem_preimage, hp_bad, ↓reduceDIte]
  exact ⟨by simpa using hk k le_rfl, fun t ↦ by
    rw [← Function.iterate_add_apply]; exact hk (t + k) (Nat.le_add_left k t)⟩

end PaperLib.ProbabilityTheory
