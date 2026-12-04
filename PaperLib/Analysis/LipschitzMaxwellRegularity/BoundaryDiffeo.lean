module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.FlatTransmission
public import PaperLib.Analysis.LipschitzMaxwellRegularity.InterfaceGeometry

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation

/-!
# Local $C^{1,1}$ Boundary Chart Flattening Diffeomorphism

This module constructs the local $C^{1,1}$ interface flattening diffeomorphism associated to a
`BoundaryGraphChart 3`, proves its global inverse, unit Jacobian determinant, derivative bounds,
and subdomain preservation, and extends real weak transmission identities to $C^1_c$ test
functions.

## Main declarations

* `MeasureTheory.hasCkHolderBoundary_one_one_of_two_zero`: $C^{2,0} \Rightarrow C^{1,1}$ boundary
  reduction.
* `MeasureTheory.HasCkHolderBoundary.exists_c11_chart`: existence of a $C^{1,1}$ chart at a
  boundary point.
* `MeasureTheory.chartFlattenMap`, `MeasureTheory.chartUnflattenMap`: global $C^{1,1}$ flattening
  diffeomorphism and its exact inverse.
* `MeasureTheory.real_transmission_eq_of_contDiff_one`: extension of real weak transmission
  equations from $C_c^\infty(D)$ to $C_c^1(D)$ test functions.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace MeasureTheory

/-- Projection onto the first two coordinates of $\mathbb{R}^3$ as a continuous linear map. -/
def tangentialCLM3 : Euclid3 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ tangentialCoord x
      map_add' := fun x y ↦ tangentialCoord_add x y
      map_smul' := fun c x ↦ by ext i; simp }
    1 (fun x ↦ by rw [one_mul]; exact norm_tangentialCoord_le x)

@[simp] theorem tangentialCLM3_apply (x : Euclid3) : tangentialCLM3 x = tangentialCoord x := by
  simp [tangentialCLM3]

private abbrev e2Vec : Euclid3 := EuclideanSpace.single 2 1

private lemma norm_e2Vec : ‖e2Vec‖ = 1 := by simp [e2Vec, PiLp.norm_single]

private lemma tangentialCoord_e2Vec : tangentialCoord e2Vec = 0 := by
  ext i; fin_cases i <;> simp [e2Vec]

private lemma tangentialCoord_smul (c : ℝ) (x : Euclid3) :
    tangentialCoord (c • x) = c • tangentialCoord x := by
  ext i; simp

private lemma tangentialCoord_sub (x y : Euclid3) :
    tangentialCoord (x - y) = tangentialCoord x - tangentialCoord y := by
  ext i; simp

private lemma verticalCoord_smul (c : ℝ) (x : Euclid3) :
    verticalCoord (c • x) = c * verticalCoord x := by
  simp

private lemma verticalCoord_e2Vec : verticalCoord e2Vec = 1 := by
  simp [e2Vec]

private lemma verticalCoord_euclid3 (x : Euclid3) : verticalCoord x = x 2 := by
  simp

/-! ### $C^{2,0} \to C^{1,1}$ boundary regularity reduction -/

/-- Every uniformly $C^{2,0}$ boundary domain is uniformly $C^{1,1}$ with the same parameters. -/
theorem hasCkHolderBoundary_one_one_of_two_zero {n : ℕ} {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : HasCkHolderBoundary 2 0 r₀ M Ω) :
    HasCkHolderBoundary 1 1 r₀ M Ω := by
  rw [hasCkHolderBoundary_iff] at h ⊢
  rcases h with ⟨hn, -, -, -, hr₀, hM, hopen, hcharts⟩
  refine ⟨hn, le_rfl, zero_le_one, le_rfl, hr₀, hM, hopen, fun z hz ↦ ?_⟩
  obtain ⟨C, hcent, h0, hcd, hbd, -, hmatch⟩ := hcharts z hz
  refine ⟨C, hcent, h0, hcd.of_le (by norm_num), fun m hm x ↦ hbd m (by omega) x,
    fun _ a b ↦ ?_, hmatch⟩
  have hcd1 : ContDiff ℝ 1 (iteratedFDeriv ℝ 1 C.profile) :=
    hcd.iteratedFDeriv_right (by norm_num : (1 : WithTop ℕ∞) + (1 : ℕ) ≤ 2)
  have hdiff : ∀ x, DifferentiableAt ℝ (iteratedFDeriv ℝ 1 C.profile) x :=
    hcd1.differentiable one_ne_zero
  have hfd : ∀ x, ‖fderiv ℝ (iteratedFDeriv ℝ 1 C.profile) x‖ ≤ M := fun x ↦ by
    rw [norm_fderiv_iteratedFDeriv]
    exact hbd 2 le_rfl x
  simpa only [Real.rpow_one] using
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hdiff x) (fun x _ ↦ hfd x)
      (mem_univ b) (mem_univ a)

/-- Extract a $C^{1,1}$ boundary chart at $z \in \partial\Omega$ with explicit $C^1$, gradient
bound, gradient Lipschitz, and profile Lipschitz estimates. -/
theorem HasCkHolderBoundary.exists_c11_chart {r₀ M : ℝ} {Ω : Set Euclid3}
    (h : HasCkHolderBoundary 1 1 r₀ M Ω) {z : Euclid3} (hz : z ∈ frontier Ω) :
    ∃ C : BoundaryGraphChart 3,
      C.center = z ∧ C.profile 0 = 0 ∧ ContDiff ℝ 1 C.profile ∧
      (∀ y' : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ C.profile y'‖ ≤ M) ∧
      (∀ a b : EuclideanSpace ℝ (Fin 2),
        ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ ≤ M * ‖a - b‖) ∧
      (∀ a b : EuclideanSpace ℝ (Fin 2), |C.profile a - C.profile b| ≤ M * ‖a - b‖) ∧
      C.MatchesCylinder r₀ M Ω := by
  rw [hasCkHolderBoundary_iff] at h
  rcases h with ⟨-, -, -, -, -, hM, -, hcharts⟩
  obtain ⟨C, hcent, h0, hcd, hbd, hlip1, hmatch⟩ := hcharts z hz
  have hfd_le : ∀ y' : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ C.profile y'‖ ≤ M := fun y' ↦ by
    rw [← norm_iteratedFDeriv_one]; exact hbd 1 le_rfl y'
  have hfd_lip : ∀ a b : EuclideanSpace ℝ (Fin 2),
      ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ ≤ M * ‖a - b‖ := by
    intro a b
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM.le (norm_nonneg _)) fun v ↦ ?_
    have h1 := hlip1 zero_lt_one a b
    rw [Real.rpow_one] at h1
    have hv : ‖(fderiv ℝ C.profile a - fderiv ℝ C.profile b) v‖ =
        ‖(iteratedFDeriv ℝ 1 C.profile a - iteratedFDeriv ℝ 1 C.profile b)
          (fun _ : Fin 1 ↦ v)‖ := by
      simp [iteratedFDeriv_one_apply]
    rw [hv]
    calc ‖(iteratedFDeriv ℝ 1 C.profile a - iteratedFDeriv ℝ 1 C.profile b)
            (fun _ : Fin 1 ↦ v)‖
        ≤ ‖iteratedFDeriv ℝ 1 C.profile a - iteratedFDeriv ℝ 1 C.profile b‖ *
            ∏ _ : Fin 1, ‖v‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 1 C.profile a - iteratedFDeriv ℝ 1 C.profile b‖ * ‖v‖ := by simp
      _ ≤ (M * ‖a - b‖) * ‖v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
  have hprof_lip : ∀ a b : EuclideanSpace ℝ (Fin 2),
      |C.profile a - C.profile b| ≤ M * ‖a - b‖ := fun a b ↦ by
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ hcd.differentiable one_ne_zero x) (fun x _ ↦ hfd_le x) (mem_univ b) (mem_univ a)
  exact ⟨C, hcent, h0, hcd, hfd_le, hfd_lip, hprof_lip, hmatch⟩

/-! ### Global $C^{1,1}$ chart flattening diffeomorphism -/

/-- Flattening diffeomorphism $\Phi_C(w) = C.\mathrm{fromCoord}(w + \psi(w') e_2)$ mapping the
flat half-space $\{w_2 > 0\}$ locally into the graph domain $\{\psi(y') < y_2\}$. -/
def chartFlattenMap (C : BoundaryGraphChart 3) (w : Euclid3) : Euclid3 :=
  C.fromCoord (w + C.profile (tangentialCoord w) • e2Vec)

/-- Inverse flattening diffeomorphism
$\Psi_C(x) = C.\mathrm{toCoord}(x) - \psi((C.\mathrm{toCoord}(x))') e_2$. -/
def chartUnflattenMap (C : BoundaryGraphChart 3) (x : Euclid3) : Euclid3 :=
  C.toCoord x - C.profile (tangentialCoord (C.toCoord x)) • e2Vec

@[simp] theorem chartUnflattenMap_chartFlattenMap (C : BoundaryGraphChart 3) (w : Euclid3) :
    chartUnflattenMap C (chartFlattenMap C w) = w := by
  simp only [chartUnflattenMap, chartFlattenMap, BoundaryGraphChart.toCoord_fromCoord,
    tangentialCoord_add, tangentialCoord_smul, tangentialCoord_e2Vec, smul_zero, add_zero,
    add_sub_cancel_right]

@[simp] theorem chartFlattenMap_chartUnflattenMap (C : BoundaryGraphChart 3) (x : Euclid3) :
    chartFlattenMap C (chartUnflattenMap C x) = x := by
  simp only [chartFlattenMap, chartUnflattenMap, tangentialCoord_sub, tangentialCoord_smul,
    tangentialCoord_e2Vec, smul_zero, sub_zero, sub_add_cancel,
    BoundaryGraphChart.fromCoord_toCoord]

@[simp] theorem chartFlattenMap_zero (C : BoundaryGraphChart 3) (h0 : C.profile 0 = 0) :
    chartFlattenMap C 0 = C.center := by
  have ht0 : tangentialCoord (0 : Euclid3) = 0 := by ext i; simp
  simp [chartFlattenMap, ht0, h0, BoundaryGraphChart.fromCoord_apply]

theorem chartFlattenMap_splitJoin_zero (C : BoundaryGraphChart 3)
    (y' : EuclideanSpace ℝ (Fin 2)) :
    chartFlattenMap C (@euclideanSplitJoin 3 y' 0) =
      C.fromCoord (@euclideanSplitJoin 3 y' (C.profile y')) := by
  simp only [chartFlattenMap, tangentialCoord_euclideanSplitJoin]
  congr 1
  ext i
  fin_cases i <;> simp [e2Vec]

theorem chartFlattenMap_injective (C : BoundaryGraphChart 3) :
    Function.Injective (chartFlattenMap C) :=
  Function.LeftInverse.injective (chartUnflattenMap_chartFlattenMap C)

theorem chartUnflattenMap_injective (C : BoundaryGraphChart 3) :
    Function.Injective (chartUnflattenMap C) :=
  Function.LeftInverse.injective (chartFlattenMap_chartUnflattenMap C)

theorem contDiff_chartFlattenMap {C : BoundaryGraphChart 3} (hcd : ContDiff ℝ 1 C.profile) :
    ContDiff ℝ 1 (chartFlattenMap C) := by
  have heq : chartFlattenMap C = fun w ↦ C.center +
      C.rotation.symm.toContinuousLinearMap
        (w + C.profile (tangentialCLM3 w) • e2Vec) := by
    ext w; simp [chartFlattenMap, BoundaryGraphChart.fromCoord_apply]
  rw [heq]
  exact contDiff_const.add (C.rotation.symm.toContinuousLinearMap.contDiff.comp
    (contDiff_id.add ((hcd.comp tangentialCLM3.contDiff).smul contDiff_const)))

theorem contDiff_chartUnflattenMap {C : BoundaryGraphChart 3} (hcd : ContDiff ℝ 1 C.profile) :
    ContDiff ℝ 1 (chartUnflattenMap C) := by
  have hto_eq : C.toCoord = fun x ↦ C.rotation.toContinuousLinearMap (x - C.center) := by
    ext x; simp [BoundaryGraphChart.toCoord_apply]
  have hto : ContDiff ℝ 1 C.toCoord := by
    rw [hto_eq]
    exact C.rotation.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  have heq : chartUnflattenMap C = fun x ↦
      C.toCoord x - C.profile (tangentialCLM3 (C.toCoord x)) • e2Vec := rfl
  rw [heq]
  exact hto.sub ((hcd.comp (tangentialCLM3.contDiff.comp hto)).smul contDiff_const)

private lemma hasFDerivAt_chartFlattenMap_inner {C : BoundaryGraphChart 3}
    (hcd : ContDiff ℝ 1 C.profile) (w : Euclid3) :
    HasFDerivAt (fun u : Euclid3 ↦ u + C.profile (tangentialCoord u) • e2Vec)
      (ContinuousLinearMap.id ℝ Euclid3 +
        ((fderiv ℝ C.profile (tangentialCoord w)).comp tangentialCLM3).smulRight e2Vec) w := by
  have hp : HasFDerivAt (fun u : Euclid3 ↦ C.profile (tangentialCLM3 u))
      ((fderiv ℝ C.profile (tangentialCoord w)).comp tangentialCLM3) w :=
    (hcd.differentiable one_ne_zero (tangentialCoord w)).hasFDerivAt.comp w
      tangentialCLM3.hasFDerivAt
  exact (hasFDerivAt_id w).add (hp.smul_const e2Vec)

theorem hasFDerivAt_chartFlattenMap {C : BoundaryGraphChart 3}
    (hcd : ContDiff ℝ 1 C.profile) (w : Euclid3) :
    HasFDerivAt (chartFlattenMap C)
      (C.rotation.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ Euclid3 +
          ((fderiv ℝ C.profile (tangentialCoord w)).comp tangentialCLM3).smulRight
            (EuclideanSpace.single 2 1))) w := by
  have hfun : chartFlattenMap C = fun u ↦ C.center +
      C.rotation.symm.toContinuousLinearMap (u + C.profile (tangentialCoord u) • e2Vec) := by
    ext u; simp [chartFlattenMap, BoundaryGraphChart.fromCoord_apply]
  rw [hfun]
  have h1 := C.rotation.symm.toContinuousLinearMap.hasFDerivAt.comp w
    (hasFDerivAt_chartFlattenMap_inner hcd w)
  exact h1.const_add C.center

theorem fderiv_chartFlattenMap {C : BoundaryGraphChart 3}
    (hcd : ContDiff ℝ 1 C.profile) (w : Euclid3) :
    fderiv ℝ (chartFlattenMap C) w =
      C.rotation.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ Euclid3 +
          ((fderiv ℝ C.profile (tangentialCoord w)).comp tangentialCLM3).smulRight
            (EuclideanSpace.single 2 1)) :=
  (hasFDerivAt_chartFlattenMap hcd w).fderiv

theorem hasFDerivAt_chartUnflattenMap {C : BoundaryGraphChart 3}
    (hcd : ContDiff ℝ 1 C.profile) (x : Euclid3) :
    HasFDerivAt (chartUnflattenMap C)
      ((ContinuousLinearMap.id ℝ Euclid3 -
        ((fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp tangentialCLM3).smulRight
          (EuclideanSpace.single 2 1)).comp C.rotation.toContinuousLinearMap) x := by
  have hto_eq : C.toCoord = fun y : Euclid3 ↦ C.rotation.toContinuousLinearMap (y - C.center) := by
    ext y; simp [BoundaryGraphChart.toCoord_apply]
  have hto : HasFDerivAt C.toCoord C.rotation.toContinuousLinearMap x := by
    rw [hto_eq]
    have hsub : HasFDerivAt (fun y : Euclid3 ↦ y - C.center)
        (ContinuousLinearMap.id ℝ Euclid3) x :=
      (hasFDerivAt_id x).sub_const C.center
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
      C.rotation.toContinuousLinearMap.hasFDerivAt.comp x hsub
  have hp : HasFDerivAt (fun y : Euclid3 ↦ C.profile (tangentialCLM3 (C.toCoord y)))
      (((fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp tangentialCLM3).comp
        C.rotation.toContinuousLinearMap) x :=
    ((hcd.differentiable one_ne_zero (tangentialCoord (C.toCoord x))).hasFDerivAt.comp
      (C.toCoord x) tangentialCLM3.hasFDerivAt).comp x hto
  have hsub := hto.sub (hp.smul_const (EuclideanSpace.single 2 1))
  have hfun : chartUnflattenMap C =
      C.toCoord - fun y ↦ C.profile (tangentialCLM3 (C.toCoord y)) •
        (EuclideanSpace.single 2 1 : Euclid3) := rfl
  rw [hfun]
  have hder : (ContinuousLinearMap.id ℝ Euclid3 -
      ((fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp tangentialCLM3).smulRight
        (EuclideanSpace.single 2 1)).comp C.rotation.toContinuousLinearMap =
      C.rotation.toContinuousLinearMap -
        (((fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp tangentialCLM3).comp
          C.rotation.toContinuousLinearMap).smulRight (EuclideanSpace.single 2 1) := by
    ext v; simp
  rwa [hder]

theorem fderiv_chartUnflattenMap {C : BoundaryGraphChart 3}
    (hcd : ContDiff ℝ 1 C.profile) (x : Euclid3) :
    fderiv ℝ (chartUnflattenMap C) x =
      (ContinuousLinearMap.id ℝ Euclid3 -
        ((fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp tangentialCLM3).smulRight
          (EuclideanSpace.single 2 1)).comp C.rotation.toContinuousLinearMap :=
  (hasFDerivAt_chartUnflattenMap hcd x).fderiv

theorem norm_fderiv_chartFlattenMap_le {C : BoundaryGraphChart 3} {M : ℝ} (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 1 C.profile)
    (hfd : ∀ y' : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ C.profile y'‖ ≤ M)
    (w : Euclid3) : ‖fderiv ℝ (chartFlattenMap C) w‖ ≤ 1 + M := by
  rw [fderiv_chartFlattenMap hcd w]
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v ↦ ?_
  have hrot : ‖C.rotation.symm.toContinuousLinearMap
      (v + (fderiv ℝ C.profile (tangentialCoord w) (tangentialCLM3 v)) • e2Vec)‖ =
      ‖v + (fderiv ℝ C.profile (tangentialCoord w) (tangentialCLM3 v)) • e2Vec‖ :=
    C.rotation.symm.norm_map _
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [show (EuclideanSpace.single 2 1 : Euclid3) = e2Vec from rfl, hrot]
  have h1 : ‖((fderiv ℝ C.profile (tangentialCoord w)) (tangentialCLM3 v)) • e2Vec‖ ≤
      M * ‖v‖ := by
    rw [norm_smul, norm_e2Vec, mul_one]
    calc ‖(fderiv ℝ C.profile (tangentialCoord w)) (tangentialCLM3 v)‖
        ≤ ‖fderiv ℝ C.profile (tangentialCoord w)‖ * ‖tangentialCLM3 v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖v‖ := mul_le_mul (hfd _) (norm_tangentialCoord_le v) (norm_nonneg _) hM
  calc ‖v + ((fderiv ℝ C.profile (tangentialCoord w)) (tangentialCLM3 v)) • e2Vec‖
      ≤ ‖v‖ + ‖((fderiv ℝ C.profile (tangentialCoord w)) (tangentialCLM3 v)) • e2Vec‖ :=
        norm_add_le _ _
    _ ≤ ‖v‖ + M * ‖v‖ := add_le_add le_rfl h1
    _ = (1 + M) * ‖v‖ := by ring

theorem norm_fderiv_chartUnflattenMap_le {C : BoundaryGraphChart 3} {M : ℝ} (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 1 C.profile)
    (hfd : ∀ y' : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ C.profile y'‖ ≤ M)
    (x : Euclid3) : ‖fderiv ℝ (chartUnflattenMap C) x‖ ≤ 1 + M := by
  rw [fderiv_chartUnflattenMap hcd x]
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply]
  change ‖C.rotation v - ((fderiv ℝ C.profile (tangentialCoord (C.toCoord x)))
      (tangentialCLM3 (C.rotation v))) • e2Vec‖ ≤ (1 + M) * ‖v‖
  have hrv : ‖C.rotation v‖ = ‖v‖ := C.rotation.norm_map v
  have h1 : ‖((fderiv ℝ C.profile (tangentialCoord (C.toCoord x)))
      (tangentialCLM3 (C.rotation v))) • e2Vec‖ ≤ M * ‖v‖ := by
    rw [norm_smul, norm_e2Vec, mul_one]
    calc ‖(fderiv ℝ C.profile (tangentialCoord (C.toCoord x)))
            (tangentialCLM3 (C.rotation v))‖
        ≤ ‖fderiv ℝ C.profile (tangentialCoord (C.toCoord x))‖ *
            ‖tangentialCLM3 (C.rotation v)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖C.rotation v‖ :=
          mul_le_mul (hfd _) (norm_tangentialCoord_le _) (norm_nonneg _) hM
      _ = M * ‖v‖ := by rw [hrv]
  calc ‖C.rotation v - ((fderiv ℝ C.profile (tangentialCoord (C.toCoord x)))
          (tangentialCLM3 (C.rotation v))) • e2Vec‖
      ≤ ‖C.rotation v‖ + ‖((fderiv ℝ C.profile (tangentialCoord (C.toCoord x)))
          (tangentialCLM3 (C.rotation v))) • e2Vec‖ := norm_sub_le _ _
    _ ≤ ‖v‖ + M * ‖v‖ := by rw [hrv]; exact add_le_add le_rfl h1
    _ = (1 + M) * ‖v‖ := by ring

theorem norm_fderiv_chartFlattenMap_sub_le {C : BoundaryGraphChart 3} {M : ℝ} (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 1 C.profile)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 2),
      ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ ≤ M * ‖a - b‖)
    (w₁ w₂ : Euclid3) :
    ‖fderiv ℝ (chartFlattenMap C) w₁ - fderiv ℝ (chartFlattenMap C) w₂‖ ≤ M * ‖w₁ - w₂‖ := by
  rw [fderiv_chartFlattenMap hcd w₁, fderiv_chartFlattenMap hcd w₂]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg _)) fun v ↦ ?_
  simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, _root_.add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
  change ‖C.rotation.symm (v + (fderiv ℝ C.profile (tangentialCoord w₁) (tangentialCLM3 v)) •
      e2Vec) - C.rotation.symm (v + (fderiv ℝ C.profile (tangentialCoord w₂) (tangentialCLM3 v)) •
      e2Vec)‖ ≤ _
  rw [← map_sub, C.rotation.symm.norm_map, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
    norm_e2Vec, mul_one]
  change ‖(fderiv ℝ C.profile (tangentialCoord w₁) - fderiv ℝ C.profile (tangentialCoord w₂))
      (tangentialCLM3 v)‖ ≤ _
  calc ‖(fderiv ℝ C.profile (tangentialCoord w₁) - fderiv ℝ C.profile (tangentialCoord w₂))
          (tangentialCLM3 v)‖
      ≤ ‖fderiv ℝ C.profile (tangentialCoord w₁) - fderiv ℝ C.profile (tangentialCoord w₂)‖ *
          ‖tangentialCLM3 v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (M * ‖tangentialCoord w₁ - tangentialCoord w₂‖) * ‖v‖ :=
        mul_le_mul (hlip _ _) (norm_tangentialCoord_le v) (norm_nonneg _)
          (mul_nonneg hM (norm_nonneg _))
    _ ≤ (M * ‖w₁ - w₂‖) * ‖v‖ := by
        rw [← tangentialCoord_sub]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_tangentialCoord_le _) hM) (norm_nonneg v)

theorem norm_fderiv_chartUnflattenMap_sub_le {C : BoundaryGraphChart 3} {M : ℝ} (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 1 C.profile)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 2),
      ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ ≤ M * ‖a - b‖)
    (x₁ x₂ : Euclid3) :
    ‖fderiv ℝ (chartUnflattenMap C) x₁ - fderiv ℝ (chartUnflattenMap C) x₂‖ ≤ M * ‖x₁ - x₂‖ := by
  rw [fderiv_chartUnflattenMap hcd x₁, fderiv_chartUnflattenMap hcd x₂]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg _)) fun v ↦ ?_
  simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, sub_sub_sub_cancel_left]
  change ‖((fderiv ℝ C.profile (tangentialCoord (C.toCoord x₂)) (tangentialCLM3 (C.rotation v))) •
      e2Vec) - ((fderiv ℝ C.profile (tangentialCoord (C.toCoord x₁))
        (tangentialCLM3 (C.rotation v))) • e2Vec)‖ ≤ _
  rw [← sub_smul, norm_smul, norm_e2Vec, mul_one]
  change ‖(fderiv ℝ C.profile (tangentialCoord (C.toCoord x₂)) -
        fderiv ℝ C.profile (tangentialCoord (C.toCoord x₁)))
      (tangentialCLM3 (C.rotation v))‖ ≤ _
  have hdist : ‖tangentialCoord (C.toCoord x₂) - tangentialCoord (C.toCoord x₁)‖ ≤ ‖x₁ - x₂‖ := by
    rw [← tangentialCoord_sub]
    calc ‖tangentialCoord (C.toCoord x₂ - C.toCoord x₁)‖
        ≤ ‖C.toCoord x₂ - C.toCoord x₁‖ := norm_tangentialCoord_le _
      _ = ‖x₂ - x₁‖ := by
          simp only [BoundaryGraphChart.toCoord_apply, ← map_sub, C.rotation.norm_map,
            sub_sub_sub_cancel_right]
      _ = ‖x₁ - x₂‖ := norm_sub_rev x₂ x₁
  calc ‖(fderiv ℝ C.profile (tangentialCoord (C.toCoord x₂)) -
            fderiv ℝ C.profile (tangentialCoord (C.toCoord x₁)))
          (tangentialCLM3 (C.rotation v))‖
      ≤ ‖fderiv ℝ C.profile (tangentialCoord (C.toCoord x₂)) -
            fderiv ℝ C.profile (tangentialCoord (C.toCoord x₁))‖ *
          ‖tangentialCLM3 (C.rotation v)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (M * ‖tangentialCoord (C.toCoord x₂) - tangentialCoord (C.toCoord x₁)‖) *
          ‖C.rotation v‖ :=
        mul_le_mul (hlip _ _) (norm_tangentialCoord_le _) (norm_nonneg _)
          (mul_nonneg hM (norm_nonneg _))
    _ ≤ (M * ‖x₁ - x₂‖) * ‖v‖ := by
        rw [C.rotation.norm_map]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hM) (norm_nonneg v)

private lemma abs_det_linearIsometryEquiv (R : Euclid3 ≃ₗᵢ[ℝ] Euclid3) :
    |R.toContinuousLinearMap.det| = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b b R.toContinuousLinearMap.toLinearMap
  have hdet : R.toContinuousLinearMap.det = M.det := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
  have horth : M.transpose * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hEntry : ∀ k l : Fin 3, M k l = R (EuclideanSpace.single l 1) k := fun k l ↦ by
      simp [M, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
    simp_rw [Matrix.transpose_apply, hEntry]
    have hinner : ∑ k : Fin 3, R (EuclideanSpace.single i 1) k * R (EuclideanSpace.single j 1) k =
        ⟪R (EuclideanSpace.single i 1), R (EuclideanSpace.single j 1)⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hinner, R.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    simp [PiLp.single_apply, eq_comm]
  have hsq : M.det ^ 2 = 1 := by
    calc M.det ^ 2 = M.transpose.det * M.det := by rw [Matrix.det_transpose, sq]
      _ = (M.transpose * M).det := (Matrix.det_mul M.transpose M).symm
      _ = 1 := by rw [horth, Matrix.det_one]
  rw [hdet]
  exact (sq_eq_one_iff.mp (by rw [sq_abs]; exact hsq)).resolve_right
    (by linarith [abs_nonneg M.det])

private lemma det_id_add_shear (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (s : ℝ) :
    (ContinuousLinearMap.id ℝ Euclid3 +
      s • (L.comp tangentialCLM3).smulRight e2Vec).det = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  have hentry : ∀ i j : Fin 3,
      LinearMap.toMatrix b b
        (ContinuousLinearMap.id ℝ Euclid3 +
          s • (L.comp tangentialCLM3).smulRight e2Vec).toLinearMap i j =
      (if i = j then (1 : ℝ) else 0) +
        (if i = 2 then s * L (tangentialCoord (EuclideanSpace.single j 1)) else 0) := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    simp only [b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    change ((ContinuousLinearMap.id ℝ Euclid3 +
      s • (L.comp tangentialCLM3).smulRight e2Vec) (EuclideanSpace.single j 1)) i = _
    simp only [_root_.add_apply, ContinuousLinearMap.id_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, tangentialCLM3_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2Vec, PiLp.single_apply]
    split_ifs <;> ring
  have ht2 : tangentialCoord (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 :=
    tangentialCoord_e2Vec
  simp only [hentry, Fin.isValue, ↓reduceIte, Fin.reduceEq, ht2, map_zero, mul_zero]
  ring

theorem abs_det_fderiv_chartFlattenMap {C : BoundaryGraphChart 3}
    (hcd : ContDiff ℝ 1 C.profile) (w : Euclid3) :
    |(fderiv ℝ (chartFlattenMap C) w).det| = 1 := by
  rw [fderiv_chartFlattenMap hcd w, ContinuousLinearMap.det]
  change |LinearMap.det (C.rotation.symm.toContinuousLinearMap.toLinearMap.comp
    (ContinuousLinearMap.id ℝ Euclid3 +
      ((fderiv ℝ C.profile (tangentialCoord w)).comp tangentialCLM3).smulRight e2Vec).toLinearMap)|
    = 1
  rw [LinearMap.det_comp, abs_mul]
  have h1 : |C.rotation.symm.toContinuousLinearMap.det| = 1 :=
    abs_det_linearIsometryEquiv C.rotation.symm
  have h2 : (ContinuousLinearMap.id ℝ Euclid3 +
      ((fderiv ℝ C.profile (tangentialCoord w)).comp tangentialCLM3).smulRight e2Vec).det = 1 := by
    simpa only [one_smul] using det_id_add_shear (fderiv ℝ C.profile (tangentialCoord w)) 1
  rw [ContinuousLinearMap.det] at h1 h2
  rw [h1, h2, abs_one, mul_one]

theorem abs_det_fderiv_chartUnflattenMap {C : BoundaryGraphChart 3}
    (hcd : ContDiff ℝ 1 C.profile) (x : Euclid3) :
    |(fderiv ℝ (chartUnflattenMap C) x).det| = 1 := by
  rw [fderiv_chartUnflattenMap hcd x, ContinuousLinearMap.det]
  change |LinearMap.det ((ContinuousLinearMap.id ℝ Euclid3 -
      ((fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp tangentialCLM3).smulRight
        e2Vec).toLinearMap.comp C.rotation.toContinuousLinearMap.toLinearMap)| = 1
  rw [LinearMap.det_comp, abs_mul]
  have h1 : |C.rotation.toContinuousLinearMap.det| = 1 :=
    abs_det_linearIsometryEquiv C.rotation
  have h2 : (ContinuousLinearMap.id ℝ Euclid3 -
      ((fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp tangentialCLM3).smulRight
        e2Vec).det = 1 := by
    have hsub : ContinuousLinearMap.id ℝ Euclid3 -
        ((fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp tangentialCLM3).smulRight
          e2Vec =
        ContinuousLinearMap.id ℝ Euclid3 +
        (-1 : ℝ) • ((fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp
          tangentialCLM3).smulRight e2Vec := by
      ext v; simp [sub_eq_add_neg]
    rw [hsub]
    exact det_id_add_shear (fderiv ℝ C.profile (tangentialCoord (C.toCoord x))) (-1)
  rw [ContinuousLinearMap.det] at h1 h2
  rw [h1, h2, abs_one, one_mul]

/-! ### Cylinder containment and side preservation under `chartFlattenMap` -/

theorem chartFlattenMap_inner_mem_cylinder {C : BoundaryGraphChart 3} {r₀ M R : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) (hR : R ≤ r₀ / 2)
    (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 2), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    {w : Euclid3} (hw : w ∈ ball (0 : Euclid3) R) :
    w + C.profile (tangentialCoord w) • (EuclideanSpace.single 2 1 : Euclid3) ∈
      boundaryCylinder 3 r₀ M := by
  rw [mem_ball_zero_iff] at hw
  have hw_lt : ‖w‖ < r₀ / 2 := hw.trans_le hR
  rw [mem_boundaryCylinder, tangentialCoord_add, tangentialCoord_smul, tangentialCoord_e2Vec,
    smul_zero, add_zero, verticalCoord_add, verticalCoord_smul, verticalCoord_e2Vec, mul_one]
  have ht_le : ‖tangentialCoord w‖ ≤ ‖w‖ := norm_tangentialCoord_le w
  have hv_le : |verticalCoord w| ≤ ‖w‖ := by
    rw [verticalCoord_euclid3]; exact PiLp.norm_apply_le w 2
  have hp_le : |C.profile (tangentialCoord w)| ≤ M * ‖tangentialCoord w‖ := by
    simpa [h0] using hlip (tangentialCoord w) 0
  refine ⟨by linarith, ?_⟩
  have h1 : |verticalCoord w + C.profile (tangentialCoord w)| ≤
      |verticalCoord w| + |C.profile (tangentialCoord w)| := abs_add_le _ _
  have h2 : M * ‖tangentialCoord w‖ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_left ht_le hM.le
  nlinarith

theorem chartFlattenMap_mem_ball_of_mem_ball {C : BoundaryGraphChart 3} {M rD R : ℝ}
    (hM : 0 < M) (hR : R ≤ rD / (2 * (M + 1)))
    (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 2), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    {w : Euclid3} (hw : w ∈ ball (0 : Euclid3) R) :
    chartFlattenMap C w ∈ ball C.center rD := by
  rw [mem_ball_zero_iff] at hw
  rw [mem_ball, dist_eq_norm, chartFlattenMap, BoundaryGraphChart.fromCoord_apply,
    add_sub_cancel_left, C.rotation.symm.norm_map]
  have hp_le : |C.profile (tangentialCoord w)| ≤ M * ‖w‖ := by
    calc |C.profile (tangentialCoord w)|
        ≤ M * ‖tangentialCoord w‖ := by simpa [h0] using hlip (tangentialCoord w) 0
      _ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_left (norm_tangentialCoord_le w) hM.le
  have h1 : ‖w + C.profile (tangentialCoord w) • e2Vec‖ ≤ (M + 1) * ‖w‖ := by
    calc ‖w + C.profile (tangentialCoord w) • e2Vec‖
        ≤ ‖w‖ + ‖C.profile (tangentialCoord w) • e2Vec‖ := norm_add_le _ _
      _ = ‖w‖ + |C.profile (tangentialCoord w)| := by
          rw [norm_smul, Real.norm_eq_abs, norm_e2Vec, mul_one]
      _ ≤ ‖w‖ + M * ‖w‖ := add_le_add le_rfl hp_le
      _ = (M + 1) * ‖w‖ := by ring
  have h2 : (M + 1) * R ≤ rD / 2 := by
    have hpos : (0 : ℝ) < 2 * (M + 1) := by linarith
    have := (le_div_iff₀ hpos).mp hR
    linarith
  have h3 : (M + 1) * ‖w‖ < (M + 1) * R := mul_lt_mul_of_pos_left hw (by linarith)
  have h4 : 0 < R := (norm_nonneg w).trans_lt hw
  have h5 : 0 < rD := by nlinarith
  linarith

theorem chartFlattenMap_mem_referenceSide_iff {C : BoundaryGraphChart 3} {r₀ M R : ℝ}
    {U₁ : Set Euclid3} (hr₀ : 0 < r₀) (hM : 0 < M) (hR : R ≤ r₀ / 2)
    (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 2), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M U₁) {w : Euclid3} (hw : w ∈ ball (0 : Euclid3) R) :
    chartFlattenMap C w ∈ U₁ ↔ w ∈ (ifUpprHlf3 : Set Euclid3) := by
  rw [BoundaryGraphChart.matchesCylinder_iff] at hmatch
  let y := w + C.profile (tangentialCoord w) • e2Vec
  have hy_cyl : y ∈ boundaryCylinder 3 r₀ M :=
    chartFlattenMap_inner_mem_cylinder hr₀ hM hR h0 hlip hw
  have h1 : chartFlattenMap C w ∈ U₁ ↔ y ∈ C.toCoord '' U₁ ∩ boundaryCylinder 3 r₀ M := by
    rw [mem_inter_iff, C.mem_image_toCoord]
    exact ⟨fun h ↦ ⟨h, hy_cyl⟩, fun h ↦ h.1⟩
  rw [h1, hmatch.1, mem_ofPred_eq]
  simp only [hy_cyl, true_and, y, tangentialCoord_add, tangentialCoord_smul, tangentialCoord_e2Vec,
    smul_zero, add_zero, verticalCoord_euclid3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    e2Vec, PiLp.single_apply, ↓reduceIte, mul_one, lt_add_iff_pos_left, mem_ifUpprHlf3]

theorem chartFlattenMap_mem_frontier_iff {C : BoundaryGraphChart 3} {r₀ M R : ℝ}
    {U₁ : Set Euclid3} (hr₀ : 0 < r₀) (hM : 0 < M) (hR : R ≤ r₀ / 2)
    (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 2), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M U₁) {w : Euclid3} (hw : w ∈ ball (0 : Euclid3) R) :
    chartFlattenMap C w ∈ frontier U₁ ↔ w 2 = 0 := by
  rw [BoundaryGraphChart.matchesCylinder_iff] at hmatch
  let y := w + C.profile (tangentialCoord w) • e2Vec
  have hy_cyl : y ∈ boundaryCylinder 3 r₀ M :=
    chartFlattenMap_inner_mem_cylinder hr₀ hM hR h0 hlip hw
  have h1 : chartFlattenMap C w ∈ frontier U₁ ↔
      y ∈ C.toCoord '' frontier U₁ ∩ boundaryCylinder 3 r₀ M := by
    rw [mem_inter_iff, C.mem_image_toCoord]
    exact ⟨fun h ↦ ⟨h, hy_cyl⟩, fun h ↦ h.1⟩
  rw [h1, hmatch.2, mem_ofPred_eq]
  simp only [hy_cyl, true_and, y, tangentialCoord_add, tangentialCoord_smul, tangentialCoord_e2Vec,
    smul_zero, add_zero, verticalCoord_euclid3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    e2Vec, PiLp.single_apply, ↓reduceIte, mul_one, add_eq_right]

theorem chartFlattenMap_mem_sub2_iff {C : BoundaryGraphChart 3} {r₀ M rD R : ℝ}
    {D U₁ : Set Euclid3} (hU₁_open : IsOpen U₁) (hD_ball : ball C.center rD ⊆ D)
    (hr₀ : 0 < r₀) (hM : 0 < M) (hR₁ : R ≤ r₀ / 2) (hR₂ : R ≤ rD / (2 * (M + 1)))
    (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 2), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M U₁) {w : Euclid3} (hw : w ∈ ball (0 : Euclid3) R) :
    chartFlattenMap C w ∈ D \ closure U₁ ↔ w ∈ (lowerHalf3 : Set Euclid3) := by
  have hxD : chartFlattenMap C w ∈ D :=
    hD_ball (chartFlattenMap_mem_ball_of_mem_ball hM hR₂ h0 hlip hw)
  have hcl : closure U₁ = U₁ ∪ frontier U₁ := closure_eq_self_union_frontier U₁
  rw [Set.mem_sdiff, hcl, mem_union, not_or,
    chartFlattenMap_mem_referenceSide_iff hr₀ hM hR₁ h0 hlip hmatch hw,
    chartFlattenMap_mem_frontier_iff hr₀ hM hR₁ h0 hlip hmatch hw,
    mem_ifUpprHlf3, mem_lowerHalf3]
  have _ := hU₁_open
  exact ⟨fun ⟨_, h1, h2⟩ ↦ lt_of_le_of_ne (not_lt.mp h1) h2,
    fun hlt ↦ ⟨hxD, not_lt.mpr hlt.le, hlt.ne⟩⟩

/-! ### Extension of real weak transmission equations to $C^1_c(D)$ test functions -/

/-- A real weak transmission equation tested against $C_c^\infty(D)$ extends automatically to all
compactly supported $C^1(D)$ test functions by mollification and dominated convergence. -/
theorem real_transmission_eq_of_contDiff_one {D Γ : Set Euclid3} (hD : IsOpen D)
    {σ : Measure Euclid3} {A : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {Lam : ℝ} (hLam : 0 ≤ Lam)
    (hA_bd : ∀ x ∈ D, ∀ η ξ : Euclid3,
      |TauCeti.PDE.matrixBilinearForm (A x) η ξ| ≤ Lam * ‖η‖ * ‖ξ‖)
    (hA_meas : AEStronglyMeasurable A (volume.restrict D))
    {Du : Euclid3 → Euclid3} (hDu : MemLp Du 2 (volume.restrict D))
    {F : Euclid3 → ℝ} (hF : MemLp F 2 (volume.restrict D))
    {g : Euclid3 → ℝ} (hg : IntegrableOn g Γ σ)
    (heq : ∀ φ : Euclid3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
      ∫ x in D, TauCeti.PDE.matrixBilinearForm (A x) (∇ φ x) (Du x) =
        (∫ x in D, F x * φ x) + ∫ x in Γ, g x * φ x ∂σ)
    {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_cs : HasCompactSupport φ)
    (hφ_ts : tsupport φ ⊆ D) :
    ∫ x in D, TauCeti.PDE.matrixBilinearForm (A x) (∇ φ x) (Du x) =
      (∫ x in D, F x * φ x) + ∫ x in Γ, g x * φ x ∂σ := by
  obtain ⟨φn, K, hK_cpt, hK_sub, hφn_prop, hφn_lim⟩ :=
    hφ.exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv hφ_cs hD hφ_ts
  have hlim0 : TendstoUniformly φn φ atTop := by
    have h0 := hφn_lim 0 (by simp)
    rw [Metric.tendstoUniformly_iff] at h0 ⊢
    intro ε hε
    filter_upwards [h0 ε hε] with n hn x
    have h' := hn x
    rw [dist_eq_norm] at h' ⊢
    have heq0 : ‖iteratedFDeriv ℝ 0 φ x - iteratedFDeriv ℝ 0 (φn n) x‖ = ‖φ x - φn n x‖ := by
      have hval : ‖(iteratedFDeriv ℝ 0 φ x - iteratedFDeriv ℝ 0 (φn n) x)
          (Fin.elim0 : Fin 0 → Euclid3)‖ = ‖φ x - φn n x‖ := by
        simp
      rw [← hval]
      refine le_antisymm ?_ ?_
      · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
        have hm : m = Fin.elim0 := funext fun i ↦ Fin.elim0 i
        subst hm; simp
      · simpa using ContinuousMultilinearMap.le_opNorm
          (iteratedFDeriv ℝ 0 φ x - iteratedFDeriv ℝ 0 (φn n) x) Fin.elim0
    rwa [heq0] at h'
  have hlim1 : TendstoUniformly (fun n x ↦ ∇ (φn n) x) (∇ φ) atTop := by
    have h1 := hφn_lim 1 (by simp)
    rw [Metric.tendstoUniformly_iff] at h1 ⊢
    intro ε hε
    filter_upwards [h1 ε hε] with n hn x
    have h' := hn x
    rw [dist_eq_norm] at h' ⊢
    have hgrad_sub : ‖∇ φ x - ∇ (φn n) x‖ = ‖fderiv ℝ φ x - fderiv ℝ (φn n) x‖ := by
      rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]
    rw [hgrad_sub]
    have hfd_le : ‖fderiv ℝ φ x - fderiv ℝ (φn n) x‖ ≤
        ‖iteratedFDeriv ℝ 1 φ x - iteratedFDeriv ℝ 1 (φn n) x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      have hv : ‖(fderiv ℝ φ x - fderiv ℝ (φn n) x) v‖ =
          ‖(iteratedFDeriv ℝ 1 φ x - iteratedFDeriv ℝ 1 (φn n) x) (fun _ : Fin 1 ↦ v)‖ := by
        simp [iteratedFDeriv_one_apply]
      rw [hv]
      simpa using ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ 1 φ x - iteratedFDeriv ℝ 1 (φn n) x) (fun _ : Fin 1 ↦ v)
    exact hfd_le.trans_lt h'
  -- Uniform bounds on `φn n` and `∇ (φn n)` for large `n`.
  obtain ⟨M0', hM0'⟩ := hφ_cs.isCompact.exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hφ_bd : ∀ x, |φ x| ≤ max M0' 0 := fun x ↦ by
    by_cases hx : x ∈ tsupport φ
    · simpa only [Real.norm_eq_abs] using (hM0' x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _
  have hgrad_cont : Continuous (∇ φ) := by
    have : ∇ φ = fun x ↦ (InnerProductSpace.toDual ℝ Euclid3).symm (fderiv ℝ φ x) := rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ Euclid3).symm.continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
  obtain ⟨M1', hM1'⟩ := hφ_cs.isCompact.exists_bound_of_continuousOn hgrad_cont.continuousOn
  have hgrad_bd : ∀ x, ‖∇ φ x‖ ≤ max M1' 0 := fun x ↦ by
    by_cases hx : x ∈ tsupport φ
    · exact (hM1' x hx).trans (le_max_left _ _)
    · rw [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero, norm_zero]; exact le_max_right _ _
  let M0 : ℝ := max M0' 0 + 1
  let M1 : ℝ := max M1' 0 + 1
  have hM0_nn : 0 ≤ M0 := by positivity
  have hM1_nn : 0 ≤ M1 := by positivity
  have hφn_unif : ∀ᶠ n in atTop, ∀ x, |φn n x| ≤ M0 := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hlim0 1 zero_lt_one] with n hn x
    have h1 := hn x
    rw [dist_eq_norm, Real.norm_eq_abs] at h1
    have := abs_sub_abs_le_abs_sub (φn n x) (φ x)
    rw [abs_sub_comm] at this
    linarith [hφ_bd x]
  have hgn_unif : ∀ᶠ n in atTop, ∀ x, ‖∇ (φn n) x‖ ≤ M1 := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hlim1 1 zero_lt_one] with n hn x
    have h1 := hn x
    rw [dist_eq_norm] at h1
    have := norm_sub_norm_le (∇ (φn n) x) (∇ φ x)
    rw [norm_sub_rev] at this
    linarith [hgrad_bd x]
  -- Integrable dominators on `D` (via compact `K ⊆ D`) and on `Γ`.
  have hK_fin : volume K < ⊤ := hK_cpt.measure_lt_top
  let _ : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hK_fin⟩
  have hDu_K : IntegrableOn (fun x ↦ ‖Du x‖) K volume :=
    (hDu.norm.mono_measure (Measure.restrict_mono hK_sub le_rfl)).integrable (by norm_num)
  have hF_K : IntegrableOn (fun x ↦ |F x|) K volume :=
    (hF.norm.mono_measure (Measure.restrict_mono hK_sub le_rfl)).integrable (by norm_num)
  have hbound1_int : IntegrableOn (K.indicator fun x ↦ Lam * M1 * ‖Du x‖) D volume :=
    (IntegrableOn.integrable_indicator (hDu_K.const_mul (Lam * M1))
      hK_cpt.measurableSet).integrableOn
  have hbound2_int : IntegrableOn (K.indicator fun x ↦ M0 * |F x|) D volume :=
    (IntegrableOn.integrable_indicator (hF_K.const_mul M0) hK_cpt.measurableSet).integrableOn
  have hbound3_int : IntegrableOn (fun x ↦ M0 * ‖g x‖) Γ σ := hg.norm.const_mul M0
  -- Shift sequence to start after uniform bounds hold.
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hφn_unif.and hgn_unif)
  let ψn : ℕ → Euclid3 → ℝ := fun n ↦ φn (n + N₀)
  have hψn_lim0 : TendstoUniformly ψn φ atTop := by
    rw [Metric.tendstoUniformly_iff] at hlim0 ⊢
    intro ε hε
    exact (tendsto_add_atTop_nat N₀).eventually (hlim0 ε hε)
  have hψn_lim1 : TendstoUniformly (fun n x ↦ ∇ (ψn n) x) (∇ φ) atTop := by
    rw [Metric.tendstoUniformly_iff] at hlim1 ⊢
    intro ε hε
    exact (tendsto_add_atTop_nat N₀).eventually (hlim1 ε hε)
  have hψn_bd : ∀ n x, |ψn n x| ≤ M0 ∧ ‖∇ (ψn n) x‖ ≤ M1 := fun n x ↦
    ⟨(hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1 x, (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2 x⟩
  have hψn_prop : ∀ n, ContDiff ℝ ∞ (ψn n) ∧ tsupport (ψn n) ⊆ K := fun n ↦ hφn_prop (n + N₀)
  have hgrad_ψn_cont : ∀ n, Continuous (∇ (ψn n)) := fun n ↦ by
    have : ∇ (ψn n) = fun x ↦ (InnerProductSpace.toDual ℝ Euclid3).symm (fderiv ℝ (ψn n) x) := rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ Euclid3).symm.continuous.comp
      ((hψn_prop n).1.continuous_fderiv (by simp))
  -- Limit 1: energy bilinear term.
  have htend1 : Tendsto (fun n ↦ ∫ x in D, TauCeti.PDE.matrixBilinearForm (A x)
        (∇ (ψn n) x) (Du x)) atTop
      (𝓝 (∫ x in D, TauCeti.PDE.matrixBilinearForm (A x) (∇ φ x) (Du x))) := by
    refine tendsto_integral_of_dominated_convergence (K.indicator fun x ↦ Lam * M1 * ‖Du x‖)
      (fun n ↦ ?_) hbound1_int (fun n ↦ ?_) ?_
    · have hm : AEStronglyMeasurable (fun x ↦ TauCeti.PDE.matrixBilinearForm (A x))
          (volume.restrict D) :=
        TauCeti.PDE.continuous_matrixBilinearForm.comp_aestronglyMeasurable hA_meas
      have h1 := (ContinuousLinearMap.apply ℝ (Euclid3 →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
        (hgrad_ψn_cont n).aestronglyMeasurable hm
      exact (ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂ hDu.aestronglyMeasurable h1
    · filter_upwards [ae_restrict_mem hD.measurableSet] with x hxD
      rw [Real.norm_eq_abs]
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK]
        exact (hA_bd x hxD _ _).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hψn_bd n x).2 hLam) (norm_nonneg _))
      · rw [indicator_of_notMem hxK]
        have hnot : x ∉ tsupport (ψn n) := fun h ↦ hxK ((hψn_prop n).2 h)
        rw [gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero, map_zero,
          _root_.zero_apply, abs_zero]
    · filter_upwards [ae_restrict_mem hD.measurableSet] with x _
      have hgn_x : Tendsto (fun n ↦ ∇ (ψn n) x) atTop (𝓝 (∇ φ x)) :=
        hψn_lim1.tendsto_at x
      exact (((TauCeti.PDE.matrixBilinearForm (A x)).flip (Du x)).continuous.tendsto _).comp hgn_x
  -- Limit 2: forcing term.
  have htend2 : Tendsto (fun n ↦ ∫ x in D, F x * ψn n x) atTop (𝓝 (∫ x in D, F x * φ x)) := by
    refine tendsto_integral_of_dominated_convergence (K.indicator fun x ↦ M0 * |F x|)
      (fun n ↦ hF.aestronglyMeasurable.mul (hψn_prop n).1.continuous.aestronglyMeasurable)
      hbound2_int (fun n ↦ ?_) (Eventually.of_forall fun x ↦
        (continuous_const.mul continuous_id).continuousAt.tendsto.comp (hψn_lim0.tendsto_at x))
    filter_upwards [ae_restrict_mem hD.measurableSet] with x _
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK, mul_comm M0]
      exact mul_le_mul_of_nonneg_left (hψn_bd n x).1 (abs_nonneg _)
    · rw [indicator_of_notMem hxK]
      have hnot : x ∉ tsupport (ψn n) := fun h ↦ hxK ((hψn_prop n).2 h)
      rw [image_eq_zero_of_notMem_tsupport hnot, abs_zero, mul_zero]
  -- Limit 3: boundary jump term.
  have htend3 : Tendsto (fun n ↦ ∫ x in Γ, g x * ψn n x ∂σ) atTop
      (𝓝 (∫ x in Γ, g x * φ x ∂σ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ M0 * ‖g x‖)
      (fun n ↦ hg.aestronglyMeasurable.mul (hψn_prop n).1.continuous.aestronglyMeasurable)
      hbound3_int (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦
        (continuous_const.mul continuous_id).continuousAt.tendsto.comp (hψn_lim0.tendsto_at x))
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M0]
    exact mul_le_mul_of_nonneg_left (hψn_bd n x).1 (abs_nonneg _)
  have heq_n : ∀ n, ∫ x in D, TauCeti.PDE.matrixBilinearForm (A x) (∇ (ψn n) x) (Du x) =
      (∫ x in D, F x * ψn n x) + ∫ x in Γ, g x * ψn n x ∂σ := fun n ↦
    heq (ψn n) (hψn_prop n).1
      (HasCompactSupport.of_support_subset_isCompact hK_cpt
        ((subset_tsupport _).trans (hψn_prop n).2))
      ((hψn_prop n).2.trans hK_sub)
  exact tendsto_nhds_unique htend1 ((htend2.add htend3).congr fun n ↦ (heq_n n).symm)


end MeasureTheory

end
