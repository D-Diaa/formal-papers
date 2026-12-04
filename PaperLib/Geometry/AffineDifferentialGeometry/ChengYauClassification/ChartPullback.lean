/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.WeightedSpaces
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Admissible Weighted Potentials and Blaschke-Chart Pullbacks

Let `D : SmoothStrictlyConvexDomain n` and `r₀ : D.ChartRadius` with `D.IsUniformChartRadius r₀`.
For an admissible weight `v : WeightedC2Alpha D r₀`, the perturbed potential
`u = weightedPotential D v` (namely `x ↦ D.u₀ x * Real.exp (v x)`) has Blaschke metric
`g_u = (-u)⁻¹ D²u` uniformly equivalent to the background Blaschke metric `g₀`.

## Main declarations

* `TauCeti.blaschkeMetricOf`, `TauCeti.weightedPotential`, `TauCeti.IsAdmissibleWeight`,
  `TauCeti.isOpen_admissibleWeight`: admissible perturbed potentials and openness of the
  admissible set in `WeightedC2Alpha D r₀`.
* `TauCeti.chartLogGrad₀`, `TauCeti.pulledBackMetricOf`, `TauCeti.pulledBackMetricOf_apply`:
  Blaschke-chart pullback formulas and derivative bounds for the background log-gradient and
  perturbed Blaschke metric.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace LinearMap InnerProductSpace
open scoped ContDiff ENNReal NNReal Gradient InnerProductSpace Topology

namespace TauCeti

/-! ### Linear Algebra, Calculus, and Hölder Helpers -/

section AuxHelpers

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

private lemma ringInverse_comp_self' {A : E →L[ℝ] E} (hU : IsUnit A) :
    Ring.inverse A ∘L A = ContinuousLinearMap.id ℝ E :=
  Ring.inverse_mul_cancel A hU

private lemma self_comp_ringInverse' {A : E →L[ℝ] E} (hU : IsUnit A) :
    A ∘L Ring.inverse A = ContinuousLinearMap.id ℝ E :=
  Ring.mul_inverse_cancel A hU

lemma ringInverse_posDefInvSqrt_sq {A : E →L[ℝ] E}
    (hAS : A.toLinearMap.IsSymmetric) (hAP : ∀ v : E, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) :
    Ring.inverse (posDefInvSqrt A) ∘L Ring.inverse (posDefInvSqrt A) = A := by
  set S := posDefInvSqrt A
  have hSU : IsUnit S := isUnit_of_forall_inner_pos (posDef_posDefInvSqrt hAS hAP)
  have hcomp := posDefInvSqrt_comp_self_comp_posDefInvSqrt hAS hAP
  have hL := ringInverse_comp_self' hSU
  have hR := self_comp_ringInverse' hSU
  calc Ring.inverse S ∘L Ring.inverse S
      = Ring.inverse S ∘L ContinuousLinearMap.id ℝ E ∘L Ring.inverse S := by simp
    _ = Ring.inverse S ∘L (S ∘L A ∘L S) ∘L Ring.inverse S := by rw [hcomp]
    _ = (Ring.inverse S ∘L S) ∘L A ∘L (S ∘L Ring.inverse S) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = A := by rw [hL, hR, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

/-- Coordinate formula for the trace of a composition `A ∘L B`. -/
lemma trace_comp_eq_sum_coordMatrix (A B : E →L[ℝ] E) :
    LinearMap.trace ℝ E (A ∘L B).toLinearMap =
      ∑ i : Fin n, ∑ j : Fin n, coordMatrix A i j *
        ⟪B (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
  rw [trace_toLinearMap_eq_coordMatrix_trace, coordMatrix_comp, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, coordMatrix_apply]

/-- Trace is invariant under conjugation by an invertible continuous linear map. -/
lemma trace_conj_ringInverse {S M : E →L[ℝ] E} (hS : IsUnit S) :
    LinearMap.trace ℝ E (Ring.inverse S ∘L M ∘L S).toLinearMap =
      LinearMap.trace ℝ E M.toLinearMap := by
  rw [trace_toLinearMap_eq_coordMatrix_trace, trace_toLinearMap_eq_coordMatrix_trace,
    coordMatrix_comp, coordMatrix_comp, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
    ← coordMatrix_comp, self_comp_ringInverse' hS, coordMatrix_id, Matrix.one_mul]

/-- One-sided Loewner inversion: if `0 < c`, `G, H` are symmetric positive definite, and
`c * ⟪G v, v⟫ ≤ ⟪H v, v⟫`, then `⟪H⁻¹ v, v⟫ ≤ c⁻¹ * ⟪G⁻¹ v, v⟫`. -/
lemma inner_ringInverse_le_of_le {G H : E →L[ℝ] E}
    (hGS : G.toLinearMap.IsSymmetric) (hGP : ∀ v : E, v ≠ 0 → 0 < ⟪G v, v⟫_ℝ)
    (hHP : ∀ v : E, v ≠ 0 → 0 < ⟪H v, v⟫_ℝ)
    {c : ℝ} (hc : 0 < c) (hle : ∀ v : E, c * ⟪G v, v⟫_ℝ ≤ ⟪H v, v⟫_ℝ) (v : E) :
    ⟪Ring.inverse H v, v⟫_ℝ ≤ c⁻¹ * ⟪Ring.inverse G v, v⟫_ℝ := by
  have hHU := isUnit_of_forall_inner_pos hHP
  set w := Ring.inverse H v
  have hHw : H w = v := by
    simpa [w, ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun (self_comp_ringInverse' hHU) v
  set S := posDefInvSqrt G
  have hSU := isUnit_of_forall_inner_pos (posDef_posDefInvSqrt hGS hGP)
  have hsym := isSymmetric_ringInverse (isSymmetric_posDefInvSqrt hGS hGP) hSU
  have hcs : ⟪Ring.inverse H v, v⟫_ℝ ^ 2 ≤ ⟪G w, w⟫_ℝ * ⟪Ring.inverse G v, v⟫_ℝ := by
    have h1 : ⟪Ring.inverse H v, v⟫_ℝ = ⟪Ring.inverse S w, S v⟫_ℝ := by
      have hs := hsym w (S v)
      change ⟪Ring.inverse S w, S v⟫_ℝ = ⟪w, Ring.inverse S (S v)⟫_ℝ at hs
      have hL : Ring.inverse S (S v) = v := by
        simpa [ContinuousLinearMap.comp_apply] using
          DFunLike.congr_fun (ringInverse_comp_self' hSU) v
      rw [hs, hL]
    rw [h1]
    have h2 := abs_real_inner_le_norm (Ring.inverse S w) (S v)
    have hsq : ⟪Ring.inverse S w, S v⟫_ℝ ^ 2 ≤ ‖Ring.inverse S w‖ ^ 2 * ‖S v‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hnorm1 : ‖Ring.inverse S w‖ ^ 2 = ⟪G w, w⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      have hs := hsym w (Ring.inverse S w)
      change ⟪Ring.inverse S w, Ring.inverse S w⟫_ℝ = ⟪w, Ring.inverse S (Ring.inverse S w)⟫_ℝ at hs
      rw [hs, real_inner_comm]
      change ⟪(Ring.inverse S ∘L Ring.inverse S) w, w⟫_ℝ = _
      rw [ringInverse_posDefInvSqrt_sq hGS hGP]
    rw [hnorm1, inner_posDefInvSqrt_sq hGS hGP v] at hsq
    exact hsq
  have hGw : c * ⟪G w, w⟫_ℝ ≤ ⟪Ring.inverse H v, v⟫_ℝ := by
    have := hle w
    rw [hHw, real_inner_comm w v] at this
    exact this
  have hHnn : 0 ≤ ⟪Ring.inverse H v, v⟫_ℝ := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (posDef_ringInverse hHP v hv).le
  have hGnn : 0 ≤ ⟪Ring.inverse G v, v⟫_ℝ := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (posDef_ringInverse hGP v hv).le
  by_cases h0 : ⟪Ring.inverse H v, v⟫_ℝ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ⟪Ring.inverse H v, v⟫_ℝ := lt_of_le_of_ne hHnn (Ne.symm h0)
    have hmul : c * ⟪Ring.inverse H v, v⟫_ℝ ^ 2 ≤
        ⟪Ring.inverse H v, v⟫_ℝ * ⟪Ring.inverse G v, v⟫_ℝ := by
      calc c * ⟪Ring.inverse H v, v⟫_ℝ ^ 2
          ≤ c * (⟪G w, w⟫_ℝ * ⟪Ring.inverse G v, v⟫_ℝ) :=
            mul_le_mul_of_nonneg_left hcs hc.le
        _ = (c * ⟪G w, w⟫_ℝ) * ⟪Ring.inverse G v, v⟫_ℝ := by ring
        _ ≤ ⟪Ring.inverse H v, v⟫_ℝ * ⟪Ring.inverse G v, v⟫_ℝ :=
            mul_le_mul_of_nonneg_right hGw hGnn
    have h1 : c * ⟪Ring.inverse H v, v⟫_ℝ ≤ ⟪Ring.inverse G v, v⟫_ℝ := by nlinarith
    exact (le_inv_mul_iff₀ hc).mpr h1

/-- Symmetric positive definite inversion reverses Loewner bounds: if `lam G ≤ H ≤ Lam G` for
symmetric positive definite `G, H`, then `Lam⁻¹ G⁻¹ ≤ H⁻¹ ≤ lam⁻¹ G⁻¹`. -/
lemma inner_ringInverse_bounds_of_equiv {G H : E →L[ℝ] E}
    (hGS : G.toLinearMap.IsSymmetric) (hGP : ∀ v : E, v ≠ 0 → 0 < ⟪G v, v⟫_ℝ)
    (hHS : H.toLinearMap.IsSymmetric)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (heq : ∀ v : E, lam * ⟪G v, v⟫_ℝ ≤ ⟪H v, v⟫_ℝ ∧ ⟪H v, v⟫_ℝ ≤ Lam * ⟪G v, v⟫_ℝ) :
    (∀ v : E, v ≠ 0 → 0 < ⟪H v, v⟫_ℝ) ∧
    ∀ v : E, Lam⁻¹ * ⟪Ring.inverse G v, v⟫_ℝ ≤ ⟪Ring.inverse H v, v⟫_ℝ ∧
      ⟪Ring.inverse H v, v⟫_ℝ ≤ lam⁻¹ * ⟪Ring.inverse G v, v⟫_ℝ := by
  have hLam_pos : 0 < Lam := hlam.trans_le hLam
  have hHP : ∀ v : E, v ≠ 0 → 0 < ⟪H v, v⟫_ℝ := fun v hv ↦
    lt_of_lt_of_le (mul_pos hlam (hGP v hv)) (heq v).1
  refine ⟨hHP, fun v ↦ ⟨?_, inner_ringInverse_le_of_le hGS hGP hHP hlam (fun w ↦ (heq w).1) v⟩⟩
  have hrev := inner_ringInverse_le_of_le hHS hHP hGP (inv_pos.mpr hLam_pos)
    (fun w ↦ (inv_mul_le_iff₀ hLam_pos).mpr (heq w).2) v
  rw [inv_inv] at hrev
  exact (inv_mul_le_iff₀ hLam_pos).mpr hrev

/-- Operator-norm difference identity for invertible maps:
`A⁻¹ - B⁻¹ = A⁻¹ ∘ (B - A) ∘ B⁻¹`. -/
lemma ringInverse_sub_ringInverse {A B : E →L[ℝ] E} (hA : IsUnit A) (hB : IsUnit B) :
    Ring.inverse A - Ring.inverse B = Ring.inverse A ∘L (B - A) ∘L Ring.inverse B := by
  have h1 : Ring.inverse A ∘L (B - A) ∘L Ring.inverse B =
      Ring.inverse A ∘L (B ∘L Ring.inverse B) - (Ring.inverse A ∘L A) ∘L Ring.inverse B := by
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_assoc]
  rw [h1, self_comp_ringInverse' hB, ringInverse_comp_self' hA,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]

/-- Inner product of the Hessian `fderiv ℝ (∇ η) x` equals the second Fréchet derivative. -/
lemma inner_fderiv_gradient_eq_fderiv_fderiv {η : E → ℝ} {x : E} (hη : ContDiffAt ℝ 2 η x)
    (v w : E) :
    ⟪fderiv ℝ (∇ η) x v, w⟫_ℝ = fderiv ℝ (fderiv ℝ η) x v w := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ η) x :=
    (hη.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hgrad : ∇ η = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ η := rfl
  have hcomp : fderiv ℝ (∇ η) x =
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ η) x) := by
    rw [hgrad]
    exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp x
      hdiff.hasFDerivAt).fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply]
  change ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ η) x v), w⟫_ℝ = _
  rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Symmetry of the Hessian operator `fderiv ℝ (∇ η) x` of a `C²` function. -/
lemma isSymmetric_fderiv_gradient {η : E → ℝ} {x : E} (hη : ContDiffAt ℝ 2 η x) :
    (fderiv ℝ (∇ η) x).toLinearMap.IsSymmetric := by
  intro v w
  change ⟪fderiv ℝ (∇ η) x v, w⟫_ℝ = ⟪v, fderiv ℝ (∇ η) x w⟫_ℝ
  rw [real_inner_comm (fderiv ℝ (∇ η) x w) v, inner_fderiv_gradient_eq_fderiv_fderiv hη,
    inner_fderiv_gradient_eq_fderiv_fderiv hη]
  exact hη.isSymmSndFDerivAt (by simp) v w

/-- Pullback of `fderiv` under an affine map `y ↦ x₀ + S y`. -/
lemma fderiv_comp_affine_apply {η : E → ℝ} {x₀ y : E} (S : E →L[ℝ] E)
    (hη : DifferentiableAt ℝ η (x₀ + S y)) :
    fderiv ℝ (fun z ↦ η (x₀ + S z)) y = fderiv ℝ η (x₀ + S y) ∘L S := by
  have h1 : HasFDerivAt (fun z ↦ x₀ + S z) S y := (S.hasFDerivAt (x := y)).const_add x₀
  exact (hη.hasFDerivAt.comp y h1).fderiv

/-- Pullback of `gradient` under an affine map `y ↦ x₀ + S y` with symmetric `S`. -/
lemma gradient_comp_affine_apply {η : E → ℝ} {x₀ y : E} {S : E →L[ℝ] E}
    (hS : S.toLinearMap.IsSymmetric) (hη : DifferentiableAt ℝ η (x₀ + S y)) :
    ∇ (fun z ↦ η (x₀ + S z)) y = S (∇ η (x₀ + S y)) := by
  apply (InnerProductSpace.toDual ℝ E).injective
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, inner_gradient_left,
    fderiv_comp_affine_apply S hη, ContinuousLinearMap.comp_apply]
  have hs := hS (∇ η (x₀ + S y)) v
  change ⟪S (∇ η (x₀ + S y)), v⟫_ℝ = ⟪∇ η (x₀ + S y), S v⟫_ℝ at hs
  rw [hs, inner_gradient_left]

/-- Pullback of the Hessian `fderiv ℝ (∇ η)` under an affine map `y ↦ x₀ + S y` with symmetric
`S`. -/
lemma fderiv_gradient_comp_affine_apply {η : E → ℝ} {x₀ y : E} {S : E →L[ℝ] E}
    (hS : S.toLinearMap.IsSymmetric) (hη : ContDiffAt ℝ 2 η (x₀ + S y)) :
    fderiv ℝ (∇ (fun z ↦ η (x₀ + S z))) y = S ∘L fderiv ℝ (∇ η) (x₀ + S y) ∘L S := by
  have haff : ContinuousAt (fun z : E ↦ x₀ + S z) y :=
    (continuous_const.add S.continuous).continuousAt
  have heq : ∇ (fun z ↦ η (x₀ + S z)) =ᶠ[𝓝 y] fun z ↦ S (∇ η (x₀ + S z)) := by
    filter_upwards [haff.tendsto.eventually (hη.eventually (by decide))] with z hz
    exact gradient_comp_affine_apply hS (hz.differentiableAt (by norm_num))
  rw [heq.fderiv_eq]
  have hd_grad : DifferentiableAt ℝ (∇ η) (x₀ + S y) :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp _
      (hη.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
  have h1 : HasFDerivAt (fun z ↦ x₀ + S z) S y := (S.hasFDerivAt (x := y)).const_add x₀
  exact (S.hasFDerivAt.comp y (hd_grad.hasFDerivAt.comp y h1)).fderiv

private lemma norm_iteratedFDeriv_two_eq_norm_fderiv_fderiv (g : E → ℝ) (y : E) :
    ‖iteratedFDeriv ℝ 2 g y‖ = ‖fderiv ℝ (fderiv ℝ g) y‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]

/-- Norm of `fderiv ℝ (fderiv ℝ g)` equals the norm of `fderiv ℝ (∇ g)`. -/
lemma norm_fderiv_fderiv_eq_norm_fderiv_gradient {g : E → ℝ} {y : E} (hg : ContDiffAt ℝ 2 g y) :
    ‖fderiv ℝ (fderiv ℝ g) y‖ = ‖fderiv ℝ (∇ g) y‖ := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp : fderiv ℝ (∇ g) y =
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ g) y) := by
    exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp y
      hdiff.hasFDerivAt).fderiv
  have hpt : ∀ v : E, ‖fderiv ℝ (∇ g) y v‖ = ‖fderiv ℝ (fderiv ℝ g) y v‖ := fun v ↦ by
    rw [hcomp, ContinuousLinearMap.comp_apply]
    exact (InnerProductSpace.toDual ℝ E).symm.norm_map _
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    rw [← hpt v]
    exact (fderiv ℝ (∇ g) y).le_opNorm v
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    rw [hpt v]
    exact (fderiv ℝ (fderiv ℝ g) y).le_opNorm v

/-- `HolderOnWith` for a differentiable function with bounded derivative on a bounded convex set. -/
lemma holderOnWith_of_norm_fderiv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : Convex ℝ s) {g : E → F} (hg : ∀ y ∈ s, DifferentiableAt ℝ g y)
    {L D_diam : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D_diam)
    (hderiv : ∀ y ∈ s, ‖fderiv ℝ g y‖ ≤ L)
    (hdiam : ∀ y₁ ∈ s, ∀ y₂ ∈ s, dist y₁ y₂ ≤ D_diam)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) :
    HolderOnWith (L * D_diam ^ (1 - (α : ℝ))).toNNReal α g s := by
  have hCnn : 0 ≤ L * D_diam ^ (1 - (α : ℝ)) := mul_nonneg hL (Real.rpow_nonneg hD _)
  rw [holderOnWith_iff_dist_le]
  intro y₁ hy₁ y₂ hy₂
  rw [Real.coe_toNNReal _ hCnn]
  have hlip : dist (g y₁) (g y₂) ≤ L * dist y₁ y₂ := by
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ (hg y hy).hasFDerivAt.hasFDerivWithinAt) hderiv hy₂ hy₁
    simpa [norm_sub_rev] using h1
  have hpow : dist y₁ y₂ ≤ D_diam ^ (1 - (α : ℝ)) * dist y₁ y₂ ^ (α : ℝ) := by
    by_cases h0 : dist y₁ y₂ = 0
    · rw [h0]; positivity
    · have hdpos : 0 < dist y₁ y₂ := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      have h1 : dist y₁ y₂ ^ (1 - (α : ℝ)) ≤ D_diam ^ (1 - (α : ℝ)) :=
        Real.rpow_le_rpow dist_nonneg (hdiam y₁ hy₁ y₂ hy₂) (sub_nonneg.mpr hα)
      have hsplit : dist y₁ y₂ ^ (1 - (α : ℝ)) * dist y₁ y₂ ^ (α : ℝ) = dist y₁ y₂ := by
        rw [← Real.rpow_add hdpos, sub_add_cancel, Real.rpow_one]
      calc dist y₁ y₂ = dist y₁ y₂ ^ (1 - (α : ℝ)) * dist y₁ y₂ ^ (α : ℝ) := hsplit.symm
        _ ≤ D_diam ^ (1 - (α : ℝ)) * dist y₁ y₂ ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg dist_nonneg _)
  calc dist (g y₁) (g y₂) ≤ L * dist y₁ y₂ := hlip
    _ ≤ L * (D_diam ^ (1 - (α : ℝ)) * dist y₁ y₂ ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow hL
    _ = (L * D_diam ^ (1 - (α : ℝ))) * dist y₁ y₂ ^ (α : ℝ) := by ring

/-- Specialization of `holderOnWith_of_norm_fderiv_le` to `closedBall 0 r` with exponent `1/2`. -/
lemma holderOnWith_closedBall_of_norm_fderiv_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {r : ℝ} (hr : 0 < r) {g : E → F}
    (hg : ∀ y ∈ closedBall (0 : E) r, DifferentiableAt ℝ g y)
    {L : ℝ} (hL : 0 ≤ L) (hderiv : ∀ y ∈ closedBall (0 : E) r, ‖fderiv ℝ g y‖ ≤ L) :
    HolderOnWith (L * (2 * r) ^ (1 / 2 : ℝ)).toNNReal weightedAlpha g (closedBall (0 : E) r) := by
  have h1 := holderOnWith_of_norm_fderiv_le (convex_closedBall (0 : E) r) hg hL
    (D_diam := 2 * r) (by linarith) hderiv (fun y₁ hy₁ y₂ hy₂ ↦ by
      rw [mem_closedBall, dist_zero_right] at hy₁ hy₂
      rw [dist_eq_norm]
      calc ‖y₁ - y₂‖ ≤ ‖y₁‖ + ‖y₂‖ := norm_sub_le y₁ y₂
        _ ≤ r + r := add_le_add hy₁ hy₂
        _ = 2 * r := by ring)
    (α := weightedAlpha) (le_of_lt weightedAlpha_lt_one)
  have hexp : (1 : ℝ) - (weightedAlpha : ℝ) = 1 / 2 := by
    have hw : (weightedAlpha : ℝ) = 1 / 2 := rfl
    rw [hw]; norm_num
  rwa [hexp] at h1

/-- `HolderOnWith` for the pointwise bilinear pairing `B (f y) (g y)` of bounded Hölder maps. -/
lemma holderOnWith_bilinear_apply {F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    {s : Set E} {α : ℝ≥0} (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    {f : E → F₁} {g : E → F₂} {Mf Mg Kf Kg : ℝ}
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) (hKf : 0 ≤ Kf) (hKg : 0 ≤ Kg)
    (hfM : ∀ y ∈ s, ‖f y‖ ≤ Mf) (hgM : ∀ y ∈ s, ‖g y‖ ≤ Mg)
    (hfH : HolderOnWith Kf.toNNReal α f s) (hgH : HolderOnWith Kg.toNNReal α g s) :
    HolderOnWith (‖B‖ * (Kf * Mg + Mf * Kg)).toNNReal α (fun y ↦ B (f y) (g y)) s := by
  have hCnn : 0 ≤ ‖B‖ * (Kf * Mg + Mf * Kg) := by positivity
  rw [holderOnWith_iff_dist_le] at hfH hgH ⊢
  intro y₁ hy₁ y₂ hy₂
  rw [Real.coe_toNNReal _ hCnn, dist_eq_norm]
  have h1 := hfH y₁ hy₁ y₂ hy₂
  have h2 := hgH y₁ hy₁ y₂ hy₂
  rw [Real.coe_toNNReal _ hKf, dist_eq_norm] at h1
  rw [Real.coe_toNNReal _ hKg, dist_eq_norm] at h2
  have hsplit : B (f y₁) (g y₁) - B (f y₂) (g y₂) =
      B (f y₁ - f y₂) (g y₁) + B (f y₂) (g y₁ - g y₂) := by
    simp only [map_sub, sub_apply]
    abel
  rw [hsplit]
  have hn1 : ‖B (f y₁ - f y₂) (g y₁)‖ ≤ ‖B‖ * (Kf * Mg) * dist y₁ y₂ ^ (α : ℝ) := by
    calc ‖B (f y₁ - f y₂) (g y₁)‖
        ≤ ‖B‖ * ‖f y₁ - f y₂‖ * ‖g y₁‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * (Kf * dist y₁ y₂ ^ (α : ℝ)) * Mg := by
          gcongr
          exact hgM y₁ hy₁
      _ = ‖B‖ * (Kf * Mg) * dist y₁ y₂ ^ (α : ℝ) := by ring
  have hn2 : ‖B (f y₂) (g y₁ - g y₂)‖ ≤ ‖B‖ * (Mf * Kg) * dist y₁ y₂ ^ (α : ℝ) := by
    calc ‖B (f y₂) (g y₁ - g y₂)‖
        ≤ ‖B‖ * ‖f y₂‖ * ‖g y₁ - g y₂‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * Mf * (Kg * dist y₁ y₂ ^ (α : ℝ)) := by
          gcongr
          exact hfM y₂ hy₂
      _ = ‖B‖ * (Mf * Kg) * dist y₁ y₂ ^ (α : ℝ) := by ring
  calc ‖B (f y₁ - f y₂) (g y₁) + B (f y₂) (g y₁ - g y₂)‖
      ≤ ‖B (f y₁ - f y₂) (g y₁)‖ + ‖B (f y₂) (g y₁ - g y₂)‖ := norm_add_le _ _
    _ ≤ ‖B‖ * (Kf * Mg) * dist y₁ y₂ ^ (α : ℝ) +
          ‖B‖ * (Mf * Kg) * dist y₁ y₂ ^ (α : ℝ) := add_le_add hn1 hn2
    _ = (‖B‖ * (Kf * Mg + Mf * Kg)) * dist y₁ y₂ ^ (α : ℝ) := by ring

/-- `HolderOnWith` for a finite sum of Hölder maps. -/
lemma holderOnWith_finset_sum {ι F : Type*} [NormedAddCommGroup F] {s : Set E} {α : ℝ≥0}
    (t : Finset ι) {f : ι → E → F} {K : ι → ℝ≥0}
    (hf : ∀ i ∈ t, HolderOnWith (K i) α (f i) s) :
    HolderOnWith (∑ i ∈ t, K i) α (fun y ↦ ∑ i ∈ t, f i y) s := by
  classical
  induction t using Finset.induction with
  | empty =>
    intro x _ y _
    simp
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha]
    intro x hx y hy
    simp only [Finset.sum_insert ha]
    calc edist (f a x + ∑ i ∈ t, f i x) (f a y + ∑ i ∈ t, f i y)
        ≤ edist (f a x) (f a y) + edist (∑ i ∈ t, f i x) (∑ i ∈ t, f i y) :=
          edist_add_add_le _ _ _ _
      _ ≤ (K a : ENNReal) * edist x y ^ (α : ℝ) +
            ((∑ i ∈ t, K i : ℝ≥0) : ENNReal) * edist x y ^ (α : ℝ) :=
          add_le_add (h1 x hx y hy) (h2 x hx y hy)
      _ = ((K a + ∑ i ∈ t, K i : ℝ≥0) : ENNReal) * edist x y ^ (α : ℝ) := by
          rw [ENNReal.coe_add, add_mul]

/-- Monotonicity of `HolderOnWith` in the constant. -/
lemma holderOnWith_mono_const' {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    {C₁ C₂ α : ℝ≥0} {f : X → Y} {s : Set X} (h : HolderOnWith C₁ α f s) (hC : C₁ ≤ C₂) :
    HolderOnWith C₂ α f s := fun x hx y hy ↦
  (h x hx y hy).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity))

end AuxHelpers

/-! ### Admissible Potentials, Chart Pullbacks, and the Linearized Operator -/

section LinearizedOperator

variable {n : ℕ} (D : SmoothStrictlyConvexDomain n)

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Blaschke metric `g_u(x) = (-u(x))⁻¹ • D²u(x)` associated to any potential `u : E → ℝ`. -/
def blaschkeMetricOf (u : E → ℝ) (x : E) : E →L[ℝ] E :=
  (-u x)⁻¹ • fderiv ℝ (∇ u) x

@[simp]
lemma blaschkeMetricOf_u₀ (x : E) : blaschkeMetricOf D.u₀ x = D.blaschkeMetric x := rfl

lemma isSymmetric_conj_symmetric {S A : E →L[ℝ] E} (hS : S.toLinearMap.IsSymmetric)
    (hA : A.toLinearMap.IsSymmetric) : (S ∘L A ∘L S).toLinearMap.IsSymmetric := by
  intro w₁ w₂
  change ⟪S (A (S w₁)), w₂⟫_ℝ = ⟪w₁, S (A (S w₂))⟫_ℝ
  have h1 := hS (A (S w₁)) w₂
  have h2 := hA (S w₁) (S w₂)
  have h3 := hS w₁ (A (S w₂))
  change ⟪S (A (S w₁)), w₂⟫_ℝ = ⟪A (S w₁), S w₂⟫_ℝ at h1
  change ⟪A (S w₁), S w₂⟫_ℝ = ⟪S w₁, A (S w₂)⟫_ℝ at h2
  change ⟪S w₁, A (S w₂)⟫_ℝ = ⟪w₁, S (A (S w₂))⟫_ℝ at h3
  rw [h1, h2, h3]

lemma gradient_add_apply {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y + g y) x = ∇ f x + ∇ g x := by
  have hd : HasFDerivAt (fun y ↦ f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  apply (InnerProductSpace.toDual ℝ E).injective
  ext w
  simp only [InnerProductSpace.toDual_apply_apply, inner_gradient_left, hd.fderiv, add_apply,
    inner_add_left]

lemma gradient_sub_apply {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y - g y) x = ∇ f x - ∇ g x := by
  have hd : HasFDerivAt (fun y ↦ f y - g y) (fderiv ℝ f x - fderiv ℝ g x) x :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  apply (InnerProductSpace.toDual ℝ E).injective
  ext w
  simp only [InnerProductSpace.toDual_apply_apply, inner_gradient_left, hd.fderiv, sub_apply,
    inner_sub_left]

lemma gradient_const_mul_apply {f : E → ℝ} {a : ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    ∇ (fun y ↦ a * f y) x = a • ∇ f x := by
  have hd : HasFDerivAt (fun y ↦ a * f y) (a • fderiv ℝ f x) x := hf.hasFDerivAt.const_mul a
  apply (InnerProductSpace.toDual ℝ E).injective
  ext w
  simp only [InnerProductSpace.toDual_apply_apply, inner_gradient_left, hd.fderiv, smul_apply,
    smul_eq_mul, inner_smul_left, RCLike.conj_to_real]

lemma hasFDerivAt_log_neg {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hpos : 0 < -f x) :
    HasFDerivAt (fun y ↦ Real.log (-f y)) (-((-f x)⁻¹ • fderiv ℝ f x)) x := by
  have h1 := (Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt x hf.hasFDerivAt.neg
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp [smul_eq_mul]

/-- Perturbed potential `u_v(x) = u₀(x) * exp(v(x))` for a weight `v : WeightedC2Alpha D r₀`. -/
def weightedPotential {r₀ : D.ChartRadius} (v : WeightedC2Alpha D r₀) (x : E) : ℝ :=
  D.u₀ x * Real.exp (v x)

lemma weightedPotential_apply {r₀ : D.ChartRadius} (v : WeightedC2Alpha D r₀) (x : E) :
    weightedPotential D v x = D.u₀ x * Real.exp (v x) := rfl

@[simp]
lemma weightedPotential_zero {r₀ : D.ChartRadius} (x : E) :
    weightedPotential D (0 : WeightedC2Alpha D r₀) x = D.u₀ x := by
  simp [weightedPotential]

lemma neg_weightedPotential_pos {r₀ : D.ChartRadius} (v : WeightedC2Alpha D r₀) {x : E}
    (hx : x ∈ D.domain) : 0 < -weightedPotential D v x := by
  rw [weightedPotential, ← neg_mul]
  exact mul_pos (D.neg_u₀_pos_of_mem hx) (Real.exp_pos _)

lemma contDiffOn_weightedPotential {r₀ : D.ChartRadius} (v : WeightedC2Alpha D r₀) :
    ContDiffOn ℝ 2 (weightedPotential D v) D.domain :=
  (D.contDiffOn_u₀.of_le (by simp)).mul (Real.contDiff_exp.comp_contDiffOn v.contDiffOn)

/-- Admissibility predicate for a weight `v : WeightedC2Alpha D r₀`: the Blaschke metric of
`u_v = u₀ e^v` is uniformly equivalent to the background Blaschke metric `g₀` on `D.domain`. -/
structure IsAdmissibleWeight (r₀ : D.ChartRadius) (v : WeightedC2Alpha D r₀) : Prop where
  /-- Uniform two-sided equivalence of `g_{u_v}` with `g₀` on `D.domain`. -/
  equiv : ∃ lam_g Lam_g : ℝ, 0 < lam_g ∧ lam_g ≤ Lam_g ∧
    ∀ x ∈ D.domain, ∀ w : E,
      lam_g * ⟪D.blaschkeMetric x w, w⟫_ℝ ≤
        ⟪blaschkeMetricOf (weightedPotential D v) x w, w⟫_ℝ ∧
      ⟪blaschkeMetricOf (weightedPotential D v) x w, w⟫_ℝ ≤
        Lam_g * ⟪D.blaschkeMetric x w, w⟫_ℝ

lemma isAdmissibleWeight_zero (r₀ : D.ChartRadius) :
    IsAdmissibleWeight D r₀ (0 : WeightedC2Alpha D r₀) := by
  refine ⟨1, 1, by norm_num, le_rfl, fun x _ w ↦ ?_⟩
  have heq : weightedPotential D (0 : WeightedC2Alpha D r₀) = D.u₀ :=
    funext (weightedPotential_zero D)
  rw [heq, blaschkeMetricOf_u₀, one_mul]
  exact ⟨le_rfl, le_rfl⟩

lemma isSymmetric_blaschkeMetricOf_weightedPotential {r₀ : D.ChartRadius}
    (v : WeightedC2Alpha D r₀) {x : E} (hx : x ∈ D.domain) :
    (blaschkeMetricOf (weightedPotential D v) x).toLinearMap.IsSymmetric := by
  have hC2 : ContDiffAt ℝ 2 (weightedPotential D v) x :=
    (contDiffOn_weightedPotential D v).contDiffAt (D.isOpen_domain.mem_nhds hx)
  have hS := isSymmetric_fderiv_gradient hC2
  intro w₁ w₂
  change ⟪((-weightedPotential D v x)⁻¹ • fderiv ℝ (∇ (weightedPotential D v)) x) w₁, w₂⟫_ℝ =
    ⟪w₁, ((-weightedPotential D v x)⁻¹ • fderiv ℝ (∇ (weightedPotential D v)) x) w₂⟫_ℝ
  simp only [smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  congr 1
  exact hS w₁ w₂

lemma posDef_blaschkeMetricOf_weightedPotential {r₀ : D.ChartRadius}
    {v : WeightedC2Alpha D r₀} (hv : IsAdmissibleWeight D r₀ v) {x : E} (hx : x ∈ D.domain) :
    ∀ w : E, w ≠ 0 → 0 < ⟪blaschkeMetricOf (weightedPotential D v) x w, w⟫_ℝ := by
  obtain ⟨lam_g, _, hlam, _, heq⟩ := hv.equiv
  intro w hw
  exact lt_of_lt_of_le (mul_pos hlam (D.posDef_blaschkeMetric hx w hw)) (heq x hx w).1

/-- Explicit formula for the Blaschke metric `g_{u_v}` in terms of `g₀`, `∇(log(-u₀))`, `∇v`,
and `D²v`. -/
lemma inner_blaschkeMetricOf_weightedPotential {r₀ : D.ChartRadius}
    (v : WeightedC2Alpha D r₀) {x : E} (hx : x ∈ D.domain) (w : E) :
    ⟪blaschkeMetricOf (weightedPotential D v) x w, w⟫_ℝ =
      ⟪D.blaschkeMetric x w, w⟫_ℝ -
        2 * ⟪∇ (fun y ↦ Real.log (-D.u₀ y)) x, w⟫_ℝ * ⟪∇ v x, w⟫_ℝ -
        ⟪∇ v x, w⟫_ℝ ^ 2 - ⟪fderiv ℝ (∇ v) x w, w⟫_ℝ := by
  have hu₀ : ContDiffAt ℝ 2 D.u₀ x :=
    (D.contDiffOn_u₀.contDiffAt (D.isOpen_domain.mem_nhds hx)).of_le (by simp)
  have hvC2 : ContDiffAt ℝ 2 v x := v.contDiffOn.contDiffAt (D.isOpen_domain.mem_nhds hx)
  have hu₀_neg : 0 < -D.u₀ x := D.neg_u₀_pos_of_mem hx
  have hu₀_ne : D.u₀ x ≠ 0 := by linarith
  have hexp_pos : 0 < Real.exp (v x) := Real.exp_pos _
  have hgrad_ev : ∇ (weightedPotential D v) =ᶠ[𝓝 x]
      fun y ↦ Real.exp (v y) • (∇ D.u₀ y + D.u₀ y • ∇ v y) := by
    filter_upwards [D.isOpen_domain.mem_nhds hx] with y hy
    have hu₀y : DifferentiableAt ℝ D.u₀ y :=
      (D.contDiffOn_u₀.contDiffAt (D.isOpen_domain.mem_nhds hy)).differentiableAt (by simp)
    have hvy : DifferentiableAt ℝ v y :=
      (v.contDiffOn.contDiffAt (D.isOpen_domain.mem_nhds hy)).differentiableAt (by norm_num)
    have hd : HasFDerivAt (weightedPotential D v)
        (Real.exp (v y) • (fderiv ℝ D.u₀ y + D.u₀ y • fderiv ℝ v y)) y := by
      have h1 := hu₀y.hasFDerivAt.mul (hvy.hasFDerivAt.exp)
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
      simp [smul_eq_mul]; ring
    apply (InnerProductSpace.toDual ℝ E).injective
    ext z
    simp only [InnerProductSpace.toDual_apply_apply, inner_gradient_left, hd.fderiv,
      smul_apply, add_apply, smul_eq_mul, inner_smul_left, inner_add_left, RCLike.conj_to_real]
  have hd_u₀ : DifferentiableAt ℝ D.u₀ x := hu₀.differentiableAt (by norm_num)
  have hd_v : DifferentiableAt ℝ v x := hvC2.differentiableAt (by norm_num)
  have hd_gu₀ : DifferentiableAt ℝ (∇ D.u₀) x :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp _
      (hu₀.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
  have hd_gv : DifferentiableAt ℝ (∇ v) x :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp _
      (hvC2.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
  have hd_inner : HasFDerivAt (fun y ↦ ∇ D.u₀ y + D.u₀ y • ∇ v y)
      (fderiv ℝ (∇ D.u₀) x + (fderiv ℝ D.u₀ x).smulRight (∇ v x) +
        D.u₀ x • fderiv ℝ (∇ v) x) x := by
    have h1 := hd_gu₀.hasFDerivAt.add (hd_u₀.hasFDerivAt.smul hd_gv.hasFDerivAt)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    abel
  have hd_full : HasFDerivAt (fun y ↦ Real.exp (v y) • (∇ D.u₀ y + D.u₀ y • ∇ v y))
      ((Real.exp (v x) • fderiv ℝ v x).smulRight (∇ D.u₀ x + D.u₀ x • ∇ v x) +
        Real.exp (v x) • (fderiv ℝ (∇ D.u₀) x + (fderiv ℝ D.u₀ x).smulRight (∇ v x) +
          D.u₀ x • fderiv ℝ (∇ v) x)) x :=
    (hd_v.hasFDerivAt.exp.smul hd_inner).congr_fderiv (ContinuousLinearMap.ext fun z ↦ by
      simp only [add_apply]; abel)
  have hhess : fderiv ℝ (∇ (weightedPotential D v)) x w =
      Real.exp (v x) • (⟪∇ v x, w⟫_ℝ • (∇ D.u₀ x + D.u₀ x • ∇ v x) +
        fderiv ℝ (∇ D.u₀) x w + ⟪∇ D.u₀ x, w⟫_ℝ • ∇ v x + D.u₀ x • fderiv ℝ (∇ v) x w) := by
    rw [hgrad_ev.fderiv_eq, hd_full.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, ← inner_gradient_left]
    module
  have hlog : ∇ (fun y ↦ Real.log (-D.u₀ y)) x = -((-D.u₀ x)⁻¹ • ∇ D.u₀ x) := by
    have hd := hasFDerivAt_log_neg hd_u₀ hu₀_neg
    apply (InnerProductSpace.toDual ℝ E).injective
    ext z
    simp only [InnerProductSpace.toDual_apply_apply, inner_gradient_left, hd.fderiv,
      neg_apply, smul_apply, smul_eq_mul, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
  rw [blaschkeMetricOf, smul_apply, hhess, smul_smul, weightedPotential]
  have hcoeff : (-(D.u₀ x * Real.exp (v x)))⁻¹ * Real.exp (v x) = (-D.u₀ x)⁻¹ := by
    field_simp [hu₀_ne, hexp_pos.ne']
  rw [hcoeff, inner_smul_left, RCLike.conj_to_real]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hlog, inner_neg_left]
  have hg₀ : ⟪D.blaschkeMetric x w, w⟫_ℝ = (-D.u₀ x)⁻¹ * ⟪fderiv ℝ (∇ D.u₀) x w, w⟫_ℝ := by
    rw [← blaschkeMetricOf_u₀, blaschkeMetricOf, smul_apply, inner_smul_left, RCLike.conj_to_real]
  rw [hg₀]
  have hdiv : (-D.u₀ x)⁻¹ * D.u₀ x = -1 := by field_simp [hu₀_ne]
  have h1 : (-D.u₀ x)⁻¹ * (D.u₀ x * ⟪fderiv ℝ (∇ v) x w, w⟫_ℝ) = -⟪fderiv ℝ (∇ v) x w, w⟫_ℝ := by
    rw [← mul_assoc, hdiv, neg_one_mul]
  have h2 : (-D.u₀ x)⁻¹ * (⟪∇ v x, w⟫_ℝ * (D.u₀ x * ⟪∇ v x, w⟫_ℝ)) = -(⟪∇ v x, w⟫_ℝ ^ 2) := by
    calc (-D.u₀ x)⁻¹ * (⟪∇ v x, w⟫_ℝ * (D.u₀ x * ⟪∇ v x, w⟫_ℝ))
        = ((-D.u₀ x)⁻¹ * D.u₀ x) * ⟪∇ v x, w⟫_ℝ ^ 2 := by ring
      _ = -(⟪∇ v x, w⟫_ℝ ^ 2) := by rw [hdiv, neg_one_mul]
  rw [mul_add, mul_add, mul_add, mul_add, mul_add, h1, h2]
  ring

/-- Background log-gradient in a Blaschke chart: `H₀(x₀, y) = ∇_y(log(-u₀ ∘ chartMap x₀))(y)`. -/
def chartLogGrad₀ (x₀ y : E) : E :=
  ∇ (fun z ↦ Real.log (-D.u₀ (D.chartMap x₀ z))) y

lemma chartLogGrad₀_eq_chartInvSqrt {x₀ y : E} (hx₀ : x₀ ∈ D.domain)
    (hy : D.chartMap x₀ y ∈ D.domain) :
    chartLogGrad₀ D x₀ y =
      D.chartInvSqrt x₀ (∇ (fun x ↦ Real.log (-D.u₀ x)) (D.chartMap x₀ y)) := by
  have hS := isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
    (D.posDef_blaschkeMetric hx₀)
  have hdu₀ : DifferentiableAt ℝ D.u₀ (D.chartMap x₀ y) :=
    (D.contDiffOn_u₀.contDiffAt (D.isOpen_domain.mem_nhds hy)).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fun x ↦ Real.log (-D.u₀ x)) (D.chartMap x₀ y) :=
    (hasFDerivAt_log_neg hdu₀ (D.neg_u₀_pos_of_mem hy)).differentiableAt
  exact gradient_comp_affine_apply hS hd

lemma norm_chartLogGrad₀_le {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    {x₀ y : E} (hx₀ : x₀ ∈ D.domain) (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) :
    ‖chartLogGrad₀ D x₀ y‖ ≤ Real.sqrt 2 := by
  set x₁ := D.chartMap x₀ y
  have hx₁ : x₁ ∈ D.domain := r₀.mapsTo x₀ hx₀ hy
  rw [chartLogGrad₀_eq_chartInvSqrt D hx₀ hx₁]
  set w := ∇ (fun x ↦ Real.log (-D.u₀ x)) x₁
  have hw_lt : ‖D.chartInvSqrt x₁ w‖ < 1 :=
    D.norm_posDefInvSqrt_blaschkeMetric_gradient_log_lt_one hx₁
  have hS₀ := isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
    (D.posDef_blaschkeMetric hx₀)
  have hS₁ := isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₁)
    (D.posDef_blaschkeMetric hx₁)
  have hSU₁ : IsUnit (D.chartInvSqrt x₁) :=
    isUnit_of_forall_inner_pos (posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₁)
      (D.posDef_blaschkeMetric hx₁))
  have hInvSym₁ := isSymmetric_ringInverse hS₁ hSU₁
  have hinner : ∀ v : E, ⟪D.chartInvSqrt x₀ w, v⟫_ℝ =
      ⟪D.chartInvSqrt x₁ w, Ring.inverse (D.chartInvSqrt x₁) (D.chartInvSqrt x₀ v)⟫_ℝ := fun v ↦ by
    have h1 := hS₀ w v
    change ⟪D.chartInvSqrt x₀ w, v⟫_ℝ = ⟪w, D.chartInvSqrt x₀ v⟫_ℝ at h1
    have h2 := hInvSym₁ (D.chartInvSqrt x₀ v) (D.chartInvSqrt x₁ w)
    change ⟪Ring.inverse (D.chartInvSqrt x₁) (D.chartInvSqrt x₀ v), D.chartInvSqrt x₁ w⟫_ℝ =
      ⟪D.chartInvSqrt x₀ v, Ring.inverse (D.chartInvSqrt x₁) (D.chartInvSqrt x₁ w)⟫_ℝ at h2
    have hL : Ring.inverse (D.chartInvSqrt x₁) (D.chartInvSqrt x₁ w) = w := by
      simpa [ContinuousLinearMap.comp_apply] using
        DFunLike.congr_fun (ringInverse_comp_self' hSU₁) w
    rw [h1, real_inner_comm (Ring.inverse (D.chartInvSqrt x₁) (D.chartInvSqrt x₀ v)), h2, hL,
      real_inner_comm]
  by_cases h0 : D.chartInvSqrt x₀ w = 0
  · rw [h0, norm_zero]; positivity
  · have hpos : 0 < ‖D.chartInvSqrt x₀ w‖ := norm_pos_iff.mpr h0
    have hsq : ‖D.chartInvSqrt x₀ w‖ ^ 2 ≤ Real.sqrt 2 * ‖D.chartInvSqrt x₀ w‖ := by
      rw [← real_inner_self_eq_norm_sq, hinner]
      calc ⟪D.chartInvSqrt x₁ w,
            Ring.inverse (D.chartInvSqrt x₁) (D.chartInvSqrt x₀ (D.chartInvSqrt x₀ w))⟫_ℝ
          ≤ ‖D.chartInvSqrt x₁ w‖ *
              ‖Ring.inverse (D.chartInvSqrt x₁) (D.chartInvSqrt x₀ (D.chartInvSqrt x₀ w))‖ :=
            real_inner_le_norm _ _
        _ ≤ 1 * (Real.sqrt 2 * ‖D.chartInvSqrt x₀ w‖) :=
            mul_le_mul hw_lt.le (D.norm_ringInverse_chartInvSqrt_comp_le hr₀ hx₀ hy _)
              (norm_nonneg _) zero_le_one
        _ = Real.sqrt 2 * ‖D.chartInvSqrt x₀ w‖ := one_mul _
    nlinarith

lemma fderiv_chartLogGrad₀_eq {r₀ : D.ChartRadius} {x₀ y : E} (hx₀ : x₀ ∈ D.domain)
    (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) (v : E) :
    fderiv ℝ (chartLogGrad₀ D x₀) y v =
      -(D.pulledBackMetric x₀ y v + ⟪chartLogGrad₀ D x₀ y, v⟫_ℝ • chartLogGrad₀ D x₀ y) := by
  have hU_open : IsOpen (D.chartMap x₀ ⁻¹' D.domain) :=
    D.isOpen_domain.preimage (D.contDiff_chartMap x₀).continuous
  have hy_mem : y ∈ D.chartMap x₀ ⁻¹' D.domain := r₀.mapsTo x₀ hx₀ hy
  let U := D.chartMap x₀ ⁻¹' D.domain
  let u_c : E → ℝ := fun z ↦ D.u₀ (D.chartMap x₀ z)
  have hu_c : ContDiffOn ℝ ∞ u_c U :=
    D.contDiffOn_u₀.comp (D.contDiff_chartMap x₀).contDiffOn (fun _ hz ↦ hz)
  have hH_ev : chartLogGrad₀ D x₀ =ᶠ[𝓝 y] fun z ↦ -((-u_c z)⁻¹ • ∇ u_c z) := by
    filter_upwards [hU_open.mem_nhds hy_mem] with z hz
    have hdu : DifferentiableAt ℝ u_c z :=
      (hu_c.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)
    have hd := hasFDerivAt_log_neg hdu (D.neg_u₀_pos_of_mem hz)
    apply (InnerProductSpace.toDual ℝ E).injective
    ext w
    change ⟪∇ (fun t ↦ Real.log (-u_c t)) z, w⟫_ℝ = ⟪-((-u_c z)⁻¹ • ∇ u_c z), w⟫_ℝ
    simp only [inner_gradient_left, hd.fderiv, neg_apply, smul_apply, smul_eq_mul,
      inner_neg_left, inner_smul_left, RCLike.conj_to_real]
  have hu_at : ContDiffAt ℝ 2 u_c y := (hu_c.contDiffAt (hU_open.mem_nhds hy_mem)).of_le (by simp)
  have hdu : DifferentiableAt ℝ u_c y := hu_at.differentiableAt (by norm_num)
  have hdg : DifferentiableAt ℝ (∇ u_c) y :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp _
      (hu_at.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
  have hneg : 0 < -u_c y := D.neg_u₀_pos_of_mem hy_mem
  have hd_inv : HasFDerivAt (fun z ↦ (-u_c z)⁻¹) (((-u_c y) ^ 2)⁻¹ • fderiv ℝ u_c y) y := by
    have h1 := (hasDerivAt_inv hneg.ne').comp_hasFDerivAt y hdu.hasFDerivAt.neg
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp
  have hd_prod : HasFDerivAt (fun z ↦ -((-u_c z)⁻¹ • ∇ u_c z))
      (-((((-u_c y) ^ 2)⁻¹ • fderiv ℝ u_c y).smulRight (∇ u_c y) +
        (-u_c y)⁻¹ • fderiv ℝ (∇ u_c) y)) y :=
    (hd_inv.smul hdg.hasFDerivAt).neg.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
      simp only [neg_apply, add_apply]; abel)
  rw [hH_ev.fderiv_eq, hd_prod.fderiv]
  simp only [neg_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ← inner_gradient_left]
  have hS := isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
    (D.posDef_blaschkeMetric hx₀)
  have hH_y : chartLogGrad₀ D x₀ y = -((-u_c y)⁻¹ • ∇ u_c y) := hH_ev.eq_of_nhds
  have hmetric : (-u_c y)⁻¹ • fderiv ℝ (∇ u_c) y v = D.pulledBackMetric x₀ y v := by
    have hu₀_at : ContDiffAt ℝ 2 D.u₀ (D.chartMap x₀ y) :=
      (D.contDiffOn_u₀.contDiffAt (D.isOpen_domain.mem_nhds hy_mem)).of_le (by simp)
    have hfg := fderiv_gradient_comp_affine_apply hS hu₀_at
    change (-D.u₀ (D.chartMap x₀ y))⁻¹ •
      fderiv ℝ (∇ (fun z ↦ D.u₀ (x₀ + posDefInvSqrt (D.blaschkeMetric x₀) z))) y v = _
    rw [hfg]
    change (-D.u₀ (D.chartMap x₀ y))⁻¹ •
        D.chartInvSqrt x₀ (fderiv ℝ (∇ D.u₀) (D.chartMap x₀ y) (D.chartInvSqrt x₀ v)) =
      D.chartInvSqrt x₀ (D.blaschkeMetric (D.chartMap x₀ y) (D.chartInvSqrt x₀ v))
    rw [← blaschkeMetricOf_u₀, blaschkeMetricOf, smul_apply, map_smul]
  rw [hmetric, hH_y]
  simp only [inner_neg_left, inner_smul_left, RCLike.conj_to_real, smul_neg, smul_smul,
    smul_eq_mul, neg_mul]
  have hinv_sq : ((-u_c y) ^ 2)⁻¹ * ⟪∇ u_c y, v⟫_ℝ = (-u_c y)⁻¹ * ⟪∇ u_c y, v⟫_ℝ * (-u_c y)⁻¹ := by
    rw [sq, mul_inv]; ring
  rw [hinv_sq, add_comm]
  simp only [neg_smul, neg_neg]

lemma isSymmetric_pulledBackMetric {r₀ : D.ChartRadius} {x₀ y : E} (hx₀ : x₀ ∈ D.domain)
    (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) :
    (D.pulledBackMetric x₀ y).toLinearMap.IsSymmetric :=
  isSymmetric_conj_symmetric
    (isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀) (D.posDef_blaschkeMetric hx₀))
    (D.isSymmetric_blaschkeMetric (r₀.mapsTo x₀ hx₀ hy))

lemma norm_fderiv_chartLogGrad₀_le {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    {x₀ y : E} (hx₀ : x₀ ∈ D.domain) (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) :
    ‖fderiv ℝ (chartLogGrad₀ D x₀) y‖ ≤ 4 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  rw [fderiv_chartLogGrad₀_eq D hx₀ hy v, norm_neg]
  have hG_norm : ‖D.pulledBackMetric x₀ y‖ ≤ 2 := by
    refine norm_le_of_isSymmetric_of_inner_le (isSymmetric_pulledBackMetric D hx₀ hy)
      (by norm_num) fun w ↦ ?_
    have hell := hr₀.elliptic x₀ hx₀ y hy w
    rw [abs_of_nonneg (by linarith [sq_nonneg ‖w‖] : 0 ≤ ⟪D.pulledBackMetric x₀ y w, w⟫_ℝ)]
    exact hell.2
  have hH_norm : ‖chartLogGrad₀ D x₀ y‖ ≤ Real.sqrt 2 := norm_chartLogGrad₀_le D hr₀ hx₀ hy
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hterm : Real.sqrt 2 * ‖v‖ * Real.sqrt 2 = 2 * ‖v‖ := by
    calc Real.sqrt 2 * ‖v‖ * Real.sqrt 2 = (Real.sqrt 2 * Real.sqrt 2) * ‖v‖ := by ring
      _ = 2 * ‖v‖ := by rw [hsq2]
  calc ‖D.pulledBackMetric x₀ y v + ⟪chartLogGrad₀ D x₀ y, v⟫_ℝ • chartLogGrad₀ D x₀ y‖
      ≤ ‖D.pulledBackMetric x₀ y v‖ + ‖⟪chartLogGrad₀ D x₀ y, v⟫_ℝ • chartLogGrad₀ D x₀ y‖ :=
        norm_add_le _ _
    _ ≤ ‖D.pulledBackMetric x₀ y‖ * ‖v‖ +
          ‖chartLogGrad₀ D x₀ y‖ * ‖v‖ * ‖chartLogGrad₀ D x₀ y‖ := by
        gcongr
        · exact (D.pulledBackMetric x₀ y).le_opNorm v
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    _ ≤ 2 * ‖v‖ + Real.sqrt 2 * ‖v‖ * Real.sqrt 2 := by gcongr
    _ = 4 * ‖v‖ := by linarith [hterm]

/-- Pulled-back Blaschke metric of `u_v = u₀ e^v` in the chart centered at `x₀`. -/
def pulledBackMetricOf {r₀ : D.ChartRadius} (v : WeightedC2Alpha D r₀) (x₀ y : E) : E →L[ℝ] E :=
  D.chartInvSqrt x₀ ∘L blaschkeMetricOf (weightedPotential D v) (D.chartMap x₀ y) ∘L
    D.chartInvSqrt x₀

lemma isSymmetric_pulledBackMetricOf {r₀ : D.ChartRadius} (v : WeightedC2Alpha D r₀)
    {x₀ y : E} (hx₀ : x₀ ∈ D.domain) (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) :
    (pulledBackMetricOf D v x₀ y).toLinearMap.IsSymmetric :=
  isSymmetric_conj_symmetric
    (isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀) (D.posDef_blaschkeMetric hx₀))
    (isSymmetric_blaschkeMetricOf_weightedPotential D v (r₀.mapsTo x₀ hx₀ hy))

/-- Chart expression of `pulledBackMetricOf D v x₀ y` in terms of `G₀`, `H₀`, `∇V`, and `D²V`. -/
lemma pulledBackMetricOf_apply {r₀ : D.ChartRadius} (v : WeightedC2Alpha D r₀)
    {x₀ y : E} (hx₀ : x₀ ∈ D.domain) (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) (w : E) :
    pulledBackMetricOf D v x₀ y w =
      D.pulledBackMetric x₀ y w -
        ⟪chartLogGrad₀ D x₀ y, w⟫_ℝ • ∇ (v ∘ D.chartMap x₀) y -
        ⟪∇ (v ∘ D.chartMap x₀) y, w⟫_ℝ • chartLogGrad₀ D x₀ y -
        ⟪∇ (v ∘ D.chartMap x₀) y, w⟫_ℝ • ∇ (v ∘ D.chartMap x₀) y -
        fderiv ℝ (∇ (v ∘ D.chartMap x₀)) y w := by
  have hx₁ : D.chartMap x₀ y ∈ D.domain := r₀.mapsTo x₀ hx₀ hy
  have hS₀ := isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
    (D.posDef_blaschkeMetric hx₀)
  suffices hquad : ∀ z : E, ⟪pulledBackMetricOf D v x₀ y z, z⟫_ℝ =
      ⟪D.pulledBackMetric x₀ y z -
        ⟪chartLogGrad₀ D x₀ y, z⟫_ℝ • ∇ (v ∘ D.chartMap x₀) y -
        ⟪∇ (v ∘ D.chartMap x₀) y, z⟫_ℝ • chartLogGrad₀ D x₀ y -
        ⟪∇ (v ∘ D.chartMap x₀) y, z⟫_ℝ • ∇ (v ∘ D.chartMap x₀) y -
        fderiv ℝ (∇ (v ∘ D.chartMap x₀)) y z, z⟫_ℝ by
    set H := chartLogGrad₀ D x₀ y
    set gV := ∇ (v ∘ D.chartMap x₀) y
    let R : E →L[ℝ] E :=
      D.pulledBackMetric x₀ y -
        (InnerProductSpace.toDual ℝ E H).smulRight gV -
        (InnerProductSpace.toDual ℝ E gV).smulRight H -
        (InnerProductSpace.toDual ℝ E gV).smulRight gV -
        fderiv ℝ (∇ (v ∘ D.chartMap x₀)) y
    have hLsym := isSymmetric_pulledBackMetricOf D v hx₀ hy
    have hRsym : R.toLinearMap.IsSymmetric := by
      intro w₁ w₂
      have hGsym := isSymmetric_pulledBackMetric D hx₀ hy
      have hVsym := isSymmetric_fderiv_gradient (v.contDiffAt_chart hx₀ hy)
      change ⟪R w₁, w₂⟫_ℝ = ⟪w₁, R w₂⟫_ℝ
      simp only [R, sub_apply, ContinuousLinearMap.smulRight_apply,
        InnerProductSpace.toDual_apply_apply, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hG := hGsym w₁ w₂
      have hV := hVsym w₁ w₂
      change ⟪D.pulledBackMetric x₀ y w₁, w₂⟫_ℝ = ⟪w₁, D.pulledBackMetric x₀ y w₂⟫_ℝ at hG
      change ⟪fderiv ℝ (∇ (v ∘ D.chartMap x₀)) y w₁, w₂⟫_ℝ =
        ⟪w₁, fderiv ℝ (∇ (v ∘ D.chartMap x₀)) y w₂⟫_ℝ at hV
      rw [hG, hV, real_inner_comm w₁ H, real_inner_comm w₁ gV]
      ring
    have hdiff_zero : pulledBackMetricOf D v x₀ y - R = 0 := by
      have hsym : (pulledBackMetricOf D v x₀ y - R).toLinearMap.IsSymmetric := hLsym.sub hRsym
      have hnorm : ‖pulledBackMetricOf D v x₀ y - R‖ ≤ 0 := by
        refine norm_le_of_isSymmetric_of_inner_le hsym le_rfl fun z ↦ ?_
        have hRz : R z = D.pulledBackMetric x₀ y z - ⟪H, z⟫_ℝ • gV - ⟪gV, z⟫_ℝ • H -
            ⟪gV, z⟫_ℝ • gV - fderiv ℝ (∇ (v ∘ D.chartMap x₀)) y z := by
          simp [R]
        rw [sub_apply, inner_sub_left, hRz, hquad z, sub_self, abs_zero, zero_mul]
      exact norm_le_zero_iff.mp hnorm
    have := DFunLike.congr_fun (sub_eq_zero.mp hdiff_zero) w
    simpa [R, H, gV] using this
  intro z
  have hv_at : ContDiffAt ℝ 2 v (D.chartMap x₀ y) :=
    v.contDiffOn.contDiffAt (D.isOpen_domain.mem_nhds hx₁)
  have h1 : ⟪pulledBackMetricOf D v x₀ y z, z⟫_ℝ =
      ⟪blaschkeMetricOf (weightedPotential D v) (D.chartMap x₀ y) (D.chartInvSqrt x₀ z),
        D.chartInvSqrt x₀ z⟫_ℝ :=
    hS₀ (blaschkeMetricOf (weightedPotential D v) (D.chartMap x₀ y) (D.chartInvSqrt x₀ z)) z
  have h2 : ⟪D.pulledBackMetric x₀ y z, z⟫_ℝ =
      ⟪D.blaschkeMetric (D.chartMap x₀ y) (D.chartInvSqrt x₀ z), D.chartInvSqrt x₀ z⟫_ℝ :=
    hS₀ (D.blaschkeMetric (D.chartMap x₀ y) (D.chartInvSqrt x₀ z)) z
  have h3 : ⟪chartLogGrad₀ D x₀ y, z⟫_ℝ =
      ⟪∇ (fun x ↦ Real.log (-D.u₀ x)) (D.chartMap x₀ y), D.chartInvSqrt x₀ z⟫_ℝ := by
    rw [chartLogGrad₀_eq_chartInvSqrt D hx₀ hx₁]
    exact hS₀ _ z
  have h4 : ⟪∇ (v ∘ D.chartMap x₀) y, z⟫_ℝ = ⟪∇ v (D.chartMap x₀ y), D.chartInvSqrt x₀ z⟫_ℝ := by
    have hg : ∇ (v ∘ D.chartMap x₀) y = D.chartInvSqrt x₀ (∇ v (D.chartMap x₀ y)) :=
      gradient_comp_affine_apply hS₀ (hv_at.differentiableAt (by norm_num))
    rw [hg]
    exact hS₀ _ z
  have h5 : ⟪fderiv ℝ (∇ (v ∘ D.chartMap x₀)) y z, z⟫_ℝ =
      ⟪fderiv ℝ (∇ v) (D.chartMap x₀ y) (D.chartInvSqrt x₀ z), D.chartInvSqrt x₀ z⟫_ℝ := by
    have hfg : fderiv ℝ (∇ (v ∘ D.chartMap x₀)) y =
        D.chartInvSqrt x₀ ∘L fderiv ℝ (∇ v) (D.chartMap x₀ y) ∘L D.chartInvSqrt x₀ :=
      fderiv_gradient_comp_affine_apply hS₀ hv_at
    rw [hfg]
    exact hS₀ _ z
  rw [h1, inner_blaschkeMetricOf_weightedPotential D v hx₁ (D.chartInvSqrt x₀ z)]
  simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  rw [h2, h3, h4, h5]
  ring

/-- Openness of the admissible set in `WeightedC2Alpha D r₀`: if `v₀` is admissible, every
sufficiently close `v` in `WeightedC2Alpha D r₀` is also admissible. -/
theorem isOpen_admissibleWeight {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀) :
    IsOpen {v : WeightedC2Alpha D r₀ | IsAdmissibleWeight D r₀ v} := by
  rw [Metric.isOpen_iff]
  intro v₀ hv₀
  obtain ⟨lam_g, Lam_g, hlam, hLam, heq⟩ := hv₀.equiv
  set M_v := ‖v₀‖
  have hMv : 0 ≤ M_v := norm_nonneg v₀
  set δ : ℝ := min 1 (lam_g / (2 * (2 * Real.sqrt 2 + 2 * M_v + 2)))
  have hden : 0 < 2 * (2 * Real.sqrt 2 + 2 * M_v + 2) := by positivity
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hlam hden)
  refine ⟨δ, hδ, fun v hv_ball ↦ ?_⟩
  have hv_dist : ‖v - v₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hv_ball
  refine ⟨lam_g / 2, Lam_g + lam_g / 2, half_pos hlam, by linarith, fun x hx w ↦ ?_⟩
  have hS := isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx)
    (D.posDef_blaschkeMetric hx)
  have hSU : IsUnit (D.chartInvSqrt x) :=
    isUnit_of_forall_inner_pos (posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx)
      (D.posDef_blaschkeMetric hx))
  set z := Ring.inverse (D.chartInvSqrt x) w
  have hw_eq : D.chartInvSqrt x z = w := by
    simpa [z, ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun (self_comp_ringInverse' hSU) w
  have hg₀_eq : ⟪D.blaschkeMetric x w, w⟫_ℝ = ‖z‖ ^ 2 := by
    rw [← hw_eq]
    exact inner_self_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx) (D.posDef_blaschkeMetric hx) z
  have hgu_eq : ∀ u : WeightedC2Alpha D r₀,
      ⟪blaschkeMetricOf (weightedPotential D u) x w, w⟫_ℝ =
        ⟪pulledBackMetricOf D u x 0 z, z⟫_ℝ := fun u ↦ by
    rw [← hw_eq]
    have hs := hS (blaschkeMetricOf (weightedPotential D u) x (D.chartInvSqrt x z)) z
    change ⟪D.chartInvSqrt x (blaschkeMetricOf (weightedPotential D u) x (D.chartInvSqrt x z)),
        z⟫_ℝ =
      ⟪blaschkeMetricOf (weightedPotential D u) x (D.chartInvSqrt x z),
        D.chartInvSqrt x z⟫_ℝ at hs
    rw [← hs]
    simp [pulledBackMetricOf, D.chartMap_zero]
  have h0mem : (0 : E) ∈ closedBall (0 : E) (2 * r₀.val) :=
    mem_closedBall_self (by linarith [r₀.pos])
  have h0mem1 : (0 : E) ∈ closedBall (0 : E) r₀.val := mem_closedBall_self r₀.pos.le
  have hdiff : |⟪pulledBackMetricOf D v x 0 z, z⟫_ℝ - ⟪pulledBackMetricOf D v₀ x 0 z, z⟫_ℝ| ≤
      (lam_g / 2) * ‖z‖ ^ 2 := by
    rw [pulledBackMetricOf_apply D v hx h0mem z, pulledBackMetricOf_apply D v₀ hx h0mem z]
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    set H := chartLogGrad₀ D x 0
    set g1 := ∇ (v ∘ D.chartMap x) 0
    set g0 := ∇ (v₀ ∘ D.chartMap x) 0
    set D2 := fderiv ℝ (∇ (v ∘ D.chartMap x)) 0
    set D20 := fderiv ℝ (∇ (v₀ ∘ D.chartMap x)) 0
    have hH : ‖H‖ ≤ Real.sqrt 2 := norm_chartLogGrad₀_le D hr₀ hx h0mem
    have hg0 : ‖g0‖ ≤ M_v := by
      have := (v₀.chart_bounds_le_norm hx).2.1 0 h0mem1
      simpa [g0, gradient, LinearIsometryEquiv.norm_map] using this
    have hg_sub : ‖g1 - g0‖ ≤ ‖v - v₀‖ := by
      have hsub : ∇ ((v - v₀ : WeightedC2Alpha D r₀).toFun ∘ D.chartMap x) 0 = g1 - g0 := by
        exact gradient_sub_apply ((v.contDiffAt_chart hx h0mem).differentiableAt (by norm_num))
          ((v₀.contDiffAt_chart hx h0mem).differentiableAt (by norm_num))
      rw [← hsub]
      have := ((v - v₀).chart_bounds_le_norm hx).2.1 0 h0mem1
      simpa [gradient, LinearIsometryEquiv.norm_map] using this
    have hg1 : ‖g1‖ ≤ M_v + δ := by
      calc ‖g1‖ = ‖(g1 - g0) + g0‖ := by abel_nf
        _ ≤ ‖g1 - g0‖ + ‖g0‖ := norm_add_le _ _
        _ ≤ ‖v - v₀‖ + M_v := add_le_add hg_sub hg0
        _ ≤ M_v + δ := by linarith
    have hD2_sub : ‖D2 - D20‖ ≤ ‖v - v₀‖ := by
      have hsub : fderiv ℝ (∇ ((v - v₀ : WeightedC2Alpha D r₀).toFun ∘ D.chartMap x)) 0 =
          D2 - D20 := by
        have heq_g : ∇ ((v - v₀ : WeightedC2Alpha D r₀).toFun ∘ D.chartMap x) =ᶠ[𝓝 (0 : E)]
            fun y ↦ ∇ (v ∘ D.chartMap x) y - ∇ (v₀ ∘ D.chartMap x) y := by
          filter_upwards [closedBall_mem_nhds (0 : E) (by linarith [r₀.pos] : 0 < 2 * r₀.val)]
            with y hy
          exact gradient_sub_apply ((v.contDiffAt_chart hx hy).differentiableAt (by norm_num))
            ((v₀.contDiffAt_chart hx hy).differentiableAt (by norm_num))
        rw [heq_g.fderiv_eq]
        have hd1 : DifferentiableAt ℝ (∇ (v ∘ D.chartMap x)) 0 :=
          ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp _
            ((v.contDiffAt_chart hx h0mem).fderiv_right (m := 1) (by norm_num))).differentiableAt
              (by norm_num)
        have hd0 : DifferentiableAt ℝ (∇ (v₀ ∘ D.chartMap x)) 0 :=
          ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp _
            ((v₀.contDiffAt_chart hx h0mem).fderiv_right (m := 1) (by norm_num))).differentiableAt
              (by norm_num)
        exact (hd1.hasFDerivAt.sub hd0.hasFDerivAt).fderiv
      rw [← hsub, ← norm_fderiv_fderiv_eq_norm_fderiv_gradient ((v - v₀).contDiffAt_chart hx h0mem),
        ← norm_iteratedFDeriv_two_eq_norm_fderiv_fderiv]
      exact ((v - v₀).chart_bounds_le_norm hx).2.2.1 0 h0mem1
    have hring :
        (⟪D.pulledBackMetric x 0 z, z⟫_ℝ - ⟪H, z⟫_ℝ * ⟪g1, z⟫_ℝ - ⟪g1, z⟫_ℝ * ⟪H, z⟫_ℝ -
            ⟪g1, z⟫_ℝ * ⟪g1, z⟫_ℝ - ⟪D2 z, z⟫_ℝ) -
        (⟪D.pulledBackMetric x 0 z, z⟫_ℝ - ⟪H, z⟫_ℝ * ⟪g0, z⟫_ℝ - ⟪g0, z⟫_ℝ * ⟪H, z⟫_ℝ -
            ⟪g0, z⟫_ℝ * ⟪g0, z⟫_ℝ - ⟪D20 z, z⟫_ℝ) =
        -(2 * ⟪H, z⟫_ℝ * ⟪g1 - g0, z⟫_ℝ + ⟪g1 + g0, z⟫_ℝ * ⟪g1 - g0, z⟫_ℝ +
          ⟪(D2 - D20) z, z⟫_ℝ) := by
      simp only [inner_sub_left, inner_add_left, sub_apply]
      ring
    rw [hring, abs_neg]
    have h1 : |2 * ⟪H, z⟫_ℝ * ⟪g1 - g0, z⟫_ℝ| ≤ 2 * Real.sqrt 2 * δ * ‖z‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * |⟪H, z⟫_ℝ| * |⟪g1 - g0, z⟫_ℝ|
          ≤ 2 * (‖H‖ * ‖z‖) * (‖g1 - g0‖ * ‖z‖) := by
            gcongr <;> exact abs_real_inner_le_norm _ _
        _ ≤ 2 * (Real.sqrt 2 * ‖z‖) * (δ * ‖z‖) := by gcongr; exact hg_sub.trans hv_dist.le
        _ = 2 * Real.sqrt 2 * δ * ‖z‖ ^ 2 := by ring
    have h2 : |⟪g1 + g0, z⟫_ℝ * ⟪g1 - g0, z⟫_ℝ| ≤ (2 * M_v + 1) * δ * ‖z‖ ^ 2 := by
      rw [abs_mul]
      have hsum : ‖g1 + g0‖ ≤ 2 * M_v + 1 := by
        have hδ1 : δ ≤ 1 := min_le_left _ _
        calc ‖g1 + g0‖ ≤ ‖g1‖ + ‖g0‖ := norm_add_le _ _
          _ ≤ (M_v + δ) + M_v := add_le_add hg1 hg0
          _ ≤ 2 * M_v + 1 := by linarith
      calc |⟪g1 + g0, z⟫_ℝ| * |⟪g1 - g0, z⟫_ℝ|
          ≤ (‖g1 + g0‖ * ‖z‖) * (‖g1 - g0‖ * ‖z‖) := by
            gcongr <;> exact abs_real_inner_le_norm _ _
        _ ≤ ((2 * M_v + 1) * ‖z‖) * (δ * ‖z‖) := by gcongr; exact hg_sub.trans hv_dist.le
        _ = (2 * M_v + 1) * δ * ‖z‖ ^ 2 := by ring
    have h3 : |⟪(D2 - D20) z, z⟫_ℝ| ≤ δ * ‖z‖ ^ 2 := by
      calc |⟪(D2 - D20) z, z⟫_ℝ|
          ≤ ‖(D2 - D20) z‖ * ‖z‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖D2 - D20‖ * ‖z‖) * ‖z‖ := by gcongr; exact (D2 - D20).le_opNorm z
        _ ≤ (δ * ‖z‖) * ‖z‖ := by gcongr; exact hD2_sub.trans hv_dist.le
        _ = δ * ‖z‖ ^ 2 := by ring
    have hδ_le : δ * (2 * Real.sqrt 2 + 2 * M_v + 2) ≤ lam_g / 2 := by
      have h := min_le_right 1 (lam_g / (2 * (2 * Real.sqrt 2 + 2 * M_v + 2)))
      have hmul := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2 * Real.sqrt 2 + 2 * M_v + 2)
      have hsimp : lam_g / (2 * (2 * Real.sqrt 2 + 2 * M_v + 2)) *
          (2 * Real.sqrt 2 + 2 * M_v + 2) = lam_g / 2 := by
        field_simp [hden.ne']
      linarith
    have htot := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
    have hcoef : 2 * Real.sqrt 2 * δ * ‖z‖ ^ 2 + (2 * M_v + 1) * δ * ‖z‖ ^ 2 + δ * ‖z‖ ^ 2 =
        (δ * (2 * Real.sqrt 2 + 2 * M_v + 2)) * ‖z‖ ^ 2 := by ring
    rw [hcoef] at htot
    exact htot.trans (mul_le_mul_of_nonneg_right hδ_le (sq_nonneg _))
  have hbase := heq x hx w
  rw [hgu_eq v₀, hg₀_eq] at hbase
  rw [hgu_eq v, hg₀_eq]
  have hdiff' := abs_le.mp hdiff
  constructor <;> linarith


end LinearizedOperator

end TauCeti
