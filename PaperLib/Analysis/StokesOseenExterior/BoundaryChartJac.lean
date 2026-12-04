/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.BoundaryFlattening
public import PaperLib.Analysis.StokesOseenExterior.HalfSpaceStokes
public import PaperLib.Analysis.StokesOseenExterior.StrongOseenPde

import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving

/-!
# Boundary-Flattening Chart Jacobians and Pulled-Back Sobolev Fields

This module develops the rotated $C^{1,1}$ boundary-flattening Jacobian algebra, weak-derivative
localization and pullback identities, $L^p$ transport, and compactly supported $W^{1,q}$ pressure
pullbacks on the model half-space $H = \mathrm{normalHalfSpace}\,0 \subset \mathrm{Half3}$:

1. **Orthogonal frame and normalized Jacobian**: given a linear isometry
   $Q : \mathrm{Half3} \simeq_{\ell^2} \mathrm{Euclid3}$ and a flat boundary chart `fc`, proves
   entrywise orthogonality of `chartRotMat`, exact inverse identities for `chartJacEntry` and
   `chartJacInvEntry`, global Lipschitz continuity, uniform bounds, and $O(\|w\|)$ perturbation
   estimates around `fc.deriv 0 = Q`.
2. **Rotated pullback fields, weak-derivative extension, and $L^p$ transport**: defines the
   rotated pullback fields (`rotVel`, `rotGrad`, `rotHess`, `rotGradP`, `rotJacGrad`,
   `rotJacLineDeriv`), extends `HasWeakFDerivOn` from an open subset $V \le U$ to any `Opens E`
   when vanishing outside a closed set $K$ with $K \cap U \subseteq V$, transports `MemLp` across
   `fc.map`, and expresses pulled-back scalar weak gradients in the `half3Basis` frame.
3. **Pulled-back cutoff $W^{1,q}(H)$ pressure fields**: constructs compactly supported $W^{1,q}(H)$
   fields for any compact-in-open cutoff pair $K \subseteq B$ and derives explicit a.e. gradient
   formulas on `halfSpaceSet` for nested chart balls $0 < r_1 < r_2 \le \mathrm{fc.radius}$.

## Main declarations

* `PaperLib.Analysis.StokesOseenExterior.chartRotMat`,
  `PaperLib.Analysis.StokesOseenExterior.chartJac`,
  `PaperLib.Analysis.StokesOseenExterior.chartJacInv`,
  `PaperLib.Analysis.StokesOseenExterior.chartJacEntry`,
  `PaperLib.Analysis.StokesOseenExterior.chartJacInvEntry`
* `PaperLib.Analysis.StokesOseenExterior.rotVel`,
  `PaperLib.Analysis.StokesOseenExterior.rotGrad`,
  `PaperLib.Analysis.StokesOseenExterior.rotHess`,
  `PaperLib.Analysis.StokesOseenExterior.rotGradP`,
  `PaperLib.Analysis.StokesOseenExterior.rotJacGrad`,
  `PaperLib.Analysis.StokesOseenExterior.rotJacLineDeriv`
* `PaperLib.Analysis.StokesOseenExterior.hasWeakFDerivOn_of_subset_closed`,
  `PaperLib.Analysis.StokesOseenExterior.hasWeakFDerivOn_indicator_of_subset`,
  `PaperLib.Analysis.StokesOseenExterior.memLp_comp_chartMap_bpos`,
  `PaperLib.Analysis.StokesOseenExterior.memLp_of_comp_chartMap_bpos`,
  `PaperLib.Analysis.StokesOseenExterior.hasWeakFDerivOn_comp_chartMap_scalar`
* `PaperLib.Analysis.StokesOseenExterior.exists_halfSpace_cutoff_w1p`,
  `PaperLib.Analysis.StokesOseenExterior.boundary_cutoff_pres_field`
-/

noncomputable section

open Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open PaperLib.Analysis.Sobolev TauCeti TauCeti.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace LineDeriv NNReal Real Topology

namespace PaperLib.Analysis.StokesOseenExterior

/-! ### Section 1: Orthogonal Frame and Normalized Chart Jacobian -/

section ChartAlgebra

/-- Orthogonal matrix entries $Q_{ij} = (Q e_j)_i$ of the linear isometry
$Q : \mathrm{Half3} \simeq_{\ell^2} \mathrm{Euclid3}$. -/
public def chartRotMat (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (i j : Fin 3) : ℝ :=
  Q (half3Basis j) i

/-- Definitional unfolding of `chartRotMat`. -/
public theorem chartRotMat_apply (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (i j : Fin 3) :
    chartRotMat Q i j = Q (half3Basis j) i := by
  unfold chartRotMat; rfl

/-- Inner-product expression for `chartRotMat`. -/
public theorem chartRotMat_eq_inner (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (i j : Fin 3) :
    chartRotMat Q i j = ⟪Q (half3Basis j), euclid3Basis i⟫_ℝ := by
  rw [chartRotMat_apply, inner_euclid3Basis]

/-- Adjoint inner-product expression for `chartRotMat`. -/
public theorem chartRotMat_eq_inner_symm (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (i j : Fin 3) :
    chartRotMat Q i j = ⟪Q.symm (euclid3Basis i), half3Basis j⟫_ℝ := by
  rw [chartRotMat_eq_inner, real_inner_comm, ← Q.inner_map_map (Q.symm (euclid3Basis i)),
    Q.apply_symm_apply]

/-- Every entry of `chartRotMat Q` has absolute value at most `1`. -/
public theorem abs_chartRotMat_le_one (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (i j : Fin 3) :
    |chartRotMat Q i j| ≤ 1 := by
  rw [chartRotMat_eq_inner]
  calc |⟪Q (half3Basis j), euclid3Basis i⟫_ℝ|
      ≤ ‖Q (half3Basis j)‖ * ‖euclid3Basis i‖ := abs_real_inner_le_norm _ _
    _ = 1 := by rw [Q.norm_map, norm_half3Basis, euclid3Basis.orthonormal.1 i, mul_one]

/-- Row orthogonality of `chartRotMat Q`. -/
public theorem sum_chartRotMat_mul_right (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (i k : Fin 3) :
    ∑ j : Fin 3, chartRotMat Q i j * chartRotMat Q k j = if i = k then 1 else 0 := by
  have hparse : ∑ j : Fin 3,
      ⟪Q.symm (euclid3Basis i), half3Basis j⟫_ℝ * ⟪Q.symm (euclid3Basis k), half3Basis j⟫_ℝ =
      ⟪Q.symm (euclid3Basis i), Q.symm (euclid3Basis k)⟫_ℝ := by
    have h1 := (half3Basis.sum_repr' (Q.symm (euclid3Basis i))).symm
    conv_rhs => rw [h1, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm (half3Basis j), real_inner_comm (half3Basis j)]
  simp_rw [chartRotMat_eq_inner_symm]
  rw [hparse, Q.symm.inner_map_map, orthonormal_iff_ite.1 euclid3Basis.orthonormal i k]

/-- Column orthogonality of `chartRotMat Q`. -/
public theorem sum_chartRotMat_mul_left (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (j l : Fin 3) :
    ∑ i : Fin 3, chartRotMat Q i j * chartRotMat Q i l = if j = l then 1 else 0 := by
  have hparse : ∑ i : Fin 3,
      ⟪Q (half3Basis j), euclid3Basis i⟫_ℝ * ⟪Q (half3Basis l), euclid3Basis i⟫_ℝ =
      ⟪Q (half3Basis j), Q (half3Basis l)⟫_ℝ := by
    have h1 := (euclid3Basis.sum_repr' (Q (half3Basis j))).symm
    conv_rhs => rw [h1, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm (euclid3Basis i), real_inner_comm (euclid3Basis i)]
  simp_rw [chartRotMat_eq_inner]
  rw [hparse, Q.inner_map_map, orthonormal_iff_ite.1 half3Basis.orthonormal j l]

/-- Complexified row orthogonality of `chartRotMat Q`. -/
public theorem sum_chartRotMat_mul_right_complex (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (i k : Fin 3) :
    ∑ j : Fin 3, (chartRotMat Q i j : ℂ) * (chartRotMat Q k j : ℂ) =
      if i = k then (1 : ℂ) else 0 := by
  have h := congrArg (Complex.ofReal) (sum_chartRotMat_mul_right Q i k)
  push_cast at h
  by_cases hik : i = k <;> simpa [hik] using h

/-- Complexified column orthogonality of `chartRotMat Q`. -/
public theorem sum_chartRotMat_mul_left_complex (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (j l : Fin 3) :
    ∑ i : Fin 3, (chartRotMat Q i j : ℂ) * (chartRotMat Q i l : ℂ) =
      if j = l then (1 : ℂ) else 0 := by
  have h := congrArg (Complex.ofReal) (sum_chartRotMat_mul_left Q j l)
  push_cast at h
  by_cases hjl : j = l <;> simpa [hjl] using h

/-- Normalized chart Jacobian $J(w) = Q^{-1} \circ D\Psi(w) : \mathrm{Half3} \to \mathrm{Half3}$. -/
@[expose] public def chartJac {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (w : Half3) : Half3 →L[ℝ] Half3 :=
  Q.symm.toContinuousLinearMap.comp (fc.deriv w : Half3 →L[ℝ] Euclid3)

/-- Normalized inverse chart Jacobian
$J^{-1}(w) = D\Psi(w)^{-1} \circ Q : \mathrm{Half3} \to \mathrm{Half3}$. -/
public def chartJacInv {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (w : Half3) : Half3 →L[ℝ] Half3 :=
  ((fc.deriv w).symm : Euclid3 →L[ℝ] Half3).comp Q.toContinuousLinearMap

/-- Matrix entry $J_{m, a}(w) = \langle e_m, J(w) e_a \rangle$ of the normalized Jacobian. -/
@[expose] public def chartJacEntry {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (m a : Fin 3) (w : Half3) : ℝ :=
  ⟪half3Basis m, chartJac fc Q w (half3Basis a)⟫_ℝ

/-- Matrix entry $J^{-1}_{a, \alpha}(w) = \langle e_a, J^{-1}(w) e_\alpha \rangle$ of the
normalized inverse Jacobian. -/
public def chartJacInvEntry {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (a α : Fin 3) (w : Half3) : ℝ :=
  ⟪half3Basis a, chartJacInv fc Q w (half3Basis α)⟫_ℝ

/-- Composition `chartJac ∘ chartJacInv = id`. -/
@[simp]
public theorem chartJac_comp_chartJacInv {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (w y : Half3) :
    chartJac fc Q w (chartJacInv fc Q w y) = y := by
  simp [chartJac, chartJacInv]

/-- Composition `chartJacInv ∘ chartJac = id`. -/
@[simp]
public theorem chartJacInv_comp_chartJac {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (w y : Half3) :
    chartJacInv fc Q w (chartJac fc Q w y) = y := by
  simp [chartJac, chartJacInv]

/-- Value of `chartJacEntry` at the origin when `fc.deriv 0 = Q`. -/
public theorem chartJacEntry_zero {Ω : Set Euclid3} {z₀ : Euclid3} {fc : FlatBoundaryChart Ω z₀}
    {Q : Half3 ≃ₗᵢ[ℝ] Euclid3}
    (hQ : (fc.deriv 0 : Half3 →L[ℝ] Euclid3) = Q.toContinuousLinearMap) (m a : Fin 3) :
    chartJacEntry fc Q m a 0 = if m = a then 1 else 0 := by
  have h0 : chartJac fc Q 0 (half3Basis a) = half3Basis a := by
    change Q.symm ((fc.deriv 0 : Half3 →L[ℝ] Euclid3) (half3Basis a)) = half3Basis a
    rw [hQ]; exact Q.symm_apply_apply _
  rw [chartJacEntry, h0]
  exact orthonormal_iff_ite.1 half3Basis.orthonormal m a

/-- Value of `chartJacInvEntry` at the origin when `fc.deriv 0 = Q`. -/
public theorem chartJacInvEntry_zero {Ω : Set Euclid3} {z₀ : Euclid3} {fc : FlatBoundaryChart Ω z₀}
    {Q : Half3 ≃ₗᵢ[ℝ] Euclid3}
    (hQ : (fc.deriv 0 : Half3 →L[ℝ] Euclid3) = Q.toContinuousLinearMap) (a α : Fin 3) :
    chartJacInvEntry fc Q a α 0 = if a = α then 1 else 0 := by
  have hinv : chartJacInv fc Q 0 (half3Basis α) = half3Basis α := by
    change ((fc.deriv 0).symm : Euclid3 →L[ℝ] Half3) (Q (half3Basis α)) = half3Basis α
    have h0 : Q (half3Basis α) = fc.deriv 0 (half3Basis α) := by
      simpa using (congrArg (fun L : Half3 →L[ℝ] Euclid3 ↦ L (half3Basis α)) hQ).symm
    rw [h0]; exact (fc.deriv 0).symm_apply_apply _
  rw [chartJacInvEntry, hinv]
  exact orthonormal_iff_ite.1 half3Basis.orthonormal a α

/-- Matrix inversion identity `J(w) J⁻¹(w) = I` in entry form. -/
public theorem sum_chartJacInvEntry_mul_chartJacEntry {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (m α : Fin 3) (w : Half3) :
    ∑ a : Fin 3, chartJacInvEntry fc Q a α w * chartJacEntry fc Q m a w =
      if m = α then 1 else 0 := by
  have hrepr := (half3Basis.sum_repr' (chartJacInv fc Q w (half3Basis α))).symm
  have hcalc : ∑ a : Fin 3, chartJacInvEntry fc Q a α w * chartJacEntry fc Q m a w =
      ⟪half3Basis m, chartJac fc Q w (chartJacInv fc Q w (half3Basis α))⟫_ℝ := by
    conv_rhs => rw [hrepr, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, real_inner_smul_right]; rfl
  rw [hcalc, chartJac_comp_chartJacInv]
  exact orthonormal_iff_ite.1 half3Basis.orthonormal m α

/-- Complexified matrix inversion identity `J(w) J⁻¹(w) = I`. -/
public theorem sum_chartJacInvEntry_mul_chartJacEntry_complex {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (m α : Fin 3) (w : Half3) :
    ∑ a : Fin 3, (chartJacInvEntry fc Q a α w : ℂ) * (chartJacEntry fc Q m a w : ℂ) =
      if m = α then (1 : ℂ) else 0 := by
  have h := congrArg Complex.ofReal (sum_chartJacInvEntry_mul_chartJacEntry fc Q m α w)
  push_cast at h
  by_cases hm : m = α <;> simpa [hm] using h

/-- Matrix inversion identity `J⁻¹(w) J(w) = I` in entry form. -/
public theorem sum_chartJacEntry_mul_chartJacInvEntry {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (b a : Fin 3) (w : Half3) :
    ∑ α : Fin 3, chartJacEntry fc Q α a w * chartJacInvEntry fc Q b α w =
      if b = a then 1 else 0 := by
  have hrepr := (half3Basis.sum_repr' (chartJac fc Q w (half3Basis a))).symm
  have hcalc : ∑ α : Fin 3, chartJacEntry fc Q α a w * chartJacInvEntry fc Q b α w =
      ⟪half3Basis b, chartJacInv fc Q w (chartJac fc Q w (half3Basis a))⟫_ℝ := by
    conv_rhs => rw [hrepr, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smul, real_inner_smul_right]; rfl
  rw [hcalc, chartJacInv_comp_chartJac]
  exact orthonormal_iff_ite.1 half3Basis.orthonormal b a

/-- Global `L`-Lipschitz bound on `chartJacEntry`. -/
public theorem lipschitzWith_chartJacEntry {Ω : Set Euclid3} {z₀ : Euclid3}
    {fc : FlatBoundaryChart Ω z₀} {Q : Half3 ≃ₗᵢ[ℝ] Euclid3} {L : ℝ≥0}
    (hL : LipschitzWith L (fun w ↦ (fc.deriv w : Half3 →L[ℝ] Euclid3))) (m a : Fin 3) :
    LipschitzWith L (chartJacEntry fc Q m a) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [Real.dist_eq, chartJacEntry, chartJacEntry, ← inner_sub_right]
  have hdiff : chartJac fc Q w₁ (half3Basis a) - chartJac fc Q w₂ (half3Basis a) =
      Q.symm (((fc.deriv w₁ : Half3 →L[ℝ] Euclid3) - (fc.deriv w₂ : Half3 →L[ℝ] Euclid3))
        (half3Basis a)) := by
    simp [chartJac, map_sub]
  rw [hdiff]
  calc |⟪half3Basis m, Q.symm (((fc.deriv w₁ : Half3 →L[ℝ] Euclid3) -
          (fc.deriv w₂ : Half3 →L[ℝ] Euclid3)) (half3Basis a))⟫_ℝ|
      ≤ ‖half3Basis m‖ * ‖Q.symm (((fc.deriv w₁ : Half3 →L[ℝ] Euclid3) -
          (fc.deriv w₂ : Half3 →L[ℝ] Euclid3)) (half3Basis a))‖ := abs_real_inner_le_norm _ _
    _ = ‖((fc.deriv w₁ : Half3 →L[ℝ] Euclid3) - (fc.deriv w₂ : Half3 →L[ℝ] Euclid3))
          (half3Basis a)‖ := by rw [norm_half3Basis, one_mul, Q.symm.norm_map]
    _ ≤ ‖(fc.deriv w₁ : Half3 →L[ℝ] Euclid3) - (fc.deriv w₂ : Half3 →L[ℝ] Euclid3)‖ *
          ‖half3Basis a‖ := ContinuousLinearMap.le_opNorm _ _
    _ = dist (fc.deriv w₁ : Half3 →L[ℝ] Euclid3) (fc.deriv w₂ : Half3 →L[ℝ] Euclid3) := by
          rw [norm_half3Basis, mul_one, dist_eq_norm]
    _ ≤ (L : ℝ) * dist w₁ w₂ := hL.dist_le_mul w₁ w₂

/-- Global `L`-Lipschitz bound on `chartJacInvEntry`. -/
public theorem lipschitzWith_chartJacInvEntry {Ω : Set Euclid3} {z₀ : Euclid3}
    {fc : FlatBoundaryChart Ω z₀} {Q : Half3 ≃ₗᵢ[ℝ] Euclid3} {L : ℝ≥0}
    (hL : LipschitzWith L (fun w ↦ ((fc.deriv w).symm : Euclid3 →L[ℝ] Half3))) (a α : Fin 3) :
    LipschitzWith L (chartJacInvEntry fc Q a α) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [Real.dist_eq, chartJacInvEntry, chartJacInvEntry, ← inner_sub_right]
  have hdiff : chartJacInv fc Q w₁ (half3Basis α) - chartJacInv fc Q w₂ (half3Basis α) =
      (((fc.deriv w₁).symm : Euclid3 →L[ℝ] Half3) - ((fc.deriv w₂).symm : Euclid3 →L[ℝ] Half3))
        (Q (half3Basis α)) := by
    simp [chartJacInv]
  rw [hdiff]
  calc |⟪half3Basis a, (((fc.deriv w₁).symm : Euclid3 →L[ℝ] Half3) -
          ((fc.deriv w₂).symm : Euclid3 →L[ℝ] Half3)) (Q (half3Basis α))⟫_ℝ|
      ≤ ‖half3Basis a‖ * ‖(((fc.deriv w₁).symm : Euclid3 →L[ℝ] Half3) -
          ((fc.deriv w₂).symm : Euclid3 →L[ℝ] Half3)) (Q (half3Basis α))‖ :=
            abs_real_inner_le_norm _ _
    _ ≤ 1 * (‖((fc.deriv w₁).symm : Euclid3 →L[ℝ] Half3) -
          ((fc.deriv w₂).symm : Euclid3 →L[ℝ] Half3)‖ * ‖Q (half3Basis α)‖) := by
            rw [norm_half3Basis]
            exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) zero_le_one
    _ = dist ((fc.deriv w₁).symm : Euclid3 →L[ℝ] Half3)
          ((fc.deriv w₂).symm : Euclid3 →L[ℝ] Half3) := by
            rw [Q.norm_map, norm_half3Basis, mul_one, one_mul, dist_eq_norm]
    _ ≤ (L : ℝ) * dist w₁ w₂ := hL.dist_le_mul w₁ w₂

/-- Uniform bound `|chartJacEntry fc Q m a w| ≤ fc.derivBound`. -/
public theorem abs_chartJacEntry_le {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (m a : Fin 3) (w : Half3) :
    |chartJacEntry fc Q m a w| ≤ fc.derivBound := by
  calc |chartJacEntry fc Q m a w|
      ≤ ‖half3Basis m‖ * ‖chartJac fc Q w (half3Basis a)‖ := abs_real_inner_le_norm _ _
    _ = ‖(fc.deriv w : Half3 →L[ℝ] Euclid3) (half3Basis a)‖ := by
          simp [chartJac, Q.symm.norm_map]
    _ ≤ ‖(fc.deriv w : Half3 →L[ℝ] Euclid3)‖ * ‖half3Basis a‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ fc.derivBound := by rw [norm_half3Basis, mul_one]; exact fc.norm_deriv_le w

/-- Uniform bound `|chartJacInvEntry fc Q a α w| ≤ fc.derivBound`. -/
public theorem abs_chartJacInvEntry_le {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (a α : Fin 3) (w : Half3) :
    |chartJacInvEntry fc Q a α w| ≤ fc.derivBound := by
  calc |chartJacInvEntry fc Q a α w|
      ≤ ‖half3Basis a‖ * ‖chartJacInv fc Q w (half3Basis α)‖ := abs_real_inner_le_norm _ _
    _ = ‖((fc.deriv w).symm : Euclid3 →L[ℝ] Half3) (Q (half3Basis α))‖ := by
          simp [chartJacInv]
    _ ≤ ‖((fc.deriv w).symm : Euclid3 →L[ℝ] Half3)‖ * ‖Q (half3Basis α)‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ fc.derivBound := by
          rw [Q.norm_map, norm_half3Basis, mul_one]; exact fc.norm_deriv_symm_le w

/-- Linear perturbation bound `|J⁻¹_{a,α}(w) - δ_{a,α}| ≤ L ‖w‖`. -/
public theorem abs_chartJacInvEntry_sub_delta_le {Ω : Set Euclid3} {z₀ : Euclid3}
    {fc : FlatBoundaryChart Ω z₀} {Q : Half3 ≃ₗᵢ[ℝ] Euclid3} {L : ℝ≥0}
    (hQ : (fc.deriv 0 : Half3 →L[ℝ] Euclid3) = Q.toContinuousLinearMap)
    (hL : LipschitzWith L (fun w ↦ ((fc.deriv w).symm : Euclid3 →L[ℝ] Half3)))
    (a α : Fin 3) (w : Half3) :
    |chartJacInvEntry fc Q a α w - (if a = α then (1 : ℝ) else 0)| ≤ (L : ℝ) * ‖w‖ := by
  rw [← chartJacInvEntry_zero hQ a α, ← Real.dist_eq]
  simpa only [dist_zero_right] using (lipschitzWith_chartJacInvEntry hL a α).dist_le_mul w 0

/-- Quadratic perturbation bound `|J⁻¹_{a,α}(w) J⁻¹_{b,β}(w) - δ_{a,α} δ_{b,β}| ≤ (M + 1) L ‖w‖`. -/
public theorem abs_chartJacInvEntry_mul_sub_delta_le {Ω : Set Euclid3} {z₀ : Euclid3}
    {fc : FlatBoundaryChart Ω z₀} {Q : Half3 ≃ₗᵢ[ℝ] Euclid3} {L : ℝ≥0}
    (hQ : (fc.deriv 0 : Half3 →L[ℝ] Euclid3) = Q.toContinuousLinearMap)
    (hL : LipschitzWith L (fun w ↦ ((fc.deriv w).symm : Euclid3 →L[ℝ] Half3)))
    (a α b β : Fin 3) (w : Half3) :
    |chartJacInvEntry fc Q a α w * chartJacInvEntry fc Q b β w -
        (if a = α then (1 : ℝ) else 0) * (if b = β then (1 : ℝ) else 0)| ≤
      (fc.derivBound + 1) * (L : ℝ) * ‖w‖ := by
  set x := chartJacInvEntry fc Q a α w
  set y := chartJacInvEntry fc Q b β w
  set x₀ : ℝ := if a = α then 1 else 0
  set y₀ : ℝ := if b = β then 1 else 0
  have hx : |x| ≤ fc.derivBound := abs_chartJacInvEntry_le fc Q a α w
  have hy₀ : |y₀| ≤ 1 := by by_cases h : b = β <;> simp [y₀, h]
  have hdx : |x - x₀| ≤ (L : ℝ) * ‖w‖ := abs_chartJacInvEntry_sub_delta_le hQ hL a α w
  have hdy : |y - y₀| ≤ (L : ℝ) * ‖w‖ := abs_chartJacInvEntry_sub_delta_le hQ hL b β w
  have hsplit : x * y - x₀ * y₀ = x * (y - y₀) + (x - x₀) * y₀ := by ring
  rw [hsplit]
  calc |x * (y - y₀) + (x - x₀) * y₀|
      ≤ |x * (y - y₀)| + |(x - x₀) * y₀| := abs_add_le _ _
    _ = |x| * |y - y₀| + |x - x₀| * |y₀| := by rw [abs_mul, abs_mul]
    _ ≤ fc.derivBound * ((L : ℝ) * ‖w‖) + ((L : ℝ) * ‖w‖) * 1 :=
          add_le_add (mul_le_mul hx hdy (abs_nonneg _) fc.derivBound_nonneg)
            (mul_le_mul hdx hy₀ (abs_nonneg _) (by positivity))
    _ = (fc.derivBound + 1) * (L : ℝ) * ‖w‖ := by ring

end ChartAlgebra

/-! ### Section 2: Rotated Pullback Fields, Extension, and $L^p$ Transport -/

section PullbackFields

/-- Rotated pulled-back velocity component `(Q⁻¹ v(Ψ w))_i`. -/
@[expose] public def rotVel {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (v : Euclid3 → Vec3C) (w : Half3) (i : Fin 3) : ℂ :=
  ∑ j : Fin 3, (chartRotMat Q j i : ℂ) * v (fc.map w) j

/-- Rotated pulled-back velocity gradient entry `(Q⁻¹ Dv(Ψ w) Q)_{i, m}`. -/
@[expose] public def rotGrad {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (Dv : Euclid3 → Mat3C) (w : Half3) (i m : Fin 3) : ℂ :=
  ∑ j : Fin 3, ∑ k : Fin 3,
    (chartRotMat Q j i : ℂ) * (chartRotMat Q k m : ℂ) * Dv (fc.map w) (j, k)

/-- Rotated pulled-back velocity Hessian entry `(Q⁻¹ D²v(Ψ w) Q Q)_{i, m, n}`. -/
@[expose] public def rotHess {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (D2v : Euclid3 → Hess3C) (w : Half3) (i m n : Fin 3) : ℂ :=
  ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
    (chartRotMat Q j i : ℂ) * (chartRotMat Q k m : ℂ) * (chartRotMat Q l n : ℂ) *
      D2v (fc.map w) (j, k, l)

/-- Rotated pulled-back pressure gradient entry `(Q⁻¹ Dp(Ψ w))_m`. -/
@[expose] public def rotGradP {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (Dp : Euclid3 → Vec3C) (w : Half3) (m : Fin 3) : ℂ :=
  ∑ k : Fin 3, (chartRotMat Q k m : ℂ) * Dp (fc.map w) k

/-- Pulled-back coordinate derivative `∂_{w_a} (rotVel_i) = ∑_m J_{m, a} rotGrad_{i, m}`. -/
@[expose] public def rotJacGrad {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (Dv : Euclid3 → Mat3C) (w : Half3) (i a : Fin 3) : ℂ :=
  ∑ m : Fin 3, (chartJacEntry fc Q m a w : ℂ) * rotGrad fc Q Dv w i m

/-- First-order commutator term `∑_m (∂_{w_a} J_{m, b}) rotGrad_{i, m}` from differentiating the
Lipschitz Jacobian entries in `∂_{w_a} ∂_{w_b} (rotVel_i)`. -/
@[expose] public def rotJacLineDeriv {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (Dv : Euclid3 → Mat3C) (w : Half3)
    (i a b : Fin 3) : ℂ :=
  ∑ m : Fin 3,
    ((lineDeriv ℝ (chartJacEntry fc Q m b) w (half3Basis a) : ℝ) : ℂ) * rotGrad fc Q Dv w i m

/-- Real part of `rotVel`. -/
@[simp]
public theorem rotVel_re {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (v : Euclid3 → Vec3C) (w : Half3) (i : Fin 3) :
    (rotVel fc Q v w i).re = ∑ j : Fin 3, chartRotMat Q j i * (v (fc.map w) j).re := by
  simp [rotVel]

/-- Imaginary part of `rotVel`. -/
@[simp]
public theorem rotVel_im {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (v : Euclid3 → Vec3C) (w : Half3) (i : Fin 3) :
    (rotVel fc Q v w i).im = ∑ j : Fin 3, chartRotMat Q j i * (v (fc.map w) j).im := by
  simp [rotVel]

/-- Real part of `rotGrad`. -/
@[simp]
public theorem rotGrad_re {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (Dv : Euclid3 → Mat3C) (w : Half3) (i m : Fin 3) :
    (rotGrad fc Q Dv w i m).re =
      ∑ j : Fin 3, ∑ k : Fin 3,
        chartRotMat Q j i * chartRotMat Q k m * (Dv (fc.map w) (j, k)).re := by
  simp [rotGrad, mul_assoc]

/-- Imaginary part of `rotGrad`. -/
@[simp]
public theorem rotGrad_im {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (Dv : Euclid3 → Mat3C) (w : Half3) (i m : Fin 3) :
    (rotGrad fc Q Dv w i m).im =
      ∑ j : Fin 3, ∑ k : Fin 3,
        chartRotMat Q j i * chartRotMat Q k m * (Dv (fc.map w) (j, k)).im := by
  simp [rotGrad, mul_assoc]

/-- Real part of `rotHess`. -/
@[simp]
public theorem rotHess_re {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (D2v : Euclid3 → Hess3C) (w : Half3) (i m n : Fin 3) :
    (rotHess fc Q D2v w i m n).re =
      ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        chartRotMat Q j i * chartRotMat Q k m * chartRotMat Q l n *
          (D2v (fc.map w) (j, k, l)).re := by
  simp [rotHess, mul_assoc]

/-- Imaginary part of `rotHess`. -/
@[simp]
public theorem rotHess_im {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (D2v : Euclid3 → Hess3C) (w : Half3) (i m n : Fin 3) :
    (rotHess fc Q D2v w i m n).im =
      ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        chartRotMat Q j i * chartRotMat Q k m * chartRotMat Q l n *
          (D2v (fc.map w) (j, k, l)).im := by
  simp [rotHess, mul_assoc]

/-- Real part of `rotGradP`. -/
@[simp]
public theorem rotGradP_re {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (Dp : Euclid3 → Vec3C) (w : Half3) (m : Fin 3) :
    (rotGradP fc Q Dp w m).re = ∑ k : Fin 3, chartRotMat Q k m * (Dp (fc.map w) k).re := by
  simp [rotGradP]

/-- Imaginary part of `rotGradP`. -/
@[simp]
public theorem rotGradP_im {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (Dp : Euclid3 → Vec3C) (w : Half3) (m : Fin 3) :
    (rotGradP fc Q Dp w m).im = ∑ k : Fin 3, chartRotMat Q k m * (Dp (fc.map w) k).im := by
  simp [rotGradP]

/-- Real part of `rotJacGrad`. -/
@[simp]
public theorem rotJacGrad_re {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (Dv : Euclid3 → Mat3C) (w : Half3) (i a : Fin 3) :
    (rotJacGrad fc Q Dv w i a).re =
      ∑ m : Fin 3, chartJacEntry fc Q m a w * (rotGrad fc Q Dv w i m).re := by
  simp [rotJacGrad]

/-- Imaginary part of `rotJacGrad`. -/
@[simp]
public theorem rotJacGrad_im {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (Dv : Euclid3 → Mat3C) (w : Half3) (i a : Fin 3) :
    (rotJacGrad fc Q Dv w i a).im =
      ∑ m : Fin 3, chartJacEntry fc Q m a w * (rotGrad fc Q Dv w i m).im := by
  simp [rotJacGrad]

/-- Real part of `rotJacLineDeriv`. -/
@[simp]
public theorem rotJacLineDeriv_re {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (Dv : Euclid3 → Mat3C) (w : Half3) (i a b : Fin 3) :
    (rotJacLineDeriv fc Q Dv w i a b).re =
      ∑ m : Fin 3, lineDeriv ℝ (chartJacEntry fc Q m b) w (half3Basis a) *
        (rotGrad fc Q Dv w i m).re := by
  simp [rotJacLineDeriv]

/-- Imaginary part of `rotJacLineDeriv`. -/
@[simp]
public theorem rotJacLineDeriv_im {Ω : Set Euclid3} {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀)
    (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) (Dv : Euclid3 → Mat3C) (w : Half3) (i a b : Fin 3) :
    (rotJacLineDeriv fc Q Dv w i a b).im =
      ∑ m : Fin 3, lineDeriv ℝ (chartJacEntry fc Q m b) w (half3Basis a) *
        (rotGrad fc Q Dv w i m).im := by
  simp [rotJacLineDeriv]

/-- Preimage identity `fc.map ⁻¹' (Ω ∩ fc.map '' ball 0 ρ) = ball 0 ρ ∩ halfSpaceSet` when
`ρ ≤ fc.radius`. -/
public theorem preimage_inter_chartMap_ball {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) {ρ : ℝ} (hρ : ρ ≤ fc.radius) :
    fc.map ⁻¹' (Ω ∩ fc.map '' ball (0 : Half3) ρ) = ball (0 : Half3) ρ ∩ halfSpaceSet := by
  ext w
  constructor
  · rintro ⟨hwΩ, w', hw', heq⟩
    have hww' : w = w' := fc.map.injective heq.symm
    subst hww'
    exact ⟨hw', halfSpaceSet_eq_normalHalfSpace.symm ▸ (mem_normalHalfSpace (E := Euclid2) 0 w).2
      ((fc.mem_iff w (ball_subset_ball hρ hw')).1 hwΩ)⟩
  · rintro ⟨hwB, hwH⟩
    have hwH' : w ∈ (normalHalfSpace (E := Euclid2) 0 : Set Half3) := by
      rwa [← halfSpaceSet_eq_normalHalfSpace]
    have hwpos : 0 < w.fst := (mem_normalHalfSpace (E := Euclid2) 0 w).1 hwH'
    exact ⟨(fc.mem_iff w (ball_subset_ball hρ hwB)).2 hwpos, ⟨w, hwB, rfl⟩⟩

/-- Measure-preserving pullback of `MemLp` from `Ω ∩ fc.map '' ball 0 ρ` to
`ball 0 ρ ∩ halfSpaceSet`. -/
public theorem memLp_comp_chartMap_bpos {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) {ρ : ℝ} (hρ : ρ ≤ fc.radius) {p : ℝ≥0∞}
    {F : Type*} [NormedAddCommGroup F] {f : Euclid3 → F}
    (hf : MemLp f p (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) ρ))) :
    MemLp (f ∘ fc.map) p (volume.restrict (ball (0 : Half3) ρ ∩ halfSpaceSet)) := by
  have hmp : MeasurePreserving fc.map
      (volume.restrict (ball (0 : Half3) ρ ∩ halfSpaceSet))
      (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) ρ)) := by
    rw [← preimage_inter_chartMap_ball fc hρ]
    exact fc.mp.restrict_preimage_emb fc.map.toMeasurableEquiv.measurableEmbedding _
  exact hf.comp_measurePreserving hmp

/-- Measure-preserving pushforward of `MemLp` from `ball 0 ρ ∩ halfSpaceSet` back to
`Ω ∩ fc.map '' ball 0 ρ`. -/
public theorem memLp_of_comp_chartMap_bpos {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) {ρ : ℝ} (hρ : ρ ≤ fc.radius) {p : ℝ≥0∞}
    {F : Type*} [NormedAddCommGroup F] {f : Euclid3 → F}
    (hf : MemLp (f ∘ fc.map) p (volume.restrict (ball (0 : Half3) ρ ∩ halfSpaceSet))) :
    MemLp f p (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) ρ)) := by
  have hmp_symm : MeasurePreserving fc.map.symm volume volume :=
    (fc.mp.symm fc.map.toMeasurableEquiv)
  have hpre : fc.map.symm ⁻¹' (ball (0 : Half3) ρ ∩ halfSpaceSet) =
      Ω ∩ fc.map '' ball (0 : Half3) ρ := by
    ext x
    constructor
    · rintro ⟨hxB, hxH⟩
      have hx_eq : fc.map (fc.map.symm x) = x := fc.map.apply_symm_apply x
      have hxH' : fc.map.symm x ∈ (normalHalfSpace (E := Euclid2) 0 : Set Half3) := by
        rwa [← halfSpaceSet_eq_normalHalfSpace]
      have hxpos : 0 < (fc.map.symm x).fst :=
        (mem_normalHalfSpace (E := Euclid2) 0 _).1 hxH'
      refine ⟨hx_eq ▸ (fc.mem_iff _ (ball_subset_ball hρ hxB)).2 hxpos,
        ⟨fc.map.symm x, hxB, hx_eq⟩⟩
    · rintro ⟨hxΩ, w, hwB, rfl⟩
      have hwH : w ∈ halfSpaceSet := by
        rw [halfSpaceSet_eq_normalHalfSpace]
        exact (mem_normalHalfSpace (E := Euclid2) 0 w).2
          ((fc.mem_iff w (ball_subset_ball hρ hwB)).1 hxΩ)
      rw [mem_preimage, Homeomorph.symm_apply_apply]
      exact ⟨hwB, hwH⟩
  have hmp : MeasurePreserving fc.map.symm
      (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) ρ))
      (volume.restrict (ball (0 : Half3) ρ ∩ halfSpaceSet)) := by
    rw [← hpre]
    exact hmp_symm.restrict_preimage_emb fc.map.symm.toMeasurableEquiv.measurableEmbedding _
  have hcomp := hf.comp_measurePreserving hmp
  convert hcomp using 1; ext x; simp

/-- Extend a weak Fréchet derivative from an open subset `V ≤ U` on any `Opens E` to `U`,
whenever both `u` and `D` vanish on `U \ K` for a closed set `K` with `K ∩ U ⊆ V`. -/
public theorem hasWeakFDerivOn_of_subset_closed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    {U V : Opens E} (hVU : V ≤ U) {K : Set E} (hK : IsClosed K)
    (hKU : K ∩ (U : Set E) ⊆ (V : Set E))
    {u : E → F} {D : E → E →L[ℝ] F}
    (hw : HasWeakFDerivOn μ V u D)
    (hu0 : ∀ x ∈ (U : Set E), x ∉ K → u x = 0)
    (hD0 : ∀ x ∈ (U : Set E), x ∉ K → D x = 0) :
    HasWeakFDerivOn μ U u D := by
  let W : Opens E := ⟨(U : Set E) \ K, U.isOpen.sdiff hK⟩
  have hsup : V ⊔ W = U := by
    apply Opens.ext; ext x
    simp only [Opens.coe_sup, Opens.coe_mk, mem_union, Set.mem_sdiff, W]
    refine ⟨fun hx ↦ hx.elim (fun hxV ↦ hVU hxV) And.left, fun hxU ↦ ?_⟩
    by_cases hxK : x ∈ K
    · exact Or.inl (hKU ⟨hxK, hxU⟩)
    · exact Or.inr ⟨hxU, hxK⟩
  have hW : HasWeakFDerivOn μ W u D :=
    ((hasWeakFDerivOn_zero (μ := μ) (Ω := W) (F := F)).congr_ae
      ((ae_restrict_iff' W.2.measurableSet).2 <| ae_of_all _ fun x hx ↦
        (hu0 x hx.1 hx.2).symm)).congr_ae_deriv
      ((ae_restrict_iff' W.2.measurableSet).2 <| ae_of_all _ fun x hx ↦
        (hD0 x hx.1 hx.2).symm)
  rw [← hsup]
  exact hw.sup hW

/-- Extend a weak Fréchet derivative from an open subset `V ≤ U` on any `Opens E` to `U` by
zero outside `V`, whenever `u` and `D` vanish on `V \ K` for a closed set `K` with
`K ∩ U ⊆ V`. -/
public theorem hasWeakFDerivOn_indicator_of_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    {U V : Opens E} (hVU : V ≤ U) {K : Set E} (hK : IsClosed K)
    (hKU : K ∩ (U : Set E) ⊆ (V : Set E))
    {u : E → F} {D : E → E →L[ℝ] F}
    (hw : HasWeakFDerivOn μ V u D)
    (hu0 : ∀ x ∈ (V : Set E), x ∉ K → u x = 0)
    (hD0 : ∀ x ∈ (V : Set E), x ∉ K → D x = 0) :
    HasWeakFDerivOn μ U ((V : Set E).indicator u) ((V : Set E).indicator D) := by
  refine hasWeakFDerivOn_of_subset_closed hVU hK hKU hw.indicator ?_ ?_
  · intro x _ hxK
    by_cases hxV : x ∈ (V : Set E)
    · simp [Set.indicator_of_mem hxV, hu0 x hxV hxK]
    · simp [Set.indicator_of_notMem hxV]
  · intro x _ hxK
    by_cases hxV : x ∈ (V : Set E)
    · simp [Set.indicator_of_mem hxV, hD0 x hxV hxK]
    · simp [Set.indicator_of_notMem hxV]

/-- Basis expansion of `c.smulRight w` on `Half3`, avoiding higher-order CLM measurability. -/
public theorem smulRight_eq_sum_half3Basis (c : Half3 →L[ℝ] ℝ) (w : Half3) :
    c.smulRight w = ∑ j : Fin 3, ∑ k : Fin 3,
      (c (half3Basis k) * ⟪half3Basis j, w⟫_ℝ) •
        ((innerSL ℝ (half3Basis k)).smulRight (half3Basis j)) := by
  refine ContinuousLinearMap.ext fun z ↦ ?_
  have hz : z = ∑ k : Fin 3, ⟪half3Basis k, z⟫_ℝ • half3Basis k :=
    (half3Basis.sum_repr' z).symm
  have hw : w = ∑ j : Fin 3, ⟪half3Basis j, w⟫_ℝ • half3Basis j :=
    (half3Basis.sum_repr' w).symm
  simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  conv_lhs => rw [hz, hw]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, smul_smul, smul_smul]; congr 1; ring

/-- Build a continuous linear map `Half3 →L[ℝ] Half3` from a `3 × 3` real matrix `M a b` via
`half3MatCLM M (half3Basis a) = ∑ b, M a b • half3Basis b`. -/
@[expose] public def half3MatCLM (M : Fin 3 → Fin 3 → ℝ) : Half3 →L[ℝ] Half3 :=
  ∑ a : Fin 3, ∑ b : Fin 3, M a b • ((innerSL ℝ (half3Basis a)).smulRight (half3Basis b))

/-- Evaluation of `half3MatCLM M` on a `half3Basis` vector. -/
public theorem half3MatCLM_apply_basis (M : Fin 3 → Fin 3 → ℝ) (a : Fin 3) :
    half3MatCLM M (half3Basis a) = ∑ b : Fin 3, M a b • half3Basis b := by
  simp only [half3MatCLM, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, orthonormal_iff_ite.1 half3Basis.orthonormal]
  rw [Finset.sum_eq_single a (fun a' _ ha' ↦ by simp [ha']) (by simp)]
  simp

/-- Inner product of `half3Basis b` against `half3MatCLM M (half3Basis a)`. -/
public theorem inner_half3MatCLM_apply_basis (M : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    ⟪half3Basis b, half3MatCLM M (half3Basis a)⟫_ℝ = M a b := by
  rw [half3MatCLM_apply_basis, inner_sum]
  rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by
    rw [real_inner_smul_right, orthonormal_iff_ite.1 half3Basis.orthonormal b b',
      ite_eq_right_iff.2 (fun h ↦ (hb' h.symm).elim), mul_zero]) (by simp)]
  rw [real_inner_smul_right, orthonormal_iff_ite.1 half3Basis.orthonormal b b,
    ite_eq_left_iff.2 (fun h ↦ (h rfl).elim), mul_one]

/-- Helper: `LocallyLipschitzOn` of a global `C¹` map. -/
private lemma locallyLipschitzOn_of_contDiff_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 1 f) (s : Set E) : LocallyLipschitzOn s f := fun x _ ↦ by
  obtain ⟨K, t, ht, hK⟩ := (hf.contDiffAt (x := x)).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hK⟩

/-- Pullback of a real scalar weak derivative through `fc.map` on `B(0, R) ∩ H` for any
`R ≤ fc.radius`, expressing the pulled-back gradient explicitly in the `half3Basis` frame via
`chartJacEntry` and `chartRotMat`. -/
public theorem hasWeakFDerivOn_comp_chartMap_scalar {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3)
    {R : ℝ} (hR : R ≤ fc.radius)
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3}
    (hu : HasWeakFDerivOn volume ⟨Ω, hΩ⟩ u (fun x ↦ innerSL ℝ (g x))) :
    let Bpos : Opens Half3 :=
      ⟨ball (0 : Half3) R ∩ (normalHalfSpace (E := Euclid2) 0 : Set Half3),
        isOpen_ball.inter (normalHalfSpace (E := Euclid2) 0).isOpen⟩
    HasWeakFDerivOn volume Bpos (u ∘ fc.map) (fun w ↦ innerSL ℝ (∑ a : Fin 3,
      (∑ m : Fin 3, chartJacEntry fc Q m a w *
        (∑ k : Fin 3, chartRotMat Q k m * g (fc.map w) k)) • half3Basis a)) := by
  intro Bpos
  have hmaps : MapsTo fc.map (Bpos : Set Half3) Ω := fun w hw ↦
    (fc.mem_iff w (ball_subset_ball hR hw.1)).2 ((mem_normalHalfSpace (E := Euclid2) 0 w).1 hw.2)
  have hcomp :=
    hu.comp_measurePreserving fc.mp (locallyLipschitzOn_of_contDiff_one fc.contDiff_map _) hmaps
  refine hcomp.congr_ae_deriv (ae_of_all _ fun w ↦ ContinuousLinearMap.ext fun y ↦ ?_)
  have hy : y = ∑ a : Fin 3, ⟪half3Basis a, y⟫_ℝ • half3Basis a := (half3Basis.sum_repr' y).symm
  have hfd : fderiv ℝ fc.map w = (fc.deriv w : Half3 →L[ℝ] Euclid3) :=
    (fc.hasFDerivAt_map w).fderiv
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hfd]
  conv_lhs => rw [hy, map_sum, inner_sum]
  conv_rhs => rw [sum_inner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, real_inner_smul_right, real_inner_smul_left, mul_comm]
  congr 1
  have hinner : ⟪g (fc.map w), (fc.deriv w : Half3 →L[ℝ] Euclid3) (half3Basis a)⟫_ℝ =
      ⟪Q.symm (g (fc.map w)), chartJac fc Q w (half3Basis a)⟫_ℝ := by
    rw [← Q.symm.inner_map_map]; rfl
  rw [hinner]
  have hJ := (half3Basis.sum_repr' (chartJac fc Q w (half3Basis a))).symm
  conv_lhs => rw [hJ, inner_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [real_inner_smul_right]
  have hQg : ⟪Q.symm (g (fc.map w)), half3Basis m⟫_ℝ =
      ∑ k : Fin 3, chartRotMat Q k m * g (fc.map w) k := by
    have hg := (euclid3Basis.sum_repr' (g (fc.map w))).symm
    conv_lhs => rw [hg, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, real_inner_smul_left, ← real_inner_comm (euclid3Basis k), inner_euclid3Basis,
      chartRotMat_eq_inner_symm, mul_comm]
  rw [hQg]; rfl

/-- `MemLp` of a `Fin 3`-indexed sum of `ℝ`-valued entries in `Half3`. -/
public theorem memLp_half3_sum {μ : Measure Half3} {p : ℝ≥0∞} {c : Fin 3 → Half3 → ℝ}
    (hc : ∀ a, MemLp (c a) p μ) :
    MemLp (fun w ↦ ∑ a : Fin 3, c a w • half3Basis a) p μ :=
  memLp_finsetSum Finset.univ fun a _ ↦
    ((hc a).norm.const_mul ‖half3Basis a‖).mono'
      ((hc a).aestronglyMeasurable.smul aestronglyMeasurable_const)
      (ae_of_all _ fun w ↦ by rw [norm_smul, mul_comm])

/-- `MemLp` of the real and imaginary parts of a component of `f : Euclid3 → EuclideanSpace ℂ ι`
pulled back to `ball 0 ρ ∩ halfSpaceSet`. -/
public theorem memLp_real_comp_chartMap {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) {ρ : ℝ} (hρ : ρ ≤ fc.radius) {p : ℝ≥0∞}
    {ι : Type*} [Fintype ι] {f : Euclid3 → EuclideanSpace ℂ ι}
    (hf : MemLp f p (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) ρ))) (i : ι) :
    MemLp (fun w ↦ (f (fc.map w) i).re) p
      (volume.restrict (ball (0 : Half3) ρ ∩ halfSpaceSet)) ∧
    MemLp (fun w ↦ (f (fc.map w) i).im) p
      (volume.restrict (ball (0 : Half3) ρ ∩ halfSpaceSet)) := by
  have hcomp := memLp_comp_chartMap_bpos fc hρ hf
  have hi : MemLp (fun w ↦ f (fc.map w) i) p
      (volume.restrict (ball (0 : Half3) ρ ∩ halfSpaceSet)) :=
    hcomp.mono ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hcomp.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ PiLp.norm_apply_le (f (fc.map w)) i)
  exact ⟨hi.mono (Complex.continuous_re.comp_aestronglyMeasurable hi.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm _),
    hi.mono (Complex.continuous_im.comp_aestronglyMeasurable hi.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm _)⟩

end PullbackFields

/-! ### Section 3: Pulled-Back Cutoff Pressure Field on the Half-Space -/

section CutoffPressure

/-- Build a single real `W^{1,q}(H)` field from a `B ∩ H` weak derivative cut off by a smooth
function `η` supported in a compact subset `K ⊆ B` for an open set `B ⊆ Half3`. -/
public theorem exists_halfSpace_cutoff_w1p {K B : Set Half3} (hK : IsCompact K) (hB : IsOpen B)
    (hKB : K ⊆ B) {q : ℝ≥0∞} [Fact (1 ≤ q)] {η : Half3 → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_supp : tsupport η ⊆ K)
    {u : Half3 → ℝ} {g : Half3 → Half3}
    (hu : HasWeakFDerivOn volume
      ⟨B ∩ (normalHalfSpace (E := Euclid2) 0 : Set Half3),
        hB.inter (normalHalfSpace (E := Euclid2) 0).isOpen⟩ u (fun w ↦ innerSL ℝ (g w)))
    (hu_mem : MemLp u q (volume.restrict (B ∩ halfSpaceSet)))
    (hg_mem : MemLp g q (volume.restrict (B ∩ halfSpaceSet))) :
    let G1 : Half3 → Half3 := fun w ↦ η w • g w + u w • ∇ η w
    ∃ pr : W1p (volume : Measure Half3) (normalHalfSpace 0) q,
      W1p.value pr =ᵐ[volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3)]
        B.indicator (fun w ↦ η w • u w) ∧
      W1p.gradient pr =ᵐ[volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3)]
        B.indicator G1 ∧
      ∀ᵐ w ∂(volume.restrict halfSpaceSet), w ∉ K → W1p.value pr w = 0 := by
  intro G1
  let H : Opens Half3 := normalHalfSpace (E := Euclid2) 0
  let V : Opens Half3 := ⟨B ∩ (H : Set Half3), hB.inter H.isOpen⟩
  have hgradη_cd : ContDiff ℝ ∞ (∇ η) :=
    (InnerProductSpace.toDual ℝ Half3).symm.contDiff.comp (hη_cd.fderiv_right (by simp))
  have hη0 : ∀ w ∉ K, η w = 0 := fun w hw ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hw (hη_supp hm)
  have hgr0 : ∀ w ∉ K, ∇ η w = 0 := fun w hw ↦ ext_inner_right ℝ fun y ↦ by
    rw [inner_gradient_left, fderiv_of_notMem_tsupport ℝ fun hm ↦ hw (hη_supp hm), zero_apply,
      inner_zero_left]
  obtain ⟨Cη, hCη⟩ := (HasCompactSupport.of_support_subset_isCompact hK fun w hw ↦
    by_contra fun h ↦ hw (hη0 w h)).exists_bound_of_continuous hη_cd.continuous
  obtain ⟨Cgr, hCgr⟩ := (HasCompactSupport.of_support_subset_isCompact hK fun w hw ↦
    by_contra fun h ↦ hw (hgr0 w h)).exists_bound_of_continuous hgradη_cd.continuous
  have huB : MemLp (fun w ↦ η w • u w) q (volume.restrict (B ∩ halfSpaceSet)) :=
    (hu_mem.norm.const_mul Cη).mono'
      (hη_cd.continuous.aestronglyMeasurable.smul hu_mem.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hCη w) (norm_nonneg _))
  have hG1B1 : MemLp (fun w ↦ η w • g w) q (volume.restrict (B ∩ halfSpaceSet)) :=
    (hg_mem.norm.const_mul Cη).mono'
      (hη_cd.continuous.aestronglyMeasurable.smul hg_mem.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hCη w) (norm_nonneg _))
  have hG1B2 : MemLp (fun w ↦ u w • ∇ η w) q (volume.restrict (B ∩ halfSpaceSet)) :=
    (hu_mem.norm.const_mul Cgr).mono'
      (hu_mem.aestronglyMeasurable.smul hgradη_cd.continuous.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hCgr w) (norm_nonneg _))
  have hG1B : MemLp G1 q (volume.restrict (B ∩ halfSpaceSet)) := hG1B1.add hG1B2
  have hrestrict_eq : (volume.restrict (H : Set Half3)).restrict B =
      volume.restrict (B ∩ halfSpaceSet) := by
    rw [Measure.restrict_restrict hB.measurableSet, halfSpaceSet_eq_normalHalfSpace]
  have huH_mem : MemLp (B.indicator (fun w ↦ η w • u w)) q (volume.restrict (H : Set Half3)) :=
    (memLp_indicator_iff_restrict hB.measurableSet.nullMeasurableSet).2
      (hrestrict_eq ▸ huB)
  have hG1H_mem : MemLp (B.indicator G1) q (volume.restrict (H : Set Half3)) :=
    (memLp_indicator_iff_restrict hB.measurableSet.nullMeasurableSet).2
      (hrestrict_eq ▸ hG1B)
  have hVU : V ≤ H := fun _ hw ↦ hw.2
  have hKU : K ∩ (H : Set Half3) ⊆ (V : Set Half3) := fun _ hw ↦ ⟨hKB hw.1, hw.2⟩
  have hwV_ext := hasWeakFDerivOn_indicator_of_subset hVU hK.isClosed hKU
    (hu.contDiff_smul_gradient hη_cd) (fun w _ hwK ↦ by simp [hη0 w hwK])
    (fun w _ hwK ↦ by simp [hη0 w hwK, hgr0 w hwK])
  have hwH : HasWeakFDerivOn volume H (B.indicator (fun w ↦ η w • u w))
      (fun w ↦ innerSL ℝ (B.indicator G1 w)) := by
    refine (hwV_ext.congr_ae ?_).congr_ae_deriv ?_
    · refine (ae_restrict_iff' H.isOpen.measurableSet).2 (ae_of_all _ fun w hwH ↦ ?_)
      by_cases hwB : w ∈ B
      · simp [Set.indicator_of_mem, V, hwB, hwH]
      · simp [Set.indicator_of_notMem, V, hwB]
    · refine (ae_restrict_iff' H.isOpen.measurableSet).2 (ae_of_all _ fun w hwH ↦ ?_)
      by_cases hwB : w ∈ B
      · simp [Set.indicator_of_mem, V, hwB, hwH, G1]
      · simp [Set.indicator_of_notMem, V, hwB]
  have hwk : HasWeakFDerivOn volume H (huH_mem.toLp _)
      (fun w ↦ innerSL ℝ (hG1H_mem.toLp _ w)) :=
    (hwH.congr_ae huH_mem.coeFn_toLp.symm).congr_ae_deriv
      (hG1H_mem.coeFn_toLp.mono fun _ hw ↦ congrArg (innerSL ℝ) hw.symm)
  let pr : W1p (volume : Measure Half3) H q := W1p.mk _ _ hwk
  have hval : W1p.value pr =ᵐ[volume.restrict (H : Set Half3)] B.indicator (fun w ↦ η w • u w) :=
    congrArg (fun f : Lp ℝ q _ ↦ (f : Half3 → ℝ)) (W1p.value_mk _ _ hwk) ▸ huH_mem.coeFn_toLp
  have hgrad : W1p.gradient pr =ᵐ[volume.restrict (H : Set Half3)] B.indicator G1 :=
    congrArg (fun f : Lp Half3 q _ ↦ (f : Half3 → Half3)) (W1p.gradient_mk _ _ hwk) ▸
      hG1H_mem.coeFn_toLp
  refine ⟨pr, hval, hgrad, ?_⟩
  filter_upwards [hval.filter_mono (le_of_eq (congrArg ae (by
    rw [halfSpaceSet_eq_normalHalfSpace])))] with w hw hwK
  rw [hw]; by_cases hwB : w ∈ B
  · simp [Set.indicator_of_mem hwB, hη0 w hwK]
  · rw [Set.indicator_of_notMem hwB]

/-- Construct the pulled-back cutoff pressure pair `(prRe, prIm) ∈ W^{1,q}(H)^2` for arbitrary
nested radii `0 < r₁ < r₂ ≤ fc.radius` and prove its explicit complex gradient formula on
`halfSpaceSet`. -/
public theorem boundary_cutoff_pres_field {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) {L : ℝ≥0}
    (hL_fwd : LipschitzWith L (fun w ↦ (fc.deriv w : Half3 →L[ℝ] Euclid3)))
    {r₁ r₂ : ℝ} (_hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ ≤ fc.radius)
    {pq : ℝ≥0∞} [Fact (1 ≤ pq)] {η : Half3 → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_supp : tsupport η ⊆ closedBall (0 : Half3) r₁)
    {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C} (c : ℂ)
    (hgradp : HasWeakGradScalarOn Ω p Dp)
    (hpq : MemLp (fun x ↦ p x - c) pq (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) r₂)))
    (hDpq : MemLp Dp pq (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) r₂))) :
    let B : Set Half3 := ball (0 : Half3) r₂
    ∃ prRe prIm : W1p (volume : Measure Half3) (normalHalfSpace 0) pq,
      (∀ᵐ w ∂(volume.restrict halfSpaceSet), w ∉ closedBall (0 : Half3) r₁ →
        W1p.value prRe w = 0) ∧
      (∀ᵐ w ∂(volume.restrict halfSpaceSet), w ∉ closedBall (0 : Half3) r₁ →
        W1p.value prIm w = 0) ∧
      ∀ a : Fin 3,
        (((gradEntryC (half3Basis a)).compLpL pq (volume.restrict halfSpaceSet)
              (lpOfNormalHalfSpaceL Half3 pq (W1p.gradient prRe)) +
            Complex.I • (gradEntryC (half3Basis a)).compLpL pq (volume.restrict halfSpaceSet)
              (lpOfNormalHalfSpaceL Half3 pq (W1p.gradient prIm)) :
            Lp ℂ pq (volume.restrict halfSpaceSet)) : Half3 → ℂ) =ᵐ[
              volume.restrict halfSpaceSet]
          B.indicator (fun w ↦
            (η w : ℂ) * (∑ m : Fin 3, (chartJacEntry fc Q m a w : ℂ) * rotGradP fc Q Dp w m) +
              ((fderiv ℝ η w (half3Basis a) : ℝ) : ℂ) * (p (fc.map w) - c)) := by
  intro B
  have hgrad_sub : HasWeakGradScalarOn Ω (fun x ↦ p x - c) Dp := fun k ↦ by
    have hc0 : HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k) (fun _ ↦ c) 0 := by
      refine ⟨?_, ?_⟩
      · have h := hasMultiIndexWeakDeriv_of_contDiff (Ω := Ω) (unitMultiIndex k)
          (contDiff_const (c := c.re))
        have hz : multiIndexPartialDeriv (unitMultiIndex k) (fun _ : Euclid3 ↦ c.re) = 0 := by
          ext x; simp [multiIndexPartialDeriv_unitMultiIndex]
        rwa [hz] at h
      · have h := hasMultiIndexWeakDeriv_of_contDiff (Ω := Ω) (unitMultiIndex k)
          (contDiff_const (c := c.im))
        have hz : multiIndexPartialDeriv (unitMultiIndex k) (fun _ : Euclid3 ↦ c.im) = 0 := by
          ext x; simp [multiIndexPartialDeriv_unitMultiIndex]
        rwa [hz] at h
    simpa using (hgradp k).sub hc0
  obtain ⟨hwRe, hwIm⟩ := hasWeakFDerivOn_re_im_of_hasWeakGradScalarOn hΩ hgrad_sub
  have hp_comp := memLp_comp_chartMap_bpos fc hr₂ hpq
  have hpRe_mem : MemLp (fun w ↦ (p (fc.map w) - c).re) pq
      (volume.restrict (B ∩ halfSpaceSet)) :=
    hp_comp.mono (Complex.continuous_re.comp_aestronglyMeasurable hp_comp.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (p (fc.map w) - c))
  have hpIm_mem : MemLp (fun w ↦ (p (fc.map w) - c).im) pq
      (volume.restrict (B ∩ halfSpaceSet)) :=
    hp_comp.mono (Complex.continuous_im.comp_aestronglyMeasurable hp_comp.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm (p (fc.map w) - c))
  let gRe : Half3 → Half3 := fun w ↦ ∑ a : Fin 3,
    (∑ m : Fin 3, chartJacEntry fc Q m a w * (rotGradP fc Q Dp w m).re) • half3Basis a
  let gIm : Half3 → Half3 := fun w ↦ ∑ a : Fin 3,
    (∑ m : Fin 3, chartJacEntry fc Q m a w * (rotGradP fc Q Dp w m).im) • half3Basis a
  have hmul_J {m a : Fin 3} {f : Half3 → ℝ}
      (hf : MemLp f pq (volume.restrict (B ∩ halfSpaceSet))) :
      MemLp (fun w ↦ chartJacEntry fc Q m a w * f w) pq (volume.restrict (B ∩ halfSpaceSet)) :=
    (hf.norm.const_mul fc.derivBound).mono'
      ((lipschitzWith_chartJacEntry hL_fwd m a).continuous.aestronglyMeasurable.mul
        hf.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_chartJacEntry_le fc Q m a w) (norm_nonneg _))
  have hgRe_mem : MemLp gRe pq (volume.restrict (B ∩ halfSpaceSet)) :=
    memLp_half3_sum fun a ↦ memLp_finsetSum Finset.univ fun m _ ↦ hmul_J <| by
      simp_rw [rotGradP_re]
      exact memLp_finsetSum Finset.univ fun k _ ↦
        (memLp_real_comp_chartMap fc hr₂ hDpq k).1.const_mul (chartRotMat Q k m)
  have hgIm_mem : MemLp gIm pq (volume.restrict (B ∩ halfSpaceSet)) :=
    memLp_half3_sum fun a ↦ memLp_finsetSum Finset.univ fun m _ ↦ hmul_J <| by
      simp_rw [rotGradP_im]
      exact memLp_finsetSum Finset.univ fun k _ ↦
        (memLp_real_comp_chartMap fc hr₂ hDpq k).2.const_mul (chartRotMat Q k m)
  have hpullRe := hasWeakFDerivOn_comp_chartMap_scalar hΩ fc Q hr₂ hwRe
  have hpullIm := hasWeakFDerivOn_comp_chartMap_scalar hΩ fc Q hr₂ hwIm
  have hgRe_eq : (fun w ↦ innerSL ℝ (gRe w)) = fun w ↦ innerSL ℝ
      (∑ a : Fin 3, (∑ m : Fin 3, chartJacEntry fc Q m a w *
        ∑ k : Fin 3, chartRotMat Q k m * (reVecC (Dp (fc.map w))).ofLp k) • half3Basis a) := by
    funext w; congr 1
    simp only [gRe, rotGradP_re, reVecC_apply]
  have hgIm_eq : (fun w ↦ innerSL ℝ (gIm w)) = fun w ↦ innerSL ℝ
      (∑ a : Fin 3, (∑ m : Fin 3, chartJacEntry fc Q m a w *
        ∑ k : Fin 3, chartRotMat Q k m * (imVecC (Dp (fc.map w))).ofLp k) • half3Basis a) := by
    funext w; congr 1
    simp only [gIm, rotGradP_im, imVecC_apply]
  have hK : IsCompact (closedBall (0 : Half3) r₁) := isCompact_closedBall 0 r₁
  have hKB : closedBall (0 : Half3) r₁ ⊆ B := closedBall_subset_ball hr₁₂
  obtain ⟨prRe, _, hprRe_g, hprRe_s⟩ := exists_halfSpace_cutoff_w1p hK isOpen_ball hKB hη_cd
    hη_supp (hgRe_eq.symm ▸ hpullRe) hpRe_mem hgRe_mem
  obtain ⟨prIm, _, hprIm_g, hprIm_s⟩ := exists_halfSpace_cutoff_w1p hK isOpen_ball hKB hη_cd
    hη_supp (hgIm_eq.symm ▸ hpullIm) hpIm_mem hgIm_mem
  refine ⟨prRe, prIm, hprRe_s, hprIm_s, fun a ↦ ?_⟩
  let gL := (gradEntryC (half3Basis a)).compLpL pq (volume.restrict halfSpaceSet)
  let uRe := lpOfNormalHalfSpaceL Half3 pq (W1p.gradient prRe)
  let uIm := lpOfNormalHalfSpaceL Half3 pq (W1p.gradient prIm)
  have hgRe_ae : (W1p.gradient prRe : Half3 → Half3) =ᵐ[volume.restrict halfSpaceSet]
      B.indicator (fun w ↦ η w • gRe w + (p (fc.map w) - c).re • ∇ η w) :=
    hprRe_g.filter_mono (le_of_eq (congrArg ae (by rw [halfSpaceSet_eq_normalHalfSpace])))
  have hgIm_ae : (W1p.gradient prIm : Half3 → Half3) =ᵐ[volume.restrict halfSpaceSet]
      B.indicator (fun w ↦ η w • gIm w + (p (fc.map w) - c).im • ∇ η w) :=
    hprIm_g.filter_mono (le_of_eq (congrArg ae (by rw [halfSpaceSet_eq_normalHalfSpace])))
  have hinner_sum : ∀ (coeff : Fin 3 → ℝ),
      ⟪half3Basis a, ∑ b : Fin 3, coeff b • half3Basis b⟫_ℝ = coeff a := fun coeff ↦ by
    rw [inner_sum]
    simp only [real_inner_smul_right, orthonormal_iff_ite.1 half3Basis.orthonormal,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  filter_upwards [Lp.coeFn_add (gL uRe) (Complex.I • gL uIm), Lp.coeFn_smul Complex.I (gL uIm),
    (gradEntryC (half3Basis a)).coeFn_compLpL uRe, (gradEntryC (half3Basis a)).coeFn_compLpL uIm,
    coeFn_lpOfNormalHalfSpaceL (W1p.gradient prRe),
    coeFn_lpOfNormalHalfSpaceL (W1p.gradient prIm), hgRe_ae, hgIm_ae]
    with w e1 e2 e3 e4 e5 e6 e7 e8
  change ((gL uRe + Complex.I • gL uIm : Lp ℂ pq (volume.restrict halfSpaceSet)) : Half3 → ℂ) w = _
  rw [e1, Pi.add_apply, e2, Pi.smul_apply, e3, e4, e5, e6, e7, e8, gradEntryC_apply,
    gradEntryC_apply]
  by_cases hw : w ∈ B
  · simp only [Set.indicator_of_mem hw, inner_add_right, real_inner_smul_right]
    have hgr_a : ⟪half3Basis a, ∇ η w⟫_ℝ = fderiv ℝ η w (half3Basis a) := by
      rw [real_inner_comm, inner_gradient_left]
    rw [hgr_a, hinner_sum, hinner_sum]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Fin.sum_univ_three, smul_eq_mul] <;>
      ring
  · simp only [Set.indicator_of_notMem hw, inner_zero_right, Complex.ofReal_zero, smul_zero,
      add_zero]

end CutoffPressure

end PaperLib.Analysis.StokesOseenExterior
