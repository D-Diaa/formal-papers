/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.WeylCylindricalMetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel

/-!
# Weyl Cylindrical Spacetimes: Christoffel Symbols, Curvature, and Vacuum Einstein Equations

This module computes the Levi-Civita Christoffel symbols, Riemann curvature tensor, and Ricci
tensor of the general time-dependent diagonal Weyl cylindrical metric `weylCylindricalMetric`
on `WeylCylindricalSpace = ℝ × WeylPosReal × WeylAngleCircle × ℝ`, proves the main vacuum
Einstein theorem reducing `Ric = 0` to the cylindrical wave equation and first-order `γ`
integrability system, and exhibits both the flat Minkowski witness and a non-stationary,
non-Ricci-flat negative witness.

## Main declarations

* `weylChristoffel`, `christoffelSymbol_weylCylindricalMetric_eq`: explicit Christoffel symbols of
  `weylCylindricalMetric ψ γ` in coordinate charts.
* `curvatureTensor_weylCylindricalMetric_coord`, `weylRicciCoeff`,
  `ricciTensor_weylCylindricalMetric_basis`: explicit coordinate curvature and Ricci components.
* `ricciTensor_weylCylindricalMetric_eq_zero`, `scalarCurvature_weylCylindricalMetric_eq_zero`:
  main vacuum Einstein and scalar-flatness theorems.
* `minkowskiCylindricalMetric`, `isLorentzianMetric_minkowskiCylindricalMetric`,
  `curvatureTensor_minkowskiCylindricalMetric_eq_zero`,
  `ricciTensor_minkowskiCylindricalMetric_eq_zero`,
  `isKillingField_weylDt_minkowskiCylindricalMetric`: flat Minkowski positive witness.
* `nonVacuumWeylMetric`, `ricciTensor_nonVacuumWeylMetric_weylDt`,
  `ricciTensor_nonVacuumWeylMetric_ne_zero`, `scalarCurvature_nonVacuumWeylMetric`,
  `not_isKillingField_weylDt_nonVacuumWeylMetric`: non-stationary, non-Ricci-flat negative witness.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set
open TauCeti.Manifold VectorField
open scoped ContDiff Matrix Manifold Topology

noncomputable section

namespace Lorentzian

/-! ### 1. Chart Metric Derivatives and Christoffel Symbols -/

/-- Explicit Christoffel symbol `Γ^k_{ij}(t, r)` of `weylCylindricalMetric ψ γ` in the coordinate
frame `(∂_t, ∂_ρ, ∂_φ, ∂_z)`. -/
def weylChristoffel (ψ γ : ℝ → ℝ → ℝ) (t r : ℝ) (i j k : Fin 4) : ℝ :=
  let ψt := deriv (fun s ↦ ψ s r) t
  let ψr := deriv (fun s ↦ ψ t s) r
  let γt := deriv (fun s ↦ γ s r) t
  let γr := deriv (fun s ↦ γ t s) r
  match k with
  | 0 => match i with
    | 0 => match j with | 0 => γt - ψt | 1 => γr - ψr | 2 => 0 | 3 => 0
    | 1 => match j with | 0 => γr - ψr | 1 => γt - ψt | 2 => 0 | 3 => 0
    | 2 => match j with
      | 0 => 0 | 1 => 0 | 2 => -(r ^ 2 * ψt * Real.exp (-2 * γ t r)) | 3 => 0
    | 3 => match j with
      | 0 => 0 | 1 => 0 | 2 => 0 | 3 => ψt * Real.exp (4 * ψ t r - 2 * γ t r)
  | 1 => match i with
    | 0 => match j with | 0 => γr - ψr | 1 => γt - ψt | 2 => 0 | 3 => 0
    | 1 => match j with | 0 => γt - ψt | 1 => γr - ψr | 2 => 0 | 3 => 0
    | 2 => match j with
      | 0 => 0 | 1 => 0 | 2 => r * (r * ψr - 1) * Real.exp (-2 * γ t r) | 3 => 0
    | 3 => match j with
      | 0 => 0 | 1 => 0 | 2 => 0 | 3 => -(ψr * Real.exp (4 * ψ t r - 2 * γ t r))
  | 2 => match i with
    | 0 => match j with | 0 => 0 | 1 => 0 | 2 => -ψt | 3 => 0
    | 1 => match j with | 0 => 0 | 1 => 0 | 2 => r⁻¹ - ψr | 3 => 0
    | 2 => match j with | 0 => -ψt | 1 => r⁻¹ - ψr | 2 => 0 | 3 => 0
    | 3 => 0
  | 3 => match i with
    | 0 => match j with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => ψt
    | 1 => match j with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => ψr
    | 2 => 0
    | 3 => match j with | 0 => ψt | 1 => ψr | 2 => 0 | 3 => 0

private theorem hasDerivAt_weylRho {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Set.univ ×ˢ Set.Ioi 0))
    (t : ℝ) {r : ℝ} (hr : r ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt (fun s ↦ f t s) (deriv (fun s ↦ f t s) r) r :=
  (((hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hs ↦ ⟨trivial, hs⟩).contDiffAt
    (isOpen_Ioi.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt

private theorem fderiv_weylEval {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Set.univ ×ˢ Set.Ioi 0))
    {t r : ℝ} (hr : r ∈ Set.Ioi (0 : ℝ)) (φc zc : ℝ) (m : Fin 4) :
    fderiv ℝ (fun z : ℝ × ℝ × ℝ × ℝ ↦ f z.1 z.2.1) (t, r, φc, zc) (weylCoordBasis m) =
      match m with
      | 0 => deriv (fun s ↦ f s r) t
      | 1 => deriv (fun s ↦ f t s) r
      | 2 => 0
      | 3 => 0 := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) (t, r) :=
    (hf.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hr⟩)).differentiableAt
      (by simp)
  have hcomp : HasFDerivAt (Function.uncurry f ∘ ((weylProj 0).prod (weylProj 1)))
      ((fderiv ℝ (Function.uncurry f) (t, r)).comp ((weylProj 0).prod (weylProj 1)))
      (t, r, φc, zc) :=
    hdiff.hasFDerivAt.comp (t, r, φc, zc) ((weylProj 0).prod (weylProj 1)).hasFDerivAt
  rw [show (fun z : ℝ × ℝ × ℝ × ℝ ↦ f z.1 z.2.1) =
    Function.uncurry f ∘ ((weylProj 0).prod (weylProj 1)) from rfl, hcomp.fderiv]
  change fderiv ℝ (Function.uncurry f) (t, r)
    ((weylCoordBasis m).1, (weylCoordBasis m).2.1) = _
  fin_cases m <;> dsimp
  · have hdt : HasDerivAt (fun s ↦ (s, r)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t r)
    rw [show ((weylCoordBasis 0).1, (weylCoordBasis 0).2.1) = (1, 0) by simp]
    exact (hdiff.hasFDerivAt.comp_hasDerivAt t hdt).deriv.symm
  · have hdr : HasDerivAt (fun s ↦ (t, s)) (0, 1) r :=
      (hasDerivAt_const r t).prodMk (hasDerivAt_id r)
    rw [show ((weylCoordBasis 1).1, (weylCoordBasis 1).2.1) = (0, 1) by simp]
    exact (hdiff.hasFDerivAt.comp_hasDerivAt r hdr).deriv.symm
  · rw [show ((weylCoordBasis 2).1, (weylCoordBasis 2).2.1) = (0, 0) by simp]; exact map_zero _
  · rw [show ((weylCoordBasis 3).1, (weylCoordBasis 3).2.1) = (0, 0) by simp]; exact map_zero _

section WeylChristoffel

variable (ψ γ : ℝ → ℝ → ℝ)
  (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Set.univ ×ˢ Set.Ioi 0))
  (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (Set.univ ×ˢ Set.Ioi 0))

private theorem chartMetric_weylCylindricalMetric_basis (x₀ : WeylCylindricalSpace)
    {z : ℝ × ℝ × ℝ × ℝ} (hz : z ∈ (extChartAt weylModel x₀).target) (a b : Fin 4) :
    (weylCylindricalMetric ψ γ hψ hγ).chartMetric x₀ z (weylCoordBasis a) (weylCoordBasis b) =
      if a = b then weylDiagWeight ψ γ z.1 z.2.1 a else 0 := by
  rw [(weylCylindricalMetric ψ γ hψ hγ).chartMetric_apply hz]
  have hy_src := (extChartAt weylModel x₀).map_target hz
  rw [trivializationAt_weylCylindricalSpace_symm hy_src,
    trivializationAt_weylCylindricalSpace_symm hy_src]
  change weylCylindricalMetric ψ γ hψ hγ ((extChartAt weylModel x₀).symm z)
      (weylCoordBasis a) (weylCoordBasis b) = _
  rw [weylCylindricalMetric_basis, extChartAt_weylCylindricalSpace_symm_fst,
    (extChartAt_weylCylindricalSpace_target_pos hz).2]
  split_ifs <;> fin_cases a <;> rfl

private theorem fderiv_chartMetric_weylCylindricalMetric_basis {x₀ y : WeylCylindricalSpace}
    (hy : y ∈ (extChartAt weylModel x₀).source) (m a b : Fin 4) :
    fderiv ℝ ((weylCylindricalMetric ψ γ hψ hγ).chartMetric x₀) (extChartAt weylModel x₀ y)
        (weylCoordBasis m) (weylCoordBasis a) (weylCoordBasis b) =
      if a = b then
        match m with
        | 0 => deriv (fun s ↦ weylDiagWeight ψ γ s (y.2.1 : ℝ) a) y.1
        | 1 => deriv (fun s ↦ weylDiagWeight ψ γ y.1 s a) (y.2.1 : ℝ)
        | 2 => 0
        | 3 => 0
      else 0 := by
  let g := weylCylindricalMetric ψ γ hψ hγ; let z := extChartAt weylModel x₀ y
  have hint : z ∈ interior (Set.range weylModel) := by rw [ModelWithCorners.range_eq_univ]; simp
  have hd : DifferentiableAt ℝ (g.chartMetric x₀) z :=
    (g.contDiffAt_chartMetric hy hint).differentiableAt (by simp)
  let ev : ((ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (weylCoordBasis b)).comp
      (ContinuousLinearMap.apply ℝ ((ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ) (weylCoordBasis a))
  have hev : fderiv ℝ (fun z' ↦ g.chartMetric x₀ z' (weylCoordBasis a) (weylCoordBasis b)) z =
      ev.comp (fderiv ℝ (g.chartMetric x₀) z) := (ev.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  have hlhs :
      fderiv ℝ (g.chartMetric x₀) z (weylCoordBasis m) (weylCoordBasis a) (weylCoordBasis b) =
        fderiv ℝ (fun z' ↦ g.chartMetric x₀ z' (weylCoordBasis a) (weylCoordBasis b)) z
          (weylCoordBasis m) := by
    rw [hev]; rfl
  rw [hlhs]
  have htarget : (extChartAt weylModel x₀).target ∈ 𝓝 z := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
    exact extChartAt_target_mem_nhdsWithin' hy
  have heq : (fun z' ↦ g.chartMetric x₀ z' (weylCoordBasis a) (weylCoordBasis b)) =ᶠ[𝓝 z]
      fun z' ↦ if a = b then weylDiagWeight ψ γ z'.1 z'.2.1 a else 0 :=
    Filter.eventually_of_mem htarget fun z' hz' ↦
      chartMetric_weylCylindricalMetric_basis ψ γ hψ hγ x₀ hz' a b
  rw [heq.fderiv_eq]
  split_ifs with hab
  · subst hab
    rw [show z = (y.1, (y.2.1 : ℝ), z.2.2.1, z.2.2.2) from
      Prod.ext (extChartAt_weylCylindricalSpace_apply_fst x₀ y)
        (Prod.ext (extChartAt_weylCylindricalSpace_apply_rho x₀ y) (Prod.ext rfl rfl))]
    exact fderiv_weylEval (contDiffOn_weylDiagWeight hψ hγ a) y.2.1.2 z.2.2.1 z.2.2.2 m
  · simp

include hψ hγ in
private theorem deriv_weylDiagWeight_t (t : ℝ) {r : ℝ} (hr : r ∈ Set.Ioi (0 : ℝ)) (a : Fin 4) :
    deriv (fun s ↦ weylDiagWeight ψ γ s r a) t =
      match a with
      | 0 => -(2 * (deriv (fun s ↦ γ s r) t - deriv (fun s ↦ ψ s r) t) *
          Real.exp (2 * (γ t r - ψ t r)))
      | 1 => 2 * (deriv (fun s ↦ γ s r) t - deriv (fun s ↦ ψ s r) t) *
          Real.exp (2 * (γ t r - ψ t r))
      | 2 => -(2 * r ^ 2 * deriv (fun s ↦ ψ s r) t * Real.exp (-2 * ψ t r))
      | 3 => 2 * deriv (fun s ↦ ψ s r) t * Real.exp (2 * ψ t r) := by
  have hdψ := hasDerivAt_weylT hψ t hr; have hdγ := hasDerivAt_weylT hγ t hr
  have h0 : HasDerivAt (fun s ↦ 2 * (γ s r - ψ s r))
      (2 * (deriv (fun s ↦ γ s r) t - deriv (fun s ↦ ψ s r) t)) t := by
    simpa only [Pi.sub_apply] using (hdγ.sub hdψ).const_mul 2
  fin_cases a <;> dsimp
  · exact (h0.exp.neg).deriv.trans (by ring)
  · exact (h0.exp).deriv.trans (by ring)
  · exact (((hdψ.const_mul (-2)).exp).const_mul (r ^ 2)).deriv.trans (by ring)
  · exact ((hdψ.const_mul 2).exp).deriv.trans (by ring)

include hψ hγ in
private theorem deriv_weylDiagWeight_rho (t : ℝ) {r : ℝ} (hr : r ∈ Set.Ioi (0 : ℝ)) (a : Fin 4) :
    deriv (fun s ↦ weylDiagWeight ψ γ t s a) r =
      match a with
      | 0 => -(2 * (deriv (fun s ↦ γ t s) r - deriv (fun s ↦ ψ t s) r) *
          Real.exp (2 * (γ t r - ψ t r)))
      | 1 => 2 * (deriv (fun s ↦ γ t s) r - deriv (fun s ↦ ψ t s) r) *
          Real.exp (2 * (γ t r - ψ t r))
      | 2 => (2 * r - 2 * r ^ 2 * deriv (fun s ↦ ψ t s) r) * Real.exp (-2 * ψ t r)
      | 3 => 2 * deriv (fun s ↦ ψ t s) r * Real.exp (2 * ψ t r) := by
  have hdψ := hasDerivAt_weylRho hψ t hr; have hdγ := hasDerivAt_weylRho hγ t hr
  have h0 : HasDerivAt (fun s ↦ 2 * (γ t s - ψ t s))
      (2 * (deriv (fun s ↦ γ t s) r - deriv (fun s ↦ ψ t s) r)) r := by
    simpa only [Pi.sub_apply] using (hdγ.sub hdψ).const_mul 2
  fin_cases a <;> dsimp
  · exact (h0.exp.neg).deriv.trans (by ring)
  · exact (h0.exp).deriv.trans (by ring)
  · exact ((hasDerivAt_pow 2 r).mul ((hdψ.const_mul (-2)).exp)).deriv.trans (by ring)
  · exact ((hdψ.const_mul 2).exp).deriv.trans (by ring)

/-- Explicit coordinate formula for all Christoffel symbols `Γ^k_{ij}` of the Levi-Civita
connection of `weylCylindricalMetric ψ γ` in any chart `(extChartAt weylModel x₀)`. -/
theorem christoffelSymbol_weylCylindricalMetric_eq
    {x₀ y : WeylCylindricalSpace} (hy : y ∈ (extChartAt weylModel x₀).source) (i j k : Fin 4) :
    christoffelSymbol weylModel weylCoordBasis
        (trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace weylModel) x₀)
        (weylCylindricalMetric ψ γ hψ hγ).leviCivitaConnection i j k y =
      weylChristoffel ψ γ y.1 (y.2.1 : ℝ) i j k := by
  let g := weylCylindricalMetric ψ γ hψ hγ
  have hint : extChartAt weylModel x₀ y ∈ interior (Set.range weylModel) := by
    rw [ModelWithCorners.range_eq_univ]; simp
  rw [(g.isLeviCivitaConnection_leviCivitaConnection).christoffelSymbol_eq weylCoordBasis hy hint]
  have hgram : LinearMap.toMatrix₂ weylCoordBasis weylCoordBasis
      (g.chartMetric x₀ (extChartAt weylModel x₀ y)).toBilinForm =
      Matrix.diagonal (weylDiagWeight ψ γ y.1 (y.2.1 : ℝ)) := by
    ext a b
    rw [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
      chartMetric_weylCylindricalMetric_basis ψ γ hψ hγ x₀
        ((extChartAt weylModel x₀).map_source hy) a b,
      extChartAt_weylCylindricalSpace_apply_fst, extChartAt_weylCylindricalSpace_apply_rho]
    simp [Matrix.diagonal_apply]
  have hr : (y.2.1 : ℝ) ≠ 0 := y.2.1.2.ne'
  set eα := Real.exp (2 * (γ y.1 (y.2.1 : ℝ) - ψ y.1 (y.2.1 : ℝ)))
  set ep := Real.exp (2 * ψ y.1 (y.2.1 : ℝ)); set em := Real.exp (-2 * ψ y.1 (y.2.1 : ℝ))
  have hne1 : eα ≠ 0 := Real.exp_ne_zero _; have hne2 : ep ≠ 0 := Real.exp_ne_zero _
  have hne3 : em ≠ 0 := Real.exp_ne_zero _
  have hw_ne (a : Fin 4) : weylDiagWeight ψ γ y.1 (y.2.1 : ℝ) a ≠ 0 := by
    fin_cases a <;> dsimp
    · exact neg_ne_zero.mpr hne1
    · exact hne1
    · exact mul_ne_zero (pow_ne_zero 2 hr) hne3
    · exact hne2
  have hinv_eq : (Matrix.diagonal (weylDiagWeight ψ γ y.1 (y.2.1 : ℝ)))⁻¹ =
      Matrix.diagonal (fun a ↦ (weylDiagWeight ψ γ y.1 (y.2.1 : ℝ) a)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
    ext a b; rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (h ▸ hw_ne a)
    · rfl
  rw [hgram, hinv_eq]
  have hinv_diag (l : Fin 4) :
      Matrix.diagonal (fun a ↦ (weylDiagWeight ψ γ y.1 (y.2.1 : ℝ) a)⁻¹) k l =
        if k = l then (weylDiagWeight ψ γ y.1 (y.2.1 : ℝ) k)⁻¹ else 0 :=
    Matrix.diagonal_apply _ _ _
  dsimp only [g]
  simp_rw [hinv_diag, fderiv_chartMetric_weylCylindricalMetric_basis ψ γ hψ hγ hy]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hdt (a : Fin 4) := deriv_weylDiagWeight_t ψ γ hψ hγ y.1 y.2.1.2 a
  have hdr (a : Fin 4) := deriv_weylDiagWeight_rho ψ γ hψ hγ y.1 y.2.1.2 a
  have heα_eq : Real.exp (2 * (γ y.1 (y.2.1 : ℝ) - ψ y.1 (y.2.1 : ℝ))) = eα := rfl
  have hep_eq : Real.exp (2 * ψ y.1 (y.2.1 : ℝ)) = ep := rfl
  have hem_eq : Real.exp (-2 * ψ y.1 (y.2.1 : ℝ)) = em := rfl
  simp_rw [hdt, hdr, heα_eq, hep_eq, hem_eq]
  have hexp_c1 : Real.exp (4 * ψ y.1 (y.2.1 : ℝ) - 2 * γ y.1 (y.2.1 : ℝ)) = ep * eα⁻¹ := by
    dsimp [ep, eα]; rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have hexp_c2 : Real.exp (-2 * γ y.1 (y.2.1 : ℝ)) = em * eα⁻¹ := by
    dsimp [em, eα]; rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  fin_cases k <;> dsimp
  · rw [heα_eq]
    fin_cases i <;> fin_cases j <;> dsimp [weylChristoffel] <;>
      first | (rw [hexp_c1]; field_simp; ring) | (rw [hexp_c2]; field_simp; ring) |
        (field_simp; ring)
  · rw [heα_eq]
    fin_cases i <;> fin_cases j <;> dsimp [weylChristoffel] <;>
      first | (rw [hexp_c1]; field_simp; ring) | (rw [hexp_c2]; field_simp; ring) |
        (field_simp; ring)
  · rw [hem_eq]
    fin_cases i <;> fin_cases j <;> dsimp [weylChristoffel] <;> (field_simp; ring)
  · rw [hep_eq]
    fin_cases i <;> fin_cases j <;> dsimp [weylChristoffel] <;> (field_simp; ring)

end WeylChristoffel

/-! ### 2. Curvature Tensor, Ricci Tensor, and the Vacuum Einstein Theorem -/

private theorem contDiffOn_weylDt {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Set.univ ×ˢ Set.Ioi 0)) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t r ↦ deriv (fun s ↦ f s r) t))
      (Set.univ ×ˢ Set.Ioi 0) := by
  have hU : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hc : ContDiffOn ℝ ∞ (fun _ : ℝ × ℝ ↦ ((1, 0) : ℝ × ℝ)) (Set.univ ×ˢ Set.Ioi 0) :=
    contDiffOn_const
  refine ((hf.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply hc).congr fun p hp ↦ ?_
  have hd := (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hdt : HasDerivAt (fun s ↦ (s, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hd.hasFDerivAt.comp_hasDerivAt p.1 hdt).deriv

private theorem contDiffOn_weylDrho {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Set.univ ×ˢ Set.Ioi 0)) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t r ↦ deriv (fun s ↦ f t s) r))
      (Set.univ ×ˢ Set.Ioi 0) := by
  have hU : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hc : ContDiffOn ℝ ∞ (fun _ : ℝ × ℝ ↦ ((0, 1) : ℝ × ℝ)) (Set.univ ×ˢ Set.Ioi 0) :=
    contDiffOn_const
  refine ((hf.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply hc).congr fun p hp ↦ ?_
  have hd := (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hdr : HasDerivAt (fun s ↦ (p.1, s)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hd.hasFDerivAt.comp_hasDerivAt p.2 hdr).deriv

private theorem deriv_deriv_weyl_comm {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Set.univ ×ˢ Set.Ioi 0))
    (t : ℝ) {r : ℝ} (hr : r ∈ Set.Ioi (0 : ℝ)) :
    deriv (fun s ↦ deriv (fun u ↦ f s u) r) t =
      deriv (fun s ↦ deriv (fun u ↦ f u s) t) r := by
  have hU : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hF := hf.contDiffAt (hU.mem_nhds
    (⟨trivial, hr⟩ : (t, r) ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)))
  have hfd := (hF.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt one_ne_zero
  have heq1 : (fun s ↦ deriv (fun u ↦ f s u) r) =
      fun s ↦ fderiv ℝ (Function.uncurry f) (s, r) (0, 1) := by
    funext s
    have hd := (hf.contDiffAt (hU.mem_nhds
      (⟨trivial, hr⟩ : (s, r) ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)))).differentiableAt (by simp)
    have hdr : HasDerivAt (fun u ↦ (s, u)) (0, 1) r :=
      (hasDerivAt_const r s).prodMk (hasDerivAt_id r)
    exact (hd.hasFDerivAt.comp_hasDerivAt r hdr).deriv
  have heq2 : (fun s ↦ deriv (fun u ↦ f u s) t) =ᶠ[𝓝 r]
      fun s ↦ fderiv ℝ (Function.uncurry f) (t, s) (1, 0) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    have hd := (hf.contDiffAt (hU.mem_nhds
      (⟨trivial, hs⟩ : (t, s) ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)))).differentiableAt (by simp)
    have hdt : HasDerivAt (fun u ↦ (u, s)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
    exact (hd.hasFDerivAt.comp_hasDerivAt t hdt).deriv
  have hdt0 : HasDerivAt (fun s ↦ (s, r)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t r)
  have hdr0 : HasDerivAt (fun s ↦ (t, s)) (0, 1) r :=
    (hasDerivAt_const r t).prodMk (hasDerivAt_id r)
  have h1 : deriv (fun s ↦ deriv (fun u ↦ f s u) r) t =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t, r) (1, 0) (0, 1) := by
    rw [heq1]
    exact (((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp (t, r)
      hfd.hasFDerivAt).comp_hasDerivAt t hdt0).deriv
  have h2 : deriv (fun s ↦ deriv (fun u ↦ f u s) t) r =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t, r) (0, 1) (1, 0) := by
    rw [heq2.deriv_eq]
    exact (((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp (t, r)
      hfd.hasFDerivAt).comp_hasDerivAt r hdr0).deriv
  rw [h1, h2, (hF.isSymmSndFDerivAt (by simp)).eq]

private theorem contDiffOn_weylChristoffel {ψ γ : ℝ → ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Set.univ ×ˢ Set.Ioi 0))
    (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (Set.univ ×ˢ Set.Ioi 0)) (i j k : Fin 4) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t r ↦ weylChristoffel ψ γ t r i j k))
      (Set.univ ×ˢ Set.Ioi 0) := by
  have hψt := contDiffOn_weylDt hψ; have hψr := contDiffOn_weylDrho hψ
  have hγt := contDiffOn_weylDt hγ; have hγr := contDiffOn_weylDrho hγ
  have h_e2γ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ Real.exp (-2 * γ p.1 p.2))
      (Set.univ ×ˢ Set.Ioi 0) := (contDiffOn_const.mul hγ).exp
  have h_e42 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ Real.exp (4 * ψ p.1 p.2 - 2 * γ p.1 p.2))
      (Set.univ ×ˢ Set.Ioi 0) := ((contDiffOn_const.mul hψ).sub (contDiffOn_const.mul hγ)).exp
  have h00 : ContDiffOn ℝ ∞
      (Function.uncurry (fun t r ↦ deriv (fun s ↦ γ s r) t - deriv (fun s ↦ ψ s r) t))
      (Set.univ ×ˢ Set.Ioi 0) := hγt.sub hψt
  have h01 : ContDiffOn ℝ ∞
      (Function.uncurry (fun t r ↦ deriv (fun s ↦ γ t s) r - deriv (fun s ↦ ψ t s) r))
      (Set.univ ×ˢ Set.Ioi 0) := hγr.sub hψr
  have h22_0 : ContDiffOn ℝ ∞ (Function.uncurry (fun t r ↦
      -(r ^ 2 * deriv (fun s ↦ ψ s r) t * Real.exp (-2 * γ t r)))) (Set.univ ×ˢ Set.Ioi 0) :=
    (((contDiffOn_snd.pow 2).mul hψt).mul h_e2γ).neg
  have h33_0 : ContDiffOn ℝ ∞ (Function.uncurry (fun t r ↦
      deriv (fun s ↦ ψ s r) t * Real.exp (4 * ψ t r - 2 * γ t r))) (Set.univ ×ˢ Set.Ioi 0) :=
    hψt.mul h_e42
  have h22_1 : ContDiffOn ℝ ∞ (Function.uncurry (fun t r ↦
      r * (r * deriv (fun s ↦ ψ t s) r - 1) * Real.exp (-2 * γ t r))) (Set.univ ×ˢ Set.Ioi 0) :=
    (contDiffOn_snd.mul ((contDiffOn_snd.mul hψr).sub contDiffOn_const)).mul h_e2γ
  have h33_1 : ContDiffOn ℝ ∞ (Function.uncurry (fun t r ↦
      -(deriv (fun s ↦ ψ t s) r * Real.exp (4 * ψ t r - 2 * γ t r)))) (Set.univ ×ˢ Set.Ioi 0) :=
    (hψr.mul h_e42).neg
  have h12_2 : ContDiffOn ℝ ∞ (Function.uncurry (fun t r ↦
      r⁻¹ - deriv (fun s ↦ ψ t s) r)) (Set.univ ×ˢ Set.Ioi 0) :=
    (contDiffOn_snd.inv
      fun (_ : ℝ × ℝ) (hp : _ ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) ↦ hp.2.ne').sub hψr
  fin_cases k <;> fin_cases i <;> fin_cases j <;> dsimp [weylChristoffel] <;>
    first | exact contDiffOn_const | exact hψt | exact hψr | exact hψt.neg | exact h00 |
      exact h01 | exact h22_0 | exact h33_0 | exact h22_1 | exact h33_1 | exact h12_2

section WeylCurvature

variable (ψ γ : ℝ → ℝ → ℝ)
  (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Set.univ ×ˢ Set.Ioi 0))
  (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (Set.univ ×ˢ Set.Ioi 0))

/-- Explicit coordinate formula for the Riemann curvature tensor `R(∂_i, ∂_j)∂_k` of
`weylCylindricalMetric ψ γ` in the coordinate basis `weylCoordBasis`. -/
theorem curvatureTensor_weylCylindricalMetric_coord (x : WeylCylindricalSpace) (i j k l : Fin 4) :
    weylCoordBasis.repr ((weylCylindricalMetric ψ γ hψ hγ).leviCivitaConnection.curvatureTensor x
        (weylCoordBasis i) (weylCoordBasis j) (weylCoordBasis k)) l =
      mvfderiv weylModel (fun y ↦ weylChristoffel ψ γ y.1 (y.2.1 : ℝ) j k l) x
          (weylCoordField i x) -
        mvfderiv weylModel (fun y ↦ weylChristoffel ψ γ y.1 (y.2.1 : ℝ) i k l) x
          (weylCoordField j x) +
        ∑ m : Fin 4, (weylChristoffel ψ γ x.1 (x.2.1 : ℝ) j k m *
            weylChristoffel ψ γ x.1 (x.2.1 : ℝ) i m l -
          weylChristoffel ψ γ x.1 (x.2.1 : ℝ) i k m *
            weylChristoffel ψ γ x.1 (x.2.1 : ℝ) j m l) := by
  let g := weylCylindricalMetric ψ γ hψ hγ; let cov := g.leviCivitaConnection
  let e := trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace weylModel) x
  have hx_src : x ∈ (extChartAt weylModel x).source := mem_extChartAt_source x
  have hbase : x ∈ e.baseSet := by simp [e, TangentBundle.trivializationAt_baseSet]
  have hX (a : Fin 4) :
      ContMDiffOn weylModel weylModel.tangent ∞ (T% (e.localFrame weylCoordBasis a)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet ∞ weylCoordBasis a
  have hframe (a : Fin 4) {y : WeylCylindricalSpace}
      (hy : y ∈ (extChartAt weylModel x).source) :
      e.localFrame weylCoordBasis a y = weylCoordBasis a := localFrame_weylCylindricalSpace hy a
  have : IsManifold weylModel (1 + 1) WeylCylindricalSpace := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold weylModel (minSmoothness ℝ 3) WeylCylindricalSpace :=
    IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 (ℝ × ℝ × ℝ × ℝ)
      (TangentSpace weylModel : WeylCylindricalSpace → Type _) weylModel :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffCovariantDerivativeOn (ℝ × ℝ × ℝ × ℝ) 1 cov.toFun e.baseSet :=
    ⟨fun hY ↦ g.isLeviCivitaConnection_leviCivitaConnection.contMDiffOn (by simp) e.open_baseSet hY⟩
  have hframe_at (a : Fin 4) :
      e.localFrame weylCoordBasis a x = weylCoordBasisAt x a := hframe a hx_src
  have hb_eq : e.basisAt weylCoordBasis hbase = weylCoordBasisAt x := by
    apply DFunLike.ext; intro a
    exact (e.localFrame_apply_of_mem_baseSet weylCoordBasis hbase).symm.trans (hframe_at a)
  have hct :
      cov.curvatureTensor x (weylCoordBasisAt x i) (weylCoordBasisAt x j) (weylCoordBasisAt x k) =
        cov.curvatureOperator (e.localFrame weylCoordBasis i) (e.localFrame weylCoordBasis j)
          (e.localFrame weylCoordBasis k) x := by
    rw [← hframe_at i, ← hframe_at j, ← hframe_at k,
      cov.curvatureTensor_apply_of_contMDiffOn x e.open_baseSet hbase (hX i) (hX j) (hX k)]
  have hlhs : weylCoordBasis.repr
      (cov.curvatureTensor x (weylCoordBasis i) (weylCoordBasis j) (weylCoordBasis k)) l =
      e.localFrameCoeff weylModel weylCoordBasis l x (cov.curvatureOperator
        (e.localFrame weylCoordBasis i) (e.localFrame weylCoordBasis j)
        (e.localFrame weylCoordBasis k) x) := by
    change (weylCoordBasisAt x).repr (cov.curvatureTensor x
      (weylCoordBasisAt x i) (weylCoordBasisAt x j) (weylCoordBasisAt x k)) l = _
    rw [hct, e.localFrameCoeff_apply_of_mem_baseSet (I := weylModel) weylCoordBasis hbase, hb_eq]
  rw [hlhs, CovariantDerivative.localFrameCoeff_curvatureOperator cov weylCoordBasis x hx_src
    i j k l]
  have hΓ_ev (a b c : Fin 4) : christoffelSymbol weylModel weylCoordBasis e cov a b c =ᶠ[𝓝 x]
      fun y ↦ weylChristoffel ψ γ y.1 (y.2.1 : ℝ) a b c :=
    Filter.eventually_of_mem ((isOpen_extChartAt_source x).mem_nhds hx_src) fun y hy ↦
      christoffelSymbol_weylCylindricalMetric_eq ψ γ hψ hγ hy a b c
  have hΓ_at (a b c : Fin 4) :
      christoffelSymbol weylModel weylCoordBasis
        (trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace weylModel) x) cov a b c x =
        weylChristoffel ψ γ x.1 (x.2.1 : ℝ) a b c :=
    christoffelSymbol_weylCylindricalMetric_eq ψ γ hψ hγ hx_src a b c
  rw [(hΓ_ev j k l).mvfderiv_eq, (hΓ_ev i k l).mvfderiv_eq, hframe i hx_src, hframe j hx_src,
    ← weylCoordField_apply i x, ← weylCoordField_apply j x]
  simp_rw [hΓ_at]

/-- Explicit Ricci tensor components `R_{jk}(t, r)` of `weylCylindricalMetric ψ γ` in the
coordinate frame `(∂_t, ∂_ρ, ∂_φ, ∂_z)`. -/
def weylRicciCoeff (ψ γ : ℝ → ℝ → ℝ) (t r : ℝ) (j k : Fin 4) : ℝ :=
  let ψt := deriv (fun s ↦ ψ s r) t; let ψr := deriv (fun s ↦ ψ t s) r
  let γt := deriv (fun s ↦ γ s r) t; let γr := deriv (fun s ↦ γ t s) r
  let ψtt := deriv (fun s ↦ deriv (fun u ↦ ψ u r) s) t
  let ψrr := deriv (fun s ↦ deriv (fun u ↦ ψ t u) s) r
  let γtt := deriv (fun s ↦ deriv (fun u ↦ γ u r) s) t
  let γrr := deriv (fun s ↦ deriv (fun u ↦ γ t u) s) r
  let wave := ψtt - ψrr - r⁻¹ * ψr
  match j with
  | 0 => match k with
    | 0 => γrr - γtt + r⁻¹ * γr - 2 * ψt ^ 2 + wave
    | 1 => r⁻¹ * γt - 2 * ψt * ψr | 2 => 0 | 3 => 0
  | 1 => match k with
    | 0 => r⁻¹ * γt - 2 * ψt * ψr
    | 1 => γtt - γrr + r⁻¹ * γr - 2 * ψr ^ 2 - wave | 2 => 0 | 3 => 0
  | 2 => match k with
    | 0 => 0 | 1 => 0 | 2 => -(r ^ 2 * Real.exp (-2 * γ t r) * wave) | 3 => 0
  | 3 => match k with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => Real.exp (4 * ψ t r - 2 * γ t r) * wave

private def weylDivGamma (ψ γ : ℝ → ℝ → ℝ) (t r : ℝ) (k : Fin 4) : ℝ :=
  match k with
  | 0 => 2 * (deriv (fun s ↦ γ s r) t - deriv (fun s ↦ ψ s r) t)
  | 1 => 2 * (deriv (fun s ↦ γ t s) r - deriv (fun s ↦ ψ t s) r) + r⁻¹
  | 2 => 0
  | 3 => 0

private theorem sum_weylChristoffel_diag (ψ γ : ℝ → ℝ → ℝ) (t r : ℝ) (k : Fin 4) :
    ∑ i : Fin 4, weylChristoffel ψ γ t r i k i = weylDivGamma ψ γ t r k := by
  rw [Fin.sum_univ_four]; fin_cases k <;> dsimp [weylChristoffel, weylDivGamma] <;> ring

private def weylRicciQuad (ψ γ : ℝ → ℝ → ℝ) (t r : ℝ) (j k : Fin 4) : ℝ :=
  let ψt := deriv (fun s ↦ ψ s r) t; let ψr := deriv (fun s ↦ ψ t s) r
  let γt := deriv (fun s ↦ γ s r) t; let γr := deriv (fun s ↦ γ t s) r
  match j with
  | 0 => match k with
    | 0 => r⁻¹ * (γr - ψr) - 2 * ψt ^ 2 | 1 => r⁻¹ * γt - 2 * ψt * ψr | 2 => 0 | 3 => 0
  | 1 => match k with
    | 0 => r⁻¹ * γt - 2 * ψt * ψr | 1 => r⁻¹ * γr + r⁻¹ * ψr - r⁻¹ ^ 2 - 2 * ψr ^ 2
    | 2 => 0 | 3 => 0
  | 2 => match k with
    | 0 => 0 | 1 => 0
    | 2 => (-2 * r ^ 2 * ψt * γt + 2 * (r ^ 2 * ψr - r) * γr - r * ψr + 1) *
        Real.exp (-2 * γ t r)
    | 3 => 0
  | 3 => match k with
    | 0 => 0 | 1 => 0 | 2 => 0
    | 3 => (2 * ψt * γt - 4 * ψt ^ 2 - 2 * ψr * γr + 4 * ψr ^ 2 - r⁻¹ * ψr) *
        Real.exp (4 * ψ t r - 2 * γ t r)

private theorem sum_weylChristoffel_quad (ψ γ : ℝ → ℝ → ℝ) (t : ℝ) {r : ℝ} (hr : r ≠ 0)
    (j k : Fin 4) :
    ∑ i : Fin 4, ∑ m : Fin 4,
      (weylChristoffel ψ γ t r j k m * weylChristoffel ψ γ t r i m i -
        weylChristoffel ψ γ t r i k m * weylChristoffel ψ γ t r j m i) =
      weylRicciQuad ψ γ t r j k := by
  fin_cases j <;> fin_cases k <;> simp only [Fin.sum_univ_four] <;>
    dsimp [weylChristoffel, weylRicciQuad] <;> field_simp [hr] <;> ring

private theorem ricciTensor_weylCylindricalMetric_coord_sum (x : WeylCylindricalSpace)
    (j k : Fin 4) :
    (weylCylindricalMetric ψ γ hψ hγ).leviCivitaConnection.ricciTensor x
        (weylCoordBasis j) (weylCoordBasis k) =
      deriv (fun s ↦ weylChristoffel ψ γ s (x.2.1 : ℝ) j k 0) x.1 +
        deriv (fun s ↦ weylChristoffel ψ γ x.1 s j k 1) (x.2.1 : ℝ) -
        (match j with
         | 0 => deriv (fun s ↦ weylDivGamma ψ γ s (x.2.1 : ℝ) k) x.1
         | 1 => deriv (fun s ↦ weylDivGamma ψ γ x.1 s k) (x.2.1 : ℝ) | 2 => 0 | 3 => 0) +
        weylRicciQuad ψ γ x.1 (x.2.1 : ℝ) j k := by
  let cov := (weylCylindricalMetric ψ γ hψ hγ).leviCivitaConnection
  change cov.ricciTensor x (weylCoordBasisAt x j) (weylCoordBasisAt x k) = _
  rw [cov.ricciTensor_eq_sum x (weylCoordBasisAt x)]
  have hcurv (a b c l : Fin 4) :
      (weylCoordBasisAt x).repr (cov.curvatureTensor x (weylCoordBasisAt x a)
        (weylCoordBasisAt x b) (weylCoordBasisAt x c)) l =
      mvfderiv weylModel (fun y ↦ weylChristoffel ψ γ y.1 (y.2.1 : ℝ) b c l) x
          (weylCoordField a x) -
        mvfderiv weylModel (fun y ↦ weylChristoffel ψ γ y.1 (y.2.1 : ℝ) a c l) x
          (weylCoordField b x) +
        ∑ m : Fin 4, (weylChristoffel ψ γ x.1 (x.2.1 : ℝ) b c m *
            weylChristoffel ψ γ x.1 (x.2.1 : ℝ) a m l -
          weylChristoffel ψ γ x.1 (x.2.1 : ℝ) a c m *
            weylChristoffel ψ γ x.1 (x.2.1 : ℝ) b m l) :=
    curvatureTensor_weylCylindricalMetric_coord ψ γ hψ hγ x a b c l
  simp_rw [hcurv]
  have hmv1 :
      (∑ i : Fin 4, mvfderiv weylModel (fun y ↦ weylChristoffel ψ γ y.1 (y.2.1 : ℝ) j k i) x
        (weylCoordField i x)) =
      deriv (fun s ↦ weylChristoffel ψ γ s (x.2.1 : ℝ) j k 0) x.1 +
        deriv (fun s ↦ weylChristoffel ψ γ x.1 s j k 1) (x.2.1 : ℝ) := by
    rw [Fin.sum_univ_four]
    simp_rw [mvfderiv_weylEval (contDiffOn_weylChristoffel hψ hγ j k _) x]; ring
  have hmv2 :
      (∑ i : Fin 4, mvfderiv weylModel (fun y ↦ weylChristoffel ψ γ y.1 (y.2.1 : ℝ) i k i) x
        (weylCoordField j x)) =
      (match j with
      | 0 => deriv (fun s ↦ weylDivGamma ψ γ s (x.2.1 : ℝ) k) x.1
      | 1 => deriv (fun s ↦ weylDivGamma ψ γ x.1 s k) (x.2.1 : ℝ)
      | 2 => 0
      | 3 => 0) := by
    have hdiff_t (i : Fin 4) :
        DifferentiableAt ℝ (fun s ↦ weylChristoffel ψ γ s (x.2.1 : ℝ) i k i) x.1 :=
      (hasDerivAt_weylT (contDiffOn_weylChristoffel hψ hγ i k i) x.1 x.2.1.2).differentiableAt
    have hdiff_r (i : Fin 4) :
        DifferentiableAt ℝ (fun s ↦ weylChristoffel ψ γ x.1 s i k i) (x.2.1 : ℝ) :=
      (hasDerivAt_weylRho (contDiffOn_weylChristoffel hψ hγ i k i) x.1 x.2.1.2).differentiableAt
    simp_rw [mvfderiv_weylEval (contDiffOn_weylChristoffel hψ hγ _ k _) x j]; fin_cases j
    · rw [← deriv_sum (fun i _ ↦ hdiff_t i)]
      exact congrArg (fun F ↦ deriv F x.1) (funext fun s ↦ sum_weylChristoffel_diag ψ γ s _ k)
    · rw [← deriv_sum (fun i _ ↦ hdiff_r i)]
      exact congrArg (fun F ↦ deriv F (x.2.1 : ℝ))
        (funext fun s ↦ sum_weylChristoffel_diag ψ γ _ s k)
    · simp
    · simp
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hmv1, hmv2]
  congr 1
  · fin_cases j <;> rfl
  · exact sum_weylChristoffel_quad ψ γ x.1 x.2.1.2.ne' j k

/-- Explicit coordinate matrix of the Ricci tensor of `weylCylindricalMetric ψ γ`. -/
theorem ricciTensor_weylCylindricalMetric_basis (x : WeylCylindricalSpace) (j k : Fin 4) :
    (weylCylindricalMetric ψ γ hψ hγ).leviCivitaConnection.ricciTensor x
        (weylCoordBasis j) (weylCoordBasis k) = weylRicciCoeff ψ γ x.1 (x.2.1 : ℝ) j k := by
  rw [ricciTensor_weylCylindricalMetric_coord_sum ψ γ hψ hγ x j k]
  set t := x.1; set r := (x.2.1 : ℝ); have hr : 0 < r := x.2.1.2; have hr0 : r ≠ 0 := hr.ne'
  have hψt_cd := contDiffOn_weylDt hψ; have hψr_cd := contDiffOn_weylDrho hψ
  have hγt_cd := contDiffOn_weylDt hγ; have hγr_cd := contDiffOn_weylDrho hγ
  have hd_ψt_t := hasDerivAt_weylT hψt_cd t hr; have hd_ψt_r := hasDerivAt_weylRho hψt_cd t hr
  have hd_ψr_t := hasDerivAt_weylT hψr_cd t hr; have hd_ψr_r := hasDerivAt_weylRho hψr_cd t hr
  have hd_γt_t := hasDerivAt_weylT hγt_cd t hr; have hd_γt_r := hasDerivAt_weylRho hγt_cd t hr
  have hd_γr_t := hasDerivAt_weylT hγr_cd t hr; have hd_γr_r := hasDerivAt_weylRho hγr_cd t hr
  have hψ_tr := deriv_deriv_weyl_comm hψ t hr; have hγ_tr := deriv_deriv_weyl_comm hγ t hr
  have hd_ψ_t := hasDerivAt_weylT hψ t hr; have hd_ψ_r := hasDerivAt_weylRho hψ t hr
  have hd_γ_t := hasDerivAt_weylT hγ t hr; have hd_γ_r := hasDerivAt_weylRho hγ t hr
  have hd_00_t : deriv (fun s ↦ deriv (fun u ↦ γ u r) s - deriv (fun u ↦ ψ u r) s) t =
      deriv (fun s ↦ deriv (fun u ↦ γ u r) s) t -
        deriv (fun s ↦ deriv (fun u ↦ ψ u r) s) t :=
    (hd_γt_t.sub hd_ψt_t).deriv
  have hd_00_r : deriv (fun s ↦ deriv (fun u ↦ γ t u) s - deriv (fun u ↦ ψ t u) s) r =
      deriv (fun s ↦ deriv (fun u ↦ γ t u) s) r -
        deriv (fun s ↦ deriv (fun u ↦ ψ t u) s) r :=
    (hd_γr_r.sub hd_ψr_r).deriv
  have hd_01_t : deriv (fun s ↦ deriv (fun u ↦ γ s u) r - deriv (fun u ↦ ψ s u) r) t =
      deriv (fun s ↦ deriv (fun u ↦ γ u s) t) r -
        deriv (fun s ↦ deriv (fun u ↦ ψ u s) t) r :=
    ((hd_γr_t.sub hd_ψr_t).deriv).trans (by rw [hψ_tr, hγ_tr])
  have hd_01_r : deriv (fun s ↦ deriv (fun u ↦ γ u s) t - deriv (fun u ↦ ψ u s) t) r =
      deriv (fun s ↦ deriv (fun u ↦ γ u s) t) r -
        deriv (fun s ↦ deriv (fun u ↦ ψ u s) t) r :=
    (hd_γt_r.sub hd_ψt_r).deriv
  have hd_div0_t :
      deriv (fun s ↦ 2 * (deriv (fun u ↦ γ u r) s - deriv (fun u ↦ ψ u r) s)) t =
      2 * (deriv (fun s ↦ deriv (fun u ↦ γ u r) s) t -
        deriv (fun s ↦ deriv (fun u ↦ ψ u r) s) t) :=
    ((hd_γt_t.sub hd_ψt_t).const_mul 2).deriv
  have hd_div1_t :
      deriv (fun s ↦ 2 * (deriv (fun u ↦ γ s u) r - deriv (fun u ↦ ψ s u) r) + r⁻¹) t =
      2 * (deriv (fun s ↦ deriv (fun u ↦ γ u s) t) r -
        deriv (fun s ↦ deriv (fun u ↦ ψ u s) t) r) :=
    ((((hd_γr_t.sub hd_ψr_t).const_mul 2).add_const r⁻¹).deriv).trans (by rw [hψ_tr, hγ_tr])
  have hd_div0_r :
      deriv (fun s ↦ 2 * (deriv (fun u ↦ γ u s) t - deriv (fun u ↦ ψ u s) t)) r =
      2 * (deriv (fun s ↦ deriv (fun u ↦ γ u s) t) r -
        deriv (fun s ↦ deriv (fun u ↦ ψ u s) t) r) :=
    ((hd_γt_r.sub hd_ψt_r).const_mul 2).deriv
  have hd_div1_r :
      deriv (fun s ↦ 2 * (deriv (fun u ↦ γ t u) s - deriv (fun u ↦ ψ t u) s) + s⁻¹) r =
      2 * (deriv (fun s ↦ deriv (fun u ↦ γ t u) s) r -
        deriv (fun s ↦ deriv (fun u ↦ ψ t u) s) r) - r⁻¹ ^ 2 :=
    ((((hd_γr_r.sub hd_ψr_r).const_mul 2).add (hasDerivAt_inv hr0)).deriv).trans
      (by field_simp; ring)
  have hd_22_t :
      deriv (fun s ↦ -(r ^ 2 * deriv (fun u ↦ ψ u r) s * Real.exp (-2 * γ s r))) t =
      -(r ^ 2 * (deriv (fun s ↦ deriv (fun u ↦ ψ u r) s) t -
        2 * deriv (fun s ↦ ψ s r) t * deriv (fun s ↦ γ s r) t) * Real.exp (-2 * γ t r)) := by
    convert (((hd_ψt_t.const_mul (r ^ 2)).mul (hd_γ_t.const_mul (-2)).exp).neg).deriv using 1
    ring
  have hd_22_r :
      deriv (fun s ↦ s * (s * deriv (fun u ↦ ψ t u) s - 1) * Real.exp (-2 * γ t s)) r =
      ((2 * r * deriv (fun s ↦ ψ t s) r - 1 + r ^ 2 * deriv (fun s ↦ deriv (fun u ↦ ψ t u) s) r) -
        2 * r * (r * deriv (fun s ↦ ψ t s) r - 1) * deriv (fun s ↦ γ t s) r) *
          Real.exp (-2 * γ t r) := by
    have hpoly : HasDerivAt (fun s ↦ s * (s * deriv (fun u ↦ ψ t u) s - 1))
        (1 * (r * deriv (fun u ↦ ψ t u) r - 1) + r * (1 * deriv (fun u ↦ ψ t u) r +
          r * deriv (fun s ↦ deriv (fun u ↦ ψ t u) s) r)) r :=
      (hasDerivAt_id r).mul (((hasDerivAt_id r).mul hd_ψr_r).sub_const 1)
    convert (hpoly.mul (hd_γ_r.const_mul (-2)).exp).deriv using 1; ring
  have hd_33_t :
      deriv (fun s ↦ deriv (fun u ↦ ψ u r) s * Real.exp (4 * ψ s r - 2 * γ s r)) t =
      (deriv (fun s ↦ deriv (fun u ↦ ψ u r) s) t + deriv (fun s ↦ ψ s r) t *
        (4 * deriv (fun s ↦ ψ s r) t - 2 * deriv (fun s ↦ γ s r) t)) *
          Real.exp (4 * ψ t r - 2 * γ t r) := by
    have hexp : HasDerivAt (fun s ↦ Real.exp (4 * ψ s r - 2 * γ s r))
        ((4 * deriv (fun s ↦ ψ s r) t - 2 * deriv (fun s ↦ γ s r) t) *
          Real.exp (4 * ψ t r - 2 * γ t r)) t := by
      have h := ((hd_ψ_t.const_mul 4).sub (hd_γ_t.const_mul 2)).exp
      simpa only [Pi.sub_apply, mul_comm (Real.exp _)] using h
    exact ((hd_ψt_t.mul hexp).deriv).trans (by ring)
  have hd_33_r :
      deriv (fun s ↦ -(deriv (fun u ↦ ψ t u) s * Real.exp (4 * ψ t s - 2 * γ t s))) r =
      -(deriv (fun s ↦ deriv (fun u ↦ ψ t u) s) r + deriv (fun s ↦ ψ t s) r *
        (4 * deriv (fun s ↦ ψ t s) r - 2 * deriv (fun s ↦ γ t s) r)) *
          Real.exp (4 * ψ t r - 2 * γ t r) := by
    have hexp : HasDerivAt (fun s ↦ Real.exp (4 * ψ t s - 2 * γ t s))
        ((4 * deriv (fun s ↦ ψ t s) r - 2 * deriv (fun s ↦ γ t s) r) *
          Real.exp (4 * ψ t r - 2 * γ t r)) r := by
      have h := ((hd_ψ_r.const_mul 4).sub (hd_γ_r.const_mul 2)).exp
      simpa only [Pi.sub_apply, mul_comm (Real.exp _)] using h
    exact (((hd_ψr_r.mul hexp).neg).deriv).trans (by ring)
  fin_cases j <;> fin_cases k <;>
    dsimp [weylChristoffel, weylDivGamma, weylRicciQuad, weylRicciCoeff] <;>
    first
    | (simp; done)
    | (rw [hd_00_t, hd_00_r, hd_div0_t]; ring)
    | (rw [hd_01_t, hd_01_r, hd_div1_t]; ring)
    | (rw [hd_01_t, hd_01_r, hd_div0_r]; ring)
    | (rw [hd_00_t, hd_00_r, hd_div1_r]; ring)
    | (rw [hd_22_t, hd_22_r]; field_simp; ring)
    | (rw [hd_33_t, hd_33_r]; ring)

/-- **Main Vacuum Einstein Theorem for Weyl Cylindrical Spacetimes**:
if `ψ` solves the `(1 + 1)`-dimensional cylindrical wave equation
`∂_t² ψ - ∂_ρ² ψ - ρ⁻¹ ∂_ρ ψ = 0` and `γ` satisfies the first-order quadrature system
`∂_ρ γ = ρ ((∂_t ψ)² + (∂_ρ ψ)²)` and `∂_t γ = 2ρ (∂_t ψ)(∂_ρ ψ)` on `ℝ × (0, ∞)`,
then the Weyl cylindrical spacetime `(WeylCylindricalSpace, weylCylindricalMetric ψ γ)`
is Ricci-flat everywhere: `Ric = 0`. -/
theorem ricciTensor_weylCylindricalMetric_eq_zero
    (hwave : ∀ t : ℝ, ∀ r ∈ Set.Ioi (0 : ℝ),
      deriv (fun s ↦ deriv (fun u ↦ ψ u r) s) t -
        deriv (fun s ↦ deriv (fun u ↦ ψ t u) s) r -
        r⁻¹ * deriv (fun s ↦ ψ t s) r = 0)
    (hγr : ∀ t : ℝ, ∀ r ∈ Set.Ioi (0 : ℝ),
      deriv (fun s ↦ γ t s) r =
        r * (deriv (fun s ↦ ψ s r) t ^ 2 + deriv (fun s ↦ ψ t s) r ^ 2))
    (hγt : ∀ t : ℝ, ∀ r ∈ Set.Ioi (0 : ℝ),
      deriv (fun s ↦ γ s r) t =
        2 * r * deriv (fun s ↦ ψ s r) t * deriv (fun s ↦ ψ t s) r)
    (x : WeylCylindricalSpace) :
    (weylCylindricalMetric ψ γ hψ hγ).leviCivitaConnection.ricciTensor x = 0 := by
  have hbasis (j k : Fin 4) : (weylCylindricalMetric ψ γ hψ hγ).leviCivitaConnection.ricciTensor x
      (weylCoordBasisAt x j) (weylCoordBasisAt x k) = 0 := by
    rw [weylCoordBasisAt_apply, weylCoordBasisAt_apply,
      ricciTensor_weylCylindricalMetric_basis ψ γ hψ hγ x j k]
    set t := x.1; set r := (x.2.1 : ℝ)
    have hr : r ∈ Set.Ioi (0 : ℝ) := x.2.1.2; have hr0 : r ≠ 0 := hr.ne'
    have hw := hwave t r hr; have hgt := hγt t r hr; have hgr := hγr t r hr
    have hψtt_eq : deriv (fun s ↦ deriv (fun u ↦ ψ u r) s) t =
        deriv (fun s ↦ deriv (fun u ↦ ψ t u) s) r + r⁻¹ * deriv (fun s ↦ ψ t s) r := by linarith
    have hγtt : deriv (fun s ↦ deriv (fun u ↦ γ u r) s) t =
        2 * r * (deriv (fun s ↦ deriv (fun u ↦ ψ u r) s) t * deriv (fun s ↦ ψ t s) r +
          deriv (fun s ↦ ψ s r) t * deriv (fun s ↦ deriv (fun u ↦ ψ s u) r) t) := by
      have heq : (fun s ↦ deriv (fun u ↦ γ u r) s) =
          fun s ↦ 2 * r * deriv (fun u ↦ ψ u r) s * deriv (fun u ↦ ψ s u) r :=
        funext fun s ↦ hγt s r hr
      rw [heq]
      exact (((hasDerivAt_weylT (contDiffOn_weylDt hψ) t hr).const_mul (2 * r)).mul
        (hasDerivAt_weylT (contDiffOn_weylDrho hψ) t hr)).deriv.trans (by ring)
    have hγrr : deriv (fun s ↦ deriv (fun u ↦ γ t u) s) r =
        (deriv (fun s ↦ ψ s r) t ^ 2 + deriv (fun s ↦ ψ t s) r ^ 2) +
          2 * r * (deriv (fun s ↦ ψ s r) t * deriv (fun s ↦ deriv (fun u ↦ ψ u s) t) r +
            deriv (fun s ↦ ψ t s) r * deriv (fun s ↦ deriv (fun u ↦ ψ t u) s) r) := by
      have heq : (fun s ↦ deriv (fun u ↦ γ t u) s) =ᶠ[𝓝 r]
          fun s ↦ s * (deriv (fun u ↦ ψ u s) t ^ 2 + deriv (fun u ↦ ψ t u) s ^ 2) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun s hs ↦ hγr t s hs
      rw [heq.deriv_eq]
      have hd1 := (hasDerivAt_weylRho (contDiffOn_weylDt hψ) t hr).pow 2
      have hd2 := (hasDerivAt_weylRho (contDiffOn_weylDrho hψ) t hr).pow 2
      have hderiv := ((hasDerivAt_id r).mul (hd1.add hd2)).deriv
      change deriv (id * ((fun s ↦ deriv (fun u ↦ ψ u s) t) ^ 2 +
        (fun s ↦ deriv (fun u ↦ ψ t u) s) ^ 2)) r = _ at hderiv
      exact hderiv.trans (by simp [Pi.pow_apply]; ring)
    have hcomm := deriv_deriv_weyl_comm hψ t hr
    fin_cases j <;> fin_cases k <;> dsimp [weylRicciCoeff]
    · rw [hγrr, hγtt, hgr, hψtt_eq, hcomm]; field_simp [hr0]; ring
    · rw [hgt]; field_simp [hr0]; ring
    · rw [hgt]; field_simp [hr0]; ring
    · rw [hγrr, hγtt, hgr, hψtt_eq, hcomm]; field_simp [hr0]; ring
    · rw [hw]; ring
    · rw [hw]; ring
  ext u v; let e := weylCoordBasisAt x
  conv_lhs => rw [← e.sum_repr u, ← e.sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    e, hbasis, mul_zero, Finset.sum_const_zero, LinearMap.zero_apply]

/-- Every vacuum Weyl cylindrical spacetime is scalar-flat (`R = 0`). -/
theorem scalarCurvature_weylCylindricalMetric_eq_zero
    (hwave : ∀ t : ℝ, ∀ r ∈ Set.Ioi (0 : ℝ),
      deriv (fun s ↦ deriv (fun u ↦ ψ u r) s) t -
        deriv (fun s ↦ deriv (fun u ↦ ψ t u) s) r -
        r⁻¹ * deriv (fun s ↦ ψ t s) r = 0)
    (hγr : ∀ t : ℝ, ∀ r ∈ Set.Ioi (0 : ℝ),
      deriv (fun s ↦ γ t s) r =
        r * (deriv (fun s ↦ ψ s r) t ^ 2 + deriv (fun s ↦ ψ t s) r ^ 2))
    (hγt : ∀ t : ℝ, ∀ r ∈ Set.Ioi (0 : ℝ),
      deriv (fun s ↦ γ s r) t =
        2 * r * deriv (fun s ↦ ψ s r) t * deriv (fun s ↦ ψ t s) r)
    (x : WeylCylindricalSpace) :
    (weylCylindricalMetric ψ γ hψ hγ).scalarCurvature
      (weylCylindricalMetric ψ γ hψ hγ).leviCivitaConnection x = 0 := by
  rw [ContMDiffNondegenerateMetric.scalarCurvature_def,
    ricciTensor_weylCylindricalMetric_eq_zero ψ γ hψ hγ hwave hγr hγt x,
    LinearMap.BilinForm.metricTrace_zero]

end WeylCurvature

/-! ### 3. Positive and Negative Witnesses -/

/-- **Positive witness**: Minkowski spacetime in cylindrical coordinates `(t, ρ, φ, z)` obtained by
taking `ψ = 0` and `γ = 0`. -/
@[expose] def minkowskiCylindricalMetric :
    ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace) :=
  weylCylindricalMetric (fun _ _ ↦ 0) (fun _ _ ↦ 0) contDiffOn_const contDiffOn_const

/-- Definitional characterization of `minkowskiCylindricalMetric` as `weylCylindricalMetric` with
`ψ = 0` and `γ = 0`. -/
theorem minkowskiCylindricalMetric_def : minkowskiCylindricalMetric =
    weylCylindricalMetric (fun _ _ ↦ 0) (fun _ _ ↦ 0) contDiffOn_const contDiffOn_const := rfl

@[simp] theorem minkowskiCylindricalMetric_apply (x : WeylCylindricalSpace)
    (v w : TangentSpace weylModel x) :
    minkowskiCylindricalMetric x v w =
      -v.1 * w.1 + v.2.1 * w.2.1 + (x.2.1 : ℝ) ^ 2 * v.2.2.1 * w.2.2.1 + v.2.2.2 * w.2.2.2 := by
  rw [minkowskiCylindricalMetric_def,
    weylCylindricalMetric_apply (fun _ _ ↦ 0) (fun _ _ ↦ 0) contDiffOn_const contDiffOn_const]
  norm_num

/-- `minkowskiCylindricalMetric` is a Lorentzian metric of signature `(3, 1)`. -/
theorem isLorentzianMetric_minkowskiCylindricalMetric :
    IsLorentzianMetric 3 minkowskiCylindricalMetric :=
  isLorentzianMetric_weylCylindricalMetric _ _ contDiffOn_const contDiffOn_const

@[simp] theorem weylChristoffel_const_zero (t r : ℝ) (p q l : Fin 4) :
    weylChristoffel (fun _ _ ↦ 0) (fun _ _ ↦ 0) t r p q l =
      if p = 2 ∧ q = 2 ∧ l = 1 then -r
      else if (p = 1 ∧ q = 2 ∨ p = 2 ∧ q = 1) ∧ l = 2 then r⁻¹ else 0 := by
  fin_cases p <;> fin_cases q <;> fin_cases l <;> simp [weylChristoffel]

/-- Flatness witness: the Riemann curvature tensor of `minkowskiCylindricalMetric` vanishes
identically. -/
theorem curvatureTensor_minkowskiCylindricalMetric_eq_zero (x : WeylCylindricalSpace) :
    minkowskiCylindricalMetric.leviCivitaConnection.curvatureTensor x = 0 := by
  let e := weylCoordBasisAt x
  have hbasis (a b c : Fin 4) :
      minkowskiCylindricalMetric.leviCivitaConnection.curvatureTensor x (e a) (e b) (e c) = 0 := by
    apply weylCoordBasis.repr.injective; ext l; dsimp only [e]; simp only [weylCoordBasisAt_apply]
    change weylCoordBasis.repr ((weylCylindricalMetric (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      contDiffOn_const contDiffOn_const).leviCivitaConnection.curvatureTensor x
      (weylCoordBasis a) (weylCoordBasis b) (weylCoordBasis c)) l = (weylCoordBasis.repr 0) l
    rw [curvatureTensor_weylCylindricalMetric_coord _ _ contDiffOn_const contDiffOn_const
      x a b c l, map_zero]
    have hmv_neg (a' : Fin 4) :
        mvfderiv weylModel (fun y : WeylCylindricalSpace ↦ -(y.2.1 : ℝ)) x (weylCoordField a' x) =
        match a' with | 0 => 0 | 1 => -1 | 2 => 0 | 3 => 0 := by
      have hf : ContDiffOn ℝ ∞ (Function.uncurry (fun (_ r : ℝ) ↦ -r))
          (Set.univ ×ˢ Set.Ioi 0) := contDiffOn_snd.neg
      rw [mvfderiv_weylEval hf x a']; fin_cases a' <;> simp
    have hmv_inv (a' : Fin 4) :
        mvfderiv weylModel (fun y : WeylCylindricalSpace ↦ (y.2.1 : ℝ)⁻¹) x
          (weylCoordField a' x) =
        match a' with | 0 => 0 | 1 => -((x.2.1 : ℝ) ^ 2)⁻¹ | 2 => 0 | 3 => 0 := by
      have hf : ContDiffOn ℝ ∞ (Function.uncurry (fun (_ r : ℝ) ↦ r⁻¹))
          (Set.univ ×ˢ Set.Ioi 0) :=
        contDiffOn_snd.inv
          fun (_ : ℝ × ℝ) (hp : _ ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) ↦ hp.2.ne'
      rw [mvfderiv_weylEval hf x a']; fin_cases a' <;> simp
    have hmv_c (p q r' d : Fin 4) :
        mvfderiv weylModel (fun y : WeylCylindricalSpace ↦
          weylChristoffel (fun _ _ ↦ 0) (fun _ _ ↦ 0) y.1 (y.2.1 : ℝ) p q r') x
            (weylCoordField d x) =
          if p = 2 ∧ q = 2 ∧ r' = 1 then (match d with | 0 => 0 | 1 => -1 | 2 => 0 | 3 => 0)
          else if (p = 1 ∧ q = 2 ∨ p = 2 ∧ q = 1) ∧ r' = 2 then
            (match d with | 0 => 0 | 1 => -((x.2.1 : ℝ) ^ 2)⁻¹ | 2 => 0 | 3 => 0)
          else 0 := by
      simp_rw [weylChristoffel_const_zero]
      split_ifs <;> [exact hmv_neg d; exact hmv_inv d; simp only [mvfderiv_const, zero_apply]]
    simp_rw [hmv_c, weylChristoffel_const_zero]
    have hr0 : (x.2.1 : ℝ) ≠ 0 := x.2.1.2.ne'
    fin_cases l
    · simp
    · fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first
        | (simp; done)
        | ( simp only [Fin.reduceFinMk, Fin.isValue, Fin.mk_one, Fin.reduceEq, and_self,
              and_true, and_false, true_and, false_and, or_self, or_false, false_or,
              ↓reduceIte, mul_ite, ite_mul, mul_neg, zero_mul, mul_zero, sub_zero, zero_sub,
              zero_add, sub_neg_eq_add, neg_neg, Finset.sum_neg_distrib, Finset.sum_ite_eq',
              Finset.mem_univ, Finsupp.coe_zero, Pi.zero_apply]
            field_simp [hr0]; ring)
    · fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first
        | (simp; done)
        | ( simp only [Fin.reduceFinMk, Fin.isValue, Fin.mk_one, Fin.reduceEq, and_self,
              and_true, and_false, true_and, false_and, or_self, or_true, or_false, false_or,
              ↓reduceIte, ite_self, mul_ite, ite_mul, zero_mul, mul_zero, sub_zero,
              zero_sub, zero_add, sub_neg_eq_add, Finset.sum_neg_distrib,
              Finset.sum_ite_eq', Finset.mem_univ, Finsupp.coe_zero, Pi.zero_apply]
            field_simp [hr0]; ring)
    · simp
  ext i j k; rw [(e.sum_repr i).symm, (e.sum_repr j).symm, (e.sum_repr k).symm]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hbasis, smul_zero,
    Finset.sum_const_zero, LinearMap.zero_apply]

/-- `minkowskiCylindricalMetric` is Ricci-flat everywhere. -/
theorem ricciTensor_minkowskiCylindricalMetric_eq_zero (x : WeylCylindricalSpace) :
    minkowskiCylindricalMetric.leviCivitaConnection.ricciTensor x = 0 :=
  minkowskiCylindricalMetric.leviCivitaConnection.ricciTensor_eq_zero_of_curvatureTensor_eq_zero x
    (curvatureTensor_minkowskiCylindricalMetric_eq_zero x)

/-- Time translation `∂_t` is a Killing field of `minkowskiCylindricalMetric`. -/
theorem isKillingField_weylDt_minkowskiCylindricalMetric :
    minkowskiCylindricalMetric.IsKillingField
      minkowskiCylindricalMetric.leviCivitaConnection weylDt :=
  (isKillingField_weylDt_iff _ _ contDiffOn_const contDiffOn_const).2 fun _ _ _ ↦ by simp

/-- **Negative witness**: the non-stationary diagonal Weyl metric with `ψ(t, ρ) = t` and `γ = 0`.
It is genuinely Lorentzian of signature `(3, 1)` yet neither stationary (`∂_t` is not Killing) nor
Ricci-flat (`Ric(∂_t, ∂_t) = -2 ≠ 0` and scalar curvature `R = 2 e^{2t} ≠ 0`). -/
@[expose] def nonVacuumWeylMetric :
    ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace) :=
  weylCylindricalMetric (fun t _ ↦ t) (fun _ _ ↦ 0) contDiffOn_fst contDiffOn_const

/-- Definitional characterization of `nonVacuumWeylMetric` as `weylCylindricalMetric` with
`ψ(t, ρ) = t` and `γ = 0`. -/
theorem nonVacuumWeylMetric_def : nonVacuumWeylMetric =
    weylCylindricalMetric (fun t _ ↦ t) (fun _ _ ↦ 0) contDiffOn_fst contDiffOn_const := rfl

@[simp] theorem nonVacuumWeylMetric_apply (x : WeylCylindricalSpace)
    (v w : TangentSpace weylModel x) :
    nonVacuumWeylMetric x v w =
      Real.exp (-2 * x.1) * (-v.1 * w.1 + v.2.1 * w.2.1) +
        (x.2.1 : ℝ) ^ 2 * Real.exp (-2 * x.1) * v.2.2.1 * w.2.2.1 +
        Real.exp (2 * x.1) * v.2.2.2 * w.2.2.2 := by
  rw [nonVacuumWeylMetric_def,
    weylCylindricalMetric_apply (fun t _ ↦ t) (fun _ _ ↦ 0) contDiffOn_fst contDiffOn_const]
  ring_nf

/-- Explicit nonvanishing timelike Ricci component `Ric(∂_t, ∂_t) = -2` of
`nonVacuumWeylMetric`. -/
theorem ricciTensor_nonVacuumWeylMetric_weylDt (x : WeylCylindricalSpace) :
    nonVacuumWeylMetric.leviCivitaConnection.ricciTensor x (weylDt x) (weylDt x) = -2 := by
  rw [weylDt_apply]
  change (weylCylindricalMetric (fun t _ ↦ t) (fun _ _ ↦ 0) contDiffOn_fst
    contDiffOn_const).leviCivitaConnection.ricciTensor x
      (weylCoordBasis 0) (weylCoordBasis 0) = -2
  rw [ricciTensor_weylCylindricalMetric_basis _ _ contDiffOn_fst contDiffOn_const x 0 0]
  dsimp [weylRicciCoeff]
  simp only [deriv_const', deriv_id'', zero_sub, mul_zero, add_zero, sub_self, one_pow, mul_one]

/-- `nonVacuumWeylMetric` is nowhere Ricci-flat. -/
theorem ricciTensor_nonVacuumWeylMetric_ne_zero (x : WeylCylindricalSpace) :
    nonVacuumWeylMetric.leviCivitaConnection.ricciTensor x ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun B ↦ B (weylDt x) (weylDt x)) h
  rw [ricciTensor_nonVacuumWeylMetric_weylDt] at h0; change (-2 : ℝ) = 0 at h0; norm_num at h0

/-- Explicit nonvanishing scalar curvature `R(x) = 2 e^{2t}` of `nonVacuumWeylMetric`. -/
theorem scalarCurvature_nonVacuumWeylMetric (x : WeylCylindricalSpace) :
    nonVacuumWeylMetric.scalarCurvature nonVacuumWeylMetric.leviCivitaConnection x =
      2 * Real.exp (2 * x.1) := by
  let ε : Fin 4 → ℝ := ![-1, 1, 1, 1]
  have hε : ∀ i, ε i ^ 2 = 1 := fun i ↦ by fin_cases i <;> norm_num [ε]
  rw [nonVacuumWeylMetric.scalarCurvature_eq_sum_pseudoOrthonormal
    nonVacuumWeylMetric.leviCivitaConnection x
    (weylTetradBasis (fun t _ ↦ t) (fun _ _ ↦ 0) x) ε hε
    (weylCylindricalMetric_weylTetradBasis _ _ contDiffOn_fst contDiffOn_const x),
    Fin.sum_univ_four]
  have hr (j : Fin 4) : nonVacuumWeylMetric.leviCivitaConnection.ricciTensor x
      (weylCoordBasisAt x j) (weylCoordBasisAt x j) = if j = 0 then -2 else 0 := by
    change (weylCylindricalMetric (fun t _ ↦ t) (fun _ _ ↦ 0) contDiffOn_fst
      contDiffOn_const).leviCivitaConnection.ricciTensor x
        (weylCoordBasis j) (weylCoordBasis j) = _
    rw [ricciTensor_weylCylindricalMetric_basis _ _ contDiffOn_fst contDiffOn_const x j j]
    fin_cases j <;> simp [weylRicciCoeff]
  simp only [ε, weylTetradBasis_zero, weylTetradBasis_one, weylTetradBasis_two,
    weylTetradBasis_three, map_smul, LinearMap.smul_apply, smul_eq_mul, hr, ↓reduceIte,
    Fin.reduceEq, mul_zero, add_zero, Matrix.cons_val_zero, zero_sub, neg_neg]
  rw [show -1 * (Real.exp x.1 * (Real.exp x.1 * -2)) =
    2 * (Real.exp x.1 * Real.exp x.1) by ring, ← Real.exp_add, ← two_mul]

/-- `∂_t` is not a Killing field of the non-stationary witness `nonVacuumWeylMetric`. -/
theorem not_isKillingField_weylDt_nonVacuumWeylMetric :
    ¬ nonVacuumWeylMetric.IsKillingField
      nonVacuumWeylMetric.leviCivitaConnection weylDt :=
  not_isKillingField_weylDt_of_deriv_ne_zero (fun t _ ↦ t) (fun _ _ ↦ 0)
    contDiffOn_fst contDiffOn_const (t := 0) (r := 1) one_pos (by simp)

end Lorentzian

end
