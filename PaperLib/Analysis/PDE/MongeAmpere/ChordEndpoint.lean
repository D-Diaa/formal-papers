/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import PaperLib.Analysis.PDE.MongeAmpere.ChordLarge

/-!
# Near-Endpoint Small-Distance Chord Domination

This module proves the near-endpoint quadratic and normal domination estimate for nonnegative
functions agreeing on `frontier Ω` with `C³(Ω) ∩ C(closure Ω)` boundary data on a uniformly convex
`C³` domain `Ω ⊆ ℝⁿ`.

## Main declarations

* `PaperLib.Analysis.PDE.MongeAmpere.UniformDefiningFunction` — uniform `C³` defining-function
  regularity bundle on a neighborhood of `closure Ω`.
* `PaperLib.Analysis.PDE.MongeAmpere.BoundaryComparison` — nonnegative comparison function on
  `closure Ω` agreeing on `frontier Ω` with a `C³(Ω) ∩ C(closure Ω)` boundary datum.
* `PaperLib.Analysis.PDE.MongeAmpere.SecondOrderTaylorJet` — second-order Taylor-jet bundle
  `(fn, lin, hess)` with operator-norm Hessian bound and cubic remainder bound.
* `PaperLib.Analysis.PDE.MongeAmpere.normalEliminatedHessian` — normal-eliminated Hessian
  `D²φ(x) - (Dφ(x)(ν) / ‖∇ρ(x)‖) • D²ρ(x)`.
* `PaperLib.Analysis.PDE.MongeAmpere.nearEndpointTangentCoeff` and
  `PaperLib.Analysis.PDE.MongeAmpere.nearEndpointNormalCoeff` — structural tangential and normal
  domination coefficients.
* `PaperLib.Analysis.PDE.MongeAmpere.chord_small_near_endpoint` — near-endpoint domination estimate
  `B.val z ≤ 4 * M + A_near * ‖v'‖ ^ 2 + (C₁_near / d) * x₁ ^ 2` for
  `‖z - r₀‖ ≤ D.nearEndpointRadius γ * d` with structural coefficients
  `nearEndpointTangentCoeff D B.derivBound γ κ_ee κ_ew` and
  `nearEndpointNormalCoeff D B.derivBound γ κ_ee κ_ew`.
-/

noncomputable section

namespace PaperLib.Analysis.PDE.MongeAmpere

open Filter InnerProductSpace Matrix MeasureTheory Metric Module Set TopologicalSpace Topology
open PaperLib.PDE (IsUniformlyConvexDomainOfClass)
open TauCeti.PDE (exists_taylor3_at_closure glaeser_scaled_bound glaeser_sqrt_bound
  taylor3_defining_at_closure)
open scoped ENNReal Gradient NNReal RealInnerProductSpace

section Structures

/-- Uniform `C³` defining-function regularity bundle for a domain `Ω ⊆ ℝⁿ`: an open neighborhood
`nbhd ⊇ closure Ω`, a `C³` defining function `rho` vanishing on `frontier Ω` with
`Ω = {x ∈ nbhd | rho x < 0}`, boundary gradient bounds `gradMin ≤ ‖∇ rho‖ ≤ gradMax`, and
uniform `C³` and gradient-Lipschitz control on balls of radius `nbhdRadius` centered on
`closure Ω`. -/
@[ext]
public structure UniformDefiningFunction {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) where
  /-- Open neighborhood of `closure Ω` on which `rho` is `C³`. -/
  nbhd : Set (EuclideanSpace ℝ (Fin n))
  /-- Defining function `ρ` for `Ω`. -/
  rho : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Positive lower bound on `‖∇ rho‖` along `frontier Ω`. -/
  gradMin : ℝ
  /-- Upper bound on `‖∇ rho‖` along `frontier Ω`. -/
  gradMax : ℝ
  /-- Uniform ball radius around points of `closure Ω` contained in `nbhd`. -/
  nbhdRadius : ℝ
  /-- Uniform `C³` and gradient-Lipschitz bound `≥ 1` on `closedBall z nbhdRadius`. -/
  derivBound : ℝ
  isOpen_nbhd : IsOpen nbhd
  closure_subset_nbhd : closure Ω ⊆ nbhd
  contDiffOn_rho : ContDiffOn ℝ 3 rho nbhd
  gradMin_pos : 0 < gradMin
  nbhdRadius_pos : 0 < nbhdRadius
  one_le_derivBound : 1 ≤ derivBound
  mem_iff_rho_neg : ∀ x ∈ nbhd, x ∈ Ω ↔ rho x < 0
  rho_eq_zero_on_frontier : ∀ z ∈ frontier Ω, rho z = 0
  norm_grad_bounds_on_frontier :
    ∀ z ∈ frontier Ω, gradMin ≤ ‖∇ rho z‖ ∧ ‖∇ rho z‖ ≤ gradMax
  closedBall_subset_nbhd : ∀ z ∈ closure Ω, closedBall z nbhdRadius ⊆ nbhd
  nbhd_bounds : ∀ z ∈ closure Ω, ∀ x ∈ closedBall z nbhdRadius,
    (∀ m ≤ 3, ‖iteratedFDeriv ℝ m rho x‖ ≤ derivBound) ∧
    ‖∇ rho x‖ ≤ derivBound ∧ ‖fderiv ℝ (∇ rho) x‖ ≤ derivBound ∧
    ‖∇ rho x - ∇ rho z‖ ≤ derivBound * ‖x - z‖

namespace UniformDefiningFunction

/-- Normalized gradient vector `‖∇ rho x‖⁻¹ • ∇ rho x` of the defining function at `x`. -/
@[expose] public def unitNormal {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (D : UniformDefiningFunction Ω) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ‖∇ D.rho x‖⁻¹ • ∇ D.rho x

/-- Characteristic Glaeser tangential scale `min (nbhdRadius / 4) (gradMin / (4 * derivBound))`
determined by the defining-function regularity bundle `D`. -/
@[expose] public def glaeserScale {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (D : UniformDefiningFunction Ω) : ℝ :=
  min (D.nbhdRadius / 4) (D.gradMin / (4 * D.derivBound))

/-- Admissible chord scale cap `min 1 (min (nbhdRadius / 2) (gradMin / (2 * derivBound)))` for
scaled boundary estimates. -/
@[expose] public def admissibleScaleCap {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (D : UniformDefiningFunction Ω) : ℝ :=
  min 1 (min (D.nbhdRadius / 2) (D.gradMin / (2 * D.derivBound)))

/-- Near-endpoint neighborhood radius factor
`min (γ / (2 * derivBound)) (min (1 / 2) (nbhdRadius / 2))` associated to transversality `γ`. -/
@[expose] public def nearEndpointRadius {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (D : UniformDefiningFunction Ω) (γ : ℝ) : ℝ :=
  min (γ / (2 * D.derivBound)) (min (1 / 2) (D.nbhdRadius / 2))

/-- The normalized gradient `D.unitNormal x` has norm `1` whenever `∇ D.rho x ≠ 0`. -/
@[simp] public theorem norm_unitNormal {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (D : UniformDefiningFunction Ω) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∇ D.rho x ≠ 0) :
    ‖D.unitNormal x‖ = 1 := by
  have hpos : 0 < ‖∇ D.rho x‖ := norm_pos_iff.mpr hx
  simp only [unitNormal, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact inv_mul_cancel₀ hpos.ne'

/-- The unit normal has unit inner product with itself whenever `∇ D.rho x ≠ 0`. -/
public theorem inner_unitNormal_self {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (D : UniformDefiningFunction Ω) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∇ D.rho x ≠ 0) :
    ⟪D.unitNormal x, D.unitNormal x⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, D.norm_unitNormal hx]; ring

end UniformDefiningFunction

/-- Nonnegative comparison function `val` on `closure Ω` agreeing on `frontier Ω` with a
`C(closure Ω) ∩ C³(Ω)` boundary datum `boundaryFun` having uniform `C³` bound `derivBound ≥ 1`. -/
@[ext]
public structure BoundaryComparison {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) where
  /-- Nonnegative comparison function on `closure Ω`. -/
  val : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Smooth `C(closure Ω) ∩ C³(Ω)` boundary datum agreeing with `val` on `frontier Ω`. -/
  boundaryFun : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Uniform `C³` derivative bound `≥ 1` on `Ω`. -/
  derivBound : ℝ
  one_le_derivBound : 1 ≤ derivBound
  nonneg_on_closure : ∀ x ∈ closure Ω, 0 ≤ val x
  continuousOn_boundaryFun : ContinuousOn boundaryFun (closure Ω)
  contDiffOn_boundaryFun : ContDiffOn ℝ 3 boundaryFun Ω
  iteratedFDeriv_le : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m boundaryFun x‖ ≤ derivBound
  eqOn_frontier : Set.EqOn val boundaryFun (frontier Ω)

/-- Second-order Taylor-jet approximation `(fn, lin, hess)` at `basePoint` over a set `S`,
with symmetric bilinear second-order part bounded by `hessBound` and cubic remainder bound
`remBound` on `S`. -/
@[ext]
public structure SecondOrderTaylorJet {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) (basePoint : EuclideanSpace ℝ (Fin n)) where
  /-- Function approximated by the Taylor jet. -/
  fn : EuclideanSpace ℝ (Fin n) → ℝ
  /-- First-order linear part of the Taylor jet at `basePoint`. -/
  lin : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ
  /-- Symmetric bilinear second-order part of the Taylor jet at `basePoint`. -/
  hess : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ
  /-- Operator-norm upper bound on `hess`. -/
  hessBound : ℝ
  /-- Cubic remainder constant on `S`. -/
  remBound : ℝ
  hessBound_nonneg : 0 ≤ hessBound
  remBound_nonneg : 0 ≤ remBound
  norm_hess_le : ‖hess‖ ≤ hessBound
  hess_symm : ∀ u w, hess u w = hess w u
  taylor_rem_le : ∀ x ∈ S,
    |fn x - (fn basePoint + lin (x - basePoint) +
      (1 / 2) * hess (x - basePoint) (x - basePoint))| ≤
      remBound * ‖x - basePoint‖ ^ 3

/-- Normal-eliminated Hessian of `φ` at `x` with respect to a defining function `ρ`:
`D²φ(x) - (Dφ(x)(ν) / ‖∇ρ(x)‖) • D²ρ(x)`, where `ν = ‖∇ρ(x)‖⁻¹ • ∇ρ(x)`. -/
@[expose] public def normalEliminatedHessian {n : ℕ}
    (ρ φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  let ν := ‖∇ ρ x‖⁻¹ • ∇ ρ x
  fderiv ℝ (fderiv ℝ φ) x - (fderiv ℝ φ x ν / ‖∇ ρ x‖) • fderiv ℝ (fderiv ℝ ρ) x

/-- Pointwise bilinear evaluation of `normalEliminatedHessian`. -/
@[simp] public theorem normalEliminatedHessian_apply {n : ℕ}
    (ρ φ : EuclideanSpace ℝ (Fin n) → ℝ) (x u w : EuclideanSpace ℝ (Fin n)) :
    normalEliminatedHessian ρ φ x u w =
      fderiv ℝ (fderiv ℝ φ) x u w -
        (fderiv ℝ φ x (‖∇ ρ x‖⁻¹ • ∇ ρ x) / ‖∇ ρ x‖) * fderiv ℝ (fderiv ℝ ρ) x u w := by
  simp only [normalEliminatedHessian, sub_apply,
    smul_apply, smul_eq_mul]

private def nearEndpointHessBound {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (D : UniformDefiningFunction Ω) (M_bd : ℝ) : ℝ :=
  M_bd + (2 * M_bd / D.gradMin) * D.derivBound

private def nearEndpointHessDiffCoeff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (D : UniformDefiningFunction Ω) (M_bd : ℝ) : ℝ :=
  let C_μ := M_bd * (1 + 2 * D.derivBound / D.gradMin) / D.gradMin +
    2 * M_bd * D.derivBound / D.gradMin ^ 2
  M_bd + C_μ * D.derivBound + (M_bd / D.gradMin) * D.derivBound

private def nearEndpointGlaeserCoeff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (D : UniformDefiningFunction Ω) (M_bd : ℝ) : ℝ :=
  let M_H0 := nearEndpointHessBound D M_bd
  let C₃_r := M_H0 / 6
  1 + (1 / 2) * M_H0 + (3 * M_H0 * D.derivBound / D.gradMin + 8 * C₃_r) * D.glaeserScale

private def nearEndpointScaledGlaeserCoeff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (D : UniformDefiningFunction Ω) (M_bd κ_ee : ℝ) : ℝ :=
  let M_H0 := nearEndpointHessBound D M_bd
  let C₃_r := M_H0 / 6
  let C_Hr := nearEndpointHessDiffCoeff D M_bd
  let K_Hee := κ_ee + C_Hr + 4 * M_H0 * D.derivBound / D.gradMin
  1 + (1 / 2) * K_Hee + (3 * M_H0 * D.derivBound / D.gradMin + 8 * C₃_r) * D.glaeserScale

private def nearEndpointSigmaWeight {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (D : UniformDefiningFunction Ω) (M_bd κ_ee κ_ew : ℝ) : ℝ :=
  let M_H0 := nearEndpointHessBound D M_bd
  let C₃_r := M_H0 / 6
  let C_Hr := nearEndpointHessDiffCoeff D M_bd
  let K_Hev := κ_ew + C_Hr
  let C_sc := nearEndpointScaledGlaeserCoeff D M_bd κ_ee
  C_sc ^ 2 / 4 + (κ_ee + C_Hr) / 2 + M_H0 / 2 + K_Hev / 2 + C₃_r

/-- Tangential quadratic coefficient `A_near` in the near-endpoint chord domination estimate,
depending only on `D`, the boundary `C³` bound `M_bd`, transversality `γ`, and Hessian decay
constants `κ_ee`, `κ_ew`. -/
public def nearEndpointTangentCoeff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (D : UniformDefiningFunction Ω) (M_bd γ κ_ee κ_ew : ℝ) : ℝ :=
  let M_H0 := nearEndpointHessBound D M_bd
  let C₃_r := M_H0 / 6
  let C_Hr := nearEndpointHessDiffCoeff D M_bd
  let K_Hev := κ_ew + C_Hr
  let C_gl := nearEndpointGlaeserCoeff D M_bd
  let C_σ := nearEndpointSigmaWeight D M_bd κ_ee κ_ew
  let C_p2 := 4 * D.derivBound / γ
  C_gl ^ 2 / 4 + M_H0 + K_Hev / 2 + C₃_r + 2 * C_σ * C_p2 ^ 2

/-- Normal quadratic coefficient `C₁_near` in the near-endpoint chord domination estimate,
depending only on `D`, the boundary `C³` bound `M_bd`, transversality `γ`, and Hessian decay
constants `κ_ee`, `κ_ew`. -/
public def nearEndpointNormalCoeff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (D : UniformDefiningFunction Ω) (M_bd γ κ_ee κ_ew : ℝ) : ℝ :=
  let M_H0 := nearEndpointHessBound D M_bd
  let C₃_r := M_H0 / 6
  let C_gl := nearEndpointGlaeserCoeff D M_bd
  let C_σ := nearEndpointSigmaWeight D M_bd κ_ee κ_ew
  let C_p1 := 2 * (D.gradMax + D.derivBound) / γ
  (C_gl * D.derivBound / D.gradMin) ^ 2 + (3 / 2) * M_H0 + C₃_r + 2 * C_σ * C_p1 ^ 2

end Structures

section NearEndpointDomination

/-- Boundary-graph estimate bounding `d * σ ^ 2` in terms of `x₁ ^ 2 / d` and `‖v'‖ ^ 2` via
the first-order mean value theorem for `D.rho` along `[r₀, z]`. -/
private lemma chord_endpoint_sigma_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (D : UniformDefiningFunction Ω)
    {m₀ r₀ e z v' : EuclideanSpace ℝ (Fin n)} {x₁ σ d γ : ℝ}
    (hr₀ : r₀ ∈ frontier Ω) (hz : z ∈ frontier Ω)
    (hd_mem : d ∈ Ioc 0 (min 1 (D.nbhdRadius / 2)))
    (he_norm : ‖e‖ = 1) (hgm₀_pos : 0 < ‖∇ D.rho m₀‖)
    (hγ : 0 < γ) (hgr₀_e : γ * d ≤ |⟪∇ D.rho r₀, e⟫_ℝ|)
    (hgrad_r₀m₀ : ‖∇ D.rho r₀ - ∇ D.rho m₀‖ ≤ D.derivBound * d)
    (hzr_eq : z - r₀ = x₁ • D.unitNormal m₀ + σ • e + v')
    (hv'_ν : ⟪v', D.unitNormal m₀⟫_ℝ = 0)
    (hz_near : ‖z - r₀‖ ≤ D.nearEndpointRadius γ * d) :
    d * σ ^ 2 ≤
      (2 * (2 * (D.gradMax + D.derivBound) / γ) ^ 2 / d) * x₁ ^ 2 +
      (2 * (4 * D.derivBound / γ) ^ 2) * ‖v'‖ ^ 2 := by
  have hd_pos : 0 < d := hd_mem.1
  have hd_le1 : d ≤ 1 := hd_mem.2.trans (min_le_left _ _)
  have hd_rW : d ≤ D.nbhdRadius / 2 := hd_mem.2.trans (min_le_right _ _)
  have hM_ρ_pos : 0 < D.derivBound := lt_of_lt_of_le zero_lt_one D.one_le_derivBound
  have hr_W : 0 < D.nbhdRadius := D.nbhdRadius_pos
  have hρ2 : ContDiffOn ℝ 2 D.rho D.nbhd := D.contDiffOn_rho.of_le (by norm_num)
  let C_p1 := 2 * (D.gradMax + D.derivBound) / γ
  let C_p2 := 4 * D.derivBound / γ
  let ν := D.unitNormal m₀
  have hr₀_cl : r₀ ∈ closure Ω := frontier_subset_closure hr₀
  have hν_norm : ‖ν‖ = 1 := by
    simp only [ν, UniformDefiningFunction.unitNormal, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hgm₀_pos.le)]
    exact inv_mul_cancel₀ hgm₀_pos.ne'
  let c_p : ℝ := D.nearEndpointRadius γ
  have hc_p_pos : 0 < c_p := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hc_p_le1 : c_p ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_p_γ : D.derivBound * c_p ≤ γ / 2 := by
    have h : D.derivBound * c_p ≤ D.derivBound * (γ / (2 * D.derivBound)) :=
      mul_le_mul_of_nonneg_left
        (min_le_left (γ / (2 * D.derivBound)) (min (1 / 2) (D.nbhdRadius / 2))) hM_ρ_pos.le
    have heq : D.derivBound * (γ / (2 * D.derivBound)) = γ / 2 := by
      field_simp [hM_ρ_pos.ne']
    exact h.trans_eq heq
  have hzr_le_d : ‖z - r₀‖ ≤ d := hz_near.trans (by nlinarith only [hc_p_le1, hd_pos])
  have hρ_mvt : |⟪∇ D.rho r₀, z - r₀⟫_ℝ| ≤ D.derivBound * ‖z - r₀‖ ^ 2 := by
    let g : ℝ → ℝ := fun τ ↦ D.rho (r₀ + τ • (z - r₀)) - D.rho r₀ - τ * ⟪∇ D.rho r₀, z - r₀⟫_ℝ
    have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, r₀ + τ • (z - r₀) ∈ closedBall r₀ D.nbhdRadius :=
      fun τ hτ ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hτ.1]
      have h1 : τ * ‖z - r₀‖ ≤ 1 * d := mul_le_mul hτ.2 hzr_le_d (norm_nonneg _) zero_le_one
      linarith only [h1, hd_rW, hr_W]
    have hg_d : ∀ τ ∈ Icc (0 : ℝ) 1,
        HasDerivAt g ⟪∇ D.rho (r₀ + τ • (z - r₀)) - ∇ D.rho r₀, z - r₀⟫_ℝ τ := fun τ hτ ↦ by
      have hline : HasDerivAt (fun r : ℝ ↦ r₀ + r • (z - r₀)) (z - r₀) τ := by
        simpa using ((hasDerivAt_id' τ).smul_const (z - r₀)).const_add r₀
      have hρd : HasGradientAt D.rho (∇ D.rho (r₀ + τ • (z - r₀))) (r₀ + τ • (z - r₀)) :=
        ((hρ2.contDiffAt (D.isOpen_nbhd.mem_nhds
          (D.closedBall_subset_nbhd r₀ hr₀_cl (hseg τ hτ)))).differentiableAt
          two_ne_zero).hasGradientAt
      have hcomp : HasDerivAt (fun r ↦ D.rho (r₀ + r • (z - r₀)))
          ⟪∇ D.rho (r₀ + τ • (z - r₀)), z - r₀⟫_ℝ τ := by
        simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
          hρd.hasFDerivAt.comp_hasDerivAt τ hline
      have hlin : HasDerivAt (fun r ↦ r * ⟪∇ D.rho r₀, z - r₀⟫_ℝ) ⟪∇ D.rho r₀, z - r₀⟫_ℝ τ := by
        simpa using (hasDerivAt_id' τ).mul_const ⟪∇ D.rho r₀, z - r₀⟫_ℝ
      have hsub := (hcomp.sub_const (D.rho r₀)).sub hlin
      convert hsub using 1; rw [inner_sub_left]
    have hbd : ∀ τ ∈ Ico (0 : ℝ) 1,
        ‖⟪∇ D.rho (r₀ + τ • (z - r₀)) - ∇ D.rho r₀, z - r₀⟫_ℝ‖ ≤
          D.derivBound * ‖z - r₀‖ ^ 2 := fun τ hτ ↦ by
      have hlip := (D.nbhd_bounds r₀ hr₀_cl (r₀ + τ • (z - r₀)) (hseg τ ⟨hτ.1, hτ.2.le⟩)).2.2.2
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1] at hlip
      rw [Real.norm_eq_abs]
      calc |⟪∇ D.rho (r₀ + τ • (z - r₀)) - ∇ D.rho r₀, z - r₀⟫_ℝ|
          ≤ ‖∇ D.rho (r₀ + τ • (z - r₀)) - ∇ D.rho r₀‖ * ‖z - r₀‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (D.derivBound * (τ * ‖z - r₀‖)) * ‖z - r₀‖ :=
            mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ ≤ (D.derivBound * (1 * ‖z - r₀‖)) * ‖z - r₀‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hτ.2.le (norm_nonneg _)) hM_ρ_pos.le) (norm_nonneg _)
        _ = D.derivBound * ‖z - r₀‖ ^ 2 := by ring
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun τ hτ ↦ (hg_d τ hτ).hasDerivWithinAt) hbd
    have hg0 : g 0 = 0 := by simp [g]
    have hg1 : g 1 = -⟪∇ D.rho r₀, z - r₀⟫_ℝ := by
      simp [g, D.rho_eq_zero_on_frontier z hz, D.rho_eq_zero_on_frontier r₀ hr₀]
    rw [hg1, hg0, sub_zero, Real.norm_eq_abs, abs_neg] at hmvt
    exact hmvt
  have hzr_sum : ‖z - r₀‖ ≤ |x₁| + |σ| + ‖v'‖ := by
    rw [hzr_eq]
    calc ‖x₁ • ν + σ • e + v'‖ ≤ ‖x₁ • ν + σ • e‖ + ‖v'‖ := norm_add_le _ _
      _ ≤ ‖x₁ • ν‖ + ‖σ • e‖ + ‖v'‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = |x₁| + |σ| + ‖v'‖ := by
          rw [norm_smul x₁ ν, norm_smul σ e, hν_norm, he_norm, mul_one, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs]
  have hrem_bd : D.derivBound * ‖z - r₀‖ ^ 2 ≤
      (D.derivBound * c_p * d) * |σ| + (D.derivBound * c_p * d) * |x₁| +
      (D.derivBound * c_p * d) * ‖v'‖ := by
    have h1 : ‖z - r₀‖ ^ 2 ≤ (c_p * d) * (|x₁| + |σ| + ‖v'‖) := by
      rw [sq]
      exact mul_le_mul hz_near hzr_sum (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 hM_ρ_pos.le
    linarith only [h2]
  have hinner_exp : ⟪∇ D.rho r₀, z - r₀⟫_ℝ =
      σ * ⟪∇ D.rho r₀, e⟫_ℝ + x₁ * ⟪∇ D.rho r₀, ν⟫_ℝ + ⟪∇ D.rho r₀, v'⟫_ℝ := by
    rw [hzr_eq, inner_add_right, inner_add_right, real_inner_smul_right (y := ν),
      real_inner_smul_right (y := e)]
    ring
  have hx1_term : |x₁ * ⟪∇ D.rho r₀, ν⟫_ℝ| ≤ D.gradMax * |x₁| := by
    rw [abs_mul]
    calc |x₁| * |⟪∇ D.rho r₀, ν⟫_ℝ| ≤ |x₁| * (‖∇ D.rho r₀‖ * ‖ν‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ ≤ |x₁| * D.gradMax := by
          rw [hν_norm, mul_one]
          exact mul_le_mul_of_nonneg_left (D.norm_grad_bounds_on_frontier r₀ hr₀).2 (abs_nonneg _)
      _ = D.gradMax * |x₁| := mul_comm _ _
  have hv'_term : |⟪∇ D.rho r₀, v'⟫_ℝ| ≤ D.derivBound * d * ‖v'‖ := by
    have h0 : ⟪∇ D.rho m₀, v'⟫_ℝ = 0 := by
      have : ‖∇ D.rho m₀‖ * ⟪ν, v'⟫_ℝ = ⟪∇ D.rho m₀, v'⟫_ℝ := by
        simp only [ν, UniformDefiningFunction.unitNormal, real_inner_smul_left]
        field_simp [hgm₀_pos.ne']
      rw [← this, real_inner_comm v' ν, hv'_ν, mul_zero]
    have hsub : ⟪∇ D.rho r₀, v'⟫_ℝ = ⟪∇ D.rho r₀ - ∇ D.rho m₀, v'⟫_ℝ := by
      rw [inner_sub_left, h0, sub_zero]
    rw [hsub]
    calc |⟪∇ D.rho r₀ - ∇ D.rho m₀, v'⟫_ℝ| ≤ ‖∇ D.rho r₀ - ∇ D.rho m₀‖ * ‖v'‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (D.derivBound * d) * ‖v'‖ := mul_le_mul_of_nonneg_right hgrad_r₀m₀ (norm_nonneg _)
  have hσ_lo : γ * d * |σ| ≤ |σ * ⟪∇ D.rho r₀, e⟫_ℝ| := by
    rw [abs_mul, mul_comm |σ|]
    exact mul_le_mul_of_nonneg_right hgr₀_e (abs_nonneg _)
  have htri : |σ * ⟪∇ D.rho r₀, e⟫_ℝ| ≤
      |⟪∇ D.rho r₀, z - r₀⟫_ℝ| + |x₁ * ⟪∇ D.rho r₀, ν⟫_ℝ| + |⟪∇ D.rho r₀, v'⟫_ℝ| := by
    have heq : σ * ⟪∇ D.rho r₀, e⟫_ℝ =
        ⟪∇ D.rho r₀, z - r₀⟫_ℝ - x₁ * ⟪∇ D.rho r₀, ν⟫_ℝ - ⟪∇ D.rho r₀, v'⟫_ℝ := by
      linarith only [hinner_exp]
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hcp_d : c_p * d ≤ 1 := by nlinarith only [hc_p_le1, hd_le1, hc_p_pos, hd_pos]
  have hσ_lin : (γ / 2) * d * |σ| ≤
      (D.gradMax + D.derivBound) * |x₁| + (2 * D.derivBound * d) * ‖v'‖ := by
    have h1 : (D.derivBound * c_p * d) * |σ| ≤ (γ / 2) * d * |σ| := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_p_γ hd_pos.le)
        (abs_nonneg σ)
      linarith only [this]
    have h2 : (D.derivBound * c_p * d) * |x₁| ≤ D.derivBound * |x₁| := by
      have := mul_le_mul_of_nonneg_left hcp_d hM_ρ_pos.le
      have := mul_le_mul_of_nonneg_right this (abs_nonneg x₁)
      linarith only [this]
    have h3 : (D.derivBound * c_p * d) * ‖v'‖ ≤ (D.derivBound * d) * ‖v'‖ := by
      have : c_p ≤ 1 := by linarith only [hc_p_le1]
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ D.derivBound * d)
      have := mul_le_mul_of_nonneg_right this (norm_nonneg v')
      linarith only [this]
    linarith only [hσ_lo, htri, hρ_mvt, hrem_bd, hx1_term, hv'_term, h1, h2, h3]
  have hσ_le : |σ| ≤ C_p1 * (|x₁| / d) + C_p2 * ‖v'‖ := by
    have hden : 0 < (γ / 2) * d := by positivity
    have h1 : (γ / 2) * d * (C_p1 * (|x₁| / d) + C_p2 * ‖v'‖) =
        (D.gradMax + D.derivBound) * |x₁| + (2 * D.derivBound * d) * ‖v'‖ := by
      simp only [C_p1, C_p2]; field_simp [hγ.ne', hd_pos.ne']; ring
    exact le_of_mul_le_mul_left (hσ_lin.trans_eq h1.symm) hden
  have hσ2 : σ ^ 2 ≤ 2 * C_p1 ^ 2 * (x₁ ^ 2 / d ^ 2) + 2 * C_p2 ^ 2 * ‖v'‖ ^ 2 := by
    have h1 : |σ| ^ 2 ≤ (C_p1 * (|x₁| / d) + C_p2 * ‖v'‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hσ_le 2
    have h2 : (C_p1 * (|x₁| / d) + C_p2 * ‖v'‖) ^ 2 ≤
        2 * (C_p1 * (|x₁| / d)) ^ 2 + 2 * (C_p2 * ‖v'‖) ^ 2 := by
      nlinarith only [sq_nonneg (C_p1 * (|x₁| / d) - C_p2 * ‖v'‖)]
    have h3 : (C_p1 * (|x₁| / d)) ^ 2 = C_p1 ^ 2 * (x₁ ^ 2 / d ^ 2) := by
      rw [mul_pow, div_pow |x₁| d 2, sq_abs]
    have h4 : (C_p2 * ‖v'‖) ^ 2 = C_p2 ^ 2 * ‖v'‖ ^ 2 := by ring
    rw [sq_abs] at h1
    linarith only [h1, h2, h3, h4]
  have hmul := mul_le_mul_of_nonneg_left hσ2 hd_pos.le
  have hl1 : d * (2 * C_p1 ^ 2 * (x₁ ^ 2 / d ^ 2)) = (2 * C_p1 ^ 2 / d) * x₁ ^ 2 := by
    field_simp [hd_pos.ne']
  have hl2 : d * (2 * C_p2 ^ 2 * ‖v'‖ ^ 2) ≤ (2 * C_p2 ^ 2) * ‖v'‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hd_le1
      (by positivity : (0 : ℝ) ≤ 2 * C_p2 ^ 2 * ‖v'‖ ^ 2)
    linarith only [this]
  change d * σ ^ 2 ≤ (2 * C_p1 ^ 2 / d) * x₁ ^ 2 + (2 * C_p2 ^ 2) * ‖v'‖ ^ 2
  linarith only [hmul, hl1, hl2]

/-- Constructs a normal-eliminated `SecondOrderTaylorJet` at `r₀ ∈ frontier Ω` and transfers
the normal-eliminated Hessian bounds from `m₀` to `r₀`. -/
private lemma chord_endpoint_taylor_hess {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    (D : UniformDefiningFunction Ω) (B : BoundaryComparison Ω)
    {m₀ r₀ e v' : EuclideanSpace ℝ (Fin n)} {d M κ_ee κ_ew : ℝ}
    (hm₀ : m₀ ∈ Ω) (hr₀ : r₀ ∈ frontier Ω) (hd_mem : d ∈ Ioc 0 1)
    (he_norm : ‖e‖ = 1) (hr₀m₀_le : ‖r₀ - m₀‖ ≤ d) (hr₀_cb : r₀ ∈ closedBall m₀ D.nbhdRadius)
    (hgm₀_lo : D.gradMin / 2 ≤ ‖∇ D.rho m₀‖)
    (hgrad_r₀m₀ : ‖∇ D.rho r₀ - ∇ D.rho m₀‖ ≤ D.derivBound * d)
    (hval_r₀ : B.val r₀ ≤ M)
    (hv'_ν : ⟪v', D.unitNormal m₀⟫_ℝ = 0) (hv'_e : ⟪v', e⟫_ℝ = 0)
    (hH0_ee : |normalEliminatedHessian D.rho B.boundaryFun m₀ e e| ≤ κ_ee * d)
    (hH0_ew : ∀ w, ⟪w, D.unitNormal m₀⟫_ℝ = 0 → ⟪w, e⟫_ℝ = 0 →
      |normalEliminatedHessian D.rho B.boundaryFun m₀ e w| ≤ κ_ew * Real.sqrt d * ‖w‖) :
    let M_H0 := nearEndpointHessBound D B.derivBound
    let C₃_r := M_H0 / 6
    let C_Hr := nearEndpointHessDiffCoeff D B.derivBound
    let K_Hev := κ_ew + C_Hr
    let ν := D.unitNormal m₀
    let νr := D.unitNormal r₀
    ∃ J : SecondOrderTaylorJet (closure Ω) r₀,
      J.hessBound = M_H0 ∧
      J.remBound = C₃_r ∧
      (∀ x ∈ frontier Ω, J.fn x = B.val x) ∧
      (∀ x ∈ frontier Ω, 0 ≤ J.fn x) ∧
      J.fn r₀ ≤ M ∧
      J.lin νr = 0 ∧
      ‖νr - ν‖ ≤ (2 * D.derivBound / D.gradMin) * d ∧
      |J.hess e e| ≤ (κ_ee + C_Hr) * d ∧
      |J.hess e v'| ≤ K_Hev * Real.sqrt d * ‖v'‖ := by
  intro M_H0 C₃_r C_Hr K_Hev ν νr
  have hd_pos : 0 < d := hd_mem.1
  have hd_le1 : d ≤ 1 := hd_mem.2
  have hg_min : 0 < D.gradMin := D.gradMin_pos
  have hr_W : 0 < D.nbhdRadius := D.nbhdRadius_pos
  have hM_ρ_pos : 0 < D.derivBound := lt_of_lt_of_le zero_lt_one D.one_le_derivBound
  have hM_all_pos : 0 < B.derivBound := lt_of_lt_of_le zero_lt_one B.one_le_derivBound
  have hρ2 : ContDiffOn ℝ 2 D.rho D.nbhd := D.contDiffOn_rho.of_le (by norm_num)
  have hm₀_cl : m₀ ∈ closure Ω := subset_closure hm₀
  have hr₀_cl : r₀ ∈ closure Ω := frontier_subset_closure hr₀
  have hgm₀_pos : 0 < ‖∇ D.rho m₀‖ := lt_of_lt_of_le (by positivity) hgm₀_lo
  have hν_norm : ‖ν‖ = 1 := by
    simp only [ν, UniformDefiningFunction.unitNormal, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hgm₀_pos.le)]
    exact inv_mul_cancel₀ hgm₀_pos.ne'
  obtain ⟨G_φr, H_φr, hGφr_bd, hHφr_bd, hHφr_sym, hlip_φr, htay_φr⟩ :=
    exists_taylor3_at_closure hΩ.isOpen hΩ.convex hΩ.nonempty B.continuousOn_boundaryFun
      B.contDiffOn_boundaryFun hM_all_pos.le B.iteratedFDeriv_le hr₀_cl
  have hDm_ρ : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m D.rho x‖ ≤ D.derivBound :=
    fun m hm x hx ↦
    (D.nbhd_bounds x (subset_closure hx) x (Metric.mem_closedBall_self hr_W.le)).1 m hm
  obtain ⟨-, -, htay_ρr⟩ := taylor3_defining_at_closure hΩ D.isOpen_nbhd D.closure_subset_nbhd
    D.contDiffOn_rho hM_ρ_pos.le hDm_ρ hr₀_cl
  have hgr₀_min : D.gradMin ≤ ‖∇ D.rho r₀‖ := (D.norm_grad_bounds_on_frontier r₀ hr₀).1
  have hgr₀_pos : 0 < ‖∇ D.rho r₀‖ := lt_of_lt_of_le hg_min hgr₀_min
  have hνr_norm : ‖νr‖ = 1 := by
    simp only [νr, UniformDefiningFunction.unitNormal, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hgr₀_pos.le)]
    exact inv_mul_cancel₀ hgr₀_pos.ne'
  let μ_r : ℝ := G_φr νr / ‖∇ D.rho r₀‖
  have hμr_abs : |μ_r| ≤ B.derivBound / D.gradMin := by
    have hnum : |G_φr νr| ≤ B.derivBound := by
      calc |G_φr νr| = ‖G_φr νr‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖G_φr‖ * ‖νr‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖G_φr‖ := by rw [hνr_norm, mul_one]
        _ ≤ B.derivBound := hGφr_bd
    have h1 : |μ_r| = |G_φr νr| / ‖∇ D.rho r₀‖ := by
      simp only [μ_r, abs_div, abs_of_pos hgr₀_pos]
    rw [h1]
    exact div_le_div₀ hM_all_pos.le hnum hg_min hgr₀_min
  let ψ_r : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ B.boundaryFun x - μ_r * D.rho x
  let G_r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := G_φr - μ_r • fderiv ℝ D.rho r₀
  let H_r : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    H_φr - μ_r • fderiv ℝ (fderiv ℝ D.rho) r₀
  have hψr_fr : ∀ x ∈ frontier Ω, ψ_r x = B.val x := fun x hx ↦ by
    simp only [ψ_r, D.rho_eq_zero_on_frontier x hx, mul_zero, sub_zero, B.eqOn_frontier hx]
  have hψr_nn : ∀ x ∈ frontier Ω, 0 ≤ ψ_r x := fun x hx ↦ by
    rw [hψr_fr x hx]; exact B.nonneg_on_closure x (frontier_subset_closure hx)
  have hψr_r₀ : ψ_r r₀ ≤ M := by rw [hψr_fr r₀ hr₀]; exact hval_r₀
  have hGr_norm : G_r νr = 0 := by
    have hdρ : DifferentiableAt ℝ D.rho r₀ :=
      (hρ2.contDiffAt (D.isOpen_nbhd.mem_nhds
        (D.closure_subset_nbhd hr₀_cl))).differentiableAt two_ne_zero
    have h1 : fderiv ℝ D.rho r₀ νr = ‖∇ D.rho r₀‖ := by
      have hfd : fderiv ℝ D.rho r₀ νr = ⟪∇ D.rho r₀, νr⟫_ℝ := by
        simp only [hdρ.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
      rw [hfd]
      simp only [νr, UniformDefiningFunction.unitNormal, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      field_simp [hgr₀_pos.ne']
    simp only [G_r, sub_apply, smul_apply, smul_eq_mul,
      h1, μ_r, div_mul_cancel₀ _ hgr₀_pos.ne', sub_self]
  have hHr_bd : ‖H_r‖ ≤ M_H0 := by
    have hHρr : ‖fderiv ℝ (fderiv ℝ D.rho) r₀‖ ≤ D.derivBound := by
      simpa [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv] using
        (D.nbhd_bounds r₀ hr₀_cl r₀ (Metric.mem_closedBall_self hr_W.le)).1 2 (by omega)
    calc ‖H_r‖ ≤ ‖H_φr‖ + ‖μ_r • fderiv ℝ (fderiv ℝ D.rho) r₀‖ := norm_sub_le _ _
      _ = ‖H_φr‖ + |μ_r| * ‖fderiv ℝ (fderiv ℝ D.rho) r₀‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ B.derivBound + (B.derivBound / D.gradMin) * D.derivBound :=
          add_le_add hHφr_bd (mul_le_mul hμr_abs hHρr (norm_nonneg _) (by positivity))
      _ ≤ M_H0 := by
          have : 0 ≤ (B.derivBound / D.gradMin) * D.derivBound := by positivity
          simp only [M_H0, nearEndpointHessBound]
          linarith only [this, show (2 * B.derivBound / D.gradMin) * D.derivBound =
            2 * ((B.derivBound / D.gradMin) * D.derivBound) by ring]
  have hHr_sym : ∀ u w, H_r u w = H_r w u := fun u w ↦ by
    have hρ_sym : ∀ a b, fderiv ℝ (fderiv ℝ D.rho) r₀ a b = fderiv ℝ (fderiv ℝ D.rho) r₀ b a :=
      (D.contDiffOn_rho.contDiffAt
        (D.isOpen_nbhd.mem_nhds (D.closure_subset_nbhd hr₀_cl))).isSymmSndFDerivAt (by norm_num)
    simp only [H_r, sub_apply, smul_apply, smul_eq_mul,
      hHφr_sym u w, hρ_sym u w]
  have htay_ψr : ∀ x ∈ closure Ω,
      |ψ_r x - (ψ_r r₀ + G_r (x - r₀) + (1 / 2) * H_r (x - r₀) (x - r₀))| ≤
        C₃_r * ‖x - r₀‖ ^ 3 := fun x hx ↦ by
    have hdρ : DifferentiableAt ℝ D.rho r₀ :=
      (hρ2.contDiffAt (D.isOpen_nbhd.mem_nhds
        (D.closure_subset_nbhd hr₀_cl))).differentiableAt two_ne_zero
    have hfd_eq : fderiv ℝ D.rho r₀ (x - r₀) = ⟪∇ D.rho r₀, x - r₀⟫_ℝ := by
      simp only [hdρ.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
    have heq : ψ_r x - (ψ_r r₀ + G_r (x - r₀) + (1 / 2) * H_r (x - r₀) (x - r₀)) =
        (B.boundaryFun x -
          (B.boundaryFun r₀ + G_φr (x - r₀) + (1 / 2) * H_φr (x - r₀) (x - r₀))) -
        μ_r * (D.rho x - (D.rho r₀ + ⟪∇ D.rho r₀, x - r₀⟫_ℝ +
          (1 / 2) * fderiv ℝ (fderiv ℝ D.rho) r₀ (x - r₀) (x - r₀))) := by
      simp only [ψ_r, G_r, H_r, sub_apply, smul_apply,
        smul_eq_mul, hfd_eq]
      ring
    rw [heq]
    have h1 := htay_φr x hx
    have h2 := htay_ρr x hx
    calc |(B.boundaryFun x -
          (B.boundaryFun r₀ + G_φr (x - r₀) + (1 / 2) * H_φr (x - r₀) (x - r₀))) -
          μ_r * (D.rho x - (D.rho r₀ + ⟪∇ D.rho r₀, x - r₀⟫_ℝ +
            (1 / 2) * fderiv ℝ (fderiv ℝ D.rho) r₀ (x - r₀) (x - r₀)))|
        ≤ |B.boundaryFun x -
            (B.boundaryFun r₀ + G_φr (x - r₀) + (1 / 2) * H_φr (x - r₀) (x - r₀))| +
          |μ_r| * |D.rho x - (D.rho r₀ + ⟪∇ D.rho r₀, x - r₀⟫_ℝ +
            (1 / 2) * fderiv ℝ (fderiv ℝ D.rho) r₀ (x - r₀) (x - r₀))| :=
          (abs_sub _ _).trans (by rw [abs_mul])
      _ ≤ (B.derivBound / 6) * ‖x - r₀‖ ^ 3 +
          (B.derivBound / D.gradMin) * ((D.derivBound / 6) * ‖x - r₀‖ ^ 3) :=
          add_le_add h1 (mul_le_mul hμr_abs h2 (abs_nonneg _) (by positivity))
      _ ≤ C₃_r * ‖x - r₀‖ ^ 3 := by
          have : 0 ≤ (B.derivBound / D.gradMin) * (D.derivBound / 6) * ‖x - r₀‖ ^ 3 := by
            positivity
          simp only [C₃_r, M_H0, nearEndpointHessBound]
          linarith only [this,
            show (B.derivBound + 2 * B.derivBound / D.gradMin * D.derivBound) / 6 *
                ‖x - r₀‖ ^ 3 =
              B.derivBound / 6 * ‖x - r₀‖ ^ 3 +
              2 * ((B.derivBound / D.gradMin) * (D.derivBound / 6) * ‖x - r₀‖ ^ 3) by ring]
  have hνr_diff : ‖νr - ν‖ ≤ (2 * D.derivBound / D.gradMin) * d := by
    have hsplit : νr - ν = ‖∇ D.rho r₀‖⁻¹ • (∇ D.rho r₀ - ∇ D.rho m₀) +
        (‖∇ D.rho r₀‖⁻¹ - ‖∇ D.rho m₀‖⁻¹) • ∇ D.rho m₀ := by
      simp only [νr, ν, UniformDefiningFunction.unitNormal, smul_sub, sub_smul]; abel
    have hnorm_diff : |‖∇ D.rho m₀‖ - ‖∇ D.rho r₀‖| ≤ D.derivBound * d := by
      calc |‖∇ D.rho m₀‖ - ‖∇ D.rho r₀‖| ≤ ‖∇ D.rho m₀ - ∇ D.rho r₀‖ := abs_norm_sub_norm_le _ _
        _ = ‖∇ D.rho r₀ - ∇ D.rho m₀‖ := norm_sub_rev _ _
        _ ≤ D.derivBound * d := hgrad_r₀m₀
    have h1 : ‖‖∇ D.rho r₀‖⁻¹ • (∇ D.rho r₀ - ∇ D.rho m₀)‖ ≤
        (D.derivBound / D.gradMin) * d := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgr₀_pos.le), inv_mul_eq_div]
      calc ‖∇ D.rho r₀ - ∇ D.rho m₀‖ / ‖∇ D.rho r₀‖ ≤ (D.derivBound * d) / D.gradMin :=
            div_le_div₀ (by positivity) hgrad_r₀m₀ hg_min hgr₀_min
        _ = (D.derivBound / D.gradMin) * d := by ring
    have h2 : ‖(‖∇ D.rho r₀‖⁻¹ - ‖∇ D.rho m₀‖⁻¹) • ∇ D.rho m₀‖ ≤
        (D.derivBound / D.gradMin) * d := by
      rw [norm_smul, Real.norm_eq_abs]
      have hinv : ‖∇ D.rho r₀‖⁻¹ - ‖∇ D.rho m₀‖⁻¹ =
          (‖∇ D.rho m₀‖ - ‖∇ D.rho r₀‖) / (‖∇ D.rho r₀‖ * ‖∇ D.rho m₀‖) := by
        field_simp [hgr₀_pos.ne', hgm₀_pos.ne']
      rw [hinv, abs_div, abs_of_pos (mul_pos hgr₀_pos hgm₀_pos)]
      have hsimp : |‖∇ D.rho m₀‖ - ‖∇ D.rho r₀‖| / (‖∇ D.rho r₀‖ * ‖∇ D.rho m₀‖) *
            ‖∇ D.rho m₀‖ =
          |‖∇ D.rho m₀‖ - ‖∇ D.rho r₀‖| / ‖∇ D.rho r₀‖ := by
        field_simp [hgr₀_pos.ne', hgm₀_pos.ne']
      rw [hsimp]
      calc |‖∇ D.rho m₀‖ - ‖∇ D.rho r₀‖| / ‖∇ D.rho r₀‖ ≤ (D.derivBound * d) / D.gradMin :=
            div_le_div₀ (by positivity) hnorm_diff hg_min hgr₀_min
        _ = (D.derivBound / D.gradMin) * d := by ring
    calc ‖νr - ν‖ ≤ ‖‖∇ D.rho r₀‖⁻¹ • (∇ D.rho r₀ - ∇ D.rho m₀)‖ +
          ‖(‖∇ D.rho r₀‖⁻¹ - ‖∇ D.rho m₀‖⁻¹) • ∇ D.rho m₀‖ := by
            rw [hsplit]; exact norm_add_le _ _
      _ ≤ (D.derivBound / D.gradMin) * d + (D.derivBound / D.gradMin) * d := add_le_add h1 h2
      _ = (2 * D.derivBound / D.gradMin) * d := by ring
  let lam0 : ℝ := fderiv ℝ B.boundaryFun m₀ ν / ‖∇ D.rho m₀‖
  let H_0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    normalEliminatedHessian D.rho B.boundaryFun m₀
  let C_μ : ℝ := B.derivBound * (1 + 2 * D.derivBound / D.gradMin) / D.gradMin +
    2 * B.derivBound * D.derivBound / D.gradMin ^ 2
  have hHr_H0 : ‖H_r - H_0‖ ≤ C_Hr * d := by
    have hGφ_m₀ : ‖fderiv ℝ B.boundaryFun m₀‖ ≤ B.derivBound := by
      simpa [norm_iteratedFDeriv_one] using B.iteratedFDeriv_le 1 (by omega) m₀ hm₀
    have hHρ_m₀ : ‖fderiv ℝ (fderiv ℝ D.rho) m₀‖ ≤ D.derivBound := by
      simpa [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv] using
        (D.nbhd_bounds m₀ hm₀_cl m₀ (Metric.mem_closedBall_self hr_W.le)).1 2 (by omega)
    have hμ_diff : |μ_r - lam0| ≤ C_μ * d := by
      have hG_diff : |G_φr νr - fderiv ℝ B.boundaryFun m₀ ν| ≤
          B.derivBound * (1 + 2 * D.derivBound / D.gradMin) * d := by
        have hsplit : G_φr νr - fderiv ℝ B.boundaryFun m₀ ν =
            (G_φr - fderiv ℝ B.boundaryFun m₀) νr + fderiv ℝ B.boundaryFun m₀ (νr - ν) := by
          simp only [sub_apply, map_sub]; ring
        have h1 : |(G_φr - fderiv ℝ B.boundaryFun m₀) νr| ≤ B.derivBound * d := by
          calc |(G_φr - fderiv ℝ B.boundaryFun m₀) νr| =
                ‖(G_φr - fderiv ℝ B.boundaryFun m₀) νr‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖G_φr - fderiv ℝ B.boundaryFun m₀‖ * ‖νr‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖G_φr - fderiv ℝ B.boundaryFun m₀‖ := by rw [hνr_norm, mul_one]
            _ ≤ B.derivBound * ‖r₀ - m₀‖ := (hlip_φr m₀ hm₀).1
            _ ≤ B.derivBound * d := mul_le_mul_of_nonneg_left hr₀m₀_le hM_all_pos.le
        have h2 : |fderiv ℝ B.boundaryFun m₀ (νr - ν)| ≤
            B.derivBound * (2 * D.derivBound / D.gradMin) * d := by
          calc |fderiv ℝ B.boundaryFun m₀ (νr - ν)| =
                ‖fderiv ℝ B.boundaryFun m₀ (νr - ν)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ B.boundaryFun m₀‖ * ‖νr - ν‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ B.derivBound * ((2 * D.derivBound / D.gradMin) * d) :=
                mul_le_mul hGφ_m₀ hνr_diff (norm_nonneg _) hM_all_pos.le
            _ = B.derivBound * (2 * D.derivBound / D.gradMin) * d := by ring
        rw [hsplit]
        calc |(G_φr - fderiv ℝ B.boundaryFun m₀) νr + fderiv ℝ B.boundaryFun m₀ (νr - ν)|
            ≤ |(G_φr - fderiv ℝ B.boundaryFun m₀) νr| +
              |fderiv ℝ B.boundaryFun m₀ (νr - ν)| := abs_add_le _ _
          _ ≤ B.derivBound * d + B.derivBound * (2 * D.derivBound / D.gradMin) * d :=
              add_le_add h1 h2
          _ = B.derivBound * (1 + 2 * D.derivBound / D.gradMin) * d := by ring
      have hsplit : μ_r - lam0 = (G_φr νr - fderiv ℝ B.boundaryFun m₀ ν) / ‖∇ D.rho r₀‖ +
          fderiv ℝ B.boundaryFun m₀ ν * (‖∇ D.rho m₀‖ - ‖∇ D.rho r₀‖) /
            (‖∇ D.rho r₀‖ * ‖∇ D.rho m₀‖) := by
        simp only [μ_r, lam0]; field_simp [hgr₀_pos.ne', hgm₀_pos.ne']; ring
      have h1 : |(G_φr νr - fderiv ℝ B.boundaryFun m₀ ν) / ‖∇ D.rho r₀‖| ≤
          (B.derivBound * (1 + 2 * D.derivBound / D.gradMin) / D.gradMin) * d := by
        rw [abs_div, abs_of_pos hgr₀_pos]
        calc |G_φr νr - fderiv ℝ B.boundaryFun m₀ ν| / ‖∇ D.rho r₀‖
            ≤ (B.derivBound * (1 + 2 * D.derivBound / D.gradMin) * d) / D.gradMin :=
              div_le_div₀ (by positivity) hG_diff hg_min hgr₀_min
          _ = (B.derivBound * (1 + 2 * D.derivBound / D.gradMin) / D.gradMin) * d := by ring
      have h2 : |fderiv ℝ B.boundaryFun m₀ ν * (‖∇ D.rho m₀‖ - ‖∇ D.rho r₀‖) /
            (‖∇ D.rho r₀‖ * ‖∇ D.rho m₀‖)| ≤
          (2 * B.derivBound * D.derivBound / D.gradMin ^ 2) * d := by
        have hGν : |fderiv ℝ B.boundaryFun m₀ ν| ≤ B.derivBound := by
          calc |fderiv ℝ B.boundaryFun m₀ ν| = ‖fderiv ℝ B.boundaryFun m₀ ν‖ :=
                (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ B.boundaryFun m₀‖ * ‖ν‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ B.boundaryFun m₀‖ := by rw [hν_norm, mul_one]
            _ ≤ B.derivBound := hGφ_m₀
        have hgd : |‖∇ D.rho m₀‖ - ‖∇ D.rho r₀‖| ≤ D.derivBound * d := by
          calc |‖∇ D.rho m₀‖ - ‖∇ D.rho r₀‖| ≤ ‖∇ D.rho m₀ - ∇ D.rho r₀‖ :=
                abs_norm_sub_norm_le _ _
            _ = ‖∇ D.rho r₀ - ∇ D.rho m₀‖ := norm_sub_rev _ _
            _ ≤ D.derivBound * d := hgrad_r₀m₀
        have hden : D.gradMin * (D.gradMin / 2) ≤ ‖∇ D.rho r₀‖ * ‖∇ D.rho m₀‖ :=
          mul_le_mul hgr₀_min hgm₀_lo (by positivity) hgr₀_pos.le
        rw [abs_div, abs_mul, abs_of_pos (mul_pos hgr₀_pos hgm₀_pos)]
        calc |fderiv ℝ B.boundaryFun m₀ ν| * |‖∇ D.rho m₀‖ - ‖∇ D.rho r₀‖| /
              (‖∇ D.rho r₀‖ * ‖∇ D.rho m₀‖)
            ≤ (B.derivBound * (D.derivBound * d)) / (D.gradMin * (D.gradMin / 2)) :=
              div_le_div₀ (by positivity) (mul_le_mul hGν hgd (abs_nonneg _) hM_all_pos.le)
                (by positivity) hden
          _ = (2 * B.derivBound * D.derivBound / D.gradMin ^ 2) * d := by
              field_simp [hg_min.ne']
      rw [hsplit]
      calc |(G_φr νr - fderiv ℝ B.boundaryFun m₀ ν) / ‖∇ D.rho r₀‖ +
            fderiv ℝ B.boundaryFun m₀ ν * (‖∇ D.rho m₀‖ - ‖∇ D.rho r₀‖) /
              (‖∇ D.rho r₀‖ * ‖∇ D.rho m₀‖)|
          ≤ |(G_φr νr - fderiv ℝ B.boundaryFun m₀ ν) / ‖∇ D.rho r₀‖| +
            |fderiv ℝ B.boundaryFun m₀ ν * (‖∇ D.rho m₀‖ - ‖∇ D.rho r₀‖) /
              (‖∇ D.rho r₀‖ * ‖∇ D.rho m₀‖)| := abs_add_le _ _
        _ ≤ (B.derivBound * (1 + 2 * D.derivBound / D.gradMin) / D.gradMin) * d +
            (2 * B.derivBound * D.derivBound / D.gradMin ^ 2) * d := add_le_add h1 h2
        _ = C_μ * d := by simp only [C_μ]; ring
    have hHρ_lip :
        ‖fderiv ℝ (fderiv ℝ D.rho) r₀ - fderiv ℝ (fderiv ℝ D.rho) m₀‖ ≤ D.derivBound * d := by
      have hρ1 : ContDiffOn ℝ 2 (fderiv ℝ D.rho) D.nbhd :=
        D.contDiffOn_rho.fderiv_of_isOpen D.isOpen_nbhd (by norm_num)
      have hρ2' : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ D.rho)) D.nbhd :=
        hρ1.fderiv_of_isOpen D.isOpen_nbhd (by norm_num)
      have h := (convex_closedBall m₀ D.nbhdRadius).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx ↦ (hρ2'.contDiffAt (D.isOpen_nbhd.mem_nhds
          (D.closedBall_subset_nbhd m₀ hm₀_cl hx))).differentiableAt one_ne_zero)
        (fun x hx ↦ by
          rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv,
            norm_iteratedFDeriv_fderiv]
          exact (D.nbhd_bounds m₀ hm₀_cl x hx).1 3 le_rfl)
        (Metric.mem_closedBall_self hr_W.le) hr₀_cb
      exact h.trans (mul_le_mul_of_nonneg_left hr₀m₀_le hM_ρ_pos.le)
    have hsplit : H_r - H_0 = (H_φr - fderiv ℝ (fderiv ℝ B.boundaryFun) m₀) -
        (μ_r - lam0) • fderiv ℝ (fderiv ℝ D.rho) m₀ -
        μ_r • (fderiv ℝ (fderiv ℝ D.rho) r₀ - fderiv ℝ (fderiv ℝ D.rho) m₀) := by
      simp only [H_r, H_0, normalEliminatedHessian, ν, UniformDefiningFunction.unitNormal,
        lam0, sub_smul, smul_sub]
      abel
    rw [hsplit]
    have h1 : ‖H_φr - fderiv ℝ (fderiv ℝ B.boundaryFun) m₀‖ ≤ B.derivBound * d :=
      (hlip_φr m₀ hm₀).2.trans (mul_le_mul_of_nonneg_left hr₀m₀_le hM_all_pos.le)
    have h2 : ‖(μ_r - lam0) • fderiv ℝ (fderiv ℝ D.rho) m₀‖ ≤ (C_μ * D.derivBound) * d := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |μ_r - lam0| * ‖fderiv ℝ (fderiv ℝ D.rho) m₀‖ ≤ (C_μ * d) * D.derivBound :=
            mul_le_mul hμ_diff hHρ_m₀ (norm_nonneg _) (by positivity)
        _ = (C_μ * D.derivBound) * d := by ring
    have h3 : ‖μ_r • (fderiv ℝ (fderiv ℝ D.rho) r₀ - fderiv ℝ (fderiv ℝ D.rho) m₀)‖ ≤
        ((B.derivBound / D.gradMin) * D.derivBound) * d := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |μ_r| * ‖fderiv ℝ (fderiv ℝ D.rho) r₀ - fderiv ℝ (fderiv ℝ D.rho) m₀‖
          ≤ (B.derivBound / D.gradMin) * (D.derivBound * d) :=
            mul_le_mul hμr_abs hHρ_lip (norm_nonneg _) (by positivity)
        _ = ((B.derivBound / D.gradMin) * D.derivBound) * d := by ring
    calc ‖H_φr - fderiv ℝ (fderiv ℝ B.boundaryFun) m₀ -
          (μ_r - lam0) • fderiv ℝ (fderiv ℝ D.rho) m₀ -
          μ_r • (fderiv ℝ (fderiv ℝ D.rho) r₀ - fderiv ℝ (fderiv ℝ D.rho) m₀)‖
        ≤ ‖H_φr - fderiv ℝ (fderiv ℝ B.boundaryFun) m₀ -
            (μ_r - lam0) • fderiv ℝ (fderiv ℝ D.rho) m₀‖ +
          ‖μ_r • (fderiv ℝ (fderiv ℝ D.rho) r₀ - fderiv ℝ (fderiv ℝ D.rho) m₀)‖ :=
          norm_sub_le _ _
      _ ≤ ‖H_φr - fderiv ℝ (fderiv ℝ B.boundaryFun) m₀‖ +
          ‖(μ_r - lam0) • fderiv ℝ (fderiv ℝ D.rho) m₀‖ +
          ‖μ_r • (fderiv ℝ (fderiv ℝ D.rho) r₀ - fderiv ℝ (fderiv ℝ D.rho) m₀)‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ B.derivBound * d + (C_μ * D.derivBound) * d +
          ((B.derivBound / D.gradMin) * D.derivBound) * d :=
          add_le_add (add_le_add h1 h2) h3
      _ = C_Hr * d := by
          simp only [C_Hr, nearEndpointHessDiffCoeff, C_μ]; ring
  have hHr_ee : |H_r e e| ≤ (κ_ee + C_Hr) * d := by
    have hdiff : |(H_r - H_0) e e| ≤ C_Hr * d := by
      calc |(H_r - H_0) e e| = ‖(H_r - H_0) e e‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(H_r - H_0) e‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖H_r - H_0‖ * ‖e‖) * ‖e‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖H_r - H_0‖ := by rw [he_norm, mul_one, mul_one]
        _ ≤ C_Hr * d := hHr_H0
    have hsp : H_r e e = H_0 e e + (H_r - H_0) e e := by
      simp only [sub_apply]; ring
    rw [hsp]
    have ht := abs_add_le (H_0 e e) ((H_r - H_0) e e)
    linarith only [ht, hH0_ee, hdiff]
  have hC_Hr_nn : 0 ≤ C_Hr := by simp only [C_Hr, nearEndpointHessDiffCoeff]; positivity
  have hM_H0_nn : 0 ≤ M_H0 := by simp only [M_H0, nearEndpointHessBound]; positivity
  have hC₃_r_nn : 0 ≤ C₃_r := by simp only [C₃_r]; positivity
  have hHr_ev : |H_r e v'| ≤ K_Hev * Real.sqrt d * ‖v'‖ := by
    have hdiff : |(H_r - H_0) e v'| ≤ C_Hr * Real.sqrt d * ‖v'‖ := by
      have hd_sq : d ≤ Real.sqrt d := by
        have h1 : d ^ 2 ≤ d := by nlinarith only [hd_pos, hd_le1]
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq hd_pos.le] at h2
      calc |(H_r - H_0) e v'| = ‖(H_r - H_0) e v'‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(H_r - H_0) e‖ * ‖v'‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖H_r - H_0‖ * ‖e‖) * ‖v'‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖H_r - H_0‖ * ‖v'‖ := by rw [he_norm, mul_one]
        _ ≤ (C_Hr * d) * ‖v'‖ := mul_le_mul_of_nonneg_right hHr_H0 (norm_nonneg _)
        _ ≤ (C_Hr * Real.sqrt d) * ‖v'‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hd_sq hC_Hr_nn) (norm_nonneg _)
        _ = C_Hr * Real.sqrt d * ‖v'‖ := by ring
    have hsp : H_r e v' = H_0 e v' + (H_r - H_0) e v' := by
      simp only [sub_apply]; ring
    rw [hsp]
    have h0 := hH0_ew v' hv'_ν hv'_e
    have ht := abs_add_le (H_0 e v') ((H_r - H_0) e v')
    have hKeq : κ_ew * Real.sqrt d * ‖v'‖ + C_Hr * Real.sqrt d * ‖v'‖ =
        K_Hev * Real.sqrt d * ‖v'‖ := by simp only [K_Hev]; ring
    linarith only [ht, h0, hdiff, hKeq]
  refine ⟨⟨ψ_r, G_r, H_r, M_H0, C₃_r, hM_H0_nn, hC₃_r_nn, hHr_bd, hHr_sym, htay_ψr⟩,
    rfl, rfl, hψr_fr, hψr_nn, hψr_r₀, hGr_norm, hνr_diff, hHr_ee, hHr_ev⟩

/-- Quantitative Glaeser gradient bounds on the linear part of a normal-eliminated
`SecondOrderTaylorJet` along `e`, `D.unitNormal m₀`, and `v'`. -/
private lemma chord_endpoint_grad_bounds {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    (D : UniformDefiningFunction Ω)
    {m₀ r₀ e v' : EuclideanSpace ℝ (Fin n)} {x₁ σ d M κ_ee C_Hr : ℝ}
    (hr₀ : r₀ ∈ frontier Ω)
    (hd_mem : d ∈ Ioc 0 (min 1 (D.gradMin / (2 * D.derivBound))))
    (he_norm : ‖e‖ = 1) (hgrad_e0 : ⟪∇ D.rho m₀, e⟫_ℝ = 0)
    (hgrad_r₀m₀ : ‖∇ D.rho r₀ - ∇ D.rho m₀‖ ≤ D.derivBound * d)
    (hM_mem : M ∈ Icc 0 (D.glaeserScale ^ 2 * d ^ 3))
    (J : SecondOrderTaylorJet (closure Ω) r₀)
    (hJ_nn : ∀ x ∈ frontier Ω, 0 ≤ J.fn x) (hJ_r₀ : J.fn r₀ ≤ M)
    (hJ_norm : J.lin (D.unitNormal r₀) = 0)
    (hνr_diff : ‖D.unitNormal r₀ - D.unitNormal m₀‖ ≤ (2 * D.derivBound / D.gradMin) * d)
    (hJ_ee : |J.hess e e| ≤ (κ_ee + C_Hr) * d) :
    let t_gl := D.glaeserScale
    let K_Hee := κ_ee + C_Hr + 4 * J.hessBound * D.derivBound / D.gradMin
    let C_gl := 1 + (1 / 2) * J.hessBound +
      (3 * J.hessBound * D.derivBound / D.gradMin + 8 * J.remBound) * t_gl
    let C_sc := 1 + (1 / 2) * K_Hee +
      (3 * J.hessBound * D.derivBound / D.gradMin + 8 * J.remBound) * t_gl
    |σ * J.lin e| ≤ M + (C_sc ^ 2 / 4) * (d * σ ^ 2) ∧
    |x₁ * J.lin (D.unitNormal m₀)| ≤
      M + (C_gl * D.derivBound / D.gradMin) ^ 2 * (x₁ ^ 2 / d) ∧
    |J.lin v'| ≤ M + (C_gl ^ 2 / 4) * ‖v'‖ ^ 2 := by
  intro t_gl K_Hee C_gl C_sc
  have hd_pos : 0 < d := hd_mem.1
  have hd_le1 : d ≤ 1 := hd_mem.2.trans (min_le_left _ _)
  have hd_g : d ≤ D.gradMin / (2 * D.derivBound) := hd_mem.2.trans (min_le_right _ _)
  have hM_nn : 0 ≤ M := hM_mem.1
  have hM_le : M ≤ D.glaeserScale ^ 2 * d ^ 3 := hM_mem.2
  have hg_min : 0 < D.gradMin := D.gradMin_pos
  have hr_W : 0 < D.nbhdRadius := D.nbhdRadius_pos
  have hM_ρ_pos : 0 < D.derivBound := lt_of_lt_of_le zero_lt_one D.one_le_derivBound
  have hM_H0 : 0 ≤ J.hessBound := J.hessBound_nonneg
  have hC₃_r : 0 ≤ J.remBound := J.remBound_nonneg
  have hρ2 : ContDiffOn ℝ 2 D.rho D.nbhd := D.contDiffOn_rho.of_le (by norm_num)
  have hr₀_cl : r₀ ∈ closure Ω := frontier_subset_closure hr₀
  have hcbW : closedBall r₀ D.nbhdRadius ⊆ D.nbhd := D.closedBall_subset_nbhd r₀ hr₀_cl
  have hgrad_lip_r₀ : ∀ x ∈ closedBall r₀ D.nbhdRadius,
      ‖∇ D.rho x - ∇ D.rho r₀‖ ≤ D.derivBound * ‖x - r₀‖ := fun x hx ↦
    (D.nbhd_bounds r₀ hr₀_cl x hx).2.2.2
  have hgr₀_min : D.gradMin ≤ ‖∇ D.rho r₀‖ := (D.norm_grad_bounds_on_frontier r₀ hr₀).1
  have hgr₀_pos : 0 < ‖∇ D.rho r₀‖ := lt_of_lt_of_le hg_min hgr₀_min
  let ν := D.unitNormal m₀
  let νr := D.unitNormal r₀
  have hνr_norm : ‖νr‖ = 1 := by
    simp only [νr, UniformDefiningFunction.unitNormal, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hgr₀_pos.le)]
    exact inv_mul_cancel₀ hgr₀_pos.ne'
  have hνr2 : ⟪νr, νr⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hνr_norm]; ring
  have he2 : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm]; ring
  have hM_le_sqrt : M ≤ t_gl ^ 2 := by
    have hd3 : d ^ 3 ≤ 1 := by nlinarith only [hd_pos, hd_le1, sq_nonneg d]
    calc M ≤ t_gl ^ 2 * d ^ 3 := hM_le
      _ ≤ t_gl ^ 2 * 1 := mul_le_mul_of_nonneg_left hd3 (sq_nonneg _)
      _ = t_gl ^ 2 := mul_one _
  have hGr_e_bd : |σ * J.lin e| ≤ M + (C_sc ^ 2 / 4) * (d * σ ^ 2) := by
    let e_tan := e - ⟪e, νr⟫_ℝ • νr
    have he_tan_perp : ⟪e_tan, νr⟫_ℝ = 0 := by
      simp only [e_tan, inner_sub_left, real_inner_smul_left, hνr2, mul_one, sub_self]
    have heνr_abs : |⟪e, νr⟫_ℝ| ≤ (D.derivBound / D.gradMin) * d := by
      have h1 : ⟪e, νr⟫_ℝ = ⟪∇ D.rho r₀ - ∇ D.rho m₀, e⟫_ℝ / ‖∇ D.rho r₀‖ := by
        simp only [νr, UniformDefiningFunction.unitNormal, real_inner_smul_right, inner_sub_left,
          hgrad_e0, sub_zero, real_inner_comm e (∇ D.rho r₀), inv_mul_eq_div]
      rw [h1, abs_div, abs_of_pos hgr₀_pos]
      have hnum : |⟪∇ D.rho r₀ - ∇ D.rho m₀, e⟫_ℝ| ≤ D.derivBound * d := by
        calc |⟪∇ D.rho r₀ - ∇ D.rho m₀, e⟫_ℝ| ≤ ‖∇ D.rho r₀ - ∇ D.rho m₀‖ * ‖e‖ :=
              abs_real_inner_le_norm _ _
          _ = ‖∇ D.rho r₀ - ∇ D.rho m₀‖ := by rw [he_norm, mul_one]
          _ ≤ D.derivBound * d := hgrad_r₀m₀
      calc |⟪∇ D.rho r₀ - ∇ D.rho m₀, e⟫_ℝ| / ‖∇ D.rho r₀‖ ≤ (D.derivBound * d) / D.gradMin :=
            div_le_div₀ (by positivity) hnum hg_min hgr₀_min
        _ = (D.derivBound / D.gradMin) * d := by ring
    have he_tan_diff : ‖e - e_tan‖ ≤ (D.derivBound / D.gradMin) * d := by
      have heq : e - e_tan = ⟪e, νr⟫_ℝ • νr := by simp only [e_tan]; abel
      rw [heq, norm_smul, Real.norm_eq_abs, hνr_norm, mul_one]; exact heνr_abs
    have he_tan_le1 : ‖e_tan‖ ≤ 1 := by
      have hsq : ‖e_tan‖ ^ 2 = 1 - ⟪e, νr⟫_ℝ ^ 2 := by
        change ‖e - ⟪e, νr⟫_ℝ • νr‖ ^ 2 = _
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          hνr2, he2, real_inner_comm νr e]
        ring
      have hle : ‖e_tan‖ ^ 2 ≤ 1 := by linarith only [hsq, sq_nonneg ⟪e, νr⟫_ℝ]
      nlinarith only [hle, norm_nonneg e_tan]
    have he_tan_ge : 1 / 2 ≤ ‖e_tan‖ := by
      have htri : ‖e‖ - ‖e_tan‖ ≤ ‖e - e_tan‖ := by
        linarith only [(abs_le.mp (abs_norm_sub_norm_le e e_tan)).2]
      have hd_half : (D.derivBound / D.gradMin) * d ≤ 1 / 2 := by
        have h := mul_le_mul_of_nonneg_left hd_g
          (by positivity : (0 : ℝ) ≤ D.derivBound / D.gradMin)
        have heq : (D.derivBound / D.gradMin) * (D.gradMin / (2 * D.derivBound)) = 1 / 2 := by
          field_simp [hg_min.ne', hM_ρ_pos.ne']
        linarith only [h, heq]
      linarith only [htri, he_norm, he_tan_diff, hd_half]
    have he_tan_pos : 0 < ‖e_tan‖ := lt_of_lt_of_le (by norm_num) he_tan_ge
    let e_hat := ‖e_tan‖⁻¹ • e_tan
    have he_hat_norm : ‖e_hat‖ = 1 := by
      simp only [e_hat, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he_tan_pos.le)]
      exact inv_mul_cancel₀ he_tan_pos.ne'
    have he_hat_perp : ⟪e_hat, νr⟫_ℝ = 0 := by
      simp only [e_hat, real_inner_smul_left, he_tan_perp, mul_zero]
    have he_hat_diff : ‖e_hat - e‖ ≤ 2 * (D.derivBound / D.gradMin) * d := by
      have h1 : ‖e_hat - e_tan‖ = 1 - ‖e_tan‖ := by
        have hsp : e_hat - e_tan = (‖e_tan‖⁻¹ - 1) • e_tan := by
          simp only [e_hat, sub_smul, one_smul]
        rw [hsp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
          rw [sub_nonneg]; exact one_le_inv₀ he_tan_pos |>.mpr he_tan_le1), sub_mul,
          inv_mul_cancel₀ he_tan_pos.ne', one_mul]
      have h2 : 1 - ‖e_tan‖ ≤ ‖e - e_tan‖ := by
        linarith only [(abs_le.mp (abs_norm_sub_norm_le e e_tan)).2, he_norm]
      calc ‖e_hat - e‖ ≤ ‖e_hat - e_tan‖ + ‖e_tan - e‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = (1 - ‖e_tan‖) + ‖e - e_tan‖ := by rw [h1, norm_sub_rev e_tan e]
        _ ≤ ‖e - e_tan‖ + ‖e - e_tan‖ := add_le_add h2 le_rfl
        _ ≤ 2 * (D.derivBound / D.gradMin) * d := by linarith only [he_tan_diff]
    have hHr_hat : |J.hess e_hat e_hat| ≤ K_Hee * d := by
      have hsp : J.hess e_hat e_hat - J.hess e e =
          J.hess (e_hat - e) e_hat + J.hess e (e_hat - e) := by
        simp only [map_sub, sub_apply]; ring
      have h1 : |J.hess (e_hat - e) e_hat| ≤
          J.hessBound * (2 * (D.derivBound / D.gradMin) * d) := by
        calc |J.hess (e_hat - e) e_hat| = ‖J.hess (e_hat - e) e_hat‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖J.hess (e_hat - e)‖ * ‖e_hat‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖J.hess‖ * ‖e_hat - e‖) * ‖e_hat‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖J.hess‖ * ‖e_hat - e‖ := by rw [he_hat_norm, mul_one]
          _ ≤ J.hessBound * (2 * (D.derivBound / D.gradMin) * d) :=
              mul_le_mul J.norm_hess_le he_hat_diff (norm_nonneg _) hM_H0
      have h2 : |J.hess e (e_hat - e)| ≤ J.hessBound * (2 * (D.derivBound / D.gradMin) * d) := by
        calc |J.hess e (e_hat - e)| = ‖J.hess e (e_hat - e)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖J.hess e‖ * ‖e_hat - e‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖J.hess‖ * ‖e‖) * ‖e_hat - e‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖J.hess‖ * ‖e_hat - e‖ := by rw [he_norm, mul_one]
          _ ≤ J.hessBound * (2 * (D.derivBound / D.gradMin) * d) :=
              mul_le_mul J.norm_hess_le he_hat_diff (norm_nonneg _) hM_H0
      have ht1 : |J.hess e_hat e_hat| ≤ |J.hess e e| + |J.hess e_hat e_hat - J.hess e e| := by
        simpa [add_sub_cancel] using abs_add_le (J.hess e e) (J.hess e_hat e_hat - J.hess e e)
      have ht2 : |J.hess e_hat e_hat - J.hess e e| ≤
          |J.hess (e_hat - e) e_hat| + |J.hess e (e_hat - e)| := by
        rw [hsp]; exact abs_add_le _ _
      have hKeq : (κ_ee + C_Hr) * d + J.hessBound * (2 * (D.derivBound / D.gradMin) * d) +
          J.hessBound * (2 * (D.derivBound / D.gradMin) * d) = K_Hee * d := by
        simp only [K_Hee]; ring
      linarith only [ht1, ht2, hJ_ee, h1, h2, hKeq]
    have hgl := glaeser_scaled_bound hΩo D.isOpen_nbhd hρ2 D.mem_iff_rho_neg
      D.rho_eq_zero_on_frontier hr₀ hr_W D.one_le_derivBound hg_min
      hcbW hgrad_lip_r₀ hgr₀_min hJ_nn hM_nn hJ_r₀ hM_H0 hC₃_r
      J.norm_hess_le J.hess_symm hJ_norm J.taylor_rem_le he_hat_norm he_hat_perp hd_pos hd_le1
      hHr_hat hM_le
    have hGe_eq : J.lin e = ‖e_tan‖ * J.lin e_hat := by
      have h1 : e = ‖e_tan‖ • e_hat + ⟪e, νr⟫_ℝ • νr := by
        simp only [e_hat, smul_smul, mul_inv_cancel₀ he_tan_pos.ne', one_smul, e_tan]; abel
      have h2 : J.lin (⟪e, νr⟫_ℝ • νr) = 0 := by rw [map_smul, hJ_norm, smul_zero]
      conv_lhs => rw [h1]
      rw [map_add, map_smul, h2, add_zero, smul_eq_mul]
    have hGe_bd : |J.lin e| ≤ C_sc * Real.sqrt (M * d) := by
      rw [hGe_eq, abs_mul, abs_of_pos he_tan_pos]
      calc ‖e_tan‖ * |J.lin e_hat| ≤ 1 * (C_sc * Real.sqrt (M * d)) :=
            mul_le_mul he_tan_le1 hgl (abs_nonneg _) zero_le_one
        _ = C_sc * Real.sqrt (M * d) := one_mul _
    rw [abs_mul]
    have h1 : |σ| * |J.lin e| ≤ C_sc * Real.sqrt M * (Real.sqrt d * |σ|) := by
      rw [Real.sqrt_mul hM_nn] at hGe_bd
      calc |σ| * |J.lin e| ≤ |σ| * (C_sc * (Real.sqrt M * Real.sqrt d)) :=
            mul_le_mul_of_nonneg_left hGe_bd (abs_nonneg _)
        _ = C_sc * Real.sqrt M * (Real.sqrt d * |σ|) := by ring
    have ham : C_sc * Real.sqrt M * (Real.sqrt d * |σ|) ≤ M + (C_sc ^ 2 / 4) * (d * σ ^ 2) := by
      have hsq : 0 ≤ (Real.sqrt M - (C_sc / 2) * (Real.sqrt d * |σ|)) ^ 2 := sq_nonneg _
      have hsm : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM_nn
      have hsd : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
      have hds : (Real.sqrt d * |σ|) ^ 2 = d * σ ^ 2 := by rw [mul_pow, hsd, sq_abs]
      nlinarith only [hsq, hsm, hds]
    exact h1.trans ham
  have ht_gl_nn : 0 ≤ t_gl := le_min (by positivity) (by positivity)
  have hC_gl_nn : 0 ≤ C_gl := by positivity
  have hGr_tan_bd : ∀ w : EuclideanSpace ℝ (Fin n), |J.lin w| ≤ C_gl * Real.sqrt M * ‖w‖ := by
    intro w
    let wt := w - ⟪w, νr⟫_ℝ • νr
    have hwt_perp : ⟪wt, νr⟫_ℝ = 0 := by
      simp only [wt, inner_sub_left, real_inner_smul_left, hνr2, mul_one, sub_self]
    have hwt_le : ‖wt‖ ≤ ‖w‖ := by
      have hsq : ‖wt‖ ^ 2 = ‖w‖ ^ 2 - ⟪w, νr⟫_ℝ ^ 2 := by
        change ‖w - ⟪w, νr⟫_ℝ • νr‖ ^ 2 = _
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          hνr2, real_inner_comm νr w]
        rw [real_inner_self_eq_norm_sq]; ring
      have hle : ‖wt‖ ^ 2 ≤ ‖w‖ ^ 2 := by linarith only [hsq, sq_nonneg ⟪w, νr⟫_ℝ]
      nlinarith only [hle, norm_nonneg wt, norm_nonneg w]
    have hGw : J.lin w = J.lin wt := by
      have hdec : w = wt + ⟪w, νr⟫_ℝ • νr := by simp only [wt]; abel
      rw [hdec, map_add, map_smul, hJ_norm, smul_zero, add_zero]
    rw [hGw]
    by_cases h0 : wt = 0
    · rw [h0, map_zero, abs_zero]
      positivity
    · let u := ‖wt‖⁻¹ • wt
      have hpos : 0 < ‖wt‖ := norm_pos_iff.mpr h0
      have hu_norm : ‖u‖ = 1 := by
        simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
        exact inv_mul_cancel₀ hpos.ne'
      have hu_perp : ⟪u, νr⟫_ℝ = 0 := by
        simp only [u, real_inner_smul_left, hwt_perp, mul_zero]
      have hgl := glaeser_sqrt_bound hΩo D.isOpen_nbhd hρ2 D.mem_iff_rho_neg
        D.rho_eq_zero_on_frontier hr₀ hr_W D.one_le_derivBound hg_min hcbW hgrad_lip_r₀
        hgr₀_min hJ_nn hM_nn hJ_r₀ hM_H0 hC₃_r J.norm_hess_le J.hess_symm hJ_norm
        J.taylor_rem_le hu_norm hu_perp hM_le_sqrt
      have hwt_eq : wt = ‖wt‖ • u := by
        simp only [u, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      rw [hwt_eq, map_smul, smul_eq_mul, abs_mul, abs_of_pos hpos, mul_comm]
      calc |J.lin u| * ‖wt‖ ≤ (C_gl * Real.sqrt M) * ‖w‖ :=
            mul_le_mul hgl hwt_le hpos.le (by positivity)
        _ = C_gl * Real.sqrt M * ‖w‖ := by ring
  have hGr_ν_bd : |x₁ * J.lin ν| ≤ M + (C_gl * D.derivBound / D.gradMin) ^ 2 * (x₁ ^ 2 / d) := by
    have hGν : J.lin ν = J.lin (ν - νr) := by rw [map_sub, hJ_norm, sub_zero]
    have h1 : |J.lin ν| ≤ C_gl * Real.sqrt M * ((2 * D.derivBound / D.gradMin) * d) := by
      rw [hGν]
      have h := hGr_tan_bd (ν - νr)
      rw [norm_sub_rev] at h
      exact h.trans (mul_le_mul_of_nonneg_left hνr_diff (mul_nonneg hC_gl_nn (Real.sqrt_nonneg M)))
    rw [abs_mul]
    have h2 : |x₁| * |J.lin ν| ≤
        2 * (C_gl * D.derivBound / D.gradMin) * Real.sqrt M * (d * |x₁|) := by
      calc |x₁| * |J.lin ν| ≤
            |x₁| * (C_gl * Real.sqrt M * ((2 * D.derivBound / D.gradMin) * d)) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = 2 * (C_gl * D.derivBound / D.gradMin) * Real.sqrt M * (d * |x₁|) := by ring
    have ham : 2 * (C_gl * D.derivBound / D.gradMin) * Real.sqrt M * (d * |x₁|) ≤
        M + (C_gl * D.derivBound / D.gradMin) ^ 2 * (d ^ 2 * x₁ ^ 2) := by
      have hsq : 0 ≤ (Real.sqrt M - (C_gl * D.derivBound / D.gradMin) * (d * |x₁|)) ^ 2 :=
        sq_nonneg _
      have hsm : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM_nn
      have hdx : (d * |x₁|) ^ 2 = d ^ 2 * x₁ ^ 2 := by rw [mul_pow, sq_abs]
      nlinarith only [hsq, hsm, hdx]
    have hd2 : d ^ 2 * x₁ ^ 2 ≤ x₁ ^ 2 / d := by
      have hd3 : d ^ 3 ≤ 1 := by nlinarith only [hd_pos, hd_le1, sq_nonneg d]
      have h := mul_le_mul_of_nonneg_right hd3 (sq_nonneg x₁)
      rw [le_div_iff₀ hd_pos]
      linarith only [h, show d ^ 2 * x₁ ^ 2 * d = d ^ 3 * x₁ ^ 2 by ring]
    exact h2.trans (ham.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd2 (sq_nonneg _))))
  have hGr_v'_bd : |J.lin v'| ≤ M + (C_gl ^ 2 / 4) * ‖v'‖ ^ 2 := by
    have h1 := hGr_tan_bd v'
    have hsq : 0 ≤ (Real.sqrt M - (C_gl / 2) * ‖v'‖) ^ 2 := sq_nonneg _
    have hsm : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM_nn
    nlinarith only [h1, hsq, hsm]
  exact ⟨hGr_e_bd, hGr_ν_bd, hGr_v'_bd⟩

/-- Assembles the second-order Taylor remainder, Glaeser gradient estimates, quadratic terms,
and `d * σ ^ 2` bound into the near-endpoint domination inequality. -/
private lemma chord_endpoint_assemble {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (D : UniformDefiningFunction Ω)
    (B : BoundaryComparison Ω)
    {r₀ z ν e v' : EuclideanSpace ℝ (Fin n)} {x₁ σ d M κ_ee C_Hr K_Hev C_gl C_sc C_p1 C_p2 : ℝ}
    (J : SecondOrderTaylorJet (closure Ω) r₀)
    (hκ_ee : 0 ≤ κ_ee) (hC_Hr : 0 ≤ C_Hr) (hK_Hev : 0 ≤ K_Hev)
    (hd_mem : d ∈ Ioc 0 1) (hz_cl : z ∈ closure Ω)
    (hν_norm : ‖ν‖ = 1) (he_norm : ‖e‖ = 1)
    (hzr_eq : z - r₀ = x₁ • ν + σ • e + v')
    (hzr_sq : ‖z - r₀‖ ^ 2 = x₁ ^ 2 + σ ^ 2 + ‖v'‖ ^ 2)
    (hzr_le_d : ‖z - r₀‖ ≤ d)
    (hJ_fr : J.fn z = B.val z) (hJ_r₀ : J.fn r₀ ≤ M)
    (hJ_ee : |J.hess e e| ≤ (κ_ee + C_Hr) * d)
    (hJ_ev : |J.hess e v'| ≤ K_Hev * Real.sqrt d * ‖v'‖)
    (hGr_e_bd : |σ * J.lin e| ≤ M + (C_sc ^ 2 / 4) * (d * σ ^ 2))
    (hGr_ν_bd : |x₁ * J.lin ν| ≤ M + (C_gl * D.derivBound / D.gradMin) ^ 2 * (x₁ ^ 2 / d))
    (hGr_v'_bd : |J.lin v'| ≤ M + (C_gl ^ 2 / 4) * ‖v'‖ ^ 2)
    (hdσ2 : d * σ ^ 2 ≤ (2 * C_p1 ^ 2 / d) * x₁ ^ 2 + (2 * C_p2 ^ 2) * ‖v'‖ ^ 2) :
    let C_σ := C_sc ^ 2 / 4 + (κ_ee + C_Hr) / 2 + J.hessBound / 2 + K_Hev / 2 + J.remBound
    let A_near := C_gl ^ 2 / 4 + J.hessBound + K_Hev / 2 + J.remBound + 2 * C_σ * C_p2 ^ 2
    let C₁_near := (C_gl * D.derivBound / D.gradMin) ^ 2 + (3 / 2) * J.hessBound +
      J.remBound + 2 * C_σ * C_p1 ^ 2
    B.val z ≤ 4 * M + A_near * ‖v'‖ ^ 2 + (C₁_near / d) * x₁ ^ 2 := by
  intro C_σ A_near C₁_near
  have hd_pos : 0 < d := hd_mem.1
  have hd_le1 : d ≤ 1 := hd_mem.2
  have hM_H0 : 0 ≤ J.hessBound := J.hessBound_nonneg
  have hC₃_r : 0 ≤ J.remBound := J.remBound_nonneg
  have hG_sum : J.lin (z - r₀) = x₁ * J.lin ν + σ * J.lin e + J.lin v' := by
    conv_lhs => rw [hzr_eq]
    simp only [map_add, map_smul, smul_eq_mul]
  have hH_sum : (1 / 2) * J.hess (z - r₀) (z - r₀) =
      (1 / 2) * x₁ ^ 2 * J.hess ν ν + (1 / 2) * σ ^ 2 * J.hess e e +
      (1 / 2) * J.hess v' v' + x₁ * σ * J.hess ν e + x₁ * J.hess ν v' +
      σ * J.hess e v' := by
    conv_lhs => rw [hzr_eq]
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul]
    have hs1 : J.hess e ν = J.hess ν e := J.hess_symm e ν
    have hs2 : J.hess v' ν = J.hess ν v' := J.hess_symm v' ν
    have hs3 : J.hess v' e = J.hess e v' := J.hess_symm v' e
    rw [hs1, hs2, hs3]; ring
  have hx1_inv : x₁ ^ 2 ≤ x₁ ^ 2 / d := by
    rw [le_div_iff₀ hd_pos]
    have := mul_le_mul_of_nonneg_left hd_le1 (sq_nonneg x₁)
    linarith only [this]
  have hq1 : |(1 / 2) * x₁ ^ 2 * J.hess ν ν| ≤ (J.hessBound / 2) * (x₁ ^ 2 / d) := by
    have h : |J.hess ν ν| ≤ J.hessBound := by
      calc |J.hess ν ν| = ‖J.hess ν ν‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖J.hess ν‖ * ‖ν‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖J.hess‖ * ‖ν‖) * ‖ν‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖J.hess‖ := by rw [hν_norm, mul_one, mul_one]
        _ ≤ J.hessBound := J.norm_hess_le
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * x₁ ^ 2)]
    calc (1 / 2) * x₁ ^ 2 * |J.hess ν ν| ≤ (1 / 2) * x₁ ^ 2 * J.hessBound :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ (J.hessBound / 2) * (x₁ ^ 2 / d) := by nlinarith only [hx1_inv, hM_H0]
  have hq2 : |(1 / 2) * σ ^ 2 * J.hess e e| ≤ ((κ_ee + C_Hr) / 2) * (d * σ ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * σ ^ 2)]
    calc (1 / 2) * σ ^ 2 * |J.hess e e| ≤ (1 / 2) * σ ^ 2 * ((κ_ee + C_Hr) * d) :=
          mul_le_mul_of_nonneg_left hJ_ee (by positivity)
      _ = ((κ_ee + C_Hr) / 2) * (d * σ ^ 2) := by ring
  have hq3 : |(1 / 2) * J.hess v' v'| ≤ (J.hessBound / 2) * ‖v'‖ ^ 2 := by
    have h : |J.hess v' v'| ≤ J.hessBound * ‖v'‖ ^ 2 := by
      calc |J.hess v' v'| = ‖J.hess v' v'‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖J.hess v'‖ * ‖v'‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖J.hess‖ * ‖v'‖) * ‖v'‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (J.hessBound * ‖v'‖) * ‖v'‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right J.norm_hess_le (norm_nonneg _)) (norm_nonneg _)
        _ = J.hessBound * ‖v'‖ ^ 2 := by ring
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith only [h]
  have hq4 : |x₁ * σ * J.hess ν e| ≤
      (J.hessBound / 2) * (x₁ ^ 2 / d) + (J.hessBound / 2) * (d * σ ^ 2) := by
    have h : |J.hess ν e| ≤ J.hessBound := by
      calc |J.hess ν e| = ‖J.hess ν e‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖J.hess ν‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖J.hess‖ * ‖ν‖) * ‖e‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖J.hess‖ := by rw [hν_norm, he_norm, mul_one, mul_one]
        _ ≤ J.hessBound := J.norm_hess_le
    have ham : |x₁| * |σ| ≤ (1 / 2) * (x₁ ^ 2 / d) + (1 / 2) * (d * σ ^ 2) := by
      have hsq : 0 ≤ (|x₁| - d * |σ|) ^ 2 := sq_nonneg _
      have h1 : 2 * d * (|x₁| * |σ|) ≤ x₁ ^ 2 + d ^ 2 * σ ^ 2 := by
        nlinarith only [hsq, sq_abs x₁, sq_abs σ]
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * d)
      have hl : 2 * d * (|x₁| * |σ|) / (2 * d) = |x₁| * |σ| := by field_simp [hd_pos.ne']
      have hr : (x₁ ^ 2 + d ^ 2 * σ ^ 2) / (2 * d) =
          (1 / 2) * (x₁ ^ 2 / d) + (1 / 2) * (d * σ ^ 2) := by field_simp [hd_pos.ne']
      linarith only [h2, hl, hr]
    rw [abs_mul, abs_mul]
    calc |x₁| * |σ| * |J.hess ν e| ≤ (|x₁| * |σ|) * J.hessBound :=
          mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ ((1 / 2) * (x₁ ^ 2 / d) + (1 / 2) * (d * σ ^ 2)) * J.hessBound :=
          mul_le_mul_of_nonneg_right ham hM_H0
      _ = (J.hessBound / 2) * (x₁ ^ 2 / d) + (J.hessBound / 2) * (d * σ ^ 2) := by ring
  have hq5 : |x₁ * J.hess ν v'| ≤
      (J.hessBound / 2) * (x₁ ^ 2 / d) + (J.hessBound / 2) * ‖v'‖ ^ 2 := by
    have h : |J.hess ν v'| ≤ J.hessBound * ‖v'‖ := by
      calc |J.hess ν v'| = ‖J.hess ν v'‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖J.hess ν‖ * ‖v'‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖J.hess‖ * ‖ν‖) * ‖v'‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖J.hess‖ * ‖v'‖ := by rw [hν_norm, mul_one]
        _ ≤ J.hessBound * ‖v'‖ := mul_le_mul_of_nonneg_right J.norm_hess_le (norm_nonneg _)
    rw [abs_mul]
    have h1 : |x₁| * |J.hess ν v'| ≤ J.hessBound * (|x₁| * ‖v'‖) := by
      calc |x₁| * |J.hess ν v'| ≤ |x₁| * (J.hessBound * ‖v'‖) :=
            mul_le_mul_of_nonneg_left h (abs_nonneg _)
        _ = J.hessBound * (|x₁| * ‖v'‖) := by ring
    have h2 : |x₁| * ‖v'‖ ≤ (1 / 2) * x₁ ^ 2 + (1 / 2) * ‖v'‖ ^ 2 := by
      nlinarith only [sq_nonneg (|x₁| - ‖v'‖), sq_abs x₁]
    have h3 := mul_le_mul_of_nonneg_left h2 hM_H0
    have h4 : (J.hessBound / 2) * x₁ ^ 2 ≤ (J.hessBound / 2) * (x₁ ^ 2 / d) :=
      mul_le_mul_of_nonneg_left hx1_inv (by positivity)
    linarith only [h1, h3, h4]
  have hq6 : |σ * J.hess e v'| ≤ (K_Hev / 2) * (d * σ ^ 2) + (K_Hev / 2) * ‖v'‖ ^ 2 := by
    rw [abs_mul]
    have h1 : |σ| * |J.hess e v'| ≤ K_Hev * ((Real.sqrt d * |σ|) * ‖v'‖) := by
      calc |σ| * |J.hess e v'| ≤ |σ| * (K_Hev * Real.sqrt d * ‖v'‖) :=
            mul_le_mul_of_nonneg_left hJ_ev (abs_nonneg _)
        _ = K_Hev * ((Real.sqrt d * |σ|) * ‖v'‖) := by ring
    have h2 : (Real.sqrt d * |σ|) * ‖v'‖ ≤ (1 / 2) * (d * σ ^ 2) + (1 / 2) * ‖v'‖ ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt d * |σ| - ‖v'‖) ^ 2 := sq_nonneg _
      have hds : (Real.sqrt d * |σ|) ^ 2 = d * σ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hd_pos.le, sq_abs]
      nlinarith only [hsq, hds]
    have h3 := mul_le_mul_of_nonneg_left h2 hK_Hev
    linarith only [h1, h3]
  have hcub : J.remBound * ‖z - r₀‖ ^ 3 ≤
      J.remBound * (x₁ ^ 2 / d) + J.remBound * (d * σ ^ 2) + J.remBound * ‖v'‖ ^ 2 := by
    have h1 : ‖z - r₀‖ ^ 3 ≤ d * (x₁ ^ 2 + σ ^ 2 + ‖v'‖ ^ 2) := by
      rw [show ‖z - r₀‖ ^ 3 = ‖z - r₀‖ * ‖z - r₀‖ ^ 2 by ring, hzr_sq]
      exact mul_le_mul_of_nonneg_right hzr_le_d (by positivity)
    have hdx : d * x₁ ^ 2 ≤ x₁ ^ 2 / d := by
      calc d * x₁ ^ 2 ≤ 1 * x₁ ^ 2 := mul_le_mul_of_nonneg_right hd_le1 (sq_nonneg _)
        _ = x₁ ^ 2 := one_mul _
        _ ≤ x₁ ^ 2 / d := hx1_inv
    have hdv : d * ‖v'‖ ^ 2 ≤ ‖v'‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hd_le1 (sq_nonneg ‖v'‖); linarith only [this]
    have h2 : d * (x₁ ^ 2 + σ ^ 2 + ‖v'‖ ^ 2) ≤ x₁ ^ 2 / d + d * σ ^ 2 + ‖v'‖ ^ 2 := by
      linarith only [hdx, hdv]
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hC₃_r
    linarith only [h3]
  rw [← hJ_fr]
  have ht := (abs_le.mp (J.taylor_rem_le z hz_cl)).2
  have hCσ_nn : 0 ≤ C_σ := by positivity
  have hσ_sub := mul_le_mul_of_nonneg_left hdσ2 hCσ_nn
  have hcomb : (C_gl ^ 2 / 4) * ‖v'‖ ^ 2 + (J.hessBound / 2) * ‖v'‖ ^ 2 +
      (J.hessBound / 2) * ‖v'‖ ^ 2 + (K_Hev / 2) * ‖v'‖ ^ 2 + J.remBound * ‖v'‖ ^ 2 +
      (C_gl * D.derivBound / D.gradMin) ^ 2 * (x₁ ^ 2 / d) +
      (J.hessBound / 2) * (x₁ ^ 2 / d) + (J.hessBound / 2) * (x₁ ^ 2 / d) +
      (J.hessBound / 2) * (x₁ ^ 2 / d) + J.remBound * (x₁ ^ 2 / d) +
      C_σ * ((2 * C_p1 ^ 2 / d) * x₁ ^ 2 + (2 * C_p2 ^ 2) * ‖v'‖ ^ 2) =
      A_near * ‖v'‖ ^ 2 + (C₁_near / d) * x₁ ^ 2 := by
    simp only [A_near, C₁_near]; field_simp [hd_pos.ne']; ring
  have hCσ_eq : (C_sc ^ 2 / 4) * (d * σ ^ 2) + ((κ_ee + C_Hr) / 2) * (d * σ ^ 2) +
      (J.hessBound / 2) * (d * σ ^ 2) + (K_Hev / 2) * (d * σ ^ 2) +
      J.remBound * (d * σ ^ 2) =
      C_σ * (d * σ ^ 2) := by simp only [C_σ]; ring
  linarith only [ht, hJ_r₀, hG_sum, hH_sum, (abs_le.mp hGr_e_bd).2, (abs_le.mp hGr_ν_bd).2,
    (abs_le.mp hGr_v'_bd).2, (abs_le.mp hq1).2, (abs_le.mp hq2).2, (abs_le.mp hq3).2,
    (abs_le.mp hq4).2, (abs_le.mp hq5).2, (abs_le.mp hq6).2, hcub, hCσ_eq, hσ_sub, hcomb]

/-- Near-endpoint domination for small chord scale `d`: near `r₀ ∈ frontier Ω`
(`‖z - r₀‖ ≤ D.nearEndpointRadius γ * d`), combining boundary coordinate comparison, scaled
Glaeser along the tangential chord direction `e`, square-root Glaeser along `ν` and `v'`, and
normal-eliminated Hessian comparison to `m₀` yields
`B.val z ≤ 4 * M + A_near * ‖v'‖ ^ 2 + (C₁_near / d) * x₁ ^ 2` where
`A_near = nearEndpointTangentCoeff D B.derivBound γ κ_ee κ_ew` and
`C₁_near = nearEndpointNormalCoeff D B.derivBound γ κ_ee κ_ew`. -/
public theorem chord_small_near_endpoint {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    (D : UniformDefiningFunction Ω) (B : BoundaryComparison Ω)
    {m₀ r₀ e : EuclideanSpace ℝ (Fin n)} {s₀ d γ M κ_ee κ_ew : ℝ}
    (hm₀ : m₀ ∈ Ω) (hr₀ : r₀ ∈ frontier Ω)
    (hd_mem : d ∈ Ioc 0 D.admissibleScaleCap)
    (he_norm : ‖e‖ = 1) (hr₀_diff : r₀ - m₀ = s₀ • e) (hs₀_abs : |s₀| ≤ d)
    (hgrad_e0 : ⟪∇ D.rho m₀, e⟫_ℝ = 0) (hgm₀_lo : D.gradMin / 2 ≤ ‖∇ D.rho m₀‖)
    (hγ : 0 < γ) (hgr₀_e : γ * d ≤ |⟪∇ D.rho r₀, e⟫_ℝ|)
    (hM_mem : M ∈ Icc 0 (D.glaeserScale ^ 2 * d ^ 3))
    (hval_r₀ : B.val r₀ ≤ M)
    (hκ_ee : 0 ≤ κ_ee) (hκ_ew : 0 ≤ κ_ew)
    (hH0_ee : |normalEliminatedHessian D.rho B.boundaryFun m₀ e e| ≤ κ_ee * d)
    (hH0_ew : ∀ w, ⟪w, D.unitNormal m₀⟫_ℝ = 0 → ⟪w, e⟫_ℝ = 0 →
      |normalEliminatedHessian D.rho B.boundaryFun m₀ e w| ≤ κ_ew * Real.sqrt d * ‖w‖)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω)
    (hz_near : ‖z - r₀‖ ≤ D.nearEndpointRadius γ * d) :
    let ν := D.unitNormal m₀
    let x₁ := ⟪ν, z - m₀⟫_ℝ
    let s := ⟪e, z - m₀⟫_ℝ
    let v' := (z - m₀) - x₁ • ν - s • e
    B.val z ≤ 4 * M +
      nearEndpointTangentCoeff D B.derivBound γ κ_ee κ_ew * ‖v'‖ ^ 2 +
      (nearEndpointNormalCoeff D B.derivBound γ κ_ee κ_ew / d) * x₁ ^ 2 := by
  intro ν x₁ s v'
  have hd_pos : 0 < d := hd_mem.1
  have hd_le1 : d ≤ 1 := hd_mem.2.trans (min_le_left _ _)
  have hd_rW : d ≤ D.nbhdRadius / 2 :=
    hd_mem.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd_g : d ≤ D.gradMin / (2 * D.derivBound) :=
    hd_mem.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hd_sigma : d ∈ Ioc 0 (min 1 (D.nbhdRadius / 2)) :=
    ⟨hd_pos, le_min hd_le1 hd_rW⟩
  have hd_grad : d ∈ Ioc 0 (min 1 (D.gradMin / (2 * D.derivBound))) :=
    ⟨hd_pos, le_min hd_le1 hd_g⟩
  have hg_min : 0 < D.gradMin := D.gradMin_pos
  have hr_W : 0 < D.nbhdRadius := D.nbhdRadius_pos
  have hM_ρ_pos : 0 < D.derivBound := lt_of_lt_of_le zero_lt_one D.one_le_derivBound
  have hM_all_pos : 0 < B.derivBound := lt_of_lt_of_le zero_lt_one B.one_le_derivBound
  have hm₀_cl : m₀ ∈ closure Ω := subset_closure hm₀
  have hz_cl : z ∈ closure Ω := frontier_subset_closure hz
  have hgm₀_pos : 0 < ‖∇ D.rho m₀‖ := lt_of_lt_of_le (by positivity) hgm₀_lo
  have hν_norm : ‖ν‖ = 1 := by
    simp only [ν, UniformDefiningFunction.unitNormal, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hgm₀_pos.le)]
    exact inv_mul_cancel₀ hgm₀_pos.ne'
  have hν2 : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν_norm]; ring
  have he2 : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm]; ring
  have hνe : ⟪ν, e⟫_ℝ = 0 := by
    simp only [ν, UniformDefiningFunction.unitNormal, real_inner_smul_left, hgrad_e0, mul_zero]
  have heν : ⟪e, ν⟫_ℝ = 0 := by rw [real_inner_comm, hνe]
  let σ : ℝ := s - s₀
  have hzr_eq : z - r₀ = x₁ • ν + σ • e + v' := by
    have h1 : z - r₀ = (z - m₀) - (r₀ - m₀) := by abel
    rw [h1, hr₀_diff]; simp only [v', σ, sub_smul]; abel
  have hv'_ν : ⟪v', ν⟫_ℝ = 0 := by
    simp only [v', x₁, s, inner_sub_left, real_inner_smul_left, hν2, heν, mul_one, mul_zero,
      real_inner_comm (z - m₀) ν, sub_self]
  have hv'_e : ⟪v', e⟫_ℝ = 0 := by
    simp only [v', x₁, s, inner_sub_left, real_inner_smul_left, hνe, he2, mul_one, mul_zero,
      sub_zero, real_inner_comm (z - m₀) e, sub_self]
  have hzr_sq : ‖z - r₀‖ ^ 2 = x₁ ^ 2 + σ ^ 2 + ‖v'‖ ^ 2 := by
    rw [hzr_eq, ← real_inner_self_eq_norm_sq]
    have hνv : ⟪ν, v'⟫_ℝ = 0 := by rw [real_inner_comm, hv'_ν]
    have hev : ⟪e, v'⟫_ℝ = 0 := by rw [real_inner_comm, hv'_e]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hν2, he2, hνe, heν, hv'_ν, hv'_e, hνv, hev]
    rw [real_inner_self_eq_norm_sq]; ring
  have hr₀m₀_le : ‖r₀ - m₀‖ ≤ d := by
    rw [hr₀_diff, norm_smul, he_norm, mul_one, Real.norm_eq_abs]; exact hs₀_abs
  have hr₀_cb : r₀ ∈ closedBall m₀ D.nbhdRadius := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith only [hr₀m₀_le, hd_rW, hr_W]
  have hgrad_r₀m₀ : ‖∇ D.rho r₀ - ∇ D.rho m₀‖ ≤ D.derivBound * d :=
    (D.nbhd_bounds m₀ hm₀_cl r₀ hr₀_cb).2.2.2.trans
      (mul_le_mul_of_nonneg_left hr₀m₀_le hM_ρ_pos.le)
  have hzr_le_d : ‖z - r₀‖ ≤ d := by
    have hle : D.nearEndpointRadius γ ≤ 1 / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    exact hz_near.trans (by nlinarith only [hle, hd_pos])
  have hdσ2 : d * σ ^ 2 ≤
      (2 * (2 * (D.gradMax + D.derivBound) / γ) ^ 2 / d) * x₁ ^ 2 +
      (2 * (4 * D.derivBound / γ) ^ 2) * ‖v'‖ ^ 2 :=
    chord_endpoint_sigma_bound D hr₀ hz hd_sigma he_norm hgm₀_pos hγ hgr₀_e hgrad_r₀m₀
      hzr_eq hv'_ν hz_near
  obtain ⟨J, hJ_hb, hJ_rb, hJ_fr, hJ_nn, hJ_r₀, hJ_norm, hνr_diff, hJ_ee, hJ_ev⟩ :=
    chord_endpoint_taylor_hess hΩ D B hm₀ hr₀ ⟨hd_pos, hd_le1⟩ he_norm hr₀m₀_le hr₀_cb
      hgm₀_lo hgrad_r₀m₀ hval_r₀ hv'_ν hv'_e hH0_ee hH0_ew
  have hC_Hr_nn : 0 ≤ nearEndpointHessDiffCoeff D B.derivBound := by
    simp only [nearEndpointHessDiffCoeff]; positivity
  have hK_Hev_nn : 0 ≤ κ_ew + nearEndpointHessDiffCoeff D B.derivBound :=
    add_nonneg hκ_ew hC_Hr_nn
  obtain ⟨hGr_e_bd, hGr_ν_bd, hGr_v'_bd⟩ :=
    chord_endpoint_grad_bounds hΩ.isOpen D hr₀ hd_grad he_norm hgrad_e0 hgrad_r₀m₀ hM_mem J
      hJ_nn hJ_r₀ hJ_norm hνr_diff hJ_ee
  have hasm := chord_endpoint_assemble D B J hκ_ee hC_Hr_nn hK_Hev_nn ⟨hd_pos, hd_le1⟩ hz_cl
    hν_norm he_norm hzr_eq hzr_sq hzr_le_d (hJ_fr z hz) hJ_r₀ hJ_ee hJ_ev hGr_e_bd hGr_ν_bd
    hGr_v'_bd hdσ2
  simpa only [nearEndpointTangentCoeff, nearEndpointNormalCoeff, nearEndpointGlaeserCoeff,
    nearEndpointScaledGlaeserCoeff, nearEndpointSigmaWeight, hJ_hb, hJ_rb] using hasm

end NearEndpointDomination

section NonVacuity

private example :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (_hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
      (D : UniformDefiningFunction Ω) (B : BoundaryComparison Ω)
      (m₀ r₀ e z : EuclideanSpace ℝ (Fin 2)) (s₀ d γ M κ_ee κ_ew : ℝ),
      m₀ ∈ Ω ∧ r₀ ∈ frontier Ω ∧ d ∈ Ioc 0 D.admissibleScaleCap ∧
      ‖e‖ = 1 ∧ r₀ - m₀ = s₀ • e ∧ |s₀| ≤ d ∧
      ⟪∇ D.rho m₀, e⟫_ℝ = 0 ∧ D.gradMin / 2 ≤ ‖∇ D.rho m₀‖ ∧
      0 < γ ∧ γ * d ≤ |⟪∇ D.rho r₀, e⟫_ℝ| ∧
      M ∈ Icc 0 (D.glaeserScale ^ 2 * d ^ 3) ∧ B.val r₀ ≤ M ∧
      0 ≤ κ_ee ∧ 0 ≤ κ_ew ∧
      |normalEliminatedHessian D.rho B.boundaryFun m₀ e e| ≤ κ_ee * d ∧
      (∀ w, ⟪w, D.unitNormal m₀⟫_ℝ = 0 → ⟪w, e⟫_ℝ = 0 →
        |normalEliminatedHessian D.rho B.boundaryFun m₀ e w| ≤ κ_ew * Real.sqrt d * ‖w‖) ∧
      z ∈ frontier Ω ∧ ‖z - r₀‖ ≤ D.nearEndpointRadius γ * d := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  have hΩ : IsUniformlyConvexDomainOfClass 3 Ω :=
    PaperLib.PDE.isUniformlyConvexDomainOfClass_ball (by norm_num) 3 0 zero_lt_one
  let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := TauCeti.mongeAmpereBowl 1 0 1
  have hρ_eq : ∀ x, ρ x = (1 / 2 : ℝ) * (‖x‖ ^ 2 - 1) := fun x ↦ by
    simp [ρ, TauCeti.mongeAmpereBowl_apply]
  have hρ_parab : ρ = TauCeti.mongeAmpereParaboloid 1 0 0 (-(1 / 2 : ℝ)) := by
    ext x
    simp only [ρ, TauCeti.mongeAmpereBowl_eq_mongeAmpereParaboloid]
    norm_num
  have hρ_cd : ContDiff ℝ ⊤ ρ := by
    rw [hρ_parab]
    exact TauCeti.contDiff_mongeAmpereParaboloid (E := EuclideanSpace ℝ (Fin 2)) 1 0 0 (-(1 / 2))
  have hgrad_ρ : ∀ x, ∇ ρ x = x := fun x ↦ by
    rw [hρ_parab, TauCeti.gradient_mongeAmpereParaboloid]
    simp
  have hfd1 : fderiv ℝ ρ = fun y ↦ (innerSL ℝ y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
    ext y v
    have hd : DifferentiableAt ℝ ρ y := hρ_cd.differentiable (by simp) y
    rw [hd.hasGradientAt.hasFDerivAt.fderiv, hgrad_ρ y]
    simp [InnerProductSpace.toDual_apply_apply]
  have hfd2 : fderiv ℝ (fderiv ℝ ρ) =
      fun _ ↦ (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
    ext y v w; rw [hfd1]; simp [(innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).fderiv]
  have hfr_eq : frontier Ω = sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    frontier_ball 0 one_ne_zero
  have hcl_eq : closure Ω = closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    closure_ball 0 one_ne_zero
  let D : UniformDefiningFunction Ω :=
    { nbhd := univ, rho := ρ, gradMin := 1, gradMax := 1, nbhdRadius := 1, derivBound := 3
      isOpen_nbhd := isOpen_univ, closure_subset_nbhd := subset_univ _
      contDiffOn_rho := (hρ_cd.of_le le_top).contDiffOn
      gradMin_pos := zero_lt_one, nbhdRadius_pos := zero_lt_one, one_le_derivBound := by norm_num
      mem_iff_rho_neg := fun x _ ↦ by
        simp only [Ω, hρ_eq, mem_ball, dist_zero_right]
        exact ⟨fun h ↦ by nlinarith [norm_nonneg x], fun h ↦ by nlinarith [norm_nonneg x]⟩
      rho_eq_zero_on_frontier := fun z hz ↦ by
        rw [hfr_eq, mem_sphere_zero_iff_norm] at hz; simp [hρ_eq, hz]
      norm_grad_bounds_on_frontier := fun z hz ↦ by
        rw [hfr_eq, mem_sphere_zero_iff_norm] at hz; rw [hgrad_ρ, hz]; exact ⟨le_rfl, le_rfl⟩
      closedBall_subset_nbhd := fun _ _ ↦ subset_univ _
      nbhd_bounds := fun z hz x hx ↦ by
        rw [hcl_eq, mem_closedBall_zero_iff] at hz; rw [mem_closedBall, dist_eq_norm] at hx
        have hx_le : ‖x‖ ≤ 2 := by
          calc ‖x‖ = ‖(x - z) + z‖ := by abel_nf
            _ ≤ ‖x - z‖ + ‖z‖ := norm_add_le _ _
            _ ≤ 1 + 1 := add_le_add hx hz
            _ = 2 := by norm_num
        refine ⟨fun m hm ↦ ?_, by rw [hgrad_ρ]; linarith, ?_,
          by rw [hgrad_ρ, hgrad_ρ]; nlinarith [norm_nonneg (x - z)]⟩
        · interval_cases m
          · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_le]
            simp only [hρ_eq]; constructor <;> nlinarith [norm_nonneg x]
          · rw [norm_iteratedFDeriv_one, hfd1]
            exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ by
              simpa [innerSL_apply_apply] using (abs_real_inner_le_norm x v).trans
                (mul_le_mul_of_nonneg_right (by linarith : ‖x‖ ≤ 3) (norm_nonneg v))
          · rw [norm_iteratedFDeriv_fderiv.symm, norm_iteratedFDeriv_one, hfd2]
            exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦
              (ContinuousLinearMap.opNorm_le_bound (innerSL ℝ v) (norm_nonneg v)
                fun w ↦ by simpa [innerSL_apply_apply] using abs_real_inner_le_norm v w).trans
                (by linarith [norm_nonneg v])
          · have h3 : ‖iteratedFDeriv ℝ 3 ρ x‖ = ‖fderiv ℝ (fderiv ℝ (fderiv ℝ ρ)) x‖ := by
              rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv,
                norm_iteratedFDeriv_fderiv]
            rw [h3, hfd2, fderiv_const_apply]; norm_num
        · have hfun : ∇ ρ = id := funext hgrad_ρ
          rw [hfun, fderiv_id]; exact ContinuousLinearMap.norm_id_le.trans (by norm_num) }
  let B : BoundaryComparison Ω :=
    { val := 0, boundaryFun := 0, derivBound := 1, one_le_derivBound := le_rfl
      nonneg_on_closure := fun _ _ ↦ le_rfl, continuousOn_boundaryFun := continuousOn_const
      contDiffOn_boundaryFun := contDiffOn_const, eqOn_frontier := fun _ _ ↦ rfl
      iteratedFDeriv_le := fun m _ x _ ↦ by
        rcases eq_or_ne m 0 with rfl | hm
        · norm_num
        · rw [show (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ 0 from rfl,
            iteratedFDeriv_const_of_ne hm]; norm_num }
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let d : ℝ := 1 / 10
  let m₀ : EuclideanSpace ℝ (Fin 2) := Real.sqrt (1 - d ^ 2) • e₁
  let r₀ : EuclideanSpace ℝ (Fin 2) := m₀ + d • e
  have he_norm : ‖e‖ = 1 := by simp [e]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hee₁ : ⟪e, e₁⟫_ℝ = 0 := by simp [e, e₁, EuclideanSpace.inner_single_left]
  have he₁e : ⟪e₁, e⟫_ℝ = 0 := by rw [real_inner_comm, hee₁]
  have hm₀_sq : ‖m₀‖ ^ 2 = 1 - d ^ 2 := by
    simp only [m₀, norm_smul, he₁_norm, mul_one, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (by norm_num [d])
  have hm₀_mem : m₀ ∈ Ω := by
    simp only [Ω, mem_ball, dist_zero_right]
    nlinarith [hm₀_sq, norm_nonneg m₀, show (0 : ℝ) < d ^ 2 by norm_num [d]]
  have hr₀_fr : r₀ ∈ frontier Ω := by
    rw [hfr_eq, mem_sphere_zero_iff_norm]
    have hsq : ‖r₀‖ ^ 2 = 1 := by
      have hs : Real.sqrt (1 - d ^ 2) * Real.sqrt (1 - d ^ 2) = 1 - d ^ 2 :=
        Real.mul_self_sqrt (by norm_num [d])
      simp only [r₀, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, m₀,
        real_inner_smul_left, real_inner_smul_right, he₁e, hee₁]
      rw [real_inner_self_eq_norm_sq, he₁_norm, real_inner_self_eq_norm_sq, he_norm]
      nlinarith [hs]
    nlinarith [norm_nonneg r₀]
  refine ⟨Ω, hΩ, D, B, m₀, r₀, e, r₀, d, d, 1, 0, 0, 0, hm₀_mem, hr₀_fr,
    by simp only [UniformDefiningFunction.admissibleScaleCap, D, d, mem_Ioc]; norm_num, he_norm,
    by simp [r₀], by norm_num [d], ?_, ?_, zero_lt_one, ?_, ⟨le_rfl, by positivity⟩, le_rfl,
    le_rfl, le_rfl, by simp [normalEliminatedHessian, B],
    fun _ _ _ ↦ by simp [normalEliminatedHessian, B], hr₀_fr,
    by simp only [sub_self, norm_zero, UniformDefiningFunction.nearEndpointRadius, D, d]
       norm_num⟩
  · rw [show D.rho = ρ from rfl, hgrad_ρ]; simp [m₀, real_inner_smul_left, he₁e]
  · rw [show D.rho = ρ from rfl, hgrad_ρ]
    change (1 : ℝ) / 2 ≤ ‖m₀‖
    have hsq : ‖m₀‖ ^ 2 = 99 / 100 := by rw [hm₀_sq]; norm_num [d]
    nlinarith [hsq, norm_nonneg m₀]
  · rw [show D.rho = ρ from rfl, hgrad_ρ]
    have hin : ⟪r₀, e⟫_ℝ = d := by
      simp [r₀, m₀, inner_add_left, real_inner_smul_left, he₁e, he_norm]
    rw [hin, one_mul, abs_of_pos (by norm_num [d])]

end NonVacuity

end PaperLib.Analysis.PDE.MongeAmpere
