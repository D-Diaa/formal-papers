/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Convolution.HolderMollifier
public import PaperLib.MeasureTheory.Geometric.CylinderProduct
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Mollified Normal Boundary Flattening for `C^{1,1}` Graph Domains

Theory of mollified normal boundary flattening for $C^{1,1}$ graph domains in
`EuclideanSpace ℝ (Fin (n + 1))` using `MeasureTheory.euclideanSnocEquiv` and rescaled convolution
against a compactly supported $C^1$ mollifier $\eta$.

## Main declarations

* `TauCeti.PDE.graphOutwardNormal`: outward unit normal of a graph $x_{n+1} = \varphi(x)$ with unit
  norm, coordinate formulas, value $-e_{n+1}$ at $\nabla\varphi(x) = 0$, and Lipschitz continuity.
* `TauCeti.PDE.integral_finrank_mul_add_inner_gradient_eq_zero`: radial divergence IBP identity
  $\int (n\eta + \langle z, \nabla\eta\rangle)\,\mathrm{d}z = 0$ for $\eta \in C^1_c(\mathbb{R}^n)$.
* `TauCeti.PDE.mollifiedNormalMap`, `TauCeti.PDE.mollifiedReflectedMap`,
  `TauCeti.PDE.mollifiedTwoSidedNormalMap`: one-sided, reflected, and two-sided flattening maps.
* `TauCeti.PDE.normalFlatteningJacobian`, `TauCeti.PDE.boundaryNormalJacobian`: Jacobian field with
  tangential/normal derivatives, global Lipschitz continuity, continuous boundary limit, exact
  determinant $\sqrt{1 + \|w\|^2} \ge 1$, invertibility, and block-diagonal metric orthogonality.
* `TauCeti.PDE.antilipschitzOnWith_of_fderiv_inv_bound`, `TauCeti.PDE.bilipschitz_of_fderiv_bounds`,
  `TauCeti.PDE.not_lipschitzOn_polar_inv_on_slit_annulus`: convex bi-Lipschitz inversion criterion
  and polar slit-annulus sharpness counterexample.
-/

public section
noncomputable section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped NNReal ContDiff RealInnerProductSpace Gradient Matrix Matrix.Norms.Frobenius
open scoped Convolution

namespace TauCeti.PDE

/-! ### Section 1: Graph Outward Unit Normal -/

section GraphOutwardNormal
variable {n : ℕ}

private abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)

private abbrev ProdEuc (k : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ)

/-- Outward unit normal $(\nabla\varphi(x), -1) / \sqrt{1 + \|\nabla\varphi(x)\|^2}$
of the graph $x_{n+1} = \varphi(x)$ in `EuclideanSpace ℝ (Fin (n + 1))`. -/
def graphOutwardNormal (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (Real.sqrt (1 + ‖∇ φ x‖ ^ 2))⁻¹ •
    MeasureTheory.euclideanSnocEquiv n (WithLp.toLp 2 (∇ φ x, (-1 : ℝ)))

/-- Definitional formula for `TauCeti.PDE.graphOutwardNormal`. -/
theorem graphOutwardNormal_def (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    graphOutwardNormal φ = fun x ↦ (Real.sqrt (1 + ‖∇ φ x‖ ^ 2))⁻¹ •
      MeasureTheory.euclideanSnocEquiv n (WithLp.toLp 2 (∇ φ x, (-1 : ℝ))) := by rfl

/-- Tangential coordinate evaluation of `TauCeti.PDE.graphOutwardNormal`. -/
@[simp]
theorem graphOutwardNormal_apply_castSucc (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    graphOutwardNormal φ x i.castSucc = (Real.sqrt (1 + ‖∇ φ x‖ ^ 2))⁻¹ * (∇ φ x) i := by
  simp [graphOutwardNormal]

/-- Last coordinate evaluation of `TauCeti.PDE.graphOutwardNormal`. -/
@[simp]
theorem graphOutwardNormal_apply_last (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    graphOutwardNormal φ x (Fin.last n) = -(Real.sqrt (1 + ‖∇ φ x‖ ^ 2))⁻¹ := by
  simp [graphOutwardNormal]

/-- The outward normal `TauCeti.PDE.graphOutwardNormal` has unit Euclidean norm. -/
@[simp]
theorem norm_graphOutwardNormal (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖graphOutwardNormal φ x‖ = 1 := by
  have hpos : 0 < Real.sqrt (1 + ‖∇ φ x‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [graphOutwardNormal, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    (MeasureTheory.euclideanSnocEquiv n).norm_map, WithLp.prod_norm_eq_of_L2]
  simp [add_comm, inv_mul_cancel₀ hpos.ne']

/-- When $\nabla\varphi(x) = 0$, the outward normal equals $-e_{\mathrm{last}}$. -/
theorem graphOutwardNormal_zero_of_gradient_zero {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∇ φ x = 0) :
    graphOutwardNormal φ x = -EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [graphOutwardNormal_apply_last, hx]
  · simp [graphOutwardNormal_apply_castSucc, hx, Fin.castSucc_ne_last]

/-- If $\nabla\varphi$ is $K$-Lipschitz ($\varphi \in C^{1,1}$), then `graphOutwardNormal φ` is
$(2 K)$-Lipschitz. -/
theorem lipschitzWith_graphOutwardNormal {φ : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K (∇ φ)) : LipschitzWith (2 * K) (graphOutwardNormal φ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, graphOutwardNormal, graphOutwardNormal]
  set w₁ := ∇ φ x; set w₂ := ∇ φ y
  set s₁ := Real.sqrt (1 + ‖w₁‖ ^ 2); set s₂ := Real.sqrt (1 + ‖w₂‖ ^ 2)
  set v₁ := MeasureTheory.euclideanSnocEquiv n (WithLp.toLp 2 (w₁, (-1 : ℝ)))
  set v₂ := MeasureTheory.euclideanSnocEquiv n (WithLp.toLp 2 (w₂, (-1 : ℝ)))
  have hs₁ : 1 ≤ s₁ := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖w₁‖])
  have hs₂ : 1 ≤ s₂ := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖w₂‖])
  have hv₁ : ‖v₁‖ = s₁ := by
    rw [(MeasureTheory.euclideanSnocEquiv n).norm_map, WithLp.prod_norm_eq_of_L2]
    simp [s₁, add_comm]
  have hv_sub : ‖v₁ - v₂‖ = ‖w₁ - w₂‖ := by
    rw [← map_sub, (MeasureTheory.euclideanSnocEquiv n).norm_map, WithLp.prod_norm_eq_of_L2]
    simp [Real.sqrt_sq (norm_nonneg _)]
  have hsqrt_lip : |s₁ - s₂| ≤ |‖w₁‖ - ‖w₂‖| := by
    have hpos : 0 < s₁ + s₂ := by linarith
    have hdiff : (s₁ - s₂) * (s₁ + s₂) = (‖w₁‖ - ‖w₂‖) * (‖w₁‖ + ‖w₂‖) := by
      nlinarith [Real.sq_sqrt (show 0 ≤ 1 + ‖w₁‖ ^ 2 by positivity),
        Real.sq_sqrt (show 0 ≤ 1 + ‖w₂‖ ^ 2 by positivity)]
    have hab : ‖w₁‖ + ‖w₂‖ ≤ s₁ + s₂ :=
      add_le_add (Real.le_sqrt_of_sq_le (by nlinarith)) (Real.le_sqrt_of_sq_le (by nlinarith))
    rw [← mul_le_mul_iff_left₀ hpos, ← abs_of_pos hpos, ← abs_mul, hdiff, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left hab (abs_nonneg _)
  have hinv : |s₁⁻¹ - s₂⁻¹| * s₁ ≤ ‖w₁ - w₂‖ := by
    have hs₁p : 0 < s₁ := by linarith
    have hs₂p : 0 < s₂ := by linarith
    rw [inv_sub_inv hs₁p.ne' hs₂p.ne', abs_div, abs_of_pos (mul_pos hs₁p hs₂p), abs_sub_comm]
    calc |s₁ - s₂| / (s₁ * s₂) * s₁ = |s₁ - s₂| / s₂ := by field_simp
      _ ≤ |s₁ - s₂| := div_le_self (abs_nonneg _) hs₂
      _ ≤ |‖w₁‖ - ‖w₂‖| := hsqrt_lip
      _ ≤ ‖w₁ - w₂‖ := abs_norm_sub_norm_le w₁ w₂
  have hstep : ‖s₁⁻¹ • v₁ - s₂⁻¹ • v₂‖ ≤ 2 * ‖w₁ - w₂‖ := by
    rw [show s₁⁻¹ • v₁ - s₂⁻¹ • v₂ = (s₁⁻¹ - s₂⁻¹) • v₁ + s₂⁻¹ • (v₁ - v₂) by
      rw [sub_smul, smul_sub]; abel]
    calc ‖(s₁⁻¹ - s₂⁻¹) • v₁ + s₂⁻¹ • (v₁ - v₂)‖
        ≤ ‖(s₁⁻¹ - s₂⁻¹) • v₁‖ + ‖s₂⁻¹ • (v₁ - v₂)‖ := norm_add_le _ _
      _ = |s₁⁻¹ - s₂⁻¹| * s₁ + s₂⁻¹ * ‖w₁ - w₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
            hv₁, hv_sub]
      _ ≤ ‖w₁ - w₂‖ + 1 * ‖w₁ - w₂‖ := by gcongr; exact inv_le_one_of_one_le₀ hs₂
      _ = 2 * ‖w₁ - w₂‖ := by ring
  calc ‖s₁⁻¹ • v₁ - s₂⁻¹ • v₂‖ ≤ 2 * ‖w₁ - w₂‖ := hstep
    _ ≤ 2 * (K * dist x y) := by gcongr; simpa [dist_eq_norm] using hφ.dist_le_mul x y
    _ = ↑(2 * K) * dist x y := by push_cast; ring

end GraphOutwardNormal

/-! ### Section 2: Radial Divergence Integration-by-Parts Identity -/

section RadialDivIBP
variable {n : ℕ}

private lemma hasFDerivAt_inner_gradient {f : Euc n → ℝ} {z : Euc n} (hf : DifferentiableAt ℝ f z) :
    HasFDerivAt f (innerSL ℝ (∇ f z)) z :=
  hf.hasFDerivAt.congr_fderiv <| by
    ext v; rw [← toDual_gradient, toDual_apply_apply, innerSL_apply_apply]

private lemma fderiv_apply_single_eq_gradient_apply {f : Euc n → ℝ} (z : Euc n) (k : Fin n) :
    fderiv ℝ f z (EuclideanSpace.single k (1 : ℝ)) = (∇ f z) k := by
  rw [← toDual_gradient, toDual_apply_apply, EuclideanSpace.inner_single_right]; simp

/-- Radial divergence integration-by-parts identity: for every compactly supported $C^1$ function
$\eta : \mathbb{R}^n \to \mathbb{R}$,
$\int_{\mathbb{R}^n} (n\,\eta(z) + \langle z, \nabla\eta(z)\rangle)\,\mathrm{d}z = 0$. -/
theorem integral_finrank_mul_add_inner_gradient_eq_zero {η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη_diff : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η) :
    ∫ z : EuclideanSpace ℝ (Fin n), ((n : ℝ) * η z + ⟪z, ∇ η z⟫_ℝ) ∂volume = 0 := by
  let F : Euc n → Euc n := fun z ↦ η z • z
  have hF_diff : ContDiff ℝ 1 F := hη_diff.smul contDiff_id
  have hF_supp : HasCompactSupport F := hη_supp.smul_right
  have hF_int : Integrable (fderiv ℝ F) volume :=
    (hF_diff.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hF_supp.fderiv ℝ)
  set e := EuclideanSpace.basisFun (Fin n) ℝ
  let trCLM : (Euc n →L[ℝ] Euc n) →L[ℝ] ℝ :=
    ∑ i : Fin n, (innerSL ℝ (e i)).comp (ContinuousLinearMap.apply ℝ (Euc n) (e i))
  have htr_zero : ∫ z : Euc n, trCLM (fderiv ℝ F z) ∂volume = 0 := by
    have hc := trCLM.integral_comp_comm hF_int
    change ∫ z, trCLM (fderiv ℝ F z) ∂volume = trCLM (∫ z, fderiv ℝ F z ∂volume) at hc
    rw [hc, hF_supp.integral_fderiv_eq_zero hF_diff, map_zero]
  have hpt : ∀ z : Euc n, trCLM (fderiv ℝ F z) = (n : ℝ) * η z + ⟪z, ∇ η z⟫_ℝ := fun z ↦ by
    have hFz : HasFDerivAt F
        (η z • ContinuousLinearMap.id ℝ (Euc n) + (innerSL ℝ (∇ η z)).smulRight z) z :=
      HasFDerivAt.smul (hasFDerivAt_inner_gradient (hη_diff.differentiable one_ne_zero z))
        (hasFDerivAt_id z)
    rw [hFz.fderiv]
    simp only [trCLM, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_right, inner_smul_right,
      Finset.sum_add_distrib]
    rw [show ∑ i : Fin n, η z * ⟪e i, e i⟫_ℝ = (n : ℝ) * η z by simp [e.orthonormal.1, mul_comm],
      show ∑ i : Fin n, ⟪∇ η z, e i⟫_ℝ * ⟪e i, z⟫_ℝ = ⟪z, ∇ η z⟫_ℝ by
        rw [← e.sum_inner_mul_inner z (∇ η z)]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [real_inner_comm (e i) z, real_inner_comm (∇ η z) (e i), mul_comm]]
  simp_rw [← hpt]; exact htr_zero

end RadialDivIBP

/-! ### Section 3: Mollified Normal Flattening Map, Derivatives, and Lipschitz Jacobian -/

section MollifiedNormalMap
variable {n : ℕ}

/-- Scaled convolution $\int_{\mathbb{R}^n} K(z)\,\nu(x - s z)\,\mathrm{d}z$. -/
def scaledNormalConv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : EuclideanSpace ℝ (Fin n) → ℝ) (ν : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) : F :=
  ∫ z : EuclideanSpace ℝ (Fin n), K z • ν (x - s • z) ∂volume

/-- Radial divergence kernel $\rho_\eta(z) = n\,\eta(z) + \langle z, \nabla\eta(z)\rangle$. -/
def radialDivKernel (η : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (n : ℝ) * η z + ⟪z, ∇ η z⟫_ℝ

/-- One-sided mollified normal flattening map
$F(x, s) = (x, \varphi(x)) - s \int \eta(z)\,\nu_\varphi(x - s z)\,\mathrm{d}z$. -/
def mollifiedNormalMap (φ η : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  MeasureTheory.euclideanSnocEquiv n (WithLp.toLp 2 ((WithLp.ofLp p).1, φ (WithLp.ofLp p).1)) -
    (WithLp.ofLp p).2 •
      scaledNormalConv η (graphOutwardNormal φ) (WithLp.ofLp p).1 (WithLp.ofLp p).2

/-- Reflected-side mollified normal map
$G(x, s) = (x, \varphi(x)) + s \int \eta(z)\,\nu_\varphi(x - s z)\,\mathrm{d}z$. -/
def mollifiedReflectedMap (φ η : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  MeasureTheory.euclideanSnocEquiv n (WithLp.toLp 2 ((WithLp.ofLp p).1, φ (WithLp.ofLp p).1)) +
    (WithLp.ofLp p).2 •
      scaledNormalConv η (graphOutwardNormal φ) (WithLp.ofLp p).1 (WithLp.ofLp p).2

/-- Unified two-sided mollified normal flattening map
$\widetilde{F}(x, s) = (x, \varphi(x)) - s \int \eta(z)\,\nu_\varphi(x - |s| z)\,\mathrm{d}z$,
agreeing with $F(x, s)$ for $s \ge 0$ and with $G(x, -s)$ for $s < 0$. -/
def mollifiedTwoSidedNormalMap (φ η : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  MeasureTheory.euclideanSnocEquiv n (WithLp.toLp 2 ((WithLp.ofLp p).1, φ (WithLp.ofLp p).1)) -
    (WithLp.ofLp p).2 •
      scaledNormalConv η (graphOutwardNormal φ) (WithLp.ofLp p).1 |(WithLp.ofLp p).2|

/-- On $s \ge 0$, `mollifiedTwoSidedNormalMap` coincides with `mollifiedNormalMap`. -/
@[simp]
theorem mollifiedTwoSidedNormalMap_of_nonneg (φ η : EuclideanSpace ℝ (Fin n) → ℝ)
    {p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)} (hp : 0 ≤ p.snd) :
    mollifiedTwoSidedNormalMap φ η p = mollifiedNormalMap φ η p := by
  unfold mollifiedTwoSidedNormalMap mollifiedNormalMap
  rw [WithLp.ofLp_snd, abs_of_nonneg hp]

/-- On $s < 0$, `mollifiedTwoSidedNormalMap` coincides with `mollifiedReflectedMap` at $(x, -s)$. -/
@[simp]
theorem mollifiedTwoSidedNormalMap_of_neg (φ η : EuclideanSpace ℝ (Fin n) → ℝ)
    {p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)} (hp : p.snd < 0) :
    mollifiedTwoSidedNormalMap φ η p =
      mollifiedReflectedMap φ η (WithLp.toLp 2 (p.fst, -p.snd)) := by
  unfold mollifiedTwoSidedNormalMap mollifiedReflectedMap
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, abs_of_neg hp, neg_smul, sub_eq_add_neg]

/-- On the boundary $s = 0$, `mollifiedNormalMap` lands on the graph $(x, \varphi(x))$. -/
@[simp]
theorem mollifiedNormalMap_zero (φ η : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    mollifiedNormalMap φ η (WithLp.toLp 2 (x, (0 : ℝ))) =
      MeasureTheory.euclideanSnocEquiv n (WithLp.toLp 2 (x, φ x)) := by
  simp [mollifiedNormalMap]

/-- On the boundary $s = 0$, `mollifiedTwoSidedNormalMap` lands on the graph $(x, \varphi(x))$. -/
theorem mollifiedTwoSidedNormalMap_zero (φ η : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    mollifiedTwoSidedNormalMap φ η (WithLp.toLp 2 (x, (0 : ℝ))) =
      MeasureTheory.euclideanSnocEquiv n (WithLp.toLp 2 (x, φ x)) := by
  simp [mollifiedTwoSidedNormalMap]

/-- Change-of-variables bridge identifying `scaledNormalConv` with Haar-rescaled convolution for
$s > 0$. -/
theorem scaledNormalConv_eq_rescaledMollifier_integral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (K : EuclideanSpace ℝ (Fin n) → ℝ) (ν : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    scaledNormalConv K ν x s =
      ∫ y : EuclideanSpace ℝ (Fin n),
        MeasureTheory.rescaledMollifier K s y • ν (x - y) ∂volume := by
  have hfin : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  let h : Euc n → F := fun z ↦ K z • ν (x - s • z)
  have hcongr : ∀ y : Euc n,
      MeasureTheory.rescaledMollifier K s y • ν (x - y) = (s ^ n)⁻¹ • h (s⁻¹ • y) := fun y ↦ by
    simp only [MeasureTheory.rescaledMollifier_apply, h, hfin, Real.rpow_neg hs.le,
      Real.rpow_natCast, smul_smul, smul_inv_smul₀ hs.ne']
  simp_rw [hcongr, integral_smul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume h hs.le, hfin,
    inv_smul_smul₀ (pow_ne_zero n hs.ne')]
  rfl

/-- Master Lipschitz bound for `scaledNormalConv` on `WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`. -/
theorem lipschitzWith_scaledNormalConv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {ν : EuclideanSpace ℝ (Fin n) → F} {L : ℝ≥0}
    (hK_cont : Continuous K) (hK_supp : HasCompactSupport K) (hν : LipschitzWith L ν) :
    ∃ M : ℝ≥0, LipschitzWith M (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦
      scaledNormalConv K ν (WithLp.ofLp p).1 (WithLp.ofLp p).2) := by
  have hK_int : Integrable K volume := hK_cont.integrable_of_hasCompactSupport hK_supp
  have hKτ_int : Integrable (fun z ↦ ‖K z‖ * ‖z‖) volume := by
    have hc : Continuous (fun z : Euc n ↦ ‖K z‖ * ‖z‖) := hK_cont.norm.mul continuous_norm
    exact hc.integrable_of_hasCompactSupport <|
      HasCompactSupport.of_support_subset_isCompact hK_supp.isCompact fun z hz ↦
        subset_tsupport K fun h0 ↦ hz (by simp [h0])
  have hint : ∀ (x : Euc n) (s : ℝ), Integrable (fun z ↦ K z • ν (x - s • z)) volume :=
    fun x s ↦ by
      have hc : Continuous (fun z : Euc n ↦ K z • ν (x - s • z)) :=
        hK_cont.smul (hν.continuous.comp (continuous_const.sub (continuous_const_smul s)))
      exact hc.integrable_of_hasCompactSupport hK_supp.smul_right
  let c₁ : ℝ := ∫ z, ‖K z‖ ∂volume; let c₂ : ℝ := ∫ z, ‖K z‖ * ‖z‖ ∂volume
  have hc₁ : 0 ≤ c₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hc₂ : 0 ≤ c₂ := integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨L * (c₁.toNNReal + c₂.toNNReal), LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩
  set x₁ := (WithLp.ofLp p₁).1; set x₂ := (WithLp.ofLp p₂).1
  set s₁ := (WithLp.ofLp p₁).2; set s₂ := (WithLp.ofLp p₂).2
  have h1_int := hK_int.norm.const_mul ((L : ℝ) * ‖x₁ - x₂‖)
  have h2_int := hKτ_int.const_mul ((L : ℝ) * |s₁ - s₂|)
  have hpt : ∀ z, ‖K z • ν (x₁ - s₁ • z) - K z • ν (x₂ - s₂ • z)‖ ≤
      ((L : ℝ) * ‖x₁ - x₂‖) * ‖K z‖ + ((L : ℝ) * |s₁ - s₂|) * (‖K z‖ * ‖z‖) := fun z ↦ by
    rw [← smul_sub, norm_smul]
    have harg : (x₁ - s₁ • z) - (x₂ - s₂ • z) = (x₁ - x₂) - (s₁ - s₂) • z := by
      rw [sub_smul]; abel
    have hd := hν.dist_le_mul (x₁ - s₁ • z) (x₂ - s₂ • z)
    rw [dist_eq_norm, dist_eq_norm, harg] at hd
    have htri : ‖(x₁ - x₂) - (s₁ - s₂) • z‖ ≤ ‖x₁ - x₂‖ + |s₁ - s₂| * ‖z‖ :=
      (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
    calc ‖K z‖ * ‖ν (x₁ - s₁ • z) - ν (x₂ - s₂ • z)‖
        ≤ ‖K z‖ * ((L : ℝ) * (‖x₁ - x₂‖ + |s₁ - s₂| * ‖z‖)) :=
          mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left htri L.coe_nonneg))
            (norm_nonneg _)
      _ = ((L : ℝ) * ‖x₁ - x₂‖) * ‖K z‖ + ((L : ℝ) * |s₁ - s₂|) * (‖K z‖ * ‖z‖) := by ring
  have hb : ‖scaledNormalConv K ν x₁ s₁ - scaledNormalConv K ν x₂ s₂‖ ≤
      ((L : ℝ) * ‖x₁ - x₂‖) * c₁ + ((L : ℝ) * |s₁ - s₂|) * c₂ := by
    rw [scaledNormalConv, scaledNormalConv, ← integral_sub (hint x₁ s₁) (hint x₂ s₂)]
    calc _ ≤ ∫ z, ‖K z • ν (x₁ - s₁ • z) - K z • ν (x₂ - s₂ • z)‖ ∂volume :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z, (((L : ℝ) * ‖x₁ - x₂‖) * ‖K z‖ + ((L : ℝ) * |s₁ - s₂|) * (‖K z‖ * ‖z‖)) ∂volume :=
          integral_mono ((hint x₁ s₁).sub (hint x₂ s₂)).norm (h1_int.add h2_int) hpt
      _ = ((L : ℝ) * ‖x₁ - x₂‖) * c₁ + ((L : ℝ) * |s₁ - s₂|) * c₂ := by
          rw [integral_add h1_int h2_int, integral_const_mul, integral_const_mul]
  have hx : ‖x₁ - x₂‖ ≤ dist p₁ p₂ := by rw [← dist_eq_norm]; exact WithLp.dist_fst_le p₁ p₂
  have hs : |s₁ - s₂| ≤ dist p₁ p₂ := by rw [← Real.dist_eq]; exact WithLp.dist_snd_le p₁ p₂
  rw [dist_eq_norm, NNReal.coe_mul, NNReal.coe_add, Real.coe_toNNReal c₁ hc₁,
    Real.coe_toNNReal c₂ hc₂]
  nlinarith [mul_le_mul_of_nonneg_left hx L.coe_nonneg, mul_le_mul_of_nonneg_left hs L.coe_nonneg]

/-- Tangential partial derivative column $\partial_k F(x, s)$. -/
def normalFlatteningPartialTan (φ η : EuclideanSpace ℝ (Fin n) → ℝ) (k : Fin n)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  MeasureTheory.euclideanSnocEquiv n
      (WithLp.toLp 2 (EuclideanSpace.single k (1 : ℝ), (∇ φ (WithLp.ofLp p).1) k)) -
    scaledNormalConv (fun z ↦ (∇ η z) k) (graphOutwardNormal φ)
      (WithLp.ofLp p).1 (WithLp.ofLp p).2

/-- Normal partial derivative column $\partial_s F(x, s)$. -/
def normalFlatteningPartialNorm (φ η : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  -scaledNormalConv η (graphOutwardNormal φ) (WithLp.ofLp p).1 (WithLp.ofLp p).2 +
    scaledNormalConv (radialDivKernel η) (graphOutwardNormal φ)
      (WithLp.ofLp p).1 (WithLp.ofLp p).2

/-- Explicit $(n + 1) \times (n + 1)$ Jacobian matrix field `normalFlatteningJacobian φ η p`. -/
def normalFlatteningJacobian (φ η : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (normalFlatteningPartialNorm φ η p i)
    (fun k ↦ normalFlatteningPartialTan φ η k p i) j

/-- Boundary limit Jacobian matrix at slope $w \in \mathbb{R}^n$: top-left $I_n$, bottom-left
$w^\top$, and last column $-(w, -1)/\sqrt{1 + \|w\|^2}$. -/
def boundaryNormalJacobian (w : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹
        (fun r ↦ -((Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ * w r)) i)
      (fun k ↦ Fin.lastCases (w k) (fun r ↦ if r = k then (1 : ℝ) else 0) i) j

/-- At slope $w = 0$, `boundaryNormalJacobian 0 = 1`. -/
@[simp]
theorem boundaryNormalJacobian_zero :
    boundaryNormalJacobian (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> refine Fin.lastCases ?_ (fun r ↦ ?_) i <;>
    simp [boundaryNormalJacobian, Matrix.one_apply, Fin.castSucc_ne_last,
      (Fin.castSucc_ne_last _).symm, Fin.castSucc_inj]

private lemma continuous_graphOutwardNormal {φ : Euc n → ℝ} (hφ_grad_cont : Continuous (∇ φ)) :
    Continuous (graphOutwardNormal φ) := by
  rw [graphOutwardNormal_def]
  have hne : ∀ y : Euc n, Real.sqrt (1 + ‖∇ φ y‖ ^ 2) ≠ 0 :=
    fun y ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  exact ((continuous_const.add (hφ_grad_cont.norm.pow 2)).sqrt.inv₀ hne).smul
    ((MeasureTheory.euclideanSnocEquiv n).continuous.comp
      ((WithLp.prod_continuous_toLp 2 (Euc n) ℝ).comp (hφ_grad_cont.prodMk continuous_const)))

private lemma gradient_eq_symm_comp_fderiv (η : Euc n → ℝ) :
    (∇ η) = (toDual ℝ (Euc n)).symm ∘ fderiv ℝ η := by
  ext w i
  exact congrArg (fun v : Euc n ↦ v i) ((toDual ℝ (Euc n)).eq_symm_apply.mpr toDual_gradient)

private lemma continuous_gradient_of_contDiff {η : Euc n → ℝ} (hη_diff : ContDiff ℝ 1 η) :
    Continuous (∇ η) :=
  gradient_eq_symm_comp_fderiv η ▸
    (toDual ℝ (Euc n)).symm.continuous.comp (hη_diff.continuous_fderiv one_ne_zero)

private lemma hasCompactSupport_gradient_of_hasCompactSupport {η : Euc n → ℝ}
    (hη_supp : HasCompactSupport η) : HasCompactSupport (∇ η) :=
  gradient_eq_symm_comp_fderiv η ▸ (hη_supp.fderiv ℝ).comp_left (map_zero _)

private lemma continuous_radialDivKernel {η : Euc n → ℝ} (hη_diff : ContDiff ℝ 1 η) :
    Continuous (radialDivKernel η) :=
  (continuous_const.mul hη_diff.continuous).add
    (continuous_id.inner (continuous_gradient_of_contDiff hη_diff))

private lemma hasCompactSupport_radialDivKernel {η : Euc n → ℝ} (hη_supp : HasCompactSupport η) :
    HasCompactSupport (radialDivKernel η) :=
  hη_supp.mul_left.add <| HasCompactSupport.of_support_subset_isCompact
    (hasCompactSupport_gradient_of_hasCompactSupport hη_supp).isCompact
    fun z hz ↦ subset_tsupport (∇ η) fun h0 ↦ hz (by simp [h0])

private lemma hasCompactSupport_rescaledMollifier {η : Euc n → ℝ} (hη_supp : HasCompactSupport η)
    {s : ℝ} (hs : 0 < s) : HasCompactSupport (MeasureTheory.rescaledMollifier η s) := by
  rw [MeasureTheory.rescaledMollifier_def]
  exact (hη_supp.comp_homeomorph (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne'))).mul_left

/-- Tangential derivative formula for `mollifiedNormalMap` at $s > 0$. -/
theorem hasDerivAt_mollifiedNormalMap_tangential {φ η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_diff : Differentiable ℝ φ) (hφ_grad_cont : Continuous (∇ φ))
    (hη_diff : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η)
    (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) (k : Fin n) :
    HasDerivAt (fun t : ℝ ↦ mollifiedNormalMap φ η
        (WithLp.toLp 2 (x + t • EuclideanSpace.single k (1 : ℝ), s)))
      (normalFlatteningPartialTan φ η k (WithLp.toLp 2 (x, s))) 0 := by
  let ek : Euc n := EuclideanSpace.single k (1 : ℝ)
  let L : ℝ →L[ℝ] Euc (n + 1) →L[ℝ] Euc (n + 1) := ContinuousLinearMap.lsmul ℝ ℝ
  have hν_loc : LocallyIntegrable (graphOutwardNormal φ) volume :=
    (continuous_graphOutwardNormal hφ_grad_cont).locallyIntegrable
  have hcs := hasCompactSupport_rescaledMollifier hη_supp hs
  have hcd := MeasureTheory.contDiff_rescaledMollifier s hη_diff
  have harg0 : HasDerivAt (fun t : ℝ ↦ x + t • ek) ek 0 :=
    ((hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const ek)).congr_deriv (by simp)
  have hx0 : x + (0 : ℝ) • ek = x := by simp
  have hconv_eq : ∀ y : Euc n,
      (MeasureTheory.rescaledMollifier η s ⋆[L, volume] graphOutwardNormal φ) y =
        scaledNormalConv η (graphOutwardNormal φ) y s := fun y ↦ by
    rw [scaledNormalConv_eq_rescaledMollifier_integral _ _ y hs, MeasureTheory.convolution_def]; rfl
  have hconv_dir' : HasDerivAt
      (fun t : ℝ ↦ scaledNormalConv η (graphOutwardNormal φ) (x + t • ek) s)
      (((fderiv ℝ (MeasureTheory.rescaledMollifier η s) ⋆[L.precompL (Euc n), volume]
        graphOutwardNormal φ) x) ek) 0 := by
    have h := ((hcs.hasFDerivAt_convolution_left L hcd hν_loc (x + (0 : ℝ) • ek)).comp_hasDerivAt
      (0 : ℝ) harg0).congr_deriv (by rw [hx0])
    simpa only [Function.comp_def, hconv_eq] using h
  have hfin : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  have hfderiv_pt : ∀ y : Euc n, fderiv ℝ (MeasureTheory.rescaledMollifier η s) y ek =
      s⁻¹ * MeasureTheory.rescaledMollifier (fun z ↦ (∇ η z) k) s y := fun y ↦ by
    have h2 : HasFDerivAt (MeasureTheory.rescaledMollifier η s)
        (s ^ (-(n : ℝ)) • ((fderiv ℝ η (s⁻¹ • y)).comp
          (s⁻¹ • ContinuousLinearMap.id ℝ (Euc n)))) y := by
      rw [show MeasureTheory.rescaledMollifier η s = fun z ↦ s ^ (-(n : ℝ)) * η (s⁻¹ • z) by
        ext z; simp [MeasureTheory.rescaledMollifier_apply, hfin]]
      exact ((hη_diff.differentiable one_ne_zero (s⁻¹ • y)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).const_smul s⁻¹)).const_mul _
    rw [h2.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul,
      smul_eq_mul, MeasureTheory.rescaledMollifier_apply, hfin]
    rw [fderiv_apply_single_eq_gradient_apply (s⁻¹ • y) k]; ring
  have hval_eq : s • (((fderiv ℝ (MeasureTheory.rescaledMollifier η s) ⋆[
      L.precompL (Euc n), volume] graphOutwardNormal φ) x) ek) =
      scaledNormalConv (fun z ↦ (∇ η z) k) (graphOutwardNormal φ) x s := by
    let ev : (Euc n →L[ℝ] Euc (n + 1)) →L[ℝ] Euc (n + 1) :=
      ContinuousLinearMap.apply ℝ (Euc (n + 1)) ek
    have hev := ev.integral_comp_comm <|
      (hcs.fderiv ℝ).convolutionExists_left (L.precompL (Euc n))
        (hcd.continuous_fderiv one_ne_zero) hν_loc x
    rw [MeasureTheory.convolution_def]
    change s • ev (∫ y, (L.precompL (Euc n) (fderiv ℝ (MeasureTheory.rescaledMollifier η s) y))
      (graphOutwardNormal φ (x - y)) ∂volume) = _
    rw [← hev, ← integral_smul,
      scaledNormalConv_eq_rescaledMollifier_integral _ (graphOutwardNormal φ) x hs]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change s • (fderiv ℝ (MeasureTheory.rescaledMollifier η s) y ek •
      graphOutwardNormal φ (x - y)) = _
    rw [hfderiv_pt y, smul_smul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have hφ_dir : HasDerivAt (fun t : ℝ ↦ φ (x + t • ek)) ((∇ φ x) k) 0 :=
    (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hφ_diff (x + (0 : ℝ) • ek)).hasFDerivAt harg0).congr_deriv
      (by rw [hx0, fderiv_apply_single_eq_gradient_apply x k])
  let S : (Euc n × ℝ) →L[ℝ] Euc (n + 1) :=
    (MeasureTheory.euclideanSnocEquiv n).toContinuousLinearMap.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc n) ℝ).symm.toContinuousLinearMap
  have hgraph : HasDerivAt
      (fun t : ℝ ↦ MeasureTheory.euclideanSnocEquiv n (WithLp.toLp 2 (x + t • ek, φ (x + t • ek))))
      (MeasureTheory.euclideanSnocEquiv n (WithLp.toLp 2 (ek, (∇ φ x) k))) 0 :=
    S.hasFDerivAt.comp_hasDerivAt 0 (harg0.prodMk hφ_dir)
  have hsub := hgraph.sub (hconv_dir'.const_smul s)
  rw [hval_eq] at hsub; exact hsub

private lemma hasDerivAt_rescaledMollifier_scale {η : Euc n → ℝ}
    (hη_diff : ContDiff ℝ 1 η) (y : Euc n) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ MeasureTheory.rescaledMollifier η t y)
      (-s⁻¹ * MeasureTheory.rescaledMollifier (radialDivKernel η) s y) s := by
  have hfin : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  have h_eq : (fun t : ℝ ↦ MeasureTheory.rescaledMollifier η t y) =ᶠ[𝓝 s]
      fun t : ℝ ↦ (t ^ n)⁻¹ * η (t⁻¹ • y) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    simp [MeasureTheory.rescaledMollifier_apply, hfin, Real.rpow_neg ht.le, Real.rpow_natCast]
  have hpow : HasDerivAt (fun t : ℝ ↦ (t ^ n)⁻¹) (-(n : ℝ) * s⁻¹ * (s ^ n)⁻¹) s := by
    rcases n with _ | m
    · simpa using hasDerivAt_const s (1 : ℝ)
    · refine ((hasDerivAt_pow (m + 1) s).inv (pow_ne_zero (m + 1) hs.ne')).congr_deriv ?_
      have hne : s ≠ 0 := hs.ne'; have hpne : s ^ m ≠ 0 := pow_ne_zero m hs.ne'
      simp only [Nat.add_sub_cancel, pow_succ' s m]; field_simp
  have hcomp : HasDerivAt (fun t : ℝ ↦ η (t⁻¹ • y)) (-(s ^ 2)⁻¹ * ⟪∇ η (s⁻¹ • y), y⟫_ℝ) s :=
    ((hasFDerivAt_inner_gradient (hη_diff.differentiable one_ne_zero (s⁻¹ • y))).comp_hasDerivAt s
      ((hasDerivAt_inv hs.ne').smul_const y)).congr_deriv
      (by rw [innerSL_apply_apply, inner_smul_right])
  refine ((hpow.mul hcomp).congr_deriv ?_).congr_of_eventuallyEq h_eq
  rw [MeasureTheory.rescaledMollifier_apply, hfin, Real.rpow_neg hs.le, Real.rpow_natCast,
    radialDivKernel, inner_smul_left]
  simp only [conj_trivial]; rw [real_inner_comm y (∇ η (s⁻¹ • y))]
  have hne : s ≠ 0 := hs.ne'; have hpne : s ^ n ≠ 0 := pow_ne_zero n hs.ne'
  field_simp; ring

private lemma hasDerivAt_scaledNormalConv_scale {φ η : Euc n → ℝ}
    (hφ_grad_cont : Continuous (∇ φ)) (hη_diff : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η)
    (x : Euc n) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ scaledNormalConv η (graphOutwardNormal φ) x t)
      ((-s⁻¹) • scaledNormalConv (radialDivKernel η) (graphOutwardNormal φ) x s) s := by
  have hν_cont := continuous_graphOutwardNormal hφ_grad_cont
  have hK_cont := continuous_radialDivKernel hη_diff
  have hR_bdd := (hasCompactSupport_radialDivKernel hη_supp).isCompact.isBounded
  obtain ⟨R, hR⟩ := hR_bdd.subset_closedBall (0 : Euc n)
  have hK_zero : ∀ z, max R 0 < ‖z‖ → radialDivKernel η z = 0 := fun z hz ↦ by
    by_contra hne
    linarith [mem_closedBall_zero_iff.mp (hR (subset_tsupport (radialDivKernel η) hne)),
      le_max_left R 0]
  set M_K : ℝ := sSup ((fun z ↦ ‖radialDivKernel η z‖) '' closedBall (0 : Euc n) (max R 0))
  have hMK : ∀ z, ‖radialDivKernel η z‖ ≤ max M_K 0 := fun z ↦ by
    by_cases hz : ‖z‖ ≤ max R 0
    · exact (le_csSup ((isCompact_closedBall 0 (max R 0)).image hK_cont.norm).bddAbove
        ⟨z, mem_closedBall_zero_iff.mpr hz, rfl⟩).trans (le_max_left _ _)
    · push Not at hz; rw [hK_zero z hz, norm_zero]; exact le_max_right _ _
  have hfin : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  set boundSet : Set (Euc n) := closedBall 0 (2 * s * (max R 0 + 1))
  let bound : Euc n → ℝ := boundSet.indicator fun _ ↦ (s / 2)⁻¹ * ((s / 2) ^ n)⁻¹ * max M_K 0
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hraw : HasDerivAt
      (fun t : ℝ ↦ ∫ y, MeasureTheory.rescaledMollifier η t y • graphOutwardNormal φ (x - y)
        ∂volume)
      (∫ y : Euc n, (-s⁻¹ * MeasureTheory.rescaledMollifier (radialDivKernel η) s y) •
          graphOutwardNormal φ (x - y) ∂volume) s := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Ioo_mem_nhds (show s / 2 < s by linarith) (show s < 2 * s by linarith))
      (Eventually.of_forall fun t ↦
        ((MeasureTheory.contDiff_rescaledMollifier t hη_diff).continuous.smul
          (hν_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (((MeasureTheory.contDiff_rescaledMollifier s hη_diff).continuous.smul
        (hν_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (hasCompactSupport_rescaledMollifier hη_supp hs).smul_right)
      (((continuous_const.mul (MeasureTheory.contDiff_rescaledMollifier s
        (contDiff_zero.mpr hK_cont)).continuous).smul
        (hν_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun y t ht ↦ ?_) hbound_int
      (Eventually.of_forall fun y t ht ↦
        (hasDerivAt_rescaledMollifier_scale hη_diff y (by linarith [ht.1])).smul_const
          (graphOutwardNormal φ (x - y)))).2
    have ht_pos : 0 < t := by linarith [ht.1]
    by_cases hy : y ∈ boundSet
    · simp only [bound, indicator_of_mem hy, norm_smul, norm_graphOutwardNormal, mul_one,
        MeasureTheory.rescaledMollifier_apply, hfin, Real.rpow_neg ht_pos.le, Real.rpow_natCast,
        Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr ht_pos),
        abs_of_pos (inv_pos.mpr (pow_pos ht_pos n))]
      have h1 : t⁻¹ ≤ (s / 2)⁻¹ := inv_anti₀ (by linarith) ht.1.le
      have h2 : (t ^ n)⁻¹ ≤ ((s / 2) ^ n)⁻¹ :=
        inv_anti₀ (pow_pos (by linarith) n) (pow_le_pow_left₀ (by linarith) ht.1.le n)
      have h3 : |radialDivKernel η (t⁻¹ • y)| ≤ max M_K 0 := by
        simpa [Real.norm_eq_abs] using hMK (t⁻¹ • y)
      exact (mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) (by positivity))
        (by positivity) (by positivity)).trans_eq (by ring)
    · have hdist : 2 * s * (max R 0 + 1) < ‖y‖ := by
        simpa [boundSet, mem_closedBall_zero_iff] using hy
      have hgt : max R 0 < ‖t⁻¹ • y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_mul_eq_div,
          lt_div_iff₀' ht_pos]
        linarith [ht.2, mul_le_mul_of_nonneg_right ht.2.le (le_max_right R 0)]
      simp [bound, indicator_of_notMem hy, MeasureTheory.rescaledMollifier_apply, hK_zero _ hgt]
  have heq : (fun t : ℝ ↦ scaledNormalConv η (graphOutwardNormal φ) x t) =ᶠ[𝓝 s]
      fun t : ℝ ↦ ∫ y, MeasureTheory.rescaledMollifier η t y • graphOutwardNormal φ (x - y)
        ∂volume := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact scaledNormalConv_eq_rescaledMollifier_integral η (graphOutwardNormal φ) x ht
  refine (hraw.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [scaledNormalConv_eq_rescaledMollifier_integral _ (graphOutwardNormal φ) x hs, ← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun y ↦
    mul_smul (-s⁻¹) (MeasureTheory.rescaledMollifier (radialDivKernel η) s y)
      (graphOutwardNormal φ (x - y)))

/-- Normal derivative formula for `mollifiedNormalMap` at $s > 0$. -/
theorem hasDerivAt_mollifiedNormalMap_normal {φ η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_grad_cont : Continuous (∇ φ)) (hη_diff : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η)
    (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ mollifiedNormalMap φ η (WithLp.toLp 2 (x, t)))
      (normalFlatteningPartialNorm φ η (WithLp.toLp 2 (x, s))) s := by
  refine ((hasDerivAt_const s (MeasureTheory.euclideanSnocEquiv n (WithLp.toLp 2 (x, φ x)))).sub
    ((hasDerivAt_id s).smul (hasDerivAt_scaledNormalConv_scale hφ_grad_cont hη_diff hη_supp x hs))
    ).congr_deriv ?_
  simp only [zero_sub, one_smul, normalFlatteningPartialNorm, smul_smul, id_eq]
  rw [show s * -s⁻¹ = -1 by field_simp [hs.ne'], neg_one_smul]; abel

/-- Normal derivative formula for the reflected-side map $t \mapsto G(x, -t)$ at $s < 0$ when
$\eta$ is even. -/
theorem hasDerivAt_mollifiedReflectedMap_neg_normal {φ η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_grad_cont : Continuous (∇ φ)) (hη_diff : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η)
    (hη_even : ∀ z, η (-z) = η z) (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : s < 0) :
    HasDerivAt (fun t : ℝ ↦ mollifiedReflectedMap φ η (WithLp.toLp 2 (x, -t)))
      (normalFlatteningPartialNorm φ η (WithLp.toLp 2 (x, s))) s := by
  have hgrad_odd : ∀ z, ∇ η (-z) = -∇ η z := fun z ↦ by
    have h1 : HasFDerivAt (fun w ↦ η (-w)) (-(innerSL ℝ (∇ η (-z)))) z :=
      ((hasFDerivAt_inner_gradient (hη_diff.differentiable one_ne_zero (-z))).comp z
        (hasFDerivAt_id z).neg).congr_fderiv (by ext v; simp)
    have h2 : HasFDerivAt (fun w ↦ η (-w)) (innerSL ℝ (∇ η z)) z := by
      rw [show (fun w ↦ η (-w)) = η from funext hη_even]
      exact hasFDerivAt_inner_gradient (hη_diff.differentiable one_ne_zero z)
    exact neg_eq_iff_eq_neg.mp (ext_inner_right ℝ fun v ↦ by
      simpa [innerSL_apply_apply] using congrArg (fun f : Euc n →L[ℝ] ℝ ↦ f v) (h1.unique h2))
  have heven_conv : ∀ {K : Euc n → ℝ}, (∀ z, K (-z) = K z) →
      scaledNormalConv K (graphOutwardNormal φ) x (-s) =
        scaledNormalConv K (graphOutwardNormal φ) x s := fun hK ↦ by
    unfold scaledNormalConv; conv_lhs => rw [← integral_neg_eq_self]
    simp only [hK, neg_smul, smul_neg, neg_neg]
  have hconv := HasDerivAt.scomp s
    (hasDerivAt_scaledNormalConv_scale hφ_grad_cont hη_diff hη_supp x (neg_pos.mpr hs))
    (hasDerivAt_neg s)
  rw [show (fun t : ℝ ↦ mollifiedReflectedMap φ η (WithLp.toLp 2 (x, -t))) =
      fun t : ℝ ↦ MeasureTheory.euclideanSnocEquiv n (WithLp.toLp 2 (x, φ x)) -
        t • scaledNormalConv η (graphOutwardNormal φ) x (-t) by
    ext t; simp [mollifiedReflectedMap, sub_eq_add_neg]]
  refine ((hasDerivAt_const s _).sub ((hasDerivAt_id s).smul hconv)).congr_deriv ?_
  simp only [zero_sub, one_smul, normalFlatteningPartialNorm, smul_smul, id_eq, Function.comp_apply]
  rw [show s * (-1 * -(-s)⁻¹) = -1 by field_simp [hs.ne], neg_one_smul,
    heven_conv hη_even, heven_conv (fun z ↦ by simp [radialDivKernel, hη_even, hgrad_odd])]
  abel

/-- When $\nabla\varphi$ is $K$-Lipschitz ($\varphi \in C^{1,1}$) and
$\eta \in C^1_c(\mathbb{R}^n)$, `normalFlatteningJacobian φ η` is globally Lipschitz in
Frobenius norm. -/
theorem lipschitzWith_normalFlatteningJacobian {φ η : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K (∇ φ)) (hη_diff : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η) :
    ∃ L : ℝ≥0, LipschitzWith L (normalFlatteningJacobian φ η) := by
  have hν := lipschitzWith_graphOutwardNormal hφ
  obtain ⟨Lη, hη_lip⟩ := lipschitzWith_scaledNormalConv hη_diff.continuous hη_supp hν
  obtain ⟨LK, hK_lip⟩ := lipschitzWith_scaledNormalConv
    (continuous_radialDivKernel hη_diff) (hasCompactSupport_radialDivKernel hη_supp) hν
  have hL₀ : LipschitzWith (Lη + LK) (normalFlatteningPartialNorm φ η) := hη_lip.neg.add hK_lip
  have htan_lip : ∀ k : Fin n, ∃ Lk : ℝ≥0, LipschitzWith Lk (normalFlatteningPartialTan φ η k) :=
    fun k ↦ by
      obtain ⟨Lc, hconv_lip⟩ := lipschitzWith_scaledNormalConv
        ((EuclideanSpace.proj k).continuous.comp (continuous_gradient_of_contDiff hη_diff))
        (HasCompactSupport.of_support_subset_isCompact
          (hasCompactSupport_gradient_of_hasCompactSupport hη_supp).isCompact fun z hz ↦
            subset_tsupport (∇ η) fun h0 ↦ hz (by simp [h0])) hν
      have hgraph_lip : LipschitzWith K (fun p : ProdEuc n ↦
          MeasureTheory.euclideanSnocEquiv n
            (WithLp.toLp 2 (EuclideanSpace.single k (1 : ℝ), (∇ φ (WithLp.ofLp p).1) k))) := by
        refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
        let ek : Euc n := EuclideanSpace.single k (1 : ℝ)
        rw [dist_eq_norm, ← map_sub, (MeasureTheory.euclideanSnocEquiv n).norm_map]
        have hnorm_eq : ‖WithLp.toLp 2 (ek, (∇ φ (WithLp.ofLp p₁).1) k) -
            WithLp.toLp 2 (ek, (∇ φ (WithLp.ofLp p₂).1) k)‖ =
            |(∇ φ (WithLp.ofLp p₁).1) k - (∇ φ (WithLp.ofLp p₂).1) k| := by
          rw [WithLp.prod_norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
        rw [hnorm_eq]
        calc |(∇ φ (WithLp.ofLp p₁).1) k - (∇ φ (WithLp.ofLp p₂).1) k|
            ≤ ‖∇ φ (WithLp.ofLp p₁).1 - ∇ φ (WithLp.ofLp p₂).1‖ :=
              PiLp.norm_apply_le (∇ φ (WithLp.ofLp p₁).1 - ∇ φ (WithLp.ofLp p₂).1) k
          _ ≤ K * dist (WithLp.ofLp p₁).1 (WithLp.ofLp p₂).1 := by
              simpa [dist_eq_norm] using hφ.dist_le_mul (WithLp.ofLp p₁).1 (WithLp.ofLp p₂).1
          _ ≤ K * dist p₁ p₂ := by gcongr; exact WithLp.dist_fst_le p₁ p₂
      exact ⟨K + Lc, hgraph_lip.sub hconv_lip⟩
  choose Lk hLk using htan_lip
  set C : ℝ≥0 := Finset.univ.sup (Fin.lastCases (Lη + LK) Lk)
  refine ⟨(n + 1 : ℕ) * C, LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩
  rw [dist_eq_norm, Matrix.frobenius_norm_def]
  have hentry : ∀ i j, ‖(normalFlatteningJacobian φ η p₁ - normalFlatteningJacobian φ η p₂) i j‖ ≤
      C * dist p₁ p₂ := fun i j ↦ by
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [Matrix.sub_apply, normalFlatteningJacobian, Matrix.of_apply, Fin.lastCases_last]
      have hd : ‖normalFlatteningPartialNorm φ η p₁ - normalFlatteningPartialNorm φ η p₂‖ ≤
          (Lη + LK) * dist p₁ p₂ := by simpa [dist_eq_norm] using hL₀.dist_le_mul p₁ p₂
      have hle : Lη + LK ≤ C := by
        simpa [C] using Finset.le_sup (f := Fin.lastCases (Lη + LK) Lk)
          (Finset.mem_univ (Fin.last n))
      exact (PiLp.norm_apply_le _ i).trans
        (hd.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hle) dist_nonneg))
    · simp only [Matrix.sub_apply, normalFlatteningJacobian, Matrix.of_apply,
        Fin.lastCases_castSucc]
      have hd : ‖normalFlatteningPartialTan φ η k p₁ - normalFlatteningPartialTan φ η k p₂‖ ≤
          Lk k * dist p₁ p₂ := by simpa [dist_eq_norm] using (hLk k).dist_le_mul p₁ p₂
      have hle : Lk k ≤ C := by
        simpa [C] using Finset.le_sup (f := Fin.lastCases (Lη + LK) Lk)
          (Finset.mem_univ k.castSucc)
      exact (PiLp.norm_apply_le _ i).trans
        (hd.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hle) dist_nonneg))
  have hsum_le : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      ‖(normalFlatteningJacobian φ η p₁ - normalFlatteningJacobian φ η p₂) i j‖ ^ (2 : ℝ) ≤
      (↑((n + 1 : ℕ) * C) * dist p₁ p₂) ^ (2 : ℝ) := by
    simp_rw [Real.rpow_two]
    calc _ ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), (↑C * dist p₁ p₂) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
      _ = (↑((n + 1 : ℕ) * C) * dist p₁ p₂) ^ 2 := by simp; ring
  calc _ ≤ ((↑((n + 1 : ℕ) * C) * dist p₁ p₂) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum_le (by positivity)
    _ = ↑((n + 1 : ℕ) * C) * dist p₁ p₂ := by rw [← Real.rpow_mul (by positivity)]; norm_num

end MollifiedNormalMap

/-! ### Section 4: Boundary Limit, Determinant, and Block-Diagonal Orthogonality -/

section BoundaryJacobian
variable {n : ℕ}

/-- As $s \to 0$, `normalFlatteningJacobian φ η (x, s)` converges to
`boundaryNormalJacobian (∇ φ x)`. -/
theorem tendsto_normalFlatteningJacobian_zero {φ η : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K (∇ φ)) (hη_diff : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η)
    (hη_int : ∫ z, η z ∂volume = 1) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun s : ℝ ↦ normalFlatteningJacobian φ η (WithLp.toLp 2 (x, s)))
      (𝓝 0) (𝓝 (boundaryNormalJacobian (∇ φ x))) := by
  obtain ⟨L, hL⟩ := lipschitzWith_normalFlatteningJacobian hφ hη_diff hη_supp
  have hcont : Continuous (fun s : ℝ ↦ normalFlatteningJacobian φ η (WithLp.toLp 2 (x, s))) :=
    hL.continuous.comp ((WithLp.prod_continuous_toLp 2 (Euc n) ℝ).comp
      (continuous_const.prodMk continuous_id))
  have hzero : normalFlatteningJacobian φ η (WithLp.toLp 2 (x, (0 : ℝ))) =
      boundaryNormalJacobian (∇ φ x) := by
    have hpart_zero : ∀ k : Fin n, ∫ z : Euc n, (∇ η z) k ∂volume = 0 := fun k ↦ by
      have hint : Integrable (fderiv ℝ η) volume :=
        (hη_diff.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hη_supp.fderiv ℝ)
      let ev : (Euc n →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))
      have hev := ev.integral_comp_comm hint
      change ∫ z, ev (fderiv ℝ η z) ∂volume = ev (∫ z, fderiv ℝ η z ∂volume) at hev
      rw [hη_supp.integral_fderiv_eq_zero hη_diff (μ := volume), map_zero] at hev
      rw [← hev]
      exact integral_congr_ae (Eventually.of_forall fun z ↦
        (fderiv_apply_single_eq_gradient_apply z k).symm)
    have hrad_zero : ∫ z : Euc n, radialDivKernel η z ∂volume = 0 :=
      integral_finrank_mul_add_inner_gradient_eq_zero hη_diff hη_supp
    have hconv0 : ∀ (K' : Euc n → ℝ), scaledNormalConv K' (graphOutwardNormal φ) x 0 =
        (∫ z, K' z ∂volume) • graphOutwardNormal φ x := fun K' ↦ by
      simp [scaledNormalConv, integral_smul_const]
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> refine Fin.lastCases ?_ (fun r ↦ ?_) i <;>
      simp [normalFlatteningJacobian, boundaryNormalJacobian, normalFlatteningPartialNorm,
        normalFlatteningPartialTan, hconv0, hη_int, hrad_zero, hpart_zero, Pi.single_apply, eq_comm]
  rw [← hzero]; exact hcont.tendsto 0

private lemma sum_mul_const_mul_eq_norm_sq (w : Euc n) (c : ℝ) :
    ∑ k : Fin n, w k * (c * w k) = c * ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]; ring

/-- Exact determinant of `boundaryNormalJacobian w`: $\det J_0(w) = \sqrt{1 + \|w\|^2}$. -/
theorem det_boundaryNormalJacobian (w : EuclideanSpace ℝ (Fin n)) :
    (boundaryNormalJacobian w).det = Real.sqrt (1 + ‖w‖ ^ 2) := by
  let e : Fin (n + 1) ≃ Fin n ⊕ Unit :=
    { toFun := Fin.lastCases (Sum.inr ()) Sum.inl
      invFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
      left_inv := fun i ↦ Fin.lastCases (by simp) (fun k ↦ by simp) i
      right_inv := fun x ↦ by cases x with | inl k => simp | inr u => cases u; simp }
  let M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
    Matrix.fromBlocks 1
      (Matrix.replicateCol Unit (fun r ↦ -((Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ * w r)))
      (Matrix.replicateRow Unit (fun k ↦ w k))
      (Matrix.replicateCol Unit (fun _ ↦ (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹))
  have hsub : boundaryNormalJacobian w = M.submatrix e e := by
    ext i j; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> refine Fin.lastCases ?_ (fun r ↦ ?_) i <;>
      simp [boundaryNormalJacobian, M, e, Matrix.one_apply]
  rw [hsub, Matrix.det_submatrix_equiv_self e M]; unfold M
  rw [Matrix.det_fromBlocks_one₁₁, Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.replicateCol_apply, Matrix.mul_apply,
    Matrix.replicateRow_apply, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add,
    sum_mul_const_mul_eq_norm_sq]
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr (by positivity) : 0 < Real.sqrt (1 + ‖w‖ ^ 2)).ne'
  rw [Real.mul_self_sqrt (by positivity)]; field_simp

/-- The determinant of `boundaryNormalJacobian w` is at least $1$. -/
theorem one_le_det_boundaryNormalJacobian (w : EuclideanSpace ℝ (Fin n)) :
    1 ≤ (boundaryNormalJacobian w).det := by
  rw [det_boundaryNormalJacobian]; exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖w‖])

/-- For every slope $w \in \mathbb{R}^n$, `boundaryNormalJacobian w` is invertible. -/
theorem isUnit_boundaryNormalJacobian (w : EuclideanSpace ℝ (Fin n)) :
    IsUnit (boundaryNormalJacobian w) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  linarith [one_le_det_boundaryNormalJacobian w]

/-- Block-diagonal metric orthogonality at the boundary: $(J_0(w))^\top J_0(w)$ has top-left block
$I_n + w w^\top$, bottom-right entry $1$, and zero off-diagonal last-row and last-column entries. -/
theorem transpose_mul_boundaryNormalJacobian (w : EuclideanSpace ℝ (Fin n)) :
    (boundaryNormalJacobian w)ᵀ * boundaryNormalJacobian w =
      Matrix.of fun i j ↦
        Fin.lastCases (Fin.lastCases (1 : ℝ) (fun _ ↦ 0) i)
          (fun k ↦ Fin.lastCases (0 : ℝ)
            (fun r ↦ (if r = k then (1 : ℝ) else 0) + w r * w k) i) j := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simp only [Matrix.transpose_apply, boundaryNormalJacobian, Matrix.of_apply,
      Fin.lastCases_last, Fin.lastCases_castSucc, neg_mul_neg]
    have hsum : ∑ l : Fin n,
        (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ * w l * ((Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ * w l) =
        ((Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) ^ 2 * ‖w‖ ^ 2 := by
      rw [← sum_mul_const_mul_eq_norm_sq]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum, show ((Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) ^ 2 * ‖w‖ ^ 2 +
        (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ =
        ((Real.sqrt (1 + ‖w‖ ^ 2)) ^ 2)⁻¹ * (1 + ‖w‖ ^ 2) by ring,
      Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  · simp [boundaryNormalJacobian]; ring
  · simp [boundaryNormalJacobian]
  · simp [boundaryNormalJacobian, eq_comm]

end BoundaryJacobian

/-! ### Section 5: Convex Bi-Lipschitz Inversion Criterion and Slit-Annulus Counterexample -/

section ConvexBiLipschitz
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Convex anti-Lipschitz criterion**: if $\psi : E \to F$ has left inverse $\psi_{\mathrm{inv}}$
on $B$ with $\psi(B)$ **convex**, $\psi_{\mathrm{inv}}$ differentiable on $\psi(B)$, and
$\|D\psi_{\mathrm{inv}}(y)\| \le M_2$ on $\psi(B)$, then $\psi_{\mathrm{inv}}$ is $M_2$-Lipschitz
on $\psi(B)$ and $\psi$ is $M_2$-anti-Lipschitz on $B$. -/
theorem antilipschitzOnWith_of_fderiv_inv_bound {ψ : E → F} {ψ_inv : F → E} {B : Set E}
    {M₂ : ℝ≥0} (hconv_img : Convex ℝ (ψ '' B)) (hleft : Set.LeftInvOn ψ_inv ψ B)
    (hdiff_inv : ∀ y ∈ ψ '' B, DifferentiableAt ℝ ψ_inv y)
    (hbound_inv : ∀ y ∈ ψ '' B, ‖fderiv ℝ ψ_inv y‖ ≤ M₂) :
    LipschitzOnWith M₂ ψ_inv (ψ '' B) ∧
      ∀ x₁ ∈ B, ∀ x₂ ∈ B, dist x₁ x₂ ≤ M₂ * dist (ψ x₁) (ψ x₂) := by
  have hlip : LipschitzOnWith M₂ ψ_inv (ψ '' B) :=
    hconv_img.lipschitzOnWith_of_nnNorm_fderiv_le hdiff_inv fun y hy ↦
      by simpa only [← NNReal.coe_le_coe, coe_nnNorm] using hbound_inv y hy
  refine ⟨hlip, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have h := hlip.dist_le_mul (ψ x₁) (mem_image_of_mem ψ hx₁) (ψ x₂) (mem_image_of_mem ψ hx₂)
  rwa [hleft hx₁, hleft hx₂] at h

/-- **Convex bi-Lipschitz inversion criterion**: if both $B$ and $\psi(B)$ are convex,
$\|D\psi\| \le M_1$ on $B$, and $\|D\psi_{\mathrm{inv}}\| \le M_2$ on $\psi(B)$, then $\psi$ is
bi-Lipschitz on $B$ with constants $(M_1, M_2)$. -/
theorem bilipschitz_of_fderiv_bounds {ψ : E → F} {ψ_inv : F → E} {B : Set E} {M₁ M₂ : ℝ≥0}
    (hconv : Convex ℝ B) (hconv_img : Convex ℝ (ψ '' B)) (hleft : Set.LeftInvOn ψ_inv ψ B)
    (hdiff : ∀ x ∈ B, DifferentiableAt ℝ ψ x) (hbound : ∀ x ∈ B, ‖fderiv ℝ ψ x‖ ≤ M₁)
    (hdiff_inv : ∀ y ∈ ψ '' B, DifferentiableAt ℝ ψ_inv y)
    (hbound_inv : ∀ y ∈ ψ '' B, ‖fderiv ℝ ψ_inv y‖ ≤ M₂) :
    LipschitzOnWith M₁ ψ B ∧ LipschitzOnWith M₂ ψ_inv (ψ '' B) ∧
      ∀ x₁ ∈ B, ∀ x₂ ∈ B,
        dist x₁ x₂ ≤ M₂ * dist (ψ x₁) (ψ x₂) ∧ dist (ψ x₁) (ψ x₂) ≤ M₁ * dist x₁ x₂ := by
  have hlip₁ : LipschitzOnWith M₁ ψ B :=
    hconv.lipschitzOnWith_of_nnNorm_fderiv_le hdiff fun x hx ↦
      by simpa only [← NNReal.coe_le_coe, coe_nnNorm] using hbound x hx
  obtain ⟨hlip₂, hanti⟩ :=
    antilipschitzOnWith_of_fderiv_inv_bound hconv_img hleft hdiff_inv hbound_inv
  exact ⟨hlip₁, hlip₂, fun x₁ hx₁ x₂ hx₂ ↦ ⟨hanti x₁ hx₁ x₂ hx₂, hlip₁.dist_le_mul x₁ hx₁ x₂ hx₂⟩⟩

/-- **Sharpness counterexample (polar slit-annulus)**: on the **open, connected, convex** rectangle
$B = (1, 2) \times (-\pi, \pi) \subset \mathbb{C}$, $\psi(z) = e^z$ is a $C^\infty$ bijection onto
the slit annulus $\psi(B)$ with $\|D\psi\| \le e^2$ and $\|D\psi^{-1}\| \le e^{-1}$, yet
$\psi^{-1} = \log$ fails to be Lipschitz on $\psi(B)$ for **any** $K \ge 0$. -/
theorem not_lipschitzOn_polar_inv_on_slit_annulus :
    ∃ (B : Set ℂ) (ψ ψ_inv : ℂ → ℂ),
      IsOpen B ∧ IsConnected B ∧ Convex ℝ B ∧
      Set.BijOn ψ B (ψ '' B) ∧ Set.LeftInvOn ψ_inv ψ B ∧ Set.RightInvOn ψ_inv ψ (ψ '' B) ∧
      (∀ z ∈ B, DifferentiableAt ℝ ψ z ∧ ‖fderiv ℝ ψ z‖ ≤ Real.exp 2) ∧
      (∀ w ∈ ψ '' B, DifferentiableAt ℝ ψ_inv w ∧ ‖fderiv ℝ ψ_inv w‖ ≤ Real.exp (-1)) ∧
      (∀ K : ℝ≥0, ¬ LipschitzOnWith K ψ_inv (ψ '' B)) := by
  let B : Set ℂ := {z : ℂ | z.re ∈ Set.Ioo (1 : ℝ) 2 ∧ z.im ∈ Set.Ioo (-Real.pi) Real.pi}
  have hconv : Convex ℝ B :=
    ((convex_Ioo (1 : ℝ) 2).linear_preimage Complex.reLm).inter
      ((convex_Ioo (-Real.pi) Real.pi).linear_preimage Complex.imLm)
  refine ⟨B, Complex.exp, Complex.log,
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im),
    hconv.isConnected ⟨⟨3 / 2, 0⟩, by constructor <;> norm_num [Real.pi_pos]⟩, hconv,
    ⟨mapsTo_image _ B, fun z₁ hz₁ z₂ hz₂ heq ↦ by
      rw [← Complex.log_exp hz₁.2.1 hz₁.2.2.le, ← Complex.log_exp hz₂.2.1 hz₂.2.2.le, heq],
      surjOn_image _ B⟩,
    fun z hz ↦ Complex.log_exp hz.2.1 hz.2.2.le,
    fun _ ⟨z, _, hz⟩ ↦ hz ▸ Complex.exp_log (Complex.exp_ne_zero z), ?_, ?_, ?_⟩
  · intro z hz
    have hf := (Complex.hasDerivAt_exp z).complexToReal_fderiv
    refine ⟨hf.differentiableAt, ?_⟩; rw [hf.fderiv]
    refine (norm_smul_le _ _).trans ?_
    rw [Complex.norm_exp]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)).trans
      (by rw [mul_one]; exact Real.exp_le_exp.mpr hz.1.2.le)
  · rintro w ⟨z, hz, rfl⟩
    have hslit : Complex.exp z ∈ Complex.slitPlane := by
      rw [Complex.exp_mem_slitPlane,
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hz.2.1, by linarith [hz.2.2]⟩]
      exact hz.2.2.ne
    have hf := (Complex.hasStrictFDerivAt_log_real hslit).hasFDerivAt
    refine ⟨hf.differentiableAt, ?_⟩; rw [hf.fderiv]
    refine (norm_smul_le _ _).trans ?_
    rw [norm_inv, Complex.norm_exp, ← Real.exp_neg]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)).trans
      (by rw [mul_one]; exact Real.exp_le_exp.mpr (by linarith [hz.1.1]))
  · intro K hK
    set cK : ℝ := 1 / (4 * ((K : ℝ) + 1) * Real.exp (3 / 2))
    set ε : ℝ := min (Real.pi / 2) cK
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    set z₁ : ℂ := ⟨3 / 2, Real.pi - ε⟩; set z₂ : ℂ := ⟨3 / 2, -(Real.pi - ε)⟩
    have hz₁ : z₁ ∈ B := ⟨by constructor <;> norm_num,
      by constructor <;> linarith [Real.pi_pos, min_le_left (Real.pi / 2) cK]⟩
    have hz₂ : z₂ ∈ B := ⟨by constructor <;> norm_num,
      by constructor <;> linarith [Real.pi_pos, min_le_left (Real.pi / 2) cK]⟩
    have hlip := hK.dist_le_mul (Complex.exp z₁) (mem_image_of_mem _ hz₁)
      (Complex.exp z₂) (mem_image_of_mem _ hz₂)
    rw [Complex.log_exp hz₁.2.1 hz₁.2.2.le, Complex.log_exp hz₂.2.1 hz₂.2.2.le] at hlip
    have hdist_z : dist z₁ z₂ = 2 * (Real.pi - ε) := by
      have hsub : z₁ - z₂ = Complex.ofReal (2 * (Real.pi - ε)) * Complex.I := by
        apply Complex.ext <;> simp [z₁, z₂]; ring
      rw [Complex.dist_eq, hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_of_pos (by linarith [Real.pi_pos, min_le_left (Real.pi / 2) cK])]
    have hdist_exp : dist (Complex.exp z₁) (Complex.exp z₂) ≤ 2 * Real.exp (3 / 2) * ε := by
      have hdiff : Complex.exp z₁ - Complex.exp z₂ =
          Complex.ofReal (2 * Real.exp (3 / 2) * Real.sin ε) * Complex.I := by
        apply Complex.ext
        · rw [Complex.sub_re, Complex.exp_re, Complex.exp_re]
          simp only [z₁, z₂, Real.cos_neg, sub_self, Complex.mul_re, Complex.ofReal_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one]
        · rw [Complex.sub_im, Complex.exp_im, Complex.exp_im]
          simp only [z₁, z₂, Real.sin_neg, Real.sin_pi_sub, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
          ring
      rw [Complex.dist_eq, hdiff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs.trans (by rw [abs_of_pos hε_pos]))
        (by positivity)
    have hupper : (K : ℝ) * dist (Complex.exp z₁) (Complex.exp z₂) ≤ 1 / 2 := by
      have hε_le : ε ≤ cK := min_le_right _ _
      calc (K : ℝ) * dist (Complex.exp z₁) (Complex.exp z₂)
          ≤ (K : ℝ) * (2 * Real.exp (3 / 2) * cK) := by gcongr; exact hdist_exp.trans (by gcongr)
        _ = (K : ℝ) / (2 * ((K : ℝ) + 1)) := by
            have hne : Real.exp (3 / 2) ≠ 0 := (Real.exp_pos _).ne'
            have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
            dsimp [cK]; field_simp; ring
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith [Real.pi_gt_three, min_le_left (Real.pi / 2) cK]

end ConvexBiLipschitz

end TauCeti.PDE

