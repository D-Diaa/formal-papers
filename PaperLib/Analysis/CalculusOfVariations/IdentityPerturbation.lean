/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.ShapeDerivative
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.Jacobian

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Perturbation of the Identity, Pullback Bounds, and Rellich--Kaltenbacher--Peichl Calculus

This module develops arbitrary-dimensional ($d \in \mathbb{N}$) perturbation-of-identity
shape-calculus infrastructure on `EuclideanSpace ℝ (Fin d)` together with general $d$-dimensional
Jacobi / Neumann-series differentiation, sharp $L^2$ and $H^1$-gradient pullback bounds under
domain-preserving $C^1$ diffeomorphisms, and the general $d$-dimensional shape-strain tensor and
Rellich--Kaltenbacher--Peichl integration-by-parts identity on Gauss--Green boundary domains:

1. **Perturbation of identity maps & global invertibility**: `Calculus.identityPerturb`
   ($F_\tau(x) = x + \tau\,\Theta(x)$), Fréchet derivative $DF_\tau(x) = I + \tau\,D\Theta(x)$,
   global Banach-contraction bijection `Calculus.identityPerturbEquiv` and homeomorphism
   `Calculus.identityPerturbHomeomorph` whenever $\Theta$ is globally $M$-Lipschitz and
   $|\tau| M < 1$, explicit bi-Lipschitz estimates, domain preservation
   ($\Theta|_{\Omega^c} = 0 \implies F_\tau(\Omega) = \Omega$ and $F_\tau^{-1}(\Omega) = \Omega$),
   and $C^n$ global diffeomorphism regularity ($n \ge 1$).
2. **General $d$-dimensional Jacobi & Neumann-series matrix calculus**:
   general $d \times d$ Jacobian derivative $\left.\frac{\mathrm{d}}{\mathrm{d}\tau}\right|_{\tau=0}
   \det(I + \tau A) = \mathrm{tr}(A)$ (bridged to `MeasureTheory.fderivDivergence`),
   inverse and inverse-transpose derivatives
   $\left.\frac{\mathrm{d}}{\mathrm{d}\tau}\right|_{\tau=0} (I + \tau A)^{-1} = -A$ and
   $\left.\frac{\mathrm{d}}{\mathrm{d}\tau}\right|_{\tau=0}
   ((I + \tau A)^{-1})^{\mathsf{T}} = -A^{\mathsf{T}}$, pulled-back diffusion matrix derivative
   $\left.\frac{\mathrm{d}}{\mathrm{d}\tau}\right|_{\tau=0}
   \det(I + \tau A)\,(I + \tau A)^{-1}(I + \tau A)^{-\mathsf{T}} =
   \mathrm{tr}(A) I - A - A^{\mathsf{T}}$, and uniform order-$|\tau|$ error bounds on
   $\det(DF_\tau(x))$, $(DF_\tau(x))^{-1}$, and $A_\tau(x) = ((DF_\tau(x))^{-1})^\dagger$.
3. **Sharp pullback and change-of-variables bounds**: $L^2$ change-of-variables identity and
   norm equivalence, chain-rule gradient formula $\nabla(v \circ F)(x) =
   (DF(x))^\dagger \nabla v(F(x))$, and the sharp $L^2$-gradient pullback inequality with constant
   $(1 + \tau_0 M) / \sqrt{\alpha_0}$ together with its symmetric inverse-pullback counterpart.
4. **General $d$-dimensional shape-strain tensor & Rellich--Kaltenbacher--Peichl identity**:
   `Matrix.shapeStrainMatrix` ($S(A) = \mathrm{tr}(A) I - A - A^{\mathsf{T}}$), bridge to
   `Matrix.shapePerturbTension`, the pointwise divergence identity for
   `MeasureTheory.rellichFluxField`, and the global integral identity on any
   `MeasureTheory.IsGaussGreenBoundaryDomain Ω D`, together with concrete non-vacuity and sharpness
   witnesses.

## Main declarations

* `Calculus.identityPerturb`, `Calculus.fderiv_identityPerturb`,
  `Calculus.identityPerturbEquiv`, `Calculus.identityPerturbHomeomorph`,
  `Calculus.identityPerturb_image_eq_of_eqOn_compl`, `Calculus.contDiff_identityPerturb_symm`.
* `Matrix.shapeStrainMatrix`, `Matrix.frobInner_shapePerturbTension_eq_inner_shapeStrainMatrix`,
  `Matrix.hasDerivAt_det_shapePerturb_zero_general`,
  `Matrix.hasDerivAt_inv_shapePerturb_zero`,
  `Matrix.hasDerivAt_transpose_inv_shapePerturb_zero`,
  `Matrix.hasDerivAt_det_smul_inv_mul_transpose_inv_shapePerturb_zero`.
* `Calculus.det_fderiv_identityPerturb_ge_pow`,
  `Calculus.abs_det_fderiv_identityPerturb_sub_one_le`,
  `Calculus.norm_inverse_fderiv_identityPerturb_sub_id_le`,
  `Calculus.norm_adjoint_inverse_fderiv_identityPerturb_sub_id_le`,
  `Calculus.hasDerivAt_det_fderiv_identityPerturb_zero`.
* `MeasureTheory.setIntegral_sq_norm_comp_le_of_diffeo`,
  `MeasureTheory.sqrt_setIntegral_sq_norm_comp_le_of_diffeo`,
  `MeasureTheory.gradient_comp_eq_adjoint_fderiv`,
  `MeasureTheory.sqrt_setIntegral_sq_norm_gradient_comp_le_of_diffeo`,
  `MeasureTheory.sqrt_setIntegral_sq_norm_gradient_comp_identityPerturb_le`,
  `MeasureTheory.sqrt_setIntegral_sq_norm_gradient_comp_identityPerturb_symm_le`.
* `MeasureTheory.rellichFluxField`, `MeasureTheory.fderivDivergence_rellichFluxField`,
  `MeasureTheory.setIntegral_inner_shapeStrainMatrix_gradient_eq`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Gradient InnerProductSpace Laplacian Matrix NNReal Topology

/-! ### Section 1: Perturbation of the identity and global diffeomorphism API -/

namespace Calculus

section IdentityPerturbBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Perturbation of the identity map $F_\tau(x) = x + \tau\,\Theta(x)$ on a real normed space. -/
def identityPerturb (Θ : E → E) (τ : ℝ) (x : E) : E :=
  x + τ • Θ x

/-- Definitional formula for `Calculus.identityPerturb`. -/
lemma identityPerturb_def (Θ : E → E) (τ : ℝ) (x : E) :
    identityPerturb Θ τ x = x + τ • Θ x := rfl

@[simp, grind =] lemma identityPerturb_zero (Θ : E → E) (x : E) :
    identityPerturb Θ 0 x = x := by
  simp [identityPerturb_def]

@[simp, grind =] lemma identityPerturb_zero_field (τ : ℝ) (x : E) :
    identityPerturb (0 : E → E) τ x = x := by
  simp [identityPerturb_def]

@[simp, grind =] lemma identityPerturb_sub_self (Θ : E → E) (τ : ℝ) (x : E) :
    identityPerturb Θ τ x - x = τ • Θ x := by
  simp [identityPerturb_def]

/-- Pointwise displacement norm $\|F_\tau(x) - x\| = |\tau|\,\|\Theta(x)\|$. -/
lemma norm_identityPerturb_sub_self (Θ : E → E) (τ : ℝ) (x : E) :
    ‖identityPerturb Θ τ x - x‖ = |τ| * ‖Θ x‖ := by
  rw [identityPerturb_sub_self, norm_smul, Real.norm_eq_abs]

/-- Continuity of $x \mapsto F_\tau(x)$ when $\Theta$ is continuous. -/
theorem continuous_identityPerturb {Θ : E → E} (hΘ : Continuous Θ) (τ : ℝ) :
    Continuous (identityPerturb Θ τ) :=
  continuous_id.add (continuous_const.smul hΘ)

/-- $C^n$-regularity of $x \mapsto F_\tau(x)$ when $\Theta$ is $C^n$. -/
theorem contDiff_identityPerturb {n : WithTop ℕ∞} {Θ : E → E} (hΘ : ContDiff ℝ n Θ) (τ : ℝ) :
    ContDiff ℝ n (identityPerturb Θ τ) :=
  contDiff_id.add (contDiff_const.smul hΘ)

/-- Fréchet derivative of $F_\tau$ at a point $x$ where $\Theta$ has Fréchet derivative $L$. -/
theorem hasFDerivAt_identityPerturb {Θ : E → E} {L : E →L[ℝ] E} {x : E}
    (hΘ : HasFDerivAt Θ L x) (τ : ℝ) :
    HasFDerivAt (identityPerturb Θ τ) (ContinuousLinearMap.id ℝ E + τ • L) x :=
  (hasFDerivAt_id x).add (hΘ.const_smul τ)

/-- Exact Fréchet derivative formula $DF_\tau(x) = I + \tau\,D\Theta(x)$. -/
theorem fderiv_identityPerturb {Θ : E → E} {x : E} (hΘ : DifferentiableAt ℝ Θ x) (τ : ℝ) :
    fderiv ℝ (identityPerturb Θ τ) x = ContinuousLinearMap.id ℝ E + τ • fderiv ℝ Θ x :=
  (hasFDerivAt_identityPerturb hΘ.hasFDerivAt τ).fderiv

/-- Curve derivative $\left.\frac{\mathrm{d}}{\mathrm{d}\tau}\right|_{\tau=0} F_\tau(x) =
\Theta(x)$ at fixed $x$. -/
theorem hasDerivAt_identityPerturb_zero (Θ : E → E) (x : E) :
    HasDerivAt (fun τ : ℝ ↦ identityPerturb Θ τ x) (Θ x) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const (Θ x)).const_add x
  rwa [one_smul] at h

/-- Curve derivative $\left.\frac{\mathrm{d}}{\mathrm{d}\tau}\right|_{\tau=0} DF_\tau(x) =
D\Theta(x)$. -/
theorem hasDerivAt_fderiv_identityPerturb_zero {Θ : E → E} {x : E}
    (hΘ : DifferentiableAt ℝ Θ x) :
    HasDerivAt (fun τ : ℝ ↦ fderiv ℝ (identityPerturb Θ τ) x) (fderiv ℝ Θ x) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ Θ x)).const_add
    (ContinuousLinearMap.id ℝ E)
  rw [one_smul] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ fderiv_identityPerturb hΘ τ)

/-- Two-sided bi-Lipschitz estimate for $F_\tau$ when $\Theta$ is globally $M$-Lipschitz:
$(1 - |\tau| M)\|x - y\| \le \|F_\tau(x) - F_\tau(y)\| \le (1 + |\tau| M)\|x - y\|$. -/
theorem bilipschitz_identityPerturb {Θ : E → E} {M : ℝ}
    (hΘ : ∀ x y : E, ‖Θ x - Θ y‖ ≤ M * ‖x - y‖) (τ : ℝ) (x y : E) :
    (1 - |τ| * M) * ‖x - y‖ ≤ ‖identityPerturb Θ τ x - identityPerturb Θ τ y‖ ∧
      ‖identityPerturb Θ τ x - identityPerturb Θ τ y‖ ≤ (1 + |τ| * M) * ‖x - y‖ := by
  have hdiff : identityPerturb Θ τ x - identityPerturb Θ τ y = (x - y) + τ • (Θ x - Θ y) := by
    simp only [identityPerturb_def, smul_sub]; abel
  have hlip : ‖τ • (Θ x - Θ y)‖ ≤ (|τ| * M) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hΘ x y) (abs_nonneg τ)
  rw [hdiff]
  constructor
  · have htri := norm_sub_norm_le (x - y) (-(τ • (Θ x - Θ y)))
    simp only [sub_neg_eq_add, norm_neg] at htri
    nlinarith
  · exact (norm_add_le _ _).trans (by nlinarith)

/-- Uniform Lipschitz bound on $\Theta$ from a uniform operator-norm bound on $D\Theta$. -/
theorem norm_sub_le_of_norm_fderiv_le {Θ : E → E} {M : ℝ} (hM : 0 ≤ M)
    (hΘ : Differentiable ℝ Θ) (hbound : ∀ x : E, ‖fderiv ℝ Θ x‖ ≤ M) (x y : E) :
    ‖Θ x - Θ y‖ ≤ M * ‖x - y‖ := by
  let M' : ℝ≥0 := ⟨M, hM⟩
  have hlip : LipschitzWith M' Θ :=
    lipschitzWith_of_nnNorm_fderiv_le hΘ fun z ↦ by
      change ‖fderiv ℝ Θ z‖ ≤ M; exact hbound z
  have hd := hlip.dist_le_mul x y
  rwa [dist_eq_norm, dist_eq_norm] at hd

end IdentityPerturbBasic

section IdentityPerturbGlobalInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Global bijectivity of `Calculus.identityPerturb` via Banach contraction whenever
$|\tau| M < 1$. -/
theorem bijective_identityPerturb {Θ : E → E} {M : ℝ} (hM : 0 ≤ M)
    (hΘ : ∀ x y : E, ‖Θ x - Θ y‖ ≤ M * ‖x - y‖) {τ : ℝ} (hτ : |τ| * M < 1) :
    Function.Bijective (identityPerturb Θ τ) := by
  refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
  · have hlow := (bilipschitz_identityPerturb hΘ τ x₁ x₂).1
    rw [h, sub_self, norm_zero] at hlow
    have h0 : ‖x₁ - x₂‖ ≤ 0 := by nlinarith [sub_pos.mpr hτ, norm_nonneg (x₁ - x₂)]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  · have hc : ContractingWith (⟨|τ| * M, mul_nonneg (abs_nonneg τ) hM⟩ : ℝ≥0)
        (fun x : E ↦ y - τ • Θ x) := by
      refine ⟨by exact_mod_cast hτ, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
      simp only [dist_eq_norm, sub_sub_sub_cancel_left]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
      calc |τ| * ‖Θ x₁ - Θ x₂‖ ≤ |τ| * (M * ‖x₁ - x₂‖) :=
            mul_le_mul_of_nonneg_left (hΘ x₁ x₂) (abs_nonneg τ)
        _ = (⟨|τ| * M, mul_nonneg (abs_nonneg τ) hM⟩ : ℝ≥0) * ‖x₁ - x₂‖ := by simp [mul_assoc]
    refine ⟨hc.fixedPoint (fun x ↦ y - τ • Θ x), ?_⟩
    have hfix : y - τ • Θ (hc.fixedPoint (fun x ↦ y - τ • Θ x)) =
        hc.fixedPoint (fun x ↦ y - τ • Θ x) := hc.fixedPoint_isFixedPt
    exact (eq_add_of_sub_eq hfix).symm

/-- Global bijection $F_\tau : E \simeq E$ for a globally $M$-Lipschitz vector field $\Theta$ on a
real Banach space whenever $|\tau| M < 1$. -/
def identityPerturbEquiv {Θ : E → E} {M : ℝ} (hM : 0 ≤ M)
    (hΘ : ∀ x y : E, ‖Θ x - Θ y‖ ≤ M * ‖x - y‖) {τ : ℝ} (hτ : |τ| * M < 1) :
    E ≃ E :=
  Equiv.ofBijective (identityPerturb Θ τ) (bijective_identityPerturb hM hΘ hτ)

@[simp, grind =] lemma identityPerturbEquiv_apply {Θ : E → E} {M : ℝ} (hM : 0 ≤ M)
    (hΘ : ∀ x y : E, ‖Θ x - Θ y‖ ≤ M * ‖x - y‖) {τ : ℝ} (hτ : |τ| * M < 1) (x : E) :
    identityPerturbEquiv hM hΘ hτ x = identityPerturb Θ τ x := rfl

/-- Global injectivity of `Calculus.identityPerturb` whenever $|\tau| M < 1$. -/
theorem injective_identityPerturb {Θ : E → E} {M : ℝ} (hM : 0 ≤ M)
    (hΘ : ∀ x y : E, ‖Θ x - Θ y‖ ≤ M * ‖x - y‖) {τ : ℝ} (hτ : |τ| * M < 1) :
    Function.Injective (identityPerturb Θ τ) :=
  (bijective_identityPerturb hM hΘ hτ).1

/-- Explicit Lipschitz bound for the global inverse $F_\tau^{-1}$:
$\|F_\tau^{-1}(y) - F_\tau^{-1}(z)\| \le (1 - |\tau| M)^{-1} \|y - z\|$. -/
theorem norm_identityPerturbEquiv_symm_sub_le {Θ : E → E} {M : ℝ} (hM : 0 ≤ M)
    (hΘ : ∀ x y : E, ‖Θ x - Θ y‖ ≤ M * ‖x - y‖) {τ : ℝ} (hτ : |τ| * M < 1) (y z : E) :
    ‖(identityPerturbEquiv hM hΘ hτ).symm y - (identityPerturbEquiv hM hΘ hτ).symm z‖ ≤
      (1 - |τ| * M)⁻¹ * ‖y - z‖ := by
  let e := identityPerturbEquiv hM hΘ hτ
  have hpos : 0 < 1 - |τ| * M := sub_pos.mpr hτ
  have hlow := (bilipschitz_identityPerturb hΘ τ (e.symm y) (e.symm z)).1
  have hfy : identityPerturb Θ τ (e.symm y) = y := e.apply_symm_apply y
  have hfz : identityPerturb Θ τ (e.symm z) = z := e.apply_symm_apply z
  rw [hfy, hfz] at hlow
  calc ‖e.symm y - e.symm z‖
      = (1 - |τ| * M)⁻¹ * ((1 - |τ| * M) * ‖e.symm y - e.symm z‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ (1 - |τ| * M)⁻¹ * ‖y - z‖ :=
        mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hpos.le)

/-- Uniform displacement bound for the global inverse $F_\tau^{-1}$:
$\|F_\tau^{-1}(y) - y\| \le |\tau| (1 - |\tau| M)^{-1} \|\Theta(y)\|$. -/
theorem norm_identityPerturbEquiv_symm_sub_self_le {Θ : E → E} {M : ℝ} (hM : 0 ≤ M)
    (hΘ : ∀ x y : E, ‖Θ x - Θ y‖ ≤ M * ‖x - y‖) {τ : ℝ} (hτ : |τ| * M < 1) (y : E) :
    ‖(identityPerturbEquiv hM hΘ hτ).symm y - y‖ ≤ |τ| * (1 - |τ| * M)⁻¹ * ‖Θ y‖ := by
  let e := identityPerturbEquiv hM hΘ hτ
  have h1 := norm_identityPerturbEquiv_symm_sub_le hM hΘ hτ y (e y)
  rw [e.symm_apply_apply] at h1
  have hsub : ‖y - e y‖ = |τ| * ‖Θ y‖ := by
    rw [norm_sub_rev, identityPerturbEquiv_apply, norm_identityPerturb_sub_self]
  rw [hsub] at h1
  calc ‖e.symm y - y‖ ≤ (1 - |τ| * M)⁻¹ * (|τ| * ‖Θ y‖) := h1
    _ = |τ| * (1 - |τ| * M)⁻¹ * ‖Θ y‖ := by ring

/-- Uniform inverse displacement bound under a uniform bound $\|\Theta(y)\| \le B$. -/
theorem norm_identityPerturbEquiv_symm_sub_self_le_const {Θ : E → E} {M B : ℝ} (hM : 0 ≤ M)
    (hΘ : ∀ x y : E, ‖Θ x - Θ y‖ ≤ M * ‖x - y‖) {τ : ℝ} (hτ : |τ| * M < 1)
    {y : E} (hy : ‖Θ y‖ ≤ B) :
    ‖(identityPerturbEquiv hM hΘ hτ).symm y - y‖ ≤ |τ| * (1 - |τ| * M)⁻¹ * B :=
  (norm_identityPerturbEquiv_symm_sub_self_le hM hΘ hτ y).trans <|
    mul_le_mul_of_nonneg_left hy
      (mul_nonneg (abs_nonneg τ) (inv_nonneg.mpr (sub_pos.mpr hτ).le))

/-- Global homeomorphism $F_\tau : E \simeq_t E$ whenever $\Theta$ is globally $M$-Lipschitz and
$|\tau| M < 1$. -/
def identityPerturbHomeomorph {Θ : E → E} {M : ℝ} (hM : 0 ≤ M)
    (hΘ : ∀ x y : E, ‖Θ x - Θ y‖ ≤ M * ‖x - y‖) {τ : ℝ} (hτ : |τ| * M < 1) :
    E ≃ₜ E where
  toEquiv := identityPerturbEquiv hM hΘ hτ
  continuous_toFun := by
    have hK : 0 ≤ 1 + |τ| * M := add_nonneg zero_le_one (mul_nonneg (abs_nonneg τ) hM)
    refine (LipschitzWith.of_dist_le_mul (K := (⟨1 + |τ| * M, hK⟩ : ℝ≥0)) fun x y ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    exact (bilipschitz_identityPerturb hΘ τ x y).2
  continuous_invFun := by
    have hpos : 0 < 1 - |τ| * M := sub_pos.mpr hτ
    refine (LipschitzWith.of_dist_le_mul (K := (⟨(1 - |τ| * M)⁻¹, inv_nonneg.mpr hpos.le⟩ : ℝ≥0))
      fun y z ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_identityPerturbEquiv_symm_sub_le hM hΘ hτ y z

@[simp, grind =] lemma identityPerturbHomeomorph_apply {Θ : E → E} {M : ℝ} (hM : 0 ≤ M)
    (hΘ : ∀ x y : E, ‖Θ x - Θ y‖ ≤ M * ‖x - y‖) {τ : ℝ} (hτ : |τ| * M < 1) (x : E) :
    identityPerturbHomeomorph hM hΘ hτ x = identityPerturb Θ τ x := rfl

@[simp, grind =] lemma identityPerturbHomeomorph_toEquiv {Θ : E → E} {M : ℝ} (hM : 0 ≤ M)
    (hΘ : ∀ x y : E, ‖Θ x - Θ y‖ ≤ M * ‖x - y‖) {τ : ℝ} (hτ : |τ| * M < 1) :
    (identityPerturbHomeomorph hM hΘ hτ).toEquiv = identityPerturbEquiv hM hΘ hτ := rfl

/-- **Domain preservation for $F_\tau$**: if $\Theta$ vanishes on $\Omega^c$ and $|\tau| M < 1$,
then $F_\tau$ fixes $\Omega^c$ pointwise and maps $\Omega$ bijectively onto $\Omega$. -/
theorem identityPerturb_image_eq_of_eqOn_compl {Θ : E → E} {M : ℝ} (hM : 0 ≤ M)
    (hΘ : ∀ x y : E, ‖Θ x - Θ y‖ ≤ M * ‖x - y‖) {τ : ℝ} (hτ : |τ| * M < 1)
    {Ω : Set E} (hcompl : ∀ x ∈ Ωᶜ, Θ x = 0) :
    identityPerturb Θ τ '' Ω = Ω := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_contra hy
    have hfix : identityPerturb Θ τ (identityPerturb Θ τ x) = identityPerturb Θ τ x := by
      rw [identityPerturb_def, hcompl _ hy, smul_zero, add_zero]
    exact hy ((injective_identityPerturb hM hΘ hτ hfix).symm ▸ hx)
  · intro hy
    refine ⟨(identityPerturbEquiv hM hΘ hτ).symm y, ?_,
      (identityPerturbEquiv hM hΘ hτ).apply_symm_apply y⟩
    by_contra hx
    have hfix : identityPerturb Θ τ ((identityPerturbEquiv hM hΘ hτ).symm y) =
        (identityPerturbEquiv hM hΘ hτ).symm y := by
      rw [identityPerturb_def, hcompl _ hx, smul_zero, add_zero]
    exact hx ((((identityPerturbEquiv hM hΘ hτ).apply_symm_apply y).symm.trans hfix) ▸ hy)

/-- **Domain preservation for $F_\tau^{-1}$**: if $\Theta$ vanishes on $\Omega^c$ and
$|\tau| M < 1$, then $F_\tau^{-1}(\Omega) = \Omega$. -/
theorem identityPerturbEquiv_symm_image_eq_of_eqOn_compl {Θ : E → E} {M : ℝ} (hM : 0 ≤ M)
    (hΘ : ∀ x y : E, ‖Θ x - Θ y‖ ≤ M * ‖x - y‖) {τ : ℝ} (hτ : |τ| * M < 1)
    {Ω : Set E} (hcompl : ∀ x ∈ Ωᶜ, Θ x = 0) :
    (identityPerturbEquiv hM hΘ hτ).symm '' Ω = Ω := by
  let e := identityPerturbEquiv hM hΘ hτ
  have himg : e '' Ω = Ω := identityPerturb_image_eq_of_eqOn_compl hM hΘ hτ hcompl
  calc e.symm '' Ω = e.symm '' (e '' Ω) := by rw [himg]
    _ = Ω := by ext x; simp [e]

/-- Operator-level Neumann invertibility of $DF_\tau(x) = I + \tau\,D\Theta(x)$ whenever
$|\tau|\,\|D\Theta(x)\| < 1$. -/
theorem isInvertible_fderiv_identityPerturb {Θ : E → E} {x : E}
    (hΘ : DifferentiableAt ℝ Θ x) {τ : ℝ} (hτ : |τ| * ‖fderiv ℝ Θ x‖ < 1) :
    (fderiv ℝ (identityPerturb Θ τ) x).IsInvertible := by
  rw [fderiv_identityPerturb hΘ τ]
  refine ContinuousLinearMap.IsInvertible.of_mul_norm_sub_lt
    (A := ContinuousLinearMap.id ℝ E) (M := 1)
    (ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ E)) ?_ ?_
  · rw [show ContinuousLinearMap.id ℝ E = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) from rfl,
      ContinuousLinearMap.inverse_equiv]
    exact ContinuousLinearMap.norm_id_le
  · rw [one_mul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; exact hτ

/-- Uniform operator-norm bound $\|(DF_\tau(x))^{-1}\| \le (1 - |\tau| M)^{-1}$. -/
theorem norm_inverse_fderiv_identityPerturb_le {Θ : E → E} {x : E} {M : ℝ}
    (hΘ : DifferentiableAt ℝ Θ x) (hbound : ‖fderiv ℝ Θ x‖ ≤ M)
    {τ : ℝ} (hτ : |τ| * M < 1) :
    ‖(fderiv ℝ (identityPerturb Θ τ) x).inverse‖ ≤ (1 - |τ| * M)⁻¹ := by
  have hsmall : |τ| * ‖fderiv ℝ Θ x‖ < 1 :=
    (mul_le_mul_of_nonneg_left hbound (abs_nonneg τ)).trans_lt hτ
  have h1 : ‖(fderiv ℝ (identityPerturb Θ τ) x).inverse‖ ≤
      1 / (1 - 1 * ‖fderiv ℝ (identityPerturb Θ τ) x - ContinuousLinearMap.id ℝ E‖) := by
    refine ContinuousLinearMap.IsInvertible.norm_inverse_le_of_mul_norm_sub_lt
      (A := ContinuousLinearMap.id ℝ E) (M := 1)
      (ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ E)) ?_ ?_
    · rw [show ContinuousLinearMap.id ℝ E = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) from rfl,
        ContinuousLinearMap.inverse_equiv]
      exact ContinuousLinearMap.norm_id_le
    · rw [one_mul, fderiv_identityPerturb hΘ τ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact hsmall
  have hsub : ‖fderiv ℝ (identityPerturb Θ τ) x - ContinuousLinearMap.id ℝ E‖ =
      |τ| * ‖fderiv ℝ Θ x‖ := by
    rw [fderiv_identityPerturb hΘ τ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  rw [hsub, one_mul, one_div] at h1
  exact h1.trans (inv_anti₀ (sub_pos.mpr hτ)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hbound (abs_nonneg τ)) 1))

/-- Uniform order-$|\tau|$ error bound:
$\|(DF_\tau(x))^{-1} - I\| \le |\tau| M (1 - |\tau| M)^{-1}$. -/
theorem norm_inverse_fderiv_identityPerturb_sub_id_le {Θ : E → E} {x : E} {M : ℝ}
    (hΘ : DifferentiableAt ℝ Θ x) (hbound : ‖fderiv ℝ Θ x‖ ≤ M)
    {τ : ℝ} (hτ : |τ| * M < 1) :
    ‖(fderiv ℝ (identityPerturb Θ τ) x).inverse - ContinuousLinearMap.id ℝ E‖ ≤
      |τ| * M * (1 - |τ| * M)⁻¹ := by
  have hsmall : |τ| * ‖fderiv ℝ Θ x‖ < 1 :=
    (mul_le_mul_of_nonneg_left hbound (abs_nonneg τ)).trans_lt hτ
  have hinv := isInvertible_fderiv_identityPerturb hΘ hsmall
  have hid : (fderiv ℝ (identityPerturb Θ τ) x).inverse - ContinuousLinearMap.id ℝ E =
      -(τ • ((fderiv ℝ (identityPerturb Θ τ) x).inverse.comp (fderiv ℝ Θ x))) := by
    have hcomp := hinv.inverse_comp_self
    conv_lhs at hcomp => rw [fderiv_identityPerturb hΘ τ]
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.comp_smul] at hcomp
    have hcomp' : (fderiv ℝ (identityPerturb Θ τ) x).inverse +
        τ • ((fderiv ℝ (identityPerturb Θ τ) x).inverse.comp (fderiv ℝ Θ x)) =
        ContinuousLinearMap.id ℝ E := by
      simpa only [fderiv_identityPerturb hΘ τ] using hcomp
    exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, hcomp', sub_self])
  rw [hid, norm_neg, norm_smul, Real.norm_eq_abs]
  have hinv_le := norm_inverse_fderiv_identityPerturb_le hΘ hbound hτ
  calc |τ| * ‖(fderiv ℝ (identityPerturb Θ τ) x).inverse.comp (fderiv ℝ Θ x)‖
      ≤ |τ| * (‖(fderiv ℝ (identityPerturb Θ τ) x).inverse‖ * ‖fderiv ℝ Θ x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (abs_nonneg τ)
    _ ≤ |τ| * ((1 - |τ| * M)⁻¹ * M) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hinv_le hbound (norm_nonneg _) (inv_nonneg.mpr (sub_pos.mpr hτ).le))
          (abs_nonneg τ)
    _ = |τ| * M * (1 - |τ| * M)⁻¹ := by ring

/-- Global Fréchet differentiability of $F_\tau^{-1}$ with exact derivative
$D(F_\tau^{-1})(y) = (DF_\tau(F_\tau^{-1}(y)))^{-1}$. -/
theorem hasFDerivAt_identityPerturbEquiv_symm {Θ : E → E} {M : ℝ} (hM : 0 ≤ M)
    (hΘ : Differentiable ℝ Θ) (hbound : ∀ x : E, ‖fderiv ℝ Θ x‖ ≤ M)
    {τ : ℝ} (hτ : |τ| * M < 1) (y : E) :
    HasFDerivAt (identityPerturbEquiv hM (norm_sub_le_of_norm_fderiv_le hM hΘ hbound) hτ).symm
      (fderiv ℝ (identityPerturb Θ τ)
        ((identityPerturbEquiv hM (norm_sub_le_of_norm_fderiv_le hM hΘ hbound) hτ).symm y)).inverse
      y := by
  let hlip := norm_sub_le_of_norm_fderiv_le hM hΘ hbound
  let e := identityPerturbHomeomorph hM hlip hτ
  let x := e.symm y
  have hsmall : |τ| * ‖fderiv ℝ Θ x‖ < 1 :=
    (mul_le_mul_of_nonneg_left (hbound x) (abs_nonneg τ)).trans_lt hτ
  obtain ⟨L, hL⟩ := isInvertible_fderiv_identityPerturb (hΘ x) hsmall
  have hf : HasFDerivAt (identityPerturb Θ τ) (L : E →L[ℝ] E) x := by
    rw [hL]
    exact (hasFDerivAt_identityPerturb (hΘ x).hasFDerivAt τ).congr_fderiv
      (fderiv_identityPerturb (hΘ x) τ).symm
  have hsymm := hf.of_local_left_inverse e.symm.continuous.continuousAt
    (Filter.Eventually.of_forall fun z ↦ e.apply_symm_apply z)
  have hinv_eq : (fderiv ℝ (identityPerturb Θ τ) x).inverse = (L.symm : E →L[ℝ] E) := by
    rw [← hL, ContinuousLinearMap.inverse_equiv]
  have hsymm_fun : (e.symm : E → E) = (identityPerturbEquiv hM hlip hτ).symm := rfl
  have hx_eq : x = (identityPerturbEquiv hM hlip hτ).symm y := rfl
  rw [← hx_eq, hinv_eq]
  simpa only [hsymm_fun] using hsymm

/-- Global $C^n$-regularity of $F_\tau^{-1}$ ($1 \le n$) when $\Theta \in C^n$ has uniformly bounded
derivative $\|D\Theta(x)\| \le M$ and $|\tau| M < 1$. -/
theorem contDiff_identityPerturb_symm {n : WithTop ℕ∞} {Θ : E → E} {M : ℝ} (hM : 0 ≤ M)
    (hn : 1 ≤ n) (hΘ : ContDiff ℝ n Θ) (hbound : ∀ x : E, ‖fderiv ℝ Θ x‖ ≤ M)
    {τ : ℝ} (hτ : |τ| * M < 1) :
    ContDiff ℝ n
      (identityPerturbEquiv hM
        (norm_sub_le_of_norm_fderiv_le hM (hΘ.differentiable (by positivity)) hbound) hτ).symm := by
  have hn0 : n ≠ 0 := by positivity
  have hΘ_diff : Differentiable ℝ Θ := hΘ.differentiable hn0
  let hlip := norm_sub_le_of_norm_fderiv_le hM hΘ_diff hbound
  let h := identityPerturbHomeomorph hM hlip hτ
  rw [contDiff_iff_contDiffAt]
  intro y
  have hsmall : |τ| * ‖fderiv ℝ Θ (h.symm y)‖ < 1 :=
    (mul_le_mul_of_nonneg_left (hbound (h.symm y)) (abs_nonneg τ)).trans_lt hτ
  obtain ⟨L, hL⟩ := isInvertible_fderiv_identityPerturb (hΘ_diff (h.symm y)) hsmall
  have hF : ContDiffAt ℝ n (identityPerturb Θ τ) (h.symm y) :=
    (contDiff_identityPerturb hΘ τ).contDiffAt
  have hF' : HasFDerivAt (identityPerturb Θ τ) (L : E →L[ℝ] E) (h.symm y) := by
    rw [hL]
    exact (hasFDerivAt_identityPerturb (hΘ_diff (h.symm y)).hasFDerivAt τ).congr_fderiv
      (fderiv_identityPerturb (hΘ_diff (h.symm y)) τ).symm
  have happ : identityPerturb Θ τ (h.symm y) = y := h.apply_symm_apply y
  have hcont_local : ContDiffAt ℝ n (hF.localInverse hF' hn0) y := by
    have h1 := hF.to_localInverse hF' hn0
    rwa [happ] at h1
  refine hcont_local.congr_of_eventuallyEq ?_
  have hev := (hF.hasStrictFDerivAt hF' hn0).localInverse_unique (g := h.symm)
    (Filter.Eventually.of_forall fun x ↦ h.symm_apply_apply x)
  rw [happ] at hev
  exact hev

end IdentityPerturbGlobalInverse

end Calculus

/-! ### Section 2: General $d$-dimensional shape-strain tensor & Jacobi/Neumann calculus -/

namespace Matrix

section ShapeStrain

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- General $n \times n$ first-order shape-strain (Piola/Eshelby) matrix
$S(A) = \mathrm{tr}(A)\,I_n - A - A^{\mathsf{T}}$. -/
def shapeStrainMatrix (A : Matrix n n ℝ) : Matrix n n ℝ :=
  A.trace • (1 : Matrix n n ℝ) - A - Aᵀ

/-- Definitional formula for `Matrix.shapeStrainMatrix`. -/
lemma shapeStrainMatrix_def (A : Matrix n n ℝ) :
    shapeStrainMatrix A = A.trace • (1 : Matrix n n ℝ) - A - Aᵀ := rfl

@[simp, grind =] lemma shapeStrainMatrix_apply (A : Matrix n n ℝ) (i j : n) :
    shapeStrainMatrix A i j = A.trace * (1 : Matrix n n ℝ) i j - A i j - A j i := rfl

@[simp, grind =] lemma shapeStrainMatrix_zero :
    shapeStrainMatrix (0 : Matrix n n ℝ) = 0 := by
  ext i j; simp

/-- `Matrix.shapeStrainMatrix` is always symmetric: $S(A)^{\mathsf{T}} = S(A)$. -/
theorem isSymm_shapeStrainMatrix (A : Matrix n n ℝ) :
    (shapeStrainMatrix A).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, shapeStrainMatrix_apply, Matrix.one_apply, eq_comm]
  ring

/-- Bridge between `Matrix.shapePerturbTension` and `Matrix.shapeStrainMatrix`:
$\langle \mathcal{T}_{\mathrm{diff}}(\nu, g_u, g_p), A \rangle_{\mathrm{F}} =
\nu \langle S(A)\, g_u, g_p \rangle$. -/
theorem frobInner_shapePerturbTension_eq_inner_shapeStrainMatrix (ν : ℝ)
    (g_u g_p : EuclideanSpace ℝ n) (A : Matrix n n ℝ) :
    frobInner (shapePerturbTension ν g_u g_p) A =
      ν * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (shapeStrainMatrix A) g_u, g_p⟫_ℝ := by
  have hR : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (shapeStrainMatrix A) g_u, g_p⟫_ℝ =
      g_p.ofLp ⬝ᵥ (shapeStrainMatrix A *ᵥ g_u.ofLp) := by
    rw [real_inner_comm]
    exact Matrix.inner_toEuclideanCLM (shapeStrainMatrix A) g_p g_u
  rw [frobInner_shapePerturbTension, hR]
  simp only [shapeStrainMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, Matrix.mulVec_transpose]
  rw [dotProduct_comm g_p.ofLp g_u.ofLp, dotProduct_comm g_p.ofLp (g_u.ofLp ᵥ* A),
    ← Matrix.dotProduct_mulVec]
  ring

/-- Adjoint-operator form of `Matrix.shapeStrainMatrix`:
$\langle S(A)\, u, v \rangle = \mathrm{tr}(A)\langle u, v \rangle - \langle A u, v \rangle -
\langle u, A v \rangle$. -/
theorem inner_toEuclideanCLM_shapeStrainMatrix (A : Matrix n n ℝ)
    (u v : EuclideanSpace ℝ n) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (shapeStrainMatrix A) u, v⟫_ℝ =
      A.trace * ⟪u, v⟫_ℝ - ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A u, v⟫_ℝ -
        ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫_ℝ := by
  have h1 := frobInner_shapePerturbTension_eq_inner_shapeStrainMatrix 1 u v A
  rw [one_mul, frobInner_shapePerturbTension, one_mul] at h1
  have hAu : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A u, v⟫_ℝ = v.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
    rw [real_inner_comm]; exact Matrix.inner_toEuclideanCLM A v u
  have hAv : ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) :=
    Matrix.inner_toEuclideanCLM A u v
  rw [← h1, hAu, hAv]
  ring

end ShapeStrain

section GeneralJacobiNeumann

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

/-- **General $n \times n$ Jacobi formula** for `Matrix.shapePerturb`:
$\left.\frac{\mathrm{d}}{\mathrm{d}\tau}\right|_{\tau=0} \det(I + \tau A) = \mathrm{tr}(A)$. -/
theorem hasDerivAt_det_shapePerturb_zero_general (A : Matrix n n ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (shapePerturb τ A).det) A.trace 0 := by
  simpa only [shapePerturb_def] using Matrix.hasDerivAt_det_one_add_smul A

/-- **General $n \times n$ Neumann-series inverse derivative** at $\tau = 0$:
$\left.\frac{\mathrm{d}}{\mathrm{d}\tau}\right|_{\tau=0} (I + \tau A)^{-1} = -A$. -/
theorem hasDerivAt_inv_shapePerturb_zero (A : Matrix n n ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (shapePerturb τ A)⁻¹) (-A) 0 := by
  have hcurve : HasDerivAt (fun τ : ℝ ↦ shapePerturb τ A) A 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const A).const_add (1 : Matrix n n ℝ)
    rwa [one_smul] at h
  have hring : HasFDerivAt (@Ring.inverse (Matrix n n ℝ) _)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) (1 : Matrix n n ℝ) 1) 1 := by
    simpa using hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (Matrix n n ℝ)ˣ)
  have hcomp := hring.comp_hasDerivAt_of_eq (0 : ℝ) hcurve (shapePerturb_zero A).symm
  have hval : (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) 1 1) A = -A := by simp
  rw [hval] at hcomp
  exact hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ Matrix.nonsing_inv_eq_ringInverse (shapePerturb τ A))

/-- **General $n \times n$ inverse-transpose derivative** at $\tau = 0$:
$\left.\frac{\mathrm{d}}{\mathrm{d}\tau}\right|_{\tau=0} ((I + \tau A)^{-1})^{\mathsf{T}} =
-A^{\mathsf{T}}$. -/
theorem hasDerivAt_transpose_inv_shapePerturb_zero (A : Matrix n n ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ((shapePerturb τ A)⁻¹)ᵀ) (-Aᵀ) 0 := by
  let T : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    { toLinearMap := (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap
      cont := continuous_id.matrix_transpose }
  have h := T.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_inv_shapePerturb_zero A)
  have hTA : T (-A) = -Aᵀ := Matrix.transpose_neg A
  rwa [hTA] at h

/-- **General $n \times n$ pulled-back diffusion matrix derivative** at $\tau = 0$:
$\left.\frac{\mathrm{d}}{\mathrm{d}\tau}\right|_{\tau=0}
\det(I + \tau A)\,(I + \tau A)^{-1}((I + \tau A)^{-1})^{\mathsf{T}} =
\mathrm{tr}(A)\,I - A - A^{\mathsf{T}} = S(A)$. -/
theorem hasDerivAt_det_smul_inv_mul_transpose_inv_shapePerturb_zero (A : Matrix n n ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ (shapePerturb τ A).det • ((shapePerturb τ A)⁻¹ * ((shapePerturb τ A)⁻¹)ᵀ))
      (shapeStrainMatrix A) 0 := by
  have hmul := (hasDerivAt_inv_shapePerturb_zero A).mul
    (hasDerivAt_transpose_inv_shapePerturb_zero A)
  have hsmul := (hasDerivAt_det_shapePerturb_zero_general A).smul hmul
  have h1inv : (1 : Matrix n n ℝ)⁻¹ = 1 := _root_.inv_one
  have hsimp : (shapePerturb (0 : ℝ) A).det •
        ((-A) * ((shapePerturb (0 : ℝ) A)⁻¹)ᵀ + (shapePerturb (0 : ℝ) A)⁻¹ * (-Aᵀ)) +
      A.trace • ((shapePerturb (0 : ℝ) A)⁻¹ * ((shapePerturb (0 : ℝ) A)⁻¹)ᵀ) =
      shapeStrainMatrix A := by
    rw [shapePerturb_zero, Matrix.det_one, h1inv, Matrix.transpose_one, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one, one_smul, shapeStrainMatrix_def]
    abel
  exact hsmul.congr_deriv hsimp

end GeneralJacobiNeumann

end Matrix

/-! ### Section 3: Euclidean Jacobian bounds and divergence bridge -/

namespace Calculus

section EuclideanJacobian

variable {d : ℕ}

/-- Matrix trace equals coordinate divergence for `fderiv ℝ Θ x` on `EuclideanSpace ℝ (Fin d)`. -/
theorem trace_toEuclideanCLM_symm_fderiv_eq_fderivDivergence
    {Θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hΘ : DifferentiableAt ℝ Θ x) :
    ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ Θ x)).trace =
      MeasureTheory.fderivDivergence Θ x := by
  rw [Matrix.trace, MeasureTheory.fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let A := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ Θ x)
  have hA : Matrix.toEuclideanCLM (𝕜 := ℝ) A = fderiv ℝ Θ x :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Θ y j)
      (pj.comp (fderiv ℝ Θ x)) x :=
    pj.hasFDerivAt.comp x hΘ.hasFDerivAt
  rw [hproj.fderiv, ContinuousLinearMap.comp_apply]
  have hsingle : EuclideanSpace.single j (1 : ℝ) = WithLp.toLp 2 (Pi.single j (1 : ℝ)) := by
    ext k; simp [Pi.single_apply, PiLp.single_apply]
  have heval : pj (fderiv ℝ Θ x (EuclideanSpace.single j 1)) = A j j := by
    rw [← hA, hsingle, Matrix.toEuclideanCLM_toLp]
    simp [pj, Matrix.mulVec_single]
  simpa only [A, Matrix.diag_apply] using heval.symm

/-- Determinant of a continuous linear endomorphism of `EuclideanSpace ℝ (Fin d)` equals the
matrix determinant of its `Matrix.toEuclideanCLM` matrix representative. -/
theorem clm_det_eq_matrix_det (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    L.det = ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm L).det := by
  let A := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm L
  have hL : L = Matrix.toEuclideanCLM (𝕜 := ℝ) A :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply L).symm
  rw [hL, ContinuousLinearMap.det, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin,
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply]

/-- **General $d$-dimensional Jacobian derivative of $F_\tau$ at $\tau = 0$**:
$\left.\frac{\mathrm{d}}{\mathrm{d}\tau}\right|_{\tau=0} \det(DF_\tau(x)) =
\mathrm{div}\,\Theta(x)$. -/
theorem hasDerivAt_det_fderiv_identityPerturb_zero
    {Θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hΘ : DifferentiableAt ℝ Θ x) :
    HasDerivAt (fun τ : ℝ ↦ (fderiv ℝ (identityPerturb Θ τ) x).det)
      (MeasureTheory.fderivDivergence Θ x) 0 := by
  let A := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ Θ x)
  rw [← trace_toEuclideanCLM_symm_fderiv_eq_fderivDivergence hΘ]
  refine (Matrix.hasDerivAt_det_shapePerturb_zero_general A).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ ?_)
  dsimp only
  rw [clm_det_eq_matrix_det, fderiv_identityPerturb hΘ τ, map_add, map_smul]
  have h1 : (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) = 1 := map_one _
  rw [h1, Matrix.shapePerturb_def]

/-- Hadamard determinant upper bound for any continuous linear endomorphism of
`EuclideanSpace ℝ (Fin d)`: $|\det L| \le \|L\|^d$. -/
theorem abs_det_clm_le_norm_pow
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    |L.det| ≤ ‖L‖ ^ d := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hdet : L.det = b.toBasis.det (fun i ↦ L (b i)) := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis, Module.Basis.det_apply]
    congr 1; ext i j
    simp [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
  rw [hdet]
  calc |b.toBasis.det (fun i ↦ L (b i))|
      = ‖b.toBasis.det (fun i ↦ L (b i))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∏ i : Fin d, ‖L (b i)‖ := b.norm_det_le_prod_norm (fun i ↦ L (b i))
    _ ≤ ∏ _i : Fin d, ‖L‖ := by
        gcongr with i
        simpa [b.norm_eq_one i] using L.le_opNorm (b i)
    _ = ‖L‖ ^ d := by simp

/-- Positive lower bound on $\det(DF_\tau(x))$ for $|\tau| M < 1$:
$(1 - |\tau| M)^d \le \det(DF_\tau(x))$ (and in particular $\det(DF_\tau(x)) > 0$). -/
theorem det_fderiv_identityPerturb_ge_pow
    {Θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hΘ : DifferentiableAt ℝ Θ x) (hbound : ‖fderiv ℝ Θ x‖ ≤ M)
    {τ : ℝ} (hτ : |τ| * M < 1) :
    (1 - |τ| * M) ^ d ≤ (fderiv ℝ (identityPerturb Θ τ) x).det := by
  have hmul_id : ∀ s : ℝ, |s| * M < 1 →
      (fderiv ℝ (identityPerturb Θ s) x).det *
        (fderiv ℝ (identityPerturb Θ s) x).inverse.det = 1 := by
    intro s hs
    have hinv := isInvertible_fderiv_identityPerturb hΘ
      ((mul_le_mul_of_nonneg_left hbound (abs_nonneg s)).trans_lt hs)
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp,
      ← ContinuousLinearMap.toLinearMap_comp, hinv.self_comp_inverse,
      ContinuousLinearMap.coe_id, LinearMap.det_id]
  have hdet_pos : 0 < (fderiv ℝ (identityPerturb Θ τ) x).det := by
    let φ : ℝ → ℝ := fun t ↦ (fderiv ℝ (identityPerturb Θ (t * τ)) x).det
    let Lf : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun t ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + (t * τ) • fderiv ℝ Θ x
    have hcont : Continuous φ := by
      have heq : φ = (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
          LinearMap.det f.toLinearMap) ∘ Lf := by
        ext t; simp [φ, Lf, fderiv_identityPerturb hΘ (t * τ), ContinuousLinearMap.det]
      rw [heq]
      exact (ContinuousLinearMap.contDiff_det (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))
        (r := 0)).continuous.comp
        (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))
    by_contra hle
    push Not at hle
    have hφ0 : φ 0 = 1 := by simp [φ, fderiv_identityPerturb hΘ 0, ContinuousLinearMap.det]
    have hφ1 : φ 1 ≤ 0 := by simpa [φ] using hle
    obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
      hcont.continuousOn ⟨hφ1, by linarith⟩
    have hts : |t * τ| * M < 1 := by
      rw [abs_mul, abs_of_nonneg ht.1, mul_assoc]
      have hM : 0 ≤ M := (norm_nonneg _).trans hbound
      calc t * (|τ| * M) ≤ 1 * (|τ| * M) :=
            mul_le_mul_of_nonneg_right ht.2 (mul_nonneg (abs_nonneg τ) hM)
        _ < 1 := by simpa using hτ
    have h1 := hmul_id (t * τ) hts
    change (fderiv ℝ (identityPerturb Θ (t * τ)) x).det = 0 at hφt
    rw [hφt, zero_mul] at h1
    exact zero_ne_one h1
  have hmul_det := hmul_id τ hτ
  have hinv_det_pos : 0 < (fderiv ℝ (identityPerturb Θ τ) x).inverse.det := by nlinarith
  have hhad := abs_det_clm_le_norm_pow (fderiv ℝ (identityPerturb Θ τ) x).inverse
  rw [abs_of_pos hinv_det_pos] at hhad
  have hinv_pow : ((fderiv ℝ (identityPerturb Θ τ) x).det)⁻¹ ≤ ((1 - |τ| * M) ^ d)⁻¹ := by
    rw [← eq_inv_of_mul_eq_one_right hmul_det]
    calc (fderiv ℝ (identityPerturb Θ τ) x).inverse.det
        ≤ ‖(fderiv ℝ (identityPerturb Θ τ) x).inverse‖ ^ d := hhad
      _ ≤ ((1 - |τ| * M)⁻¹) ^ d :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inverse_fderiv_identityPerturb_le hΘ hbound hτ) d
      _ = ((1 - |τ| * M) ^ d)⁻¹ := inv_pow _ _
  exact (inv_le_inv₀ hdet_pos (pow_pos (sub_pos.mpr hτ) d)).mp hinv_pow

/-- Upper bound on $\det(DF_\tau(x))$: $\det(DF_\tau(x)) \le (1 + |\tau| M)^d$. -/
theorem det_fderiv_identityPerturb_le_pow
    {Θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hΘ : DifferentiableAt ℝ Θ x) (hbound : ‖fderiv ℝ Θ x‖ ≤ M) (τ : ℝ) :
    (fderiv ℝ (identityPerturb Θ τ) x).det ≤ (1 + |τ| * M) ^ d := by
  have hnorm : ‖fderiv ℝ (identityPerturb Θ τ) x‖ ≤ 1 + |τ| * M := by
    rw [fderiv_identityPerturb hΘ τ]
    calc ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + τ • fderiv ℝ Θ x‖
        ≤ ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ + ‖τ • fderiv ℝ Θ x‖ :=
          norm_add_le _ _
      _ ≤ 1 + |τ| * M := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add ContinuousLinearMap.norm_id_le
            (mul_le_mul_of_nonneg_left hbound (abs_nonneg τ))
  calc (fderiv ℝ (identityPerturb Θ τ) x).det
      ≤ |(fderiv ℝ (identityPerturb Θ τ) x).det| := le_abs_self _
    _ ≤ ‖fderiv ℝ (identityPerturb Θ τ) x‖ ^ d := abs_det_clm_le_norm_pow _
    _ ≤ (1 + |τ| * M) ^ d := pow_le_pow_left₀ (norm_nonneg _) hnorm d

/-- Uniform order-$|\tau|$ error bound on the Jacobian determinant:
$|\det(DF_\tau(x)) - 1| \le d (1 + |\tau| M)^{d - 1} M |\tau|$ whenever $|\tau| M < 1$. -/
theorem abs_det_fderiv_identityPerturb_sub_one_le
    {Θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hΘ : DifferentiableAt ℝ Θ x) (hbound : ‖fderiv ℝ Θ x‖ ≤ M)
    {τ : ℝ} (hτ : |τ| * M < 1) :
    |(fderiv ℝ (identityPerturb Θ τ) x).det - 1| ≤
      (d : ℝ) * (1 + |τ| * M) ^ (d - 1) * M * |τ| := by
  have ha : 0 ≤ |τ| * M := mul_nonneg (abs_nonneg τ) ((norm_nonneg _).trans hbound)
  have hlow := det_fderiv_identityPerturb_ge_pow hΘ hbound hτ
  have hup := det_fderiv_identityPerturb_le_pow hΘ hbound τ
  cases d with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero] at hlow hup ⊢
    rw [abs_le]; constructor <;> linarith
  | succ k =>
    have hpow_up : (1 + |τ| * M) ^ (k + 1) - 1 ≤
        ((k + 1 : ℕ) : ℝ) * (1 + |τ| * M) ^ k * (|τ| * M) := by
      have hgeom : (∑ i ∈ Finset.range (k + 1), (1 + |τ| * M) ^ i) * (|τ| * M) =
          (1 + |τ| * M) ^ (k + 1) - 1 := by
        simpa [add_sub_cancel_left] using geom_sum_mul (1 + |τ| * M) (k + 1)
      have hsum_le : ∑ i ∈ Finset.range (k + 1), (1 + |τ| * M) ^ i ≤
          ((k + 1 : ℕ) : ℝ) * (1 + |τ| * M) ^ k := by
        calc ∑ i ∈ Finset.range (k + 1), (1 + |τ| * M) ^ i
            ≤ ∑ _i ∈ Finset.range (k + 1), (1 + |τ| * M) ^ k :=
              Finset.sum_le_sum fun i hi ↦
                pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
          _ = ((k + 1 : ℕ) : ℝ) * (1 + |τ| * M) ^ k := by simp
      rw [← hgeom]; exact mul_le_mul_of_nonneg_right hsum_le ha
    have hpow_low : 1 - (1 - |τ| * M) ^ (k + 1) ≤
        ((k + 1 : ℕ) : ℝ) * (1 + |τ| * M) ^ k * (|τ| * M) := by
      have hbern : 1 - ((k + 1 : ℕ) : ℝ) * (|τ| * M) ≤ (1 - |τ| * M) ^ (k + 1) := by
        simpa [sub_eq_add_neg, mul_neg] using
          one_add_mul_le_pow (a := -(|τ| * M)) (by linarith) (k + 1)
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + |τ| * M) (n := k))
          (Nat.cast_nonneg (k + 1))) ha
      linarith [show ((k + 1 : ℕ) : ℝ) * 1 * (|τ| * M) = ((k + 1 : ℕ) : ℝ) * (|τ| * M) by ring]
    have hRHS : ((k + 1 : ℕ) : ℝ) * (1 + |τ| * M) ^ (k + 1 - 1) * M * |τ| =
        ((k + 1 : ℕ) : ℝ) * (1 + |τ| * M) ^ k * (|τ| * M) := by
      simp only [Nat.add_sub_cancel]; ring
    rw [hRHS, abs_le]; constructor <;> linarith

/-- Uniform order-$|\tau|$ error bound for the inverse-transpose Jacobian
$A_\tau(x) = ((DF_\tau(x))^{-1})^\dagger$:
$\|A_\tau(x) - I\| \le |\tau| M (1 - |\tau| M)^{-1}$. -/
theorem norm_adjoint_inverse_fderiv_identityPerturb_sub_id_le
    {Θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hΘ : DifferentiableAt ℝ Θ x) (hbound : ‖fderiv ℝ Θ x‖ ≤ M)
    {τ : ℝ} (hτ : |τ| * M < 1) :
    ‖ContinuousLinearMap.adjoint (fderiv ℝ (identityPerturb Θ τ) x).inverse -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤
      |τ| * M * (1 - |τ| * M)⁻¹ := by
  rw [← ContinuousLinearMap.adjoint_id, ← map_sub, ContinuousLinearMap.adjoint.norm_map]
  exact norm_inverse_fderiv_identityPerturb_sub_id_le hΘ hbound hτ

end EuclideanJacobian

end Calculus

/-! ### Section 4: Sharp pullback & change-of-variables bounds for $L^2$ and gradients -/

namespace MeasureTheory

section PullbackBounds

variable {d : ℕ}

/-- Change-of-variables $L^2$ identity for a measurable-domain injective differentiable map $F$
mapping $\Omega$ onto $\Omega$. -/
theorem setIntegral_sq_norm_comp_mul_abs_det_eq
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (hF_diff : ∀ x ∈ Ω, DifferentiableAt ℝ F x)
    (hF_inj : Set.InjOn F Ω) (hF_img : F '' Ω = Ω)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in Ω, |v (F x)| ^ 2 * |(fderiv ℝ F x).det| = ∫ y in Ω, |v y| ^ 2 := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hΩ
    (fun x hx ↦ (hF_diff x hx).hasFDerivAt.hasFDerivWithinAt) hF_inj (fun y ↦ |v y| ^ 2)
  rw [hF_img] at h
  rw [h]
  exact setIntegral_congr_fun hΩ fun x _ ↦ by simp only [smul_eq_mul, mul_comm]

/-- Squared $L^2$ pullback bound under a domain-preserving diffeomorphism with
$|\det DF(x)| \ge \alpha_0 > 0$:
$\int_\Omega \|v(F(x))\|^2\,\mathrm{d}x \le \alpha_0^{-1} \int_\Omega \|v(y)\|^2\,\mathrm{d}y$. -/
theorem setIntegral_sq_norm_comp_le_of_diffeo
    {E : Type*} [NormedAddCommGroup E]
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (hF_diff : ∀ x ∈ Ω, DifferentiableAt ℝ F x)
    (hF_inj : Set.InjOn F Ω) (hF_img : F '' Ω = Ω)
    {α₀ : ℝ} (hα₀ : 0 < α₀) (hdet : ∀ x ∈ Ω, α₀ ≤ |(fderiv ℝ F x).det|)
    {v : EuclideanSpace ℝ (Fin d) → E}
    (hv_int : IntegrableOn (fun y ↦ ‖v y‖ ^ 2) Ω volume)
    (hvF_int : IntegrableOn (fun x ↦ ‖v (F x)‖ ^ 2) Ω volume) :
    ∫ x in Ω, ‖v (F x)‖ ^ 2 ≤ α₀⁻¹ * ∫ y in Ω, ‖v y‖ ^ 2 := by
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hΩ
    (fun x hx ↦ (hF_diff x hx).hasFDerivAt.hasFDerivWithinAt) hF_inj (fun y ↦ ‖v y‖ ^ 2)
  rw [hF_img] at hcov
  have hint_prod : IntegrableOn (fun x ↦ |(fderiv ℝ F x).det| * ‖v (F x)‖ ^ 2) Ω volume := by
    have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (μ := volume) hΩ
      (fun x hx ↦ (hF_diff x hx).hasFDerivAt.hasFDerivWithinAt) hF_inj (fun y ↦ ‖v y‖ ^ 2)
    rw [hF_img] at hiff
    simpa [smul_eq_mul] using hiff.mp hv_int
  have hmono : ∫ x in Ω, α₀ * ‖v (F x)‖ ^ 2 ≤
      ∫ x in Ω, |(fderiv ℝ F x).det| * ‖v (F x)‖ ^ 2 :=
    setIntegral_mono_on (hvF_int.const_mul α₀) hint_prod hΩ fun x hx ↦
      mul_le_mul_of_nonneg_right (hdet x hx) (sq_nonneg _)
  rw [integral_const_mul, show ∫ x in Ω, |(fderiv ℝ F x).det| * ‖v (F x)‖ ^ 2 =
      ∫ y in Ω, ‖v y‖ ^ 2 by simpa [smul_eq_mul] using hcov.symm] at hmono
  calc ∫ x in Ω, ‖v (F x)‖ ^ 2
      = α₀⁻¹ * (α₀ * ∫ x in Ω, ‖v (F x)‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hα₀.ne', one_mul]
    _ ≤ α₀⁻¹ * ∫ y in Ω, ‖v y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hα₀.le)

/-- $L^2$-norm pullback bound:
$\sqrt{\int_\Omega \|v(F(x))\|^2\,\mathrm{d}x} \le
\alpha_0^{-1/2} \sqrt{\int_\Omega \|v(y)\|^2\,\mathrm{d}y}$. -/
theorem sqrt_setIntegral_sq_norm_comp_le_of_diffeo
    {E : Type*} [NormedAddCommGroup E]
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (hF_diff : ∀ x ∈ Ω, DifferentiableAt ℝ F x)
    (hF_inj : Set.InjOn F Ω) (hF_img : F '' Ω = Ω)
    {α₀ : ℝ} (hα₀ : 0 < α₀) (hdet : ∀ x ∈ Ω, α₀ ≤ |(fderiv ℝ F x).det|)
    {v : EuclideanSpace ℝ (Fin d) → E}
    (hv_int : IntegrableOn (fun y ↦ ‖v y‖ ^ 2) Ω volume)
    (hvF_int : IntegrableOn (fun x ↦ ‖v (F x)‖ ^ 2) Ω volume) :
    √(∫ x in Ω, ‖v (F x)‖ ^ 2) ≤ (√α₀)⁻¹ * √(∫ y in Ω, ‖v y‖ ^ 2) := by
  calc √(∫ x in Ω, ‖v (F x)‖ ^ 2)
      ≤ √(α₀⁻¹ * ∫ y in Ω, ‖v y‖ ^ 2) :=
        Real.sqrt_le_sqrt (setIntegral_sq_norm_comp_le_of_diffeo hΩ hF_diff hF_inj hF_img
          hα₀ hdet hv_int hvF_int)
    _ = √(α₀⁻¹) * √(∫ y in Ω, ‖v y‖ ^ 2) := Real.sqrt_mul (inv_nonneg.mpr hα₀.le) _
    _ = (√α₀)⁻¹ * √(∫ y in Ω, ‖v y‖ ^ 2) := by rw [Real.sqrt_inv]

/-- **Chain rule for Euclidean gradients**:
$\nabla(v \circ F)(x) = (DF(x))^\dagger (\nabla v(F(x)))$. -/
theorem gradient_comp_eq_adjoint_fderiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {v : E → ℝ} {F : E → E} {x : E}
    (hv : DifferentiableAt ℝ v (F x)) (hF : DifferentiableAt ℝ F x) :
    ∇ (v ∘ F) x = ContinuousLinearMap.adjoint (fderiv ℝ F x) (∇ v (F x)) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_gradient_left, ContinuousLinearMap.adjoint_inner_left, inner_gradient_left,
    (hv.hasFDerivAt.comp x hF.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]

/-- Pointwise gradient norm bound under composition:
$\|\nabla(v \circ F)(x)\| \le \|DF(x)\|\,\|\nabla v(F(x))\|$. -/
theorem norm_gradient_comp_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {v : E → ℝ} {F : E → E} {x : E}
    (hv : DifferentiableAt ℝ v (F x)) (hF : DifferentiableAt ℝ F x) :
    ‖∇ (v ∘ F) x‖ ≤ ‖fderiv ℝ F x‖ * ‖∇ v (F x)‖ := by
  rw [gradient_comp_eq_adjoint_fderiv hv hF]
  calc ‖ContinuousLinearMap.adjoint (fderiv ℝ F x) (∇ v (F x))‖
      ≤ ‖ContinuousLinearMap.adjoint (fderiv ℝ F x)‖ * ‖∇ v (F x)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ F x‖ * ‖∇ v (F x)‖ := by rw [ContinuousLinearMap.adjoint.norm_map]

/-- **Sharp $L^2$ gradient pullback bound** for a general domain-preserving diffeomorphism $F$ with
$\|DF(x)\| \le L$ and $|\det DF(x)| \ge \alpha_0 > 0$:
$\sqrt{\int_\Omega \|\nabla(v \circ F)(x)\|^2\,\mathrm{d}x} \le
(L / \sqrt{\alpha_0}) \sqrt{\int_\Omega \|\nabla v(y)\|^2\,\mathrm{d}y}$. -/
theorem sqrt_setIntegral_sq_norm_gradient_comp_le_of_diffeo
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (hF_diff : ∀ x ∈ Ω, DifferentiableAt ℝ F x)
    (hF_inj : Set.InjOn F Ω) (hF_img : F '' Ω = Ω)
    {L α₀ : ℝ} (hL : 0 ≤ L) (hα₀ : 0 < α₀)
    (hDF : ∀ x ∈ Ω, ‖fderiv ℝ F x‖ ≤ L)
    (hdet : ∀ x ∈ Ω, α₀ ≤ |(fderiv ℝ F x).det|)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_diff : ∀ y ∈ Ω, DifferentiableAt ℝ v y)
    (hgrad_int : IntegrableOn (fun y ↦ ‖∇ v y‖ ^ 2) Ω volume)
    (hgrad_comp_int : IntegrableOn (fun x ↦ ‖∇ (v ∘ F) x‖ ^ 2) Ω volume)
    (hgrad_pull_int : IntegrableOn (fun x ↦ ‖∇ v (F x)‖ ^ 2) Ω volume) :
    √(∫ x in Ω, ‖∇ (v ∘ F) x‖ ^ 2) ≤ (L / √α₀) * √(∫ y in Ω, ‖∇ v y‖ ^ 2) := by
  have hpt : ∀ x ∈ Ω, ‖∇ (v ∘ F) x‖ ^ 2 ≤ L ^ 2 * ‖∇ v (F x)‖ ^ 2 := fun x hx ↦ by
    have hFx : F x ∈ Ω := hF_img ▸ Set.mem_image_of_mem F hx
    have hg := (norm_gradient_comp_le (hv_diff (F x) hFx) (hF_diff x hx)).trans
      (mul_le_mul_of_nonneg_right (hDF x hx) (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hg 2).trans_eq (mul_pow L _ 2)
  have hmono : ∫ x in Ω, ‖∇ (v ∘ F) x‖ ^ 2 ≤ L ^ 2 * ∫ x in Ω, ‖∇ v (F x)‖ ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hgrad_comp_int (hgrad_pull_int.const_mul (L ^ 2)) hΩ hpt
  have hcov := setIntegral_sq_norm_comp_le_of_diffeo hΩ hF_diff hF_inj hF_img hα₀ hdet
    hgrad_int hgrad_pull_int
  have hcomb : ∫ x in Ω, ‖∇ (v ∘ F) x‖ ^ 2 ≤ (L / √α₀) ^ 2 * ∫ y in Ω, ‖∇ v y‖ ^ 2 := by
    rw [show (L / √α₀) ^ 2 = L ^ 2 * α₀⁻¹ by rw [div_pow, Real.sq_sqrt hα₀.le, div_eq_mul_inv],
      mul_assoc]
    exact hmono.trans (mul_le_mul_of_nonneg_left hcov (sq_nonneg L))
  calc √(∫ x in Ω, ‖∇ (v ∘ F) x‖ ^ 2)
      ≤ √((L / √α₀) ^ 2 * ∫ y in Ω, ‖∇ v y‖ ^ 2) := Real.sqrt_le_sqrt hcomb
    _ = √((L / √α₀) ^ 2) * √(∫ y in Ω, ‖∇ v y‖ ^ 2) := Real.sqrt_mul (sq_nonneg _) _
    _ = (L / √α₀) * √(∫ y in Ω, ‖∇ v y‖ ^ 2) := by
        rw [Real.sqrt_sq (div_nonneg hL (Real.sqrt_nonneg α₀))]

/-- **Sharp $L^2$ gradient pullback bound for `Calculus.identityPerturb`**:
$\sqrt{\int_\Omega \|\nabla(v \circ F_\tau)(x)\|^2\,\mathrm{d}x} \le
\frac{1 + \tau_0 M}{\sqrt{\alpha_0}} \sqrt{\int_\Omega \|\nabla v(y)\|^2\,\mathrm{d}y}$. -/
theorem sqrt_setIntegral_sq_norm_gradient_comp_identityPerturb_le
    {Θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {M τ₀ τ α₀ : ℝ} (hM : 0 ≤ M) (hΘ : Differentiable ℝ Θ)
    (hbound : ∀ x, ‖fderiv ℝ Θ x‖ ≤ M) (hcompl : ∀ x ∈ Ωᶜ, Θ x = 0)
    (hτ : |τ| ≤ τ₀) (hτ₀ : τ₀ * M < 1) (hα₀ : 0 < α₀)
    (hdet : ∀ x ∈ Ω, α₀ ≤ |(fderiv ℝ (Calculus.identityPerturb Θ τ) x).det|)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_diff : ∀ y ∈ Ω, DifferentiableAt ℝ v y)
    (hgrad_int : IntegrableOn (fun y ↦ ‖∇ v y‖ ^ 2) Ω volume)
    (hgrad_comp_int :
      IntegrableOn (fun x ↦ ‖∇ (v ∘ Calculus.identityPerturb Θ τ) x‖ ^ 2) Ω volume)
    (hgrad_pull_int :
      IntegrableOn (fun x ↦ ‖∇ v (Calculus.identityPerturb Θ τ x)‖ ^ 2) Ω volume) :
    √(∫ x in Ω, ‖∇ (v ∘ Calculus.identityPerturb Θ τ) x‖ ^ 2) ≤
      ((1 + τ₀ * M) / √α₀) * √(∫ y in Ω, ‖∇ v y‖ ^ 2) := by
  have hτ_small : |τ| * M < 1 := (mul_le_mul_of_nonneg_right hτ hM).trans_lt hτ₀
  have hlip := Calculus.norm_sub_le_of_norm_fderiv_le hM hΘ hbound
  refine sqrt_setIntegral_sq_norm_gradient_comp_le_of_diffeo hΩ
    (fun x _ ↦ (Calculus.hasFDerivAt_identityPerturb (hΘ x).hasFDerivAt τ).differentiableAt)
    (Calculus.injective_identityPerturb hM hlip hτ_small).injOn
    (Calculus.identityPerturb_image_eq_of_eqOn_compl hM hlip hτ_small hcompl)
    (add_nonneg zero_le_one (mul_nonneg ((abs_nonneg τ).trans hτ) hM)) hα₀ ?_ hdet hv_diff
    hgrad_int hgrad_comp_int hgrad_pull_int
  intro x _
  rw [Calculus.fderiv_identityPerturb (hΘ x) τ]
  calc ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + τ • fderiv ℝ Θ x‖
      ≤ ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ + ‖τ • fderiv ℝ Θ x‖ :=
        norm_add_le _ _
    _ ≤ 1 + |τ| * M := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add ContinuousLinearMap.norm_id_le
          (mul_le_mul_of_nonneg_left (hbound x) (abs_nonneg τ))
    _ ≤ 1 + τ₀ * M := by linarith [mul_le_mul_of_nonneg_right hτ hM]

/-- **Symmetric inverse-pullback $L^2$ gradient bound** for $F_\tau^{-1}$:
$\sqrt{\int_\Omega \|\nabla(v \circ F_\tau^{-1})(y)\|^2\,\mathrm{d}y} \le
\frac{\sqrt{\beta_0}}{1 - \tau_0 M} \sqrt{\int_\Omega \|\nabla v(x)\|^2\,\mathrm{d}x}$. -/
theorem sqrt_setIntegral_sq_norm_gradient_comp_identityPerturb_symm_le
    {Θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {M τ₀ τ β₀ : ℝ} (hM : 0 ≤ M) (hΘ : Differentiable ℝ Θ)
    (hbound : ∀ x, ‖fderiv ℝ Θ x‖ ≤ M) (hcompl : ∀ x ∈ Ωᶜ, Θ x = 0)
    (hτ : |τ| ≤ τ₀) (hτ₀ : τ₀ * M < 1) (hβ₀ : 0 < β₀)
    (hdet_up : ∀ x ∈ Ω, |(fderiv ℝ (Calculus.identityPerturb Θ τ) x).det| ≤ β₀)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_diff : ∀ x ∈ Ω, DifferentiableAt ℝ v x)
    (hgrad_int : IntegrableOn (fun x ↦ ‖∇ v x‖ ^ 2) Ω volume)
    (hgrad_comp_int : IntegrableOn
      (fun y ↦ ‖∇ (v ∘ (Calculus.identityPerturbEquiv hM
        (Calculus.norm_sub_le_of_norm_fderiv_le hM hΘ hbound)
        ((mul_le_mul_of_nonneg_right hτ hM).trans_lt hτ₀)).symm) y‖ ^ 2) Ω volume)
    (hgrad_pull_int : IntegrableOn
      (fun y ↦ ‖∇ v ((Calculus.identityPerturbEquiv hM
        (Calculus.norm_sub_le_of_norm_fderiv_le hM hΘ hbound)
        ((mul_le_mul_of_nonneg_right hτ hM).trans_lt hτ₀)).symm y)‖ ^ 2) Ω volume) :
    √(∫ y in Ω, ‖∇ (v ∘ (Calculus.identityPerturbEquiv hM
        (Calculus.norm_sub_le_of_norm_fderiv_le hM hΘ hbound)
        ((mul_le_mul_of_nonneg_right hτ hM).trans_lt hτ₀)).symm) y‖ ^ 2) ≤
      (√β₀ / (1 - τ₀ * M)) * √(∫ x in Ω, ‖∇ v x‖ ^ 2) := by
  have hτ_small : |τ| * M < 1 := (mul_le_mul_of_nonneg_right hτ hM).trans_lt hτ₀
  let hlip := Calculus.norm_sub_le_of_norm_fderiv_le hM hΘ hbound
  let e := Calculus.identityPerturbEquiv hM hlip hτ_small
  have hsymm_img : e.symm '' Ω = Ω :=
    Calculus.identityPerturbEquiv_symm_image_eq_of_eqOn_compl hM hlip hτ_small hcompl
  have hsymm_diff : ∀ y ∈ Ω, DifferentiableAt ℝ e.symm y := fun y _ ↦
    (Calculus.hasFDerivAt_identityPerturbEquiv_symm hM hΘ hbound hτ_small y).differentiableAt
  have hpos₀ : 0 < 1 - τ₀ * M := sub_pos.mpr hτ₀
  have hpos : 0 < 1 - |τ| * M := sub_pos.mpr hτ_small
  have hDF_symm : ∀ y ∈ Ω, ‖fderiv ℝ e.symm y‖ ≤ (1 - τ₀ * M)⁻¹ := fun y _ ↦ by
    rw [(Calculus.hasFDerivAt_identityPerturbEquiv_symm hM hΘ hbound hτ_small y).fderiv]
    exact (Calculus.norm_inverse_fderiv_identityPerturb_le
        (hΘ (e.symm y)) (hbound _) hτ_small).trans
      (inv_anti₀ hpos₀ (sub_le_sub_left (mul_le_mul_of_nonneg_right hτ hM) 1))
  have hdet_symm : ∀ y ∈ Ω, β₀⁻¹ ≤ |(fderiv ℝ e.symm y).det| := fun y hy ↦ by
    have hxy : e.symm y ∈ Ω := hsymm_img ▸ Set.mem_image_of_mem e.symm hy
    rw [(Calculus.hasFDerivAt_identityPerturbEquiv_symm hM hΘ hbound hτ_small y).fderiv]
    have hinv := Calculus.isInvertible_fderiv_identityPerturb (hΘ (e.symm y))
      ((mul_le_mul_of_nonneg_left (hbound _) (abs_nonneg τ)).trans_lt hτ_small)
    have hmul_det : (fderiv ℝ (Calculus.identityPerturb Θ τ) (e.symm y)).det *
        (fderiv ℝ (Calculus.identityPerturb Θ τ) (e.symm y)).inverse.det = 1 := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp,
        ← ContinuousLinearMap.toLinearMap_comp, hinv.self_comp_inverse,
        ContinuousLinearMap.coe_id, LinearMap.det_id]
    have hdet_pos : 0 < |(fderiv ℝ (Calculus.identityPerturb Θ τ) (e.symm y)).det| := by
      have hgt : 0 < (fderiv ℝ (Calculus.identityPerturb Θ τ) (e.symm y)).det :=
        lt_of_lt_of_le (pow_pos hpos d)
          (Calculus.det_fderiv_identityPerturb_ge_pow (hΘ (e.symm y)) (hbound _) hτ_small)
      rwa [abs_of_pos hgt]
    rw [eq_inv_of_mul_eq_one_right hmul_det, abs_inv]
    exact inv_anti₀ hdet_pos (hdet_up (e.symm y) hxy)
  have hbound_main := sqrt_setIntegral_sq_norm_gradient_comp_le_of_diffeo hΩ hsymm_diff
    e.symm.injective.injOn hsymm_img (inv_nonneg.mpr hpos₀.le) (inv_pos.mpr hβ₀)
    hDF_symm hdet_symm hv_diff hgrad_int hgrad_comp_int hgrad_pull_int
  have hconst : (1 - τ₀ * M)⁻¹ / √(β₀⁻¹) = √β₀ / (1 - τ₀ * M) := by
    rw [Real.sqrt_inv, div_inv_eq_mul, inv_mul_eq_div]
  rwa [hconst] at hbound_main

end PullbackBounds

/-! ### Section 5: Rellich--Kaltenbacher--Peichl divergence and integral identities -/

section RellichKaltenbacherPeichl

variable {d : ℕ}

/-- The **Rellich--Kaltenbacher--Peichl flux vector field** associated to scalar fields $u, v$ and
a vector field $\Theta$ on $\mathbb{R}^d$:
$W(u, v, \Theta)(x) = \langle \nabla u(x), \nabla v(x) \rangle\,\Theta(x) -
\langle \Theta(x), \nabla v(x) \rangle\,\nabla u(x) -
\langle \Theta(x), \nabla u(x) \rangle\,\nabla v(x)$. -/
def rellichFluxField (u v : EuclideanSpace ℝ (Fin d) → ℝ)
    (Θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ⟪∇ u x, ∇ v x⟫_ℝ • Θ x - ⟪Θ x, ∇ v x⟫_ℝ • ∇ u x - ⟪Θ x, ∇ u x⟫_ℝ • ∇ v x

/-- Definitional formula for `MeasureTheory.rellichFluxField`. -/
lemma rellichFluxField_def (u v : EuclideanSpace ℝ (Fin d) → ℝ)
    (Θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    rellichFluxField u v Θ x =
      ⟪∇ u x, ∇ v x⟫_ℝ • Θ x - ⟪Θ x, ∇ v x⟫_ℝ • ∇ u x - ⟪Θ x, ∇ u x⟫_ℝ • ∇ v x := rfl

@[simp, grind =] lemma inner_rellichFluxField (u v : EuclideanSpace ℝ (Fin d) → ℝ)
    (Θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x ν : EuclideanSpace ℝ (Fin d)) :
    ⟪rellichFluxField u v Θ x, ν⟫_ℝ =
      ⟪∇ u x, ∇ v x⟫_ℝ * ⟪Θ x, ν⟫_ℝ -
        ⟪∇ u x, ν⟫_ℝ * ⟪Θ x, ∇ v x⟫_ℝ -
        ⟪∇ v x, ν⟫_ℝ * ⟪Θ x, ∇ u x⟫_ℝ := by
  simp only [rellichFluxField_def, inner_sub_left, real_inner_smul_left]; ring

/-- Symmetry of `MeasureTheory.rellichFluxField` in $(u, v)$. -/
theorem rellichFluxField_comm (u v : EuclideanSpace ℝ (Fin d) → ℝ)
    (Θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    rellichFluxField u v Θ x = rellichFluxField v u Θ x := by
  simp only [rellichFluxField_def, real_inner_comm (∇ u x) (∇ v x)]; abel

/-- $C^1$-regularity of `MeasureTheory.rellichFluxField` when $u, v \in C^2$ and
$\Theta \in C^1$. -/
theorem contDiff_rellichFluxField {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hΘ : ContDiff ℝ 1 Θ) :
    ContDiff ℝ 1 (rellichFluxField u v Θ) := by
  have hgu : ContDiff ℝ 1 (∇ u) := hu.gradient_right (by norm_num)
  have hgv : ContDiff ℝ 1 (∇ v) := hv.gradient_right (by norm_num)
  exact (((ContDiff.inner (𝕜 := ℝ) hgu hgv).smul hΘ).sub
    ((ContDiff.inner (𝕜 := ℝ) hΘ hgv).smul hgu)).sub
    ((ContDiff.inner (𝕜 := ℝ) hΘ hgu).smul hgv)

private lemma fderivDivergence_sub_at
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    fderivDivergence (fun y ↦ F y - G y) x = fderivDivergence F x - fderivDivergence G x := by
  simp only [fderivDivergence_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x := pj.differentiableAt.comp x hF
  have hGj : DifferentiableAt ℝ (fun y ↦ G y j) x := pj.differentiableAt.comp x hG
  have hsub := hFj.hasFDerivAt.fun_sub hGj.hasFDerivAt
  have heq : (fun y ↦ (F y - G y) j) = fun y ↦ F y j - G y j := rfl
  rw [heq, hsub.fderiv, sub_apply]

private lemma fderivDivergence_smul_at {η : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hη : DifferentiableAt ℝ η x) (hF : DifferentiableAt ℝ F x) :
    fderivDivergence (fun y ↦ η y • F y) x =
      fderiv ℝ η x (F x) + η x * fderivDivergence F x := by
  have hcoord : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ (η y • F y) j) x (EuclideanSpace.single j 1) =
        fderiv ℝ η x (EuclideanSpace.single j 1) * F x j +
          η x * fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) := fun j ↦ by
    let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x := pj.differentiableAt.comp x hF
    have hmul := hη.hasFDerivAt.fun_mul hFj.hasFDerivAt
    have heq : (fun y ↦ (η y • F y) j) = fun y ↦ η y * F y j := by ext y; simp
    rw [heq, hmul.fderiv]; simp; ring
  rw [fderivDivergence_apply, fderivDivergence_apply]
  simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have hF_expand : F x = ∑ j : Fin d, F x j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_rhs => rw [hF_expand, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Divergence of the gradient equals the Laplacian for any $C^2$ scalar field on
`EuclideanSpace ℝ (Fin d)`: $\mathrm{div}(\nabla u)(x) = \Delta u(x)$. -/
theorem fderivDivergence_gradient_eq_laplacian
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) :
    fderivDivergence (∇ u) x = Δ u x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hlap : Δ u x = ∑ j : Fin d, iteratedFDeriv ℝ 2 u x ![b j, b j] := by
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  rw [hlap, fderivDivergence_apply]
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hb_eq : b j = EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hfun : (fun y ↦ ∇ u y j) = fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1) := by
    ext y
    have hproj : ∇ u y j = ⟪∇ u y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
      rw [PiLp.inner_apply]
      simp [PiLp.single_apply]
    rw [hproj, inner_gradient_left]
  rw [hfun, iteratedFDeriv_two_apply, hb_eq]
  let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
  have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1))
      (ev.comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    ev.hasFDerivAt.comp x hf_diff.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]; rfl

/-- **Pointwise Rellich--Kaltenbacher--Peichl divergence identity** in arbitrary dimension $d$:
$\mathrm{div}\,W(u, v, \Theta)(x) =
\langle S(D\Theta(x))\,\nabla u(x), \nabla v(x) \rangle -
\langle \Theta(x), \nabla v(x) \rangle\,\Delta u(x) -
\langle \Theta(x), \nabla u(x) \rangle\,\Delta v(x)$. -/
theorem fderivDivergence_rellichFluxField
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (hΘ : DifferentiableAt ℝ Θ x) :
    fderivDivergence (rellichFluxField u v Θ) x =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.shapeStrainMatrix ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ Θ x)))
          (∇ u x), ∇ v x⟫_ℝ -
        ⟪Θ x, ∇ v x⟫_ℝ * Δ u x - ⟪Θ x, ∇ u x⟫_ℝ * Δ v x := by
  have hgu_d : DifferentiableAt ℝ (∇ u) x :=
    (hu.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hgv_d : DifferentiableAt ℝ (∇ v) x :=
    (hv.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hsym_u := TauCeti.isSymmetric_of_hasFDerivAt_gradient
    ((hu.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num))
    hgu_d.hasFDerivAt
  have hsym_v := TauCeti.isSymmetric_of_hasFDerivAt_gradient
    ((hv.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num))
    hgv_d.hasFDerivAt
  have hη₁ : HasFDerivAt (fun y ↦ ⟪∇ u y, ∇ v y⟫_ℝ)
      ((innerSL ℝ (∇ v x)).comp (fderiv ℝ (∇ u) x) +
        (innerSL ℝ (∇ u x)).comp (fderiv ℝ (∇ v) x)) x := by
    refine (hgu_d.hasFDerivAt.inner ℝ hgv_d.hasFDerivAt).congr_fderiv ?_
    ext w; simp [innerSL_apply_apply]; ring
  have hη₂ : HasFDerivAt (fun y ↦ ⟪Θ y, ∇ v y⟫_ℝ)
      ((innerSL ℝ (∇ v x)).comp (fderiv ℝ Θ x) +
        (innerSL ℝ (Θ x)).comp (fderiv ℝ (∇ v) x)) x := by
    refine (hΘ.hasFDerivAt.inner ℝ hgv_d.hasFDerivAt).congr_fderiv ?_
    ext w; simp [innerSL_apply_apply]; ring
  have hη₃ : HasFDerivAt (fun y ↦ ⟪Θ y, ∇ u y⟫_ℝ)
      ((innerSL ℝ (∇ u x)).comp (fderiv ℝ Θ x) +
        (innerSL ℝ (Θ x)).comp (fderiv ℝ (∇ u) x)) x := by
    refine (hΘ.hasFDerivAt.inner ℝ hgu_d.hasFDerivAt).congr_fderiv ?_
    ext w; simp [innerSL_apply_apply]; ring
  have hterm1 : DifferentiableAt ℝ (fun y ↦ ⟪∇ u y, ∇ v y⟫_ℝ • Θ y) x :=
    hη₁.differentiableAt.smul hΘ
  have hterm2 : DifferentiableAt ℝ (fun y ↦ ⟪Θ y, ∇ v y⟫_ℝ • ∇ u y) x :=
    hη₂.differentiableAt.smul hgu_d
  have hterm3 : DifferentiableAt ℝ (fun y ↦ ⟪Θ y, ∇ u y⟫_ℝ • ∇ v y) x :=
    hη₃.differentiableAt.smul hgv_d
  change fderivDivergence
      (fun y ↦ (⟪∇ u y, ∇ v y⟫_ℝ • Θ y - ⟪Θ y, ∇ v y⟫_ℝ • ∇ u y) - ⟪Θ y, ∇ u y⟫_ℝ • ∇ v y) x = _
  rw [fderivDivergence_sub_at (hterm1.fun_sub hterm2) hterm3,
    fderivDivergence_sub_at hterm1 hterm2,
    fderivDivergence_smul_at hη₁.differentiableAt hΘ,
    fderivDivergence_smul_at hη₂.differentiableAt hgu_d,
    fderivDivergence_smul_at hη₃.differentiableAt hgv_d,
    hη₁.fderiv, hη₂.fderiv, hη₃.fderiv,
    fderivDivergence_gradient_eq_laplacian hu,
    fderivDivergence_gradient_eq_laplacian hv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  have hcancel_u : ⟪∇ v x, fderiv ℝ (∇ u) x (Θ x)⟫_ℝ = ⟪Θ x, fderiv ℝ (∇ u) x (∇ v x)⟫_ℝ := by
    rw [real_inner_comm]; exact hsym_u (Θ x) (∇ v x)
  have hcancel_v : ⟪∇ u x, fderiv ℝ (∇ v) x (Θ x)⟫_ℝ = ⟪Θ x, fderiv ℝ (∇ v) x (∇ u x)⟫_ℝ := by
    rw [real_inner_comm]; exact hsym_v (Θ x) (∇ u x)
  rw [hcancel_u, hcancel_v, Matrix.inner_toEuclideanCLM_shapeStrainMatrix,
    Calculus.trace_toEuclideanCLM_symm_fderiv_eq_fderivDivergence hΘ,
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply,
    real_inner_comm (∇ v x) (fderiv ℝ Θ x (∇ u x))]
  ring

/-- **Global Rellich--Kaltenbacher--Peichl integration-by-parts identity** on any $d$-dimensional
Gauss--Green boundary domain `MeasureTheory.IsGaussGreenBoundaryDomain Ω D`. -/
theorem setIntegral_inner_shapeStrainMatrix_gradient_eq
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hΘ : ContDiff ℝ 1 Θ)
    (hΔ_int : IntegrableOn (fun x ↦ ⟪Θ x, ∇ v x⟫_ℝ * Δ u x + ⟪Θ x, ∇ u x⟫_ℝ * Δ v x) Ω volume) :
    (∫ x in Ω,
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ)
            (Matrix.shapeStrainMatrix ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ Θ x)))
            (∇ u x), ∇ v x⟫_ℝ) =
      (∫ x in Ω, (⟪Θ x, ∇ v x⟫_ℝ * Δ u x + ⟪Θ x, ∇ u x⟫_ℝ * Δ v x)) +
        (∫ x in D.boundarySet,
          (⟪∇ u x, ∇ v x⟫_ℝ * ⟪Θ x, D.outwardNormal x⟫_ℝ -
            ⟪∇ u x, D.outwardNormal x⟫_ℝ * ⟪Θ x, ∇ v x⟫_ℝ -
            ⟪∇ v x, D.outwardNormal x⟫_ℝ * ⟪Θ x, ∇ u x⟫_ℝ) ∂D.boundaryMeasure) := by
  have hW : ContDiff ℝ 1 (rellichFluxField u v Θ) := contDiff_rellichFluxField hu hv hΘ
  rw [isGaussGreenBoundaryDomain_iff] at hD
  obtain ⟨_, hbd_eq, _, _, _, _, _, hGG⟩ := hD
  obtain ⟨hdiv_int, _, hGG_eq⟩ := hGG (rellichFluxField u v Θ) hW
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.shapeStrainMatrix ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ Θ x)))
          (∇ u x), ∇ v x⟫_ℝ =
        (⟪Θ x, ∇ v x⟫_ℝ * Δ u x + ⟪Θ x, ∇ u x⟫_ℝ * Δ v x) +
          fderivDivergence (rellichFluxField u v Θ) x := fun x ↦ by
    rw [fderivDivergence_rellichFluxField hu.contDiffAt hv.contDiffAt
      (hΘ.differentiable one_ne_zero x)]
    ring
  simp_rw [hpt]
  rw [integral_add hΔ_int hdiv_int, hGG_eq, hbd_eq]
  congr 1
  refine setIntegral_congr_fun (isClosed_frontier (s := Ω)).measurableSet fun x _ ↦ ?_
  exact inner_rellichFluxField u v Θ x (D.outwardNormal x)

end RellichKaltenbacherPeichl

/-! ### Section 6: Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete witness for `Calculus.identityPerturbEquiv` and
`Calculus.hasDerivAt_det_fderiv_identityPerturb_zero` on `EuclideanSpace ℝ (Fin 2)` with linear
dilation $\Theta(x) = x$. -/
theorem exists_identityPerturb_diffeo_jacobi_witness :
    ∃ (Θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (τ : ℝ),
      Function.Bijective (Calculus.identityPerturb Θ τ) ∧
      HasDerivAt (fun s : ℝ ↦ (fderiv ℝ (Calculus.identityPerturb Θ s) 0).det) 2 0 ∧
      τ ≠ 0 := by
  refine ⟨fun y ↦ y, (1 / 2 : ℝ), ?_, ?_, by norm_num⟩
  · have hlip : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x - y‖ ≤ 1 * ‖x - y‖ := fun x y ↦ by simp
    exact Calculus.bijective_identityPerturb (M := 1) zero_le_one hlip (by norm_num)
  · have h := Calculus.hasDerivAt_det_fderiv_identityPerturb_zero (d := 2) (Θ := fun y ↦ y)
      (x := 0) differentiableAt_id
    simpa [fderivDivergence_id] using h

/-- Sharpness witness for `MeasureTheory.sqrt_setIntegral_sq_norm_gradient_comp_identityPerturb_le`:
for isotropic dilation $\Theta(x) = x$ with $M = 1$, $\tau = \tau_0 = 1/2$, and $v(x) = x_0$,
the pointwise gradient stretches by the exact factor $1 + \tau_0 M = 3/2$. -/
theorem exists_sharp_pullback_gradient_witness :
    ∃ (Θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (v : EuclideanSpace ℝ (Fin 2) → ℝ) (τ₀ M : ℝ),
      0 < τ₀ ∧ τ₀ * M < 1 ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        ‖∇ (v ∘ Calculus.identityPerturb Θ τ₀) x‖ =
          (1 + τ₀ * M) * ‖∇ v (Calculus.identityPerturb Θ τ₀ x)‖ ∧
        ‖∇ v (Calculus.identityPerturb Θ τ₀ x)‖ = 1 := by
  let Θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ y
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  refine ⟨Θ, p₀, (1 / 2 : ℝ), 1, by norm_num, by norm_num, fun x ↦ ?_⟩
  have hv_grad : ∀ y : EuclideanSpace ℝ (Fin 2), ∇ p₀ y = EuclideanSpace.single (0 : Fin 2) 1 := by
    intro y
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_gradient_left, p₀.hasFDerivAt.fderiv]
    simp [p₀, PiLp.inner_apply, PiLp.single_apply]
  have hΘ_diff : DifferentiableAt ℝ Θ x := differentiableAt_id
  have hF_diff : DifferentiableAt ℝ (Calculus.identityPerturb Θ (1 / 2)) x :=
    (Calculus.hasFDerivAt_identityPerturb hΘ_diff.hasFDerivAt _).differentiableAt
  have hcomp_grad : ∇ (p₀ ∘ Calculus.identityPerturb Θ (1 / 2)) x =
      (3 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 := by
    rw [gradient_comp_eq_adjoint_fderiv p₀.differentiableAt hF_diff,
      Calculus.fderiv_identityPerturb hΘ_diff _, show fderiv ℝ Θ x = ContinuousLinearMap.id ℝ _
        from fderiv_fun_id, hv_grad]
    have hadj : ContinuousLinearMap.adjoint
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
          (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) =
        (3 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [map_add, map_smul, ContinuousLinearMap.adjoint_id]
      ext w i; simp; ring
    rw [hadj]; simp
  rw [hcomp_grad, hv_grad, norm_smul, Real.norm_eq_abs, PiLp.norm_single]
  norm_num

/-- Concrete global witness for the Rellich--Kaltenbacher--Peichl identity on the Euclidean unit
ball $B(0, 1) \subset \mathbb{R}^3$ (`MeasureTheory.ballGaussGreenBundle3`) with $u(x) = v(x) = x_0$
and $\Theta(x) = x$: the shape-strain volume integral equals the boundary flux integral
and is strictly nonzero ($\mathrm{vol}(B(0, 1)) \ne 0$). -/
theorem exists_rellich_kaltenbacher_peichl_ball3_witness :
    ∃ (u v : EuclideanSpace ℝ (Fin 3) → ℝ)
      (Θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧ ContDiff ℝ 1 Θ ∧
      ((∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ⟪Matrix.toEuclideanCLM (𝕜 := ℝ)
              (Matrix.shapeStrainMatrix ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ Θ x)))
              (∇ u x), ∇ v x⟫_ℝ) =
        ∫ x in (ballGaussGreenBundle3 0 1).boundarySet,
          (⟪∇ u x, ∇ v x⟫_ℝ * ⟪Θ x, (ballGaussGreenBundle3 0 1).outwardNormal x⟫_ℝ -
            ⟪∇ u x, (ballGaussGreenBundle3 0 1).outwardNormal x⟫_ℝ * ⟪Θ x, ∇ v x⟫_ℝ -
            ⟪∇ v x, (ballGaussGreenBundle3 0 1).outwardNormal x⟫_ℝ * ⟪Θ x, ∇ u x⟫_ℝ)
            ∂(ballGaussGreenBundle3 0 1).boundaryMeasure) ∧
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ⟪Matrix.toEuclideanCLM (𝕜 := ℝ)
              (Matrix.shapeStrainMatrix ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ Θ x)))
              (∇ u x), ∇ v x⟫_ℝ) ≠ 0 := by
  let p₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let Θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y ↦ y
  have hu : ContDiff ℝ 2 (p₀ : EuclideanSpace ℝ (Fin 3) → ℝ) := p₀.contDiff
  have hΘ : ContDiff ℝ 1 Θ := contDiff_id
  have hu_grad : ∀ y : EuclideanSpace ℝ (Fin 3), ∇ p₀ y = EuclideanSpace.single (0 : Fin 3) 1 := by
    intro y
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_gradient_left, p₀.hasFDerivAt.fderiv]
    simp [p₀, PiLp.inner_apply, PiLp.single_apply]
  have hu_lap : ∀ y : EuclideanSpace ℝ (Fin 3), Δ (p₀ : EuclideanSpace ℝ (Fin 3) → ℝ) y = 0 := by
    intro y
    rw [← fderivDivergence_gradient_eq_laplacian hu.contDiffAt]
    have hgrad_fun : ∇ (p₀ : EuclideanSpace ℝ (Fin 3) → ℝ) =
        fun _ ↦ EuclideanSpace.single (0 : Fin 3) 1 := funext hu_grad
    rw [hgrad_fun, fderivDivergence_apply]; simp
  have hΔ_int : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ⟪Θ x, ∇ p₀ x⟫_ℝ * Δ (p₀ : EuclideanSpace ℝ (Fin 3) → ℝ) x +
          ⟪Θ x, ∇ p₀ x⟫_ℝ * Δ (p₀ : EuclideanSpace ℝ (Fin 3) → ℝ) x)
      (ball 0 1) volume := by
    simp [hu_lap]
  have hGG := setIntegral_inner_shapeStrainMatrix_gradient_eq
    (isGaussGreenBoundaryDomain_ball3 0 one_pos) hu hu hΘ hΔ_int
  have hΔ_zero : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (⟪Θ x, ∇ p₀ x⟫_ℝ * Δ (p₀ : EuclideanSpace ℝ (Fin 3) → ℝ) x +
        ⟪Θ x, ∇ p₀ x⟫_ℝ * Δ (p₀ : EuclideanSpace ℝ (Fin 3) → ℝ) x) = 0 := by
    simp [hu_lap]
  rw [hΔ_zero, zero_add] at hGG
  refine ⟨p₀, p₀, Θ, hu, hu, hΘ, hGG, ?_⟩
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 3),
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.shapeStrainMatrix ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ Θ x)))
          (∇ p₀ x), ∇ p₀ x⟫_ℝ = 1 := by
    intro x
    have hΘx : DifferentiableAt ℝ Θ x := differentiableAt_id
    rw [Matrix.inner_toEuclideanCLM_shapeStrainMatrix,
      Calculus.trace_toEuclideanCLM_symm_fderiv_eq_fderivDivergence hΘx,
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply,
      show fderivDivergence Θ x = 3 from by simp [Θ],
      show fderiv ℝ Θ x = ContinuousLinearMap.id ℝ _ from fderiv_fun_id,
      ContinuousLinearMap.id_apply, hu_grad]
    simp
    norm_num
  simp_rw [hpt]
  rw [setIntegral_const, smul_eq_mul, mul_one]
  exact (ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne).ne'

end Witnesses

end MeasureTheory

end
