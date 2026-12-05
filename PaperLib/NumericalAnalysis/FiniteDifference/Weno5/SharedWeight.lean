module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fifth-Order Jiang–Shu WENO5 Reconstruction, Interface-Shared Lax–Friedrichs, and Well-Balancing

Reusable finite-difference WENO5 infrastructure on `ℝ` and 2D periodic grids
`ZMod Ny × ZMod Nx → ℝ`: candidate third-order interface polynomials, Jiang–Shu smoothness
indicators and nonlinear weights, fifth-order polynomial exactness, interface-shared
Lax–Friedrichs conservative 2D divergence, and Xing–Shu shared-weight well-balanced derivatives.

## Main definitions

* `PaperLib.NumericalAnalysis.weno5Poly0`, `PaperLib.NumericalAnalysis.weno5Poly1`,
  `PaperLib.NumericalAnalysis.weno5Poly2`: candidate third-order interface polynomials.
* `PaperLib.NumericalAnalysis.weno5LinearPos`, `PaperLib.NumericalAnalysis.weno5LinearNeg`:
  ideal fifth-order linear left- and right-biased interface stencils.
* `PaperLib.NumericalAnalysis.weno5Beta0`, `PaperLib.NumericalAnalysis.weno5Beta1`,
  `PaperLib.NumericalAnalysis.weno5Beta2`: Jiang–Shu quadratic smoothness indicators.
* `PaperLib.NumericalAnalysis.weno5Alpha0`, `PaperLib.NumericalAnalysis.weno5Alpha1`,
  `PaperLib.NumericalAnalysis.weno5Alpha2`, `PaperLib.NumericalAnalysis.weno5Weight0`,
  `PaperLib.NumericalAnalysis.weno5Weight1`, `PaperLib.NumericalAnalysis.weno5Weight2`:
  unnormalized and normalized nonlinear WENO5 weights.
* `PaperLib.NumericalAnalysis.weno5WeightedRecon`, `PaperLib.NumericalAnalysis.weno5ReconPos'`,
  `PaperLib.NumericalAnalysis.weno5ReconNeg'`: weighted stencil blending and left- and right-biased
  fifth-order WENO5 interface reconstructions.
* `PaperLib.NumericalAnalysis.weno5LFInterfaceFluxX`,
  `PaperLib.NumericalAnalysis.weno5LFInterfaceFluxY`, `PaperLib.NumericalAnalysis.weno5LFDivOp2D`:
  2D periodic interface-shared Lax–Friedrichs WENO5 numerical fluxes and discrete divergence.
* `PaperLib.NumericalAnalysis.weno5SharedReconPos`,
  `PaperLib.NumericalAnalysis.weno5SharedReconNeg`,
  `PaperLib.NumericalAnalysis.weno5SharedInterfaceX`,
  `PaperLib.NumericalAnalysis.weno5SharedInterfaceY`,
  `PaperLib.NumericalAnalysis.weno5SharedWeightDerivX`,
  `PaperLib.NumericalAnalysis.weno5SharedWeightDerivY`,
  `PaperLib.NumericalAnalysis.weno5ZeroViscDerivX`,
  `PaperLib.NumericalAnalysis.weno5ZeroViscDerivY`: shared-weight and zero-viscosity WENO5
  derivatives for well-balanced discretizations.

## Main results

* `PaperLib.NumericalAnalysis.weno5Weight_sum_eq_one`,
  `PaperLib.NumericalAnalysis.weno5Weight0_mem_Ioo`,
  `PaperLib.NumericalAnalysis.weno5Weight1_mem_Ioo`,
  `PaperLib.NumericalAnalysis.weno5Weight2_mem_Ioo`,
  `PaperLib.NumericalAnalysis.weno5ReconPos_eq_weno5LinearPos_of_beta_eq`:
  partition of unity, `(0, 1)` bounds, and recovery of ideal fifth-order linear weights when
  `β₀ = β₁ = β₂`.
* `PaperLib.NumericalAnalysis.weno5WeightedRecon_const`,
  `PaperLib.NumericalAnalysis.weno5WeightedRecon_affine`,
  `PaperLib.NumericalAnalysis.weno5ReconPos_const'`,
  `PaperLib.NumericalAnalysis.weno5ReconNeg_const'`,
  `PaperLib.NumericalAnalysis.weno5ReconPos_add_const'`,
  `PaperLib.NumericalAnalysis.weno5ReconNeg_add_const'`,
  `PaperLib.NumericalAnalysis.weno5ReconPos_affine'`,
  `PaperLib.NumericalAnalysis.weno5ReconNeg_affine'`:
  constant exactness, affine exactness, and shift equivariance.
* `PaperLib.NumericalAnalysis.weno5LinearPos_poly4_cellAvg`,
  `PaperLib.NumericalAnalysis.weno5LinearPos_diff_poly5`,
  `PaperLib.NumericalAnalysis.weno5LinearNeg_diff_poly5`:
  degree-4 cell-average exactness and degree-5 nodal derivative exactness.
* `PaperLib.NumericalAnalysis.weno5Weight0_step_gt`,
  `PaperLib.NumericalAnalysis.weno5Weight_smooth_step_gt`,
  `PaperLib.NumericalAnalysis.weno5ReconPos_step_ne_linear'`:
  quantitative discontinuity weight-suppression and linear-separation witnesses at `ε = 1 / 100`.
* `PaperLib.NumericalAnalysis.sum_weno5LFDivOp2D_eq_zero`,
  `PaperLib.NumericalAnalysis.weno5LFDivOp2D_const`,
  `PaperLib.NumericalAnalysis.weno5SharedWeightDerivX_add_const`,
  `PaperLib.NumericalAnalysis.weno5SharedWeightDerivX_smul`,
  `PaperLib.NumericalAnalysis.weno5SharedWeightDerivY_add_const`,
  `PaperLib.NumericalAnalysis.weno5SharedWeightDerivY_smul`,
  `PaperLib.NumericalAnalysis.weno5SharedWeightDerivX_const_add_smul`,
  `PaperLib.NumericalAnalysis.weno5SharedWeightDerivY_const_add_smul`,
  `PaperLib.NumericalAnalysis.weno5SharedWeightDerivX_wellBalanced`,
  `PaperLib.NumericalAnalysis.weno5SharedWeightDerivY_wellBalanced`,
  `PaperLib.NumericalAnalysis.weno5SharedWeight_wellBalanced`:
  exact periodic conservation, equilibrium cancellation for spatially varying viscosities, and
  exact Xing–Shu shared-weight source cancellation.

## References

* G.-S. Jiang and C.-W. Shu, *Efficient Implementation of Weighted ENO Schemes*,
  J. Comput. Phys. **126** (1996), 202–228, `doi:10.1006/jcph.1996.0130`.
* Y. Xing and C.-W. Shu, *High order finite difference WENO schemes with the exact conservation
  property for the shallow water equations*, J. Comput. Phys. **208** (2005), 206–227,
  `doi:10.1016/j.jcp.2005.02.006`.
* R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*,
  Cambridge University Press, 2002, `doi:10.1017/cbo9780511791253`.
-/

public section

namespace PaperLib.NumericalAnalysis

/-! ### 1. Jiang–Shu WENO5 Smoothness Indicators, Weights, and Reconstruction -/

section Weno5Basic

/-- Candidate third-order left interface polynomial `q₀` for fifth-order WENO5. -/
noncomputable def weno5Poly0 (vm2 vm1 v0 : ℝ) : ℝ :=
  (1 / 3) * vm2 - (7 / 6) * vm1 + (11 / 6) * v0

/-- Candidate third-order central interface polynomial `q₁` for fifth-order WENO5. -/
noncomputable def weno5Poly1 (vm1 v0 vp1 : ℝ) : ℝ :=
  -(1 / 6) * vm1 + (5 / 6) * v0 + (1 / 3) * vp1

/-- Candidate third-order right interface polynomial `q₂` for fifth-order WENO5. -/
noncomputable def weno5Poly2 (v0 vp1 vp2 : ℝ) : ℝ :=
  (1 / 3) * v0 + (5 / 6) * vp1 - (1 / 6) * vp2

/-- Ideal fifth-order linear left-biased interface stencil `v̂_lin^+`. -/
noncomputable def weno5LinearPos (vm2 vm1 v0 vp1 vp2 : ℝ) : ℝ :=
  (1 / 30) * vm2 - (13 / 60) * vm1 + (47 / 60) * v0 + (9 / 20) * vp1 - (1 / 20) * vp2

/-- Ideal fifth-order linear right-biased interface stencil `v̂_lin^-` by mirror symmetry. -/
noncomputable def weno5LinearNeg (vm1 v0 vp1 vp2 vp3 : ℝ) : ℝ :=
  weno5LinearPos vp3 vp2 vp1 v0 vm1

/-- Left Jiang–Shu WENO5 smoothness indicator `β₀`. -/
noncomputable def weno5Beta0 (vm2 vm1 v0 : ℝ) : ℝ :=
  (13 / 12) * (vm2 - 2 * vm1 + v0) ^ 2 + (1 / 4) * (vm2 - 4 * vm1 + 3 * v0) ^ 2

/-- Central Jiang–Shu WENO5 smoothness indicator `β₁`. -/
noncomputable def weno5Beta1 (vm1 v0 vp1 : ℝ) : ℝ :=
  (13 / 12) * (vm1 - 2 * v0 + vp1) ^ 2 + (1 / 4) * (vm1 - vp1) ^ 2

/-- Right Jiang–Shu WENO5 smoothness indicator `β₂`. -/
noncomputable def weno5Beta2 (v0 vp1 vp2 : ℝ) : ℝ :=
  (13 / 12) * (v0 - 2 * vp1 + vp2) ^ 2 + (1 / 4) * (3 * v0 - 4 * vp1 + vp2) ^ 2

/-- Unnormalized left nonlinear WENO5 weight `α₀ = (1/10) / (ε + β₀)²`. -/
noncomputable def weno5Alpha0 (ε vm2 vm1 v0 : ℝ) : ℝ :=
  (1 / 10) / (ε + weno5Beta0 vm2 vm1 v0) ^ 2

/-- Unnormalized central nonlinear WENO5 weight `α₁ = (3/5) / (ε + β₁)²`. -/
noncomputable def weno5Alpha1 (ε vm1 v0 vp1 : ℝ) : ℝ :=
  (3 / 5) / (ε + weno5Beta1 vm1 v0 vp1) ^ 2

/-- Unnormalized right nonlinear WENO5 weight `α₂ = (3/10) / (ε + β₂)²`. -/
noncomputable def weno5Alpha2 (ε v0 vp1 vp2 : ℝ) : ℝ :=
  (3 / 10) / (ε + weno5Beta2 v0 vp1 vp2) ^ 2

/-- Normalized left nonlinear WENO5 weight `ω₀ = α₀ / (α₀ + α₁ + α₂)`. -/
noncomputable def weno5Weight0 (ε vm2 vm1 v0 vp1 vp2 : ℝ) : ℝ :=
  weno5Alpha0 ε vm2 vm1 v0 /
    (weno5Alpha0 ε vm2 vm1 v0 + weno5Alpha1 ε vm1 v0 vp1 + weno5Alpha2 ε v0 vp1 vp2)

/-- Normalized central nonlinear WENO5 weight `ω₁ = α₁ / (α₀ + α₁ + α₂)`. -/
noncomputable def weno5Weight1 (ε vm2 vm1 v0 vp1 vp2 : ℝ) : ℝ :=
  weno5Alpha1 ε vm1 v0 vp1 /
    (weno5Alpha0 ε vm2 vm1 v0 + weno5Alpha1 ε vm1 v0 vp1 + weno5Alpha2 ε v0 vp1 vp2)

/-- Normalized right nonlinear WENO5 weight `ω₂ = α₂ / (α₀ + α₁ + α₂)`. -/
noncomputable def weno5Weight2 (ε vm2 vm1 v0 vp1 vp2 : ℝ) : ℝ :=
  weno5Alpha2 ε v0 vp1 vp2 /
    (weno5Alpha0 ε vm2 vm1 v0 + weno5Alpha1 ε vm1 v0 vp1 + weno5Alpha2 ε v0 vp1 vp2)

/-- Weighted WENO5 interface reconstruction `R(ω, u) = ω₀ q₀(u) + ω₁ q₁(u) + ω₂ q₂(u)`. -/
noncomputable def weno5WeightedRecon (ω₀ ω₁ ω₂ vm2 vm1 v0 vp1 vp2 : ℝ) : ℝ :=
  ω₀ * weno5Poly0 vm2 vm1 v0 + ω₁ * weno5Poly1 vm1 v0 vp1 + ω₂ * weno5Poly2 v0 vp1 vp2

/-- Left-biased (`+`) fifth-order Jiang–Shu WENO5 interface reconstruction. -/
noncomputable def weno5ReconPos' (ε vm2 vm1 v0 vp1 vp2 : ℝ) : ℝ :=
  weno5WeightedRecon (weno5Weight0 ε vm2 vm1 v0 vp1 vp2)
    (weno5Weight1 ε vm2 vm1 v0 vp1 vp2) (weno5Weight2 ε vm2 vm1 v0 vp1 vp2) vm2 vm1 v0 vp1 vp2

/-- Right-biased (`-`) fifth-order Jiang–Shu WENO5 interface reconstruction by mirror symmetry. -/
noncomputable def weno5ReconNeg' (ε vm1 v0 vp1 vp2 vp3 : ℝ) : ℝ :=
  weno5ReconPos' ε vp3 vp2 vp1 v0 vm1

lemma weno5Poly0_def (vm2 vm1 v0 : ℝ) :
    weno5Poly0 vm2 vm1 v0 = (1 / 3) * vm2 - (7 / 6) * vm1 + (11 / 6) * v0 := by rfl

lemma weno5Poly1_def (vm1 v0 vp1 : ℝ) :
    weno5Poly1 vm1 v0 vp1 = -(1 / 6) * vm1 + (5 / 6) * v0 + (1 / 3) * vp1 := by rfl

lemma weno5Poly2_def (v0 vp1 vp2 : ℝ) :
    weno5Poly2 v0 vp1 vp2 = (1 / 3) * v0 + (5 / 6) * vp1 - (1 / 6) * vp2 := by rfl

lemma weno5LinearPos_def (vm2 vm1 v0 vp1 vp2 : ℝ) : weno5LinearPos vm2 vm1 v0 vp1 vp2 =
    (1 / 30) * vm2 - (13 / 60) * vm1 + (47 / 60) * v0 + (9 / 20) * vp1 - (1 / 20) * vp2 := by rfl

lemma weno5LinearNeg_def (vm1 v0 vp1 vp2 vp3 : ℝ) :
    weno5LinearNeg vm1 v0 vp1 vp2 vp3 = weno5LinearPos vp3 vp2 vp1 v0 vm1 := by rfl

lemma weno5Beta0_def (vm2 vm1 v0 : ℝ) : weno5Beta0 vm2 vm1 v0 =
    (13 / 12) * (vm2 - 2 * vm1 + v0) ^ 2 + (1 / 4) * (vm2 - 4 * vm1 + 3 * v0) ^ 2 := by rfl

lemma weno5Beta1_def (vm1 v0 vp1 : ℝ) : weno5Beta1 vm1 v0 vp1 =
    (13 / 12) * (vm1 - 2 * v0 + vp1) ^ 2 + (1 / 4) * (vm1 - vp1) ^ 2 := by rfl

lemma weno5Beta2_def (v0 vp1 vp2 : ℝ) : weno5Beta2 v0 vp1 vp2 =
    (13 / 12) * (v0 - 2 * vp1 + vp2) ^ 2 + (1 / 4) * (3 * v0 - 4 * vp1 + vp2) ^ 2 := by rfl

lemma weno5Alpha0_def (ε vm2 vm1 v0 : ℝ) :
    weno5Alpha0 ε vm2 vm1 v0 = (1 / 10) / (ε + weno5Beta0 vm2 vm1 v0) ^ 2 := by rfl

lemma weno5Alpha1_def (ε vm1 v0 vp1 : ℝ) :
    weno5Alpha1 ε vm1 v0 vp1 = (3 / 5) / (ε + weno5Beta1 vm1 v0 vp1) ^ 2 := by rfl

lemma weno5Alpha2_def (ε v0 vp1 vp2 : ℝ) :
    weno5Alpha2 ε v0 vp1 vp2 = (3 / 10) / (ε + weno5Beta2 v0 vp1 vp2) ^ 2 := by rfl

lemma weno5Weight0_def (ε vm2 vm1 v0 vp1 vp2 : ℝ) : weno5Weight0 ε vm2 vm1 v0 vp1 vp2 =
    weno5Alpha0 ε vm2 vm1 v0 /
      (weno5Alpha0 ε vm2 vm1 v0 + weno5Alpha1 ε vm1 v0 vp1 + weno5Alpha2 ε v0 vp1 vp2) := by rfl

lemma weno5Weight1_def (ε vm2 vm1 v0 vp1 vp2 : ℝ) : weno5Weight1 ε vm2 vm1 v0 vp1 vp2 =
    weno5Alpha1 ε vm1 v0 vp1 /
      (weno5Alpha0 ε vm2 vm1 v0 + weno5Alpha1 ε vm1 v0 vp1 + weno5Alpha2 ε v0 vp1 vp2) := by rfl

lemma weno5Weight2_def (ε vm2 vm1 v0 vp1 vp2 : ℝ) : weno5Weight2 ε vm2 vm1 v0 vp1 vp2 =
    weno5Alpha2 ε v0 vp1 vp2 /
      (weno5Alpha0 ε vm2 vm1 v0 + weno5Alpha1 ε vm1 v0 vp1 + weno5Alpha2 ε v0 vp1 vp2) := by rfl

lemma weno5WeightedRecon_def (ω₀ ω₁ ω₂ vm2 vm1 v0 vp1 vp2 : ℝ) :
    weno5WeightedRecon ω₀ ω₁ ω₂ vm2 vm1 v0 vp1 vp2 =
      ω₀ * weno5Poly0 vm2 vm1 v0 + ω₁ * weno5Poly1 vm1 v0 vp1 + ω₂ * weno5Poly2 v0 vp1 vp2 := by rfl

lemma weno5ReconPos_def' (ε vm2 vm1 v0 vp1 vp2 : ℝ) : weno5ReconPos' ε vm2 vm1 v0 vp1 vp2 =
    weno5WeightedRecon (weno5Weight0 ε vm2 vm1 v0 vp1 vp2) (weno5Weight1 ε vm2 vm1 v0 vp1 vp2)
      (weno5Weight2 ε vm2 vm1 v0 vp1 vp2) vm2 vm1 v0 vp1 vp2 := by rfl

lemma weno5ReconNeg_def' (ε vm1 v0 vp1 vp2 vp3 : ℝ) :
    weno5ReconNeg' ε vm1 v0 vp1 vp2 vp3 = weno5ReconPos' ε vp3 vp2 vp1 v0 vm1 := by rfl

@[simp, grind =] lemma weno5Poly0_const (c : ℝ) : weno5Poly0 c c c = c := by
  rw [weno5Poly0_def]; ring

@[simp, grind =] lemma weno5Poly1_const (c : ℝ) : weno5Poly1 c c c = c := by
  rw [weno5Poly1_def]; ring

@[simp, grind =] lemma weno5Poly2_const (c : ℝ) : weno5Poly2 c c c = c := by
  rw [weno5Poly2_def]; ring

@[simp, grind =] lemma weno5Poly0_add_const (vm2 vm1 v0 c : ℝ) :
    weno5Poly0 (vm2 + c) (vm1 + c) (v0 + c) = weno5Poly0 vm2 vm1 v0 + c := by
  rw [weno5Poly0_def, weno5Poly0_def]; ring

@[simp, grind =] lemma weno5Poly1_add_const (vm1 v0 vp1 c : ℝ) :
    weno5Poly1 (vm1 + c) (v0 + c) (vp1 + c) = weno5Poly1 vm1 v0 vp1 + c := by
  rw [weno5Poly1_def, weno5Poly1_def]; ring

@[simp, grind =] lemma weno5Poly2_add_const (v0 vp1 vp2 c : ℝ) :
    weno5Poly2 (v0 + c) (vp1 + c) (vp2 + c) = weno5Poly2 v0 vp1 vp2 + c := by
  rw [weno5Poly2_def, weno5Poly2_def]; ring

@[simp, grind =] lemma weno5LinearPos_const (c : ℝ) : weno5LinearPos c c c c c = c := by
  rw [weno5LinearPos_def]; ring

@[simp, grind =] lemma weno5LinearNeg_const (c : ℝ) : weno5LinearNeg c c c c c = c := by
  rw [weno5LinearNeg_def, weno5LinearPos_const]

@[simp, grind =] lemma weno5LinearPos_add_const (vm2 vm1 v0 vp1 vp2 c : ℝ) :
    weno5LinearPos (vm2 + c) (vm1 + c) (v0 + c) (vp1 + c) (vp2 + c) =
      weno5LinearPos vm2 vm1 v0 vp1 vp2 + c := by
  rw [weno5LinearPos_def, weno5LinearPos_def]; ring

@[simp, grind =] lemma weno5LinearNeg_add_const (vm1 v0 vp1 vp2 vp3 c : ℝ) :
    weno5LinearNeg (vm1 + c) (v0 + c) (vp1 + c) (vp2 + c) (vp3 + c) =
      weno5LinearNeg vm1 v0 vp1 vp2 vp3 + c := by
  rw [weno5LinearNeg_def, weno5LinearNeg_def, weno5LinearPos_add_const]

@[simp, grind =] lemma weno5Beta0_const (c : ℝ) : weno5Beta0 c c c = 0 := by
  rw [weno5Beta0_def]; ring

@[simp, grind =] lemma weno5Beta1_const (c : ℝ) : weno5Beta1 c c c = 0 := by
  rw [weno5Beta1_def]; ring

@[simp, grind =] lemma weno5Beta2_const (c : ℝ) : weno5Beta2 c c c = 0 := by
  rw [weno5Beta2_def]; ring

@[simp, grind =] lemma weno5Beta0_add_const (vm2 vm1 v0 c : ℝ) :
    weno5Beta0 (vm2 + c) (vm1 + c) (v0 + c) = weno5Beta0 vm2 vm1 v0 := by
  rw [weno5Beta0_def, weno5Beta0_def]; ring

@[simp, grind =] lemma weno5Beta1_add_const (vm1 v0 vp1 c : ℝ) :
    weno5Beta1 (vm1 + c) (v0 + c) (vp1 + c) = weno5Beta1 vm1 v0 vp1 := by
  rw [weno5Beta1_def, weno5Beta1_def]; ring

@[simp, grind =] lemma weno5Beta2_add_const (v0 vp1 vp2 c : ℝ) :
    weno5Beta2 (v0 + c) (vp1 + c) (vp2 + c) = weno5Beta2 v0 vp1 vp2 := by
  rw [weno5Beta2_def, weno5Beta2_def]; ring

@[simp, grind =] lemma weno5Alpha0_const (ε c : ℝ) : weno5Alpha0 ε c c c = (1 / 10) / ε ^ 2 := by
  simp [weno5Alpha0_def]

@[simp, grind =] lemma weno5Alpha1_const (ε c : ℝ) : weno5Alpha1 ε c c c = (3 / 5) / ε ^ 2 := by
  simp [weno5Alpha1_def]

@[simp, grind =] lemma weno5Alpha2_const (ε c : ℝ) : weno5Alpha2 ε c c c = (3 / 10) / ε ^ 2 := by
  simp [weno5Alpha2_def]

@[simp, grind =] lemma weno5Alpha0_add_const (ε vm2 vm1 v0 c : ℝ) :
    weno5Alpha0 ε (vm2 + c) (vm1 + c) (v0 + c) = weno5Alpha0 ε vm2 vm1 v0 := by
  simp [weno5Alpha0_def]

@[simp, grind =] lemma weno5Alpha1_add_const (ε vm1 v0 vp1 c : ℝ) :
    weno5Alpha1 ε (vm1 + c) (v0 + c) (vp1 + c) = weno5Alpha1 ε vm1 v0 vp1 := by
  simp [weno5Alpha1_def]

@[simp, grind =] lemma weno5Alpha2_add_const (ε v0 vp1 vp2 c : ℝ) :
    weno5Alpha2 ε (v0 + c) (vp1 + c) (vp2 + c) = weno5Alpha2 ε v0 vp1 vp2 := by
  simp [weno5Alpha2_def]

@[simp, grind =] lemma weno5Weight0_add_const (ε vm2 vm1 v0 vp1 vp2 c : ℝ) :
    weno5Weight0 ε (vm2 + c) (vm1 + c) (v0 + c) (vp1 + c) (vp2 + c) =
      weno5Weight0 ε vm2 vm1 v0 vp1 vp2 := by simp [weno5Weight0_def]

@[simp, grind =] lemma weno5Weight1_add_const (ε vm2 vm1 v0 vp1 vp2 c : ℝ) :
    weno5Weight1 ε (vm2 + c) (vm1 + c) (v0 + c) (vp1 + c) (vp2 + c) =
      weno5Weight1 ε vm2 vm1 v0 vp1 vp2 := by simp [weno5Weight1_def]

@[simp, grind =] lemma weno5Weight2_add_const (ε vm2 vm1 v0 vp1 vp2 c : ℝ) :
    weno5Weight2 ε (vm2 + c) (vm1 + c) (v0 + c) (vp1 + c) (vp2 + c) =
      weno5Weight2 ε vm2 vm1 v0 vp1 vp2 := by simp [weno5Weight2_def]

/-- Smoothness indicator `weno5Beta0` is nonnegative. -/
theorem weno5Beta0_nonneg (vm2 vm1 v0 : ℝ) : 0 ≤ weno5Beta0 vm2 vm1 v0 := by
  rw [weno5Beta0_def]; positivity

/-- Smoothness indicator `weno5Beta1` is nonnegative. -/
theorem weno5Beta1_nonneg (vm1 v0 vp1 : ℝ) : 0 ≤ weno5Beta1 vm1 v0 vp1 := by
  rw [weno5Beta1_def]; positivity

/-- Smoothness indicator `weno5Beta2` is nonnegative. -/
theorem weno5Beta2_nonneg (v0 vp1 vp2 : ℝ) : 0 ≤ weno5Beta2 v0 vp1 vp2 := by
  rw [weno5Beta2_def]; positivity

/-- For `0 < ε`, `ε + weno5Beta0 vm2 vm1 v0` is strictly positive. -/
theorem add_weno5Beta0_pos {ε : ℝ} (hε : 0 < ε) (vm2 vm1 v0 : ℝ) :
    0 < ε + weno5Beta0 vm2 vm1 v0 := add_pos_of_pos_of_nonneg hε (weno5Beta0_nonneg vm2 vm1 v0)

/-- For `0 < ε`, `ε + weno5Beta1 vm1 v0 vp1` is strictly positive. -/
theorem add_weno5Beta1_pos {ε : ℝ} (hε : 0 < ε) (vm1 v0 vp1 : ℝ) :
    0 < ε + weno5Beta1 vm1 v0 vp1 := add_pos_of_pos_of_nonneg hε (weno5Beta1_nonneg vm1 v0 vp1)

/-- For `0 < ε`, `ε + weno5Beta2 v0 vp1 vp2` is strictly positive. -/
theorem add_weno5Beta2_pos {ε : ℝ} (hε : 0 < ε) (v0 vp1 vp2 : ℝ) :
    0 < ε + weno5Beta2 v0 vp1 vp2 := add_pos_of_pos_of_nonneg hε (weno5Beta2_nonneg v0 vp1 vp2)

/-- For `0 < ε`, `weno5Alpha0` is strictly positive. -/
theorem weno5Alpha0_pos {ε : ℝ} (hε : 0 < ε) (vm2 vm1 v0 : ℝ) : 0 < weno5Alpha0 ε vm2 vm1 v0 :=
  div_pos (by norm_num) (sq_pos_of_pos (add_weno5Beta0_pos hε vm2 vm1 v0))

/-- For `0 < ε`, `weno5Alpha1` is strictly positive. -/
theorem weno5Alpha1_pos {ε : ℝ} (hε : 0 < ε) (vm1 v0 vp1 : ℝ) : 0 < weno5Alpha1 ε vm1 v0 vp1 :=
  div_pos (by norm_num) (sq_pos_of_pos (add_weno5Beta1_pos hε vm1 v0 vp1))

/-- For `0 < ε`, `weno5Alpha2` is strictly positive. -/
theorem weno5Alpha2_pos {ε : ℝ} (hε : 0 < ε) (v0 vp1 vp2 : ℝ) : 0 < weno5Alpha2 ε v0 vp1 vp2 :=
  div_pos (by norm_num) (sq_pos_of_pos (add_weno5Beta2_pos hε v0 vp1 vp2))

private lemma weno5Alpha_sum_pos {ε : ℝ} (hε : 0 < ε) (vm2 vm1 v0 vp1 vp2 : ℝ) :
    0 < weno5Alpha0 ε vm2 vm1 v0 + weno5Alpha1 ε vm1 v0 vp1 + weno5Alpha2 ε v0 vp1 vp2 :=
  add_pos (add_pos (weno5Alpha0_pos hε vm2 vm1 v0) (weno5Alpha1_pos hε vm1 v0 vp1))
    (weno5Alpha2_pos hε v0 vp1 vp2)

/-- For `0 < ε`, `weno5Weight0` is strictly positive. -/
theorem weno5Weight0_pos {ε : ℝ} (hε : 0 < ε) (vm2 vm1 v0 vp1 vp2 : ℝ) :
    0 < weno5Weight0 ε vm2 vm1 v0 vp1 vp2 :=
  div_pos (weno5Alpha0_pos hε vm2 vm1 v0) (weno5Alpha_sum_pos hε vm2 vm1 v0 vp1 vp2)

/-- For `0 < ε`, `weno5Weight1` is strictly positive. -/
theorem weno5Weight1_pos {ε : ℝ} (hε : 0 < ε) (vm2 vm1 v0 vp1 vp2 : ℝ) :
    0 < weno5Weight1 ε vm2 vm1 v0 vp1 vp2 :=
  div_pos (weno5Alpha1_pos hε vm1 v0 vp1) (weno5Alpha_sum_pos hε vm2 vm1 v0 vp1 vp2)

/-- For `0 < ε`, `weno5Weight2` is strictly positive. -/
theorem weno5Weight2_pos {ε : ℝ} (hε : 0 < ε) (vm2 vm1 v0 vp1 vp2 : ℝ) :
    0 < weno5Weight2 ε vm2 vm1 v0 vp1 vp2 :=
  div_pos (weno5Alpha2_pos hε v0 vp1 vp2) (weno5Alpha_sum_pos hε vm2 vm1 v0 vp1 vp2)

/-- Partition of unity: for `0 < ε`, `weno5Weight0 + weno5Weight1 + weno5Weight2 = 1`. -/
theorem weno5Weight_sum_eq_one {ε : ℝ} (hε : 0 < ε) (vm2 vm1 v0 vp1 vp2 : ℝ) :
    weno5Weight0 ε vm2 vm1 v0 vp1 vp2 + weno5Weight1 ε vm2 vm1 v0 vp1 vp2 +
      weno5Weight2 ε vm2 vm1 v0 vp1 vp2 = 1 := by
  rw [weno5Weight0_def, weno5Weight1_def, weno5Weight2_def, ← add_div, ← add_div,
    div_self (weno5Alpha_sum_pos hε vm2 vm1 v0 vp1 vp2).ne']

/-- For `0 < ε`, `weno5Weight0 ε vm2 vm1 v0 vp1 vp2 < 1`. -/
theorem weno5Weight0_lt_one {ε : ℝ} (hε : 0 < ε) (vm2 vm1 v0 vp1 vp2 : ℝ) :
    weno5Weight0 ε vm2 vm1 v0 vp1 vp2 < 1 := by
  linarith [weno5Weight_sum_eq_one hε vm2 vm1 v0 vp1 vp2,
    weno5Weight1_pos hε vm2 vm1 v0 vp1 vp2, weno5Weight2_pos hε vm2 vm1 v0 vp1 vp2]

/-- For `0 < ε`, `weno5Weight1 ε vm2 vm1 v0 vp1 vp2 < 1`. -/
theorem weno5Weight1_lt_one {ε : ℝ} (hε : 0 < ε) (vm2 vm1 v0 vp1 vp2 : ℝ) :
    weno5Weight1 ε vm2 vm1 v0 vp1 vp2 < 1 := by
  linarith [weno5Weight_sum_eq_one hε vm2 vm1 v0 vp1 vp2,
    weno5Weight0_pos hε vm2 vm1 v0 vp1 vp2, weno5Weight2_pos hε vm2 vm1 v0 vp1 vp2]

/-- For `0 < ε`, `weno5Weight2 ε vm2 vm1 v0 vp1 vp2 < 1`. -/
theorem weno5Weight2_lt_one {ε : ℝ} (hε : 0 < ε) (vm2 vm1 v0 vp1 vp2 : ℝ) :
    weno5Weight2 ε vm2 vm1 v0 vp1 vp2 < 1 := by
  linarith [weno5Weight_sum_eq_one hε vm2 vm1 v0 vp1 vp2,
    weno5Weight0_pos hε vm2 vm1 v0 vp1 vp2, weno5Weight1_pos hε vm2 vm1 v0 vp1 vp2]

/-- For `0 < ε`, `weno5Weight0 ε vm2 vm1 v0 vp1 vp2 ∈ Set.Ioo 0 1`. -/
theorem weno5Weight0_mem_Ioo {ε : ℝ} (hε : 0 < ε) (vm2 vm1 v0 vp1 vp2 : ℝ) :
    weno5Weight0 ε vm2 vm1 v0 vp1 vp2 ∈ Set.Ioo 0 1 :=
  ⟨weno5Weight0_pos hε vm2 vm1 v0 vp1 vp2, weno5Weight0_lt_one hε vm2 vm1 v0 vp1 vp2⟩

/-- For `0 < ε`, `weno5Weight1 ε vm2 vm1 v0 vp1 vp2 ∈ Set.Ioo 0 1`. -/
theorem weno5Weight1_mem_Ioo {ε : ℝ} (hε : 0 < ε) (vm2 vm1 v0 vp1 vp2 : ℝ) :
    weno5Weight1 ε vm2 vm1 v0 vp1 vp2 ∈ Set.Ioo 0 1 :=
  ⟨weno5Weight1_pos hε vm2 vm1 v0 vp1 vp2, weno5Weight1_lt_one hε vm2 vm1 v0 vp1 vp2⟩

/-- For `0 < ε`, `weno5Weight2 ε vm2 vm1 v0 vp1 vp2 ∈ Set.Ioo 0 1`. -/
theorem weno5Weight2_mem_Ioo {ε : ℝ} (hε : 0 < ε) (vm2 vm1 v0 vp1 vp2 : ℝ) :
    weno5Weight2 ε vm2 vm1 v0 vp1 vp2 ∈ Set.Ioo 0 1 :=
  ⟨weno5Weight2_pos hε vm2 vm1 v0 vp1 vp2, weno5Weight2_lt_one hε vm2 vm1 v0 vp1 vp2⟩

/-- When `β₀ = β₁ = β₂` and `0 < ε`, `weno5Weight0` recovers `1 / 10`. -/
theorem weno5Weight0_eq_of_beta_eq {ε vm2 vm1 v0 vp1 vp2 : ℝ} (hε : 0 < ε)
    (h01 : weno5Beta0 vm2 vm1 v0 = weno5Beta1 vm1 v0 vp1)
    (h12 : weno5Beta1 vm1 v0 vp1 = weno5Beta2 v0 vp1 vp2) :
    weno5Weight0 ε vm2 vm1 v0 vp1 vp2 = 1 / 10 := by
  have hd : ε + weno5Beta0 vm2 vm1 v0 ≠ 0 := (add_weno5Beta0_pos hε vm2 vm1 v0).ne'
  rw [weno5Weight0_def, weno5Alpha0_def, weno5Alpha1_def, weno5Alpha2_def, ← h12, ← h01]
  field_simp; ring

/-- When `β₀ = β₁ = β₂` and `0 < ε`, `weno5Weight1` recovers `3 / 5`. -/
theorem weno5Weight1_eq_of_beta_eq {ε vm2 vm1 v0 vp1 vp2 : ℝ} (hε : 0 < ε)
    (h01 : weno5Beta0 vm2 vm1 v0 = weno5Beta1 vm1 v0 vp1)
    (h12 : weno5Beta1 vm1 v0 vp1 = weno5Beta2 v0 vp1 vp2) :
    weno5Weight1 ε vm2 vm1 v0 vp1 vp2 = 3 / 5 := by
  have hd : ε + weno5Beta0 vm2 vm1 v0 ≠ 0 := (add_weno5Beta0_pos hε vm2 vm1 v0).ne'
  rw [weno5Weight1_def, weno5Alpha0_def, weno5Alpha1_def, weno5Alpha2_def, ← h12, ← h01]
  field_simp; ring

/-- When `β₀ = β₁ = β₂` and `0 < ε`, `weno5Weight2` recovers `3 / 10`. -/
theorem weno5Weight2_eq_of_beta_eq {ε vm2 vm1 v0 vp1 vp2 : ℝ} (hε : 0 < ε)
    (h01 : weno5Beta0 vm2 vm1 v0 = weno5Beta1 vm1 v0 vp1)
    (h12 : weno5Beta1 vm1 v0 vp1 = weno5Beta2 v0 vp1 vp2) :
    weno5Weight2 ε vm2 vm1 v0 vp1 vp2 = 3 / 10 := by
  have hd : ε + weno5Beta0 vm2 vm1 v0 ≠ 0 := (add_weno5Beta0_pos hε vm2 vm1 v0).ne'
  rw [weno5Weight2_def, weno5Alpha0_def, weno5Alpha1_def, weno5Alpha2_def, ← h12, ← h01]
  field_simp; ring

/-- On a constant stencil `(c, c, c, c, c)` with `0 < ε`, `weno5Weight0 = 1 / 10`. -/
@[simp, grind =] theorem weno5Weight0_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    weno5Weight0 ε c c c c c = 1 / 10 := weno5Weight0_eq_of_beta_eq hε (by simp) (by simp)

/-- On a constant stencil `(c, c, c, c, c)` with `0 < ε`, `weno5Weight1 = 3 / 5`. -/
@[simp, grind =] theorem weno5Weight1_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    weno5Weight1 ε c c c c c = 3 / 5 := weno5Weight1_eq_of_beta_eq hε (by simp) (by simp)

/-- On a constant stencil `(c, c, c, c, c)` with `0 < ε`, `weno5Weight2 = 3 / 10`. -/
@[simp, grind =] theorem weno5Weight2_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    weno5Weight2 ε c c c c c = 3 / 10 := weno5Weight2_eq_of_beta_eq hε (by simp) (by simp)

/-- Blending with the ideal linear weights `(1/10, 3/5, 3/10)` recovers `weno5LinearPos`. -/
theorem weno5WeightedRecon_ideal (vm2 vm1 v0 vp1 vp2 : ℝ) :
    weno5WeightedRecon (1 / 10) (3 / 5) (3 / 10) vm2 vm1 v0 vp1 vp2 =
      weno5LinearPos vm2 vm1 v0 vp1 vp2 := by
  rw [weno5WeightedRecon_def, weno5Poly0_def, weno5Poly1_def, weno5Poly2_def, weno5LinearPos_def]
  ring

/-- Whenever `β₀ = β₁ = β₂` and `0 < ε`, `weno5ReconPos'` coincides with `weno5LinearPos`. -/
theorem weno5ReconPos_eq_weno5LinearPos_of_beta_eq {ε vm2 vm1 v0 vp1 vp2 : ℝ} (hε : 0 < ε)
    (h01 : weno5Beta0 vm2 vm1 v0 = weno5Beta1 vm1 v0 vp1)
    (h12 : weno5Beta1 vm1 v0 vp1 = weno5Beta2 v0 vp1 vp2) :
    weno5ReconPos' ε vm2 vm1 v0 vp1 vp2 = weno5LinearPos vm2 vm1 v0 vp1 vp2 := by
  rw [weno5ReconPos_def', weno5Weight0_eq_of_beta_eq hε h01 h12,
    weno5Weight1_eq_of_beta_eq hε h01 h12, weno5Weight2_eq_of_beta_eq hε h01 h12,
    weno5WeightedRecon_ideal]

end Weno5Basic

/-! ### 2. Exactness, Fifth-Order Accuracy, and Discontinuity Witnesses -/

section ExactnessAndWitnesses

/-- Constant exactness of `weno5WeightedRecon` for any weights summing to `1`. -/
theorem weno5WeightedRecon_const {ω₀ ω₁ ω₂ : ℝ} (hω : ω₀ + ω₁ + ω₂ = 1) (c : ℝ) :
    weno5WeightedRecon ω₀ ω₁ ω₂ c c c c c = c := by
  rw [weno5WeightedRecon_def, weno5Poly0_const, weno5Poly1_const, weno5Poly2_const]
  linear_combination c * hω

/-- Shift equivariance of `weno5WeightedRecon` for any weights summing to `1`. -/
theorem weno5WeightedRecon_add_const {ω₀ ω₁ ω₂ : ℝ} (hω : ω₀ + ω₁ + ω₂ = 1)
    (vm2 vm1 v0 vp1 vp2 c : ℝ) :
    weno5WeightedRecon ω₀ ω₁ ω₂ (vm2 + c) (vm1 + c) (v0 + c) (vp1 + c) (vp2 + c) =
      weno5WeightedRecon ω₀ ω₁ ω₂ vm2 vm1 v0 vp1 vp2 + c := by
  rw [weno5WeightedRecon_def, weno5WeightedRecon_def, weno5Poly0_add_const, weno5Poly1_add_const,
    weno5Poly2_add_const]
  linear_combination c * hω

/-- Scalar homogeneity of `weno5WeightedRecon` in the stencil values. -/
theorem weno5WeightedRecon_smul (ω₀ ω₁ ω₂ c vm2 vm1 v0 vp1 vp2 : ℝ) :
    weno5WeightedRecon ω₀ ω₁ ω₂ (c * vm2) (c * vm1) (c * v0) (c * vp1) (c * vp2) =
      c * weno5WeightedRecon ω₀ ω₁ ω₂ vm2 vm1 v0 vp1 vp2 := by
  rw [weno5WeightedRecon_def, weno5WeightedRecon_def, weno5Poly0_def, weno5Poly1_def,
    weno5Poly2_def, weno5Poly0_def, weno5Poly1_def, weno5Poly2_def]
  ring

/-- Affine exactness of `weno5WeightedRecon` for any weights summing to `1`:
`(a - 2b, a - b, a, a + b, a + 2b) ↦ a + b / 2`. -/
theorem weno5WeightedRecon_affine {ω₀ ω₁ ω₂ : ℝ} (hω : ω₀ + ω₁ + ω₂ = 1) (a b : ℝ) :
    weno5WeightedRecon ω₀ ω₁ ω₂ (a - 2 * b) (a - b) a (a + b) (a + 2 * b) = a + b / 2 := by
  rw [weno5WeightedRecon_def, weno5Poly0_def, weno5Poly1_def, weno5Poly2_def]
  linear_combination (a + b / 2) * hω

/-- Constant exactness of `weno5ReconPos'` for `0 < ε`. -/
@[simp, grind =] theorem weno5ReconPos_const' {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    weno5ReconPos' ε c c c c c = c := by
  rw [weno5ReconPos_def']
  exact weno5WeightedRecon_const (weno5Weight_sum_eq_one hε c c c c c) c

/-- Constant exactness of `weno5ReconNeg'` for `0 < ε`. -/
@[simp, grind =] theorem weno5ReconNeg_const' {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    weno5ReconNeg' ε c c c c c = c := weno5ReconPos_const' hε c

/-- Shift equivariance of `weno5ReconPos'` for `0 < ε`. -/
@[simp, grind =] theorem weno5ReconPos_add_const' {ε : ℝ} (hε : 0 < ε)
    (vm2 vm1 v0 vp1 vp2 c : ℝ) :
    weno5ReconPos' ε (vm2 + c) (vm1 + c) (v0 + c) (vp1 + c) (vp2 + c) =
      weno5ReconPos' ε vm2 vm1 v0 vp1 vp2 + c := by
  rw [weno5ReconPos_def', weno5ReconPos_def', weno5Weight0_add_const, weno5Weight1_add_const,
    weno5Weight2_add_const]
  exact weno5WeightedRecon_add_const (weno5Weight_sum_eq_one hε vm2 vm1 v0 vp1 vp2)
    vm2 vm1 v0 vp1 vp2 c

/-- Shift equivariance of `weno5ReconNeg'` for `0 < ε`. -/
@[simp, grind =] theorem weno5ReconNeg_add_const' {ε : ℝ} (hε : 0 < ε)
    (vm1 v0 vp1 vp2 vp3 c : ℝ) :
    weno5ReconNeg' ε (vm1 + c) (v0 + c) (vp1 + c) (vp2 + c) (vp3 + c) =
      weno5ReconNeg' ε vm1 v0 vp1 vp2 vp3 + c := weno5ReconPos_add_const' hε vp3 vp2 vp1 v0 vm1 c

/-- Affine exactness of `weno5ReconPos'` for `0 < ε`:
`(a - 2b, a - b, a, a + b, a + 2b)` reconstructs `a + b / 2`. -/
theorem weno5ReconPos_affine' {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    weno5ReconPos' ε (a - 2 * b) (a - b) a (a + b) (a + 2 * b) = a + b / 2 := by
  rw [weno5ReconPos_def']
  exact weno5WeightedRecon_affine (weno5Weight_sum_eq_one hε _ _ _ _ _) a b

/-- Affine exactness of `weno5ReconNeg'` for `0 < ε`:
`(a - 2b, a - b, a, a + b, a + 2b)` reconstructs `a - b / 2`. -/
theorem weno5ReconNeg_affine' {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    weno5ReconNeg' ε (a - 2 * b) (a - b) a (a + b) (a + 2 * b) = a - b / 2 := by
  rw [weno5ReconNeg_def']
  have h := weno5ReconPos_affine' hε a (-b)
  rw [show a - 2 * -b = a + 2 * b by ring, show a - -b = a + b by ring,
    show a + -b = a - b by ring, show a + 2 * -b = a - 2 * b by ring] at h
  linarith

/-- Degree-4 cell-average exactness of `weno5LinearPos`: applying `weno5LinearPos` to the sliding
cell averages `p̄(y, h)` of any degree-4 polynomial `p(t) = ∑_{m=0}^4 c_m t^m` at `x + j h`
(`j ∈ {-2, -1, 0, 1, 2}`) recovers `p(x + h / 2)` identically. -/
theorem weno5LinearPos_poly4_cellAvg (c₀ c₁ c₂ c₃ c₄ x h : ℝ) :
    let cellAvg := fun y ↦
      c₀ + c₁ * y + c₂ * (y ^ 2 + h ^ 2 / 12) + c₃ * (y ^ 3 + h ^ 2 / 4 * y) +
        c₄ * (y ^ 4 + h ^ 2 / 2 * y ^ 2 + h ^ 4 / 80)
    weno5LinearPos (cellAvg (x - 2 * h)) (cellAvg (x - h)) (cellAvg x) (cellAvg (x + h))
        (cellAvg (x + 2 * h)) =
      c₀ + c₁ * (x + h / 2) + c₂ * (x + h / 2) ^ 2 + c₃ * (x + h / 2) ^ 3 +
        c₄ * (x + h / 2) ^ 4 := by
  dsimp only; rw [weno5LinearPos_def]; ring

/-- Degree-5 derivative exactness of `weno5LinearPos`: for `h ≠ 0`, the undivided flux difference
across `[x - h / 2, x + h / 2]` on any degree-5 polynomial recovers `f'(x)` identically. -/
theorem weno5LinearPos_diff_poly5 (c₀ c₁ c₂ c₃ c₄ c₅ x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    let f := fun y ↦ c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c₄ * y ^ 4 + c₅ * y ^ 5
    (weno5LinearPos (f (x - 2 * h)) (f (x - h)) (f x) (f (x + h)) (f (x + 2 * h)) -
      weno5LinearPos (f (x - 3 * h)) (f (x - 2 * h)) (f (x - h)) (f x) (f (x + h))) / h =
      c₁ + 2 * c₂ * x + 3 * c₃ * x ^ 2 + 4 * c₄ * x ^ 3 + 5 * c₅ * x ^ 4 := by
  dsimp only; rw [weno5LinearPos_def, weno5LinearPos_def]; field_simp; ring

/-- Degree-5 derivative exactness of `weno5LinearNeg`: for `h ≠ 0`, the undivided flux difference
across `[x - h / 2, x + h / 2]` on any degree-5 polynomial recovers `f'(x)` identically. -/
theorem weno5LinearNeg_diff_poly5 (c₀ c₁ c₂ c₃ c₄ c₅ x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    let f := fun y ↦ c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c₄ * y ^ 4 + c₅ * y ^ 5
    (weno5LinearNeg (f (x - h)) (f x) (f (x + h)) (f (x + 2 * h)) (f (x + 3 * h)) -
      weno5LinearNeg (f (x - 2 * h)) (f (x - h)) (f x) (f (x + h)) (f (x + 2 * h))) / h =
      c₁ + 2 * c₂ * x + 3 * c₃ * x ^ 2 + 4 * c₄ * x ^ 3 + 5 * c₅ * x ^ 4 := by
  dsimp only; rw [weno5LinearNeg_def, weno5LinearNeg_def, weno5LinearPos_def, weno5LinearPos_def]
  field_simp; ring

/-- Discontinuity witness at `ε = 1 / 100` on `(0, 0, 0, 1, 1)`: the smooth left weight satisfies
`9 / 10 < weno5Weight0 (1 / 100) 0 0 0 1 1`. -/
theorem weno5Weight0_step_gt : (9 / 10 : ℝ) < weno5Weight0 (1 / 100) 0 0 0 1 1 := by
  rw [weno5Weight0_def, weno5Alpha0_def, weno5Alpha1_def, weno5Alpha2_def,
    weno5Beta0_def, weno5Beta1_def, weno5Beta2_def]
  norm_num

/-- Smooth-left discontinuity witness at `ε = 1 / 100` on `(0, 0, 0, 0, 1)`: the two smooth-stencil
weights satisfy `99 / 100 < weno5Weight0 + weno5Weight1`. -/
theorem weno5Weight_smooth_step_gt :
    (99 / 100 : ℝ) <
      weno5Weight0 (1 / 100) 0 0 0 0 1 + weno5Weight1 (1 / 100) 0 0 0 0 1 := by
  rw [weno5Weight0_def, weno5Weight1_def, weno5Alpha0_def, weno5Alpha1_def, weno5Alpha2_def,
    weno5Beta0_def, weno5Beta1_def, weno5Beta2_def]
  norm_num

/-- Strict separation witness at `ε = 1 / 100` on `(0, 0, 0, 1, 1)`: nonlinear WENO5
reconstruction strictly differs from the ideal linear stencil. -/
theorem weno5ReconPos_step_ne_linear' :
    weno5ReconPos' (1 / 100) 0 0 0 1 1 ≠ weno5LinearPos 0 0 0 1 1 := by
  rw [weno5ReconPos_def', weno5WeightedRecon_def, weno5Weight0_def, weno5Weight1_def,
    weno5Weight2_def, weno5Alpha0_def, weno5Alpha1_def, weno5Alpha2_def,
    weno5Beta0_def, weno5Beta1_def, weno5Beta2_def,
    weno5Poly0_def, weno5Poly1_def, weno5Poly2_def, weno5LinearPos_def]
  norm_num

end ExactnessAndWitnesses

/-! ### 3. 2D Periodic Interface-Shared Lax–Friedrichs WENO5 Divergence & Shared-Weight Gradient -/

section Periodic2DLFAndSharedWeight

/-- Interface-shared Lax–Friedrichs WENO5 numerical flux along the `x` axis at `(j, i + 1/2)`
on `ZMod Ny × ZMod Nx → ℝ`, using the common interface viscosity `αx (j, i)` for both the
left-biased (`+`) and right-biased (`-`) flux splittings. -/
noncomputable def weno5LFInterfaceFluxX {Nx Ny : ℕ} (ε : ℝ)
    (F U αx : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) : ℝ :=
  let j := p.1; let i := p.2
  let fP := fun m : ZMod Nx ↦ (1 / 2) * (F (j, m) + αx (j, i) * U (j, m))
  let fM := fun m : ZMod Nx ↦ (1 / 2) * (F (j, m) - αx (j, i) * U (j, m))
  weno5ReconPos' ε (fP (i - 2)) (fP (i - 1)) (fP i) (fP (i + 1)) (fP (i + 2)) +
    weno5ReconNeg' ε (fM (i - 1)) (fM i) (fM (i + 1)) (fM (i + 2)) (fM (i + 3))

/-- Interface-shared Lax–Friedrichs WENO5 numerical flux along the `y` axis at `(j + 1/2, i)`
on `ZMod Ny × ZMod Nx → ℝ`, using the common interface viscosity `αy (j, i)` for both the
left-biased (`+`) and right-biased (`-`) flux splittings. -/
noncomputable def weno5LFInterfaceFluxY {Nx Ny : ℕ} (ε : ℝ)
    (G U αy : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) : ℝ :=
  let j := p.1; let i := p.2
  let gP := fun n : ZMod Ny ↦ (1 / 2) * (G (n, i) + αy (j, i) * U (n, i))
  let gM := fun n : ZMod Ny ↦ (1 / 2) * (G (n, i) - αy (j, i) * U (n, i))
  weno5ReconPos' ε (gP (j - 2)) (gP (j - 1)) (gP j) (gP (j + 1)) (gP (j + 2)) +
    weno5ReconNeg' ε (gM (j - 1)) (gM j) (gM (j + 1)) (gM (j + 2)) (gM (j + 3))

/-- Two-dimensional conservative interface-shared Lax–Friedrichs WENO5 discrete divergence
`∇_LF^W5 · (F, G)` on the periodic grid `ZMod Ny × ZMod Nx`. -/
noncomputable def weno5LFDivOp2D {Nx Ny : ℕ} (ε dx dy : ℝ)
    (F G U αx αy : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) : ℝ :=
  (weno5LFInterfaceFluxX ε F U αx p - weno5LFInterfaceFluxX ε F U αx (p.1, p.2 - 1)) / dx +
    (weno5LFInterfaceFluxY ε G U αy p - weno5LFInterfaceFluxY ε G U αy (p.1 - 1, p.2)) / dy

lemma weno5LFInterfaceFluxX_def {Nx Ny : ℕ} (ε : ℝ)
    (F U αx : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) :
    weno5LFInterfaceFluxX ε F U αx p =
      let j := p.1; let i := p.2
      let fP := fun m : ZMod Nx ↦ (1 / 2) * (F (j, m) + αx (j, i) * U (j, m))
      let fM := fun m : ZMod Nx ↦ (1 / 2) * (F (j, m) - αx (j, i) * U (j, m))
      weno5ReconPos' ε (fP (i - 2)) (fP (i - 1)) (fP i) (fP (i + 1)) (fP (i + 2)) +
        weno5ReconNeg' ε (fM (i - 1)) (fM i) (fM (i + 1)) (fM (i + 2)) (fM (i + 3)) := by rfl

lemma weno5LFInterfaceFluxY_def {Nx Ny : ℕ} (ε : ℝ)
    (G U αy : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) :
    weno5LFInterfaceFluxY ε G U αy p =
      let j := p.1; let i := p.2
      let gP := fun n : ZMod Ny ↦ (1 / 2) * (G (n, i) + αy (j, i) * U (n, i))
      let gM := fun n : ZMod Ny ↦ (1 / 2) * (G (n, i) - αy (j, i) * U (n, i))
      weno5ReconPos' ε (gP (j - 2)) (gP (j - 1)) (gP j) (gP (j + 1)) (gP (j + 2)) +
        weno5ReconNeg' ε (gM (j - 1)) (gM j) (gM (j + 1)) (gM (j + 2)) (gM (j + 3)) := by rfl

lemma weno5LFDivOp2D_def {Nx Ny : ℕ} (ε dx dy : ℝ)
    (F G U αx αy : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) :
    weno5LFDivOp2D ε dx dy F G U αx αy p =
      (weno5LFInterfaceFluxX ε F U αx p -
        weno5LFInterfaceFluxX ε F U αx (p.1, p.2 - 1)) / dx +
      (weno5LFInterfaceFluxY ε G U αy p -
        weno5LFInterfaceFluxY ε G U αy (p.1 - 1, p.2)) / dy := by rfl

/-- On spatially constant `F ≡ cF` and `U ≡ cU` with `0 < ε`, `weno5LFInterfaceFluxX` equals `cF`
for every spatially varying viscosity `αx`. -/
@[simp] theorem weno5LFInterfaceFluxX_const {Nx Ny : ℕ} {ε : ℝ} (hε : 0 < ε) (cF cU : ℝ)
    (αx : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) :
    weno5LFInterfaceFluxX ε (fun _ ↦ cF) (fun _ ↦ cU) αx p = cF := by
  rw [weno5LFInterfaceFluxX_def]; dsimp only
  rw [weno5ReconPos_const' hε, weno5ReconNeg_const' hε]; ring

/-- On spatially constant `G ≡ cG` and `U ≡ cU` with `0 < ε`, `weno5LFInterfaceFluxY` equals `cG`
for every spatially varying viscosity `αy`. -/
@[simp] theorem weno5LFInterfaceFluxY_const {Nx Ny : ℕ} {ε : ℝ} (hε : 0 < ε) (cG cU : ℝ)
    (αy : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) :
    weno5LFInterfaceFluxY ε (fun _ ↦ cG) (fun _ ↦ cU) αy p = cG := by
  rw [weno5LFInterfaceFluxY_def]; dsimp only
  rw [weno5ReconPos_const' hε, weno5ReconNeg_const' hε]; ring

/-- Exact periodic conservation: for every flux pair `(F, G)`, state `U`, and interface
viscosities `(αx, αy)`, the sum of `weno5LFDivOp2D` over `ZMod Ny × ZMod Nx` vanishes. -/
theorem sum_weno5LFDivOp2D_eq_zero {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (ε dx dy : ℝ)
    (F G U αx αy : ZMod Ny × ZMod Nx → ℝ) :
    ∑ p : ZMod Ny × ZMod Nx, weno5LFDivOp2D ε dx dy F G U αx αy p = 0 := by
  simp_rw [weno5LFDivOp2D_def]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hx : ∑ p : ZMod Ny × ZMod Nx, weno5LFInterfaceFluxX ε F U αx (p.1, p.2 - 1) =
      ∑ p : ZMod Ny × ZMod Nx, weno5LFInterfaceFluxX ε F U αx p :=
    Equiv.sum_comp (Equiv.prodCongr (Equiv.refl (ZMod Ny)) (Equiv.subRight (1 : ZMod Nx)))
      (weno5LFInterfaceFluxX ε F U αx)
  have hy : ∑ p : ZMod Ny × ZMod Nx, weno5LFInterfaceFluxY ε G U αy (p.1 - 1, p.2) =
      ∑ p : ZMod Ny × ZMod Nx, weno5LFInterfaceFluxY ε G U αy p :=
    Equiv.sum_comp (Equiv.prodCongr (Equiv.subRight (1 : ZMod Ny)) (Equiv.refl (ZMod Nx)))
      (weno5LFInterfaceFluxY ε G U αy)
  rw [hx, hy, sub_self, sub_self, zero_div, zero_div, add_zero]

/-- Exact equilibrium cancellation for arbitrary spatially varying viscosities: when `F`, `G`,
and `U` are spatially constant and `0 < ε`, `weno5LFDivOp2D` vanishes identically for every
`(αx, αy)`. -/
theorem weno5LFDivOp2D_const {Nx Ny : ℕ} {ε : ℝ} (hε : 0 < ε) (dx dy cF cG cU : ℝ)
    (αx αy : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) :
    weno5LFDivOp2D ε dx dy (fun _ ↦ cF) (fun _ ↦ cG) (fun _ ↦ cU) αx αy p = 0 := by
  rw [weno5LFDivOp2D_def, weno5LFInterfaceFluxX_const hε, weno5LFInterfaceFluxX_const hε,
    weno5LFInterfaceFluxY_const hε, weno5LFInterfaceFluxY_const hε]
  ring

/-- Left-biased shared-weight WENO5 interface reconstruction of `(b₀, b₁, b₂, b₃, b₄)` using the
nonlinear WENO5 weights computed from `(p₀, p₁, p₂, p₃, p₄)`. -/
noncomputable def weno5SharedReconPos (ε p₀ p₁ p₂ p₃ p₄ b₀ b₁ b₂ b₃ b₄ : ℝ) : ℝ :=
  weno5WeightedRecon (weno5Weight0 ε p₀ p₁ p₂ p₃ p₄)
    (weno5Weight1 ε p₀ p₁ p₂ p₃ p₄) (weno5Weight2 ε p₀ p₁ p₂ p₃ p₄) b₀ b₁ b₂ b₃ b₄

/-- Right-biased shared-weight WENO5 interface reconstruction of `(b₀, b₁, b₂, b₃, b₄)` using the
nonlinear WENO5 weights computed from `(p₀, p₁, p₂, p₃, p₄)` by mirror symmetry. -/
noncomputable def weno5SharedReconNeg (ε p₀ p₁ p₂ p₃ p₄ b₀ b₁ b₂ b₃ b₄ : ℝ) : ℝ :=
  weno5SharedReconPos ε p₄ p₃ p₂ p₁ p₀ b₄ b₃ b₂ b₁ b₀

lemma weno5SharedReconPos_def (ε p₀ p₁ p₂ p₃ p₄ b₀ b₁ b₂ b₃ b₄ : ℝ) :
    weno5SharedReconPos ε p₀ p₁ p₂ p₃ p₄ b₀ b₁ b₂ b₃ b₄ =
      weno5WeightedRecon (weno5Weight0 ε p₀ p₁ p₂ p₃ p₄)
        (weno5Weight1 ε p₀ p₁ p₂ p₃ p₄) (weno5Weight2 ε p₀ p₁ p₂ p₃ p₄) b₀ b₁ b₂ b₃ b₄ := by rfl

lemma weno5SharedReconNeg_def (ε p₀ p₁ p₂ p₃ p₄ b₀ b₁ b₂ b₃ b₄ : ℝ) :
    weno5SharedReconNeg ε p₀ p₁ p₂ p₃ p₄ b₀ b₁ b₂ b₃ b₄ =
      weno5SharedReconPos ε p₄ p₃ p₂ p₁ p₀ b₄ b₃ b₂ b₁ b₀ := by rfl

@[simp, grind =] lemma weno5SharedReconPos_self (ε p₀ p₁ p₂ p₃ p₄ : ℝ) :
    weno5SharedReconPos ε p₀ p₁ p₂ p₃ p₄ p₀ p₁ p₂ p₃ p₄ = weno5ReconPos' ε p₀ p₁ p₂ p₃ p₄ := by rfl

@[simp, grind =] lemma weno5SharedReconNeg_self (ε p₀ p₁ p₂ p₃ p₄ : ℝ) :
    weno5SharedReconNeg ε p₀ p₁ p₂ p₃ p₄ p₀ p₁ p₂ p₃ p₄ = weno5ReconNeg' ε p₀ p₁ p₂ p₃ p₄ := by rfl

@[simp, grind =] lemma weno5SharedReconPos_const {ε : ℝ} (hε : 0 < ε) (p₀ p₁ p₂ p₃ p₄ c : ℝ) :
    weno5SharedReconPos ε p₀ p₁ p₂ p₃ p₄ c c c c c = c :=
  weno5WeightedRecon_const (weno5Weight_sum_eq_one hε p₀ p₁ p₂ p₃ p₄) c

@[simp, grind =] lemma weno5SharedReconNeg_const {ε : ℝ} (hε : 0 < ε) (p₀ p₁ p₂ p₃ p₄ c : ℝ) :
    weno5SharedReconNeg ε p₀ p₁ p₂ p₃ p₄ c c c c c = c :=
  weno5SharedReconPos_const hε p₄ p₃ p₂ p₁ p₀ c

@[simp, grind =] lemma weno5SharedReconPos_add_const {ε : ℝ} (hε : 0 < ε)
    (p₀ p₁ p₂ p₃ p₄ b₀ b₁ b₂ b₃ b₄ c : ℝ) :
    weno5SharedReconPos ε p₀ p₁ p₂ p₃ p₄ (b₀ + c) (b₁ + c) (b₂ + c) (b₃ + c) (b₄ + c) =
      weno5SharedReconPos ε p₀ p₁ p₂ p₃ p₄ b₀ b₁ b₂ b₃ b₄ + c :=
  weno5WeightedRecon_add_const (weno5Weight_sum_eq_one hε p₀ p₁ p₂ p₃ p₄) b₀ b₁ b₂ b₃ b₄ c

@[simp, grind =] lemma weno5SharedReconNeg_add_const {ε : ℝ} (hε : 0 < ε)
    (p₀ p₁ p₂ p₃ p₄ b₀ b₁ b₂ b₃ b₄ c : ℝ) :
    weno5SharedReconNeg ε p₀ p₁ p₂ p₃ p₄ (b₀ + c) (b₁ + c) (b₂ + c) (b₃ + c) (b₄ + c) =
      weno5SharedReconNeg ε p₀ p₁ p₂ p₃ p₄ b₀ b₁ b₂ b₃ b₄ + c :=
  weno5SharedReconPos_add_const hε p₄ p₃ p₂ p₁ p₀ b₄ b₃ b₂ b₁ b₀ c

lemma weno5SharedReconPos_smul (ε p₀ p₁ p₂ p₃ p₄ c b₀ b₁ b₂ b₃ b₄ : ℝ) :
    weno5SharedReconPos ε p₀ p₁ p₂ p₃ p₄ (c * b₀) (c * b₁) (c * b₂) (c * b₃) (c * b₄) =
      c * weno5SharedReconPos ε p₀ p₁ p₂ p₃ p₄ b₀ b₁ b₂ b₃ b₄ :=
  weno5WeightedRecon_smul _ _ _ c b₀ b₁ b₂ b₃ b₄

lemma weno5SharedReconNeg_smul (ε p₀ p₁ p₂ p₃ p₄ c b₀ b₁ b₂ b₃ b₄ : ℝ) :
    weno5SharedReconNeg ε p₀ p₁ p₂ p₃ p₄ (c * b₀) (c * b₁) (c * b₂) (c * b₃) (c * b₄) =
      c * weno5SharedReconNeg ε p₀ p₁ p₂ p₃ p₄ b₀ b₁ b₂ b₃ b₄ :=
  weno5SharedReconPos_smul ε p₄ p₃ p₂ p₁ p₀ c b₄ b₃ b₂ b₁ b₀

/-- Combined `x`-interface shared-weight WENO5 sum at `(j, i + 1/2)`. -/
noncomputable def weno5SharedInterfaceX {Nx Ny : ℕ} (ε : ℝ)
    (P b : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) : ℝ :=
  let j := p.1; let i := p.2
  weno5SharedReconPos ε (P (j, i - 2)) (P (j, i - 1)) (P (j, i)) (P (j, i + 1)) (P (j, i + 2))
      (b (j, i - 2)) (b (j, i - 1)) (b (j, i)) (b (j, i + 1)) (b (j, i + 2)) +
    weno5SharedReconNeg ε (P (j, i - 1)) (P (j, i)) (P (j, i + 1)) (P (j, i + 2)) (P (j, i + 3))
      (b (j, i - 1)) (b (j, i)) (b (j, i + 1)) (b (j, i + 2)) (b (j, i + 3))

/-- Combined `y`-interface shared-weight WENO5 sum at `(j + 1/2, i)`. -/
noncomputable def weno5SharedInterfaceY {Nx Ny : ℕ} (ε : ℝ)
    (P b : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) : ℝ :=
  let j := p.1; let i := p.2
  weno5SharedReconPos ε (P (j - 2, i)) (P (j - 1, i)) (P (j, i)) (P (j + 1, i)) (P (j + 2, i))
      (b (j - 2, i)) (b (j - 1, i)) (b (j, i)) (b (j + 1, i)) (b (j + 2, i)) +
    weno5SharedReconNeg ε (P (j - 1, i)) (P (j, i)) (P (j + 1, i)) (P (j + 2, i)) (P (j + 3, i))
      (b (j - 1, i)) (b (j, i)) (b (j + 1, i)) (b (j + 2, i)) (b (j + 3, i))

lemma weno5SharedInterfaceX_def {Nx Ny : ℕ} (ε : ℝ)
    (P b : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) :
    weno5SharedInterfaceX ε P b p =
      let j := p.1; let i := p.2
      weno5SharedReconPos ε (P (j, i - 2)) (P (j, i - 1)) (P (j, i)) (P (j, i + 1)) (P (j, i + 2))
          (b (j, i - 2)) (b (j, i - 1)) (b (j, i)) (b (j, i + 1)) (b (j, i + 2)) +
        weno5SharedReconNeg ε (P (j, i - 1)) (P (j, i)) (P (j, i + 1)) (P (j, i + 2))
          (P (j, i + 3)) (b (j, i - 1)) (b (j, i)) (b (j, i + 1)) (b (j, i + 2))
          (b (j, i + 3)) := by rfl

lemma weno5SharedInterfaceY_def {Nx Ny : ℕ} (ε : ℝ)
    (P b : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) :
    weno5SharedInterfaceY ε P b p =
      let j := p.1; let i := p.2
      weno5SharedReconPos ε (P (j - 2, i)) (P (j - 1, i)) (P (j, i)) (P (j + 1, i)) (P (j + 2, i))
          (b (j - 2, i)) (b (j - 1, i)) (b (j, i)) (b (j + 1, i)) (b (j + 2, i)) +
        weno5SharedReconNeg ε (P (j - 1, i)) (P (j, i)) (P (j + 1, i)) (P (j + 2, i))
          (P (j + 3, i)) (b (j - 1, i)) (b (j, i)) (b (j + 1, i)) (b (j + 2, i))
          (b (j + 3, i)) := by rfl

/-- Shared-weight WENO5 derivative `∂_{W, x}^{(P)} b` along the `x` axis on
`ZMod Ny × ZMod Nx → ℝ`. -/
noncomputable def weno5SharedWeightDerivX {Nx Ny : ℕ} (ε dx : ℝ)
    (P b : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) : ℝ :=
  (weno5SharedInterfaceX ε P b p - weno5SharedInterfaceX ε P b (p.1, p.2 - 1)) / (2 * dx)

/-- Shared-weight WENO5 derivative `∂_{W, y}^{(P)} b` along the `y` axis on
`ZMod Ny × ZMod Nx → ℝ`. -/
noncomputable def weno5SharedWeightDerivY {Nx Ny : ℕ} (ε dy : ℝ)
    (P b : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) : ℝ :=
  (weno5SharedInterfaceY ε P b p - weno5SharedInterfaceY ε P b (p.1 - 1, p.2)) / (2 * dy)

/-- Zero-viscosity WENO5 derivative `∂_{W, x} P` along the `x` axis (`b = P`). -/
noncomputable def weno5ZeroViscDerivX {Nx Ny : ℕ} (ε dx : ℝ)
    (P : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) : ℝ :=
  weno5SharedWeightDerivX ε dx P P p

/-- Zero-viscosity WENO5 derivative `∂_{W, y} P` along the `y` axis (`b = P`). -/
noncomputable def weno5ZeroViscDerivY {Nx Ny : ℕ} (ε dy : ℝ)
    (P : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) : ℝ :=
  weno5SharedWeightDerivY ε dy P P p

lemma weno5SharedWeightDerivX_def {Nx Ny : ℕ} (ε dx : ℝ)
    (P b : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) :
    weno5SharedWeightDerivX ε dx P b p =
      (weno5SharedInterfaceX ε P b p - weno5SharedInterfaceX ε P b (p.1, p.2 - 1)) /
        (2 * dx) := by rfl

lemma weno5SharedWeightDerivY_def {Nx Ny : ℕ} (ε dy : ℝ)
    (P b : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) :
    weno5SharedWeightDerivY ε dy P b p =
      (weno5SharedInterfaceY ε P b p - weno5SharedInterfaceY ε P b (p.1 - 1, p.2)) /
        (2 * dy) := by rfl

lemma weno5ZeroViscDerivX_def {Nx Ny : ℕ} (ε dx : ℝ)
    (P : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) :
    weno5ZeroViscDerivX ε dx P p = weno5SharedWeightDerivX ε dx P P p := by rfl

lemma weno5ZeroViscDerivY_def {Nx Ny : ℕ} (ε dy : ℝ)
    (P : ZMod Ny × ZMod Nx → ℝ) (p : ZMod Ny × ZMod Nx) :
    weno5ZeroViscDerivY ε dy P p = weno5SharedWeightDerivY ε dy P P p := by rfl

/-- Constant-shift invariance of `weno5SharedWeightDerivX` for `0 < ε`. -/
@[simp] theorem weno5SharedWeightDerivX_add_const {Nx Ny : ℕ} {ε : ℝ} (hε : 0 < ε)
    (dx : ℝ) (P b : ZMod Ny × ZMod Nx → ℝ) (c : ℝ) :
    weno5SharedWeightDerivX ε dx P (fun p ↦ b p + c) = weno5SharedWeightDerivX ε dx P b := by
  funext p
  simp only [weno5SharedWeightDerivX_def, weno5SharedInterfaceX_def,
    weno5SharedReconPos_add_const hε, weno5SharedReconNeg_add_const hε]
  ring

/-- Scalar linearity of `weno5SharedWeightDerivX` in the reconstructed field `b`. -/
@[simp, grind =] theorem weno5SharedWeightDerivX_smul {Nx Ny : ℕ} (ε dx : ℝ)
    (P b : ZMod Ny × ZMod Nx → ℝ) (c : ℝ) :
    weno5SharedWeightDerivX ε dx P (c • b) = c • weno5SharedWeightDerivX ε dx P b := by
  funext p
  simp only [weno5SharedWeightDerivX_def, weno5SharedInterfaceX_def, Pi.smul_apply, smul_eq_mul,
    weno5SharedReconPos_smul, weno5SharedReconNeg_smul]
  ring

/-- Constant-shift invariance of `weno5SharedWeightDerivY` for `0 < ε`. -/
@[simp] theorem weno5SharedWeightDerivY_add_const {Nx Ny : ℕ} {ε : ℝ} (hε : 0 < ε)
    (dy : ℝ) (P b : ZMod Ny × ZMod Nx → ℝ) (c : ℝ) :
    weno5SharedWeightDerivY ε dy P (fun p ↦ b p + c) = weno5SharedWeightDerivY ε dy P b := by
  funext p
  simp only [weno5SharedWeightDerivY_def, weno5SharedInterfaceY_def,
    weno5SharedReconPos_add_const hε, weno5SharedReconNeg_add_const hε]
  ring

/-- Scalar linearity of `weno5SharedWeightDerivY` in the reconstructed field `b`. -/
@[simp, grind =] theorem weno5SharedWeightDerivY_smul {Nx Ny : ℕ} (ε dy : ℝ)
    (P b : ZMod Ny × ZMod Nx → ℝ) (c : ℝ) :
    weno5SharedWeightDerivY ε dy P (c • b) = c • weno5SharedWeightDerivY ε dy P b := by
  funext p
  simp only [weno5SharedWeightDerivY_def, weno5SharedInterfaceY_def, Pi.smul_apply, smul_eq_mul,
    weno5SharedReconPos_smul, weno5SharedReconNeg_smul]
  ring

/-- Constant-field annihilation of `weno5SharedWeightDerivX` for `0 < ε`. -/
@[simp] theorem weno5SharedWeightDerivX_const {Nx Ny : ℕ} {ε : ℝ} (hε : 0 < ε)
    (dx : ℝ) (P : ZMod Ny × ZMod Nx → ℝ) (c : ℝ) :
    weno5SharedWeightDerivX ε dx P (fun _ ↦ c) = 0 := by
  ext p
  simp only [weno5SharedWeightDerivX_def, weno5SharedInterfaceX_def, Pi.zero_apply,
    weno5SharedReconPos_const hε, weno5SharedReconNeg_const hε]
  ring

/-- Constant-field annihilation of `weno5SharedWeightDerivY` for `0 < ε`. -/
@[simp] theorem weno5SharedWeightDerivY_const {Nx Ny : ℕ} {ε : ℝ} (hε : 0 < ε)
    (dy : ℝ) (P : ZMod Ny × ZMod Nx → ℝ) (c : ℝ) :
    weno5SharedWeightDerivY ε dy P (fun _ ↦ c) = 0 := by
  ext p
  simp only [weno5SharedWeightDerivY_def, weno5SharedInterfaceY_def, Pi.zero_apply,
    weno5SharedReconPos_const hε, weno5SharedReconNeg_const hε]
  ring

/-- Constant-field annihilation of `weno5ZeroViscDerivX` for `0 < ε`. -/
@[simp] theorem weno5ZeroViscDerivX_const {Nx Ny : ℕ} {ε : ℝ} (hε : 0 < ε) (dx c : ℝ) :
    weno5ZeroViscDerivX ε dx (fun _ : ZMod Ny × ZMod Nx ↦ c) = 0 := by
  ext p; rw [weno5ZeroViscDerivX_def, weno5SharedWeightDerivX_const hε, Pi.zero_apply]

/-- Constant-field annihilation of `weno5ZeroViscDerivY` for `0 < ε`. -/
@[simp] theorem weno5ZeroViscDerivY_const {Nx Ny : ℕ} {ε : ℝ} (hε : 0 < ε) (dy c : ℝ) :
    weno5ZeroViscDerivY ε dy (fun _ : ZMod Ny × ZMod Nx ↦ c) = 0 := by
  ext p; rw [weno5ZeroViscDerivY_def, weno5SharedWeightDerivY_const hε, Pi.zero_apply]

/-- Affine covariance `∂_{W, x}^{(P)}(c₀ + c₁ • b) = c₁ • ∂_{W, x}^{(P)} b` (`0 < ε`). -/
theorem weno5SharedWeightDerivX_const_add_smul {Nx Ny : ℕ} {ε : ℝ} (hε : 0 < ε)
    (dx : ℝ) (P b : ZMod Ny × ZMod Nx → ℝ) (c₀ c₁ : ℝ) :
    weno5SharedWeightDerivX ε dx P ((fun _ ↦ c₀) + c₁ • b) =
      c₁ • weno5SharedWeightDerivX ε dx P b := by
  have h : ((fun _ ↦ c₀) + c₁ • b) = fun p ↦ (c₁ • b) p + c₀ := by
    funext p; simp [add_comm]
  rw [h, weno5SharedWeightDerivX_add_const hε, weno5SharedWeightDerivX_smul]

/-- Affine covariance `∂_{W, y}^{(P)}(c₀ + c₁ • b) = c₁ • ∂_{W, y}^{(P)} b` (`0 < ε`). -/
theorem weno5SharedWeightDerivY_const_add_smul {Nx Ny : ℕ} {ε : ℝ} (hε : 0 < ε)
    (dy : ℝ) (P b : ZMod Ny × ZMod Nx → ℝ) (c₀ c₁ : ℝ) :
    weno5SharedWeightDerivY ε dy P ((fun _ ↦ c₀) + c₁ • b) =
      c₁ • weno5SharedWeightDerivY ε dy P b := by
  have h : ((fun _ ↦ c₀) + c₁ • b) = fun p ↦ (c₁ • b) p + c₀ := by
    funext p; simp [add_comm]
  rw [h, weno5SharedWeightDerivY_add_const hε, weno5SharedWeightDerivY_smul]

/-- Exact Xing–Shu shared-weight source cancellation along `x` (`0 < ε`):
`∂_{W, x}^{(c₀ - c₁ • b)}(c₀ - c₁ • b) + c₁ • ∂_{W, x}^{(c₀ - c₁ • b)} b = 0`. -/
theorem weno5SharedWeightDerivX_wellBalanced {Nx Ny : ℕ} {ε : ℝ} (hε : 0 < ε)
    (dx : ℝ) (b : ZMod Ny × ZMod Nx → ℝ) (c₀ c₁ : ℝ) :
    let P : ZMod Ny × ZMod Nx → ℝ := (fun _ ↦ c₀) - c₁ • b
    weno5SharedWeightDerivX ε dx P P + c₁ • weno5SharedWeightDerivX ε dx P b = 0 := by
  intro P
  have hP : P = (fun _ ↦ c₀) + (-c₁) • b := by funext p; simp [P, sub_eq_add_neg]
  have hlin := weno5SharedWeightDerivX_const_add_smul hε dx P b c₀ (-c₁)
  rw [← hP] at hlin
  rw [hlin]
  funext p; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring

/-- Exact Xing–Shu shared-weight source cancellation along `y` (`0 < ε`):
`∂_{W, y}^{(c₀ - c₁ • b)}(c₀ - c₁ • b) + c₁ • ∂_{W, y}^{(c₀ - c₁ • b)} b = 0`. -/
theorem weno5SharedWeightDerivY_wellBalanced {Nx Ny : ℕ} {ε : ℝ} (hε : 0 < ε)
    (dy : ℝ) (b : ZMod Ny × ZMod Nx → ℝ) (c₀ c₁ : ℝ) :
    let P : ZMod Ny × ZMod Nx → ℝ := (fun _ ↦ c₀) - c₁ • b
    weno5SharedWeightDerivY ε dy P P + c₁ • weno5SharedWeightDerivY ε dy P b = 0 := by
  intro P
  have hP : P = (fun _ ↦ c₀) + (-c₁) • b := by funext p; simp [P, sub_eq_add_neg]
  have hlin := weno5SharedWeightDerivY_const_add_smul hε dy P b c₀ (-c₁)
  rw [← hP] at hlin
  rw [hlin]
  funext p; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring

/-- Exact 2D Xing–Shu shared-weight source cancellation (`0 < ε`): for both `x` and `y`,
`∇_W^{(c₀ - c₁ • b)}(c₀ - c₁ • b) + c₁ • ∇_W^{(c₀ - c₁ • b)} b = 0`. -/
theorem weno5SharedWeight_wellBalanced {Nx Ny : ℕ} {ε : ℝ} (hε : 0 < ε)
    (dx dy : ℝ) (b : ZMod Ny × ZMod Nx → ℝ) (c₀ c₁ : ℝ) :
    let P : ZMod Ny × ZMod Nx → ℝ := (fun _ ↦ c₀) - c₁ • b
    weno5SharedWeightDerivX ε dx P P + c₁ • weno5SharedWeightDerivX ε dx P b = 0 ∧
      weno5SharedWeightDerivY ε dy P P + c₁ • weno5SharedWeightDerivY ε dy P b = 0 :=
  ⟨weno5SharedWeightDerivX_wellBalanced hε dx b c₀ c₁,
    weno5SharedWeightDerivY_wellBalanced hε dy b c₀ c₁⟩

end Periodic2DLFAndSharedWeight

end PaperLib.NumericalAnalysis
