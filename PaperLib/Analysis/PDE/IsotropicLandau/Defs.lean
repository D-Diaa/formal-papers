/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Isotropic Landau Operators, Radial Profiles, and Global Solution Specifications

Foundational definitions, operator identities, radial monotonicity properties, and
base-case / sharpness / singular weak-$L^7$ witnesses for the $d$-dimensional isotropic Landau
equation $\partial_t u = \mathrm{div}(a_d[u]\nabla u - u\nabla a_d[u])$ ($a_d[u] = G_d \star u$),
formalized under standard Lean axioms:

1. **Newtonian convolution potential & isotropic Landau operators**: `newtonianConvPotential`,
   `vecDivergence`, `isotropicLandauFlux`, `isotropicLandauDivOp`, `modifiedIsotropicLandauOp`,
   and the $C^2$ divergence expansion `isotropicLandauDivOp_eq_sub_laplacian`.
2. **Radial symmetry & punctured radial monotonicity**: `IsRadiallySymmetricProfile`,
   `IsRadiallyNonincreasing`, `IsRadiallyNonincreasingPunctured`, and continuous extension at the
   origin (`IsRadiallyNonincreasingPunctured.isRadiallyNonincreasing_of_continuousAt_zero`).
3. **3D Boltzmann entropy, nonlocal Landau dissipation, and global smooth radial solutions**:
   `boltzmannEntropy`, `landauDissipationIntegrand`, `landauEntropyDissipation`,
   `IsGlobalSmoothNonnegRadialLandauSolution`, `IsGlobalSmoothPositiveRadialLandauSolution`, and
   compact-slab $L^\infty$ boundedness (`IsGlobalSmoothNonnegRadialLandauSolution.bounded_on_Icc`).
4. **Base-case (under standard Lean axioms), sharpness, and singular weak-$L^7$ witnesses**:
   `isGlobalSmoothNonnegRadialLandauSolution_zero`,
   `isGlobalSmoothNonnegRadialLandauSolution_of_integral_zero`,
   `not_exists_pos_massConserving_zero_datum`, and `singularRadialWeakSevenDatum`.

## Main definitions

* `PaperLib.Analysis.PDE.IsotropicLandau.newtonianConvPotential`
* `PaperLib.Analysis.PDE.IsotropicLandau.vecDivergence`
* `PaperLib.Analysis.PDE.IsotropicLandau.isotropicLandauFlux`
* `PaperLib.Analysis.PDE.IsotropicLandau.isotropicLandauDivOp`
* `PaperLib.Analysis.PDE.IsotropicLandau.modifiedIsotropicLandauOp`
* `PaperLib.Analysis.PDE.IsotropicLandau.IsRadiallySymmetricProfile`
* `PaperLib.Analysis.PDE.IsotropicLandau.IsRadiallyNonincreasing`
* `PaperLib.Analysis.PDE.IsotropicLandau.IsRadiallyNonincreasingPunctured`
* `PaperLib.Analysis.PDE.IsotropicLandau.boltzmannEntropy`
* `PaperLib.Analysis.PDE.IsotropicLandau.landauDissipationIntegrand`
* `PaperLib.Analysis.PDE.IsotropicLandau.landauEntropyDissipation`
* `PaperLib.Analysis.PDE.IsotropicLandau.IsGlobalSmoothNonnegRadialLandauSolution`
* `PaperLib.Analysis.PDE.IsotropicLandau.IsGlobalSmoothPositiveRadialLandauSolution`
* `PaperLib.Analysis.PDE.IsotropicLandau.singularRadialWeakSevenDatum`

## Main results

* `PaperLib.Analysis.PDE.IsotropicLandau.isotropicLandauDivOp_eq_sub_laplacian`
* `PaperLib.Analysis.PDE.IsotropicLandau.isotropicLandauDivOp_eq_modifiedIsotropicLandauOp_one`
* `PaperLib.Analysis.PDE.IsotropicLandau` theorem
  `IsRadiallyNonincreasingPunctured.isRadiallyNonincreasing_of_continuousAt_zero`
* `PaperLib.Analysis.PDE.IsotropicLandau.IsGlobalSmoothNonnegRadialLandauSolution.bounded_at_time`
* `PaperLib.Analysis.PDE.IsotropicLandau.IsGlobalSmoothNonnegRadialLandauSolution.bounded_on_Icc`
* `PaperLib.Analysis.PDE.IsotropicLandau.isGlobalSmoothNonnegRadialLandauSolution_zero`
* `PaperLib.Analysis.PDE.IsotropicLandau.isGlobalSmoothNonnegRadialLandauSolution_of_integral_zero`
* `PaperLib.Analysis.PDE.IsotropicLandau.not_exists_pos_massConserving_zero_datum`
* `PaperLib.Analysis.PDE.IsotropicLandau.singularRadialWeakSevenDatum_properties`

## References

* M. Gualdani and N. Guillen, *Estimates for radial solutions of the homogeneous Landau equation
  with Coulomb potential*, Analysis & PDE 9(8) (2016), 1772–1809.
  DOI: `10.2140/apde.2016.9.1772`.
* J. Krieger and R. M. Strain, *Global solutions to a non-local diffusion equation with quadratic
  non-linearity*, Communications in Partial Differential Equations (2012).
  DOI: `10.1080/03605302.2011.643437`.
* C. Villani, *On a new class of weak solutions to the spatially homogeneous Boltzmann and Landau
  equations*, Archive for Rational Mechanics and Analysis 143(3) (1998), 273–307.
  DOI: `10.1007/s002050050106`.
* L. Desvillettes and C. Villani, *On the spatially homogeneous Landau equation for hard potentials,
  Part I: existence, uniqueness and smoothness*, Communications in Partial Differential Equations
  (2000). DOI: `10.1080/03605300008821512`.
* L. Desvillettes and C. Villani, *On the spatially homogeneous Landau equation for hard potentials,
  Part II: H-theorem and applications*, Communications in Partial Differential Equations (2000).
  DOI: `10.1080/03605300008821513`.
* C. Cercignani, *The Boltzmann Equation and Its Applications*, Applied Mathematical Sciences,
  Springer, New York, 1988. DOI: `10.1007/978-1-4612-1039-9`.
* L. C. Evans, *Partial Differential Equations*, Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010. DOI: `10.1090/gsm/019`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.IsotropicLandau

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped Convolution ENNReal RealInnerProductSpace Gradient

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Newtonian Convolution Potential and Isotropic Landau Operators -/

section Operators

/-- The positive $d$-dimensional Newtonian convolution potential
`a_d[u](x) = (G_d ⋆ u)(x) = ∫ G_d(x - y) u(y) dy`. -/
@[expose] def newtonianConvPotential (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (TauCeti.newtonianKernel d ⋆ u) x

/-- Definitional unfolding of `newtonianConvPotential`. -/
theorem newtonianConvPotential_def (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    newtonianConvPotential d u x = (TauCeti.newtonianKernel d ⋆ u) x := rfl

/-- The Newtonian convolution potential of the zero density vanishes everywhere. -/
@[simp, grind =] theorem newtonianConvPotential_zero (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    newtonianConvPotential d 0 x = 0 := by
  change (TauCeti.newtonianKernel d ⋆ (0 : Euc d → ℝ)) x = 0; simp

/-- Scalar homogeneity of the Newtonian convolution potential. -/
@[simp] theorem newtonianConvPotential_const_mul (d : ℕ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    newtonianConvPotential d (fun y ↦ c * u y) x = c * newtonianConvPotential d u x := by
  simp only [newtonianConvPotential_def, convolution_lsmul, smul_eq_mul]
  rw [show (fun t : Euc d ↦ TauCeti.newtonianKernel d t * (c * u (x - t))) =
      fun t ↦ c * (TauCeti.newtonianKernel d t * u (x - t)) from funext fun _ ↦ by ring,
    integral_const_mul]

/-- Integral representation `a_d[u](x) = ∫ G_d(x - y) u(y) dy`. -/
theorem newtonianConvPotential_eq_integral (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    newtonianConvPotential d u x = ∫ y, TauCeti.newtonianKernel d (x - y) * u y := by
  rw [newtonianConvPotential_def, convolution_lsmul_swap]; rfl

/-- Three-dimensional Coulomb integral formula `a_3[u](x) = ∫ u(y) / (4π ‖x - y‖) dy`. -/
theorem newtonianConvPotential_three_eq_integral (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    newtonianConvPotential 3 u x = ∫ y, u y / (4 * Real.pi * ‖x - y‖) := by
  rw [newtonianConvPotential_eq_integral]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [TauCeti.newtonianKernel_three, inv_mul_eq_div]

/-- Nonnegativity of `newtonianConvPotential d u` for `d ≥ 3` and `u ≥ 0`. -/
theorem newtonianConvPotential_nonneg {d : ℕ} (hd : 3 ≤ d) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ y, 0 ≤ u y) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ newtonianConvPotential d u x := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [newtonianConvPotential_eq_integral]
  refine integral_nonneg fun y ↦ mul_nonneg ?_ (hu y)
  rw [TauCeti.newtonianKernel_def]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (mul_nonneg (by linarith) (by linarith))
    measureReal_nonneg)) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Coordinate-independent divergence `div F(x) = tr(DF(x))` on a real normed space. -/
@[expose] def vecDivergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ F x).toLinearMap

/-- Definitional unfolding of `vecDivergence`. -/
theorem vecDivergence_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (x : E) :
    vecDivergence F x = LinearMap.trace ℝ E (fderiv ℝ F x).toLinearMap := rfl

/-- The divergence of the zero vector field vanishes everywhere. -/
@[simp, grind =] theorem vecDivergence_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : vecDivergence (0 : E → E) x = 0 := by simp [vecDivergence]

/-- Orthonormal-basis trace expansion of `vecDivergence` on a finite-dimensional real inner product
space. -/
theorem vecDivergence_eq_sum_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (F : E → E) (x : E) :
    vecDivergence F x = ∑ i, ⟪b i, fderiv ℝ F x (b i)⟫ := by
  classical
  rw [vecDivergence_def, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  simpa [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply] using
    b.repr_apply_apply (fderiv ℝ F x (b i)) i

/-- Leibniz rule `div(f F)(x) = f(x) div F(x) + ⟪∇f(x), F(x)⟫` on finite-dimensional real inner
product spaces. -/
theorem vecDivergence_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {F : E → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hF : DifferentiableAt ℝ F x) :
    vecDivergence (fun y ↦ f y • F y) x = f x * vecDivergence F x + ⟪∇ f x, F x⟫ := by
  let b := stdOrthonormalBasis ℝ E
  rw [vecDivergence_eq_sum_orthonormalBasis b, vecDivergence_eq_sum_orthonormalBasis b,
    fderiv_fun_smul hf hF]
  simp_rw [add_apply, ContinuousLinearMap.smulRight_apply,
    inner_add_right, real_inner_smul_right, Finset.sum_add_distrib]
  have hsmul : ∑ i, ⟪b i, (f x • fderiv ℝ F x) (b i)⟫ = f x * ∑ i, ⟪b i, fderiv ℝ F x (b i)⟫ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪b i, f x • fderiv ℝ F x (b i)⟫ = _
    rw [real_inner_smul_right]
  rw [hsmul]
  congr 1; simp_rw [← inner_gradient_left]; exact b.sum_inner_mul_inner (∇ f x) (F x)

private lemma differentiableAt_gradient_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (∇ f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by norm_num)
  exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.differentiableAt).comp x hfd

/-- For a $C^2$ scalar function `f` at `x`, `div(∇f)(x) = Δf(x)`. -/
theorem vecDivergence_gradient_eq_laplacian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    vecDivergence (∇ f) x = Δ f x := by
  let b := stdOrthonormalBasis ℝ E
  rw [vecDivergence_eq_sum_orthonormalBasis b,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b) x]
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by norm_num)
  let L : StrongDual ℝ E →L[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap
  have hderiv : fderiv ℝ (∇ f) x = L.comp (fderiv ℝ (fderiv ℝ f) x) :=
    (L.hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hderiv, ContinuousLinearMap.comp_apply]
  change ⟪b i, (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x (b i))⟫ = _
  rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply,
    LinearIsometryEquiv.apply_symm_apply, iteratedFDeriv_two_apply]; rfl

/-- The $d$-dimensional isotropic Landau flux `J_d(a, u)(x) = a(x) ∇u(x) - u(x) ∇a(x)`. -/
@[expose] def isotropicLandauFlux (d : ℕ) (a u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  a x • ∇ u x - u x • ∇ a x

/-- Definitional unfolding of `isotropicLandauFlux`. -/
theorem isotropicLandauFlux_def (d : ℕ) (a u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    isotropicLandauFlux d a u x = a x • ∇ u x - u x • ∇ a x := rfl

/-- The isotropic Landau flux vanishes when the density `u` is zero. -/
@[simp, grind =] theorem isotropicLandauFlux_zero_right (d : ℕ)
    (a : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    isotropicLandauFlux d a 0 x = 0 := by
  simp [isotropicLandauFlux, show ∇ (0 : Euc d → ℝ) x = 0 from gradient_fun_const x 0]

/-- The isotropic Landau flux vanishes when the diffusion weight `a` is zero. -/
@[simp, grind =] theorem isotropicLandauFlux_zero_left (d : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    isotropicLandauFlux d 0 u x = 0 := by
  simp [isotropicLandauFlux, show ∇ (0 : Euc d → ℝ) x = 0 from gradient_fun_const x 0]

/-- Divergence-form $d$-dimensional isotropic Landau operator `div(a ∇u - u ∇a)`. -/
@[expose] def isotropicLandauDivOp (d : ℕ) (a u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  vecDivergence (isotropicLandauFlux d a u) x

/-- Definitional unfolding of `isotropicLandauDivOp`. -/
theorem isotropicLandauDivOp_def (d : ℕ) (a u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    isotropicLandauDivOp d a u x = vecDivergence (isotropicLandauFlux d a u) x := rfl

/-- The divergence-form isotropic Landau operator vanishes when `u = 0`. -/
@[simp, grind =] theorem isotropicLandauDivOp_zero_right (d : ℕ)
    (a : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    isotropicLandauDivOp d a 0 x = 0 := by
  rw [isotropicLandauDivOp_def, show isotropicLandauFlux d a 0 = 0 from funext fun _ ↦ by simp]
  simp

/-- Modified expanded $d$-dimensional isotropic Landau operator `a(x) Δu(x) + α u(x)²`. -/
@[expose] def modifiedIsotropicLandauOp (d : ℕ) (α : ℝ) (a u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  a x * Δ u x + α * u x ^ 2

/-- Definitional unfolding of `modifiedIsotropicLandauOp`. -/
theorem modifiedIsotropicLandauOp_def (d : ℕ) (α : ℝ) (a u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    modifiedIsotropicLandauOp d α a u x = a x * Δ u x + α * u x ^ 2 := rfl

/-- The modified isotropic Landau operator vanishes when `u = 0`. -/
@[simp, grind =] theorem modifiedIsotropicLandauOp_zero_right (d : ℕ) (α : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    modifiedIsotropicLandauOp d α a 0 x = 0 := by
  change a x * Δ (fun _ : Euc d ↦ (0 : ℝ)) x + α * (0 : ℝ) ^ 2 = 0
  rw [InnerProductSpace.laplacian_const]; simp

/-- Product-rule expansion `div(a ∇u - u ∇a)(x) = a(x) Δu(x) - u(x) Δa(x)` for $C^2$ fields. -/
theorem isotropicLandauDivOp_eq_sub_laplacian {d : ℕ} {a u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (ha : ContDiffAt ℝ 2 a x) (hu : ContDiffAt ℝ 2 u x) :
    isotropicLandauDivOp d a u x = a x * Δ u x - u x * Δ a x := by
  have hF₁ : DifferentiableAt ℝ (fun y : Euc d ↦ a y • ∇ u y) x :=
    (ha.differentiableAt (by norm_num)).smul (differentiableAt_gradient_of_contDiffAt hu)
  have hF₂ : DifferentiableAt ℝ (fun y : Euc d ↦ u y • ∇ a y) x :=
    (hu.differentiableAt (by norm_num)).smul (differentiableAt_gradient_of_contDiffAt ha)
  rw [isotropicLandauDivOp_def, show isotropicLandauFlux d a u =
      (fun y : Euc d ↦ a y • ∇ u y) - (fun y : Euc d ↦ u y • ∇ a y) from rfl,
    vecDivergence_def, show fderiv ℝ ((fun y : Euc d ↦ a y • ∇ u y) -
      fun y : Euc d ↦ u y • ∇ a y) x = fderiv ℝ (fun y : Euc d ↦ a y • ∇ u y) x -
      fderiv ℝ (fun y : Euc d ↦ u y • ∇ a y) x from fderiv_sub hF₁ hF₂,
    ContinuousLinearMap.toLinearMap_sub, map_sub, ← vecDivergence_def, ← vecDivergence_def,
    vecDivergence_smul (ha.differentiableAt (by norm_num))
      (differentiableAt_gradient_of_contDiffAt hu),
    vecDivergence_smul (hu.differentiableAt (by norm_num))
      (differentiableAt_gradient_of_contDiffAt ha),
    vecDivergence_gradient_eq_laplacian hu, vecDivergence_gradient_eq_laplacian ha,
    real_inner_comm (∇ u x) (∇ a x)]
  ring

/-- When `-Δa(x) = u(x)` and `a, u` are $C^2$ at `x`, the divergence-form Landau operator coincides
with the unit-parameter expanded operator `a(x) Δu(x) + u(x)²`. -/
theorem isotropicLandauDivOp_eq_modifiedIsotropicLandauOp_one {d : ℕ}
    {a u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (ha : ContDiffAt ℝ 2 a x) (hu : ContDiffAt ℝ 2 u x) (hpoisson : -Δ a x = u x) :
    isotropicLandauDivOp d a u x = modifiedIsotropicLandauOp d 1 a u x := by
  rw [isotropicLandauDivOp_eq_sub_laplacian ha hu, modifiedIsotropicLandauOp_def,
    show Δ a x = -u x by linarith]
  ring

end Operators

/-! ### 2. Radial Symmetry and Punctured Radial Monotonicity -/

section RadialProfiles

/-- Radial symmetry on `ℝ^d`: `f x = f y` whenever `‖x‖ = ‖y‖`. -/
@[expose] def IsRadiallySymmetricProfile {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ = ‖y‖ → f x = f y

/-- Characterization of radial symmetry on `ℝ^d`. -/
@[grind =] theorem isRadiallySymmetricProfile_iff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsRadiallySymmetricProfile f ↔ ∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ = ‖y‖ → f x = f y :=
  Iff.rfl

/-- Radial nonincrease across all of `ℝ^d`: `f y ≤ f x` whenever `‖x‖ ≤ ‖y‖`. -/
@[expose] def IsRadiallyNonincreasing {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ ‖y‖ → f y ≤ f x

/-- Characterization of radial nonincrease on `ℝ^d`. -/
@[grind =] theorem isRadiallyNonincreasing_iff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsRadiallyNonincreasing f ↔ ∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ ‖y‖ → f y ≤ f x :=
  Iff.rfl

/-- Radial nonincrease on the punctured space `ℝ^d \ {0}`: `f y ≤ f x` whenever `x ≠ 0` and
`‖x‖ ≤ ‖y‖` (accommodating singular weak-$L^p$ profiles totalized by `0` at the origin). -/
@[expose] def IsRadiallyNonincreasingPunctured {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d), x ≠ 0 → ‖x‖ ≤ ‖y‖ → f y ≤ f x

/-- Characterization of punctured radial nonincrease on `ℝ^d \ {0}`. -/
@[grind =] theorem isRadiallyNonincreasingPunctured_iff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsRadiallyNonincreasingPunctured f ↔
      ∀ x y : EuclideanSpace ℝ (Fin d), x ≠ 0 → ‖x‖ ≤ ‖y‖ → f y ≤ f x :=
  Iff.rfl

/-- Global radial nonincrease implies punctured radial nonincrease on `ℝ^d \ {0}`. -/
theorem IsRadiallyNonincreasing.punctured {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsRadiallyNonincreasing f) : IsRadiallyNonincreasingPunctured f :=
  fun x y _ hxy ↦ hf x y hxy

/-- Every globally radially nonincreasing profile on `ℝ^d` is radially symmetric. -/
theorem IsRadiallyNonincreasing.isRadiallySymmetricProfile {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsRadiallyNonincreasing f) :
    IsRadiallySymmetricProfile f :=
  fun x y hxy ↦ le_antisymm (hf y x hxy.ge) (hf x y hxy.le)

/-- A globally radially nonincreasing profile on `ℝ^d` attains its maximum at `0`. -/
theorem IsRadiallyNonincreasing.le_apply_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsRadiallyNonincreasing f) (x : EuclideanSpace ℝ (Fin d)) : f x ≤ f 0 :=
  hf 0 x (by simp)

/-- For `d ≥ 1`, any profile continuous at `0` and radially nonincreasing on `ℝ^d \ {0}` is
radially nonincreasing on all of `ℝ^d`. -/
theorem IsRadiallyNonincreasingPunctured.isRadiallyNonincreasing_of_continuousAt_zero {d : ℕ}
    (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hcont : ContinuousAt f 0)
    (hdec : IsRadiallyNonincreasingPunctured f) : IsRadiallyNonincreasing f := by
  intro x y hxy
  rcases ne_or_eq x 0 with hx | rfl
  · exact hdec x y hx hxy
  · rcases eq_or_ne y 0 with rfl | hy
    · exact le_rfl
    · let e : Euc d := EuclideanSpace.single ⟨0, by omega⟩ 1
      have he_norm : ‖e‖ = 1 := by simp [e]
      have he_ne : e ≠ 0 := by intro h0; simp [h0] at he_norm
      have hcont_smul : Continuous (fun r : ℝ ↦ r • e) := continuous_id.smul continuous_const
      have hc : Tendsto (fun r : ℝ ↦ r • e) (𝓝 (0 : ℝ)) (𝓝 (0 : Euc d)) := by
        simpa using hcont_smul.tendsto 0
      have hlim : Tendsto (fun r : ℝ ↦ f (r • e)) (𝓝[>] 0) (𝓝 (f 0)) :=
        hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds hc)
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr hy)] with r hr
      have hre_norm : ‖r • e‖ ≤ ‖y‖ := by
        rw [norm_smul, Real.norm_of_nonneg hr.1.le, he_norm, mul_one]
        exact hr.2.le
      exact hdec (r • e) y (smul_ne_zero hr.1.ne' he_ne) hre_norm

end RadialProfiles

/-! ### 3. 3D Entropy, Nonlocal Dissipation, and Global Smooth Radial Solutions -/

section GlobalRadialSolutions

/-- Three-dimensional Boltzmann entropy `H[u] = ∫ u(x) log u(x) dx`. -/
@[expose] def boltzmannEntropy (u : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ x, u x * Real.log (u x)

/-- Definitional unfolding of `boltzmannEntropy`. -/
theorem boltzmannEntropy_def (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    boltzmannEntropy u = ∫ x, u x * Real.log (u x) := rfl

/-- The Boltzmann entropy of the zero density vanishes. -/
@[simp, grind =] theorem boltzmannEntropy_zero : boltzmannEntropy 0 = 0 := by
  simp [boltzmannEntropy]

/-- Nonnegative pairwise integrand of the 3D isotropic Landau entropy dissipation:
`(1 / 2) * (u x * u y / ‖x - y‖) * ‖u(x)⁻¹ ∇u(x) - u(y)⁻¹ ∇u(y)‖²`. -/
@[expose] def landauDissipationIntegrand (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * (u p.1 * u p.2 / ‖p.1 - p.2‖) *
    ‖(u p.1)⁻¹ • ∇ u p.1 - (u p.2)⁻¹ • ∇ u p.2‖ ^ 2

/-- Definitional unfolding of `landauDissipationIntegrand`. -/
theorem landauDissipationIntegrand_def (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    landauDissipationIntegrand u p = (1 / 2 : ℝ) * (u p.1 * u p.2 / ‖p.1 - p.2‖) *
      ‖(u p.1)⁻¹ • ∇ u p.1 - (u p.2)⁻¹ • ∇ u p.2‖ ^ 2 := rfl

/-- Pointwise nonnegativity of `landauDissipationIntegrand u` when `u ≥ 0`. -/
theorem landauDissipationIntegrand_nonneg {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ∀ x, 0 ≤ u x) (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    0 ≤ landauDissipationIntegrand u p :=
  mul_nonneg (mul_nonneg (by positivity) (div_nonneg (mul_nonneg (hu p.1) (hu p.2))
    (norm_nonneg _))) (sq_nonneg _)

/-- Total nonlocal 3D isotropic Landau entropy dissipation
`D[u] = ∫∫ landauDissipationIntegrand`. -/
@[expose] def landauEntropyDissipation (u : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ p, landauDissipationIntegrand u p

/-- Definitional unfolding of `landauEntropyDissipation`. -/
theorem landauEntropyDissipation_def (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    landauEntropyDissipation u = ∫ p, landauDissipationIntegrand u p := rfl

/-- The nonlocal Landau entropy dissipation of the zero density vanishes. -/
@[simp, grind =] theorem landauEntropyDissipation_zero : landauEntropyDissipation 0 = 0 := by
  simp [landauEntropyDissipation, landauDissipationIntegrand]

/-- Nonnegativity of `landauEntropyDissipation u` when `u ≥ 0`. -/
theorem landauEntropyDissipation_nonneg {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ∀ x, 0 ≤ u x) :
    0 ≤ landauEntropyDissipation u :=
  integral_nonneg (landauDissipationIntegrand_nonneg hu)

/-- Global smooth nonnegative radial solution of the 3D isotropic Landau equation
`∂_t u = a_3[u] Δu + u²` with initial datum `u₀`, strong $L^1$ initial trace, mass conservation,
and integrated second-moment balance. -/
structure IsGlobalSmoothNonnegRadialLandauSolution
    (u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (u₀ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  /-- Pointwise initial condition at `t = 0`. -/
  init_eq : ∀ x, u 0 x = u₀ x
  /-- Strong $L^1(\mathbb{R}^3)$ convergence `u(t) → u₀` as `t → 0⁺`. -/
  tendsto_l1_zero : Tendsto (fun t : ℝ ↦ ∫ x, |u t x - u₀ x|) (𝓝[>] 0) (𝓝 0)
  /-- Joint $C^\infty$ smoothness on `(0, ∞) × ℝ³`. -/
  contDiffOn_pos : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ)
  /-- Nonnegativity on `(0, ∞) × ℝ³`. -/
  nonneg_of_pos : ∀ ⦃t : ℝ⦄, 0 < t → ∀ x, 0 ≤ u t x
  /-- Radial symmetry at every positive time `t > 0`. -/
  radial_of_pos : ∀ ⦃t : ℝ⦄, 0 < t → IsRadiallySymmetricProfile (u t)
  /-- Radial nonincrease on `ℝ³` at every positive time `t > 0`. -/
  nonincreasing_of_pos : ∀ ⦃t : ℝ⦄, 0 < t → IsRadiallyNonincreasing (u t)
  /-- Spatial $L^1(\mathbb{R}^3)$ integrability for all `t ≥ 0`. -/
  integrable_of_nonneg : ∀ ⦃t : ℝ⦄, 0 ≤ t → Integrable (u t)
  /-- Conservation of mass for all `t ≥ 0`. -/
  mass_eq : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∫ x, u t x = ∫ x, u₀ x
  /-- Finite second moment for all `t ≥ 0`. -/
  moment_integrable : ∀ ⦃t : ℝ⦄, 0 ≤ t → Integrable (fun x ↦ ‖x‖ ^ 2 * u t x)
  /-- Finite Boltzmann entropy integrand for all `t ≥ 0`. -/
  entropy_integrable : ∀ ⦃t : ℝ⦄, 0 ≤ t → Integrable (fun x ↦ u t x * Real.log (u t x))
  /-- Temporal integrability of the Coulomb self-energy on `(s, t]` for `0 ≤ s ≤ t`. -/
  selfEnergy_integrableOn : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
    IntegrableOn (fun τ ↦ ∫ x, u τ x * newtonianConvPotential 3 (u τ) x) (Ioc s t)
  /-- Integrated second-moment growth bound on `[s, t]` for `0 ≤ s ≤ t`. -/
  secondMoment_le : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
    (∫ x, (‖x‖ ^ 2 / 2) * u t x) ≤ (∫ x, (‖x‖ ^ 2 / 2) * u s x) +
      ∫ τ in Ioc s t, 2 * ∫ x, u τ x * newtonianConvPotential 3 (u τ) x
  /-- Pointwise classical PDE `∂_t u = a_3[u] Δu + u²` on `(0, ∞) × ℝ³`. -/
  pde_of_pos : ∀ ⦃t : ℝ⦄, 0 < t → ∀ x,
    deriv (fun τ ↦ u τ x) t =
      modifiedIsotropicLandauOp 3 1 (newtonianConvPotential 3 (u t)) (u t) x

/-- Global smooth strictly positive radial solution of the 3D isotropic Landau equation with
initial datum `u₀`, extending `IsGlobalSmoothNonnegRadialLandauSolution` with strict positivity
for `t > 0` and the integrated Boltzmann entropy-dissipation law. -/
structure IsGlobalSmoothPositiveRadialLandauSolution
    (u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (u₀ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop extends
    IsGlobalSmoothNonnegRadialLandauSolution u u₀ where
  /-- Strict positivity `0 < u(t, x)` for all `t > 0` and `x ∈ ℝ³`. -/
  pos_of_pos : ∀ ⦃t : ℝ⦄, 0 < t → ∀ x, 0 < u t x
  /-- Spatial product integrability of the nonnegative entropy-dissipation integrand for `t > 0`. -/
  dissipation_integrable : ∀ ⦃t : ℝ⦄, 0 < t → Integrable (landauDissipationIntegrand (u t))
  /-- Temporal integrability of `D[u(τ)]` on `(s, t]` for `0 ≤ s ≤ t`. -/
  dissipation_integrableOn : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
    IntegrableOn (fun τ ↦ landauEntropyDissipation (u τ)) (Ioc s t)
  /-- Integrated Boltzmann entropy-dissipation inequality on `[s, t]` for `0 ≤ s ≤ t`. -/
  entropy_dissipation_le : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
    boltzmannEntropy (u t) + (4 * Real.pi)⁻¹ * (∫ τ in Ioc s t, landauEntropyDissipation (u τ)) ≤
      boltzmannEntropy (u s)

/-- At every `t > 0`, a global smooth nonnegative radial solution attains its spatial maximum at
the origin: `0 ≤ u(t, x) ≤ u(t, 0)`. -/
theorem IsGlobalSmoothNonnegRadialLandauSolution.le_apply_zero_of_pos
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsGlobalSmoothNonnegRadialLandauSolution u u₀) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 3)) : u t x ≤ u t 0 :=
  (h.nonincreasing_of_pos ht).le_apply_zero x

/-- Every global smooth nonnegative radial solution is globally bounded on `ℝ³` at each fixed
positive time `t > 0`. -/
theorem IsGlobalSmoothNonnegRadialLandauSolution.bounded_at_time
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsGlobalSmoothNonnegRadialLandauSolution u u₀) {t : ℝ} (ht : 0 < t) :
    ∃ M ≥ 0, ∀ x, u t x ≤ M :=
  ⟨u t 0, h.nonneg_of_pos ht 0, h.le_apply_zero_of_pos ht⟩

/-- Every global smooth nonnegative radial solution is uniformly bounded on `[t₁, t₂] × ℝ³` for
every compact time interval `[t₁, t₂]` with `0 < t₁`. -/
theorem IsGlobalSmoothNonnegRadialLandauSolution.bounded_on_Icc
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsGlobalSmoothNonnegRadialLandauSolution u u₀) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) :
    ∃ M ≥ 0, ∀ t ∈ Icc t₁ t₂, ∀ x, u t x ≤ M := by
  have hcont_zero : ContinuousOn (fun t : ℝ ↦ u t 0) (Icc t₁ t₂) := by
    have hsub : Icc t₁ t₂ ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le ht₁ ht.1
    refine (h.contDiffOn_pos.continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) ?_)
    intro t ht; exact ⟨hsub ht, trivial⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_zero
  refine ⟨max M 0, le_max_right _ _, fun t ht x ↦ ?_⟩
  exact (h.le_apply_zero_of_pos (lt_of_lt_of_le ht₁ ht.1) x).trans
    ((le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM t ht).trans (le_max_left _ _)))

end GlobalRadialSolutions

/-! ### 4. Base Case (under standard Lean axioms), Strict-Positivity Sharpness, and Singular
  Weak-$L^7$ Witness -/

section RadialWitnesses

/-- For any nonnegative integrable initial datum `u₀` with zero mass `∫ x, u₀ x = 0`, the time-zero
extension `u(0, x) = u₀(x)`, `u(t, x) = 0` (`t ≠ 0`) is a global smooth nonnegative radial
solution of the 3D isotropic Landau equation. -/
theorem isGlobalSmoothNonnegRadialLandauSolution_of_integral_zero
    {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_int : Integrable u₀)
    (h0 : ∫ x, u₀ x = 0) :
    IsGlobalSmoothNonnegRadialLandauSolution (fun t x ↦ if t = 0 then u₀ x else 0) u₀ := by
  have hu₀_ae : u₀ =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hu₀_nn hu₀_int).mp h0
  have hmom0 : Integrable (fun x ↦ ‖x‖ ^ 2 * u₀ x) :=
    (integrable_zero _ _ _).congr (hu₀_ae.mono fun x hx ↦ by simp [hx])
  have hent0 : Integrable (fun x ↦ u₀ x * Real.log (u₀ x)) :=
    (integrable_zero _ _ _).congr (hu₀_ae.mono fun x hx ↦ by simp [hx])
  refine
    { init_eq := fun x ↦ by simp
      tendsto_l1_zero := ?_
      contDiffOn_pos := ?_
      nonneg_of_pos := fun t ht x ↦ by simp [ht.ne']
      radial_of_pos := fun t ht x y _ ↦ by simp [ht.ne']
      nonincreasing_of_pos := fun t ht x y _ ↦ by simp [ht.ne']
      integrable_of_nonneg := fun t _ ↦ by
        by_cases ht0 : t = 0
        · simpa [ht0] using hu₀_int
        · simp [ht0]
      mass_eq := fun t _ ↦ by
        by_cases ht0 : t = 0
        · simp [ht0]
        · simp [ht0, h0]
      moment_integrable := fun t _ ↦ by
        by_cases ht0 : t = 0
        · simpa [ht0] using hmom0
        · simp [ht0]
      entropy_integrable := fun t _ ↦ by
        by_cases ht0 : t = 0
        · simpa [ht0] using hent0
        · simp [ht0]
      selfEnergy_integrableOn := fun s t _ _ ↦ by
        refine (integrableOn_zero (s := Ioc s t)).congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioc
        have hτ_pos : 0 < τ := lt_of_le_of_lt ‹0 ≤ s› hτ.1
        simp [hτ_pos.ne']
      secondMoment_le := fun s t hs _ ↦ by
        have h_eq_zero (r : ℝ) : ∫ x : Euc 3, (‖x‖ ^ 2 / 2) *
            (if r = 0 then u₀ x else 0) = 0 := by
          by_cases hr : r = 0
          · simp only [hr, ↓reduceIte]
            exact integral_eq_zero_of_ae (hu₀_ae.mono fun x hx ↦ by simp [hx])
          · simp [hr]
        rw [h_eq_zero t, h_eq_zero s, zero_add]
        exact setIntegral_nonneg measurableSet_Ioc fun τ hτ ↦ by
          have hτ0 : τ ≠ 0 := (lt_of_le_of_lt hs hτ.1).ne'
          simp [hτ0]
      pde_of_pos := fun t ht x ↦ by
        have hev : (fun τ : ℝ ↦ if τ = 0 then u₀ x else 0) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds ht] with τ (hτ : 0 < τ)
          simp [hτ.ne']
        have hfun : (fun y : Euc 3 ↦ if t = 0 then u₀ y else 0) = 0 := by
          ext y; simp [ht.ne']
        rw [hev.deriv_eq, deriv_const, hfun]
        simp }
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [ht.ne', ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg (hu₀_nn _)]
    exact h0.symm
  · refine contDiffOn_const (c := (0 : ℝ)).congr fun p hp ↦ ?_
    have hp0 : p.1 ≠ 0 := (mem_Ioi.mp hp.1).ne'
    simp [Function.uncurry, hp0]

/-- Base case (under standard Lean axioms): the identically zero field `u ≡ 0` is a global smooth
nonnegative radial solution for `u₀ ≡ 0`. -/
theorem isGlobalSmoothNonnegRadialLandauSolution_zero :
    IsGlobalSmoothNonnegRadialLandauSolution 0 0 := by
  convert isGlobalSmoothNonnegRadialLandauSolution_of_integral_zero (u₀ := 0)
    (fun _ ↦ le_rfl) (integrable_zero _ _ _) (by simp) with t x
  simp

/-- Sharpness of the positive-mass hypothesis `0 < ∫ u₀` for strict positivity: `u₀ = 0` satisfies
all remaining hypotheses (`0 ≤ u₀`, finite mass, finite second moment, finite entropy, radial
symmetry, radial nonincrease, and `MemLorentz u₀ (ofReal 7) ∞`), yet no continuous mass-conserving
field can be strictly positive at any positive time (in particular no
`IsGlobalSmoothPositiveRadialLandauSolution u 0` exists). -/
theorem not_exists_pos_massConserving_zero_datum :
    ((∀ x : EuclideanSpace ℝ (Fin 3), 0 ≤ (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x) ∧
      Integrable (0 : EuclideanSpace ℝ (Fin 3) → ℝ) ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ‖x‖ ^ 2 * (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x) ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          Real.log ((0 : EuclideanSpace ℝ (Fin 3) → ℝ) x)) ∧
      IsRadiallySymmetricProfile (0 : EuclideanSpace ℝ (Fin 3) → ℝ) ∧
      IsRadiallyNonincreasing (0 : EuclideanSpace ℝ (Fin 3) → ℝ) ∧
      MeasureTheory.MemLorentz (0 : EuclideanSpace ℝ (Fin 3) → ℝ)
        (ENNReal.ofReal 7) ∞ volume) ∧
    (¬ ∃ u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ,
      Continuous (u 1) ∧ (∀ x, 0 < u 1 x) ∧ Integrable (u 1) ∧ ∫ x, u 1 x = 0) ∧
    ¬ ∃ u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ, IsGlobalSmoothPositiveRadialLandauSolution u 0 := by
  refine ⟨⟨fun _ ↦ le_rfl, integrable_zero _ _ _, by simp, by simp, fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ le_rfl, MeasureTheory.MemLorentz.zero⟩, ?_, ?_⟩
  · rintro ⟨u, _, hpos, hint, h0⟩
    have hpos_int : 0 < ∫ x, u 1 x :=
      integral_pos_iff_support_of_nonneg (fun x ↦ (hpos x).le) hint |>.mpr (by
        rw [show Function.support (u 1) = univ from eq_univ_iff_forall.mpr fun x ↦ (hpos x).ne']
        simp)
    linarith
  · rintro ⟨u, hu⟩
    have hpos_int : 0 < ∫ x, u 1 x :=
      integral_pos_iff_support_of_nonneg (fun x ↦ (hu.pos_of_pos zero_lt_one x).le)
        (hu.integrable_of_nonneg zero_le_one) |>.mpr (by
          rw [show Function.support (u 1) = univ from
            eq_univ_iff_forall.mpr fun x ↦ (hu.pos_of_pos zero_lt_one x).ne']
          simp)
    have hm := hu.mass_eq zero_le_one
    simp only [Pi.zero_apply, integral_zero] at hm
    linarith

/-- Unbounded singular radial weak-$L^7$ initial profile
`u₀(x) = ‖x‖^(-3/7)` on `0 < ‖x‖ < 1` and `0` elsewhere. -/
@[expose] def singularRadialWeakSevenDatum (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if 0 < ‖x‖ ∧ ‖x‖ < 1 then ‖x‖ ^ (-(3 / 7 : ℝ)) else 0

/-- Definitional unfolding of `singularRadialWeakSevenDatum`. -/
theorem singularRadialWeakSevenDatum_def (x : EuclideanSpace ℝ (Fin 3)) :
    singularRadialWeakSevenDatum x = if 0 < ‖x‖ ∧ ‖x‖ < 1 then ‖x‖ ^ (-(3 / 7 : ℝ)) else 0 := rfl

private lemma singularRadialWeakSevenDatum_of_mem {x : Euc 3} (hx : 0 < ‖x‖ ∧ ‖x‖ < 1) :
    singularRadialWeakSevenDatum x = ‖x‖ ^ (-(3 / 7 : ℝ)) := by
  rw [singularRadialWeakSevenDatum_def, ite_eq_left hx]

private lemma singularRadialWeakSevenDatum_of_notMem {x : Euc 3} (hx : ¬ (0 < ‖x‖ ∧ ‖x‖ < 1)) :
    singularRadialWeakSevenDatum x = 0 := by
  rw [singularRadialWeakSevenDatum_def, ite_eq_right hx]

private lemma measurable_singularRadialWeakSevenDatum :
    Measurable singularRadialWeakSevenDatum := by
  have heq : singularRadialWeakSevenDatum =
      (ball (0 : Euc 3) 1 \ {0}).indicator (fun x : Euc 3 ↦ ‖x‖ ^ (-(3 / 7 : ℝ))) := by
    ext x
    by_cases hx : 0 < ‖x‖ ∧ ‖x‖ < 1
    · have hmem : x ∈ ball (0 : Euc 3) 1 \ {0} :=
        ⟨by simpa [mem_ball_zero_iff] using hx.2, by simpa using norm_pos_iff.mp hx.1⟩
      rw [singularRadialWeakSevenDatum_of_mem hx, Set.indicator_of_mem hmem]
    · have hnmem : x ∉ ball (0 : Euc 3) 1 \ {0} := by
        rintro ⟨hb, hne⟩; exact hx ⟨norm_pos_iff.mpr (by simpa using hne), by simpa using hb⟩
      rw [singularRadialWeakSevenDatum_of_notMem hx, Set.indicator_of_notMem hnmem]
  rw [heq]
  exact (continuous_norm.measurable.pow_const _).indicator
    (measurableSet_ball.diff (measurableSet_singleton 0))

/-- Domain-authentic singular witness: `singularRadialWeakSevenDatum` is nonnegative, radially
symmetric, radially nonincreasing on `ℝ³ \ {0}`, unbounded near `0`, integrable with strictly
positive mass, has finite second moment and finite Boltzmann entropy, and belongs to
`L^{7,∞}(ℝ³)`. -/
theorem singularRadialWeakSevenDatum_properties :
    (∀ x, 0 ≤ singularRadialWeakSevenDatum x) ∧
    IsRadiallySymmetricProfile singularRadialWeakSevenDatum ∧
    IsRadiallyNonincreasingPunctured singularRadialWeakSevenDatum ∧
    (∀ M : ℝ, ∃ x : EuclideanSpace ℝ (Fin 3), M < singularRadialWeakSevenDatum x) ∧
    Integrable singularRadialWeakSevenDatum ∧
    0 < ∫ x, singularRadialWeakSevenDatum x ∧
    Integrable (fun x ↦ ‖x‖ ^ 2 * singularRadialWeakSevenDatum x) ∧
    Integrable (fun x ↦ singularRadialWeakSevenDatum x *
      Real.log (singularRadialWeakSevenDatum x)) ∧
    MeasureTheory.MemLorentz singularRadialWeakSevenDatum (ENNReal.ofReal 7) ∞ volume := by
  have hnn : ∀ x, 0 ≤ singularRadialWeakSevenDatum x := fun x ↦ by
    rw [singularRadialWeakSevenDatum_def]; split_ifs <;> positivity
  have hrad : IsRadiallySymmetricProfile singularRadialWeakSevenDatum := fun x y hxy ↦ by
    simp [singularRadialWeakSevenDatum_def, hxy]
  have hdec : IsRadiallyNonincreasingPunctured singularRadialWeakSevenDatum := fun x y hx hxy ↦ by
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hx0 hxy
    simp only [singularRadialWeakSevenDatum_def, hx0, hy0, true_and]
    split_ifs with hy1 hx1 hx1
    · exact Real.rpow_le_rpow_of_nonpos hx0 hxy (by norm_num)
    · linarith
    · positivity
    · exact le_rfl
  have hunbdd : ∀ M : ℝ, ∃ x : Euc 3, M < singularRadialWeakSevenDatum x := fun M ↦ by
    let e : Euc 3 := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    have hlim : Tendsto (fun r : ℝ ↦ r ^ (-(3 / 7 : ℝ))) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (by norm_num)
    obtain ⟨r, hr_mem, hr_gt⟩ :=
      ((hlim.eventually_gt_atTop M).and (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
    refine ⟨r • e, ?_⟩
    have hnorm : ‖r • e‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr_gt.1.le, he, mul_one]
    simpa [singularRadialWeakSevenDatum_def, hnorm, hr_gt.1, hr_gt.2] using hr_mem
  have hrpow1 : Integrable (ball (0 : Euc 3) 1 |>.indicator fun x : Euc 3 ↦ ‖x‖ ^ (-(3 / 7 : ℝ))) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (TauCeti.integrableOn_norm_rpow_ball (E := Euc 3) (mu := volume) (s := -(3 / 7 : ℝ))
        (by rw [finrank_euclideanSpace_fin]; norm_num) (R := 1))
  have hrpow2 : Integrable (ball (0 : Euc 3) 1 |>.indicator fun x : Euc 3 ↦ ‖x‖ ^ (-(6 / 7 : ℝ))) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (TauCeti.integrableOn_norm_rpow_ball (E := Euc 3) (mu := volume) (s := -(6 / 7 : ℝ))
        (by rw [finrank_euclideanSpace_fin]; norm_num) (R := 1))
  have hint : Integrable singularRadialWeakSevenDatum := by
    refine hrpow1.congr ?_
    filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ x : Euc 3 ∂volume, x ≠ 0)] with x hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    by_cases hx1 : ‖x‖ < 1 <;> simp [singularRadialWeakSevenDatum_def, hx0, hx1]
  have hpos_mass : 0 < ∫ x, singularRadialWeakSevenDatum x := by
    let s : Set (Euc 3) := ball (0 : Euc 3) (3 / 4) \ closedBall 0 (1 / 4)
    have hs_meas : MeasurableSet s := measurableSet_ball.diff measurableSet_closedBall
    have hs_pos : 0 < volume s := by
      let x₀ : Euc 3 := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
      have hx₀_norm : ‖x₀‖ = 1 / 2 := by
        rw [norm_smul, show ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 by simp,
          Real.norm_of_nonneg (by norm_num)]
        norm_num
      have he : x₀ ∈ s := by
        simp only [s, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, hx₀_norm]
        norm_num
      exact (isOpen_ball.sdiff isClosed_closedBall).measure_pos volume ⟨x₀, he⟩
    have h1_le : ∀ x ∈ s, (1 : ℝ) ≤ singularRadialWeakSevenDatum x := fun x ⟨hb, hc⟩ ↦ by
      have hx14 : 1 / 4 < ‖x‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hc)
      have hx34 : ‖x‖ < 3 / 4 := by simpa [mem_ball_zero_iff] using hb
      rw [singularRadialWeakSevenDatum_of_mem ⟨by linarith, by linarith⟩]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by norm_num)
    have hsub : ∫ _x in s, (1 : ℝ) ≤ ∫ x in s, singularRadialWeakSevenDatum x :=
      setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.trans_le'
        (measure_mono sdiff_subset)).ne) hint.integrableOn hs_meas h1_le
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at hsub
    exact (ENNReal.toReal_pos hs_pos.ne' ((measure_mono sdiff_subset).trans_lt
      measure_ball_lt_top).ne).trans_le (hsub.trans (setIntegral_le_integral hint
        (ae_of_all _ hnn)))
  have hmom : Integrable (fun x ↦ ‖x‖ ^ 2 * singularRadialWeakSevenDatum x) := by
    refine hint.mono' (continuous_norm.pow 2 |>.aestronglyMeasurable.mul hint.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hnn x))]
    by_cases hx : 0 < ‖x‖ ∧ ‖x‖ < 1
    · have hle1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      exact mul_le_of_le_one_left (hnn x) hle1
    · rw [singularRadialWeakSevenDatum_of_notMem hx, mul_zero]
  have hent : Integrable (fun x ↦
      singularRadialWeakSevenDatum x * Real.log (singularRadialWeakSevenDatum x)) := by
    refine hrpow2.mono' (measurable_singularRadialWeakSevenDatum.mul
      measurable_singularRadialWeakSevenDatum.log |>.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : 0 < ‖x‖ ∧ ‖x‖ < 1
    · have hx_ball : x ∈ ball (0 : Euc 3) 1 := by simpa [mem_ball_zero_iff] using hx.2
      have hu_ge1 : 1 ≤ singularRadialWeakSevenDatum x := by
        rw [singularRadialWeakSevenDatum_of_mem hx]
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2.le (by norm_num)
      have hlog_le : Real.log (singularRadialWeakSevenDatum x) ≤ singularRadialWeakSevenDatum x :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hlog_nn : 0 ≤ Real.log (singularRadialWeakSevenDatum x) :=
        Real.log_nonneg hu_ge1
      rw [Real.norm_of_nonneg (mul_nonneg (hnn x) hlog_nn), Set.indicator_of_mem hx_ball]
      refine (mul_le_mul_of_nonneg_left hlog_le (hnn x)).trans_eq ?_
      rw [singularRadialWeakSevenDatum_of_mem hx, ← Real.rpow_add hx.1]
      norm_num
    · rw [singularRadialWeakSevenDatum_of_notMem hx, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) x
  have hweak : MeasureTheory.MemLorentz singularRadialWeakSevenDatum
      (ENNReal.ofReal 7) ∞ volume := by
    rw [MeasureTheory.memLorentz_iff]
    refine ⟨measurable_singularRadialWeakSevenDatum.aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.eLorentzNorm_top_right_eq_iSup_meas_lt _
      (by norm_num) ENNReal.ofReal_ne_top volume]
    have hpinv : ((ENNReal.ofReal 7)⁻¹).toReal = 1 / 7 := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num), one_div]
    rw [hpinv]
    refine lt_of_le_of_lt (iSup₂_le fun t (ht : 0 < t) ↦ ?_)
      (ENNReal.ofReal_lt_top (r := (4 / 3 * Real.pi) ^ (1 / 7 : ℝ)))
    by_cases ht1 : t < 1
    · have hsub : {x : Euc 3 | ENNReal.ofReal t < ‖singularRadialWeakSevenDatum x‖ₑ} ⊆
          ball 0 1 := fun x hx ↦ by
        by_contra hnb
        have hx1 : ¬ (0 < ‖x‖ ∧ ‖x‖ < 1) := fun h ↦ hnb (mem_ball_zero_iff.mpr h.2)
        rw [Set.mem_ofPred_eq, singularRadialWeakSevenDatum_of_notMem hx1] at hx
        simp at hx
      calc ENNReal.ofReal t * volume {x | ENNReal.ofReal t < ‖singularRadialWeakSevenDatum x‖ₑ} ^
              (1 / 7 : ℝ)
          ≤ 1 * (volume (ball (0 : Euc 3) 1)) ^ (1 / 7 : ℝ) := by
            gcongr
            exact ENNReal.ofReal_le_one.mpr ht1.le
        _ = ENNReal.ofReal ((4 / 3 * Real.pi) ^ (1 / 7 : ℝ)) := by
            rw [one_mul, EuclideanSpace.volume_ball_fin_three]
            simp only [one_pow, ENNReal.ofReal_one, one_mul]
            rw [← ENNReal.ofReal_rpow_of_pos (by positivity)]; ring_nf
    · push Not at ht1
      have hsub : {x : Euc 3 | ENNReal.ofReal t < ‖singularRadialWeakSevenDatum x‖ₑ} ⊆
          ball 0 (t ^ (-(7 / 3 : ℝ))) := fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx
        by_cases h01 : 0 < ‖x‖ ∧ ‖x‖ < 1
        · rw [singularRadialWeakSevenDatum_of_mem h01,
            Real.eNorm_eq_ofReal (by positivity),
            ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le] at hx
          rw [mem_ball_zero_iff]
          have hpow := Real.rpow_lt_rpow_of_neg ht hx (by norm_num : -(7 / 3 : ℝ) < 0)
          rwa [← Real.rpow_mul h01.1.le,
            show -(3 / 7 : ℝ) * -(7 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
        · rw [singularRadialWeakSevenDatum_of_notMem h01] at hx
          simp at hx
      calc ENNReal.ofReal t * volume {x | ENNReal.ofReal t < ‖singularRadialWeakSevenDatum x‖ₑ} ^
              (1 / 7 : ℝ)
          ≤ ENNReal.ofReal t * (volume (ball (0 : Euc 3) (t ^ (-(7 / 3 : ℝ))))) ^ (1 / 7 : ℝ) := by
            gcongr
        _ = ENNReal.ofReal ((4 / 3 * Real.pi) ^ (1 / 7 : ℝ)) := by
            rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow (by positivity),
              ← Real.rpow_natCast _ 3, ← Real.rpow_mul ht.le,
              show -(7 / 3 : ℝ) * (3 : ℕ) = -7 by norm_num,
              ← ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_rpow_of_pos (by positivity),
              ← ENNReal.ofReal_mul ht.le]
            congr 1
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht.le,
              show (-7 : ℝ) * (1 / 7 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
              ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
            ring_nf
  exact ⟨hnn, hrad, hdec, hunbdd, hint, hpos_mass, hmom, hent, hweak⟩

end RadialWitnesses

end PaperLib.Analysis.PDE.IsotropicLandau

end
