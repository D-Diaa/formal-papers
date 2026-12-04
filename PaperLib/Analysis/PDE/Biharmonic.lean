module

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Euclidean Spatial Calculus, Biharmonic Equations, and Gauss–Green Uniqueness

This module develops coordinate partial derivatives, gradient/divergence/strain/Hessian tensor
operators, Laplacian commutation identities, and the biharmonic operator `Δ² = Δ ∘ Δ` on
`EuclideanSpace ℝ (Fin d)`, together with Green's identities, mean-strain compatibility, and
clamped biharmonic uniqueness on both general bounded sets of locally finite perimeter (via
`HasLocallyFinitePerimeterOn.integral_trace_fderiv_eq_integral_inner_outerNormal` in
`PaperLib.Geometry.MeasureTheory`) and rectangular boxes (via Mathlib's Bochner divergence
theorem).

## Main declarations

- `partialDeriv`, `partialDeriv_comm`, `ContDiffAt.partialDeriv`, `ContDiffOn.partialDeriv`,
  `ContDiff.partialDeriv`: coordinate partial derivatives on `EuclideanSpace ℝ (Fin d)`.
- `spatialGrad`, `spatialGrad_eq_gradient`, `spatialDiv`, `spatialDiv_eq_trace_fderiv`,
  `spatialDiv_smul`, `spatialDiv_spatialGrad`: Euclidean gradient and divergence bridged to
  Mathlib's `gradient`, `LinearMap.trace`, and `Laplacian.laplacian`.
- `gradMatrix`, `leftGradMatrix`, `symmGrad`, `divMatrix`, `coordHessianMatrix`, `fourthGrad`:
  matrix- and tensor-valued spatial differential operators integrated with
  `Matrix.infinitesimalStrain`.
- `laplacian_eq_sum_partialDeriv`, `laplacian_vec_apply`, `two_smul_divMatrix_symmGrad`,
  `partialDeriv_laplacian_eq_laplacian_partialDeriv`, `spatialDiv_laplacian`,
  `spatialGrad_laplacian`: coordinate and commutation formulas for `Δ` and `symmGrad`.
- `biharmonic`, `biharmonic_eq_sum_fourthGrad`, `IsBiharmonicOn`,
  `IsBiharmonicOn.of_laplacian_eq_zero`: the biharmonic operator `Δ²` and biharmonicity predicate.
- `integral_spatialDiv_eq_integral_inner_outerNormal`, `green_first_identity`,
  `green_second_identity`, `avg_symmGrad_eq_of_linearBC`, `eq_zero_of_isBiharmonicOn_clamped`:
  De Giorgi–Gauss–Green identities, mean-strain compatibility, and clamped biharmonic uniqueness on
  bounded sets of locally finite perimeter.
- `euclideanBox`, `integral_spatialDiv_euclideanBox_eq_zero_of_eq_zero_frontier`,
  `avg_symmGrad_euclideanBox_of_linearBC`, `eq_zero_on_euclideanBox_of_isBiharmonicOn_clamped`:
  rectangular-box Gauss–Green, mean-strain compatibility, and clamped biharmonic uniqueness.
- `isBiharmonicOn_norm_sq`, `isBiharmonicOn_coord_cube`, `not_isBiharmonicOn_coord_fourth`:
  nontrivial positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`.

All public declarations above lie in `namespace PaperLib.Analysis.PDE`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001 (`10.1007/978-3-642-61798-0`).
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, SIAM, 2011 (`10.1137/1.9781611972030`).
* M. Dauge, *Elliptic Boundary Value Problems on Corner Domains*, Springer, 1988
  (`10.1007/bfb0086682`).
* J. L. Lions, E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Springer,
  1972 (`10.1007/978-3-642-65217-2`).
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TopologicalSpace
open PaperLib.Geometry.MeasureTheory
open scoped ContDiff ENNReal Gradient Matrix RealInnerProductSpace Topology

/-! ### Coordinate Partial Derivatives on `EuclideanSpace ℝ (Fin d)` -/

section PartialDeriv

variable {d : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The `i`-th coordinate partial derivative of a function `f : EuclideanSpace ℝ (Fin d) → F`
at `x`, defined as `fderiv ℝ f x (EuclideanSpace.single i 1)`. -/
@[expose] def partialDeriv (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) : F :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

theorem partialDeriv_def (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F) :
    partialDeriv i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

@[grind =]
theorem partialDeriv_apply (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

@[simp, grind =]
theorem partialDeriv_zero (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (0 : EuclideanSpace ℝ (Fin d) → F) x = 0 := by simp [partialDeriv_apply]

@[simp]
theorem partialDeriv_const (i : Fin d) (c : F) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun _ ↦ c) x = 0 := by simp [partialDeriv_apply]

theorem partialDeriv_add {f g : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  simp only [partialDeriv_apply, fderiv_fun_add hf hg, add_apply]

theorem partialDeriv_sub {f g : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  simp only [partialDeriv_apply, fderiv_fun_sub hf hg, sub_apply]

theorem partialDeriv_neg (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y ↦ -f y) x = -partialDeriv i f x := by
  simp only [partialDeriv_apply, fderiv_fun_neg, neg_apply]

theorem partialDeriv_const_smul {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ c • f y) x = c • partialDeriv i f x := by
  change (fderiv ℝ (c • f) x) (EuclideanSpace.single i 1) = c • partialDeriv i f x
  rw [(hf.hasFDerivAt.const_smul c).fderiv, smul_apply, partialDeriv_apply]

theorem partialDeriv_fun_smul {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ φ y • f y) x =
      partialDeriv i φ x • f x + φ x • partialDeriv i f x := by
  simp only [partialDeriv_apply, fderiv_fun_smul hφ hf, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, add_comm]

theorem partialDeriv_fun_mul {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  simpa only [smul_eq_mul] using partialDeriv_fun_smul i hf hg

theorem partialDeriv_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)} (i : Fin d)
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    partialDeriv i (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, partialDeriv i (f k) x := by
  simp only [partialDeriv_apply, fderiv_fun_sum hf, sum_apply]

theorem partialDeriv_congr_nhds {f g : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (h : f =ᶠ[𝓝 x] g) :
    partialDeriv i f x = partialDeriv i g x := by
  simp only [partialDeriv_apply, h.fderiv_eq]

theorem partialDeriv_comp_clm (L : F →L[ℝ] G) {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ L (f y)) x = L (partialDeriv i f x) := by
  have h : HasFDerivAt (fun y ↦ L (f y)) (L.comp (fderiv ℝ f x)) x :=
    L.hasFDerivAt.comp x hf.hasFDerivAt
  simp only [partialDeriv_apply, h.fderiv, ContinuousLinearMap.comp_apply]

theorem partialDeriv_clm (L : EuclideanSpace ℝ (Fin d) →L[ℝ] F) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y ↦ L y) x = L (EuclideanSpace.single i 1) := by
  simp only [partialDeriv_apply, L.fderiv]

theorem partialDeriv_proj {m : ℕ} {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (k : Fin m) (hu : DifferentiableAt ℝ u x) :
    partialDeriv i (fun y ↦ u y k) x = partialDeriv i u x k :=
  partialDeriv_comp_clm (EuclideanSpace.proj (𝕜 := ℝ) k) i hu

/-- Partial differentiation reduces `ContDiffAt` regularity by one order. -/
theorem ContDiffAt.partialDeriv {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ n f x) (hm : m + 1 ≤ n) (i : Fin d) :
    ContDiffAt ℝ m (partialDeriv i f) x := by
  let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] F) →L[ℝ] F :=
    ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1 : ℝ))
  exact ev.contDiff.contDiffAt.comp x (hf.fderiv_right hm)

/-- Partial differentiation reduces `ContDiffOn` regularity by one order on an open set. -/
theorem ContDiffOn.partialDeriv {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → F}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hf : ContDiffOn ℝ n f s) (hs : IsOpen s)
    (hm : m + 1 ≤ n) (i : Fin d) :
    ContDiffOn ℝ m (partialDeriv i f) s :=
  fun _ hx ↦ (ContDiffAt.partialDeriv (hf.contDiffAt (hs.mem_nhds hx)) hm i).contDiffWithinAt

/-- Partial differentiation reduces global `ContDiff` regularity by one order. -/
theorem ContDiff.partialDeriv {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ n f) (hm : m + 1 ≤ n) (i : Fin d) :
    ContDiff ℝ m (partialDeriv i f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ ContDiffAt.partialDeriv hf.contDiffAt hm i

/-- **Schwarz's symmetry theorem** for coordinate partial derivatives of a `C²` function at `x`. -/
theorem partialDeriv_comm {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin d) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : ∀ a b : Fin d, partialDeriv a (partialDeriv b f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    rw [partialDeriv_apply, partialDeriv_def, fderiv_clm_apply hf' (differentiableAt_const _)]
    simp
  rw [h1 i j, h1 j i, (hf.isSymmSndFDerivAt (by simp)).eq]

end PartialDeriv

/-! ### Spatial Gradient, Divergence, Strain, and Higher-Order Tensor Operators -/

section SpatialOperators

variable {d : ℕ}

/-- Spatial gradient vector of `f : EuclideanSpace ℝ (Fin d) → ℝ` at `x`, with coordinates
`(spatialGrad f x) i = partialDeriv i f x`. -/
@[expose] def spatialGrad (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ partialDeriv i f x

theorem spatialGrad_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad f x = (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ partialDeriv i f x := rfl

@[simp, grind =]
theorem spatialGrad_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : spatialGrad f x i = partialDeriv i f x := rfl

/-- `spatialGrad` coincides unconditionally with Mathlib's Riesz-dual `gradient`. -/
theorem spatialGrad_eq_gradient (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : spatialGrad f x = ∇ f x := by
  ext i
  rw [spatialGrad_apply, partialDeriv_apply, ← inner_gradient_left,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial]

/-- Spatial divergence `∑ i, ∂_i u_i` of a vector field on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def spatialDiv (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, partialDeriv i (fun y ↦ u y i) x

theorem spatialDiv_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv u x = ∑ i : Fin d, partialDeriv i (fun y ↦ u y i) x := rfl

@[grind =]
theorem spatialDiv_apply (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv u x = ∑ i : Fin d, partialDeriv i (fun y ↦ u y i) x := rfl

/-- At a differentiability point, `spatialDiv u x` equals the coordinate-free trace
`LinearMap.trace ℝ _ (fderiv ℝ u x)` used in the De Giorgi–Gauss–Green formula. -/
theorem spatialDiv_eq_trace_fderiv {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    spatialDiv u x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ u x : _ →ₗ[ℝ] _) := by
  rw [spatialDiv_apply,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv_proj i i hu, Matrix.diag_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  rfl

/-- Product rule for the spatial divergence: `div (φ • u) = ⟪∇ φ, u⟫ + φ * div u`. -/
theorem spatialDiv_smul {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    spatialDiv (fun y ↦ φ y • u y) x =
      ⟪spatialGrad φ x, u x⟫_ℝ + φ x * spatialDiv u x := by
  rw [spatialDiv_apply, spatialDiv_apply, EuclideanSpace.inner_eq_star_dotProduct, Finset.mul_sum]
  simp only [star_trivial, dotProduct, spatialGrad_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu
  simpa only [PiLp.smul_apply, smul_eq_mul, mul_comm (u x i)] using partialDeriv_fun_mul i hφ hui

/-- Spatial Jacobian matrix `(gradMatrix u x) i j = ∂_j u_i (x)`. -/
@[expose] def gradMatrix (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ partialDeriv j (fun y ↦ u y i) x

theorem gradMatrix_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    gradMatrix u x = Matrix.of fun i j ↦ partialDeriv j (fun y ↦ u y i) x := rfl

@[simp, grind =]
theorem gradMatrix_apply (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    gradMatrix u x i j = partialDeriv j (fun y ↦ u y i) x := rfl

@[simp, grind =]
theorem trace_gradMatrix (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : (gradMatrix u x).trace = spatialDiv u x := rfl

/-- The Jacobian matrix of a linear displacement field `x ↦ A.toEuclideanLin x` is `A`. -/
theorem gradMatrix_toEuclideanLin (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : gradMatrix (fun y ↦ A.toEuclideanLin y) x = A := by
  ext i j
  rw [gradMatrix_apply]
  have hlin : (fun y : EuclideanSpace ℝ (Fin d) ↦ (A.toEuclideanLin y) i) =
      (EuclideanSpace.proj (𝕜 := ℝ) i ∘L A.toEuclideanLin.toContinuousLinearMap) := rfl
  rw [hlin, partialDeriv_clm]
  change (A.mulVec (Pi.single j 1)) i = A i j
  simp [Matrix.mulVec_single]

/-- Transposed spatial gradient matrix `(leftGradMatrix u x) i j = ∂_i u_j (x)`. -/
@[expose] def leftGradMatrix (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ := (gradMatrix u x)ᵀ

theorem leftGradMatrix_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : leftGradMatrix u x = (gradMatrix u x)ᵀ := rfl

@[simp, grind =]
theorem leftGradMatrix_apply (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    leftGradMatrix u x i j = partialDeriv i (fun y ↦ u y j) x := rfl

/-- Symmetric gradient (infinitesimal strain) tensor field
`symmGrad u x = (1 / 2) • (gradMatrix u x + (gradMatrix u x)ᵀ)`. -/
@[expose] def symmGrad (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.infinitesimalStrain (gradMatrix u x)

theorem symmGrad_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    symmGrad u x = Matrix.infinitesimalStrain (gradMatrix u x) := rfl

@[simp, grind =]
theorem symmGrad_apply (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    symmGrad u x i j = (1 / 2 : ℝ) *
      (partialDeriv j (fun y ↦ u y i) x + partialDeriv i (fun y ↦ u y j) x) := by
  simp only [symmGrad_def, Matrix.infinitesimalStrain_apply, gradMatrix_apply]

/-- The symmetric gradient tensor `symmGrad u x` is always symmetric. -/
theorem isSymm_symmGrad (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : (symmGrad u x).IsSymm :=
  Matrix.isSymm_infinitesimalStrain (gradMatrix u x)

@[simp, grind =]
theorem trace_symmGrad (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : (symmGrad u x).trace = spatialDiv u x := by
  rw [symmGrad_def, Matrix.trace_infinitesimalStrain, trace_gradMatrix]

/-- For a linear displacement field `x ↦ A.toEuclideanLin x`, `symmGrad` equals
`Matrix.infinitesimalStrain A`. -/
theorem symmGrad_toEuclideanLin (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    symmGrad (fun y ↦ A.toEuclideanLin y) x = Matrix.infinitesimalStrain A := by
  rw [symmGrad_def, gradMatrix_toEuclideanLin]

/-- Row-wise divergence of a matrix field `(divMatrix σ x) i = ∑ j, ∂_j (σ_{i j}) (x)`. -/
@[expose] def divMatrix (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
    ∑ j : Fin d, partialDeriv j (fun y ↦ σ y i j) x

theorem divMatrix_def (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    divMatrix σ x = (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
      ∑ j : Fin d, partialDeriv j (fun y ↦ σ y i j) x := rfl

@[simp, grind =]
theorem divMatrix_apply (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    divMatrix σ x i = ∑ j : Fin d, partialDeriv j (fun y ↦ σ y i j) x := rfl

/-- Coordinate Hessian matrix `(coordHessianMatrix f x) i j = ∂_i ∂_j f (x)`. -/
@[expose] def coordHessianMatrix (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ partialDeriv i (partialDeriv j f) x

theorem coordHessianMatrix_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordHessianMatrix f x = Matrix.of fun i j ↦ partialDeriv i (partialDeriv j f) x := rfl

@[simp, grind =]
theorem coordHessianMatrix_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    coordHessianMatrix f x i j = partialDeriv i (partialDeriv j f) x := rfl

/-- The coordinate Hessian of a `C²` scalar function is symmetric. -/
theorem isSymm_hessianMatrix {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) : (coordHessianMatrix f x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, coordHessianMatrix_apply, partialDeriv_comm hf j i]

/-- Fourth-order partial derivative tensor
`fourthGrad f x i j k l = ∂_i ∂_j ∂_k ∂_l f (x)`. -/
@[expose] def fourthGrad (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i j k l : Fin d) : ℝ :=
  partialDeriv i (partialDeriv j (partialDeriv k (partialDeriv l f))) x

theorem fourthGrad_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fourthGrad f x =
      fun i j k l ↦ partialDeriv i (partialDeriv j (partialDeriv k (partialDeriv l f))) x := rfl

@[grind =]
theorem fourthGrad_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i j k l : Fin d) :
    fourthGrad f x i j k l =
      partialDeriv i (partialDeriv j (partialDeriv k (partialDeriv l f))) x := rfl

end SpatialOperators

/-! ### Laplacian Commutation Identities and the Biharmonic Operator -/

section LaplacianAndBiharmonic

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Coordinate formula for the Laplacian on `EuclideanSpace ℝ (Fin d)`:
`Δ f x = ∑ i, ∂_i (∂_i f) x` whenever `fderiv ℝ f` is differentiable at `x`. -/
theorem laplacian_eq_sum_partialDeriv {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    Δ f x = ∑ i : Fin d, partialDeriv i (partialDeriv i f) x := by
  simpa only [partialDeriv_def, EuclideanSpace.basisFun_apply] using
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hf

/-- Coordinate formula for the Laplacian under `ContDiffAt ℝ 2 f x`. -/
theorem laplacian_eq_sum_partialDeriv_of_contDiffAt {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = ∑ i : Fin d, partialDeriv i (partialDeriv i f) x :=
  laplacian_eq_sum_partialDeriv
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

private lemma contDiffAt_spatialGrad {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ n f x) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (spatialGrad f) x := by
  have hEq : spatialGrad f =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap) ∘
        fderiv ℝ f := funext fun y ↦ spatialGrad_eq_gradient f y
  rw [hEq]
  exact ((InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.contDiff).contDiffAt.comp x
      (hf.fderiv_right hm)

private lemma contDiffOn_spatialGrad {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hf : ContDiffOn ℝ n f U) (hU : IsOpen U)
    (hm : m + 1 ≤ n) : ContDiffOn ℝ m (spatialGrad f) U :=
  fun _ hx ↦ (contDiffAt_spatialGrad (hf.contDiffAt (hU.mem_nhds hx)) hm).contDiffWithinAt

private lemma contDiffAt_laplacian_two {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 4 f x) :
    ContDiffAt ℝ 2 (Δ f) x := by
  have hEq : Δ f =ᶠ[𝓝 x] fun y ↦ ∑ j : Fin d, partialDeriv j (partialDeriv j f) y := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact laplacian_eq_sum_partialDeriv_of_contDiffAt (hy.of_le (by norm_num))
  exact (ContDiffAt.sum fun j _ ↦
    ContDiffAt.partialDeriv (ContDiffAt.partialDeriv hf (m := 3) (by norm_num) j) (m :=
      2) (by norm_num) j
    ).congr_of_eventuallyEq hEq

private lemma contDiffOn_laplacian_two {f : EuclideanSpace ℝ (Fin d) → F}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hf : ContDiffOn ℝ 4 f U) (hU : IsOpen U) :
    ContDiffOn ℝ 2 (Δ f) U :=
  fun _ hx ↦ (contDiffAt_laplacian_two (hf.contDiffAt (hU.mem_nhds hx))).contDiffWithinAt

/-- The trace of `coordHessianMatrix f x` equals `Δ f x` for a `C²` scalar function. -/
theorem trace_coordHessianMatrix_eq_laplacian {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    (coordHessianMatrix f x).trace = Δ f x := by
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hf]; rfl

/-- `spatialDiv (spatialGrad f) x = Δ f x` for a `C²` scalar function `f`. -/
theorem spatialDiv_spatialGrad {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    spatialDiv (spatialGrad f) x = Δ f x := by
  rw [spatialDiv_apply, laplacian_eq_sum_partialDeriv_of_contDiffAt hf]; rfl

/-- Componentwise Laplacian of a `C²` vector field: `(Δ u x) i = Δ (fun y ↦ u y i) x`. -/
theorem laplacian_vec_apply {m : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) (i : Fin m) :
    (Δ u x) i = Δ (fun y ↦ u y i) x :=
  (hu.laplacian_CLM_comp_left (l := EuclideanSpace.proj (𝕜 := ℝ) i)).symm

/-- Linear-elasticity divergence identity: for a `C²` vector field `u`,
`2 • divMatrix (symmGrad u) x = Δ u x + spatialGrad (spatialDiv u) x`. -/
theorem two_smul_divMatrix_symmGrad
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    (2 : ℝ) • divMatrix (symmGrad u) x = Δ u x + spatialGrad (spatialDiv u) x := by
  have hui : ∀ k : Fin d, ContDiffAt ℝ 2 (fun y ↦ u y k) x := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x hu
  have hdu : ∀ i j, DifferentiableAt ℝ (partialDeriv j (fun y ↦ u y i)) x := fun i j ↦
    (ContDiffAt.partialDeriv (hui i) (m := 1) (by norm_num) j).differentiableAt (by norm_num)
  have hdiv_fun : spatialDiv u = fun y ↦ ∑ j : Fin d, partialDeriv j (fun z ↦ u z j) y := rfl
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, divMatrix_apply, PiLp.add_apply,
    laplacian_vec_apply hu i, laplacian_eq_sum_partialDeriv_of_contDiffAt (hui i),
    spatialGrad_apply, hdiv_fun, partialDeriv_sum Finset.univ i (fun j _ ↦ hdu j j),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun y ↦ symmGrad u y i j) =
      fun y ↦ (1 / 2 : ℝ) • (partialDeriv j (fun z ↦ u z i) y +
        partialDeriv i (fun z ↦ u z j) y) := by
    funext y; simp only [symmGrad_apply, smul_eq_mul]
  rw [hfun, partialDeriv_const_smul j (1 / 2 : ℝ) ((hdu i j).fun_add (hdu j i)),
    partialDeriv_add j (hdu i j) (hdu j i), smul_eq_mul, partialDeriv_comm (hui j) j i]
  ring

/-- Commutation of coordinate partial derivatives and the Laplacian for `C³` functions:
`∂_i (Δ f) x = Δ (∂_i f) x`. -/
theorem partialDeriv_laplacian_eq_laplacian_partialDeriv
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 3 f x) (i : Fin d) :
    partialDeriv i (Δ f) x = Δ (partialDeriv i f) x := by
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 f y := hf.eventually (by simp)
  have hΔ_eq : Δ f =ᶠ[𝓝 x] fun y ↦ ∑ j : Fin d, partialDeriv j (partialDeriv j f) y := by
    filter_upwards [hev] with y hy
    exact laplacian_eq_sum_partialDeriv_of_contDiffAt (hy.of_le (by norm_num))
  have hdiff : ∀ j, DifferentiableAt ℝ (partialDeriv j (partialDeriv j f)) x := fun j ↦
    ((ContDiffAt.partialDeriv (ContDiffAt.partialDeriv hf (m := 2) (by norm_num) j) (m := 1)
      (by norm_num) j).differentiableAt (by norm_num))
  rw [partialDeriv_congr_nhds i hΔ_eq, partialDeriv_sum Finset.univ i (fun j _ ↦ hdiff j),
    laplacian_eq_sum_partialDeriv_of_contDiffAt (ContDiffAt.partialDeriv hf (m :=
      2) (by norm_num) i)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomm1 : partialDeriv i (partialDeriv j (partialDeriv j f)) x =
      partialDeriv j (partialDeriv i (partialDeriv j f)) x :=
    partialDeriv_comm (ContDiffAt.partialDeriv hf (m := 2) (by norm_num) j) i j
  have hcomm2 :
      partialDeriv i (partialDeriv j f) =ᶠ[𝓝 x] partialDeriv j (partialDeriv i f) := by
    filter_upwards [hev] with y hy
    exact partialDeriv_comm (hy.of_le (by norm_num)) i j
  rw [hcomm1, partialDeriv_congr_nhds j hcomm2]

/-- Divergence commutes with the Laplacian on `C³` vector fields: `div (Δ u) = Δ (div u)`. -/
theorem spatialDiv_laplacian
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 3 u x) :
    spatialDiv (Δ u) x = Δ (spatialDiv u) x := by
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 u y := hu.eventually (by simp)
  have hui : ∀ i : Fin d, ContDiffAt ℝ 3 (fun y ↦ u y i) x := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hu
  have hdiv_eq : spatialDiv u = fun y ↦ ∑ i : Fin d, partialDeriv i (fun z ↦ u z i) y := rfl
  have hdiv_cd : ContDiffAt ℝ 2 (spatialDiv u) x := by
    rw [hdiv_eq]
    exact ContDiffAt.sum fun i _ ↦ ContDiffAt.partialDeriv (hui i) (m := 2) (by norm_num) i
  rw [spatialDiv_apply, laplacian_eq_sum_partialDeriv_of_contDiffAt hdiv_cd]
  have hcoord : ∀ i, (fun y ↦ Δ u y i) =ᶠ[𝓝 x] Δ (fun y ↦ u y i) := fun i ↦ by
    filter_upwards [hev] with y hy
    exact laplacian_vec_apply (hy.of_le (by norm_num)) i
  have hsum : ∀ j : Fin d,
      partialDeriv j (partialDeriv j (spatialDiv u)) x =
        ∑ i : Fin d, partialDeriv j (partialDeriv j (partialDeriv i (fun y ↦ u y i))) x := by
    intro j
    have hinner : partialDeriv j (spatialDiv u) =ᶠ[𝓝 x]
        fun y ↦ ∑ i : Fin d, partialDeriv j (partialDeriv i (fun z ↦ u z i)) y := by
      filter_upwards [hev] with y hy
      rw [hdiv_eq]
      exact partialDeriv_sum Finset.univ j fun i _ ↦
        (ContDiffAt.partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp y hy)
          (m := 2) (by norm_num) i).differentiableAt (by norm_num)
    rw [partialDeriv_congr_nhds j hinner]
    exact partialDeriv_sum Finset.univ j fun i _ ↦
      (ContDiffAt.partialDeriv (ContDiffAt.partialDeriv (hui i) (m := 2) (by norm_num) i) (m := 1)
        (by norm_num) j).differentiableAt (by norm_num)
  simp_rw [hsum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv_congr_nhds i (hcoord i),
    partialDeriv_laplacian_eq_laplacian_partialDeriv (hui i) i,
    laplacian_eq_sum_partialDeriv_of_contDiffAt (ContDiffAt.partialDeriv (hui i) (m :=
      2) (by norm_num) i)]

/-- Gradient commutes with the Laplacian on `C³` scalar fields: `∇ (Δ f) = Δ (∇ f)`. -/
theorem spatialGrad_laplacian {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 3 f x) :
    spatialGrad (Δ f) x = Δ (spatialGrad f) x := by
  ext i
  rw [spatialGrad_apply, laplacian_vec_apply (contDiffAt_spatialGrad hf (by norm_num)) i]
  simpa only [spatialGrad_apply] using partialDeriv_laplacian_eq_laplacian_partialDeriv hf i

/-- The biharmonic operator `Δ² f = Δ (Δ f)` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def biharmonic (f : EuclideanSpace ℝ (Fin d) → F) :
    EuclideanSpace ℝ (Fin d) → F := Δ (Δ f)

theorem biharmonic_def (f : EuclideanSpace ℝ (Fin d) → F) : biharmonic f = Δ (Δ f) := rfl

@[grind =]
theorem biharmonic_apply (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    biharmonic f x = Δ (Δ f) x := rfl

@[simp, grind =]
theorem biharmonic_zero (x : EuclideanSpace ℝ (Fin d)) :
    biharmonic (0 : EuclideanSpace ℝ (Fin d) → F) x = 0 := by
  have h0 : (Δ (0 : EuclideanSpace ℝ (Fin d) → F)) = 0 := laplacian_const
  rw [biharmonic_apply, h0]
  exact congrFun (laplacian_const (c := (0 : F))) x

@[simp]
theorem biharmonic_const (c : F) (x : EuclideanSpace ℝ (Fin d)) :
    biharmonic (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
  rw [biharmonic_apply, laplacian_const]
  exact congrFun (laplacian_const (c := (0 : F))) x

/-- The biharmonic operator loses four derivatives globally. -/
theorem ContDiff.biharmonic {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ n f) (hm : m + 4 ≤ n) : ContDiff ℝ m (biharmonic f) :=
  (hf.laplacian (by calc (m + 2) + 2 = m + 4 := by norm_num [add_assoc]
    _ ≤ n := hm)).laplacian le_rfl

/-- Coordinate fourth-derivative expansion of the biharmonic operator for `C⁴` scalar functions:
`biharmonic f x = ∑ i, ∑ j, ∂_i ∂_i ∂_j ∂_j f (x)`. -/
theorem biharmonic_eq_sum_fourthGrad {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 4 f x) :
    biharmonic f x = ∑ i : Fin d, ∑ j : Fin d, fourthGrad f x i i j j := by
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 4 f y := hf.eventually (by simp)
  rw [biharmonic_apply, laplacian_eq_sum_partialDeriv_of_contDiffAt (contDiffAt_laplacian_two hf)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : partialDeriv i (Δ f) =ᶠ[𝓝 x]
      fun y ↦ ∑ j : Fin d, partialDeriv i (partialDeriv j (partialDeriv j f)) y := by
    filter_upwards [hev] with y hy
    have hΔy : Δ f =ᶠ[𝓝 y] fun z ↦ ∑ j : Fin d, partialDeriv j (partialDeriv j f) z := by
      filter_upwards [hy.eventually (by simp)] with z hz
      exact laplacian_eq_sum_partialDeriv_of_contDiffAt (hz.of_le (by norm_num))
    rw [partialDeriv_congr_nhds i hΔy]
    exact partialDeriv_sum Finset.univ i fun j _ ↦
      (ContDiffAt.partialDeriv (ContDiffAt.partialDeriv hy (m := 3) (by norm_num) j) (m := 2)
        (by norm_num) j).differentiableAt (by norm_num)
  rw [partialDeriv_congr_nhds i h1]
  exact partialDeriv_sum Finset.univ i fun j _ ↦
    (ContDiffAt.partialDeriv (ContDiffAt.partialDeriv (ContDiffAt.partialDeriv hf (m := 3)
      (by norm_num) j) (m := 2) (by norm_num) j) (m := 1) (by norm_num) i).differentiableAt
      (by norm_num)

/-- A function `f` is **biharmonic** on a subset `s` if `Δ² f x = 0` at every `x ∈ s`. -/
@[expose] def IsBiharmonicOn (f : EuclideanSpace ℝ (Fin d) → F)
    (s : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ s, biharmonic f x = 0

@[grind =]
theorem isBiharmonicOn_iff {f : EuclideanSpace ℝ (Fin d) → F}
    {s : Set (EuclideanSpace ℝ (Fin d))} :
    IsBiharmonicOn f s ↔ ∀ x ∈ s, biharmonic f x = 0 := Iff.rfl

theorem IsBiharmonicOn.mono {f : EuclideanSpace ℝ (Fin d) → F}
    {s t : Set (EuclideanSpace ℝ (Fin d))} (hf : IsBiharmonicOn f t) (hst : s ⊆ t) :
    IsBiharmonicOn f s := fun x hx ↦ hf x (hst hx)

/-- Every function whose Laplacian vanishes on an open set `s` is biharmonic on `s`. -/
theorem IsBiharmonicOn.of_laplacian_eq_zero {f : EuclideanSpace ℝ (Fin d) → F}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : IsOpen s) (hf : ∀ x ∈ s, Δ f x = 0) :
    IsBiharmonicOn f s := by
  intro x hx
  have h0 : Δ f =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (hs.mem_nhds hx) hf
  rw [biharmonic_apply, (laplacian_congr_nhds h0).self_of_nhds]
  exact congrFun (laplacian_const (c := (0 : F))) x

private lemma laplacian_congr_add_at {f g : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y ↦ f y + g y) x = Δ f x + Δ g x := by
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    exact ⟨hfy.differentiableAt (by norm_num), hgy.differentiableAt (by norm_num)⟩
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt (hf.add hg),
    laplacian_eq_sum_partialDeriv_of_contDiffAt hf,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : partialDeriv i (fun y ↦ f y + g y) =ᶠ[𝓝 x]
      fun y ↦ partialDeriv i f y + partialDeriv i g y := by
    filter_upwards [hev] with y ⟨hfy, hgy⟩; exact partialDeriv_add i hfy hgy
  rw [partialDeriv_congr_nhds i h1]
  exact partialDeriv_add i
    ((ContDiffAt.partialDeriv hf (m := 1) (by norm_num) i).differentiableAt (by norm_num))
    ((ContDiffAt.partialDeriv hg (m := 1) (by norm_num) i).differentiableAt (by norm_num))

private lemma laplacian_const_smul_at {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ) (hf : ContDiffAt ℝ 2 f x) :
    Δ (fun y ↦ c • f y) x = c • Δ f x := by
  simpa only [Function.comp_def, smul_apply, ContinuousLinearMap.id_apply] using
    hf.laplacian_CLM_comp_left (l := c • ContinuousLinearMap.id ℝ F)

/-- The sum of two `C⁴` biharmonic functions is biharmonic. -/
theorem IsBiharmonicOn.add {f g : EuclideanSpace ℝ (Fin d) → F}
    {s : Set (EuclideanSpace ℝ (Fin d))}
    (hf : IsBiharmonicOn f s) (hg : IsBiharmonicOn g s)
    (hfc : ∀ x ∈ s, ContDiffAt ℝ 4 f x) (hgc : ∀ x ∈ s, ContDiffAt ℝ 4 g x) :
    IsBiharmonicOn (fun y ↦ f y + g y) s := by
  intro x hx
  have hfx := hfc x hx; have hgx := hgc x hx
  have hΔadd : Δ (fun y ↦ f y + g y) =ᶠ[𝓝 x] fun y ↦ Δ f y + Δ g y := by
    filter_upwards [hfx.eventually (by simp), hgx.eventually (by simp)] with y hfy hgy
    exact laplacian_congr_add_at (hfy.of_le (by norm_num)) (hgy.of_le (by norm_num))
  rw [biharmonic_apply, (laplacian_congr_nhds hΔadd).self_of_nhds,
    laplacian_congr_add_at (contDiffAt_laplacian_two hfx) (contDiffAt_laplacian_two hgx)]
  change biharmonic f x + biharmonic g x = 0
  rw [hf x hx, hg x hx, add_zero]

/-- A scalar multiple of a `C⁴` biharmonic function is biharmonic. -/
theorem IsBiharmonicOn.const_smul {f : EuclideanSpace ℝ (Fin d) → F}
    {s : Set (EuclideanSpace ℝ (Fin d))} (c : ℝ) (hf : IsBiharmonicOn f s)
    (hfc : ∀ x ∈ s, ContDiffAt ℝ 4 f x) :
    IsBiharmonicOn (fun y ↦ c • f y) s := by
  intro x hx
  have hfx := hfc x hx
  have hΔsmul : Δ (fun y ↦ c • f y) =ᶠ[𝓝 x] fun y ↦ c • Δ f y := by
    filter_upwards [hfx.eventually (by simp)] with y hfy
    exact laplacian_const_smul_at c (hfy.of_le (by norm_num))
  rw [biharmonic_apply, (laplacian_congr_nhds hΔsmul).self_of_nhds,
    laplacian_const_smul_at c (contDiffAt_laplacian_two hfx)]
  change c • biharmonic f x = 0
  rw [hf x hx, smul_zero]

end LaplacianAndBiharmonic

/-! ### Shared Divergence-Vanishing Consequences (Ray Exit, Mean Strain, Clamped Uniqueness) -/

section SharedGaussGreenCore

variable {d : ℕ}

/-- If `w` is continuous on the closure of a bounded open set `s ⊆ ℝ^d` (`0 < d`), vanishes on
`frontier s`, and has zero spatial gradient on `s`, then `w` vanishes identically on `s`. -/
private lemma eq_zero_on_of_spatialGrad_eq_zero_of_frontier_eq_zero
    (hd : 0 < d) {s : Set (EuclideanSpace ℝ (Fin d))} (hs_open : IsOpen s)
    (hs_bdd : Bornology.IsBounded s) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : ContinuousOn w (closure s)) (hw_diff : DifferentiableOn ℝ w s)
    (hgrad : ∀ x ∈ s, spatialGrad w x = 0) (hbdy : ∀ x ∈ frontier s, w x = 0) :
    ∀ x ∈ s, w x = 0 := by
  intro x hx
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hv_norm : ‖v‖ = 1 := by
    have hv_eq : v = EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩ := by
      simp [v, EuclideanSpace.basisFun_apply]
    rw [hv_eq]
    exact (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one ⟨0, hd⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • v
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ γ t ∉ s}
  have hT_nonempty : T.Nonempty := by
    obtain ⟨R, hR⟩ := hs_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let M : ℝ := max R 0 + ‖x‖ + 1
    refine ⟨M, by positivity, fun hmem ↦ ?_⟩
    have hle : ‖γ M‖ ≤ R := by simpa only [mem_closedBall_zero_iff] using hR hmem
    have hge : M - ‖x‖ ≤ ‖γ M‖ := by
      have h1 : ‖M • v‖ - ‖x‖ ≤ ‖x + M • v‖ := by
        simpa only [add_comm x, sub_neg_eq_add, norm_neg] using norm_sub_norm_le (M • v) (-x)
      rwa [norm_smul, hv_norm, mul_one, Real.norm_of_nonneg (by positivity)] at h1
    linarith [le_max_left R 0]
  have hT_bdd : BddBelow T := ⟨0, fun _ ht ↦ ht.1⟩
  have hT_closed : IsClosed T := isClosed_Ici.inter (hs_open.isClosed_compl.preimage hγ_cont)
  let t₀ : ℝ := sInf T
  have ht₀_mem : t₀ ∈ T := hT_closed.csInf_mem hT_nonempty hT_bdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 fun h0 ↦
    (h0 ▸ ht₀_mem).2 (by simpa [γ] using hx)
  have hray_in : ∀ t ∈ Ico (0 : ℝ) t₀, γ t ∈ s := fun t ht ↦ by
    by_contra hnot; linarith [csInf_le hT_bdd ⟨ht.1, hnot⟩, ht.2]
  have hγ_t₀_cl : γ t₀ ∈ closure s := by
    rw [mem_closure_iff_nhds]; intro U hU
    obtain ⟨δ, hδ, hδU⟩ :=
      Metric.mem_nhds_iff.mp (hγ_cont.continuousAt.preimage_mem_nhds hU)
    let t₁ : ℝ := max 0 (t₀ - δ / 2)
    have ht₁_mem : t₁ ∈ Ico 0 t₀ := ⟨le_max_left _ _, max_lt ht₀_pos (by linarith)⟩
    have hdist : dist t₁ t₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_mem.2)]
      linarith [le_max_right (0 : ℝ) (t₀ - δ / 2)]
    exact ⟨γ t₁, hδU hdist, hray_in t₁ ht₁_mem⟩
  have hγ_t₀_fr : γ t₀ ∈ frontier s :=
    ⟨hγ_t₀_cl, by rw [hs_open.interior_eq]; exact ht₀_mem.2⟩
  have hg_cont : ContinuousOn (w ∘ γ) (Icc 0 t₀) :=
    hw_cont.comp hγ_cont.continuousOn fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hγ_t₀_cl
      · exact subset_closure (hray_in t ⟨ht.1, hlt⟩)
  have hg_hasDeriv : ∀ t ∈ Ioo (0 : ℝ) t₀, HasDerivAt (w ∘ γ) 0 t := by
    intro t ht
    have hγt : γ t ∈ s := hray_in t ⟨ht.1.le, ht.2⟩
    have hwd : DifferentiableAt ℝ w (γ t) :=
      (hw_diff (γ t) hγt).differentiableAt (hs_open.mem_nhds hγt)
    have hγd : HasDerivAt γ v t := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add x
    have hcomp := hwd.hasFDerivAt.comp_hasDerivAt t hγd
    have hzero : fderiv ℝ w (γ t) v = 0 := by
      rw [← inner_gradient_left, ← spatialGrad_eq_gradient, hgrad (γ t) hγt, inner_zero_left]
    rwa [hzero] at hcomp
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (w ∘ γ) (fun _ ↦ 0) ht₀_pos hg_cont
    hg_hasDeriv
  rw [sub_zero, eq_comm, div_eq_zero_iff] at hslope
  have hconst : w (γ 0) = w (γ t₀) := (sub_eq_zero.mp (hslope.resolve_right ht₀_pos.ne')).symm
  simpa [γ, hbdy (γ t₀) hγ_t₀_fr] using hconst

/-- If a continuous nonnegative function `g` on an open set `s` has zero integral over `s`, then
`g` vanishes identically on `s`. -/
private lemma eq_zero_on_of_integral_eq_zero_of_nonneg {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs_open : IsOpen s) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : ContinuousOn g s)
    (hg_nn : ∀ x ∈ s, 0 ≤ g x) (hg_int : IntegrableOn g s volume)
    (hzero : ∫ x in s, g x = 0) : ∀ x ∈ s, g x = 0 := by
  have hae : ∀ᵐ y ∂(volume.restrict s), g y = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' hs_open.measurableSet).mpr (Eventually.of_forall hg_nn)) hg_int).mp hzero
  intro x hx; by_contra hne
  have hpos : 0 < g x := lt_of_le_of_ne (hg_nn x hx) (Ne.symm hne)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
    ((hg_cont.continuousAt (hs_open.mem_nhds hx)).preimage_mem_nhds (Ioi_mem_nhds hpos))
    (hs_open.mem_nhds hx)
  have hsub : ball x r ⊆ {y | g y ≠ 0} ∩ s :=
    fun y hy ↦ ⟨(hball hy).1.ne', (hball hy).2⟩
  have hnull : volume.restrict s {y | g y ≠ 0} = 0 := ae_iff.mp hae
  have hnull' : volume ({y | g y ≠ 0} ∩ s) = 0 := by
    have hle : volume ({y | g y ≠ 0} ∩ s) ≤ volume.restrict s {y | g y ≠ 0} := by
      rw [Measure.restrict_apply' hs_open.measurableSet]
    exact le_antisymm (hle.trans hnull.le) bot_le
  exact (measure_ball_pos volume x hr).ne' (measure_mono_null hsub hnull')

/-- Core mean-strain compatibility derived from any divergence-vanishing law on `s` with boundary
`B`. -/
private lemma avg_symmGrad_of_div_zero {s B U : Set (EuclideanSpace ℝ (Fin d))}
    (hsm : NullMeasurableSet s volume) (hs_bdd : Bornology.IsBounded s) (hU : IsOpen U)
    (hsub : closure s ⊆ U)
    (hGG : ∀ φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContDiffOn ℝ 1 φ U → (∀ y ∈ B, φ y = 0) → ∫ x in s, spatialDiv φ x = 0)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiffOn ℝ 1 u U)
    {εBar : Matrix (Fin d) (Fin d) ℝ} (hε : εBar.IsSymm)
    (hbdy : ∀ y ∈ B, u y = εBar.toEuclideanLin y) (hvol : 0 < volume.real s) :
    Matrix.of (fun i j ↦ (volume.real s)⁻¹ * ∫ x in s, symmGrad u x i j) = εBar := by
  let v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ u x - εBar.toEuclideanLin x
  have hv_cd : ContDiffOn ℝ 1 v U :=
    hu.sub εBar.toEuclideanLin.toContinuousLinearMap.contDiff.contDiffOn
  have hv_bdy : ∀ y ∈ B, v y = 0 := fun y hy ↦ by simp [v, hbdy y hy]
  have hK : IsCompact (closure s) := hs_bdd.isCompact_closure
  have hgrad_zero : ∀ i j : Fin d, ∫ x in s, gradMatrix v x i j = 0 := by
    intro i j
    let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ (v x i) • EuclideanSpace.single j 1
    have hφ_cd : ContDiffOn ℝ 1 φ U :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hv_cd (mapsTo_univ _ _)).smul
        contDiffOn_const
    have hpt : ∀ x ∈ s, spatialDiv φ x = gradMatrix v x i j := by
      intro x _; rw [spatialDiv_apply, gradMatrix_apply]
      have hterm : ∀ k : Fin d,
          partialDeriv k (fun y ↦ φ y k) x =
            if k = j then partialDeriv j (fun y ↦ v y i) x else 0 := by
        intro k
        by_cases hkj : k = j
        · subst hkj
          have hfun : (fun y ↦ φ y k) = fun y ↦ v y i := by
            funext y; change (v y i) * (Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) k) = v y i; simp
          simp [hfun]
        · have hfun : (fun y ↦ φ y k) = fun _ ↦ (0 : ℝ) := by
            funext y; change (v y i) * (Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) k) = 0
            simp [Pi.single_eq_of_ne hkj]
          simp [hfun, hkj]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← setIntegral_congr_fun₀ hsm hpt]
    exact hGG φ hφ_cd fun y hy ↦ by simp [φ, hv_bdy y hy]
  ext i j; rw [Matrix.of_apply]
  have hdiff_symm : ∀ x ∈ s,
      symmGrad u x i j =
        (1 / 2 : ℝ) * (gradMatrix v x i j + gradMatrix v x j i) + εBar i j := by
    intro x hx
    have hxU : x ∈ U := hsub (subset_closure hx)
    have hux : DifferentiableAt ℝ u x :=
      (hu.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
    have hlin : DifferentiableAt ℝ (fun y ↦ εBar.toEuclideanLin y) x :=
      εBar.toEuclideanLin.toContinuousLinearMap.differentiableAt
    have hcomp : ∀ r c, gradMatrix v x r c = gradMatrix u x r c - εBar r c := fun r c ↦ by
      have h1 : (fun y ↦ v y r) = fun y ↦ u y r - (εBar.toEuclideanLin y) r := rfl
      have hdu_r : DifferentiableAt ℝ (fun y ↦ u y r) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) r).differentiableAt.comp x hux
      have hdl_r : DifferentiableAt ℝ (fun y ↦ (εBar.toEuclideanLin y) r) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) r).differentiableAt.comp x hlin
      rw [gradMatrix_apply, h1, partialDeriv_sub c hdu_r hdl_r]
      have h2 := congrFun (congrFun (gradMatrix_toEuclideanLin εBar x) r) c
      rw [gradMatrix_apply] at h2; rw [h2, gradMatrix_apply]
    rw [hcomp i j, hcomp j i, symmGrad_apply, gradMatrix_apply, gradMatrix_apply, hε.apply j i]
    ring
  have hint_gv : ∀ r c, IntegrableOn (fun x ↦ gradMatrix v x r c) s volume := fun r c ↦
    ((ContDiffOn.partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.contDiffOn.comp hv_cd
      (mapsTo_univ _ _)) hU (m := 0) (by norm_num) c).continuousOn.mono
      hsub).integrableOn_compact hK |>.mono_set subset_closure
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ εBar i j) s volume :=
    integrableOn_const ((measure_mono subset_closure).trans_lt hK.measure_lt_top).ne
  have hint_half : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * (gradMatrix v x i j + gradMatrix v x j i)) s volume :=
    ((hint_gv i j).add (hint_gv j i)).const_mul _
  rw [setIntegral_congr_fun₀ hsm hdiff_symm, integral_add hint_half hint_const,
    integral_const_mul, integral_add (hint_gv i j) (hint_gv j i),
    hgrad_zero i j, hgrad_zero j i, add_zero, mul_zero, zero_add,
    setIntegral_const, smul_eq_mul, inv_mul_cancel_left₀ hvol.ne']

/-- Core clamped biharmonic uniqueness derived from any divergence-vanishing law on `s` with
boundary `B ⊆ frontier s`. -/
private lemma eq_zero_on_interior_of_biharmonic_clamped_of_div_zero
    (hd : 0 < d) {s B U : Set (EuclideanSpace ℝ (Fin d))}
    (hsm : NullMeasurableSet s volume) (hs_bdd : Bornology.IsBounded s) (hU : IsOpen U)
    (hsub : closure s ⊆ U) (hB : B ⊆ frontier s)
    (hGG : ∀ φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContDiffOn ℝ 1 φ U → (∀ y ∈ B, φ y = 0) → ∫ x in s, spatialDiv φ x = 0)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiffOn ℝ 4 w U)
    (hbih : ∀ x ∈ s, biharmonic w x = 0) (hbdy_w : ∀ y ∈ frontier s, w y = 0)
    (hbdy_grad : ∀ y ∈ B, spatialGrad w y = 0) :
    ∀ x ∈ interior s, w x = 0 := by
  have hK : IsCompact (closure s) := hs_bdd.isCompact_closure
  have hΔw_cd : ContDiffOn ℝ 2 (Δ w) U := contDiffOn_laplacian_two hw hU
  have hgrad_cd : ContDiffOn ℝ 3 (spatialGrad w) U := contDiffOn_spatialGrad hw hU (by norm_num)
  have hgradΔ_cd : ContDiffOn ℝ 1 (spatialGrad (Δ w)) U :=
    contDiffOn_spatialGrad hΔw_cd hU (by norm_num)
  let F₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ w x • spatialGrad (Δ w) x - Δ w x • spatialGrad w x
  have hF₁_cd : ContDiffOn ℝ 1 F₁ U :=
    ((hw.of_le (by norm_num)).smul hgradΔ_cd).sub
      ((hΔw_cd.of_le (by norm_num)).smul (hgrad_cd.of_le (by norm_num)))
  have hdivF₁ : ∀ x ∈ s, spatialDiv F₁ x = -((Δ w x) ^ 2) := by
    intro x hx
    have hxU : x ∈ U := hsub (subset_closure hx)
    have hw_x := hw.contDiffAt (hU.mem_nhds hxU)
    have hΔ_x := hΔw_cd.contDiffAt (hU.mem_nhds hxU)
    have hF₁_sub : spatialDiv F₁ x =
        spatialDiv (fun y ↦ w y • spatialGrad (Δ w) y) x -
          spatialDiv (fun y ↦ Δ w y • spatialGrad w y) x := by
      rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : DifferentiableAt ℝ (fun y ↦ (w y • spatialGrad (Δ w) y) i) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
          (((hw.of_le (by norm_num)).smul hgradΔ_cd).contDiffAt (hU.mem_nhds hxU)
            |>.differentiableAt one_ne_zero)
      have h2 : DifferentiableAt ℝ (fun y ↦ (Δ w y • spatialGrad w y) i) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
          (((hΔw_cd.of_le (by norm_num)).smul (hgrad_cd.of_le (by norm_num))).contDiffAt
            (hU.mem_nhds hxU) |>.differentiableAt one_ne_zero)
      exact partialDeriv_sub i h1 h2
    rw [hF₁_sub,
      spatialDiv_smul (hw_x.differentiableAt (by norm_num))
        ((hgradΔ_cd.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero),
      spatialDiv_smul (hΔ_x.differentiableAt (by norm_num))
        ((hgrad_cd.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)),
      spatialDiv_spatialGrad hΔ_x, spatialDiv_spatialGrad (hw_x.of_le (by norm_num)),
      real_inner_comm (spatialGrad (Δ w) x)]
    have hbx : Δ (Δ w) x = 0 := hbih x hx
    rw [hbx, mul_zero]; ring
  have hGG₁ : ∫ x in s, spatialDiv F₁ x = 0 :=
    hGG F₁ hF₁_cd fun y hy ↦ by simp [F₁, hbdy_w y (hB hy), hbdy_grad y hy]
  have hΔsq_zero : ∫ x in s, (Δ w x) ^ 2 = 0 := by
    rw [setIntegral_congr_fun₀ hsm hdivF₁, integral_neg] at hGG₁; linarith
  have hΔ_int_s : IntegrableOn (fun x ↦ (Δ w x) ^ 2) s volume :=
    ((hΔw_cd.continuousOn.mono hsub).pow 2).integrableOn_compact hK |>.mono_set subset_closure
  have hΔ_ae : ∀ᵐ x ∂(volume.restrict s), Δ w x = 0 :=
    ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hΔ_int_s).mp hΔsq_zero).mono fun _ hx ↦ sq_eq_zero_iff.mp hx
  let F₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ w x • spatialGrad w x
  have hF₂_cd : ContDiffOn ℝ 1 F₂ U :=
    (hw.of_le (by norm_num)).smul (hgrad_cd.of_le (by norm_num))
  have hGG₂ : ∫ x in s, spatialDiv F₂ x = 0 :=
    hGG F₂ hF₂_cd fun y hy ↦ by simp [F₂, hbdy_w y (hB hy)]
  have hdivF₂_ae :
      spatialDiv F₂ =ᵐ[volume.restrict s] fun x ↦ ‖spatialGrad w x‖ ^ 2 := by
    filter_upwards [ae_restrict_mem₀ hsm, hΔ_ae] with x hx hΔ0
    have hxU : x ∈ U := hsub (subset_closure hx)
    have hw_x := hw.contDiffAt (hU.mem_nhds hxU)
    rw [spatialDiv_smul (hw_x.differentiableAt (by norm_num))
      ((hgrad_cd.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)),
      spatialDiv_spatialGrad (hw_x.of_le (by norm_num)), hΔ0, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  have hgrad_sq_zero : ∫ x in s, ‖spatialGrad w x‖ ^ 2 = 0 := by
    rwa [integral_congr_ae hdivF₂_ae] at hGG₂
  have hgrad_int_s : IntegrableOn (fun x ↦ ‖spatialGrad w x‖ ^ 2) s volume :=
    ((hgrad_cd.continuousOn.mono hsub).norm.pow 2).integrableOn_compact hK |>.mono_set
      subset_closure
  have hgrad_sq_int_zero : ∫ x in interior s, ‖spatialGrad w x‖ ^ 2 = 0 := by
    have hle :
        ∫ x in interior s, ‖spatialGrad w x‖ ^ 2 ≤ ∫ x in s, ‖spatialGrad w x‖ ^ 2 :=
      setIntegral_mono_set hgrad_int_s (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ hx ↦ interior_subset hx)
    have hnn : 0 ≤ ∫ x in interior s, ‖spatialGrad w x‖ ^ 2 :=
      setIntegral_nonneg isOpen_interior.measurableSet fun _ _ ↦ sq_nonneg _
    linarith
  have hgrad_zero_int : ∀ x ∈ interior s, spatialGrad w x = 0 := fun x hx ↦
    norm_eq_zero.mp (sq_eq_zero_iff.mp (eq_zero_on_of_integral_eq_zero_of_nonneg isOpen_interior
      (((hgrad_cd.continuousOn.mono hsub).norm.pow 2).mono (interior_subset.trans subset_closure))
      (fun _ _ ↦ sq_nonneg _) (hgrad_int_s.mono_set interior_subset) hgrad_sq_int_zero x hx))
  have hfr_sub : frontier (interior s) ⊆ frontier s := fun _ hx ↦
    ⟨closure_mono interior_subset hx.1, by simpa only [interior_interior] using hx.2⟩
  exact eq_zero_on_of_spatialGrad_eq_zero_of_frontier_eq_zero hd isOpen_interior
    (hs_bdd.subset interior_subset)
    ((hw.continuousOn.mono hsub).mono (closure_mono interior_subset))
    ((hw.differentiableOn (by norm_num)).mono ((interior_subset.trans subset_closure).trans hsub))
    hgrad_zero_int (fun x hx ↦ hbdy_w x (hfr_sub hx))
end SharedGaussGreenCore

/-! ### De Giorgi–Gauss–Green Identities and Clamped Biharmonic Uniqueness -/

section DeGiorgiGaussGreen

variable {d : ℕ}

/-- **De Giorgi–Gauss–Green divergence formula on bounded sets of locally finite perimeter.**
For any bounded set `s ⊆ ℝ^d` with `HasLocallyFinitePerimeterOn volume ⊤ s`, open neighborhood
`U ⊇ closure s`, and `φ : ℝ^d → ℝ^d` of class `C¹` on `U`,
`∫ x in s, spatialDiv φ x = ∫ y in ∂* s, ⟪φ y, ν_s y⟫ dμHE[d - 1]`. -/
theorem integral_spatialDiv_eq_integral_inner_outerNormal
    {s U : Set (EuclideanSpace ℝ (Fin d))} (hs : HasLocallyFinitePerimeterOn volume ⊤ s)
    (hs_bdd : Bornology.IsBounded s) (hU : IsOpen U) (hsub : closure s ⊆ U)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiffOn ℝ 1 φ U) :
    ∫ x in s, spatialDiv φ x =
      ∫ y in reducedBoundary volume ⊤ s,
        ⟪φ y, outerNormal volume ⊤ s y⟫_ℝ ∂μHE[d - 1] := by
  have hK : IsCompact (closure s) := hs_bdd.isCompact_closure
  obtain ⟨χ, hχ_smooth, _, hχ_one, hχ_cpt, hχ_supp⟩ := hK.exists_contDiff_cutoff hU hsub
  let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ χ x • φ x
  have hψ_cd : ContDiff ℝ 1 ψ :=
    hφ.contDiff_smul_of_tsupport_subset hU (hχ_smooth.of_le (by simp)).contDiffOn hχ_supp
  have hGG := hs.integral_trace_fderiv_eq_integral_inner_outerNormal hψ_cd hχ_cpt.smul_right
    (subset_univ _)
  rw [finrank_euclideanSpace_fin] at hGG
  have hψ_eq : ∀ x ∈ closure s, ψ =ᶠ[𝓝 x] φ := fun x hx ↦ by
    filter_upwards [mem_interior_iff_mem_nhds.mp (hχ_one hx)] with y (hy : χ y = 1)
    simp [ψ, hy]
  have hsm : NullMeasurableSet s volume := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      hs.nullMeasurableSet_restrict
  have hlhs : ∫ x in s, spatialDiv φ x = ∫ x in s,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ ψ x : _ →ₗ[ℝ] _) := by
    refine setIntegral_congr_ae₀ hsm ?_
    filter_upwards with x hx
    have hxcl : x ∈ closure s := subset_closure hx
    have hφd : DifferentiableAt ℝ φ x :=
      (hφ.contDiffAt (hU.mem_nhds (hsub hxcl))).differentiableAt one_ne_zero
    rw [spatialDiv_eq_trace_fderiv hφd, (hψ_eq x hxcl).fderiv_eq]
  have hrhs :
      (∫ y in reducedBoundary volume ⊤ s,
          ⟪ψ y, outerNormal volume ⊤ s y⟫_ℝ ∂μHE[d - 1]) =
        ∫ y in reducedBoundary volume ⊤ s,
          ⟪φ y, outerNormal volume ⊤ s y⟫_ℝ ∂μHE[d - 1] := by
    refine setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun y hy ↦ ?_
    rw [(hψ_eq y (reducedBoundary_subset_frontier hy).1).self_of_nhds]
  rw [hlhs, hGG, hrhs]

/-- If `φ` is `C¹` on an open neighborhood of `closure s` and vanishes on
`reducedBoundary volume ⊤ s`, then `∫ x in s, spatialDiv φ x = 0`. -/
theorem integral_spatialDiv_eq_zero_of_eq_zero_reducedBoundary
    {s U : Set (EuclideanSpace ℝ (Fin d))} (hs : HasLocallyFinitePerimeterOn volume ⊤ s)
    (hs_bdd : Bornology.IsBounded s) (hU : IsOpen U) (hsub : closure s ⊆ U)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiffOn ℝ 1 φ U)
    (hbdy : ∀ y ∈ reducedBoundary volume ⊤ s, φ y = 0) :
    ∫ x in s, spatialDiv φ x = 0 := by
  rw [integral_spatialDiv_eq_integral_inner_outerNormal hs hs_bdd hU hsub hφ]
  exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by rw [hbdy y hy, inner_zero_left]

/-- **Green's first identity** on a bounded set `s` of locally finite perimeter. -/
theorem green_first_identity
    {s U : Set (EuclideanSpace ℝ (Fin d))} (hs : HasLocallyFinitePerimeterOn volume ⊤ s)
    (hs_bdd : Bornology.IsBounded s) (hU : IsOpen U) (hsub : closure s ⊆ U)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 1 u U)
    (hv : ContDiffOn ℝ 2 v U) :
    (∫ x in s, ⟪spatialGrad u x, spatialGrad v x⟫_ℝ) + (∫ x in s, u x * Δ v x) =
      ∫ y in reducedBoundary volume ⊤ s,
        u y * ⟪spatialGrad v y, outerNormal volume ⊤ s y⟫_ℝ ∂μHE[d - 1] := by
  have hgradu_cd : ContDiffOn ℝ 0 (spatialGrad u) U := contDiffOn_spatialGrad hu hU le_rfl
  have hgradv_cd : ContDiffOn ℝ 1 (spatialGrad v) U := contDiffOn_spatialGrad hv hU (by norm_num)
  have hφ_cd : ContDiffOn ℝ 1 (fun y ↦ u y • spatialGrad v y) U := hu.smul hgradv_cd
  have hGG := integral_spatialDiv_eq_integral_inner_outerNormal hs hs_bdd hU hsub hφ_cd
  have hK : IsCompact (closure s) := hs_bdd.isCompact_closure
  have hsm : NullMeasurableSet s volume := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      hs.nullMeasurableSet_restrict
  have hint1 : IntegrableOn (fun x ↦ ⟪spatialGrad u x, spatialGrad v x⟫_ℝ) s volume :=
    ((hgradu_cd.continuousOn.mono hsub).inner
      (hgradv_cd.continuousOn.mono hsub)).integrableOn_compact hK |>.mono_set subset_closure
  have hint2 : IntegrableOn (fun x ↦ u x * Δ v x) s volume :=
    ((hu.continuousOn.mono hsub).mul
      ((hv.continuousOn_laplacian hU).mono hsub)).integrableOn_compact hK
      |>.mono_set subset_closure
  have hpt : ∫ x in s, spatialDiv (fun y ↦ u y • spatialGrad v y) x =
      ∫ x in s, (⟪spatialGrad u x, spatialGrad v x⟫_ℝ + u x * Δ v x) := by
    refine setIntegral_congr_ae₀ hsm ?_
    filter_upwards with x hx
    have hxU : x ∈ U := hsub (subset_closure hx)
    rw [spatialDiv_smul ((hu.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)
      ((hgradv_cd.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero),
      spatialDiv_spatialGrad (hv.contDiffAt (hU.mem_nhds hxU))]
  rw [← integral_add hint1 hint2, ← hpt, hGG]
  exact setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun y _ ↦
    real_inner_smul_left _ _ _

/-- **Green's second identity** on a bounded set `s` of locally finite perimeter. -/
theorem green_second_identity
    {s U : Set (EuclideanSpace ℝ (Fin d))} (hs : HasLocallyFinitePerimeterOn volume ⊤ s)
    (hs_bdd : Bornology.IsBounded s) (hU : IsOpen U) (hsub : closure s ⊆ U)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (hv : ContDiffOn ℝ 2 v U) :
    (∫ x in s, u x * Δ v x) - (∫ x in s, v x * Δ u x) =
      (∫ y in reducedBoundary volume ⊤ s,
          u y * ⟪spatialGrad v y, outerNormal volume ⊤ s y⟫_ℝ ∂μHE[d - 1]) -
        (∫ y in reducedBoundary volume ⊤ s,
          v y * ⟪spatialGrad u y, outerNormal volume ⊤ s y⟫_ℝ ∂μHE[d - 1]) := by
  have h1 := green_first_identity hs hs_bdd hU hsub (hu.of_le (by norm_num)) hv
  have h2 := green_first_identity hs hs_bdd hU hsub (hv.of_le (by norm_num)) hu
  have hsm : NullMeasurableSet s volume := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      hs.nullMeasurableSet_restrict
  have hsymm : (∫ x in s, ⟪spatialGrad u x, spatialGrad v x⟫_ℝ) =
      ∫ x in s, ⟪spatialGrad v x, spatialGrad u x⟫_ℝ :=
    setIntegral_congr_fun₀ hsm fun _ _ ↦ real_inner_comm _ _
  linarith

/-- **Mean-strain compatibility** on a bounded set `s` of locally finite perimeter: if a `C¹`
displacement field `u` matches `x ↦ εBar.toEuclideanLin x` on `reducedBoundary volume ⊤ s` with
`εBar.IsSymm` and `0 < volume.real s`, then the volume average of `symmGrad u` equals `εBar`. -/
theorem avg_symmGrad_eq_of_linearBC
    {s U : Set (EuclideanSpace ℝ (Fin d))} (hs : HasLocallyFinitePerimeterOn volume ⊤ s)
    (hs_bdd : Bornology.IsBounded s) (hU : IsOpen U) (hsub : closure s ⊆ U)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiffOn ℝ 1 u U)
    {εBar : Matrix (Fin d) (Fin d) ℝ} (hε : εBar.IsSymm)
    (hbdy : ∀ y ∈ reducedBoundary volume ⊤ s, u y = εBar.toEuclideanLin y)
    (hvol : 0 < volume.real s) :
    Matrix.of (fun i j ↦ (volume.real s)⁻¹ * ∫ x in s, symmGrad u x i j) = εBar :=
  avg_symmGrad_of_div_zero
    (by simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      hs.nullMeasurableSet_restrict)
    hs_bdd hU hsub
    (fun _ hφ hb ↦
      integral_spatialDiv_eq_zero_of_eq_zero_reducedBoundary hs hs_bdd hU hsub hφ hb)
    hu hε hbdy hvol

/-- **Clamped biharmonic uniqueness on general bounded open sets of locally finite perimeter.**
Let `s ⊆ ℝ^d` (`0 < d`) be a bounded open set of locally finite perimeter, `U ⊇ closure s`
open, and `w : ℝ^d → ℝ` of class `C⁴` on `U`. If `IsBiharmonicOn w s`, `w = 0` on
`frontier s`, and `spatialGrad w = 0` on `reducedBoundary volume ⊤ s`, then `w = 0` on `s`. -/
theorem eq_zero_of_isBiharmonicOn_clamped
    (hd : 0 < d) {s U : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_open : IsOpen s)
    (hs_bdd : Bornology.IsBounded s) (hU : IsOpen U) (hsub : closure s ⊆ U)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiffOn ℝ 4 w U)
    (hbih : IsBiharmonicOn w s) (hbdy_w : ∀ y ∈ frontier s, w y = 0)
    (hbdy_grad : ∀ y ∈ reducedBoundary volume ⊤ s, spatialGrad w y = 0) :
    ∀ x ∈ s, w x = 0 := by
  have h := eq_zero_on_interior_of_biharmonic_clamped_of_div_zero hd
    hs_open.measurableSet.nullMeasurableSet hs_bdd hU hsub reducedBoundary_subset_frontier
    (fun _ hφ hb ↦
      integral_spatialDiv_eq_zero_of_eq_zero_reducedBoundary hs hs_bdd hU hsub hφ hb)
    hw hbih hbdy_w hbdy_grad
  simpa only [hs_open.interior_eq] using h

end DeGiorgiGaussGreen

/-! ### Rectangular-Box Gauss–Green, Mean-Strain Compatibility, and Biharmonic Uniqueness -/

section BoxGaussGreen

variable {d : ℕ}

/-- Closed axis-aligned rectangular box `{x | ∀ i, a i ≤ x i ∧ x i ≤ b i}` in
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def euclideanBox (a b : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, a i ≤ x i ∧ x i ≤ b i}

theorem euclideanBox_def (a b : EuclideanSpace ℝ (Fin d)) :
    euclideanBox a b = {x | ∀ i, a i ≤ x i ∧ x i ≤ b i} := rfl

@[grind =]
theorem mem_euclideanBox_iff {a b x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanBox a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := Iff.rfl

private lemma euclideanBox_eq_preimage_Icc (a b : EuclideanSpace ℝ (Fin d)) :
    euclideanBox a b =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
        Set.Icc (EuclideanSpace.equiv (Fin d) ℝ a) (EuclideanSpace.equiv (Fin d) ℝ b) := by
  ext x; simp only [mem_euclideanBox_iff, mem_preimage, mem_Icc, Pi.le_def, forall_and]; rfl

theorem isClosed_euclideanBox (a b : EuclideanSpace ℝ (Fin d)) : IsClosed (euclideanBox a b) := by
  rw [euclideanBox_eq_preimage_Icc]
  exact isClosed_Icc.preimage (EuclideanSpace.equiv (Fin d) ℝ).continuous

theorem isCompact_euclideanBox (a b : EuclideanSpace ℝ (Fin d)) :
    IsCompact (euclideanBox a b) := by
  rw [euclideanBox_eq_preimage_Icc]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr isCompact_Icc

theorem interior_euclideanBox (a b : EuclideanSpace ℝ (Fin d)) :
    interior (euclideanBox a b) = {x | ∀ i, a i < x i ∧ x i < b i} := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have h1 : interior (euclideanBox a b) = e ⁻¹' interior (Set.Icc (e a) (e b)) := by
    rw [euclideanBox_eq_preimage_Icc]; exact (e.preimage_interior _).symm
  rw [h1, ← Set.pi_univ_Icc, interior_pi_set Set.finite_univ]
  ext x
  simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, interior_Icc, mem_Ioo,
    Set.mem_ofPred_eq]
  rfl

theorem closure_interior_euclideanBox {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i < b i) :
    closure (interior (euclideanBox a b)) = euclideanBox a b := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have h1 : interior (euclideanBox a b) =
      e ⁻¹' (Set.univ.pi fun i ↦ Set.Ioo (e a i) (e b i)) := by
    rw [interior_euclideanBox]
    ext x
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_Ioo, Set.mem_ofPred_eq]
    rfl
  rw [h1, ← e.preimage_closure, closure_pi_set, euclideanBox_eq_preimage_Icc, ← Set.pi_univ_Icc]
  congr 1
  ext y
  simp only [Set.mem_pi, mem_univ, forall_true_left]
  refine forall_congr' fun i ↦ ?_
  have hlt : e a i < e b i := hab i
  rw [closure_Ioo hlt.ne]
  rfl

theorem volume_real_euclideanBox_pos {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i < b i) :
    0 < volume.real (euclideanBox a b) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have heq : volume (euclideanBox a b) = volume (Set.Icc (e a) (e b)) := by
    rw [euclideanBox_eq_preimage_Icc]
    exact (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      isClosed_Icc.measurableSet.nullMeasurableSet
  rw [measureReal_def, heq, Real.volume_Icc_pi]
  refine ENNReal.toReal_pos ?_ (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top)
  rw [Finset.prod_ne_zero_iff]
  exact fun i _ ↦ (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab i))).ne'

private lemma mem_frontier_euclideanBox_of_insertNth {n : ℕ}
    {a b : EuclideanSpace ℝ (Fin (n + 1))} (i : Fin (n + 1))
    {c : ℝ} (hc_mem : a i ≤ c ∧ c ≤ b i) (hc_end : c = a i ∨ c = b i) {y : Fin n → ℝ}
    (hy : y ∈ Set.Icc (EuclideanSpace.equiv (Fin (n + 1)) ℝ a ∘ i.succAbove)
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ b ∘ i.succAbove)) :
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth (α := fun _ ↦ ℝ) c y) ∈
      frontier (euclideanBox a b) := by
  let x := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth (α := fun _ ↦ ℝ) c y)
  have hmem : x ∈ euclideanBox a b := by
    rw [mem_euclideanBox_iff]
    intro j
    by_cases hji : j = i
    · subst hji
      have hval : x j = c := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j c y
      rw [hval]; exact hc_mem
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      have hval : x (i.succAbove k) = y k :=
        Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) i c y k
      rw [hval]; exact ⟨hy.1 k, hy.2 k⟩
  have hnot_int : x ∉ interior (euclideanBox a b) := by
    rw [interior_euclideanBox, Set.mem_ofPred_eq, not_forall]
    refine ⟨i, ?_⟩
    have hval : x i = c := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i c y
    rw [hval]
    rcases hc_end with rfl | rfl
    · exact fun h ↦ lt_irrefl _ h.1
    · exact fun h ↦ lt_irrefl _ h.2
  exact ⟨subset_closure hmem, hnot_int⟩

/-- **Box Gauss–Green theorem** on `euclideanBox a b`: if `u` is continuous on `euclideanBox a b`,
differentiable on its interior, `spatialDiv u` is integrable on `euclideanBox a b`, and `u`
vanishes on `frontier (euclideanBox a b)`, then `∫ x in euclideanBox a b, spatialDiv u x = 0`. -/
theorem integral_spatialDiv_euclideanBox_eq_zero_of_eq_zero_frontier
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_cont : ContinuousOn u (euclideanBox a b))
    (hu_diff : DifferentiableOn ℝ u (interior (euclideanBox a b)))
    (hdiv_int : IntegrableOn (spatialDiv u) (euclideanBox a b) volume)
    (hbdy : ∀ x ∈ frontier (euclideanBox a b), u x = 0) :
    ∫ x in euclideanBox a b, spatialDiv u x = 0 := by
  cases d with
  | zero => simp [spatialDiv_apply]
  | succ n =>
    let eL : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      EuclideanSpace.equiv (Fin (n + 1)) ℝ
    have he_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin (n + 1))
    have he_emb : MeasurableEmbedding eL := eL.toHomeomorph.measurableEmbedding
    have hbox_eq : eL ⁻¹' Set.Icc (eL a) (eL b) = euclideanBox a b :=
      (euclideanBox_eq_preimage_Icc a b).symm
    have hbox_eq' : Set.Icc (eL a) (eL b) = eL.symm ⁻¹' euclideanBox a b := by
      rw [← hbox_eq, eL.symm_preimage_preimage]
    let f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i y ↦ u (eL.symm y) i
    let f' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
      fun i y ↦ fderiv ℝ (fun z ↦ u z i) (eL.symm y) ∘L eL.symm.toContinuousLinearMap
    have hvol_eq : ∫ x in euclideanBox a b, spatialDiv u x =
        ∫ y in Set.Icc (eL a) (eL b), ∑ i : Fin (n + 1), f' i y (Pi.single i 1) := by
      rw [← he_vol.setIntegral_preimage_emb he_emb, hbox_eq]
      refine setIntegral_congr_fun (isClosed_euclideanBox a b).measurableSet fun x _ ↦ ?_
      rw [spatialDiv_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [f', ContinuousLinearMap.comp_apply, eL.symm_apply_apply, partialDeriv_apply]; rfl
    rw [hvol_eq]
    have hdiv_eq : ∫ y in Set.Icc (eL a) (eL b), ∑ i : Fin (n + 1), f' i y (Pi.single i 1) =
        ∑ i : Fin (n + 1),
          ((∫ y in Set.Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove),
              f i (i.insertNth (eL b i) y)) -
            ∫ y in Set.Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove),
              f i (i.insertNth (eL a i) y)) := by
      refine integral_divergence_of_hasFDerivAt_off_countable' (eL a) (eL b) hab f f' ∅
        countable_empty ?_ ?_ ?_
      · exact fun i ↦
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hu_cont).comp
            eL.symm.continuousOn hbox_eq'.subset
      · intro y hy i
        have hy_int : eL.symm y ∈ interior (euclideanBox a b) := by
          rw [interior_euclideanBox]; intro j; simpa [eL] using hy.1 j (mem_univ j)
        have hdu : DifferentiableAt ℝ u (eL.symm y) :=
          (hu_diff (eL.symm y) hy_int).differentiableAt (isOpen_interior.mem_nhds hy_int)
        have hdi : DifferentiableAt ℝ (fun z ↦ u z i) (eL.symm y) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (eL.symm y) hdu
        exact hdi.hasFDerivAt.comp y eL.symm.hasFDerivAt
      · rw [← he_vol.integrableOn_comp_preimage he_emb, hbox_eq]
        refine hdiv_int.congr_fun (fun x _ ↦ ?_) (isClosed_euclideanBox a b).measurableSet
        rw [spatialDiv_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [f', ContinuousLinearMap.comp_apply, eL.symm_apply_apply, partialDeriv_apply]; rfl
    rw [hdiv_eq]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hfront : ∀ y ∈ Set.Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove),
        f i (i.insertNth (eL b i) y) = 0 := fun y hy ↦ by
      have hu0 : u (eL.symm (i.insertNth (eL b i) y)) = 0 :=
        hbdy _ (mem_frontier_euclideanBox_of_insertNth i ⟨hab i, le_rfl⟩ (Or.inr rfl) hy)
      simp [f, hu0]
    have hback : ∀ y ∈ Set.Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove),
        f i (i.insertNth (eL a i) y) = 0 := fun y hy ↦ by
      have hu0 : u (eL.symm (i.insertNth (eL a i) y)) = 0 :=
        hbdy _ (mem_frontier_euclideanBox_of_insertNth i ⟨le_rfl, hab i⟩ (Or.inl rfl) hy)
      simp [f, hu0]
    rw [setIntegral_eq_zero_of_forall_eq_zero hfront,
      setIntegral_eq_zero_of_forall_eq_zero hback, sub_self]

private lemma integral_spatialDiv_euclideanBox_of_contDiffOn
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i ≤ b i)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : euclideanBox a b ⊆ U)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiffOn ℝ 1 φ U)
    (hbdy : ∀ x ∈ frontier (euclideanBox a b), φ x = 0) :
    ∫ x in euclideanBox a b, spatialDiv φ x = 0 := by
  have hdiv_cd : ContDiffOn ℝ 0 (spatialDiv φ) U := by
    have hEq : spatialDiv φ = fun x ↦ ∑ i : Fin d, partialDeriv i (fun y ↦ φ y i) x := rfl
    rw [hEq]
    exact ContDiffOn.sum fun i _ ↦
      ContDiffOn.partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hφ
        (mapsTo_univ _ _)) hU (m := 0) (by norm_num) i
  exact integral_spatialDiv_euclideanBox_eq_zero_of_eq_zero_frontier hab
    (hφ.continuousOn.mono hsub)
    ((hφ.differentiableOn one_ne_zero).mono (interior_subset.trans hsub))
    ((hdiv_cd.continuousOn.mono hsub).integrableOn_compact (isCompact_euclideanBox a b)) hbdy

/-- **Mean-strain compatibility on a rectangular box**: if `u` is `C¹` on an open neighborhood `U`
of `euclideanBox a b` (`a i < b i`) and `u x = εBar.toEuclideanLin x` on
`frontier (euclideanBox a b)` with `εBar.IsSymm`, then the box average of `symmGrad u` equals
`εBar`. -/
theorem avg_symmGrad_euclideanBox_of_linearBC
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i < b i)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : euclideanBox a b ⊆ U)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiffOn ℝ 1 u U)
    {εBar : Matrix (Fin d) (Fin d) ℝ} (hε : εBar.IsSymm)
    (hbdy : ∀ x ∈ frontier (euclideanBox a b), u x = εBar.toEuclideanLin x) :
    Matrix.of (fun i j ↦ (volume.real (euclideanBox a b))⁻¹ *
      ∫ x in euclideanBox a b, symmGrad u x i j) = εBar :=
  avg_symmGrad_of_div_zero (isClosed_euclideanBox a b).measurableSet.nullMeasurableSet
    (isCompact_euclideanBox a b).isBounded hU
    (by rwa [(isClosed_euclideanBox a b).closure_eq])
    (fun _ hφ hb ↦
      integral_spatialDiv_euclideanBox_of_contDiffOn (fun i ↦ (hab i).le) hU hsub hφ hb)
    hu hε hbdy (volume_real_euclideanBox_pos hab)

/-- **Clamped biharmonic uniqueness on a rectangular box**: if `0 < d`, `a i < b i` for all `i`,
`w` is `C⁴` on an open neighborhood `U` of `euclideanBox a b`,
`IsBiharmonicOn w (interior (euclideanBox a b))`, and `w = 0` and `spatialGrad w = 0` on
`frontier (euclideanBox a b)`, then `w = 0` on `euclideanBox a b`. -/
theorem eq_zero_on_euclideanBox_of_isBiharmonicOn_clamped
    (hd : 0 < d) {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i < b i)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : euclideanBox a b ⊆ U)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiffOn ℝ 4 w U)
    (hbih : IsBiharmonicOn w (interior (euclideanBox a b)))
    (hbdy_w : ∀ x ∈ frontier (euclideanBox a b), w x = 0)
    (hbdy_grad : ∀ x ∈ frontier (euclideanBox a b), spatialGrad w x = 0) :
    ∀ x ∈ euclideanBox a b, w x = 0 := by
  have hbih_cont : ContinuousOn (biharmonic w) (euclideanBox a b) :=
    ((contDiffOn_laplacian_two hw hU).continuousOn_laplacian hU).mono hsub
  have hbih_box : ∀ x ∈ euclideanBox a b, biharmonic w x = 0 := by
    intro x hx
    rw [← closure_interior_euclideanBox hab] at hx
    have hcl : IsClosed (euclideanBox a b ∩ biharmonic w ⁻¹' {0}) :=
      hbih_cont.preimage_isClosed_of_isClosed (isClosed_euclideanBox a b)
        (isClosed_singleton (x := (0 : ℝ)))
    have hsub_int : interior (euclideanBox a b) ⊆ euclideanBox a b ∩ biharmonic w ⁻¹' {0} :=
      fun y hy ↦ ⟨interior_subset hy, hbih y hy⟩
    exact (closure_minimal hsub_int hcl hx).2
  have hw_int : ∀ x ∈ interior (euclideanBox a b), w x = 0 :=
    eq_zero_on_interior_of_biharmonic_clamped_of_div_zero hd
      (isClosed_euclideanBox a b).measurableSet.nullMeasurableSet
      (isCompact_euclideanBox a b).isBounded hU
      (by rwa [(isClosed_euclideanBox a b).closure_eq]) subset_rfl
      (fun _ hφ hb ↦
        integral_spatialDiv_euclideanBox_of_contDiffOn (fun i ↦ (hab i).le) hU hsub hφ hb)
      hw hbih_box hbdy_w hbdy_grad
  intro x hx
  by_cases hxint : x ∈ interior (euclideanBox a b)
  · exact hw_int x hxint
  · exact hbdy_w x ⟨subset_closure hx, hxint⟩

end BoxGaussGreen

/-! ### Nontrivial Biharmonic and Non-Biharmonic Witnesses -/
section Witnesses

/-- The squared Euclidean norm `x ↦ ‖x‖ ^ 2` is biharmonic everywhere on
`EuclideanSpace ℝ (Fin d)` (with constant Laplacian `2 * d`). -/
theorem isBiharmonicOn_norm_sq (d : ℕ) :
    IsBiharmonicOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) Set.univ := by
  intro x _
  have hΔ : Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) = fun _ ↦ 2 * (d : ℝ) := by
    funext y
    simpa only [finrank_euclideanSpace_fin] using TauCeti.laplacian_norm_sq y
  rw [biharmonic_apply, hΔ]
  exact congrFun (laplacian_const (c := 2 * (d : ℝ))) x

private lemma partialDeriv_coord_pow (n : ℕ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv i (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ n) x =
      if i = 0 then (n : ℝ) * (x 0) ^ (n - 1) else 0 := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ n)
      (((n : ℝ) * (x 0) ^ (n - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    simpa only [nsmul_eq_mul] using hproj.pow n
  rw [partialDeriv_apply, hpow.fderiv, smul_apply, smul_eq_mul]
  change (n : ℝ) * (x 0) ^ (n - 1) * (Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) (0 : Fin 2)) = _
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]

private lemma laplacian_coord_pow (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ n) x =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (x 0) ^ (n - 2) := by
  have hf_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ n) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow n
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hf_cd.contDiffAt, Fin.sum_univ_two]
  have h0 : partialDeriv 0 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ n) =
      fun y ↦ (n : ℝ) • (y 0) ^ (n - 1) := by
    funext y; simpa only [smul_eq_mul, ite_true] using partialDeriv_coord_pow n 0 y
  have h1 : partialDeriv 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ n) = 0 := by
    funext y
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simpa only [Pi.zero_apply, h10, ite_false] using partialDeriv_coord_pow n 1 y
  have hdiff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ (n - 1)) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt).pow (n - 1)
  rw [h0, h1, partialDeriv_zero, add_zero, partialDeriv_const_smul 0 (n : ℝ) hdiff,
    partialDeriv_coord_pow (n - 1) 0 x]
  simp only [ite_true, smul_eq_mul, Nat.sub_sub]
  ring

/-- On `EuclideanSpace ℝ (Fin 2)`, the cubic polynomial `x ↦ (x 0) ^ 3` is biharmonic everywhere
yet not harmonic (`Δ ((· 0) ^ 3) ≠ 0` at `EuclideanSpace.single 0 1`). -/
theorem isBiharmonicOn_coord_cube :
    IsBiharmonicOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 3) Set.univ ∧
      Δ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 3) (EuclideanSpace.single 0 1) ≠ 0 := by
  have hΔ : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 3) =
      fun y ↦ (6 : ℝ) • (y 0) ^ 1 := by
    funext y; rw [laplacian_coord_pow 3 y]; norm_num [smul_eq_mul]
  constructor
  · intro x _
    have hcd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 1) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 1).contDiffAt
    rw [biharmonic_apply, hΔ, laplacian_const_smul_at 6 hcd, laplacian_coord_pow 1 x]; norm_num
  · rw [hΔ]
    change (6 : ℝ) * (Pi.single (M := fun _ ↦ ℝ) (0 : Fin 2) (1 : ℝ) 0) ^ 1 ≠ 0; simp

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: the quartic `x ↦ (x 0) ^ 4` has constant
biharmonic value `24 ≠ 0`, so it is not biharmonic on `Set.univ`. -/
theorem not_isBiharmonicOn_coord_fourth :
    (∀ x : EuclideanSpace ℝ (Fin 2),
        biharmonic (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 4) x = 24) ∧
      ¬ IsBiharmonicOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 4) Set.univ := by
  have hΔ : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 4) =
      fun y ↦ (12 : ℝ) • (y 0) ^ 2 := by
    funext y; rw [laplacian_coord_pow 4 y]; norm_num [smul_eq_mul]
  have h24 : ∀ x : EuclideanSpace ℝ (Fin 2),
      biharmonic (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 4) x = 24 := fun x ↦ by
    have hcd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).contDiffAt
    rw [biharmonic_apply, hΔ, laplacian_const_smul_at 12 hcd, laplacian_coord_pow 2 x]; norm_num
  refine ⟨h24, fun h ↦ ?_⟩
  have h0 := h 0 (mem_univ 0); rw [h24 0] at h0; norm_num at h0

end Witnesses

end PaperLib.Analysis.PDE
