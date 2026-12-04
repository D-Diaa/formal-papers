module

public import PaperLib.Probability.StochasticDifferentialEquation.TimeDependentLipschitz
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import TauCeti.Analysis.ODE.Gronwall

/-!
# First Variation Processes of Time-Dependent Itô SDEs

Coordinate-free spatial Jacobians, spatial Hessians, tensor contractions, and strong $L^2$
solution theory for the first variation equation along a time-dependent multivariate Itô
stochastic differential equation driven by continuous filtered pre-Brownian motions
$W = (W^{(1)}, \dots, W^{(d)})$ on $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, P)$.

## Main declarations

- Spatial derivatives & tensor algebra: `spatialJacobian`, `spatialColJacobian`,
  `SpatialHessianTensor`, `spatialHessian`, `spatialColHessian`, `hessianBilinearApply`,
  `jacobianTensorLeftMul`, `tensorContractVec` (with `_def`, `_apply`, linearity/zero, and
  contraction identities).
- Frobenius & Carathéodory bounds: `norm_mulVec_le_frobenius`,
  `norm_spatialJacobian_le_of_norm_fderiv_le`, `norm_spatialJacobian_le_of_lipschitz`,
  `norm_spatialColJacobian_le_of_norm_fderiv_le`,
  `norm_spatialColJacobian_le_of_isBoundedSpatialC2On`, `aestronglyMeasurable_spatialJacobian`,
  `aestronglyMeasurable_spatialColJacobian`.
- First variation SDE & $L^2$ stability: `IsFirstVariationSDESolution` (`_def`, `_iff`, `.col`,
  `.ae_continuous`, `.isStronglyPredictable`, `.memLp_entry`, `.memLp`, `.memLp_init`,
  `.zero_ae_eq`, `.ae_eq_on_Icc_of_ae_eq_init`, `.perturbation_integral_norm_sq_le_on`,
  `.perturbation_integral_sq_sSup_norm_le_on`) and
  `IsVectorMultiItoProcess.ae_eq_zero_of_linear_bound_on`.
- Witnesses: `exists_nontrivial_hessianBilinearApply_fin_two`,
  `exists_firstVariationSDESolution_nonuniqueness_fin_one`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Coordinate-Free Spatial Jacobians, Hessians, and Tensor Contractions -/

section SpatialDerivatives

/-- Coordinate-free spatial Jacobian matrix of `f` at `x`, with `(i, j)` entry
`(fderiv ℝ f x (EuclideanSpace.single j 1)).ofLp i`. -/
@[expose] def spatialJacobian {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ f x (EuclideanSpace.single j 1)).ofLp i

/-- Definitional unfolding of `ProbabilityTheory.spatialJacobian`. -/
theorem spatialJacobian_def {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) :
    spatialJacobian f x =
      Matrix.of fun i j ↦ (fderiv ℝ f x (EuclideanSpace.single j 1)).ofLp i := rfl

/-- Entry `(i, j)` of `ProbabilityTheory.spatialJacobian`. -/
@[simp, grind =] theorem spatialJacobian_apply {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    spatialJacobian f x i j = (fderiv ℝ f x (EuclideanSpace.single j 1)).ofLp i := by
  rw [spatialJacobian_def, Matrix.of_apply]

/-- The spatial Jacobian of a linear map `y ↦ WithLp.toLp 2 (A *ᵥ y.ofLp)` equals `A`. -/
theorem spatialJacobian_linear {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    spatialJacobian (fun y ↦ WithLp.toLp 2 (A *ᵥ y.ofLp)) x = A := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hL : ⇑L = fun y ↦ WithLp.toLp 2 (A *ᵥ y.ofLp) := by
    ext y i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i) (Matrix.toLpLin_apply 2 2 A y)
  ext i j; rw [spatialJacobian_apply, ← hL, L.fderiv]
  change (WithLp.toLp 2 (A *ᵥ (PiLp.single 2 j (1 : ℝ)).ofLp)).ofLp i = A i j
  rw [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]; simp [PiLp.single_apply]

/-- The spatial Jacobian of a constant map vanishes identically. -/
@[simp] theorem spatialJacobian_const {m : ℕ} (c : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) : spatialJacobian (fun _ ↦ c) x = 0 := by ext i j; simp

/-- Spatial Jacobian of the `l`-th dispersion column `y ↦ matrixColVec (σ y) l` at `x`. -/
@[expose] def spatialColJacobian {m d : ℕ}
    (σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (l : Fin d) : Matrix (Fin m) (Fin m) ℝ :=
  spatialJacobian (fun y ↦ matrixColVec (σ y) l) x

/-- Definitional unfolding of `ProbabilityTheory.spatialColJacobian`. -/
theorem spatialColJacobian_def {m d : ℕ}
    (σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (l : Fin d) :
    spatialColJacobian σ x l = spatialJacobian (fun y ↦ matrixColVec (σ y) l) x := rfl

/-- Entry `(i, j)` of `ProbabilityTheory.spatialColJacobian`. -/
@[simp, grind =] theorem spatialColJacobian_apply {m d : ℕ}
    (σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (l : Fin d) (i j : Fin m) :
    spatialColJacobian σ x l i j =
      (fderiv ℝ (fun y ↦ matrixColVec (σ y) l) x (EuclideanSpace.single j 1)).ofLp i := by
  rw [spatialColJacobian_def, spatialJacobian_apply]

/-- The spatial column Jacobian of a constant matrix-valued map vanishes identically. -/
@[simp] theorem spatialColJacobian_const {m d : ℕ} (C : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (l : Fin d) :
    spatialColJacobian (fun _ ↦ C) x l = 0 := by ext i j; simp

/-- Third-order tensor type `Fin m → Matrix (Fin m) (Fin m) ℝ` representing the spatial Hessian
of an `ℝ^m`-valued map or the second variation process. -/
abbrev SpatialHessianTensor (m : ℕ) : Type := Fin m → Matrix (Fin m) (Fin m) ℝ

/-- Coordinate-free spatial Hessian tensor of `f` at `x`, with `(i, j, k)` entry
`fderiv ℝ (fun y ↦ spatialJacobian f y i j) x (EuclideanSpace.single k 1)`. -/
@[expose] def spatialHessian {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) : SpatialHessianTensor m :=
  fun i ↦ Matrix.of fun j k ↦
    fderiv ℝ (fun y ↦ spatialJacobian f y i j) x (EuclideanSpace.single k 1)

/-- Definitional unfolding of `ProbabilityTheory.spatialHessian`. -/
theorem spatialHessian_def {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) :
    spatialHessian f x = fun i ↦ Matrix.of fun j k ↦
      fderiv ℝ (fun y ↦ spatialJacobian f y i j) x (EuclideanSpace.single k 1) := rfl

/-- Entry `(i, j, k)` of `ProbabilityTheory.spatialHessian`. -/
@[simp, grind =] theorem spatialHessian_apply {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) (i j k : Fin m) :
    spatialHessian f x i j k =
      fderiv ℝ (fun y ↦ (fderiv ℝ f y (EuclideanSpace.single j 1)).ofLp i) x
        (EuclideanSpace.single k 1) := by
  rw [spatialHessian_def]; simp only [Matrix.of_apply, spatialJacobian_apply]

/-- The spatial Hessian of a linear map `y ↦ WithLp.toLp 2 (A *ᵥ y.ofLp)` vanishes
identically. -/
theorem spatialHessian_linear {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    spatialHessian (fun y ↦ WithLp.toLp 2 (A *ᵥ y.ofLp)) x = 0 := by
  ext i j k; rw [spatialHessian_apply]
  have hc : (fun y ↦ (fderiv ℝ (fun z ↦ WithLp.toLp 2 (A *ᵥ z.ofLp)) y
      (EuclideanSpace.single j 1)).ofLp i) = fun _ ↦ A i j :=
    funext fun y ↦ congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i j)
      (spatialJacobian_linear A y)
  simp [hc]

/-- The spatial Hessian of a constant map vanishes identically. -/
@[simp] theorem spatialHessian_const {m : ℕ} (c : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) : spatialHessian (fun _ ↦ c) x = 0 := by ext i j k; simp

/-- Spatial Hessian tensor of the `l`-th dispersion column `y ↦ matrixColVec (σ y) l` at `x`. -/
@[expose] def spatialColHessian {m d : ℕ}
    (σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (l : Fin d) : SpatialHessianTensor m :=
  spatialHessian (fun y ↦ matrixColVec (σ y) l) x

/-- Definitional unfolding of `ProbabilityTheory.spatialColHessian`. -/
theorem spatialColHessian_def {m d : ℕ}
    (σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (l : Fin d) :
    spatialColHessian σ x l = spatialHessian (fun y ↦ matrixColVec (σ y) l) x := rfl

/-- Entry `(i, j, k)` of `ProbabilityTheory.spatialColHessian`. -/
@[simp, grind =] theorem spatialColHessian_apply {m d : ℕ}
    (σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (l : Fin d) (i j k : Fin m) :
    spatialColHessian σ x l i j k =
      fderiv ℝ (fun y ↦ (fderiv ℝ (fun z ↦ matrixColVec (σ z) l) y
        (EuclideanSpace.single j 1)).ofLp i) x (EuclideanSpace.single k 1) := by
  rw [spatialColHessian_def, spatialHessian_apply]

/-- The spatial column Hessian of a constant matrix-valued map vanishes identically. -/
@[simp] theorem spatialColHessian_const {m d : ℕ} (C : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (l : Fin d) :
    spatialColHessian (fun _ ↦ C) x l = 0 := by ext i j k; simp

/-- Bilinear evaluation of `H` on matrix directions `(Y₁, Y₂)`: `i ↦ Y₁ᵀ * H i * Y₂`. -/
@[expose] def hessianBilinearApply {m : ℕ} (H : SpatialHessianTensor m)
    (Y₁ Y₂ : Matrix (Fin m) (Fin m) ℝ) : SpatialHessianTensor m := fun i ↦ Y₁ᵀ * H i * Y₂

/-- Definitional unfolding of `ProbabilityTheory.hessianBilinearApply`. -/
theorem hessianBilinearApply_def {m : ℕ} (H : SpatialHessianTensor m)
    (Y₁ Y₂ : Matrix (Fin m) (Fin m) ℝ) :
    hessianBilinearApply H Y₁ Y₂ = fun i ↦ Y₁ᵀ * H i * Y₂ := rfl

/-- Entry `(i, p, q)` of `ProbabilityTheory.hessianBilinearApply`. -/
@[simp, grind =] theorem hessianBilinearApply_apply {m : ℕ} (H : SpatialHessianTensor m)
    (Y₁ Y₂ : Matrix (Fin m) (Fin m) ℝ) (i p q : Fin m) :
    hessianBilinearApply H Y₁ Y₂ i p q =
      ∑ j : Fin m, ∑ k : Fin m, H i j k * Y₁ j p * Y₂ k q := by
  rw [hessianBilinearApply_def]; dsimp only; rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `hessianBilinearApply` vanishes when the Hessian tensor is zero. -/
@[simp] theorem hessianBilinearApply_zero_left {m : ℕ} (Y₁ Y₂ : Matrix (Fin m) (Fin m) ℝ) :
    hessianBilinearApply (0 : SpatialHessianTensor m) Y₁ Y₂ = 0 := by ext i p q; simp

/-- Left matrix multiplication of `Z : SpatialHessianTensor m` by `A`:
`(i, p, q) ↦ ∑ r, A i r * Z r p q`. -/
@[expose] def jacobianTensorLeftMul {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (Z : SpatialHessianTensor m) : SpatialHessianTensor m :=
  fun i ↦ Matrix.of fun p q ↦ ∑ r : Fin m, A i r * Z r p q

/-- Definitional unfolding of `ProbabilityTheory.jacobianTensorLeftMul`. -/
theorem jacobianTensorLeftMul_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (Z : SpatialHessianTensor m) :
    jacobianTensorLeftMul A Z = fun i ↦ Matrix.of fun p q ↦ ∑ r : Fin m, A i r * Z r p q := rfl

/-- Entry `(i, p, q)` of `ProbabilityTheory.jacobianTensorLeftMul`. -/
@[simp, grind =] theorem jacobianTensorLeftMul_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (Z : SpatialHessianTensor m) (i p q : Fin m) :
    jacobianTensorLeftMul A Z i p q = ∑ r : Fin m, A i r * Z r p q := by
  rw [jacobianTensorLeftMul_def]; dsimp only; rw [Matrix.of_apply]

/-- `jacobianTensorLeftMul` vanishes when the tensor argument is zero. -/
@[simp] theorem jacobianTensorLeftMul_zero_right {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    jacobianTensorLeftMul A (0 : SpatialHessianTensor m) = 0 := by ext i p q; simp

/-- Contraction of `Z : SpatialHessianTensor m` against `v : EuclideanSpace ℝ (Fin m)` in its
third slot: `(i, p) ↦ ∑ q, Z i p q * v.ofLp q`. -/
@[expose] def tensorContractVec {m : ℕ} (Z : SpatialHessianTensor m)
    (v : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i p ↦ ∑ q : Fin m, Z i p q * v.ofLp q

/-- Definitional unfolding of `ProbabilityTheory.tensorContractVec`. -/
theorem tensorContractVec_def {m : ℕ} (Z : SpatialHessianTensor m)
    (v : EuclideanSpace ℝ (Fin m)) :
    tensorContractVec Z v = Matrix.of fun i p ↦ ∑ q : Fin m, Z i p q * v.ofLp q := rfl

/-- Entry `(i, p)` of `ProbabilityTheory.tensorContractVec`. -/
@[simp, grind =] theorem tensorContractVec_apply {m : ℕ} (Z : SpatialHessianTensor m)
    (v : EuclideanSpace ℝ (Fin m)) (i p : Fin m) :
    tensorContractVec Z v i p = ∑ q : Fin m, Z i p q * v.ofLp q := by
  rw [tensorContractVec_def, Matrix.of_apply]

/-- Contracting `jacobianTensorLeftMul A Z` against `v` equals `A * tensorContractVec Z v`. -/
theorem tensorContractVec_jacobianTensorLeftMul {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (Z : SpatialHessianTensor m) (v : EuclideanSpace ℝ (Fin m)) :
    tensorContractVec (jacobianTensorLeftMul A Z) v = A * tensorContractVec Z v := by
  ext i p; simp only [tensorContractVec_apply, jacobianTensorLeftMul_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Contracting `hessianBilinearApply H Y₁ Y₂` against `v` gives the directional bilinear
matrix `(i, p) ↦ (Y₁ᵀ *ᵥ (H i *ᵥ (Y₂ *ᵥ v.ofLp))) p`. -/
theorem tensorContractVec_hessianBilinearApply {m : ℕ} (H : SpatialHessianTensor m)
    (Y₁ Y₂ : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    tensorContractVec (hessianBilinearApply H Y₁ Y₂) v =
      Matrix.of fun i p ↦ (Y₁ᵀ *ᵥ (H i *ᵥ (Y₂ *ᵥ v.ofLp))) p := by
  ext i p
  simp only [tensorContractVec_apply, hessianBilinearApply_apply, Matrix.of_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end SpatialDerivatives

/-! ### 1B. Frobenius Operator Bounds and Carathéodory Measurability of Spatial Jacobians -/

section SpatialDerivativeBounds

open scoped Matrix.Norms.Frobenius

/-- Under `Matrix.Norms.Frobenius`, matrix-vector multiplication satisfies
`‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ ‖A‖ * ‖v‖`. -/
theorem norm_mulVec_le_frobenius {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ ‖A‖ * ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, frobenius_norm_sq_eq_sum_norm_matrixColVec_sq,
      sum_norm_matrixColVec_sq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ v.ofLp j)
  simpa only [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (norm_nonneg A) (norm_nonneg v))] using Real.sqrt_le_sqrt hsq

/-- Bounding `‖fderiv ℝ f x‖ ≤ C` implies the Frobenius bound `‖spatialJacobian f x‖ ≤ √m * C`. -/
theorem norm_spatialJacobian_le_of_norm_fderiv_le {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin m)} {C : ℝ} (hC : ‖fderiv ℝ f x‖ ≤ C) :
    ‖spatialJacobian f x‖ ≤ Real.sqrt m * C := by
  have hC_nn : 0 ≤ C := (norm_nonneg _).trans hC
  have hcol (j : Fin m) : ‖matrixColVec (spatialJacobian f x) j‖ ^ 2 ≤ C ^ 2 := by
    have hvec : matrixColVec (spatialJacobian f x) j =
        fderiv ℝ f x (EuclideanSpace.single j 1) := by
      ext i; simp [matrixColVec_apply, spatialJacobian_apply]
    have hsingle : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
      simpa only [norm_one] using PiLp.norm_single 2 (fun _ : Fin m ↦ ℝ) j (1 : ℝ)
    rw [hvec]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (((fderiv ℝ f x).le_opNorm _).trans (by rw [hsingle, mul_one]; exact hC)) 2
  have hsq : ‖spatialJacobian f x‖ ^ 2 ≤ (Real.sqrt m * C) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_norm_matrixColVec_sq, mul_pow, Real.sq_sqrt m.cast_nonneg]
    exact (Finset.sum_le_sum fun j _ ↦ hcol j).trans_eq (by simp)
  simpa only [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hC_nn)] using Real.sqrt_le_sqrt hsq

/-- If `f` is `C`-Lipschitz at `x` (`0 ≤ C`), then `‖spatialJacobian f x‖ ≤ √m * C`. -/
theorem norm_spatialJacobian_le_of_lipschitz {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin m)} {C : ℝ} (hC : 0 ≤ C)
    (hf_lip : ∀ y, ‖f y - f x‖ ≤ C * ‖y - x‖) :
    ‖spatialJacobian f x‖ ≤ Real.sqrt m * C := by
  refine norm_spatialJacobian_le_of_norm_fderiv_le (C := C) ?_
  by_cases hdiff : DifferentiableAt ℝ f x
  · refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
    have hf : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
    have hcomp : HasDerivAt (fun r : ℝ ↦ f (x + r • v)) (fderiv ℝ f x v) 0 :=
      hf.comp_hasDerivAt (0 : ℝ)
        (by simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
    refine le_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hcomp).norm
      (eventually_nhdsWithin_iff.mpr (.of_forall fun r hr ↦ ?_))
    rw [slope, zero_smul, add_zero, sub_zero, vsub_eq_sub, norm_smul, Real.norm_eq_abs, abs_inv]
    calc |r|⁻¹ * ‖f (x + r • v) - f x‖ ≤ |r|⁻¹ * (C * ‖(x + r • v) - x‖) :=
          mul_le_mul_of_nonneg_left (hf_lip _) (inv_nonneg.mpr (abs_nonneg r))
      _ = C * ‖v‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          have hr0 : |r| ≠ 0 := abs_ne_zero.mpr hr; field_simp
  · rw [fderiv_zero_of_not_differentiableAt hdiff, norm_zero]; exact hC

/-- Bounding `‖fderiv ℝ (fun y ↦ matrixColVec (σ y) l) x‖ ≤ C` implies
`‖spatialColJacobian σ x l‖ ≤ √m * C`. -/
theorem norm_spatialColJacobian_le_of_norm_fderiv_le {m d : ℕ}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {l : Fin d} {C : ℝ}
    (hC : ‖fderiv ℝ (fun y ↦ matrixColVec (σ y) l) x‖ ≤ C) :
    ‖spatialColJacobian σ x l‖ ≤ Real.sqrt m * C :=
  norm_spatialJacobian_le_of_norm_fderiv_le hC

/-- If `σ` satisfies `IsBoundedSpatialC2On T σ C₁ C₂`, then on `[0, T]` every spatial column
Jacobian satisfies `‖spatialColJacobian (σ t) x l‖ ≤ √m * C₁`. -/
theorem norm_spatialColJacobian_le_of_isBoundedSpatialC2On {m d : ℕ} {T : ℝ}
    {σ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {C₁ C₂ : ℝ}
    (hσ : IsBoundedSpatialC2On T σ C₁ C₂) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (x : EuclideanSpace ℝ (Fin m)) (l : Fin d) :
    ‖spatialColJacobian (σ t) x l‖ ≤ Real.sqrt m * C₁ := by
  refine norm_spatialJacobian_le_of_lipschitz ((norm_nonneg _).trans (hσ.norm_fderiv_le ht x))
    fun y ↦ le_trans ?_ (hσ.lipschitz_spatial ht y x)
  have hcol_sq : ‖matrixColVec (σ t y) l - matrixColVec (σ t x) l‖ ^ 2 ≤ ‖σ t y - σ t x‖ ^ 2 := by
    rw [← matrixColVec_sub, frobenius_norm_sq_eq_sum_norm_matrixColVec_sq]
    exact Finset.single_le_sum (f := fun k ↦ ‖matrixColVec (σ t y - σ t x) k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hcol_sq

private lemma ae_fst_le_timeMeasure_prod {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ≥0) : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ≤ T := by
  have hs : ∀ᵐ u ∂(timeMeasure T), u ≤ T := by
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact hu.2
  exact Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs

private lemma aestronglyMeasurable_caratheodory_cont_real {Ω : Type*} {m : ℕ}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω)
    {F : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {T : ℝ≥0}
    (hF_meas : ∀ x, Measurable (fun t ↦ Set.indicator (Set.Icc (0 : ℝ) (T : ℝ)) (F · x) t))
    (hF_cont : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), Continuous (F t))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hX_pred : IsStronglyPredictable ℱ X) :
    AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ F (p.1 : ℝ) (X p.1 p.2))
      ((timeMeasure T).prod P) := by
  have hX_sm : StronglyMeasurable (Function.uncurry X) := hX_pred.mono ℱ.predictable_le_prod
  let u := hX_sm.approx
  let g (n : ℕ) (p : ℝ≥0 × Ω) : ℝ :=
    Set.indicator (Set.Icc (0 : ℝ) (T : ℝ)) (F · (u n p)) (p.1 : ℝ)
  have hg_meas (n : ℕ) : Measurable (g n) := by
    rw [show g n = fun p ↦ ∑ x ∈ (u n).range, Set.indicator ((u n) ⁻¹' {x})
        (fun q ↦ Set.indicator (Set.Icc (0 : ℝ) (T : ℝ)) (F · x) (q.1 : ℝ)) p by
      ext p; symm
      rw [Finset.sum_eq_single_of_mem (u n p) ((u n).mem_range_self p) (fun x _ hx ↦
        Set.indicator_of_notMem (by simpa [Set.mem_preimage] using hx.symm) _),
        Set.indicator_of_mem (by simp)]]
    exact Finset.measurable_sum _ fun x _ ↦ Measurable.indicator
      ((hF_meas x).comp (NNReal.continuous_coe.measurable.comp measurable_fst))
      ((u n).measurableSet_fiber x)
  have hae_lim : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      Tendsto (fun n ↦ g n p) atTop (𝓝 (F (p.1 : ℝ) (X p.1 p.2))) := by
    filter_upwards [ae_fst_le_timeMeasure_prod P T] with p hp
    have hp_Icc : (p.1 : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
      ⟨p.1.coe_nonneg, NNReal.coe_le_coe.mpr hp⟩
    rw [show (fun n ↦ g n p) = fun n ↦ F (p.1 : ℝ) (u n p) from
      funext fun n ↦ Set.indicator_of_mem hp_Icc _]
    exact ((hF_cont (p.1 : ℝ) hp_Icc).tendsto (X p.1 p.2)).comp (hX_sm.tendsto_approx p)
  exact (aemeasurable_of_tendsto_metrizable_ae'
    (fun n ↦ (hg_meas n).aemeasurable) hae_lim).aestronglyMeasurable

/-- On `(timeMeasure T).prod P`, the spatial Jacobian along a strongly predictable state
process `X` is `AEStronglyMeasurable` when `b · x` is time-measurable and `b t` is `C¹` on
`[0, T]`. -/
theorem aestronglyMeasurable_spatialJacobian {Ω : Type*} {m : ℕ} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω)
    {b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {T : ℝ≥0}
    (hb_meas : ∀ x, Measurable (fun t ↦ b t x))
    (hb_c1 : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ContDiff ℝ 1 (b t))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hX_pred : IsStronglyPredictable ℱ X) :
    AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ spatialJacobian (b (p.1 : ℝ)) (X p.1 p.2))
      ((timeMeasure T).prod P) := by
  have hm : AEMeasurable (fun p : ℝ≥0 × Ω ↦ fun i j ↦
      spatialJacobian (b (p.1 : ℝ)) (X p.1 p.2) i j) ((timeMeasure T).prod P) := by
    refine aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦
      (aestronglyMeasurable_caratheodory_cont_real P (T := T)
        (F := fun t x ↦ spatialJacobian (b t) x i j) ?_ ?_ hX_pred).aemeasurable
    · intro x; let e := EuclideanSpace.single j (1 : ℝ)
      let d (n : ℕ) (t : ℝ) : ℝ := Set.indicator (Set.Icc (0 : ℝ) (T : ℝ))
        (fun s ↦ (n + 1 : ℝ) * ((b s (x + ((n + 1 : ℝ)⁻¹) • e)).ofLp i - (b s x).ofLp i)) t
      have hd_meas (n : ℕ) : Measurable (d n) := Measurable.indicator (measurable_const.mul
        ((((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable.comp (hb_meas _)).sub
          (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable.comp (hb_meas x))))
        measurableSet_Icc
      refine measurable_of_tendsto_metrizable hd_meas (tendsto_pi_nhds.mpr fun t ↦ ?_)
      by_cases ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)
      · simp only [d, Set.indicator_of_mem ht]
        have hf : HasFDerivAt (b t) (fderiv ℝ (b t) x) (x + (0 : ℝ) • e) := by
          simpa only [zero_smul, add_zero] using
            ((hb_c1 t ht).differentiable one_ne_zero x).hasFDerivAt
        have hcomp : HasDerivAt (fun r : ℝ ↦ b t (x + r • e)) (fderiv ℝ (b t) x e) 0 :=
          hf.comp_hasDerivAt (0 : ℝ)
            (by simpa only [one_smul, id_eq] using
              ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x)
        have hsl : Tendsto (slope (fun r ↦ (b t (x + r • e)).ofLp i) 0)
            (𝓝[≠] (0 : ℝ)) (𝓝 (spatialJacobian (b t) x i j)) := by
          simpa [Function.comp_def, spatialJacobian_apply, e] using
            hasDerivAt_iff_tendsto_slope.mp
              ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp)
        have hinv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
          tendsto_nhdsWithin_iff.mpr ⟨by simp_rw [← one_div]; exact
            tendsto_one_div_add_atTop_nhds_zero_nat,
            Eventually.of_forall fun n ↦ ne_of_gt (by positivity)⟩
        exact (hsl.comp hinv).congr fun n ↦ by simp [slope, vsub_eq_sub, smul_eq_mul, inv_inv]
      · simp [d, Set.indicator_of_notMem ht]
    · intro t ht
      exact ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m))
          (EuclideanSpace.single j 1)).continuous.comp
          ((hb_c1 t ht).continuous_fderiv one_ne_zero))
  exact (continuous_id : Continuous (Matrix.of :
    (Fin m → Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)).comp_aestronglyMeasurable
      hm.aestronglyMeasurable

/-- On `(timeMeasure T).prod P`, the `l`-th dispersion column Jacobian along a strongly
predictable state process `X` is `AEStronglyMeasurable` when `σ · x` is time-measurable and
each column `y ↦ matrixColVec (σ t y) l` is `C¹` on `[0, T]`. -/
theorem aestronglyMeasurable_spatialColJacobian {Ω : Type*} {m d : ℕ}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω)
    {σ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {T : ℝ≥0}
    (hσ_meas : ∀ x, Measurable (fun t ↦ σ t x))
    (hσ_c1 : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ l : Fin d,
      ContDiff ℝ 1 (fun y ↦ matrixColVec (σ t y) l))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hX_pred : IsStronglyPredictable ℱ X) (l : Fin d) :
    AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ spatialColJacobian (σ (p.1 : ℝ)) (X p.1 p.2) l)
      ((timeMeasure T).prod P) := by
  rw [show (fun p : ℝ≥0 × Ω ↦ spatialColJacobian (σ (p.1 : ℝ)) (X p.1 p.2) l) =
      fun p ↦ spatialJacobian (fun y ↦ matrixColVec (σ (p.1 : ℝ) y) l) (X p.1 p.2) by
    ext p i j; rw [spatialColJacobian_apply, spatialJacobian_apply]]
  exact aestronglyMeasurable_spatialJacobian P (b := fun t y ↦ matrixColVec (σ t y) l)
    (fun x ↦ (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply l).comp ((measurable_pi_apply i).comp (hσ_meas x))))
    (fun t ht ↦ hσ_c1 t ht l) hX_pred

end SpatialDerivativeBounds

/-! ### 2. First Variation SDE Carrier, Projections, and $L^2$ Stability -/

section FirstVariationSDE

variable {Ω : Type*} {m d : ℕ} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ k : Fin d, IsFilteredPreBrownianReal ℱ (W k) P}
  {b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {σ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
  {Y : ℝ≥0 → Ω → Matrix (Fin m) (Fin m) ℝ} {Y₀ : Ω → Matrix (Fin m) (Fin m) ℝ}

/-- `IsFirstVariationSDESolution ℱ W P hW b σ X Y Y₀` states that `Y` is a strong $L^2$
solution of the first variation equation along `X`:
$$dY_t = D_x b(t, X_t)\,Y_t\,dt + \sum_{l=1}^d D_x \sigma_{\cdot, l}(t, X_t)\,Y_t\,dW^{(l)}_t,
\qquad Y_0 = Y_0,$$
defined columnwise as an `IsVectorMultiItoProcess` for each `p : Fin m`. -/
@[expose] def IsFirstVariationSDESolution (ℱ : Filtration ℝ≥0 mΩ) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ k : Fin d, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (σ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (Y : ℝ≥0 → Ω → Matrix (Fin m) (Fin m) ℝ) (Y₀ : Ω → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ p : Fin m, IsVectorMultiItoProcess ℱ W P hW
    (fun t ω ↦ matrixColVec (Y t ω) p) (fun ω ↦ matrixColVec (Y₀ ω) p)
    (fun s ω ↦ WithLp.toLp 2
      (spatialJacobian (b (s : ℝ)) (X s ω) *ᵥ (matrixColVec (Y s ω) p).ofLp))
    (fun l s ω ↦ WithLp.toLp 2
      (spatialColJacobian (σ (s : ℝ)) (X s ω) l *ᵥ (matrixColVec (Y s ω) p).ofLp))

/-- Definitional unfolding of `ProbabilityTheory.IsFirstVariationSDESolution`. -/
theorem isFirstVariationSDESolution_def (ℱ : Filtration ℝ≥0 mΩ) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ k : Fin d, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (σ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (Y : ℝ≥0 → Ω → Matrix (Fin m) (Fin m) ℝ) (Y₀ : Ω → Matrix (Fin m) (Fin m) ℝ) :
    IsFirstVariationSDESolution ℱ W P hW b σ X Y Y₀ =
      ∀ p : Fin m, IsVectorMultiItoProcess ℱ W P hW
        (fun t ω ↦ matrixColVec (Y t ω) p) (fun ω ↦ matrixColVec (Y₀ ω) p)
        (fun s ω ↦ WithLp.toLp 2
          (spatialJacobian (b (s : ℝ)) (X s ω) *ᵥ (matrixColVec (Y s ω) p).ofLp))
        (fun l s ω ↦ WithLp.toLp 2
          (spatialColJacobian (σ (s : ℝ)) (X s ω) l *ᵥ (matrixColVec (Y s ω) p).ofLp)) := rfl

/-- Columnwise `IsVectorMultiItoProcess` characterization of
`ProbabilityTheory.IsFirstVariationSDESolution`. -/
@[simp, grind =] theorem isFirstVariationSDESolution_iff :
    IsFirstVariationSDESolution ℱ W P hW b σ X Y Y₀ ↔
      ∀ p : Fin m, IsVectorMultiItoProcess ℱ W P hW
        (fun t ω ↦ matrixColVec (Y t ω) p) (fun ω ↦ matrixColVec (Y₀ ω) p)
        (fun s ω ↦ WithLp.toLp 2
          (spatialJacobian (b (s : ℝ)) (X s ω) *ᵥ (matrixColVec (Y s ω) p).ofLp))
        (fun l s ω ↦ WithLp.toLp 2
          (spatialColJacobian (σ (s : ℝ)) (X s ω) l *ᵥ (matrixColVec (Y s ω) p).ofLp)) :=
  Iff.rfl

section FirstVariationProjections

open scoped Matrix.Norms.Frobenius

private lemma memLp_matrix_of_entries {M : Ω → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i p : Fin m, MemLp (fun ω ↦ M ω i p) 2 P) : MemLp M 2 P := by
  have haesm : AEStronglyMeasurable M P := (continuous_id : Continuous (Matrix.of :
      (Fin m → Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)).comp_aestronglyMeasurable
    (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun p ↦
      (hM i p).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm haesm).mpr ?_
  rw [show (fun ω ↦ ‖M ω‖ ^ 2) = fun ω ↦ ∑ i : Fin m, ∑ p : Fin m, (M ω i p) ^ 2 by
    ext ω; rw [frobenius_norm_sq_eq_sum_norm_matrixColVec_sq, sum_norm_matrixColVec_sq]]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun p _ ↦ (hM i p).integrable_sq

variable (hY : IsFirstVariationSDESolution ℱ W P hW b σ X Y Y₀)
include hY

/-- Extract the `p`-th column `IsVectorMultiItoProcess` from `IsFirstVariationSDESolution`. -/
theorem IsFirstVariationSDESolution.col (p : Fin m) :
    IsVectorMultiItoProcess ℱ W P hW
      (fun t ω ↦ matrixColVec (Y t ω) p) (fun ω ↦ matrixColVec (Y₀ ω) p)
      (fun s ω ↦ WithLp.toLp 2
        (spatialJacobian (b (s : ℝ)) (X s ω) *ᵥ (matrixColVec (Y s ω) p).ofLp))
      (fun l s ω ↦ WithLp.toLp 2
        (spatialColJacobian (σ (s : ℝ)) (X s ω) l *ᵥ (matrixColVec (Y s ω) p).ofLp)) :=
  (isFirstVariationSDESolution_iff.mp hY) p

/-- Almost every sample path `t ↦ Y t ω` of a first variation SDE solution is continuous. -/
theorem IsFirstVariationSDESolution.ae_continuous : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) := by
  filter_upwards [ae_all_iff.mpr fun p : Fin m ↦ (hY.col p).ae_continuous] with ω hω
  exact continuous_pi fun i ↦ continuous_pi fun p ↦ by
    simpa only [Function.comp_def, matrixColVec_apply] using
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp (hω p)

/-- The first variation SDE solution `Y` is strongly predictable in `Matrix (Fin m) (Fin m) ℝ`. -/
theorem IsFirstVariationSDESolution.isStronglyPredictable : IsStronglyPredictable ℱ Y := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hm : Measurable (fun q : ℝ≥0 × Ω ↦ fun i p ↦ Y q.1 q.2 i p) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun p ↦
      ((isStronglyPredictable_euclidean_iff.mp (hY.col p).isStronglyPredictable) i).measurable
  exact (continuous_id : Continuous (Matrix.of :
    (Fin m → Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)).comp_stronglyMeasurable hm.stronglyMeasurable

/-- At every time `t : ℝ≥0`, each entry `(i, p)` of `Y t` belongs to `L²(P; ℝ)`. -/
theorem IsFirstVariationSDESolution.memLp_entry (t : ℝ≥0) (i p : Fin m) :
    MemLp (fun ω ↦ Y t ω i p) 2 P :=
  (memLp_two_euclidean_iff.mp ((hY.col p).memLp t)) i

/-- At every time `t : ℝ≥0`, `Y t` belongs to `L²(P; Matrix (Fin m) (Fin m) ℝ)` under
`Matrix.Norms.Frobenius`. -/
theorem IsFirstVariationSDESolution.memLp (t : ℝ≥0) : MemLp (Y t) 2 P :=
  memLp_matrix_of_entries (hY.memLp_entry t)

/-- Initial matrix `Y₀` belongs to `L²(P; Matrix (Fin m) (Fin m) ℝ)` under
`Matrix.Norms.Frobenius`. -/
theorem IsFirstVariationSDESolution.memLp_init : MemLp Y₀ 2 P :=
  memLp_matrix_of_entries fun i p ↦ (memLp_two_euclidean_iff.mp (hY.col p).memLp_init) i

/-- At `t = 0`, `Y 0 =ᵐ[P] Y₀` in `Matrix (Fin m) (Fin m) ℝ`. -/
theorem IsFirstVariationSDESolution.zero_ae_eq
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) : Y 0 =ᵐ[P] Y₀ := by
  filter_upwards [ae_all_iff.mpr fun p : Fin m ↦ (hY.col p).zero_ae_eq hW_cont] with ω hω
  ext i p; exact congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i) (hω p)

end FirstVariationProjections

section FirstVariationStability

open scoped Matrix.Norms.Frobenius

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral {f : ℝ≥0 → ℝ} (T : ℝ≥0) :
    ∫ s in Set.Ioc 0 T, f s ∂nnvolume = ∫ r in (0 : ℝ)..(T : ℝ), f r.toNNReal := by
  rw [intervalIntegral.integral_of_le T.coe_nonneg, ← show ((↑) : ℝ≥0 → ℝ) ⁻¹'
      Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc 0 T by ext s; simp [Set.mem_Ioc],
    show (fun s : ℝ≥0 ↦ f s) = fun s : ℝ≥0 ↦ f (s : ℝ).toNNReal by ext s; simp,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map
      (fun r : ℝ ↦ f r.toNNReal) (Set.Ioc 0 (T : ℝ)), map_coe_nnvolume,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (T : ℝ)) ↦ hr.1.le]

private lemma norm_sq_euclidean_eq_sum {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i : Fin n, (v.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [sq_abs]

private lemma abs_matrix_entry_le_frobenius {m₁ n₁ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (i : Fin m₁) (j : Fin n₁) : |A i j| ≤ ‖A‖ := by
  have hsq : (A i j) ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_norm_matrixColVec_sq, sum_norm_matrixColVec_sq]
    exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i))
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg A)] using Real.sqrt_le_sqrt hsq

private lemma vector_ito_prod_l2_bounds [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {Z₀ : Ω → EuclideanSpace ℝ (Fin m)}
    {a_diff : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {d_diff : Fin d → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hZ : IsVectorMultiItoProcess ℱ W P hW Z Z₀ a_diff d_diff)
    {T : ℝ≥0} {M_b M_σ err_b err_σ : ℝ}
    (ha_le : ∀ s ≤ T, ∫ p, ‖a_diff p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) ≤
      M_b * (∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) + err_b)
    (hd_le : ∀ s ≤ T, ∑ j : Fin d, ∫ p, ‖d_diff j p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) ≤
      M_σ * (∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) + err_σ) :
    (∀ s ≤ T, ∫ ω, ‖Z s ω‖ ^ 2 ∂P ≤
      3 * (∫ ω, ‖Z₀ ω‖ ^ 2 ∂P) + 3 * (T : ℝ) * err_b + 3 * (d : ℝ) * err_σ +
        (3 * (T : ℝ) * M_b + 3 * (d : ℝ) * M_σ) *
          ∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) ∧
      ∫ ω, (sSup ((fun u ↦ ‖Z u ω‖) '' Set.Icc 0 T)) ^ 2 ∂P ≤
        3 * (∫ ω, ‖Z₀ ω‖ ^ 2 ∂P) + 3 * (T : ℝ) * err_b + 12 * (d : ℝ) * err_σ +
          (3 * (T : ℝ) * M_b + 12 * (d : ℝ) * M_σ) *
            ∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
  have ha_sum (s : ℝ≥0) : (∑ i : Fin m, ∫ p, ((a_diff p.1 p.2).ofLp i) ^ 2
      ∂((timeMeasure s).prod P)) = ∫ p, ‖a_diff p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) :=
    (integral_finsetSum Finset.univ (f := fun i (p : ℝ≥0 × Ω) ↦ ((a_diff p.1 p.2).ofLp i) ^ 2)
      fun i _ ↦ ((hZ i).brownianIntegrable_drift.memLp_timeMeasure s).integrable_sq).symm.trans
      (integral_congr_ae (.of_forall fun p ↦ (norm_sq_euclidean_eq_sum _).symm))
  have hd_sum (s : ℝ≥0) : (∑ i : Fin m, ∑ j : Fin d, ∫ p, ((d_diff j p.1 p.2).ofLp i) ^ 2
      ∂((timeMeasure s).prod P)) =
      ∑ j : Fin d, ∫ p, ‖d_diff j p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦ (integral_finsetSum Finset.univ
      (f := fun i (p : ℝ≥0 × Ω) ↦ ((d_diff j p.1 p.2).ofLp i) ^ 2)
      fun i _ ↦ (((hZ i).brownianIntegrable_diff j).memLp_timeMeasure s).integrable_sq).symm.trans
      (integral_congr_ae (.of_forall fun p ↦ (norm_sq_euclidean_eq_sum _).symm)))
  refine ⟨fun s hsT ↦ ?_, ?_⟩
  · rw [integral_norm_sq_euclidean_eq (hZ.memLp s), integral_norm_sq_euclidean_eq hZ.memLp_init]
    have h1 : ∑ i : Fin m, ∫ ω, ((Z s ω).ofLp i) ^ 2 ∂P ≤
        3 * (∑ i : Fin m, ∫ ω, ((Z₀ ω).ofLp i) ^ 2 ∂P) +
          3 * (s : ℝ) * (∫ p, ‖a_diff p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) +
          3 * (d : ℝ) * ∑ j : Fin d, ∫ p, ‖d_diff j p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) := by
      rw [← ha_sum s, ← hd_sum s]
      refine (Finset.sum_le_sum fun i _ ↦ by
        simpa only [Fintype.card_fin] using (hZ i).integral_sq_le_of_le hW_cont le_rfl).trans_eq ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have ha_s := ha_le s hsT; have hd_s := hd_le s hsT
    have hs_le : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hsT
    have ha_nn : 0 ≤ ∫ p, ‖a_diff p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith [T.coe_nonneg]
  · let S_vec (ω : Ω) := sSup ((fun u ↦ ‖Z u ω‖) '' Set.Icc 0 T)
    let S_coord (i : Fin m) (ω : Ω) := sSup ((fun u ↦ |(Z u ω).ofLp i|) '' Set.Icc 0 T)
    have hpw_le : ∀ᵐ ω ∂P, (S_vec ω) ^ 2 ≤ ∑ i : Fin m, (S_coord i ω) ^ 2 := by
      filter_upwards [hZ.ae_continuous, ae_all_iff.mpr fun i : Fin m ↦ (hZ i).ae_continuous_X]
        with ω hω hωi
      have hsup_le : S_vec ω ≤ Real.sqrt (∑ i : Fin m, (S_coord i ω) ^ 2) := by
        refine csSup_le ⟨‖Z 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_; rintro _ ⟨u, hu, rfl⟩
        change ‖Z u ω‖ ≤ _
        rw [← Real.sqrt_sq (norm_nonneg (Z u ω)), EuclideanSpace.norm_sq_eq]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_); rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (le_csSup (isCompact_Icc.image (hωi i).abs).bddAbove ⟨u, hu, rfl⟩) 2
      have hnn_vec : 0 ≤ S_vec ω := (norm_nonneg (Z 0 ω)).trans
        (le_csSup (isCompact_Icc.image hω.norm).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
      exact (pow_le_pow_left₀ hnn_vec hsup_le 2).trans_eq
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have h1 : ∫ ω, (S_vec ω) ^ 2 ∂P ≤ ∑ i : Fin m, ∫ ω, (S_coord i ω) ^ 2 ∂P :=
      (integral_mono_ae (hZ.memLp_sSup_norm_Icc hW_cont T).integrable_sq
        (integrable_finsetSum Finset.univ fun i _ ↦
          ((hZ i).memLp_sSup_abs_Icc hW_cont T).integrable_sq) hpw_le).trans_eq
        (integral_finsetSum Finset.univ fun i _ ↦
          ((hZ i).memLp_sSup_abs_Icc hW_cont T).integrable_sq)
    have h2 : ∑ i : Fin m, ∫ ω, (S_coord i ω) ^ 2 ∂P ≤
        3 * (∫ ω, ‖Z₀ ω‖ ^ 2 ∂P) +
          3 * (T : ℝ) * ∫ p, ‖a_diff p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) +
          12 * (d : ℝ) * ∑ j : Fin d, ∫ p, ‖d_diff j p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
      rw [integral_norm_sq_euclidean_eq hZ.memLp_init, ← ha_sum T, ← hd_sum T]
      refine (Finset.sum_le_sum fun i _ ↦ by
        simpa only [Fintype.card_fin] using (hZ i).integral_sq_sSup_abs_le hW_cont T).trans_eq ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have ha_T := ha_le T le_rfl; have hd_T := hd_le T le_rfl; nlinarith [T.coe_nonneg]

private lemma gronwall_timeMeasure_prod [IsProbabilityMeasure P] {T : ℝ≥0}
    {f : ℝ≥0 → Ω → ℝ} {c₀ K : ℝ} (hK : 0 ≤ K)
    (hcont : ContinuousOn (fun r : ℝ ↦ ∫ ω, f r.toNNReal ω ∂P) (Set.Icc 0 (T : ℝ)))
    (hint : ∀ s ≤ T, Integrable (fun q : ℝ≥0 × Ω ↦ f q.1 q.2) ((timeMeasure s).prod P))
    (hbound : ∀ s ≤ T,
      ∫ ω, f s ω ∂P ≤ c₀ + K * ∫ q, f q.1 q.2 ∂((timeMeasure s).prod P)) :
    ∀ t ≤ T, ∫ ω, f t ω ∂P ≤ c₀ * Real.exp (K * (t : ℝ)) := by
  let φ (r : ℝ) : ℝ := ∫ ω, f r.toNNReal ω ∂P
  intro t ht
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral (c := c₀) hcont hK (fun r hr ↦ by
    let s : ℝ≥0 := r.toNNReal; have hs_coe : (s : ℝ) = r := Real.coe_toNNReal r hr.1
    have hfub : ∫ q, f q.1 q.2 ∂((timeMeasure s).prod P) = ∫ u in (0 : ℝ)..r, φ u := by
      rw [integral_prod _ (hint s (by rw [← NNReal.coe_le_coe, hs_coe]; exact hr.2)),
        timeMeasure_eq_nnvolume_restrict,
        setIntegral_Ioc_nnvolume_eq_intervalIntegral (f := fun x : ℝ≥0 ↦ ∫ y, f x y ∂P) s,
        hs_coe]
    simpa only [φ, ← hfub] using hbound s (by rw [← NNReal.coe_le_coe, hs_coe]; exact hr.2))
    (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  simpa only [φ, Real.toNNReal_coe, sub_zero] using hgr

/-- **Linear-growth Grönwall uniqueness** for a vector multi-Brownian Itô process on `[0, T]`:
if `Z₀ =ᵐ[P] 0` and the drift and diffusion coefficients satisfy linear bounds
`‖a_diff s ω‖ ≤ L_b * ‖Z s ω‖` and `‖d_diff l s ω‖ ≤ L_σ * ‖Z s ω‖` for `s ≤ T`, then `Z`
is indistinguishable from `0` on `[0, T]`. -/
theorem IsVectorMultiItoProcess.ae_eq_zero_of_linear_bound_on [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {Z₀ : Ω → EuclideanSpace ℝ (Fin m)}
    {a_diff : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {d_diff : Fin d → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hZ : IsVectorMultiItoProcess ℱ W P hW Z Z₀ a_diff d_diff)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hZ₀ : Z₀ =ᵐ[P] 0) {T : ℝ≥0} {L_b L_σ : ℝ}
    (ha_pw : ∀ s ≤ T, ∀ ω, ‖a_diff s ω‖ ≤ L_b * ‖Z s ω‖)
    (hd_pw : ∀ s ≤ T, ∀ ω (l : Fin d), ‖d_diff l s ω‖ ≤ L_σ * ‖Z s ω‖) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω = 0 := by
  let L_b' := max 0 L_b; let L_σ' := max 0 L_σ
  have ha_le (s : ℝ≥0) (hs : s ≤ T) : ∫ p, ‖a_diff p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) ≤
      L_b' ^ 2 * (∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) + 0 := by
    rw [add_zero, ← integral_const_mul]
    have ha_lp :=
      (forall_brownianIntegrable_ofLp_iff.mp fun i ↦ (hZ i).brownianIntegrable_drift).2 s
    have hZ_lp := hZ.memLp_timeMeasure hW_cont s
    refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm ha_lp.aestronglyMeasurable).mp ha_lp)
      (((memLp_two_iff_integrable_sq_norm hZ_lp.aestronglyMeasurable).mp hZ_lp).const_mul _) ?_
    filter_upwards [ae_fst_le_timeMeasure_prod P s] with p hp
    exact (pow_le_pow_left₀ (norm_nonneg _) ((ha_pw p.1 (hp.trans hs) p.2).trans
      (mul_le_mul_of_nonneg_right (le_max_right 0 L_b) (norm_nonneg _))) 2).trans_eq
      (mul_pow _ _ _)
  have hd_le (s : ℝ≥0) (hs : s ≤ T) : ∑ l : Fin d, ∫ p, ‖d_diff l p.1 p.2‖ ^ 2
      ∂((timeMeasure s).prod P) ≤
      ((d : ℝ) * L_σ' ^ 2) * (∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) + 0 := by
    have hd_int (l : Fin d) : Integrable (fun p : ℝ≥0 × Ω ↦ ‖d_diff l p.1 p.2‖ ^ 2)
        ((timeMeasure s).prod P) :=
      (memLp_two_iff_integrable_sq_norm ((forall_brownianIntegrable_ofLp_iff.mp
        fun i ↦ (hZ i).brownianIntegrable_diff l).2 s).aestronglyMeasurable).mp
        ((forall_brownianIntegrable_ofLp_iff.mp fun i ↦ (hZ i).brownianIntegrable_diff l).2 s)
    have hZ_lp := hZ.memLp_timeMeasure hW_cont s
    rw [add_zero, ← integral_finsetSum Finset.univ fun l _ ↦ hd_int l, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum Finset.univ fun l _ ↦ hd_int l)
      (((memLp_two_iff_integrable_sq_norm hZ_lp.aestronglyMeasurable).mp hZ_lp).const_mul _) ?_
    filter_upwards [ae_fst_le_timeMeasure_prod P s] with p hp
    calc ∑ l : Fin d, ‖d_diff l p.1 p.2‖ ^ 2 ≤ ∑ _l : Fin d, L_σ' ^ 2 * ‖Z p.1 p.2‖ ^ 2 :=
          Finset.sum_le_sum fun l _ ↦ (pow_le_pow_left₀ (norm_nonneg _)
            ((hd_pw p.1 (hp.trans hs) p.2 l).trans (mul_le_mul_of_nonneg_right
              (le_max_right 0 L_σ) (norm_nonneg _))) 2).trans_eq (mul_pow _ _ _)
      _ = (d : ℝ) * L_σ' ^ 2 * ‖Z p.1 p.2‖ ^ 2 := by simp [mul_assoc]
  have hbound := (vector_ito_prod_l2_bounds hW_cont hZ ha_le hd_le).1
  let K := 3 * (T : ℝ) * L_b' ^ 2 + 3 * (d : ℝ) * ((d : ℝ) * L_σ' ^ 2)
  have hinit0 : ∫ ω, ‖Z₀ ω‖ ^ 2 ∂P = 0 := by
    rw [integral_congr_ae (hZ₀.mono fun ω hω ↦ show ‖Z₀ ω‖ ^ 2 = 0 by
      simp [show Z₀ ω = 0 from hω]), integral_zero]
  have hgr_all := gronwall_timeMeasure_prod (f := fun s ω ↦ ‖Z s ω‖ ^ 2) (c₀ := 0) (K := K)
    (by positivity) (hZ.continuous_integral_norm_sq hW_cont).continuousOn
    (fun s _ ↦ (memLp_two_iff_integrable_sq_norm
      (hZ.memLp_timeMeasure hW_cont s).aestronglyMeasurable).mp (hZ.memLp_timeMeasure hW_cont s))
    (fun s hsT ↦ by have h1 := hbound s hsT; rw [hinit0] at h1; dsimp only [K]; linarith)
  have hpt (t : ℝ≥0) (ht : t ≤ T) : Z t =ᵐ[P] 0 := by
    have hgr := hgr_all t ht; rw [zero_mul] at hgr
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      ((memLp_two_iff_integrable_sq_norm (hZ.memLp t).aestronglyMeasurable).mp
        (hZ.memLp t))).mp (le_antisymm hgr (integral_nonneg fun _ ↦ sq_nonneg _))] with ω hω
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ≥0) T)
  filter_upwards [hZ.ae_continuous, (ae_ball_iff hDc).mpr fun t _ ↦ hpt t.1 t.2.2]
    with ω hcZ hDeq t ht
  exact congrFun (Continuous.ext_on hDd (hcZ.comp continuous_subtype_val) continuous_const hDeq)
    ⟨t, zero_le, ht⟩

private lemma norm_mulVec_sub_mulVec_le {m₁ : ℕ} (M : Matrix (Fin m₁) (Fin m₁) ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin m₁)) {L : ℝ} (hM : ‖M‖ ≤ L) :
    ‖WithLp.toLp 2 (M *ᵥ v₁.ofLp) - WithLp.toLp 2 (M *ᵥ v₂.ofLp)‖ ≤ L * ‖v₁ - v₂‖ := by
  rw [show WithLp.toLp 2 (M *ᵥ v₁.ofLp) - WithLp.toLp 2 (M *ᵥ v₂.ofLp) =
      WithLp.toLp 2 (M *ᵥ (v₁ - v₂).ofLp) by
    ext i; simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]]
  exact (norm_mulVec_le_frobenius _ _).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))

/-- **Horizon pathwise uniqueness** for the first variation SDE on `[0, T]`: if
`spatialJacobian (b t)` and `spatialColJacobian (σ t)` are uniformly bounded on `[0, T]`, then
any two `IsFirstVariationSDESolution` processes along `(b, σ, X)` with `Y₀ =ᵐ[P] Y₀'` are
indistinguishable on `[0, T]`. -/
theorem IsFirstVariationSDESolution.ae_eq_on_Icc_of_ae_eq_init [IsProbabilityMeasure P]
    {Y' : ℝ≥0 → Ω → Matrix (Fin m) (Fin m) ℝ} {Y₀' : Ω → Matrix (Fin m) (Fin m) ℝ}
    (hY : IsFirstVariationSDESolution ℱ W P hW b σ X Y Y₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hY' : IsFirstVariationSDESolution ℱ W P hW b σ X Y' Y₀') {T : ℝ≥0} {L_b L_σ : ℝ}
    (hb_bdd : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x, ‖spatialJacobian (b t) x‖ ≤ L_b)
    (hσ_bdd : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x, ∀ l : Fin d,
      ‖spatialColJacobian (σ t) x l‖ ≤ L_σ) (hY₀ : Y₀ =ᵐ[P] Y₀') :
    ∀ᵐ ω ∂P, ∀ t ≤ T, Y t ω = Y' t ω := by
  have hcol (p : Fin m) : ∀ᵐ ω ∂P, ∀ t ≤ T,
      matrixColVec (Y t ω) p - matrixColVec (Y' t ω) p = 0 :=
    ((hY.col p).sub hW_cont (hY'.col p)).ae_eq_zero_of_linear_bound_on hW_cont
      (hY₀.mono fun ω hω ↦ by simp [Pi.sub_apply, hω]) (T := T) (L_b := L_b) (L_σ := L_σ)
      (fun s hs ω ↦ norm_mulVec_sub_mulVec_le _ _ _
        (hb_bdd (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩ (X s ω)))
      (fun s hs ω l ↦ norm_mulVec_sub_mulVec_le _ _ _
        (hσ_bdd (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩ (X s ω) l))
  filter_upwards [ae_all_iff.mpr hcol] with ω hω t ht
  ext i p; simpa only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_zero, Pi.zero_apply,
    sub_eq_zero, matrixColVec_apply] using
    congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i) (hω p t ht)

private lemma matrix_mulVec_sub_prod_bound [IsProbabilityMeasure P]
    {T : ℝ≥0} {M₁ M₂ Y Y' : ℝ≥0 → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hM₁_aesm : AEStronglyMeasurable (fun q : ℝ≥0 × Ω ↦ M₁ q.1 q.2) ((timeMeasure T).prod P))
    {L : ℝ} (hM₁_bdd : ∀ s : ℝ≥0, s ≤ T → ∀ ω, ‖M₁ s ω‖ ≤ L)
    (hM₂_lp : ∀ p : Fin m, MemLp (fun q : ℝ≥0 × Ω ↦
      WithLp.toLp 2 (M₂ q.1 q.2 *ᵥ (matrixColVec (Y' q.1 q.2) p).ofLp))
        2 ((timeMeasure T).prod P))
    (hdiff_lp : ∀ p : Fin m, ∀ s ≤ T, MemLp (fun q : ℝ≥0 × Ω ↦
      WithLp.toLp 2 (M₁ q.1 q.2 *ᵥ (matrixColVec (Y q.1 q.2) p).ofLp) -
        WithLp.toLp 2 (M₂ q.1 q.2 *ᵥ (matrixColVec (Y' q.1 q.2) p).ofLp))
        2 ((timeMeasure s).prod P))
    (hZ_lp : ∀ p : Fin m, ∀ s ≤ T, MemLp (fun q : ℝ≥0 × Ω ↦
      matrixColVec (Y q.1 q.2) p - matrixColVec (Y' q.1 q.2) p) 2 ((timeMeasure s).prod P))
    (hY'_lp : ∀ p : Fin m, MemLp (fun q : ℝ≥0 × Ω ↦ matrixColVec (Y' q.1 q.2) p)
      2 ((timeMeasure T).prod P)) :
    (∑ p : Fin m, ∫ q, ‖matrixColVec ((M₁ q.1 q.2 - M₂ q.1 q.2) * Y' q.1 q.2) p‖ ^ 2
        ∂((timeMeasure T).prod P) =
      ∫ q, ‖(M₁ q.1 q.2 - M₂ q.1 q.2) * Y' q.1 q.2‖ ^ 2 ∂((timeMeasure T).prod P)) ∧
      (∀ p : Fin m, ∀ s ≤ T,
        ∫ q, ‖WithLp.toLp 2 (M₁ q.1 q.2 *ᵥ (matrixColVec (Y q.1 q.2) p).ofLp) -
            WithLp.toLp 2 (M₂ q.1 q.2 *ᵥ (matrixColVec (Y' q.1 q.2) p).ofLp)‖ ^ 2
          ∂((timeMeasure s).prod P) ≤
          (2 * L ^ 2) * (∫ q, ‖matrixColVec (Y q.1 q.2) p - matrixColVec (Y' q.1 q.2) p‖ ^ 2
            ∂((timeMeasure s).prod P)) +
          2 * ∫ q, ‖matrixColVec ((M₁ q.1 q.2 - M₂ q.1 q.2) * Y' q.1 q.2) p‖ ^ 2
            ∂((timeMeasure T).prod P)) := by
  have herr_int_p (p : Fin m) : Integrable (fun q : ℝ≥0 × Ω ↦
      ‖matrixColVec ((M₁ q.1 q.2 - M₂ q.1 q.2) * Y' q.1 q.2) p‖ ^ 2)
      ((timeMeasure T).prod P) := by
    have h1 : MemLp (fun q : ℝ≥0 × Ω ↦
        WithLp.toLp 2 (M₁ q.1 q.2 *ᵥ (matrixColVec (Y' q.1 q.2) p).ofLp))
        2 ((timeMeasure T).prod P) := by
      refine memLp_two_euclidean_iff.mpr fun i ↦ ?_
      simpa only [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, matrixColVec_apply] using
        memLp_finsetSum Finset.univ fun r _ ↦ by
          have hm : AEStronglyMeasurable (fun q : ℝ≥0 × Ω ↦ M₁ q.1 q.2 i r)
              ((timeMeasure T).prod P) :=
            (Continuous.comp' (continuous_apply r) (continuous_apply i)).comp_aestronglyMeasurable
              hM₁_aesm
          have hyr : MemLp (fun q : ℝ≥0 × Ω ↦ Y' q.1 q.2 r p) 2 ((timeMeasure T).prod P) := by
            simpa only [matrixColVec_apply] using (memLp_two_euclidean_iff.mp (hY'_lp p)) r
          refine (hyr.norm.const_mul |L|).mono (hm.mul hyr.aestronglyMeasurable) ?_
          filter_upwards [ae_fst_le_timeMeasure_prod P T] with q hq
          have hMr := ((abs_matrix_entry_le_frobenius (M₁ q.1 q.2) i r).trans
            (hM₁_bdd q.1 hq q.2)).trans (le_abs_self L)
          rw [Real.norm_eq_abs, abs_mul,
            Real.norm_of_nonneg (mul_nonneg (abs_nonneg L) (norm_nonneg _)), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hMr (abs_nonneg _)
    have hsub := h1.sub (hM₂_lp p)
    simp_rw [show ∀ q : ℝ≥0 × Ω, matrixColVec ((M₁ q.1 q.2 - M₂ q.1 q.2) * Y' q.1 q.2) p =
        WithLp.toLp 2 (M₁ q.1 q.2 *ᵥ (matrixColVec (Y' q.1 q.2) p).ofLp) -
          WithLp.toLp 2 (M₂ q.1 q.2 *ᵥ (matrixColVec (Y' q.1 q.2) p).ofLp) from fun q ↦ by
      ext i; simp [matrixColVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, sub_mul]]
    exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  refine ⟨(integral_finsetSum Finset.univ fun p _ ↦ herr_int_p p).symm.trans (integral_congr_ae
    (.of_forall fun q ↦ (frobenius_norm_sq_eq_sum_norm_matrixColVec_sq _).symm)), fun p s hs ↦ ?_⟩
  have hle_ms : (timeMeasure s).prod P ≤ (timeMeasure T).prod P := by
    rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
    exact Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hs) le_rfl) le_rfl
  have ha_int := (memLp_two_iff_integrable_sq_norm
    (hdiff_lp p s hs).aestronglyMeasurable).mp (hdiff_lp p s hs)
  have hZ_int := (memLp_two_iff_integrable_sq_norm
    (hZ_lp p s hs).aestronglyMeasurable).mp (hZ_lp p s hs)
  have herr_s := (herr_int_p p).mono_measure hle_ms
  have h1 : ∫ q, ‖WithLp.toLp 2 (M₁ q.1 q.2 *ᵥ (matrixColVec (Y q.1 q.2) p).ofLp) -
        WithLp.toLp 2 (M₂ q.1 q.2 *ᵥ (matrixColVec (Y' q.1 q.2) p).ofLp)‖ ^ 2
        ∂((timeMeasure s).prod P) ≤
      ∫ q, ((2 * L ^ 2) * ‖matrixColVec (Y q.1 q.2) p - matrixColVec (Y' q.1 q.2) p‖ ^ 2 +
        2 * ‖matrixColVec ((M₁ q.1 q.2 - M₂ q.1 q.2) * Y' q.1 q.2) p‖ ^ 2)
        ∂((timeMeasure s).prod P) := by
    refine integral_mono_ae ha_int ((hZ_int.const_mul _).add (herr_s.const_mul 2)) ?_
    filter_upwards [ae_fst_le_timeMeasure_prod P s] with q hq
    have hsplit : WithLp.toLp 2 (M₁ q.1 q.2 *ᵥ (matrixColVec (Y q.1 q.2) p).ofLp) -
          WithLp.toLp 2 (M₂ q.1 q.2 *ᵥ (matrixColVec (Y' q.1 q.2) p).ofLp) =
        WithLp.toLp 2 (M₁ q.1 q.2 *ᵥ (matrixColVec (Y q.1 q.2) p -
          matrixColVec (Y' q.1 q.2) p).ofLp) +
          matrixColVec ((M₁ q.1 q.2 - M₂ q.1 q.2) * Y' q.1 q.2) p := by
      ext i; simp only [WithLp.ofLp_sub, WithLp.ofLp_add, Pi.sub_apply, Pi.add_apply,
        matrixColVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.sub_apply]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have htri : ‖WithLp.toLp 2 (M₁ q.1 q.2 *ᵥ (matrixColVec (Y q.1 q.2) p).ofLp) -
          WithLp.toLp 2 (M₂ q.1 q.2 *ᵥ (matrixColVec (Y' q.1 q.2) p).ofLp)‖ ≤
        |L| * ‖matrixColVec (Y q.1 q.2) p - matrixColVec (Y' q.1 q.2) p‖ +
          ‖matrixColVec ((M₁ q.1 q.2 - M₂ q.1 q.2) * Y' q.1 q.2) p‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add ((norm_mulVec_le_frobenius _ _).trans
        (mul_le_mul_of_nonneg_right ((hM₁_bdd q.1 (hq.trans hs) q.2).trans (le_abs_self _))
          (norm_nonneg _))) le_rfl)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2; have habs : |L| ^ 2 = L ^ 2 := sq_abs L
    nlinarith [sq_nonneg (|L| * ‖matrixColVec (Y q.1 q.2) p - matrixColVec (Y' q.1 q.2) p‖ -
      ‖matrixColVec ((M₁ q.1 q.2 - M₂ q.1 q.2) * Y' q.1 q.2) p‖)]
  rw [integral_add (hZ_int.const_mul _) (herr_s.const_mul 2), integral_const_mul,
    integral_const_mul] at h1
  have hmono := integral_mono_measure hle_ms (.of_forall fun _ ↦ sq_nonneg _) (herr_int_p p)
  linarith

private lemma sum_integral_col_sub_sq_init [IsProbabilityMeasure P]
    {b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ₁ σ₂ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
    {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {Y Y' : ℝ≥0 → Ω → Matrix (Fin m) (Fin m) ℝ} {Y₀ Y₀' : Ω → Matrix (Fin m) (Fin m) ℝ}
    (hY : IsFirstVariationSDESolution ℱ W P hW b₁ σ₁ X₁ Y Y₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hY' : IsFirstVariationSDESolution ℱ W P hW b₂ σ₂ X₂ Y' Y₀') :
    ∑ p : Fin m, ∫ ω, ‖matrixColVec (Y₀ ω) p - matrixColVec (Y₀' ω) p‖ ^ 2 ∂P =
      ∫ ω, ‖Y₀ ω - Y₀' ω‖ ^ 2 ∂P := by
  have hint (p : Fin m) :
      Integrable (fun ω ↦ ‖matrixColVec (Y₀ ω) p - matrixColVec (Y₀' ω) p‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm
      ((hY.col p).sub hW_cont (hY'.col p)).memLp_init.aestronglyMeasurable).mp
      ((hY.col p).sub hW_cont (hY'.col p)).memLp_init
  rw [← integral_finsetSum Finset.univ fun p _ ↦ hint p]
  exact integral_congr_ae (.of_forall fun ω ↦
    (frobenius_norm_sub_sq_eq_sum_norm_matrixColVec_sub_sq _ _).symm)

private lemma firstVariation_perturbation_sum_l2_bounds [IsProbabilityMeasure P]
    {b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ₁ σ₂ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
    {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {Y Y' : ℝ≥0 → Ω → Matrix (Fin m) (Fin m) ℝ} {Y₀ Y₀' : Ω → Matrix (Fin m) (Fin m) ℝ}
    (hY : IsFirstVariationSDESolution ℱ W P hW b₁ σ₁ X₁ Y Y₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hY' : IsFirstVariationSDESolution ℱ W P hW b₂ σ₂ X₂ Y' Y₀')
    (hX₁_pred : IsStronglyPredictable ℱ X₁) {T : ℝ≥0} {L_b L_σ : ℝ}
    (hb₁_bdd : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x, ‖spatialJacobian (b₁ t) x‖ ≤ L_b)
    (hσ₁_bdd : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x, ∀ l : Fin d,
      ‖spatialColJacobian (σ₁ t) x l‖ ≤ L_σ)
    (hb₁_meas : ∀ x, Measurable (fun t ↦ b₁ t x))
    (hb₁_c1 : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ContDiff ℝ 1 (b₁ t))
    (hσ₁_meas : ∀ x, Measurable (fun t ↦ σ₁ t x))
    (hσ₁_c1 : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ l : Fin d,
      ContDiff ℝ 1 (fun y ↦ matrixColVec (σ₁ t y) l)) :
    let E_b := ∫ q, ‖(spatialJacobian (b₁ (q.1 : ℝ)) (X₁ q.1 q.2) -
        spatialJacobian (b₂ (q.1 : ℝ)) (X₂ q.1 q.2)) * Y' q.1 q.2‖ ^ 2 ∂((timeMeasure T).prod P)
    let E_σ := ∑ l : Fin d, ∫ q, ‖(spatialColJacobian (σ₁ (q.1 : ℝ)) (X₁ q.1 q.2) l -
        spatialColJacobian (σ₂ (q.1 : ℝ)) (X₂ q.1 q.2) l) * Y' q.1 q.2‖ ^ 2
      ∂((timeMeasure T).prod P)
    (∀ s ≤ T, ∫ ω, ‖Y s ω - Y' s ω‖ ^ 2 ∂P ≤
      3 * (∫ ω, ‖Y₀ ω - Y₀' ω‖ ^ 2 ∂P) + 6 * (T : ℝ) * E_b + 6 * (d : ℝ) * E_σ +
        (6 * (T : ℝ) * L_b ^ 2 + 6 * (d : ℝ) ^ 2 * L_σ ^ 2) *
          ∫ q, ‖Y q.1 q.2 - Y' q.1 q.2‖ ^ 2 ∂((timeMeasure s).prod P)) ∧
      (∑ p : Fin m, ∫ ω, (sSup ((fun u ↦ ‖matrixColVec (Y u ω) p -
          matrixColVec (Y' u ω) p‖) '' Set.Icc 0 T)) ^ 2 ∂P ≤
        3 * (∫ ω, ‖Y₀ ω - Y₀' ω‖ ^ 2 ∂P) + 6 * (T : ℝ) * E_b + 24 * (d : ℝ) * E_σ +
          (6 * (T : ℝ) * L_b ^ 2 + 24 * (d : ℝ) ^ 2 * L_σ ^ 2) *
            ∫ q, ‖Y q.1 q.2 - Y' q.1 q.2‖ ^ 2 ∂((timeMeasure T).prod P)) := by
  intro E_b E_σ
  let Z (p : Fin m) : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) :=
    (fun s ω ↦ matrixColVec (Y s ω) p) - fun s ω ↦ matrixColVec (Y' s ω) p
  have hZ (p : Fin m) := (hY.col p).sub hW_cont (hY'.col p)
  have hA_bnd := matrix_mulVec_sub_prod_bound (Y := Y) (Y' := Y')
    (M₁ := fun s ω ↦ spatialJacobian (b₁ (s : ℝ)) (X₁ s ω))
    (M₂ := fun s ω ↦ spatialJacobian (b₂ (s : ℝ)) (X₂ s ω))
    (aestronglyMeasurable_spatialJacobian P hb₁_meas hb₁_c1 hX₁_pred)
    (fun s hs ω ↦ hb₁_bdd s ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩ (X₁ s ω))
    (fun p ↦ (forall_brownianIntegrable_ofLp_iff.mp
      fun i ↦ ((hY'.col p) i).brownianIntegrable_drift).2 T)
    (fun p s _ ↦ (forall_brownianIntegrable_ofLp_iff.mp
      fun i ↦ ((hZ p) i).brownianIntegrable_drift).2 s)
    (fun p s _ ↦ (hZ p).memLp_timeMeasure hW_cont s)
    (fun p ↦ (hY'.col p).memLp_timeMeasure hW_cont T)
  have hC_bnd (l : Fin d) := matrix_mulVec_sub_prod_bound (Y := Y) (Y' := Y')
    (M₁ := fun s ω ↦ spatialColJacobian (σ₁ (s : ℝ)) (X₁ s ω) l)
    (M₂ := fun s ω ↦ spatialColJacobian (σ₂ (s : ℝ)) (X₂ s ω) l)
    (aestronglyMeasurable_spatialColJacobian P hσ₁_meas hσ₁_c1 hX₁_pred l)
    (fun s hs ω ↦ hσ₁_bdd s ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩ (X₁ s ω) l)
    (fun p ↦ (forall_brownianIntegrable_ofLp_iff.mp
      fun i ↦ ((hY'.col p) i).brownianIntegrable_diff l).2 T)
    (fun p s _ ↦ (forall_brownianIntegrable_ofLp_iff.mp
      fun i ↦ ((hZ p) i).brownianIntegrable_diff l).2 s)
    (fun p s _ ↦ (hZ p).memLp_timeMeasure hW_cont s)
    (fun p ↦ (hY'.col p).memLp_timeMeasure hW_cont T)
  let eb (p : Fin m) := ∫ q, ‖matrixColVec ((spatialJacobian (b₁ (q.1 : ℝ)) (X₁ q.1 q.2) -
      spatialJacobian (b₂ (q.1 : ℝ)) (X₂ q.1 q.2)) * Y' q.1 q.2) p‖ ^ 2 ∂((timeMeasure T).prod P)
  let es (p : Fin m) := ∑ l : Fin d, ∫ q, ‖matrixColVec ((spatialColJacobian
      (σ₁ (q.1 : ℝ)) (X₁ q.1 q.2) l - spatialColJacobian (σ₂ (q.1 : ℝ)) (X₂ q.1 q.2) l) *
      Y' q.1 q.2) p‖ ^ 2 ∂((timeMeasure T).prod P)
  have hEb_sum : ∑ p : Fin m, eb p = E_b := hA_bnd.1
  have hEs_sum : ∑ p : Fin m, es p = E_σ :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ ↦ (hC_bnd l).1)
  have hd_le (p : Fin m) (s : ℝ≥0) (hs : s ≤ T) :
      ∑ l : Fin d, ∫ q, ‖WithLp.toLp 2 (spatialColJacobian (σ₁ (q.1 : ℝ)) (X₁ q.1 q.2) l *ᵥ
          (matrixColVec (Y q.1 q.2) p).ofLp) - WithLp.toLp 2 (spatialColJacobian
          (σ₂ (q.1 : ℝ)) (X₂ q.1 q.2) l *ᵥ (matrixColVec (Y' q.1 q.2) p).ofLp)‖ ^ 2
        ∂((timeMeasure s).prod P) ≤
        (2 * (d : ℝ) * L_σ ^ 2) * (∫ q, ‖Z p q.1 q.2‖ ^ 2 ∂((timeMeasure s).prod P)) +
          2 * es p := by
    refine (Finset.sum_le_sum fun l _ ↦ (hC_bnd l).2 p s hs).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]; dsimp only [Z, Pi.sub_apply, es]; ring
  have hZ_sum (s : ℝ≥0) : ∑ p : Fin m, ∫ q, ‖Z p q.1 q.2‖ ^ 2 ∂((timeMeasure s).prod P) =
      ∫ q, ‖Y q.1 q.2 - Y' q.1 q.2‖ ^ 2 ∂((timeMeasure s).prod P) := by
    have hint (p : Fin m) : Integrable (fun q : ℝ≥0 × Ω ↦ ‖Z p q.1 q.2‖ ^ 2)
        ((timeMeasure s).prod P) :=
      (memLp_two_iff_integrable_sq_norm
        ((hZ p).memLp_timeMeasure hW_cont s).aestronglyMeasurable).mp
        ((hZ p).memLp_timeMeasure hW_cont s)
    rw [← integral_finsetSum Finset.univ fun p _ ↦ hint p]
    exact integral_congr_ae (.of_forall fun q ↦
      (frobenius_norm_sub_sq_eq_sum_norm_matrixColVec_sub_sq _ _).symm)
  have hcol (p : Fin m) := vector_ito_prod_l2_bounds hW_cont (hZ p) (hA_bnd.2 p) (hd_le p)
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · have hint (p : Fin m) : Integrable (fun ω ↦ ‖Z p s ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm ((hZ p).memLp s).aestronglyMeasurable).mp ((hZ p).memLp s)
    calc ∫ ω, ‖Y s ω - Y' s ω‖ ^ 2 ∂P
        = ∑ p : Fin m, ∫ ω, ‖Z p s ω‖ ^ 2 ∂P := (integral_congr_ae (.of_forall fun ω ↦
            frobenius_norm_sub_sq_eq_sum_norm_matrixColVec_sub_sq _ _)).trans
            (integral_finsetSum Finset.univ fun p _ ↦ hint p)
      _ ≤ ∑ p : Fin m, (3 * (∫ ω, ‖matrixColVec (Y₀ ω) p - matrixColVec (Y₀' ω) p‖ ^ 2 ∂P) +
            3 * (T : ℝ) * (2 * eb p) + 3 * (d : ℝ) * (2 * es p) +
            (3 * (T : ℝ) * (2 * L_b ^ 2) + 3 * (d : ℝ) * (2 * (d : ℝ) * L_σ ^ 2)) *
              ∫ q, ‖Z p q.1 q.2‖ ^ 2 ∂((timeMeasure s).prod P)) :=
          Finset.sum_le_sum fun p _ ↦ (hcol p).1 s hs
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [sum_integral_col_sub_sq_init hY hW_cont hY', hEb_sum, hEs_sum, hZ_sum s]; ring
  · calc ∑ p : Fin m, ∫ ω, (sSup ((fun u ↦ ‖Z p u ω‖) '' Set.Icc 0 T)) ^ 2 ∂P
        ≤ ∑ p : Fin m, (3 * (∫ ω, ‖matrixColVec (Y₀ ω) p - matrixColVec (Y₀' ω) p‖ ^ 2 ∂P) +
            3 * (T : ℝ) * (2 * eb p) + 12 * (d : ℝ) * (2 * es p) +
            (3 * (T : ℝ) * (2 * L_b ^ 2) + 12 * (d : ℝ) * (2 * (d : ℝ) * L_σ ^ 2)) *
              ∫ q, ‖Z p q.1 q.2‖ ^ 2 ∂((timeMeasure T).prod P)) :=
          Finset.sum_le_sum fun p _ ↦ (hcol p).2
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [sum_integral_col_sub_sq_init hY hW_cont hY', hEb_sum, hEs_sum, hZ_sum T]; ring

private lemma matrix_sub_process_props [IsProbabilityMeasure P]
    {b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ₁ σ₂ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
    {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {Y Y' : ℝ≥0 → Ω → Matrix (Fin m) (Fin m) ℝ} {Y₀ Y₀' : Ω → Matrix (Fin m) (Fin m) ℝ}
    (hY : IsFirstVariationSDESolution ℱ W P hW b₁ σ₁ X₁ Y Y₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hY' : IsFirstVariationSDESolution ℱ W P hW b₂ σ₂ X₂ Y' Y₀') (T : ℝ≥0) :
    ContinuousOn (fun r : ℝ ↦ ∫ ω, ‖Y r.toNNReal ω - Y' r.toNNReal ω‖ ^ 2 ∂P)
        (Set.Icc 0 (T : ℝ)) ∧
      (∀ s ≤ T, Integrable (fun q : ℝ≥0 × Ω ↦ ‖Y q.1 q.2 - Y' q.1 q.2‖ ^ 2)
        ((timeMeasure s).prod P)) ∧
      Integrable (fun ω ↦ (sSup ((fun s ↦ ‖Y s ω - Y' s ω‖) '' Set.Icc 0 T)) ^ 2) P ∧
      ∫ ω, (sSup ((fun s ↦ ‖Y s ω - Y' s ω‖) '' Set.Icc 0 T)) ^ 2 ∂P ≤
        ∑ p : Fin m, ∫ ω, (sSup ((fun u ↦ ‖matrixColVec (Y u ω) p -
          matrixColVec (Y' u ω) p‖) '' Set.Icc 0 T)) ^ 2 ∂P := by
  have hZ (p : Fin m) := (hY.col p).sub hW_cont (hY'.col p)
  let Z_mat : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m × Fin m) :=
    fun s ω ↦ WithLp.toLp 2 fun ip : Fin m × Fin m ↦ Y s ω ip.1 ip.2 - Y' s ω ip.1 ip.2
  have hZ_mat : IsVectorMultiItoProcess ℱ W P hW Z_mat
      (fun ω ↦ WithLp.toLp 2 fun ip : Fin m × Fin m ↦ Y₀ ω ip.1 ip.2 - Y₀' ω ip.1 ip.2)
      (fun s ω ↦ WithLp.toLp 2 fun ip : Fin m × Fin m ↦
        (spatialJacobian (b₁ (s : ℝ)) (X₁ s ω) *ᵥ (matrixColVec (Y s ω) ip.2).ofLp) ip.1 -
          (spatialJacobian (b₂ (s : ℝ)) (X₂ s ω) *ᵥ (matrixColVec (Y' s ω) ip.2).ofLp) ip.1)
      (fun l s ω ↦ WithLp.toLp 2 fun ip : Fin m × Fin m ↦
        (spatialColJacobian (σ₁ (s : ℝ)) (X₁ s ω) l *ᵥ (matrixColVec (Y s ω) ip.2).ofLp) ip.1 -
          (spatialColJacobian (σ₂ (s : ℝ)) (X₂ s ω) l *ᵥ
            (matrixColVec (Y' s ω) ip.2).ofLp) ip.1) := fun ip ↦ (hZ ip.2) ip.1
  have hnorm_eq (s : ℝ≥0) (ω : Ω) : ‖Y s ω - Y' s ω‖ = ‖Z_mat s ω‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (Z_mat s ω))]
    congr 1; rw [frobenius_norm_sq_eq_sum_norm_matrixColVec_sq, sum_norm_matrixColVec_sq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by
      simp [Z_mat, Real.norm_eq_abs, sq_abs]
  have hcont : ContinuousOn (fun r : ℝ ↦ ∫ ω, ‖Y r.toNNReal ω - Y' r.toNNReal ω‖ ^ 2 ∂P)
      (Set.Icc 0 (T : ℝ)) := by
    simp_rw [hnorm_eq]; exact (hZ_mat.continuous_integral_norm_sq hW_cont).continuousOn
  have hint (s : ℝ≥0) (_ : s ≤ T) :
      Integrable (fun q : ℝ≥0 × Ω ↦ ‖Y q.1 q.2 - Y' q.1 q.2‖ ^ 2) ((timeMeasure s).prod P) := by
    simp_rw [hnorm_eq]
    exact (memLp_two_iff_integrable_sq_norm
      (hZ_mat.memLp_timeMeasure hW_cont s).aestronglyMeasurable).mp
      (hZ_mat.memLp_timeMeasure hW_cont s)
  have hS_mat_int : Integrable (fun ω ↦
      (sSup ((fun s ↦ ‖Y s ω - Y' s ω‖) '' Set.Icc 0 T)) ^ 2) P := by
    simp_rw [hnorm_eq]; exact (hZ_mat.memLp_sSup_norm_Icc hW_cont T).integrable_sq
  let S_mat (ω : Ω) := sSup ((fun s ↦ ‖Y s ω - Y' s ω‖) '' Set.Icc 0 T)
  let S_col (p : Fin m) (ω : Ω) :=
    sSup ((fun s ↦ ‖matrixColVec (Y s ω) p - matrixColVec (Y' s ω) p‖) '' Set.Icc 0 T)
  have hpw_le : ∀ᵐ ω ∂P, (S_mat ω) ^ 2 ≤ ∑ p : Fin m, (S_col p ω) ^ 2 := by
    filter_upwards [hZ_mat.ae_continuous, ae_all_iff.mpr fun p : Fin m ↦ (hZ p).ae_continuous]
      with ω hω hωp
    have hsup_le : S_mat ω ≤ Real.sqrt (∑ p : Fin m, (S_col p ω) ^ 2) := by
      refine csSup_le ⟨‖Y 0 ω - Y' 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_; rintro _ ⟨s, hs, rfl⟩
      change ‖Y s ω - Y' s ω‖ ≤ _
      rw [← Real.sqrt_sq (norm_nonneg (Y s ω - Y' s ω)),
        frobenius_norm_sub_sq_eq_sum_norm_matrixColVec_sub_sq]
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (le_csSup (isCompact_Icc.image (hωp p).norm).bddAbove ⟨s, hs, rfl⟩) 2)
    have hnn_mat : 0 ≤ S_mat ω := by
      rw [show S_mat ω = sSup ((fun s ↦ ‖Z_mat s ω‖) '' Set.Icc 0 T) by
        simp only [S_mat, hnorm_eq]]
      exact (norm_nonneg (Z_mat 0 ω)).trans
        (le_csSup (isCompact_Icc.image hω.norm).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    exact (pow_le_pow_left₀ hnn_mat hsup_le 2).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  exact ⟨hcont, hint, hS_mat_int, (integral_mono_ae hS_mat_int
    (integrable_finsetSum Finset.univ fun p _ ↦
      ((hZ p).memLp_sSup_norm_Icc hW_cont T).integrable_sq) hpw_le).trans_eq
    (integral_finsetSum Finset.univ fun p _ ↦
      ((hZ p).memLp_sSup_norm_Icc hW_cont T).integrable_sq)⟩

/-- **Pointwise $L^2$ perturbation Grönwall bound** comparing first variation solutions `Y` along
`(b₁, σ₁, X₁)` and `Y'` along `(b₂, σ₂, X₂)` when `(b₁, σ₁)` is time-measurable, spatially `C¹`
with bounded Jacobians on `[0, T]`, and `X₁` is strongly predictable. -/
theorem IsFirstVariationSDESolution.perturbation_integral_norm_sq_le_on [IsProbabilityMeasure P]
    {b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ₁ σ₂ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
    {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {Y Y' : ℝ≥0 → Ω → Matrix (Fin m) (Fin m) ℝ} {Y₀ Y₀' : Ω → Matrix (Fin m) (Fin m) ℝ}
    (hY : IsFirstVariationSDESolution ℱ W P hW b₁ σ₁ X₁ Y Y₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hY' : IsFirstVariationSDESolution ℱ W P hW b₂ σ₂ X₂ Y' Y₀')
    (hX₁_pred : IsStronglyPredictable ℱ X₁) {T : ℝ≥0} {L_b L_σ : ℝ}
    (hb₁_bdd : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x, ‖spatialJacobian (b₁ t) x‖ ≤ L_b)
    (hσ₁_bdd : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x, ∀ l : Fin d,
      ‖spatialColJacobian (σ₁ t) x l‖ ≤ L_σ)
    (hb₁_meas : ∀ x, Measurable (fun t ↦ b₁ t x))
    (hb₁_c1 : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ContDiff ℝ 1 (b₁ t))
    (hσ₁_meas : ∀ x, Measurable (fun t ↦ σ₁ t x))
    (hσ₁_c1 : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ l : Fin d,
      ContDiff ℝ 1 (fun y ↦ matrixColVec (σ₁ t y) l)) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖Y t ω - Y' t ω‖ ^ 2 ∂P ≤
      (3 * (∫ ω, ‖Y₀ ω - Y₀' ω‖ ^ 2 ∂P) +
        6 * (T : ℝ) * (∫ q, ‖(spatialJacobian (b₁ (q.1 : ℝ)) (X₁ q.1 q.2) -
            spatialJacobian (b₂ (q.1 : ℝ)) (X₂ q.1 q.2)) * Y' q.1 q.2‖ ^ 2
          ∂((timeMeasure T).prod P)) +
        6 * (d : ℝ) * ∑ l : Fin d,
          ∫ q, ‖(spatialColJacobian (σ₁ (q.1 : ℝ)) (X₁ q.1 q.2) l -
              spatialColJacobian (σ₂ (q.1 : ℝ)) (X₂ q.1 q.2) l) * Y' q.1 q.2‖ ^ 2
            ∂((timeMeasure T).prod P)) *
        Real.exp ((6 * (T : ℝ) * L_b ^ 2 + 6 * (d : ℝ) ^ 2 * L_σ ^ 2) * (t : ℝ)) :=
  have hp := matrix_sub_process_props hY hW_cont hY' T
  gronwall_timeMeasure_prod (f := fun s ω ↦ ‖Y s ω - Y' s ω‖ ^ 2)
    (K := 6 * (T : ℝ) * L_b ^ 2 + 6 * (d : ℝ) ^ 2 * L_σ ^ 2) (by positivity) hp.1 hp.2.1
    ((firstVariation_perturbation_sum_l2_bounds hY hW_cont hY' hX₁_pred
      hb₁_bdd hσ₁_bdd hb₁_meas hb₁_c1 hσ₁_meas hσ₁_c1).1) t ht

/-- **Maximal $L^2$ perturbation Grönwall bound** on `[0, T]` comparing first variation solutions
`Y` along `(b₁, σ₁, X₁)` and `Y'` along `(b₂, σ₂, X₂)` in running Frobenius supremum norm. -/
theorem IsFirstVariationSDESolution.perturbation_integral_sq_sSup_norm_le_on
    [IsProbabilityMeasure P]
    {b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ₁ σ₂ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
    {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {Y Y' : ℝ≥0 → Ω → Matrix (Fin m) (Fin m) ℝ} {Y₀ Y₀' : Ω → Matrix (Fin m) (Fin m) ℝ}
    (hY : IsFirstVariationSDESolution ℱ W P hW b₁ σ₁ X₁ Y Y₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hY' : IsFirstVariationSDESolution ℱ W P hW b₂ σ₂ X₂ Y' Y₀')
    (hX₁_pred : IsStronglyPredictable ℱ X₁) {T : ℝ≥0} {L_b L_σ : ℝ}
    (hb₁_bdd : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x, ‖spatialJacobian (b₁ t) x‖ ≤ L_b)
    (hσ₁_bdd : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x, ∀ l : Fin d,
      ‖spatialColJacobian (σ₁ t) x l‖ ≤ L_σ)
    (hb₁_meas : ∀ x, Measurable (fun t ↦ b₁ t x))
    (hb₁_c1 : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ContDiff ℝ 1 (b₁ t))
    (hσ₁_meas : ∀ x, Measurable (fun t ↦ σ₁ t x))
    (hσ₁_c1 : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ l : Fin d,
      ContDiff ℝ 1 (fun y ↦ matrixColVec (σ₁ t y) l)) :
    let K : ℝ := 6 * (T : ℝ) * L_b ^ 2 + 6 * (d : ℝ) ^ 2 * L_σ ^ 2
    let M : ℝ := 6 * (T : ℝ) * L_b ^ 2 + 24 * (d : ℝ) ^ 2 * L_σ ^ 2
    ∫ ω, (sSup ((fun s ↦ ‖Y s ω - Y' s ω‖) '' Set.Icc 0 T)) ^ 2 ∂P ≤
      (3 * (∫ ω, ‖Y₀ ω - Y₀' ω‖ ^ 2 ∂P) +
        6 * (T : ℝ) * (∫ q, ‖(spatialJacobian (b₁ (q.1 : ℝ)) (X₁ q.1 q.2) -
            spatialJacobian (b₂ (q.1 : ℝ)) (X₂ q.1 q.2)) * Y' q.1 q.2‖ ^ 2
          ∂((timeMeasure T).prod P)) +
        24 * (d : ℝ) * ∑ l : Fin d,
          ∫ q, ‖(spatialColJacobian (σ₁ (q.1 : ℝ)) (X₁ q.1 q.2) l -
              spatialColJacobian (σ₂ (q.1 : ℝ)) (X₂ q.1 q.2) l) * Y' q.1 q.2‖ ^ 2
            ∂((timeMeasure T).prod P)) *
        (1 + M * (T : ℝ) * Real.exp (K * (T : ℝ))) := by
  intro K M
  have hp := matrix_sub_process_props hY hW_cont hY' T
  have h1 := hp.2.2.2
  have h2 := (firstVariation_perturbation_sum_l2_bounds hY hW_cont hY' hX₁_pred
    hb₁_bdd hσ₁_bdd hb₁_meas hb₁_c1 hσ₁_meas hσ₁_c1).2
  let E_sup : ℝ := 3 * (∫ ω, ‖Y₀ ω - Y₀' ω‖ ^ 2 ∂P) +
    6 * (T : ℝ) * (∫ q, ‖(spatialJacobian (b₁ (q.1 : ℝ)) (X₁ q.1 q.2) -
        spatialJacobian (b₂ (q.1 : ℝ)) (X₂ q.1 q.2)) * Y' q.1 q.2‖ ^ 2
      ∂((timeMeasure T).prod P)) +
    24 * (d : ℝ) * ∑ l : Fin d,
      ∫ q, ‖(spatialColJacobian (σ₁ (q.1 : ℝ)) (X₁ q.1 q.2) l -
          spatialColJacobian (σ₂ (q.1 : ℝ)) (X₂ q.1 q.2) l) * Y' q.1 q.2‖ ^ 2
        ∂((timeMeasure T).prod P)
  have hK_nn : 0 ≤ K := by positivity
  have hM_nn : 0 ≤ M := by positivity
  have hsum_nn : 0 ≤ ∑ l : Fin d, ∫ q, ‖(spatialColJacobian (σ₁ (q.1 : ℝ)) (X₁ q.1 q.2) l -
      spatialColJacobian (σ₂ (q.1 : ℝ)) (X₂ q.1 q.2) l) * Y' q.1 q.2‖ ^ 2
      ∂((timeMeasure T).prod P) := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hEsup_nn : 0 ≤ E_sup := add_nonneg (add_nonneg
    (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)))
    (mul_nonneg (by positivity) hsum_nn)
  have hZ_tm := hp.2.1 T le_rfl
  have hprod_le : ∫ q, ‖Y q.1 q.2 - Y' q.1 q.2‖ ^ 2 ∂((timeMeasure T).prod P) ≤
      E_sup * Real.exp (K * (T : ℝ)) * (T : ℝ) := by
    rw [integral_prod _ hZ_tm]
    calc ∫ s, (∫ ω, ‖Y s ω - Y' s ω‖ ^ 2 ∂P) ∂(timeMeasure T)
        ≤ ∫ _s, E_sup * Real.exp (K * (T : ℝ)) ∂(timeMeasure T) := by
          refine integral_mono_ae hZ_tm.integral_prod_left (integrable_const _) ?_
          rw [timeMeasure_eq_nnvolume_restrict]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hgr := hY.perturbation_integral_norm_sq_le_on hW_cont hY' hX₁_pred
            hb₁_bdd hσ₁_bdd hb₁_meas hb₁_c1 hσ₁_meas hσ₁_c1 hs.2
          have hexp := Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) hK_nn)
          exact hgr.trans (mul_le_mul (by dsimp only [E_sup]; nlinarith)
            hexp (Real.exp_pos _).le hEsup_nn)
      _ = E_sup * Real.exp (K * (T : ℝ)) * (T : ℝ) := by
          rw [integral_const, smul_eq_mul, Measure.real, timeMeasure_univ,
            ENNReal.coe_toReal, mul_comm]
  have hmul := mul_le_mul_of_nonneg_left hprod_le hM_nn
  dsimp only [E_sup, M] at h1 h2 hmul ⊢; nlinarith

end FirstVariationStability

end FirstVariationSDE

/-! ### 3. Domain-Authentic Positive and Sharpness Witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius

/-- **Positive bilinear Hessian witness** in $\mathbb{R}^2$: for the quadratic map
$f(x_0, x_1) = (x_0 x_1, x_0^2)$ at $x = 0$, evaluating `hessianBilinearApply` on
non-identity direction matrices `Y₁, Y₂ : Matrix (Fin 2) (Fin 2) ℝ` yields a nonzero
third-order tensor satisfying the `tensorContractVec` contraction identity. -/
theorem exists_nontrivial_hessianBilinearApply_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Y₁ Y₂ : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      Y₁ ≠ 1 ∧ Y₂ ≠ 1 ∧ Y₁ ≠ Y₂ ∧
        hessianBilinearApply (spatialHessian f 0) Y₁ Y₂ ≠ 0 ∧
        tensorContractVec (hessianBilinearApply (spatialHessian f 0) Y₁ Y₂) v =
          Matrix.of fun i p ↦ (Y₁ᵀ *ᵥ (spatialHessian f 0 i *ᵥ (Y₂ *ᵥ v.ofLp))) p := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![x.ofLp 0 * x.ofLp 1, (x.ofLp 0) ^ 2]
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  have hfderiv (x : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ f x = e.comp (ContinuousLinearMap.pi
        (Fin.cons ((x.ofLp 1) • p₀ + (x.ofLp 0) • p₁)
          (Fin.cons ((2 * x.ofLp 0) • p₀) finZeroElim))) := by
    refine (e.hasFDerivAt.comp x (hasFDerivAt_pi.mpr fun i ↦ ?_)).fderiv
    fin_cases i
    · exact (p₀.hasFDerivAt.mul p₁.hasFDerivAt).congr_fderiv
        (by ext h; simp [p₀, p₁]; ring)
    · refine ((p₀.hasFDerivAt.pow 2).congr_of_eventuallyEq
        (.of_forall fun y ↦ by simp [p₀])).congr_fderiv ?_
      ext h; simp [p₀]
  have hcol0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (fderiv ℝ f y (EuclideanSpace.single (0 : Fin 2) 1)).ofLp 0) = fun y ↦ p₁ y := by
    ext y; rw [hfderiv y]
    simp [e, p₀, p₁, EuclideanSpace.single]
  have h00 : spatialHessian f 0 0 0 0 = 0 := by
    rw [spatialHessian_apply, hcol0, p₁.fderiv]
    simp [p₁, EuclideanSpace.single]
  have h01 : spatialHessian f 0 0 0 1 = 1 := by
    rw [spatialHessian_apply, hcol0, p₁.fderiv]
    simp [p₁, EuclideanSpace.single]
  let Y₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 1]
  let Y₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  refine ⟨f, Y₁, Y₂, v, ?_, ?_, ?_, ?_, tensorContractVec_hessianBilinearApply _ _ _ _⟩
  · intro h
    have h01' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    simp [Y₁] at h01'
  · intro h
    have h10' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) h
    simp [Y₂] at h10'
  · intro h
    have h01' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    simp [Y₁, Y₂] at h01'
  · intro h
    have h000 := congrArg (fun T : SpatialHessianTensor 2 ↦ T 0 0 0) h
    rw [hessianBilinearApply_apply] at h000
    simp only [Fin.sum_univ_two, Fin.isValue] at h000
    rw [h00, h01] at h000
    simp only [Y₁, Y₂, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add, mul_one] at h000
    exact one_ne_zero h000

/-- **Sharpness witness (unbounded-Jacobian non-uniqueness)**: when the uniform spatial Jacobian
bound on `[0, 1]` is dropped, `IsFirstVariationSDESolution` uniqueness fails on
`MultiWienerSpace (Fin 1)`. With $b(t, x) = (\mathbf{1}_{t > 0} \cdot 2/t)\,x$, $\sigma \equiv 0$,
and $X \equiv 0$, both $Y^{(1)}_t \equiv 0$ and $Y^{(2)}_t = (t^2)$ are strong $L^2$ first
variation solutions starting at $Y_0 = 0$, yet `¬ (Y₁ ≡ᵐ[P] Y₂)` and $\partial_x b$ fails to
be uniformly bounded on $[0, 1]$. -/
theorem exists_firstVariationSDESolution_nonuniqueness_fin_one :
    let ℱ := multiWienerFiltration (Fin 1)
    let W := multiWienerCoord (κ := Fin 1)
    let P := multiWienerMeasure (Fin 1)
    let hW := fun k : Fin 1 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1) k
    let b : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t x ↦ (if t ≤ 0 then 0 else 2 / t) • x
    let σ : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
    let X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    ∃ Y₁ Y₂ : ℝ≥0 → MultiWienerSpace (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ,
      IsTimeDependentItoSDESolution ℱ W P hW b σ X 0 ∧
      IsFirstVariationSDESolution ℱ W P hW b σ X Y₁ 0 ∧
      IsFirstVariationSDESolution ℱ W P hW b σ X Y₂ 0 ∧
      ¬ (Y₁ ≡ᵐ[P] Y₂) ∧
      ¬ ∃ L_b : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖spatialJacobian (b t) x‖ ≤ L_b := by
  intro ℱ W P hW b σ X
  let Y₁ : ℝ≥0 → MultiWienerSpace (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
  let Y₂ : ℝ≥0 → MultiWienerSpace (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun t _ ↦ !![(t : ℝ) ^ 2]
  have hW_cont : ∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  have hI0 : (hW 0).itoIntegral (fun _ _ ↦ (0 : ℝ)) ≡ᵐ[P] 0 :=
    (hW 0).itoIntegral_zero_indist (hW_cont 0)
  have hb0 : BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, memLp_const 0⟩
  have hjac (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
      spatialJacobian (b t) x = !![if t ≤ 0 then 0 else 2 / t] := by
    rw [show b t = fun y ↦ WithLp.toLp 2 (!![if t ≤ 0 then 0 else 2 / t] *ᵥ y.ofLp) by
      ext y i; fin_cases i; by_cases ht : t ≤ 0 <;> simp [b, ht, Matrix.mulVec, dotProduct]]
    exact spatialJacobian_linear _ x
  have hX_sol : IsTimeDependentItoSDESolution ℱ W P hW b σ X 0 := by
    intro i; fin_cases i; rw [isMultiItoProcess_iff]
    refine ⟨stronglyMeasurable_zero, memLp_const 0,
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ continuous_const),
      .of_forall (fun _ ↦ continuous_const), fun _ ↦ memLp_const 0,
      (show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦ (b (s : ℝ) (X s ω)).ofLp 0) = 0 by
        ext s ω; simp [b, X]) ▸ hb0,
      fun j ↦ by fin_cases j; exact (show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦
        (matrixColVec (σ (s : ℝ) (X s ω)) 0).ofLp 0) = 0 by ext s ω; simp [σ]) ▸ hb0,
      fun t ↦ (hI0.ae_eq_eval t).mono fun ω hω ↦ by simp [X, b, σ, hω]⟩
  have hY₁_sol : IsFirstVariationSDESolution ℱ W P hW b σ X Y₁ 0 := by
    intro p i; fin_cases p; fin_cases i; rw [isMultiItoProcess_iff]
    refine ⟨stronglyMeasurable_zero, memLp_const 0,
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ continuous_const),
      .of_forall (fun _ ↦ continuous_const), fun _ ↦ memLp_const 0,
      (show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦
          (spatialJacobian (b (s : ℝ)) (X s ω) *ᵥ (matrixColVec (Y₁ s ω) 0).ofLp) 0) = 0 by
        ext s ω; simp [Y₁, Matrix.mulVec]) ▸ hb0,
      fun j ↦ by fin_cases j; exact (show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦
        (spatialColJacobian (σ (s : ℝ)) (X s ω) 0 *ᵥ
          (matrixColVec (Y₁ s ω) 0).ofLp) 0) = 0 by ext s ω; simp [σ, Matrix.mulVec]) ▸ hb0,
      fun t ↦ (hI0.ae_eq_eval t).mono fun ω hω ↦ by simp [Y₁, σ, Matrix.mulVec, hω]⟩
  have hY₂_sol : IsFirstVariationSDESolution ℱ W P hW b σ X Y₂ 0 := by
    intro p i; fin_cases p; fin_cases i; rw [isMultiItoProcess_iff]
    have hdrift_eq (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) :
        (spatialJacobian (b (s : ℝ)) (X s ω) *ᵥ (matrixColVec (Y₂ s ω) 0).ofLp) 0 =
          2 * (s : ℝ) := by
      rw [hjac]; simp only [Y₂, matrixColVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero]
      by_cases hs0 : (s : ℝ) ≤ 0
      · have hs : (s : ℝ) = 0 := le_antisymm hs0 s.coe_nonneg
        simp [hs]
      · simp only [hs0, ↓reduceIte]; have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt (lt_of_not_ge hs0)
        field_simp
    have hbi_drift : BrownianIntegrable ℱ P (fun (s : ℝ≥0) _ ↦ 2 * (s : ℝ)) :=
      brownianIntegrable_of_local_bound
        (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
          fun _ ↦ continuous_const.mul NNReal.continuous_coe)
        fun T ↦ ⟨2 * (T : ℝ), fun t ht _ ↦ by rw [abs_of_nonneg (by positivity)]; gcongr⟩
    refine ⟨stronglyMeasurable_zero, memLp_const 0,
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ NNReal.continuous_coe.pow 2),
      .of_forall (fun _ ↦ NNReal.continuous_coe.pow 2), fun _ ↦ memLp_const _,
      (show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦ (spatialJacobian (b (s : ℝ)) (X s ω) *ᵥ
          (matrixColVec (Y₂ s ω) 0).ofLp) 0) = fun (s : ℝ≥0) _ ↦ 2 * (s : ℝ) by
        ext s ω; exact hdrift_eq s ω) ▸ hbi_drift,
      fun j ↦ by fin_cases j; exact (show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦
        (spatialColJacobian (σ (s : ℝ)) (X s ω) 0 *ᵥ
          (matrixColVec (Y₂ s ω) 0).ofLp) 0) = 0 by ext s ω; simp [σ, Matrix.mulVec]) ▸ hb0,
      fun t ↦ (hI0.ae_eq_eval t).mono fun ω hω ↦ ?_⟩
    have hI : ∫ s in Set.Ioc 0 t, (spatialJacobian (b (s : ℝ)) (X s ω) *ᵥ
        (matrixColVec (Y₂ s ω) 0).ofLp) 0 ∂nnvolume = (t : ℝ) ^ 2 := by
      simp_rw [hdrift_eq]; rw [integral_const_mul,
        show (fun s : ℝ≥0 ↦ (s : ℝ)) = fun s : ℝ≥0 ↦ (s : ℝ) ^ 1 by ext s; simp,
        setIntegral_Ioc_coe_pow_nnvolume t 1]
      ring
    have hsum : ∑ l : Fin 1, (hW l).itoIntegral (fun s ω' ↦
        (WithLp.toLp 2 (spatialColJacobian (σ (s : ℝ)) (X s ω') l *ᵥ
          (matrixColVec (Y₂ s ω') 0).ofLp)).ofLp 0) t ω = 0 := by
      rw [Fin.sum_univ_one]
      simpa only [σ, spatialColJacobian_const, Matrix.zero_mulVec, WithLp.ofLp_toLp,
        Pi.zero_apply] using hω
    change (Y₂ t ω 0 0) = (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 +
      (∫ s in Set.Ioc 0 t, (spatialJacobian (b (s : ℝ)) (X s ω) *ᵥ
        (matrixColVec (Y₂ s ω) 0).ofLp) 0 ∂nnvolume) + ∑ l : Fin 1, (hW l).itoIntegral
        (fun s ω' ↦ (WithLp.toLp 2 (spatialColJacobian (σ (s : ℝ)) (X s ω') l *ᵥ
          (matrixColVec (Y₂ s ω') 0).ofLp)).ofLp 0) t ω
    rw [Matrix.zero_apply, zero_add, hI, hsum, add_zero]; rfl
  refine ⟨Y₁, Y₂, hX_sol, hY₁_sol, hY₂_sol, fun hind ↦ ?_, fun ⟨L_b, hL⟩ ↦ ?_⟩
  · obtain ⟨ω, hω⟩ := (hind.ae_eq_eval 1).exists
    have h0 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hω; simp [Y₁, Y₂] at h0
  · obtain ⟨N, hN⟩ := exists_nat_gt (L_b / 2)
    let t : ℝ := 1 / (N + 1 : ℝ)
    have ht_pos : 0 < t := by positivity
    have hle := hL t
      ⟨ht_pos.le, div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ N + 1) (by positivity)⟩ 0
    rw [hjac, ← Real.sqrt_sq (norm_nonneg _), frobenius_norm_sq_eq_sum_norm_matrixColVec_sq,
      sum_norm_matrixColVec_sq] at hle
    have hnot : ¬ t ≤ 0 := not_le.mpr ht_pos
    simp only [Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, hnot,
      ↓reduceIte, Real.sqrt_sq (div_pos two_pos ht_pos).le] at hle
    have hdiv : 2 / t = 2 * (N + 1 : ℝ) := by dsimp only [t]; field_simp
    linarith

end Witnesses

end ProbabilityTheory

end
end
