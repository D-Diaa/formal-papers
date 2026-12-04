module

public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.Diffeomorph
public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.Pullback
public import PaperLib.NumericalAnalysis.FiniteDifference.EquidistributedMesh.OneDim

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Variable-Diffusion Harmonic Grid Generation and Separable Decoupling

This module develops the multidimensional variable-diffusion (harmonic / Winslow-type) grid
generation operator $\nabla_{\boldsymbol{\xi}} \cdot (\mathbf{P}_g(\mathbf{x})
\nabla_{\boldsymbol{\xi}} \mathbf{x}) = \mathbf{0}$ with scalar inverse-weight diffusion tensor
$\mathbf{P}_g(\mathbf{x}) = g(\mathbf{x})^{-1} I_n$:

1. **Scalar inverse-weight diffusion tensor and harmonic grid operator**
   (`\label{def:equidist-harmonic-pde}`): `invWeightTensor`, coordinate directional derivative
   `coordLineDeriv`, `harmonicGridResidual`, agreement with `Curvilinear.divergence` on
   differentiable fluxes, separable weights/maps (`separableWeight`, `separableMap`), product
   boxes (`closedBox`, `openBox`), and the multidimensional `separableEquidistMap` and
   `separableEquidistCoord`.
2. **One-dimensional ODE reduction** (`\label{thm:equidist-1d-ode-reduction}`): for `n = 1`,
   `harmonicGridResidual` and the `invWeightTensor` divergence coincide identically with
   `(d/dξ)((g ∘ x)⁻¹ dx/dξ)`, vanishing on `(0, 1)` for `equidistPhysMap`.
3. **Separable decoupling and multidimensional $C^1$ diffeomorphisms**
   (`\label{thm:equidist-separable-decoupling}`): off-diagonal partial derivatives vanish,
   `harmonicGridResidual` factors as `(∏_{m ≠ k} (gs m (φ m (ξ m)))⁻¹)` times the 1D harmonic
   residual, and `separableEquidistMap` maps `[0, 1]^n ↔ ∏ [a_i, b_i]` and
   `(0, 1)^n ↔ ∏ (a_i, b_i)` bijectively, is $C^1$ with $C^1$ inverse on `(0, 1)^n`, solves the
   harmonic grid system everywhere on `(0, 1)^n`, and has diagonal Jacobian matrix with strictly
   positive determinant.
4. **Non-vacuity and non-separable harmonic sharpness witnesses**: 2D polynomial-weight separable
   equidistribution map on `[0, 1]^2` and the smooth harmonic map
   `H(ξ₁, ξ₂) = ((ξ₁ - 1/2)² - (ξ₂ - 1/2)², 2(ξ₁ - 1/2)(ξ₂ - 1/2))` solving the constant-weight
   harmonic system everywhere while failing injectivity on `(0, 1)^2`.

## Main declarations

* `PaperLib.NumericalAnalysis.invWeightTensor`, `PaperLib.NumericalAnalysis.coordLineDeriv`,
  `PaperLib.NumericalAnalysis.harmonicGridResidual`,
  `PaperLib.NumericalAnalysis.harmonicGridResidual_eq_curvilinear_divergence`.
* `PaperLib.NumericalAnalysis.separableWeight`, `PaperLib.NumericalAnalysis.separableMap`,
  `PaperLib.NumericalAnalysis.closedBox`, `PaperLib.NumericalAnalysis.openBox`,
  `PaperLib.NumericalAnalysis.separableEquidistMap`,
  `PaperLib.NumericalAnalysis.separableEquidistCoord`.
* `PaperLib.NumericalAnalysis.harmonicGridResidual_fin1`,
  `PaperLib.NumericalAnalysis.harmonicGridResidual_equidistPhysMap_fin1`.
* `PaperLib.NumericalAnalysis.harmonicGridResidual_separable`,
  `PaperLib.NumericalAnalysis.harmonicGridResidual_separable_eq_zero_iff`,
  `PaperLib.NumericalAnalysis.bijOn_separableEquidistMap_closedBox`,
  `PaperLib.NumericalAnalysis.bijOn_separableEquidistMap_openBox`,
  `PaperLib.NumericalAnalysis.contDiffAt_separableEquidistMap`,
  `PaperLib.NumericalAnalysis.contDiffAt_separableEquidistCoord`,
  `PaperLib.NumericalAnalysis.harmonicGridResidual_separableEquidistMap`,
  `PaperLib.NumericalAnalysis.jacobianMatrix_separableEquidistMap`,
  `PaperLib.NumericalAnalysis.jacobianDet_separableEquidistMap`,
  `PaperLib.NumericalAnalysis.jacobianDet_separableEquidistMap_pos`.
* `PaperLib.NumericalAnalysis.separableEquidistMap_one_add_sq_2d`,
  `PaperLib.NumericalAnalysis.planarFoldHarmonicMap`,
  `PaperLib.NumericalAnalysis.harmonic_and_not_injOn_planarFoldHarmonicMap`.

## References

* Alan M. Winslow, *Numerical solution of the quasilinear Poisson equation in a nonuniform
  triangle mesh*, Journal of Computational Physics, 1966.
  DOI: `10.1016/0021-9991(66)90001-5`.
* Weizhang Huang and Robert D. Russell, *Adaptive Moving Mesh Methods*, Applied Mathematical
  Sciences 174, Springer, 2010. DOI: `10.1007/978-1-4419-7916-2`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Matrix Topology

namespace PaperLib.NumericalAnalysis

/-! ### 1. Scalar Inverse-Weight Diffusion Tensor and Harmonic Grid Operator -/

section HarmonicOperator

/-- Scalar inverse-weight diffusion tensor `P_g(x) = g(x)⁻¹ • I_n`. -/
@[expose] noncomputable def invWeightTensor {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (g x)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem invWeightTensor_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    invWeightTensor g x = (g x)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

@[simp, grind =]
theorem invWeightTensor_apply {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    invWeightTensor g x i j = if i = j then (g x)⁻¹ else 0 := by
  simp [invWeightTensor_def, Matrix.one_apply]

@[simp]
theorem invWeightTensor_mulVec {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (v : Fin n → ℝ) :
    invWeightTensor g x *ᵥ v = (g x)⁻¹ • v := by
  rw [invWeightTensor_def, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Coordinate directional derivative along the `j`-th standard basis vector `e_j` at `ξ`. -/
@[expose] noncomputable def coordLineDeriv {n : ℕ} (j : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  deriv (fun t : ℝ ↦ f (ξ + t • EuclideanSpace.single j 1)) 0

theorem coordLineDeriv_def {n : ℕ} (j : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    coordLineDeriv j f ξ = deriv (fun t : ℝ ↦ f (ξ + t • EuclideanSpace.single j 1)) 0 := rfl

/-- When `f` is Fréchet differentiable at `ξ`, `coordLineDeriv j f ξ` coincides with
`Curvilinear.partialDeriv j f ξ`. -/
theorem coordLineDeriv_eq_partialDeriv {n : ℕ} (j : Fin n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f ξ) :
    coordLineDeriv j f ξ = Curvilinear.partialDeriv j f ξ := by
  have hline : HasDerivAt (fun t : ℝ ↦ ξ + t • EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add ξ
  have hf0 : DifferentiableAt ℝ f (ξ + (0 : ℝ) • EuclideanSpace.single j 1) := by
    simpa using hf
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (ξ + t • EuclideanSpace.single j 1))
      (fderiv ℝ f ξ (EuclideanSpace.single j 1)) 0 := by
    convert hf0.hasFDerivAt.comp_hasDerivAt 0 hline <;> simp
  rw [coordLineDeriv_def, hcomp.deriv, Curvilinear.partialDeriv_eq_fderiv]

/-- The `k`-th component of the variable-diffusion harmonic grid residual
`R_{g,x}^{(k)}(ξ) = ∑_j ∂_j (g(x(ξ))⁻¹ * ∂_j x_k(ξ))`. -/
@[expose] noncomputable def harmonicGridResidual {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, coordLineDeriv j (fun η ↦ (g (x η))⁻¹ * coordLineDeriv j (fun ζ ↦ x ζ k) η) ξ

theorem harmonicGridResidual_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    harmonicGridResidual g x k ξ =
      ∑ j : Fin n,
        coordLineDeriv j (fun η ↦ (g (x η))⁻¹ * coordLineDeriv j (fun ζ ↦ x ζ k) η) ξ := rfl

private theorem coordLineDeriv_congr_eventuallyEq {n : ℕ} (j : Fin n)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : EuclideanSpace ℝ (Fin n)}
    (h : f₁ =ᶠ[𝓝 ξ] f₂) :
    coordLineDeriv j f₁ ξ = coordLineDeriv j f₂ ξ := by
  have hcont : ContinuousAt (fun t : ℝ ↦ ξ + t • EuclideanSpace.single j 1) 0 := by fun_prop
  have htend : Tendsto (fun t : ℝ ↦ ξ + t • EuclideanSpace.single j 1) (𝓝 0) (𝓝 ξ) := by
    simpa using hcont.tendsto
  have hev : (fun t : ℝ ↦ f₁ (ξ + t • EuclideanSpace.single j 1)) =ᶠ[𝓝 0]
      fun t : ℝ ↦ f₂ (ξ + t • EuclideanSpace.single j 1) := h.comp_tendsto htend
  rw [coordLineDeriv_def, coordLineDeriv_def]
  exact hev.deriv_eq

/-- On maps with locally differentiable coordinate `x_k` and differentiable fluxes,
`harmonicGridResidual` equals `Curvilinear.divergence` of `(invWeightTensor g (x η)) *ᵥ ∇ x_k`. -/
theorem harmonicGridResidual_eq_curvilinear_divergence {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {k : Fin n}
    {ξ : EuclideanSpace ℝ (Fin n)}
    (hx_ev : ∀ᶠ η in 𝓝 ξ, DifferentiableAt ℝ (fun ζ ↦ x ζ k) η)
    (hflux : ∀ j : Fin n, DifferentiableAt ℝ
      (fun η ↦ (invWeightTensor g (x η) *ᵥ
        (fun r ↦ Curvilinear.partialDeriv r (fun ζ ↦ x ζ k) η)) j) ξ) :
    harmonicGridResidual g x k ξ =
      Curvilinear.divergence
        (fun j η ↦ (invWeightTensor g (x η) *ᵥ
          (fun r ↦ Curvilinear.partialDeriv r (fun ζ ↦ x ζ k) η)) j) ξ := by
  rw [harmonicGridResidual_def, Curvilinear.divergence_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq :
      (fun η ↦ (g (x η))⁻¹ * coordLineDeriv j (fun ζ ↦ x ζ k) η) =ᶠ[𝓝 ξ]
        (fun η ↦ (invWeightTensor g (x η) *ᵥ
          (fun r ↦ Curvilinear.partialDeriv r (fun ζ ↦ x ζ k) η)) j) := by
    filter_upwards [hx_ev] with η hη
    simp only [invWeightTensor_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [coordLineDeriv_eq_partialDeriv j hη]
  rw [coordLineDeriv_congr_eventuallyEq j heq, coordLineDeriv_eq_partialDeriv j (hflux j)]

/-- Separable weight function `g(x) = ∏ i, gs i (x i)`. -/
@[expose] noncomputable def separableWeight {n : ℕ} (gs : Fin n → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, gs i (x i)

theorem separableWeight_def {n : ℕ} (gs : Fin n → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    separableWeight gs x = ∏ i : Fin n, gs i (x i) := rfl

theorem separableWeight_apply {n : ℕ} (gs : Fin n → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    separableWeight gs x = ∏ i : Fin n, gs i (x i) := rfl

/-- Separable coordinate map `x(ξ) = (φ_0(ξ_0), ..., φ_{n-1}(ξ_{n-1}))`. -/
@[expose] noncomputable def separableMap {n : ℕ} (φ : Fin n → ℝ → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ φ i (ξ i)

theorem separableMap_def {n : ℕ} (φ : Fin n → ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    separableMap φ ξ = WithLp.toLp 2 fun i ↦ φ i (ξ i) := rfl

@[simp, grind =]
theorem separableMap_apply {n : ℕ} (φ : Fin n → ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    separableMap φ ξ i = φ i (ξ i) := rfl

/-- Closed rectangular product domain `∏ i, [a i, b i]` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def closedBox {n : ℕ} (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Icc (a i) (b i)}

theorem closedBox_def {n : ℕ} (a b : Fin n → ℝ) :
    closedBox a b = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Icc (a i) (b i)} := rfl

@[simp, grind =]
theorem mem_closedBox {n : ℕ} {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ closedBox a b ↔ ∀ i : Fin n, x i ∈ Icc (a i) (b i) := Iff.rfl

/-- Open rectangular product domain `∏ i, (a i, b i)` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def openBox {n : ℕ} (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Ioo (a i) (b i)}

theorem openBox_def {n : ℕ} (a b : Fin n → ℝ) :
    openBox a b = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Ioo (a i) (b i)} := rfl

@[simp, grind =]
theorem mem_openBox {n : ℕ} {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ openBox a b ↔ ∀ i : Fin n, x i ∈ Ioo (a i) (b i) := Iff.rfl

@[simp]
theorem closedBox_zero_one (n : ℕ) :
    closedBox (fun _ : Fin n ↦ (0 : ℝ)) (fun _ : Fin n ↦ (1 : ℝ)) =
      Curvilinear.unitHypercube n := by
  ext ξ
  simp

@[simp]
theorem openBox_zero_one (n : ℕ) :
    openBox (fun _ : Fin n ↦ (0 : ℝ)) (fun _ : Fin n ↦ (1 : ℝ)) =
      Curvilinear.unitHypercubeOpen n := by
  ext ξ
  simp

theorem openBox_subset_closedBox {n : ℕ} (a b : Fin n → ℝ) :
    openBox a b ⊆ closedBox a b :=
  fun _ hx i ↦ Ioo_subset_Icc_self (hx i)

private lemma equiv_preimage_univ_pi_box (n : ℕ) (s : Fin n → Set ℝ) :
    {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ s i} =
      (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph ⁻¹' Set.pi Set.univ s := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
  rfl

/-- The closed product box `closedBox a b` is compact. -/
theorem isCompact_closedBox {n : ℕ} (a b : Fin n → ℝ) : IsCompact (closedBox a b) := by
  rw [closedBox_def, equiv_preimage_univ_pi_box]
  exact (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The closed product box `closedBox a b` is closed. -/
theorem isClosed_closedBox {n : ℕ} (a b : Fin n → ℝ) : IsClosed (closedBox a b) :=
  (isCompact_closedBox a b).isClosed

/-- The open product box `openBox a b` is open. -/
theorem isOpen_openBox {n : ℕ} (a b : Fin n → ℝ) : IsOpen (openBox a b) := by
  rw [openBox_def, equiv_preimage_univ_pi_box]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.continuous

/-- Multidimensional separable physical coordinate map generated by univariate weights
`gs i` on `[a i, b i]`. -/
@[expose] noncomputable def separableEquidistMap {n : ℕ} (gs : Fin n → ℝ → ℝ) (a b : Fin n → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  separableMap (fun i t ↦ equidistPhysMap (gs i) (a i) (b i) t) ξ

theorem separableEquidistMap_def {n : ℕ} (gs : Fin n → ℝ → ℝ) (a b : Fin n → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    separableEquidistMap gs a b ξ =
      separableMap (fun i t ↦ equidistPhysMap (gs i) (a i) (b i) t) ξ := rfl

@[simp, grind =]
theorem separableEquidistMap_apply {n : ℕ} (gs : Fin n → ℝ → ℝ) (a b : Fin n → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    separableEquidistMap gs a b ξ i = equidistPhysMap (gs i) (a i) (b i) (ξ i) := rfl

/-- Multidimensional inverse computational coordinate map generated by univariate weights
`gs i` on `[a i, b i]`. -/
@[expose] noncomputable def separableEquidistCoord {n : ℕ} (gs : Fin n → ℝ → ℝ) (a b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  separableMap (fun i t ↦ equidistCoord (gs i) (a i) (b i) t) x

theorem separableEquidistCoord_def {n : ℕ} (gs : Fin n → ℝ → ℝ) (a b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    separableEquidistCoord gs a b x =
      separableMap (fun i t ↦ equidistCoord (gs i) (a i) (b i) t) x := rfl

@[simp, grind =]
theorem separableEquidistCoord_apply {n : ℕ} (gs : Fin n → ℝ → ℝ) (a b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    separableEquidistCoord gs a b x i = equidistCoord (gs i) (a i) (b i) (x i) := rfl

/-- Coordinatewise scaling invariance of `separableEquidistMap`. -/
theorem separableEquidistMap_smul {n : ℕ} (gs : Fin n → ℝ → ℝ) {c : Fin n → ℝ}
    (hc : ∀ i, c i ≠ 0) (a b : Fin n → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    separableEquidistMap (fun i s ↦ c i * gs i s) a b ξ = separableEquidistMap gs a b ξ := by
  ext i
  simp only [separableEquidistMap_apply, equidistPhysMap_smul (gs i) (hc i)]

end HarmonicOperator

/-! ### 2. One-Dimensional ODE Reduction -/

section OneDimReduction

private theorem add_single_coord_eq {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (k : Fin n) (t : ℝ) :
    (ξ + t • EuclideanSpace.single k (1 : ℝ)) k = ξ k + t := by
  simp

private theorem add_single_coord_ne {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) {j k : Fin n}
    (hjk : j ≠ k) (t : ℝ) :
    (ξ + t • EuclideanSpace.single j (1 : ℝ)) k = ξ k := by
  simp [hjk.symm]

private theorem coordLineDeriv_comp_proj {n : ℕ} (k : Fin n) (φ : ℝ → ℝ)
    (η : EuclideanSpace ℝ (Fin n)) :
    coordLineDeriv k (fun ζ ↦ φ (ζ k)) η = deriv φ (η k) := by
  rw [coordLineDeriv_def]
  have hfun : (fun t : ℝ ↦ φ ((η + t • EuclideanSpace.single k (1 : ℝ)) k)) =
      fun t : ℝ ↦ φ (η k + t) :=
    funext fun t ↦ by rw [add_single_coord_eq]
  rw [hfun]
  simpa [add_zero] using deriv_comp_const_add φ (η k) 0

private theorem coordLineDeriv_comp_proj_ne {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (φ : ℝ → ℝ)
    (η : EuclideanSpace ℝ (Fin n)) :
    coordLineDeriv j (fun ζ ↦ φ (ζ k)) η = 0 := by
  rw [coordLineDeriv_def]
  have hfun : (fun t : ℝ ↦ φ ((η + t • EuclideanSpace.single j (1 : ℝ)) k)) =
      fun _ : ℝ ↦ φ (η k) :=
    funext fun t ↦ by rw [add_single_coord_ne η hjk]
  rw [hfun, deriv_const]

/-- **1D harmonic ODE reduction**: for `n = 1`, `harmonicGridResidual` for
`(g ∘ proj 0, φ ∘ proj 0)` reduces unconditionally to `(d/dξ)((g (φ ξ))⁻¹ * φ'(ξ))`. -/
theorem harmonicGridResidual_fin1 (g φ : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin 1)) :
    harmonicGridResidual (fun x ↦ g (x 0)) (separableMap fun _ ↦ φ) 0 ξ =
      deriv (fun t : ℝ ↦ (g (φ t))⁻¹ * deriv φ t) (ξ 0) := by
  rw [harmonicGridResidual_def, Fin.sum_univ_one]
  have hfn : (fun η : EuclideanSpace ℝ (Fin 1) ↦
      (g (separableMap (fun _ ↦ φ) η 0))⁻¹ *
        coordLineDeriv 0 (fun ζ ↦ separableMap (fun _ ↦ φ) ζ 0) η) =
      fun η : EuclideanSpace ℝ (Fin 1) ↦ (g (φ (η 0)))⁻¹ * deriv φ (η 0) := by
    funext η
    simp only [separableMap_apply]
    rw [coordLineDeriv_comp_proj 0 φ η]
  rw [hfn, coordLineDeriv_comp_proj 0 (fun t ↦ (g (φ t))⁻¹ * deriv φ t) ξ]

/-- When `n = 1`, `a < b`, and `g` is continuous and strictly positive on `[a, b]`, the 1D
equidistribution map `separableEquidistMap (fun _ ↦ g) (fun _ ↦ a) (fun _ ↦ b)` solves the
harmonic grid equation `harmonicGridResidual = 0` everywhere on `(0, 1)`. -/
theorem harmonicGridResidual_equidistPhysMap_fin1 {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hpos : ∀ s ∈ Icc a b, 0 < g s)
    {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ξ ∈ Curvilinear.unitHypercubeOpen 1) :
    harmonicGridResidual (fun x ↦ g (x 0))
      (separableEquidistMap (fun _ ↦ g) (fun _ ↦ a) (fun _ ↦ b)) 0 ξ = 0 := by
  have hmap :
      separableEquidistMap (fun _ : Fin 1 ↦ g) (fun _ ↦ a) (fun _ ↦ b) =
        separableMap fun _ ↦ equidistPhysMap g a b := rfl
  rw [hmap, harmonicGridResidual_fin1]
  exact (hasDerivAt_inv_weight_mul_deriv_equidistPhysMap hab hg hpos
    (Curvilinear.mem_unitHypercubeOpen.mp hξ 0)).deriv

end OneDimReduction

/-! ### 3. Separable Decoupling and Multidimensional Diffeomorphic Meshes -/

section SeparableDecoupling

/-- Off-diagonal coordinate line derivatives vanish for any separable map `x η k = φ k (η k)`. -/
theorem coordLineDeriv_separable_of_ne {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : Fin n → ℝ → ℝ}
    (hx : ∀ η m, x η m = φ m (η m)) {j k : Fin n} (hjk : j ≠ k)
    (η : EuclideanSpace ℝ (Fin n)) :
    coordLineDeriv j (fun ζ ↦ x ζ k) η = 0 := by
  have hfun : (fun ζ ↦ x ζ k) = fun ζ ↦ φ k (ζ k) := funext fun ζ ↦ hx ζ k
  rw [hfun]
  exact coordLineDeriv_comp_proj_ne hjk (φ k) η

/-- Diagonal coordinate line derivative of a separable map `x η k = φ k (η k)` equals
`deriv (φ k) (η k)`. -/
theorem coordLineDeriv_separable_self {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : Fin n → ℝ → ℝ}
    (hx : ∀ η m, x η m = φ m (η m)) (k : Fin n) (η : EuclideanSpace ℝ (Fin n)) :
    coordLineDeriv k (fun ζ ↦ x ζ k) η = deriv (φ k) (η k) := by
  have hfun : (fun ζ ↦ x ζ k) = fun ζ ↦ φ k (ζ k) := funext fun ζ ↦ hx ζ k
  rw [hfun]
  exact coordLineDeriv_comp_proj k (φ k) η

/-- **Separable decoupling factorization**: if `g` and `x` factor coordinatewise as
`g(y) = ∏ m, gs m (y m)` and `x_m(η) = φ_m(η_m)`, then the `k`-th component of the harmonic grid
residual factors into `(∏ m ≠ k, (gs m (φ m (ξ m)))⁻¹)` times the 1D harmonic derivative along `k`.
-/
theorem harmonicGridResidual_separable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {gs : Fin n → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : Fin n → ℝ → ℝ} (hg : ∀ y, g y = ∏ m : Fin n, gs m (y m))
    (hx : ∀ η m, x η m = φ m (η m)) (k : Fin n) (ξ : EuclideanSpace ℝ (Fin n)) :
    harmonicGridResidual g x k ξ =
      (∏ m ∈ Finset.univ.erase k, (gs m (φ m (ξ m)))⁻¹) *
        deriv (fun t : ℝ ↦ (gs k (φ k t))⁻¹ * deriv (φ k) t) (ξ k) := by
  rw [harmonicGridResidual_def]
  have hoff : ∀ j : Fin n, j ≠ k →
      coordLineDeriv j (fun η ↦ (g (x η))⁻¹ * coordLineDeriv j (fun ζ ↦ x ζ k) η) ξ = 0 :=
    fun j hjk ↦ by
      have hzero : (fun η ↦ (g (x η))⁻¹ * coordLineDeriv j (fun ζ ↦ x ζ k) η) =
          fun _ ↦ (0 : ℝ) := funext fun η ↦ by
        rw [coordLineDeriv_separable_of_ne hx hjk η, mul_zero]
      rw [hzero, coordLineDeriv_def, deriv_const]
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ hoff j hjk)
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  have hline :
      (fun t : ℝ ↦
        (g (x (ξ + t • EuclideanSpace.single k 1)))⁻¹ *
          coordLineDeriv k (fun ζ ↦ x ζ k) (ξ + t • EuclideanSpace.single k 1)) =
        fun t : ℝ ↦
          (∏ m ∈ Finset.univ.erase k, (gs m (φ m (ξ m)))⁻¹) *
            ((gs k (φ k (ξ k + t)))⁻¹ * deriv (φ k) (ξ k + t)) := by
    funext t
    rw [coordLineDeriv_separable_self hx k, add_single_coord_eq, hg]
    simp_rw [hx]
    have hinv : (∏ m : Fin n, gs m (φ m ((ξ + t • EuclideanSpace.single k (1 : ℝ)) m)))⁻¹ =
        ∏ m : Fin n, (gs m (φ m ((ξ + t • EuclideanSpace.single k (1 : ℝ)) m)))⁻¹ := by
      simp
    rw [hinv, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), add_single_coord_eq]
    have hprod_const :
        ∏ m ∈ Finset.univ.erase k,
            (gs m (φ m ((ξ + t • EuclideanSpace.single k (1 : ℝ)) m)))⁻¹ =
          ∏ m ∈ Finset.univ.erase k, (gs m (φ m (ξ m)))⁻¹ := by
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      rw [add_single_coord_ne ξ (Finset.ne_of_mem_erase hm).symm]
    rw [hprod_const]
    ring
  rw [coordLineDeriv_def, hline, deriv_const_mul_field]
  congr 1
  simpa [add_zero] using
    deriv_comp_const_add (fun t : ℝ ↦ (gs k (φ k t))⁻¹ * deriv (φ k) t) (ξ k) 0

/-- Under nonvanishing of `gs m (φ m (ξ m))` for `m ≠ k`, the `k`-th separable harmonic residual
vanishes iff the `k`-th decoupled 1D harmonic ODE residual vanishes at `ξ k`. -/
theorem harmonicGridResidual_separable_eq_zero_iff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {gs : Fin n → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : Fin n → ℝ → ℝ} (hg : ∀ y, g y = ∏ m : Fin n, gs m (y m))
    (hx : ∀ η m, x η m = φ m (η m)) (k : Fin n) {ξ : EuclideanSpace ℝ (Fin n)}
    (hgm : ∀ m : Fin n, m ≠ k → gs m (φ m (ξ m)) ≠ 0) :
    harmonicGridResidual g x k ξ = 0 ↔
      deriv (fun t : ℝ ↦ (gs k (φ k t))⁻¹ * deriv (φ k) t) (ξ k) = 0 := by
  rw [harmonicGridResidual_separable hg hx k ξ, mul_eq_zero]
  have hpre : ∏ m ∈ Finset.univ.erase k, (gs m (φ m (ξ m)))⁻¹ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_
    exact inv_ne_zero (hgm m (Finset.ne_of_mem_erase hm))
  exact or_iff_right hpre

section EquidistProductMap

variable {n : ℕ} {gs : Fin n → ℝ → ℝ} {a b : Fin n → ℝ}
  (hab : ∀ i : Fin n, a i < b i) (hpos : ∀ i : Fin n, ∀ s ∈ Ioo (a i) (b i), 0 < gs i s)
  (hint : ∀ i : Fin n, IntervalIntegrable (fun s ↦ (gs i s)⁻¹) volume (a i) (b i))
include hab hpos hint

/-- Left inverse identity `separableEquidistCoord gs a b (separableEquidistMap gs a b ξ) = ξ`
on `[0, 1]^n`. -/
theorem separableEquidistCoord_separableEquidistMap {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ Curvilinear.unitHypercube n) :
    separableEquidistCoord gs a b (separableEquidistMap gs a b ξ) = ξ := by
  ext i
  simp only [separableEquidistCoord_apply, separableEquidistMap_apply]
  exact equidistCoord_equidistPhysMap (hab i) (hpos i) (hint i)
    (Curvilinear.mem_unitHypercube.mp hξ i)

/-- Right inverse identity `separableEquidistMap gs a b (separableEquidistCoord gs a b x) = x`
on `∏ i, [a i, b i]`. -/
theorem separableEquidistMap_separableEquidistCoord {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closedBox a b) :
    separableEquidistMap gs a b (separableEquidistCoord gs a b x) = x := by
  ext i
  simp only [separableEquidistMap_apply, separableEquidistCoord_apply]
  exact equidistPhysMap_equidistCoord (hab i) (hpos i) (hint i) (hx i)

/-- `separableEquidistMap gs a b` maps `[0, 1]^n` bijectively onto `∏ i, [a i, b i]`. -/
theorem bijOn_separableEquidistMap_closedBox :
    BijOn (separableEquidistMap gs a b) (Curvilinear.unitHypercube n) (closedBox a b) := by
  refine ⟨fun ξ hξ i ↦
      equidistPhysMap_mem_Icc (hab i) (hpos i) (hint i) (Curvilinear.mem_unitHypercube.mp hξ i),
    fun ξ₁ hξ₁ ξ₂ hξ₂ heq ↦ ?_,
    fun x hx ↦ ⟨separableEquidistCoord gs a b x, Curvilinear.mem_unitHypercube.mpr fun i ↦
      (bijOn_equidistCoord_Icc (hab i) (hpos i) (hint i)).mapsTo (hx i),
      separableEquidistMap_separableEquidistCoord hab hpos hint hx⟩⟩
  rw [← separableEquidistCoord_separableEquidistMap hab hpos hint hξ₁,
    ← separableEquidistCoord_separableEquidistMap hab hpos hint hξ₂, heq]

/-- `separableEquidistMap gs a b` maps `(0, 1)^n` bijectively onto `∏ i, (a i, b i)`. -/
theorem bijOn_separableEquidistMap_openBox :
    BijOn (separableEquidistMap gs a b) (Curvilinear.unitHypercubeOpen n) (openBox a b) := by
  refine ⟨fun ξ hξ i ↦
      equidistPhysMap_mem_Ioo (hab i) (hpos i) (hint i) (Curvilinear.mem_unitHypercubeOpen.mp hξ i),
    (bijOn_separableEquidistMap_closedBox hab hpos hint).injOn.mono
      (Curvilinear.unitHypercubeOpen_subset_unitHypercube n),
    fun x hx ↦ ⟨separableEquidistCoord gs a b x, Curvilinear.mem_unitHypercubeOpen.mpr fun i ↦
      (bijOn_equidistCoord_Ioo (hab i) (hpos i) (hint i)).mapsTo (hx i),
      separableEquidistMap_separableEquidistCoord hab hpos hint
        (openBox_subset_closedBox a b hx)⟩⟩

/-- `separableEquidistCoord gs a b` maps `∏ i, [a i, b i]` bijectively onto `[0, 1]^n`. -/
theorem bijOn_separableEquidistCoord_closedBox :
    BijOn (separableEquidistCoord gs a b) (closedBox a b) (Curvilinear.unitHypercube n) := by
  refine ⟨fun x hx ↦ Curvilinear.mem_unitHypercube.mpr fun i ↦
      (bijOn_equidistCoord_Icc (hab i) (hpos i) (hint i)).mapsTo (hx i),
    fun x₁ hx₁ x₂ hx₂ heq ↦ ?_,
    fun ξ hξ ↦ ⟨separableEquidistMap gs a b ξ,
      (bijOn_separableEquidistMap_closedBox hab hpos hint).mapsTo hξ,
      separableEquidistCoord_separableEquidistMap hab hpos hint hξ⟩⟩
  rw [← separableEquidistMap_separableEquidistCoord hab hpos hint hx₁,
    ← separableEquidistMap_separableEquidistCoord hab hpos hint hx₂, heq]

/-- `separableEquidistCoord gs a b` maps `∏ i, (a i, b i)` bijectively onto `(0, 1)^n`. -/
theorem bijOn_separableEquidistCoord_openBox :
    BijOn (separableEquidistCoord gs a b) (openBox a b) (Curvilinear.unitHypercubeOpen n) := by
  refine ⟨fun x hx ↦ Curvilinear.mem_unitHypercubeOpen.mpr fun i ↦
      (bijOn_equidistCoord_Ioo (hab i) (hpos i) (hint i)).mapsTo (hx i),
    (bijOn_separableEquidistCoord_closedBox hab hpos hint).injOn.mono
      (openBox_subset_closedBox a b),
    fun ξ hξ ↦ ⟨separableEquidistMap gs a b ξ,
      (bijOn_separableEquidistMap_openBox hab hpos hint).mapsTo hξ,
      separableEquidistCoord_separableEquidistMap hab hpos hint
        (Curvilinear.unitHypercubeOpen_subset_unitHypercube n hξ)⟩⟩

end EquidistProductMap

section RegularityAndJacobian

private theorem contDiffOn_equidistPhysMap_Ioo {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hpos : ∀ s ∈ Icc a b, 0 < g s) :
    ContDiffOn ℝ 1 (equidistPhysMap g a b) (Ioo 0 1) := by
  have hint := intervalIntegrable_inv_of_continuousOn hg hpos hab.le
  have hpos_oo : ∀ s ∈ Ioo a b, 0 < g s := fun s hs ↦ hpos s (Ioo_subset_Icc_self hs)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht ↦
      (hasDerivAt_equidistPhysMap hab hg hpos ht).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  rw [contDiffOn_zero]
  have heq : EqOn (deriv (equidistPhysMap g a b))
      (fun t ↦ equidistTotal g a b * g (equidistPhysMap g a b t)) (Ioo 0 1) := fun t ht ↦
    (hasDerivAt_equidistPhysMap hab hg hpos ht).deriv
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_const.mul (hg.comp ((continuousOn_equidistPhysMap hab hpos_oo hint).mono
    Ioo_subset_Icc_self) fun t ht ↦ equidistPhysMap_mem_Icc hab hpos_oo hint
    (Ioo_subset_Icc_self ht))

private theorem contDiffOn_equidistCoord_Ioo {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hpos : ∀ s ∈ Icc a b, 0 < g s) :
    ContDiffOn ℝ 1 (equidistCoord g a b) (Ioo a b) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun x hx ↦
      (hasDerivAt_equidistCoord hab hg hpos hx).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  rw [contDiffOn_zero]
  have hint := intervalIntegrable_inv_of_continuousOn hg hpos hab.le
  have hpos_oo : ∀ s ∈ Ioo a b, 0 < g s := fun s hs ↦ hpos s (Ioo_subset_Icc_self hs)
  have htot := equidistTotal_pos hab hpos_oo hint
  have heq : EqOn (deriv (equidistCoord g a b))
      (fun x ↦ (equidistTotal g a b * g x)⁻¹) (Ioo a b) := fun x hx ↦
    (hasDerivAt_equidistCoord hab hg hpos hx).deriv
  refine ContinuousOn.congr ?_ heq
  exact (continuousOn_const.mul (hg.mono Ioo_subset_Icc_self)).inv₀ fun x hx ↦
    mul_ne_zero htot.ne' (hpos_oo x hx).ne'

variable {n : ℕ} {gs : Fin n → ℝ → ℝ} {a b : Fin n → ℝ}
  (hab : ∀ i : Fin n, a i < b i) (hg : ∀ i : Fin n, ContinuousOn (gs i) (Icc (a i) (b i)))
  (hpos : ∀ i : Fin n, ∀ s ∈ Icc (a i) (b i), 0 < gs i s)
include hab hg hpos

/-- For continuous positive coordinate weights `gs i` on `[a i, b i]`, `separableEquidistMap gs a b`
is `C¹` on the open unit cube `(0, 1)^n`. -/
theorem contDiffAt_separableEquidistMap {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ Curvilinear.unitHypercubeOpen n) :
    ContDiffAt ℝ 1 (separableEquidistMap gs a b) ξ := by
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contDiffAt.comp ξ
    (contDiffAt_pi.mpr fun i ↦ ?_)
  have h1d : ContDiffAt ℝ 1 (equidistPhysMap (gs i) (a i) (b i)) (ξ i) :=
    (contDiffOn_equidistPhysMap_Ioo (hab i) (hg i) (hpos i)).contDiffAt
      (isOpen_Ioo.mem_nhds (Curvilinear.mem_unitHypercubeOpen.mp hξ i))
  exact h1d.comp ξ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt

/-- For continuous positive coordinate weights `gs i` on `[a i, b i]`, the inverse map
`separableEquidistCoord gs a b` is `C¹` on the open product box `∏ i, (a i, b i)`. -/
theorem contDiffAt_separableEquidistCoord {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ openBox a b) :
    ContDiffAt ℝ 1 (separableEquidistCoord gs a b) x := by
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contDiffAt.comp x
    (contDiffAt_pi.mpr fun i ↦ ?_)
  have h1d : ContDiffAt ℝ 1 (equidistCoord (gs i) (a i) (b i)) (x i) :=
    (contDiffOn_equidistCoord_Ioo (hab i) (hg i) (hpos i)).contDiffAt
      (isOpen_Ioo.mem_nhds (hx i))
  exact h1d.comp x (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt

/-- **Multidimensional harmonic grid PDE solution**: on `(0, 1)^n`, `separableEquidistMap gs a b`
solves `harmonicGridResidual (separableWeight gs) (separableEquidistMap gs a b) k ξ = 0` for
every `k : Fin n`. -/
theorem harmonicGridResidual_separableEquidistMap {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ Curvilinear.unitHypercubeOpen n) (k : Fin n) :
    harmonicGridResidual (separableWeight gs) (separableEquidistMap gs a b) k ξ = 0 := by
  rw [harmonicGridResidual_separable (separableWeight_apply gs)
    (separableEquidistMap_apply gs a b) k ξ,
    (hasDerivAt_inv_weight_mul_deriv_equidistPhysMap (hab k) (hg k) (hpos k)
      (Curvilinear.mem_unitHypercubeOpen.mp hξ k)).deriv,
    mul_zero]

/-- On `(0, 1)^n`, the Jacobian matrix of `separableEquidistMap gs a b` is diagonal with entries
`S_total(gs i; a i, b i) * gs i (separableEquidistMap gs a b ξ i)`. -/
theorem jacobianMatrix_separableEquidistMap {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ Curvilinear.unitHypercubeOpen n) :
    Curvilinear.jacobianMatrix (separableEquidistMap gs a b) ξ =
      Matrix.diagonal fun i : Fin n ↦
        equidistTotal (gs i) (a i) (b i) * gs i (separableEquidistMap gs a b ξ i) := by
  have hmap_cd := contDiffAt_separableEquidistMap hab hg hpos hξ
  ext i j
  have hcomp_diff : DifferentiableAt ℝ (fun y ↦ separableEquidistMap gs a b y i) ξ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt).comp ξ
      (hmap_cd.differentiableAt (by norm_num))
  rw [Curvilinear.jacobianMatrix_apply, ← coordLineDeriv_eq_partialDeriv j hcomp_diff,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      coordLineDeriv_separable_self (separableEquidistMap_apply gs a b) i ξ,
      (hasDerivAt_equidistPhysMap (hab i) (hg i) (hpos i)
        (Curvilinear.mem_unitHypercubeOpen.mp hξ i)).deriv]
    rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
      coordLineDeriv_separable_of_ne (separableEquidistMap_apply gs a b) (Ne.symm hij) ξ]

/-- Explicit product formula for the Jacobian determinant of `separableEquidistMap gs a b` on
`(0, 1)^n`. -/
theorem jacobianDet_separableEquidistMap {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ Curvilinear.unitHypercubeOpen n) :
    Curvilinear.jacobianDet (separableEquidistMap gs a b) ξ =
      ∏ i : Fin n,
        equidistTotal (gs i) (a i) (b i) * gs i (separableEquidistMap gs a b ξ i) := by
  rw [Curvilinear.jacobianDet_eq_det, jacobianMatrix_separableEquidistMap hab hg hpos hξ,
    Matrix.det_diagonal]

/-- Positivity of the Jacobian determinant of `separableEquidistMap gs a b` everywhere on
`(0, 1)^n`. -/
theorem jacobianDet_separableEquidistMap_pos {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ Curvilinear.unitHypercubeOpen n) :
    0 < Curvilinear.jacobianDet (separableEquidistMap gs a b) ξ := by
  rw [jacobianDet_separableEquidistMap hab hg hpos hξ]
  refine Finset.prod_pos fun i _ ↦ ?_
  have hint_i := intervalIntegrable_inv_of_continuousOn (hg i) (hpos i) (hab i).le
  have hpos_oo : ∀ s ∈ Ioo (a i) (b i), 0 < gs i s :=
    fun s hs ↦ hpos i s (Ioo_subset_Icc_self hs)
  have htot := equidistTotal_pos (hab i) hpos_oo hint_i
  have hmem := equidistPhysMap_mem_Ioo (hab i) hpos_oo hint_i
    (Curvilinear.mem_unitHypercubeOpen.mp hξ i)
  simp only [separableEquidistMap_apply]
  exact mul_pos htot (hpos_oo _ hmem)

end RegularityAndJacobian

end SeparableDecoupling

/-! ### 4. Non-Vacuity and Non-Separable Harmonic Sharpness Witnesses -/

section Witnesses

/-- **2D non-vacuity witness**: for the separable smooth positive weight
`g(x, y) = (1 + x²) (1 + y²)` on `[0, 1]²`, `separableEquidistMap` maps `[0, 1]²` and `(0, 1)²`
bijectively onto themselves, solves `harmonicGridResidual = 0` on `(0, 1)²`, and has strictly
positive Jacobian determinant everywhere on `(0, 1)²`. -/
theorem separableEquidistMap_one_add_sq_2d :
    let gs : Fin 2 → ℝ → ℝ := fun _ x ↦ 1 + x ^ 2
    let a : Fin 2 → ℝ := fun _ ↦ 0
    let b : Fin 2 → ℝ := fun _ ↦ 1
    BijOn (separableEquidistMap gs a b) (Curvilinear.unitHypercube 2)
        (Curvilinear.unitHypercube 2) ∧
      BijOn (separableEquidistMap gs a b) (Curvilinear.unitHypercubeOpen 2)
        (Curvilinear.unitHypercubeOpen 2) ∧
      (∀ ξ ∈ Curvilinear.unitHypercubeOpen 2,
        0 < Curvilinear.jacobianDet (separableEquidistMap gs a b) ξ) ∧
      (∀ ξ ∈ Curvilinear.unitHypercubeOpen 2, ∀ k : Fin 2,
        harmonicGridResidual (separableWeight gs) (separableEquidistMap gs a b) k ξ = 0) := by
  let gs : Fin 2 → ℝ → ℝ := fun _ x ↦ 1 + x ^ 2
  let a : Fin 2 → ℝ := fun _ ↦ 0
  let b : Fin 2 → ℝ := fun _ ↦ 1
  have hab : ∀ i : Fin 2, a i < b i := fun _ ↦ zero_lt_one
  have hg : ∀ i : Fin 2, ContinuousOn (gs i) (Icc (a i) (b i)) :=
    fun _ ↦ (by fun_prop : Continuous fun x : ℝ ↦ 1 + x ^ 2).continuousOn
  have hpos : ∀ i : Fin 2, ∀ s ∈ Icc (a i) (b i), 0 < gs i s := fun _ s _ ↦ by
    dsimp [gs]; positivity
  have hint : ∀ i : Fin 2, IntervalIntegrable (fun s ↦ (gs i s)⁻¹) volume (a i) (b i) :=
    fun i ↦ intervalIntegrable_inv_of_continuousOn (hg i) (hpos i) (hab i).le
  have hpos_oo : ∀ i : Fin 2, ∀ s ∈ Ioo (a i) (b i), 0 < gs i s :=
    fun i s hs ↦ hpos i s (Ioo_subset_Icc_self hs)
  have h1 := bijOn_separableEquidistMap_closedBox hab hpos_oo hint
  have h2 := bijOn_separableEquidistMap_openBox hab hpos_oo hint
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [show closedBox a b = Curvilinear.unitHypercube 2 from closedBox_zero_one 2] at h1
  · rwa [show openBox a b = Curvilinear.unitHypercubeOpen 2 from openBox_zero_one 2] at h2
  · intro ξ hξ
    exact jacobianDet_separableEquidistMap_pos hab hg hpos hξ
  · intro ξ hξ k
    exact harmonicGridResidual_separableEquidistMap hab hg hpos hξ k

/-- Smooth non-injective 2D harmonic map
`H(ξ₁, ξ₂) = ((ξ₁ - 1/2)² - (ξ₂ - 1/2)², 2(ξ₁ - 1/2)(ξ₂ - 1/2))` solving the constant-weight
harmonic PDE `∇² H = 0` everywhere on `ℝ²` while folding `(0, 1)²`. -/
@[expose] noncomputable def planarFoldHarmonicMap (ξ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((ξ 0 - 1 / 2) ^ 2 - (ξ 1 - 1 / 2) ^ 2), 2 * (ξ 0 - 1 / 2) * (ξ 1 - 1 / 2)]

theorem planarFoldHarmonicMap_def (ξ : EuclideanSpace ℝ (Fin 2)) :
    planarFoldHarmonicMap ξ =
      WithLp.toLp 2 ![((ξ 0 - 1 / 2) ^ 2 - (ξ 1 - 1 / 2) ^ 2), 2 * (ξ 0 - 1 / 2) * (ξ 1 - 1 / 2)] :=
  rfl

@[simp, grind =]
theorem planarFoldHarmonicMap_zero (ξ : EuclideanSpace ℝ (Fin 2)) :
    planarFoldHarmonicMap ξ 0 = (ξ 0 - 1 / 2) ^ 2 - (ξ 1 - 1 / 2) ^ 2 := rfl

@[simp, grind =]
theorem planarFoldHarmonicMap_one (ξ : EuclideanSpace ℝ (Fin 2)) :
    planarFoldHarmonicMap ξ 1 = 2 * (ξ 0 - 1 / 2) * (ξ 1 - 1 / 2) := rfl

private theorem hasDerivAt_planarFold_comp (k j : Fin 2) (η : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt
      (fun t : ℝ ↦ planarFoldHarmonicMap (η + t • EuclideanSpace.single j (1 : ℝ)) k)
      (match k, j with
      | 0, 0 => 2 * (η 0 - 1 / 2)
      | 0, 1 => -(2 * (η 1 - 1 / 2))
      | 1, 0 => 2 * (η 1 - 1 / 2)
      | 1, 1 => 2 * (η 0 - 1 / 2)) 0 := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · have hfn :
        (fun t : ℝ ↦ planarFoldHarmonicMap (η + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) =
          fun t : ℝ ↦ (η 0 + t - 1 / 2) ^ 2 - (η 1 - 1 / 2) ^ 2 := by
      funext t
      rw [planarFoldHarmonicMap_zero, add_single_coord_eq, add_single_coord_ne η (by decide)]
    rw [hfn]
    have hid := ((hasDerivAt_id (0 : ℝ)).const_add (η 0)).sub_const (1 / 2)
    simpa [add_sub_assoc] using (hid.pow 2).sub_const ((η 1 - 1 / 2) ^ 2)
  · have hfn :
        (fun t : ℝ ↦ planarFoldHarmonicMap (η + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0) =
          fun t : ℝ ↦ (η 0 - 1 / 2) ^ 2 - (η 1 + t - 1 / 2) ^ 2 := by
      funext t
      rw [planarFoldHarmonicMap_zero, add_single_coord_eq, add_single_coord_ne η (by decide)]
    rw [hfn]
    have hid := ((hasDerivAt_id (0 : ℝ)).const_add (η 1)).sub_const (1 / 2)
    simpa [add_sub_assoc] using
      ((hasDerivAt_const (0 : ℝ) ((η 0 - 1 / 2) ^ 2)).fun_sub (hid.pow 2))
  · have hfn :
        (fun t : ℝ ↦ planarFoldHarmonicMap (η + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1) =
          fun t : ℝ ↦ 2 * (η 0 - 1 / 2) * (η 1 - 1 / 2) + 2 * (η 1 - 1 / 2) * t := by
      funext t
      rw [planarFoldHarmonicMap_one, add_single_coord_eq, add_single_coord_ne η (by decide)]
      ring
    rw [hfn]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (η 1 - 1 / 2))).const_add
      (2 * (η 0 - 1 / 2) * (η 1 - 1 / 2))
  · have hfn :
        (fun t : ℝ ↦ planarFoldHarmonicMap (η + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1) =
          fun t : ℝ ↦ 2 * (η 0 - 1 / 2) * (η 1 - 1 / 2) + 2 * (η 0 - 1 / 2) * t := by
      funext t
      rw [planarFoldHarmonicMap_one, add_single_coord_eq, add_single_coord_ne η (by decide)]
      ring
    rw [hfn]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (η 0 - 1 / 2))).const_add
      (2 * (η 0 - 1 / 2) * (η 1 - 1 / 2))

private theorem planarFold_flux_eq (k j : Fin 2) :
    (fun η : EuclideanSpace ℝ (Fin 2) ↦
      (1 : ℝ)⁻¹ * coordLineDeriv j (fun ζ ↦ planarFoldHarmonicMap ζ k) η) =
      fun η : EuclideanSpace ℝ (Fin 2) ↦
        match k, j with
        | 0, 0 => 2 * (η 0 - 1 / 2)
        | 0, 1 => -(2 * (η 1 - 1 / 2))
        | 1, 0 => 2 * (η 1 - 1 / 2)
        | 1, 1 => 2 * (η 0 - 1 / 2) := by
  funext η
  rw [inv_one, one_mul, coordLineDeriv_def, (hasDerivAt_planarFold_comp k j η).deriv]

/-- **Harmonic non-injectivity sharpness witness**: `planarFoldHarmonicMap` is smooth (`C^∞`),
solves the constant-weight (`g ≡ 1`) harmonic grid PDE everywhere on `ℝ²` (in both
`harmonicGridResidual` and `Curvilinear.divergence` forms), yet fails to be injective on
`(0, 1)²` since `H(1/4, 1/2) = (1/16, 0) = H(3/4, 1/2)`. -/
theorem harmonic_and_not_injOn_planarFoldHarmonicMap :
    ContDiff ℝ ∞ planarFoldHarmonicMap ∧
      (∀ k : Fin 2, ∀ ξ : EuclideanSpace ℝ (Fin 2),
        harmonicGridResidual (fun _ ↦ 1) planarFoldHarmonicMap k ξ = 0) ∧
      (∀ k : Fin 2, ∀ ξ : EuclideanSpace ℝ (Fin 2),
        Curvilinear.divergence
          (fun j η ↦ (invWeightTensor (fun _ ↦ 1) (planarFoldHarmonicMap η) *ᵥ
            (fun r ↦ Curvilinear.partialDeriv r (fun ζ ↦ planarFoldHarmonicMap ζ k) η)) j) ξ = 0) ∧
      ¬ InjOn planarFoldHarmonicMap (Curvilinear.unitHypercubeOpen 2) := by
  have hsmooth : ContDiff ℝ ∞ planarFoldHarmonicMap := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k ↦ ?_)
    have h0 : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    fin_cases k
    · exact ((h0.sub contDiff_const).pow 2).sub ((h1.sub contDiff_const).pow 2)
    · exact (contDiff_const.mul (h0.sub contDiff_const)).mul (h1.sub contDiff_const)
  have hres : ∀ k : Fin 2, ∀ ξ : EuclideanSpace ℝ (Fin 2),
      harmonicGridResidual (fun _ ↦ 1) planarFoldHarmonicMap k ξ = 0 := fun k ξ ↦ by
    rw [harmonicGridResidual_def, Fin.sum_univ_two]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [planarFold_flux_eq 0 0, planarFold_flux_eq 0 1, coordLineDeriv_def, coordLineDeriv_def]
      have hfn0 :
          (fun t : ℝ ↦ 2 * ((ξ + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 - 1 / 2)) =
            fun t : ℝ ↦ 2 * (ξ 0 - 1 / 2) + 2 * t := by
        funext t; rw [add_single_coord_eq]; ring
      have hfn1 :
          (fun t : ℝ ↦ -(2 * ((ξ + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 - 1 / 2))) =
            fun t : ℝ ↦ -(2 * (ξ 1 - 1 / 2)) + (-2) * t := by
        funext t; rw [add_single_coord_eq]; ring
      have hd0 : deriv (fun t : ℝ ↦ 2 * (ξ 0 - 1 / 2) + 2 * t) 0 = 2 := by simp
      have hd1 : deriv (fun t : ℝ ↦ -(2 * (ξ 1 - 1 / 2)) + (-2) * t) 0 = -2 := by simp
      rw [hfn0, hfn1, hd0, hd1]
      ring
    · rw [planarFold_flux_eq 1 0, planarFold_flux_eq 1 1, coordLineDeriv_def, coordLineDeriv_def]
      have hfn0 :
          (fun t : ℝ ↦ 2 * ((ξ + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 - 1 / 2)) =
            fun _ : ℝ ↦ 2 * (ξ 1 - 1 / 2) := by
        funext t; rw [add_single_coord_ne ξ (by decide)]
      have hfn1 :
          (fun t : ℝ ↦ 2 * ((ξ + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 - 1 / 2)) =
            fun _ : ℝ ↦ 2 * (ξ 0 - 1 / 2) := by
        funext t; rw [add_single_coord_ne ξ (by decide)]
      rw [hfn0, hfn1, deriv_const, deriv_const, add_zero]
  have hdiv : ∀ k : Fin 2, ∀ ξ : EuclideanSpace ℝ (Fin 2),
      Curvilinear.divergence
        (fun j η ↦ (invWeightTensor (fun _ ↦ 1) (planarFoldHarmonicMap η) *ᵥ
          (fun r ↦ Curvilinear.partialDeriv r (fun ζ ↦ planarFoldHarmonicMap ζ k) η)) j) ξ = 0 :=
    fun k ξ ↦ by
      have hx_cd : ContDiff ℝ 2 (fun ζ ↦ planarFoldHarmonicMap ζ k) :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp (hsmooth.of_le (by norm_num))
      have hx_ev : ∀ᶠ η in 𝓝 ξ, DifferentiableAt ℝ (fun ζ ↦ planarFoldHarmonicMap ζ k) η :=
        Eventually.of_forall fun η ↦ hx_cd.differentiable (by norm_num) η
      have hflux : ∀ j : Fin 2, DifferentiableAt ℝ
          (fun η ↦ (invWeightTensor (fun _ ↦ 1) (planarFoldHarmonicMap η) *ᵥ
            (fun r ↦ Curvilinear.partialDeriv r (fun ζ ↦ planarFoldHarmonicMap ζ k) η)) j) ξ :=
        fun j ↦ by
          have hfn :
              (fun η ↦ (invWeightTensor (fun _ ↦ 1) (planarFoldHarmonicMap η) *ᵥ
                (fun r ↦ Curvilinear.partialDeriv r (fun ζ ↦ planarFoldHarmonicMap ζ k) η)) j) =
                fun η ↦ Curvilinear.partialDeriv j (fun ζ ↦ planarFoldHarmonicMap ζ k) η := by
            funext η; simp
          rw [hfn]
          exact Curvilinear.differentiableAt_partialDeriv (hx_cd.contDiffAt) j
      rw [← harmonicGridResidual_eq_curvilinear_divergence hx_ev hflux]
      exact hres k ξ
  have hnot_inj : ¬ InjOn planarFoldHarmonicMap (Curvilinear.unitHypercubeOpen 2) := by
    intro hinj
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 2]
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 1 / 2]
    have hp₁ : p₁ ∈ Curvilinear.unitHypercubeOpen 2 :=
      Curvilinear.mem_unitHypercubeOpen.mpr fun i ↦ by fin_cases i <;> simp [p₁] <;> norm_num
    have hp₂ : p₂ ∈ Curvilinear.unitHypercubeOpen 2 :=
      Curvilinear.mem_unitHypercubeOpen.mpr fun i ↦ by fin_cases i <;> simp [p₂] <;> norm_num
    have heq : planarFoldHarmonicMap p₁ = planarFoldHarmonicMap p₂ := by
      ext i
      fin_cases i <;> simp [planarFoldHarmonicMap_zero, planarFoldHarmonicMap_one, p₁, p₂]
      norm_num
    have h12 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (hinj hp₁ hp₂ heq)
    simp [p₁, p₂] at h12
    norm_num at h12
  exact ⟨hsmooth, hres, hdiv, hnot_inj⟩

end Witnesses

end PaperLib.NumericalAnalysis
