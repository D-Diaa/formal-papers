module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Finite and Infinitesimal Continuum Strain Theory

Coordinate-free continuum kinematics over real normed spaces together with finite-dimensional
Euclidean matrix strain theory: normed-space displacement and Lagrangian pullback calculus
(`Continuum`), Euclidean Jacobian matrices via `Matrix.toEuclideanLin`, right Cauchy–Green and
Green–St. Venant finite strain tensors (`Matrix.rightCauchyGreen`, `Matrix.greenStVenant`),
unique symmetric/skew-symmetric infinitesimal strain-rotation decomposition
(`Matrix.infinitesimalStrain`, `Matrix.infinitesimalRotation`), quantitative `O(φ^2)` quadratic
linearization error bounds (entrywise, `Matrix.Norms.Frobenius`, and `Matrix.Norms.L2Operator`),
and the Infinitesimal Strain Theory threshold predicate `Matrix.IsWithinIstThreshold` with `Fin 2`
witnesses.

## Main declarations

- `Continuum.displacement`, `Continuum.lagrangianField`, `Continuum.timeLagrangianField`,
  `Continuum.deformationGrad`, `Continuum.displacementGrad`, `Continuum.hasFDerivAt_displacement`,
  `Continuum.displacementGrad_eq_sub_id`, `Continuum.deformationGrad_eq_add_id`,
  `Continuum.hasFDerivAt_lagrangianField`, `Continuum.fderiv_lagrangianField`,
  `Continuum.fderiv_lagrangianField_eq_of_displacementGrad_eq_zero`.
- `Matrix.deformationMatrix`, `Matrix.displacementMatrix`, `Matrix.deformationMatrix_mulVec`,
  `Matrix.displacementMatrix_eq_sub_one`, `Matrix.deformationMatrix_eq_add_one`,
  `Matrix.deformationMatrix_comp`, `Matrix.l2_opNorm_deformationMatrix`.
- `Matrix.rightCauchyGreen`, `Matrix.greenStVenant`, `Matrix.posSemidef_rightCauchyGreen`,
  `Matrix.posDef_rightCauchyGreen_iff_mulVec_injective`, `Matrix.posDef_rightCauchyGreen_of_isUnit`,
  `Matrix.rightCauchyGreen_mul_of_mem_orthogonalGroup`,
  `Matrix.greenStVenant_mul_of_mem_orthogonalGroup`, `Matrix.greenStVenant_one_add`.
- `Matrix.infinitesimalStrain`, `Matrix.infinitesimalRotation`,
  `Matrix.infinitesimalStrain_add_infinitesimalRotation`, `Matrix.existsUnique_symm_skew_decomp`,
  `Matrix.greenStVenant_sub_infinitesimalStrain`,
  `Matrix.abs_greenStVenant_sub_infinitesimalStrain_apply_le`,
  `Matrix.frobenius_norm_sq_eq_infinitesimalStrain_add_infinitesimalRotation`,
  `Matrix.frobenius_norm_greenStVenant_sub_infinitesimalStrain_le`,
  `Matrix.l2_opNorm_greenStVenant_sub_infinitesimalStrain`.
- `Matrix.IsWithinIstThreshold`, `Matrix.isWithinIstThreshold_iff`,
  `Matrix.IsWithinIstThreshold.mono`,
  `Matrix.IsWithinIstThreshold.l2_opNorm_greenStVenant_sub_infinitesimalStrain_lt`,
  `Matrix.isWithinIstThreshold_of_frobenius_norm_lt`,
  `Matrix.IsWithinIstThreshold.frobenius_norm_greenStVenant_sub_infinitesimalStrain_le`,
  `Matrix.exists_isWithinIstThreshold_fin_two`, `Matrix.exists_not_isWithinIstThreshold_fin_two`,
  `Matrix.greenStVenant_zero_and_infinitesimalStrain_ne_zero_fin_two`.
-/

public section

/-! ### Coordinate-Free Continuum Kinematics in Real Normed Spaces -/

namespace Continuum

section AlgebraicKinematics

variable {E F T α : Type*}

/-- The displacement field `X ↦ χ X - X` of a deformation map `χ : E → E`. -/
def displacement [Sub E] (χ : E → E) (X : E) : E := χ X - X

theorem displacement_def [Sub E] (χ : E → E) : displacement χ = fun X ↦ χ X - X := by rfl

@[simp, grind =]
theorem displacement_apply [Sub E] (χ : E → E) (X : E) : displacement χ X = χ X - X := by rfl

theorem displacement_id [AddGroup E] (X : E) : displacement id X = 0 := by simp

theorem displacement_add_self [AddGroup E] (χ : E → E) (X : E) :
    displacement χ X + X = χ X := sub_add_cancel (χ X) X

theorem displacement_add_const [AddCommGroup E] (c X : E) :
    displacement (fun Y ↦ Y + c) X = c := by simp

/-- The Lagrangian pullback `X ↦ ψ (χ X)` of an Eulerian field `ψ : F → α` along `χ : E → F`. -/
def lagrangianField (ψ : F → α) (χ : E → F) (X : E) : α := ψ (χ X)

theorem lagrangianField_def (ψ : F → α) (χ : E → F) : lagrangianField ψ χ = ψ ∘ χ := by rfl

@[simp, grind =]
theorem lagrangianField_apply (ψ : F → α) (χ : E → F) (X : E) :
    lagrangianField ψ χ X = ψ (χ X) := by rfl

theorem lagrangianField_id (ψ : E → α) (X : E) : lagrangianField ψ id X = ψ X := by rfl

/-- Time-dependent Lagrangian pullback `(X, t) ↦ ψ (χ X t) t` of `ψ : F → T → α` along
`χ : E → T → F`. -/
def timeLagrangianField (ψ : F → T → α) (χ : E → T → F) (X : E) (t : T) : α := ψ (χ X t) t

theorem timeLagrangianField_def (ψ : F → T → α) (χ : E → T → F) :
    timeLagrangianField ψ χ = fun X t ↦ ψ (χ X t) t := by rfl

@[simp, grind =]
theorem timeLagrangianField_apply (ψ : F → T → α) (χ : E → T → F) (X : E) (t : T) :
    timeLagrangianField ψ χ X t = ψ (χ X t) t := by rfl

end AlgebraicKinematics

section NormedCalculus

variable {E F G T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The Fréchet deformation gradient `fderiv ℝ χ X : E →L[ℝ] F` of `χ : E → F` at `X : E`. -/
noncomputable def deformationGrad (χ : E → F) (X : E) : E →L[ℝ] F := fderiv ℝ χ X

theorem deformationGrad_def (χ : E → F) (X : E) : deformationGrad χ X = fderiv ℝ χ X := by rfl

@[simp, grind =]
theorem deformationGrad_apply (χ : E → F) (X v : E) :
    deformationGrad χ X v = fderiv ℝ χ X v := by rfl

@[simp, grind =]
theorem deformationGrad_id (X : E) : deformationGrad id X = ContinuousLinearMap.id ℝ E := by
  rw [deformationGrad_def, fderiv_id]

@[simp]
theorem deformationGrad_add_const (c X : E) :
    deformationGrad (fun Y ↦ Y + c) X = ContinuousLinearMap.id ℝ E :=
  ((hasFDerivAt_id X).add_const c).fderiv

/-- The Fréchet displacement gradient `fderiv ℝ (displacement χ) X : E →L[ℝ] E`. -/
noncomputable def displacementGrad (χ : E → E) (X : E) : E →L[ℝ] E := fderiv ℝ (displacement χ) X

theorem displacementGrad_def (χ : E → E) (X : E) :
    displacementGrad χ X = fderiv ℝ (displacement χ) X := by rfl

@[simp, grind =]
theorem displacementGrad_apply (χ : E → E) (X v : E) :
    displacementGrad χ X v = fderiv ℝ (displacement χ) X v := by rfl

/-- If `χ` has Fréchet derivative `F'` at `X`, `displacement χ` has derivative `F' - id`. -/
theorem hasFDerivAt_displacement {χ : E → E} {F' : E →L[ℝ] E} {X : E} (hχ : HasFDerivAt χ F' X) :
    HasFDerivAt (displacement χ) (F' - ContinuousLinearMap.id ℝ E) X := hχ.sub (hasFDerivAt_id X)

/-- `displacement χ` is Fréchet differentiable at `X` iff `χ` is. -/
theorem differentiableAt_displacement_iff {χ : E → E} {X : E} :
    DifferentiableAt ℝ (displacement χ) X ↔ DifferentiableAt ℝ χ X := by
  refine ⟨fun h ↦ ?_, fun h ↦ (hasFDerivAt_displacement h.hasFDerivAt).differentiableAt⟩
  have hadd : DifferentiableAt ℝ (fun Y ↦ displacement χ Y + Y) X := h.add differentiableAt_id
  simpa only [displacement_add_self] using hadd

/-- `displacementGrad χ X = deformationGrad χ X - id` for differentiable `χ`. -/
theorem displacementGrad_eq_sub_id {χ : E → E} {X : E} (hχ : DifferentiableAt ℝ χ X) :
    displacementGrad χ X = deformationGrad χ X - ContinuousLinearMap.id ℝ E :=
  (hasFDerivAt_displacement hχ.hasFDerivAt).fderiv

/-- `deformationGrad χ X = id + displacementGrad χ X` for differentiable `χ`. -/
theorem deformationGrad_eq_add_id {χ : E → E} {X : E} (hχ : DifferentiableAt ℝ χ X) :
    deformationGrad χ X = ContinuousLinearMap.id ℝ E + displacementGrad χ X := by
  rw [displacementGrad_eq_sub_id hχ, add_sub_cancel]

/-- For differentiable `χ`, `deformationGrad χ X = id` iff `displacementGrad χ X = 0`. -/
theorem deformationGrad_eq_id_iff_displacementGrad_eq_zero {χ : E → E} {X : E}
    (hχ : DifferentiableAt ℝ χ X) :
    deformationGrad χ X = ContinuousLinearMap.id ℝ E ↔ displacementGrad χ X = 0 := by
  rw [displacementGrad_eq_sub_id hχ, sub_eq_zero]

@[simp, grind =]
theorem displacementGrad_id (X : E) : displacementGrad id X = 0 := by
  rw [displacementGrad_eq_sub_id differentiableAt_id, deformationGrad_id, sub_self]

/-- Fréchet chain rule for the Lagrangian pullback `lagrangianField ψ χ`. -/
theorem hasFDerivAt_lagrangianField {ψ : F → G} {χ : E → F} {A : F →L[ℝ] G} {B : E →L[ℝ] F}
    {X : E} (hψ : HasFDerivAt ψ A (χ X)) (hχ : HasFDerivAt χ B X) :
    HasFDerivAt (lagrangianField ψ χ) (A.comp B) X := by
  simpa only [lagrangianField_def] using hψ.comp X hχ

/-- Explicit Fréchet derivative of `lagrangianField ψ χ`. -/
theorem fderiv_lagrangianField {ψ : F → G} {χ : E → F} {X : E}
    (hψ : DifferentiableAt ℝ ψ (χ X)) (hχ : DifferentiableAt ℝ χ X) :
    fderiv ℝ (lagrangianField ψ χ) X = (fderiv ℝ ψ (χ X)).comp (deformationGrad χ X) :=
  (hasFDerivAt_lagrangianField hψ.hasFDerivAt hχ.hasFDerivAt).fderiv

/-- When `deformationGrad χ X = id`, Lagrangian and Eulerian Fréchet derivatives coincide. -/
theorem fderiv_lagrangianField_eq_of_deformationGrad_eq_id {ψ : E → G} {χ : E → E} {X : E}
    (hψ : DifferentiableAt ℝ ψ (χ X)) (hχ : DifferentiableAt ℝ χ X)
    (hF : deformationGrad χ X = ContinuousLinearMap.id ℝ E) :
    fderiv ℝ (lagrangianField ψ χ) X = fderiv ℝ ψ (χ X) := by
  rw [fderiv_lagrangianField hψ hχ, hF, ContinuousLinearMap.comp_id]

/-- When `displacementGrad χ X = 0`, Lagrangian and Eulerian Fréchet derivatives coincide. -/
theorem fderiv_lagrangianField_eq_of_displacementGrad_eq_zero {ψ : E → G} {χ : E → E} {X : E}
    (hψ : DifferentiableAt ℝ ψ (χ X)) (hχ : DifferentiableAt ℝ χ X)
    (hH : displacementGrad χ X = 0) :
    fderiv ℝ (lagrangianField ψ χ) X = fderiv ℝ ψ (χ X) :=
  fderiv_lagrangianField_eq_of_deformationGrad_eq_id hψ hχ
    ((deformationGrad_eq_id_iff_displacementGrad_eq_zero hχ).mpr hH)

/-- Explicit spatial Fréchet derivative of `timeLagrangianField`. -/
theorem fderiv_timeLagrangianField {ψ : F → T → G} {χ : E → T → F} {X : E} {t : T}
    (hψ : DifferentiableAt ℝ (fun x ↦ ψ x t) (χ X t))
    (hχ : DifferentiableAt ℝ (fun Y ↦ χ Y t) X) :
    fderiv ℝ (fun Y ↦ timeLagrangianField ψ χ Y t) X =
      (fderiv ℝ (fun x ↦ ψ x t) (χ X t)).comp (deformationGrad (fun Y ↦ χ Y t) X) :=
  fderiv_lagrangianField (ψ := fun x ↦ ψ x t) (χ := fun Y ↦ χ Y t) hψ hχ

end NormedCalculus

end Continuum

/-! ### Euclidean Matrix Representation of Deformation and Displacement Gradients -/

namespace Matrix

open scoped Matrix

section EuclideanDeformationMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix representation of `fderiv ℝ χ X` on `EuclideanSpace ℝ ι` via `Matrix.toEuclideanLin`. -/
noncomputable def deformationMatrix
    (χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.toEuclideanLin.symm
    ((fderiv ℝ χ X : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))

theorem deformationMatrix_def
    (χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ ι) :
    deformationMatrix χ X =
      Matrix.toEuclideanLin.symm
        ((fderiv ℝ χ X : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)) := by rfl

/-- `(deformationMatrix χ X).toEuclideanLin v` equals the Fréchet derivative `fderiv ℝ χ X v`. -/
@[simp, grind =]
theorem deformationMatrix_mulVec
    (χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (X v : EuclideanSpace ℝ ι) :
    (deformationMatrix χ X).toEuclideanLin v = fderiv ℝ χ X v :=
  LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply _) v

/-- If `χ` has Fréchet derivative `toEuclideanCLM F` at `X`, then `deformationMatrix χ X = F`. -/
theorem deformationMatrix_eq_of_hasFDerivAt
    {χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {F : Matrix ι ι ℝ} {X : EuclideanSpace ℝ ι}
    (hχ : HasFDerivAt χ (toEuclideanCLM (𝕜 := ℝ) F) X) :
    deformationMatrix χ X = F := by
  rw [deformationMatrix_def, hχ.fderiv, coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toEuclideanLin.symm_apply_apply]

@[simp, grind =]
theorem deformationMatrix_id (X : EuclideanSpace ℝ ι) : deformationMatrix id X = 1 := by
  rw [deformationMatrix_def, fderiv_id]; exact Matrix.toLpLin_symm_id 2

/-- The deformation matrix of an affine map `Y ↦ F.toEuclideanLin Y + c` is `F`. -/
theorem deformationMatrix_affine (F : Matrix ι ι ℝ) (c X : EuclideanSpace ℝ ι) :
    deformationMatrix (fun Y ↦ F.toEuclideanLin Y + c) X = F :=
  deformationMatrix_eq_of_hasFDerivAt
    (((toEuclideanCLM (n := ι) (𝕜 := ℝ) F).hasFDerivAt (x := X)).add_const c)

/-- Chain rule for deformation matrices of differentiable maps on `EuclideanSpace ℝ ι`. -/
theorem deformationMatrix_comp
    {χ₁ χ₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {X : EuclideanSpace ℝ ι}
    (h₁ : DifferentiableAt ℝ χ₁ (χ₂ X)) (h₂ : DifferentiableAt ℝ χ₂ X) :
    deformationMatrix (χ₁ ∘ χ₂) X = deformationMatrix χ₁ (χ₂ X) * deformationMatrix χ₂ X := by
  rw [deformationMatrix_def, fderiv_comp X h₁ h₂]; exact Matrix.toLpLin_symm_comp 2 2 2 _ _

/-- Matrix representation of `fderiv ℝ (Continuum.displacement χ) X` on `EuclideanSpace ℝ ι`. -/
noncomputable def displacementMatrix
    (χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  deformationMatrix (Continuum.displacement χ) X

theorem displacementMatrix_def
    (χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ ι) :
    displacementMatrix χ X = deformationMatrix (Continuum.displacement χ) X := by rfl

@[simp, grind =]
theorem displacementMatrix_mulVec
    (χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (X v : EuclideanSpace ℝ ι) :
    (displacementMatrix χ X).toEuclideanLin v = fderiv ℝ (Continuum.displacement χ) X v :=
  deformationMatrix_mulVec (Continuum.displacement χ) X v

/-- For a differentiable deformation `χ`, `displacementMatrix χ X = deformationMatrix χ X - 1`. -/
theorem displacementMatrix_eq_sub_one
    {χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {X : EuclideanSpace ℝ ι}
    (hχ : DifferentiableAt ℝ χ X) :
    displacementMatrix χ X = deformationMatrix χ X - 1 := by
  rw [displacementMatrix_def, deformationMatrix_def,
    (Continuum.hasFDerivAt_displacement hχ.hasFDerivAt).fderiv,
    ContinuousLinearMap.toLinearMap_sub, map_sub]
  exact congrArg (deformationMatrix χ X - ·) (Matrix.toLpLin_symm_id 2)

/-- For a differentiable deformation `χ`, `deformationMatrix χ X = 1 + displacementMatrix χ X`. -/
theorem deformationMatrix_eq_add_one
    {χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {X : EuclideanSpace ℝ ι}
    (hχ : DifferentiableAt ℝ χ X) :
    deformationMatrix χ X = 1 + displacementMatrix χ X := by
  rw [displacementMatrix_eq_sub_one hχ, add_sub_cancel]

@[simp, grind =]
theorem displacementMatrix_id (X : EuclideanSpace ℝ ι) : displacementMatrix id X = 0 := by
  rw [displacementMatrix_eq_sub_one differentiableAt_id, deformationMatrix_id, sub_self]

end EuclideanDeformationMatrix

/-! ### Finite Strain Tensors: Right Cauchy–Green and Green–St. Venant -/

section RightCauchyGreen

/-- The right Cauchy–Green deformation tensor `Fᵀ * F` of a real matrix `F : Matrix m n ℝ`. -/
def rightCauchyGreen {m n : Type*} [Fintype m] (F : Matrix m n ℝ) : Matrix n n ℝ := Fᵀ * F

theorem rightCauchyGreen_def {m n : Type*} [Fintype m] (F : Matrix m n ℝ) :
    rightCauchyGreen F = Fᵀ * F := by rfl

@[simp, grind =]
theorem rightCauchyGreen_apply {m n : Type*} [Fintype m] (F : Matrix m n ℝ) (i j : n) :
    rightCauchyGreen F i j = ∑ k : m, F k i * F k j := by
  simp only [rightCauchyGreen_def, Matrix.mul_apply, transpose_apply]

@[simp, grind =]
theorem rightCauchyGreen_zero {m n : Type*} [Fintype m] :
    rightCauchyGreen (0 : Matrix m n ℝ) = 0 := by simp [rightCauchyGreen_def]

@[simp, grind =]
theorem rightCauchyGreen_one {n : Type*} [Fintype n] [DecidableEq n] :
    rightCauchyGreen (1 : Matrix n n ℝ) = 1 := by simp [rightCauchyGreen_def]

/-- The right Cauchy–Green tensor `Fᵀ * F` is symmetric. -/
theorem isSymm_rightCauchyGreen {m n : Type*} [Fintype m] (F : Matrix m n ℝ) :
    (rightCauchyGreen F).IsSymm := by
  rw [IsSymm, rightCauchyGreen_def, transpose_mul, transpose_transpose]

/-- The right Cauchy–Green tensor `Fᵀ * F` is positive semidefinite. -/
theorem posSemidef_rightCauchyGreen {m n : Type*} [Fintype m] [Finite n] (F : Matrix m n ℝ) :
    (rightCauchyGreen F).PosSemidef := by
  rw [rightCauchyGreen_def, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_conjTranspose_mul_self F

/-- `rightCauchyGreen F` is positive definite iff `F.mulVec` is injective (full column rank). -/
theorem posDef_rightCauchyGreen_iff_mulVec_injective {m n : Type*} [Fintype m] [Fintype n]
    {F : Matrix m n ℝ} : (rightCauchyGreen F).PosDef ↔ Function.Injective F.mulVec := by
  refine ⟨fun hC x y hxy ↦ hC.mulVec_injective ?_, fun hF ↦ ?_⟩
  · rw [rightCauchyGreen_def, ← mulVec_mulVec, ← mulVec_mulVec, hxy]
  · rw [rightCauchyGreen_def, ← conjTranspose_eq_transpose_of_trivial]
    exact PosDef.conjTranspose_mul_self F hF

/-- For a square invertible matrix `IsUnit F`, `rightCauchyGreen F` is positive definite. -/
theorem posDef_rightCauchyGreen_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} (hF : IsUnit F) : (rightCauchyGreen F).PosDef :=
  posDef_rightCauchyGreen_iff_mulVec_injective.mpr (mulVec_injective_iff_isUnit.mpr hF)

/-- For a square real matrix `F`, `rightCauchyGreen F` is positive definite iff `IsUnit F`. -/
theorem posDef_rightCauchyGreen_iff_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} : (rightCauchyGreen F).PosDef ↔ IsUnit F := by
  rw [posDef_rightCauchyGreen_iff_mulVec_injective, mulVec_injective_iff_isUnit]

/-- For a square real matrix `F`, `rightCauchyGreen F` is positive definite iff `F.det ≠ 0`. -/
theorem posDef_rightCauchyGreen_iff_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} : (rightCauchyGreen F).PosDef ↔ F.det ≠ 0 := by
  rw [posDef_rightCauchyGreen_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Frame-indifference under isometric left multiplication `Qᵀ * Q = 1`. -/
theorem rightCauchyGreen_mul_of_transpose_mul_self_eq_one {l m n : Type*} [Fintype l] [Fintype m]
    [DecidableEq m] {Q : Matrix l m ℝ} (hQ : Qᵀ * Q = 1) (F : Matrix m n ℝ) :
    rightCauchyGreen (Q * F) = rightCauchyGreen F := by
  rw [rightCauchyGreen_def, rightCauchyGreen_def, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Qᵀ Q F, hQ, Matrix.one_mul]

/-- Orthogonal invariance: if `Q ∈ Matrix.orthogonalGroup m ℝ`, then
`rightCauchyGreen (Q * F) = rightCauchyGreen F`. -/
theorem rightCauchyGreen_mul_of_mem_orthogonalGroup {m n : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℝ} (hQ : Q ∈ Matrix.orthogonalGroup m ℝ) (F : Matrix m n ℝ) :
    rightCauchyGreen (Q * F) = rightCauchyGreen F :=
  rightCauchyGreen_mul_of_transpose_mul_self_eq_one
    (by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_unitaryGroup_iff'.mp hQ)) F

/-- A square real matrix has identity right Cauchy–Green tensor iff it is orthogonal. -/
theorem rightCauchyGreen_eq_one_iff_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} : rightCauchyGreen Q = 1 ↔ Q ∈ Matrix.orthogonalGroup n ℝ := by
  simpa only [rightCauchyGreen_def, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] using (mem_unitaryGroup_iff' (A := Q)).symm

open scoped InnerProductSpace in
/-- Line-element stretching identity: `⟪x, (rightCauchyGreen F).toEuclideanLin x⟫_ℝ =
‖F.toEuclideanLin x‖ ^ 2`. -/
theorem inner_rightCauchyGreen_toEuclideanLin {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (F : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ⟪x, (rightCauchyGreen F).toEuclideanLin x⟫_ℝ = ‖F.toEuclideanLin x‖ ^ 2 :=
  inner_transpose_mul_self_toEuclideanLin F x

end RightCauchyGreen

section GreenStVenant

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Green–St. Venant (Lagrangian finite) strain tensor `(1 / 2 : ℝ) • (Fᵀ * F - 1)`. -/
noncomputable def greenStVenant (F : Matrix n n ℝ) : Matrix n n ℝ := (1 / 2 : ℝ) • (Fᵀ * F - 1)

theorem greenStVenant_def (F : Matrix n n ℝ) :
    greenStVenant F = (1 / 2 : ℝ) • (Fᵀ * F - 1) := by rfl

@[simp, grind =]
theorem greenStVenant_apply (F : Matrix n n ℝ) (i j : n) :
    greenStVenant F i j = (1 / 2 : ℝ) * ((∑ k : n, F k i * F k j) - (1 : Matrix n n ℝ) i j) := by
  simp only [greenStVenant_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
    transpose_apply, smul_eq_mul]

@[simp, grind =]
theorem greenStVenant_one : greenStVenant (1 : Matrix n n ℝ) = 0 := by simp [greenStVenant_def]

/-- The Green–St. Venant strain tensor is symmetric. -/
theorem isSymm_greenStVenant (F : Matrix n n ℝ) : (greenStVenant F).IsSymm := by
  rw [IsSymm, greenStVenant_def, transpose_smul, transpose_sub, transpose_one, transpose_mul,
    transpose_transpose]

/-- Frame-indifference of `greenStVenant` under left multiplication by `Q` with `Qᵀ * Q = 1`. -/
theorem greenStVenant_mul_of_transpose_mul_self_eq_one {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1)
    (F : Matrix n n ℝ) : greenStVenant (Q * F) = greenStVenant F := by
  have hC := rightCauchyGreen_mul_of_transpose_mul_self_eq_one hQ F
  simp only [greenStVenant_def, ← rightCauchyGreen_def, hC]

/-- Orthogonal invariance of `greenStVenant` for `Q ∈ Matrix.orthogonalGroup n ℝ`. -/
theorem greenStVenant_mul_of_mem_orthogonalGroup {Q : Matrix n n ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (F : Matrix n n ℝ) :
    greenStVenant (Q * F) = greenStVenant F :=
  greenStVenant_mul_of_transpose_mul_self_eq_one
    (rightCauchyGreen_eq_one_iff_mem_orthogonalGroup.mpr hQ) F

/-- `greenStVenant Q = 0` iff `Q ∈ Matrix.orthogonalGroup n ℝ`. -/
theorem greenStVenant_eq_zero_iff_mem_orthogonalGroup {Q : Matrix n n ℝ} :
    greenStVenant Q = 0 ↔ Q ∈ Matrix.orthogonalGroup n ℝ := by
  rw [greenStVenant_def, ← rightCauchyGreen_def, smul_eq_zero]
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  simp only [hhalf, false_or, sub_eq_zero, rightCauchyGreen_eq_one_iff_mem_orthogonalGroup]

/-- Nonlinear expansion `greenStVenant (1 + H) = (1 / 2 : ℝ) • (H + Hᵀ + Hᵀ * H)`. -/
theorem greenStVenant_one_add (H : Matrix n n ℝ) :
    greenStVenant (1 + H) = (1 / 2 : ℝ) • (H + Hᵀ + Hᵀ * H) := by
  rw [greenStVenant_def, transpose_add, transpose_one, add_mul, mul_add, mul_add,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  congr 1; abel

end GreenStVenant

/-! ### Infinitesimal Strain, Infinitesimal Rotation, and Exact Quadratic Remainder -/

section InfinitesimalStrainRotation

variable {n : Type*}

/-- The infinitesimal (linearized) strain tensor `(1 / 2 : ℝ) • (H + Hᵀ)`. -/
noncomputable def infinitesimalStrain (H : Matrix n n ℝ) : Matrix n n ℝ := (1 / 2 : ℝ) • (H + Hᵀ)

theorem infinitesimalStrain_def (H : Matrix n n ℝ) :
    infinitesimalStrain H = (1 / 2 : ℝ) • (H + Hᵀ) := by rfl

@[simp, grind =]
theorem infinitesimalStrain_apply (H : Matrix n n ℝ) (i j : n) :
    infinitesimalStrain H i j = (1 / 2 : ℝ) * (H i j + H j i) := by
  simp only [infinitesimalStrain_def, Matrix.smul_apply, Matrix.add_apply, transpose_apply,
    smul_eq_mul]

@[simp, grind =]
theorem infinitesimalStrain_zero : infinitesimalStrain (0 : Matrix n n ℝ) = 0 := by
  simp [infinitesimalStrain_def]

@[simp, grind =]
theorem infinitesimalStrain_transpose (H : Matrix n n ℝ) :
    infinitesimalStrain Hᵀ = infinitesimalStrain H := by
  rw [infinitesimalStrain_def, infinitesimalStrain_def, transpose_transpose, add_comm]

theorem infinitesimalStrain_add (H₁ H₂ : Matrix n n ℝ) :
    infinitesimalStrain (H₁ + H₂) = infinitesimalStrain H₁ + infinitesimalStrain H₂ := by
  ext i j; simp only [infinitesimalStrain_apply, Matrix.add_apply]; ring

/-- The infinitesimal strain tensor is symmetric. -/
theorem isSymm_infinitesimalStrain (H : Matrix n n ℝ) : (infinitesimalStrain H).IsSymm := by
  rw [IsSymm, infinitesimalStrain_def, transpose_smul, transpose_add, transpose_transpose, add_comm]

theorem infinitesimalStrain_eq_self_of_isSymm {H : Matrix n n ℝ} (hH : H.IsSymm) :
    infinitesimalStrain H = H := by
  ext i j; simp only [infinitesimalStrain_apply, hH.apply j i]; ring

theorem infinitesimalStrain_eq_zero_of_transpose_eq_neg {H : Matrix n n ℝ} (hH : Hᵀ = -H) :
    infinitesimalStrain H = 0 := by rw [infinitesimalStrain_def, hH, add_neg_cancel, smul_zero]

@[simp, grind =]
theorem trace_infinitesimalStrain [Fintype n] (H : Matrix n n ℝ) :
    (infinitesimalStrain H).trace = H.trace := by
  rw [infinitesimalStrain_def, trace_smul, trace_add, trace_transpose, smul_eq_mul]; ring

/-- The infinitesimal rotation (spin) tensor `(1 / 2 : ℝ) • (H - Hᵀ)`. -/
noncomputable def infinitesimalRotation (H : Matrix n n ℝ) : Matrix n n ℝ := (1 / 2 : ℝ) • (H - Hᵀ)

theorem infinitesimalRotation_def (H : Matrix n n ℝ) :
    infinitesimalRotation H = (1 / 2 : ℝ) • (H - Hᵀ) := by rfl

@[simp, grind =]
theorem infinitesimalRotation_apply (H : Matrix n n ℝ) (i j : n) :
    infinitesimalRotation H i j = (1 / 2 : ℝ) * (H i j - H j i) := by
  simp only [infinitesimalRotation_def, Matrix.smul_apply, Matrix.sub_apply, transpose_apply,
    smul_eq_mul]

@[simp, grind =]
theorem infinitesimalRotation_zero : infinitesimalRotation (0 : Matrix n n ℝ) = 0 := by
  simp [infinitesimalRotation_def]

@[simp, grind =]
theorem infinitesimalRotation_transpose (H : Matrix n n ℝ) :
    infinitesimalRotation Hᵀ = -infinitesimalRotation H := by
  ext i j; simp only [infinitesimalRotation_apply, transpose_apply, Matrix.neg_apply]; ring

theorem infinitesimalRotation_add (H₁ H₂ : Matrix n n ℝ) :
    infinitesimalRotation (H₁ + H₂) = infinitesimalRotation H₁ + infinitesimalRotation H₂ := by
  ext i j; simp only [infinitesimalRotation_apply, Matrix.add_apply]; ring

/-- The infinitesimal rotation tensor is skew-symmetric. -/
theorem transpose_infinitesimalRotation (H : Matrix n n ℝ) :
    (infinitesimalRotation H)ᵀ = -infinitesimalRotation H := by
  ext i j; simp only [transpose_apply, Matrix.neg_apply, infinitesimalRotation_apply]; ring

@[simp, grind =]
theorem trace_infinitesimalRotation [Fintype n] (H : Matrix n n ℝ) :
    (infinitesimalRotation H).trace = 0 := by
  simp only [trace, diag_apply, infinitesimalRotation_apply, sub_self, mul_zero,
    Finset.sum_const_zero]

theorem infinitesimalRotation_eq_zero_of_isSymm {H : Matrix n n ℝ} (hH : H.IsSymm) :
    infinitesimalRotation H = 0 := by rw [infinitesimalRotation_def, hH.eq, sub_self, smul_zero]

theorem infinitesimalRotation_eq_self_of_transpose_eq_neg {H : Matrix n n ℝ} (hH : Hᵀ = -H) :
    infinitesimalRotation H = H := by
  ext i j
  have hji : H j i = -H i j := by
    simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hH i) j
  simp only [infinitesimalRotation_apply, hji]; ring

/-- `infinitesimalStrain H + infinitesimalRotation H = H`. -/
theorem infinitesimalStrain_add_infinitesimalRotation (H : Matrix n n ℝ) :
    infinitesimalStrain H + infinitesimalRotation H = H := by
  ext i j
  simp only [Matrix.add_apply, infinitesimalStrain_apply, infinitesimalRotation_apply]; ring

/-- Every real square matrix decomposes uniquely as symmetric `S` plus skew-symmetric `A`,
given by `(infinitesimalStrain H, infinitesimalRotation H)`. -/
theorem existsUnique_symm_skew_decomp (H : Matrix n n ℝ) :
    ∃! p : Matrix n n ℝ × Matrix n n ℝ, p.1.IsSymm ∧ p.2ᵀ = -p.2 ∧ p.1 + p.2 = H := by
  refine ⟨(infinitesimalStrain H, infinitesimalRotation H),
    ⟨isSymm_infinitesimalStrain H, transpose_infinitesimalRotation H,
      infinitesimalStrain_add_infinitesimalRotation H⟩, ?_⟩
  rintro ⟨S, A⟩ ⟨hS, hA, hsum⟩
  refine Prod.ext ?_ ?_
  · rw [← hsum, infinitesimalStrain_add, infinitesimalStrain_eq_self_of_isSymm hS,
      infinitesimalStrain_eq_zero_of_transpose_eq_neg hA, add_zero]
  · rw [← hsum, infinitesimalRotation_add, infinitesimalRotation_eq_zero_of_isSymm hS,
      infinitesimalRotation_eq_self_of_transpose_eq_neg hA, zero_add]

end InfinitesimalStrainRotation

section QuadraticRemainderAndEntrywise

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact quadratic remainder `greenStVenant (1 + H) - infinitesimalStrain H = (1/2) • (Hᵀ * H)`. -/
theorem greenStVenant_sub_infinitesimalStrain (H : Matrix n n ℝ) :
    greenStVenant (1 + H) - infinitesimalStrain H = (1 / 2 : ℝ) • (Hᵀ * H) := by
  rw [greenStVenant_one_add, infinitesimalStrain_def, ← smul_sub, add_sub_cancel_left]

/-- The quadratic remainder `greenStVenant (1 + H) - infinitesimalStrain H` is positive
semidefinite. -/
theorem posSemidef_greenStVenant_sub_infinitesimalStrain (H : Matrix n n ℝ) :
    (greenStVenant (1 + H) - infinitesimalStrain H).PosSemidef := by
  rw [greenStVenant_sub_infinitesimalStrain]
  exact (posSemidef_rightCauchyGreen H).smul (by positivity)

/-- Entrywise `O(φ^2)` linearization error bound under `|H k l| ≤ φ`. -/
theorem abs_greenStVenant_sub_infinitesimalStrain_apply_le {H : Matrix n n ℝ} {φ : ℝ}
    (hH : ∀ k l, |H k l| ≤ φ) (i j : n) :
    |(greenStVenant (1 + H) - infinitesimalStrain H : Matrix n n ℝ) i j| ≤
      ((Fintype.card n : ℝ) / 2) * φ ^ 2 := by
  have hφ : 0 ≤ φ := (abs_nonneg (H i i)).trans (hH i i)
  rw [greenStVenant_sub_infinitesimalStrain, Matrix.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (by positivity), Matrix.mul_apply]
  have hsum : |∑ k : n, Hᵀ i k * H k j| ≤ (Fintype.card n : ℝ) * φ ^ 2 := by
    calc |∑ k : n, Hᵀ i k * H k j|
        ≤ ∑ k : n, |Hᵀ i k * H k j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : n, |H k i| * |H k j| :=
          Finset.sum_congr rfl fun k _ ↦ by rw [transpose_apply, abs_mul]
      _ ≤ ∑ _k : n, φ * φ :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul (hH k i) (hH k j) (abs_nonneg _) hφ
      _ = (Fintype.card n : ℝ) * φ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
  linarith

end QuadraticRemainderAndEntrywise

/-! ### Quantitative Frobenius-Norm Bounds and Orthogonality -/

section FrobeniusBounds

open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {n : Type*} [Fintype n]

/-- In the Frobenius inner product, `infinitesimalStrain H` and `infinitesimalRotation H` are
orthogonal. -/
theorem frobenius_inner_infinitesimalStrain_infinitesimalRotation (H : Matrix n n ℝ) :
    ⟪infinitesimalStrain H, infinitesimalRotation H⟫_ℝ = 0 := by
  rw [frobenius_real_inner_eq_sum_mul]
  have hneg :
      ∑ i : n, ∑ j : n, infinitesimalStrain H i j * infinitesimalRotation H i j =
        -(∑ i : n, ∑ j : n, infinitesimalStrain H i j * infinitesimalRotation H i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [infinitesimalStrain_apply, infinitesimalRotation_apply]; ring
  linarith

/-- Frobenius Pythagorean identity:
`‖H‖ ^ 2 = ‖infinitesimalStrain H‖ ^ 2 + ‖infinitesimalRotation H‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_infinitesimalStrain_add_infinitesimalRotation (H : Matrix n n ℝ) :
    ‖H‖ ^ 2 = ‖infinitesimalStrain H‖ ^ 2 + ‖infinitesimalRotation H‖ ^ 2 := by
  conv_lhs => rw [← infinitesimalStrain_add_infinitesimalRotation H]
  rw [norm_add_sq_real, frobenius_inner_infinitesimalStrain_infinitesimalRotation]; ring

/-- Frobenius-norm quadratic linearization error bound:
`‖greenStVenant (1 + H) - infinitesimalStrain H‖ ≤ (1 / 2 : ℝ) * ‖H‖ ^ 2`. -/
theorem frobenius_norm_greenStVenant_sub_infinitesimalStrain_le [DecidableEq n]
    (H : Matrix n n ℝ) :
    ‖greenStVenant (1 + H) - infinitesimalStrain H‖ ≤ (1 / 2 : ℝ) * ‖H‖ ^ 2 := by
  calc ‖greenStVenant (1 + H) - infinitesimalStrain H‖
      = (1 / 2 : ℝ) * ‖Hᵀ * H‖ := by
        rw [greenStVenant_sub_infinitesimalStrain, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
    _ ≤ (1 / 2 : ℝ) * (‖Hᵀ‖ * ‖H‖) := by gcongr; exact frobenius_norm_mul Hᵀ H
    _ = (1 / 2 : ℝ) * ‖H‖ ^ 2 := by rw [frobenius_norm_transpose, sq]

/-- Frobenius-norm `O(φ^2)` linearization error bound under `‖H‖ ≤ φ`. -/
theorem frobenius_norm_greenStVenant_sub_infinitesimalStrain_le_of_le [DecidableEq n]
    {H : Matrix n n ℝ} {φ : ℝ} (hH : ‖H‖ ≤ φ) :
    ‖greenStVenant (1 + H) - infinitesimalStrain H‖ ≤ (1 / 2 : ℝ) * φ ^ 2 := by
  have hsq : ‖H‖ ^ 2 ≤ φ ^ 2 := pow_le_pow_left₀ (norm_nonneg H) hH 2
  linarith [frobenius_norm_greenStVenant_sub_infinitesimalStrain_le H]

/-- Comparison between the Euclidean `ℓ₂` operator norm and the Frobenius norm:
`‖toEuclideanCLM (𝕜 := ℝ) H‖ ≤ ‖H‖`. -/
theorem l2_opNorm_toEuclideanCLM_le_frobenius_norm [DecidableEq n] (H : Matrix n n ℝ) :
    ‖toEuclideanCLM (𝕜 := ℝ) H‖ ≤ ‖H‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg H) fun x ↦ ?_
  have hfrob : ‖H‖ ^ 2 = ∑ i : n, ∑ j : n, H i j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (H i j)).symm
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg H) (norm_nonneg x))).mp ?_
  rw [mul_pow, hfrob, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, toEuclideanCLM_apply_apply]
  simpa only [Real.norm_eq_abs, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ H i j) (fun j ↦ x j)

/-- Reverse comparison: `‖H‖ ≤ √(Fintype.card n : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) H‖`. -/
theorem frobenius_norm_le_sqrt_card_mul_opNorm_toEuclideanCLM [DecidableEq n]
    (H : Matrix n n ℝ) :
    ‖H‖ ≤ √(Fintype.card n : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) H‖ := by
  have hfrob : ‖H‖ ^ 2 = ∑ j : n, ∑ i : n, H i j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ (sq (H i j)).symm
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hfrob]
  calc ∑ j : n, ∑ i : n, H i j ^ 2
      = ∑ j : n, ‖toEuclideanCLM (𝕜 := ℝ) H (PiLp.single 2 j (1 : ℝ))‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs, toEuclideanCLM_apply_apply]; simp [PiLp.single_apply]
    _ ≤ ∑ _j : n, ‖toEuclideanCLM (𝕜 := ℝ) H‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          have hle := (toEuclideanCLM (n := n) (𝕜 := ℝ) H).le_opNorm (PiLp.single 2 j (1 : ℝ))
          simpa [PiLp.norm_single] using pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (Fintype.card n : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) H‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end FrobeniusBounds

/-! ### Euclidean `ℓ₂` Operator-Norm Bounds and Infinitesimal Strain Threshold -/

section L2OperatorAndIstThreshold

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Under `Matrix.Norms.L2Operator`, `‖deformationMatrix χ X‖ = ‖fderiv ℝ χ X‖`. -/
theorem l2_opNorm_deformationMatrix
    (χ : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (X : EuclideanSpace ℝ n) :
    ‖deformationMatrix χ X‖ = ‖fderiv ℝ χ X‖ := by
  rw [l2_opNorm_def]
  exact congrArg norm (ContinuousLinearMap.ext fun v ↦ deformationMatrix_mulVec χ X v)

/-- Under `Matrix.Norms.L2Operator`, `‖rightCauchyGreen F‖ = ‖F‖ ^ 2`. -/
theorem l2_opNorm_rightCauchyGreen {m : Type*} [Fintype m] (F : Matrix m n ℝ) :
    ‖rightCauchyGreen F‖ = ‖F‖ ^ 2 := l2_opNorm_transpose_mul_self F

/-- Under `Matrix.Norms.L2Operator`, `‖infinitesimalStrain H‖ ≤ ‖H‖`. -/
theorem l2_opNorm_infinitesimalStrain_le (H : Matrix n n ℝ) : ‖infinitesimalStrain H‖ ≤ ‖H‖ := by
  calc ‖infinitesimalStrain H‖
      = (1 / 2 : ℝ) * ‖H + Hᵀ‖ := by
        rw [infinitesimalStrain_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ (1 / 2 : ℝ) * (‖H‖ + ‖Hᵀ‖) := by gcongr; exact norm_add_le H Hᵀ
    _ = ‖H‖ := by rw [l2_opNorm_transpose]; ring

/-- Exact Euclidean `ℓ₂` operator-norm formula for the strain linearization error:
`‖greenStVenant (1 + H) - infinitesimalStrain H‖ = (1 / 2 : ℝ) * ‖H‖ ^ 2`. -/
theorem l2_opNorm_greenStVenant_sub_infinitesimalStrain (H : Matrix n n ℝ) :
    ‖greenStVenant (1 + H) - infinitesimalStrain H‖ = (1 / 2 : ℝ) * ‖H‖ ^ 2 := by
  rw [greenStVenant_sub_infinitesimalStrain, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), l2_opNorm_transpose_mul_self]

/-- Euclidean `ℓ₂` operator-norm `O(φ^2)` linearization error bound under `‖H‖ ≤ φ`. -/
theorem l2_opNorm_greenStVenant_sub_infinitesimalStrain_le_of_le {H : Matrix n n ℝ} {φ : ℝ}
    (hH : ‖H‖ ≤ φ) :
    ‖greenStVenant (1 + H) - infinitesimalStrain H‖ ≤ (1 / 2 : ℝ) * φ ^ 2 := by
  rw [l2_opNorm_greenStVenant_sub_infinitesimalStrain]
  linarith [pow_le_pow_left₀ (norm_nonneg H) hH 2]

/-- Infinitesimal Strain Theory (IST) small-gradient threshold predicate: `‖H‖ < ε` under
`Matrix.Norms.L2Operator`. -/
def IsWithinIstThreshold (H : Matrix n n ℝ) (ε : ℝ) : Prop := ‖H‖ < ε

theorem isWithinIstThreshold_def (H : Matrix n n ℝ) (ε : ℝ) :
    IsWithinIstThreshold H ε = (‖H‖ < ε) := by rfl

@[simp, grind =]
theorem isWithinIstThreshold_iff {H : Matrix n n ℝ} {ε : ℝ} :
    IsWithinIstThreshold H ε ↔ ‖H‖ < ε := by rfl

theorem IsWithinIstThreshold.pos {H : Matrix n n ℝ} {ε : ℝ} (h : IsWithinIstThreshold H ε) :
    0 < ε := (norm_nonneg H).trans_lt h

/-- Monotonicity of `IsWithinIstThreshold` in the threshold `ε`. -/
theorem IsWithinIstThreshold.mono {H : Matrix n n ℝ} {ε₁ ε₂ : ℝ}
    (h : IsWithinIstThreshold H ε₁) (hε : ε₁ ≤ ε₂) : IsWithinIstThreshold H ε₂ :=
  lt_of_lt_of_le h hε

theorem isWithinIstThreshold_zero_iff {ε : ℝ} :
    IsWithinIstThreshold (0 : Matrix n n ℝ) ε ↔ 0 < ε := by simp

/-- Strict quadratic `ℓ₂` operator-norm error bound under `IsWithinIstThreshold H ε`. -/
theorem IsWithinIstThreshold.l2_opNorm_greenStVenant_sub_infinitesimalStrain_lt
    {H : Matrix n n ℝ} {ε : ℝ} (h : IsWithinIstThreshold H ε) :
    ‖greenStVenant (1 + H) - infinitesimalStrain H‖ < (1 / 2 : ℝ) * ε ^ 2 := by
  rw [l2_opNorm_greenStVenant_sub_infinitesimalStrain]
  linarith [pow_lt_pow_left₀ h (norm_nonneg H) two_ne_zero]

end L2OperatorAndIstThreshold

/-! ### Frobenius Bridge for `IsWithinIstThreshold` -/

section FrobeniusIstBridge

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Frobenius-norm sufficient condition for `IsWithinIstThreshold`: `‖H‖ < ε` under
`Matrix.Norms.Frobenius` implies `IsWithinIstThreshold H ε`. -/
theorem isWithinIstThreshold_of_frobenius_norm_lt {H : Matrix n n ℝ} {ε : ℝ} (h : ‖H‖ < ε) :
    IsWithinIstThreshold H ε := (l2_opNorm_toEuclideanCLM_le_frobenius_norm H).trans_lt h

/-- Under `IsWithinIstThreshold H ε`, the Frobenius norm of the strain linearization error is
bounded by `(√(Fintype.card n : ℝ) / 2) * ε ^ 2`. -/
theorem IsWithinIstThreshold.frobenius_norm_greenStVenant_sub_infinitesimalStrain_le
    {H : Matrix n n ℝ} {ε : ℝ} (h : IsWithinIstThreshold H ε) :
    ‖greenStVenant (1 + H) - infinitesimalStrain H‖ ≤ (√(Fintype.card n : ℝ) / 2) * ε ^ 2 := by
  have hop : ‖toEuclideanCLM (n := n) (𝕜 := ℝ) (greenStVenant (1 + H) - infinitesimalStrain H)‖ ≤
      (1 / 2 : ℝ) * ε ^ 2 := h.l2_opNorm_greenStVenant_sub_infinitesimalStrain_lt.le
  calc ‖greenStVenant (1 + H) - infinitesimalStrain H‖
      ≤ √(Fintype.card n : ℝ) *
          ‖toEuclideanCLM (n := n) (𝕜 := ℝ) (greenStVenant (1 + H) - infinitesimalStrain H)‖ :=
        frobenius_norm_le_sqrt_card_mul_opNorm_toEuclideanCLM _
    _ ≤ √(Fintype.card n : ℝ) * ((1 / 2 : ℝ) * ε ^ 2) :=
        mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _)
    _ = (√(Fintype.card n : ℝ) / 2) * ε ^ 2 := by ring

end FrobeniusIstBridge

/-! ### Non-Vacuity, Non-Tautology, and Separation Witnesses on `Fin 2` -/

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- Non-vacuity witness on `Fin 2`: `Matrix.diagonal ![(1 / 4 : ℝ), 1 / 2]` is nonzero and
satisfies `IsWithinIstThreshold H 1`. -/
theorem exists_isWithinIstThreshold_fin_two :
    ∃ H : Matrix (Fin 2) (Fin 2) ℝ, H ≠ 0 ∧ IsWithinIstThreshold H 1 := by
  refine ⟨Matrix.diagonal ![(1 / 4 : ℝ), 1 / 2], ?_, ?_⟩
  · intro h; have h0 := congrFun (congrFun h 0) 0; norm_num at h0
  · rw [isWithinIstThreshold_iff, l2_opNorm_diagonal, pi_norm_lt_iff zero_lt_one]
    intro i; fin_cases i <;> norm_num

/-- Non-tautology witness on `Fin 2`: `Matrix.diagonal ![(1 : ℝ), 2]` fails
`IsWithinIstThreshold H 1`. -/
theorem exists_not_isWithinIstThreshold_fin_two :
    ∃ H : Matrix (Fin 2) (Fin 2) ℝ, ¬ IsWithinIstThreshold H 1 := by
  refine ⟨Matrix.diagonal ![(1 : ℝ), 2], ?_⟩
  rw [isWithinIstThreshold_iff, l2_opNorm_diagonal, not_lt]
  have h1 : ‖(![(1 : ℝ), 2] : Fin 2 → ℝ) 1‖ ≤ ‖(![(1 : ℝ), 2] : Fin 2 → ℝ)‖ :=
    norm_le_pi_norm _ 1
  norm_num at h1; linarith

/-- Rigid-rotation separation witness on `Fin 2`: the quarter-turn orthogonal matrix has vanishing
finite strain `greenStVenant Q = 0` yet nonzero `infinitesimalStrain (Q - 1) = -1`. -/
theorem greenStVenant_zero_and_infinitesimalStrain_ne_zero_fin_two :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ greenStVenant Q = 0 ∧
      infinitesimalStrain (Q - 1) = -1 ∧ infinitesimalStrain (Q - 1) ≠ 0 := by
  dsimp only
  have hQ : (Matrix.of ![![(0 : ℝ), -1], ![1, 0]]) ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [← rightCauchyGreen_eq_one_iff_mem_orthogonalGroup]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
  have hlin : infinitesimalStrain (Matrix.of ![![(0 : ℝ), -1], ![1, 0]] - 1) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  refine ⟨hQ, greenStVenant_eq_zero_iff_mem_orthogonalGroup.mpr hQ, hlin, ?_⟩
  rw [hlin]; intro h; have h0 := congrFun (congrFun h 0) 0; norm_num at h0

/-- Separation between `PosSemidef` and `PosDef` for `rightCauchyGreen` on `Fin 2`. -/
theorem posSemidef_and_posDef_rightCauchyGreen_witnesses_fin_two :
    (rightCauchyGreen (Matrix.diagonal ![(1 : ℝ), 0])).PosSemidef ∧
      ¬ (rightCauchyGreen (Matrix.diagonal ![(1 : ℝ), 0])).PosDef ∧
      (rightCauchyGreen (Matrix.diagonal ![(2 : ℝ), 1])).PosDef := by
  refine ⟨posSemidef_rightCauchyGreen _, ?_, ?_⟩ <;>
    (rw [posDef_rightCauchyGreen_iff_det_ne_zero, det_diagonal, Fin.prod_univ_two]; norm_num)

end Witnesses

end Matrix
