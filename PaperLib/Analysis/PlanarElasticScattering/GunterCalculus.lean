module

public import PaperLib.Analysis.PlanarElasticScattering.HelmholtzDecomposition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Tangential Günter Calculus and Closed-Curve Integration by Parts

Skew-symmetric planar Günter matrix `A = [[0, -1], [1, 0]]`, scalar/vector normal and tangential
derivatives, the planar Günter boundary operator `M u`, matrix-valued column differential operators,
the gradient–Hessian commutator, and closed-curve periodic integration by parts on
`EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `Elasticity.gunterMatrix`, `Elasticity.normalDerivScalar`, `Elasticity.tangentialDerivScalar`,
  `Elasticity.normalDerivVec`, `Elasticity.tangentialDerivVec`: skew-symmetric Günter rotation
  matrix and scalar/vector normal and tangential directional derivatives.
- `Elasticity.gunterOp`, `Elasticity.gunterOp_eq_normalDeriv_add_cross_curl_sub_normal_div`,
  `Elasticity.gunterOp_eq_gunterMatrix_mulVec_tangentialDerivVec`,
  `Elasticity.conormalTraction_eq_gunter_decomp`: planar Günter differential operator, cross-curl
  form, tangential-derivative factorization `M u = A (du/ds)`, and conormal traction splitting.
- `Elasticity.matColDiv`, `Elasticity.matNormalDeriv`, `Elasticity.matTangentialDeriv`,
  `Elasticity.matGunterOp`, `Elasticity.matConormalTraction`,
  `Elasticity.normalDerivVec_planarGrad_sub_gunterOp`: matrix differential operators, matrix
  traction splitting, and the gradient–Hessian commutator `∂_n(∇R) - M(∇R) = (ΔR) n`.
- `Elasticity.intervalIntegral_tangentialDerivScalar_mul_eq_neg`,
  `Elasticity.intervalIntegral_matGunterOp_transpose_mulVec_eq`,
  `Elasticity.exists_closedCurve_gunter_ibp_witness`: closed-curve periodic integration by parts for
  scalar fields and Günter matrix operators along `C^1` closed contours with nontrivial witnesses.
-/

@[expose] public section

namespace Elasticity

open Filter InnerProductSpace Matrix
open scoped ContDiff Topology

/-! ### Günter Matrix, Normal Derivatives, and Tangential Derivatives -/

section GunterMatrixAndDirectionalDerivs

/-- Skew-symmetric `2 × 2` Günter matrix `A = [[0, -1], [1, 0]]` over `ℂ`. -/
def gunterMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then -1 else 1

/-- Definitional unfolding of `gunterMatrix`. -/
lemma gunterMatrix_def :
    gunterMatrix = Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then -1 else 1 := rfl

/-- Entrywise evaluation of `gunterMatrix`. -/
@[simp, grind =] lemma gunterMatrix_apply (i j : Fin 2) :
    gunterMatrix i j = if i = j then 0 else if i = 0 then -1 else 1 := rfl

/-- Skew-symmetry `Aᵀ = -A` of the Günter matrix. -/
@[simp, grind =] lemma transpose_gunterMatrix : gunterMatrix.transpose = -gunterMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Matrix square identity `A * A = -I_2` of the Günter matrix. -/
@[simp, grind =] lemma gunterMatrix_mul_self : gunterMatrix * gunterMatrix = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Exponential square identity `A^2 = -I_2` of the Günter matrix. -/
@[simp, grind =] lemma gunterMatrix_sq : gunterMatrix ^ 2 = -1 := by
  rw [sq, gunterMatrix_mul_self]

/-- Determinant `det A = 1` of the Günter matrix. -/
@[simp, grind =] lemma det_gunterMatrix : gunterMatrix.det = 1 := by
  rw [Matrix.det_fin_two]; simp

/-- Trace `tr A = 0` of the Günter matrix. -/
@[simp, grind =] lemma trace_gunterMatrix : gunterMatrix.trace = 0 := by
  rw [Matrix.trace_fin_two]; simp

/-- Entrywise complex conjugation leaves the real-valued Günter matrix invariant. -/
@[simp, grind =] lemma gunterMatrix_map_conj :
    gunterMatrix.map (starRingEnd ℂ) = gunterMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Skew-Hermiticity `A^* = -A` of the Günter matrix. -/
@[simp, grind =] lemma conjTranspose_gunterMatrix :
    gunterMatrix.conjTranspose = -gunterMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Scalar normal directional derivative `∂_ν f(x) = Df(x)(ν)` along `ν ∈ ℝ^2`. -/
noncomputable def normalDerivScalar (nu : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  fderiv ℝ f x nu

/-- Definitional unfolding of `normalDerivScalar`. -/
lemma normalDerivScalar_def (nu : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    normalDerivScalar nu f x = fderiv ℝ f x nu := rfl

/-- Coordinate expansion `∂_ν f(x) = ∑ i, ν_i ∂_i f(x)` (unconditional). -/
lemma normalDerivScalar_eq_sum (nu : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    normalDerivScalar nu f x = ∑ i : Fin 2, (nu i : ℂ) * planarPartial i f x := by
  have hnu : nu = nu 0 • planarBasis 0 + nu 1 • planarBasis 1 :=
    euclideanRealFinTwo_ext (by simp) (by simp)
  rw [normalDerivScalar_def]
  nth_rw 1 [hnu]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul,
    Fin.sum_univ_two, planarPartial_def, planarPartial_def]

/-- Evaluating `normalDerivScalar nu f x` from a Fréchet derivative witness `HasFDerivAt`. -/
lemma _root_.HasFDerivAt.normalDerivScalar {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {f' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : HasFDerivAt f f' x) (nu : EuclideanSpace ℝ (Fin 2)) :
    normalDerivScalar nu f x = f' nu := by
  rw [normalDerivScalar_def, hf.fderiv]

/-- The normal derivative in the zero direction vanishes. -/
@[simp, grind =] lemma normalDerivScalar_zero_dir (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : normalDerivScalar 0 f x = 0 := by
  simp [normalDerivScalar_def]

/-- The normal derivative of a constant scalar function vanishes. -/
@[simp] lemma normalDerivScalar_const (nu : EuclideanSpace ℝ (Fin 2)) (c : ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : normalDerivScalar nu (fun _ ↦ c) x = 0 := by
  simp [normalDerivScalar_def]

/-- The normal derivative of the zero scalar function vanishes. -/
@[simp, grind =] lemma normalDerivScalar_zero (nu : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    normalDerivScalar nu (0 : EuclideanSpace ℝ (Fin 2) → ℂ) x = 0 := by
  simp [normalDerivScalar_def]

/-- Scalar functions agreeing in a neighborhood of `x` have equal normal derivatives at `x`. -/
lemma normalDerivScalar_congr_nhds (nu : EuclideanSpace ℝ (Fin 2))
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (h : f₁ =ᶠ[𝓝 x] f₂) : normalDerivScalar nu f₁ x = normalDerivScalar nu f₂ x := by
  rw [normalDerivScalar_def, normalDerivScalar_def, h.fderiv_eq]

/-- Additivity of `normalDerivScalar` in the direction vector `ν`. -/
lemma normalDerivScalar_add_dir (nu₁ nu₂ : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    normalDerivScalar (nu₁ + nu₂) f x =
      normalDerivScalar nu₁ f x + normalDerivScalar nu₂ f x := by
  rw [normalDerivScalar_def, normalDerivScalar_def, normalDerivScalar_def, map_add]

/-- Real scalar homogeneity of `normalDerivScalar` in the direction vector `ν`. -/
lemma normalDerivScalar_smul_dir (c : ℝ) (nu : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    normalDerivScalar (c • nu) f x = (c : ℂ) * normalDerivScalar nu f x := by
  rw [normalDerivScalar_def, normalDerivScalar_def, map_smul, Complex.real_smul]

/-- Negation commutes with `normalDerivScalar`. -/
@[simp] lemma normalDerivScalar_neg (nu : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    normalDerivScalar nu (fun y ↦ -f y) x = -normalDerivScalar nu f x := by
  simp [normalDerivScalar_eq_sum]

/-- Constant scalar multiplication commutes with `normalDerivScalar`. -/
@[simp] lemma normalDerivScalar_const_mul (nu : EuclideanSpace ℝ (Fin 2)) (c : ℂ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    normalDerivScalar nu (fun y ↦ c * f y) x = c * normalDerivScalar nu f x := by
  simp [normalDerivScalar_eq_sum]; ring

/-- Additivity of `normalDerivScalar` for functions differentiable at `x`. -/
lemma normalDerivScalar_add (nu : EuclideanSpace ℝ (Fin 2))
    {f g : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    normalDerivScalar nu (fun y ↦ f y + g y) x =
      normalDerivScalar nu f x + normalDerivScalar nu g x := by
  rw [normalDerivScalar_def, normalDerivScalar_def, normalDerivScalar_def, fderiv_fun_add hf hg]
  rfl

/-- Subtractivity of `normalDerivScalar` for functions differentiable at `x`. -/
lemma normalDerivScalar_sub (nu : EuclideanSpace ℝ (Fin 2))
    {f g : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    normalDerivScalar nu (fun y ↦ f y - g y) x =
      normalDerivScalar nu f x - normalDerivScalar nu g x := by
  rw [normalDerivScalar_def, normalDerivScalar_def, normalDerivScalar_def, fderiv_fun_sub hf hg]
  rfl

/-- Complex conjugation commutes unconditionally with `normalDerivScalar`. -/
@[simp] lemma normalDerivScalar_conj (nu : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    normalDerivScalar nu (fun y ↦ (starRingEnd ℂ) (f y)) x =
      (starRingEnd ℂ) (normalDerivScalar nu f x) := by
  simp [normalDerivScalar_eq_sum, Complex.conj_ofReal]

/-- Scalar tangential (counterclockwise arc-length) directional derivative
`∂_s f(x) = ∂_{ν^⊥} f(x)` along `ν^⊥ = (-ν_1, ν_0)`. -/
noncomputable def tangentialDerivScalar (nu : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  normalDerivScalar (orthogVec nu) f x

/-- Definitional unfolding of `tangentialDerivScalar`. -/
lemma tangentialDerivScalar_def (nu : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    tangentialDerivScalar nu f x = normalDerivScalar (orthogVec nu) f x := rfl

/-- Coordinate expansion `∂_s f(x) = -ν_1 ∂_0 f(x) + ν_0 ∂_1 f(x)` (unconditional). -/
lemma tangentialDerivScalar_eq (nu : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    tangentialDerivScalar nu f x =
      -(nu 1 : ℂ) * planarPartial 0 f x + (nu 0 : ℂ) * planarPartial 1 f x := by
  rw [tangentialDerivScalar_def, normalDerivScalar_eq_sum, Fin.sum_univ_two]
  simp [orthogVec_zero_apply, orthogVec_one_apply]

/-- Rotating the normal direction twice negates the tangential derivative:
`∂_s(ν^⊥) f = -∂_ν f`. -/
@[simp] lemma tangentialDerivScalar_orthogVec (nu : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    tangentialDerivScalar (orthogVec nu) f x = -normalDerivScalar nu f x := by
  rw [tangentialDerivScalar_def, orthogVec_orthogVec, ← neg_one_smul ℝ nu,
    normalDerivScalar_smul_dir]
  simp

/-- The tangential derivative in the zero direction vanishes. -/
@[simp, grind =] lemma tangentialDerivScalar_zero_dir (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : tangentialDerivScalar 0 f x = 0 := by
  simp [tangentialDerivScalar_def]

/-- The tangential derivative of a constant scalar function vanishes. -/
@[simp] lemma tangentialDerivScalar_const (nu : EuclideanSpace ℝ (Fin 2)) (c : ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : tangentialDerivScalar nu (fun _ ↦ c) x = 0 := by
  simp [tangentialDerivScalar_def]

/-- The tangential derivative of the zero scalar function vanishes. -/
@[simp, grind =] lemma tangentialDerivScalar_zero (nu : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    tangentialDerivScalar nu (0 : EuclideanSpace ℝ (Fin 2) → ℂ) x = 0 := by
  simp [tangentialDerivScalar_def]

/-- Scalar functions agreeing in a neighborhood of `x` have equal tangential derivatives at `x`. -/
lemma tangentialDerivScalar_congr_nhds (nu : EuclideanSpace ℝ (Fin 2))
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (h : f₁ =ᶠ[𝓝 x] f₂) : tangentialDerivScalar nu f₁ x = tangentialDerivScalar nu f₂ x :=
  normalDerivScalar_congr_nhds (orthogVec nu) h

/-- Negation commutes with `tangentialDerivScalar`. -/
@[simp] lemma tangentialDerivScalar_neg (nu : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    tangentialDerivScalar nu (fun y ↦ -f y) x = -tangentialDerivScalar nu f x := by
  simp [tangentialDerivScalar_def]

/-- Constant scalar multiplication commutes with `tangentialDerivScalar`. -/
@[simp] lemma tangentialDerivScalar_const_mul (nu : EuclideanSpace ℝ (Fin 2)) (c : ℂ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    tangentialDerivScalar nu (fun y ↦ c * f y) x = c * tangentialDerivScalar nu f x := by
  simp [tangentialDerivScalar_def]

/-- Additivity of `tangentialDerivScalar` for functions differentiable at `x`. -/
lemma tangentialDerivScalar_add (nu : EuclideanSpace ℝ (Fin 2))
    {f g : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    tangentialDerivScalar nu (fun y ↦ f y + g y) x =
      tangentialDerivScalar nu f x + tangentialDerivScalar nu g x :=
  normalDerivScalar_add (orthogVec nu) hf hg

/-- Subtractivity of `tangentialDerivScalar` for functions differentiable at `x`. -/
lemma tangentialDerivScalar_sub (nu : EuclideanSpace ℝ (Fin 2))
    {f g : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    tangentialDerivScalar nu (fun y ↦ f y - g y) x =
      tangentialDerivScalar nu f x - tangentialDerivScalar nu g x :=
  normalDerivScalar_sub (orthogVec nu) hf hg

/-- Complex conjugation commutes unconditionally with `tangentialDerivScalar`. -/
@[simp] lemma tangentialDerivScalar_conj (nu : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    tangentialDerivScalar nu (fun y ↦ (starRingEnd ℂ) (f y)) x =
      (starRingEnd ℂ) (tangentialDerivScalar nu f x) := by
  simp [tangentialDerivScalar_def]

/-- Vector normal directional derivative `(∂_ν u(x))_i = ∂_ν u_i(x)` along `ν ∈ ℝ^2`. -/
noncomputable def normalDerivVec (nu : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  planarVecMk (normalDerivScalar nu (fun y ↦ u y 0) x) (normalDerivScalar nu (fun y ↦ u y 1) x)

/-- Definitional unfolding of `normalDerivVec`. -/
lemma normalDerivVec_def (nu : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    normalDerivVec nu u x = planarVecMk (normalDerivScalar nu (fun y ↦ u y 0) x)
      (normalDerivScalar nu (fun y ↦ u y 1) x) := rfl

/-- Coordinate evaluation of `normalDerivVec nu u x`. -/
@[simp, grind =] lemma normalDerivVec_apply (nu : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    normalDerivVec nu u x i = normalDerivScalar nu (fun y ↦ u y i) x := by
  fin_cases i <;> rfl

/-- When `u` is Fréchet differentiable at `x`, `normalDerivVec nu u x` coincides with
`fderiv ℝ u x nu`. -/
lemma _root_.DifferentiableAt.normalDerivVec_eq_fderiv
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) (nu : EuclideanSpace ℝ (Fin 2)) :
    normalDerivVec nu u x = fderiv ℝ u x nu := by
  apply euclideanFinTwo_ext
  · simp only [normalDerivVec_apply, normalDerivScalar_def]
    have hproj : HasFDerivAt (fun y ↦ u y 0)
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℂ) 0).comp (fderiv ℝ u x)) x :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℂ) 0).hasFDerivAt.comp x
        hu.hasFDerivAt
    rw [hproj.fderiv]; rfl
  · simp only [normalDerivVec_apply, normalDerivScalar_def]
    have hproj : HasFDerivAt (fun y ↦ u y 1)
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℂ) 1).comp (fderiv ℝ u x)) x :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℂ) 1).hasFDerivAt.comp x
        hu.hasFDerivAt
    rw [hproj.fderiv]; rfl

/-- The vector normal derivative in the zero direction vanishes. -/
@[simp, grind =] lemma normalDerivVec_zero_dir
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    normalDerivVec 0 u x = 0 := euclideanFinTwo_ext (by simp) (by simp)

/-- The vector normal derivative of a constant vector field vanishes. -/
@[simp] lemma normalDerivVec_const (nu : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : normalDerivVec nu (fun _ ↦ v) x = 0 :=
  euclideanFinTwo_ext (by simp) (by simp)

/-- The vector normal derivative of the zero vector field vanishes. -/
@[simp, grind =] lemma normalDerivVec_zero (nu : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    normalDerivVec nu (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) x = 0 :=
  euclideanFinTwo_ext (by simp) (by simp)

/-- Vector fields agreeing in a neighborhood of `x` have equal normal derivatives at `x`. -/
lemma normalDerivVec_congr_nhds (nu : EuclideanSpace ℝ (Fin 2))
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (h : u₁ =ᶠ[𝓝 x] u₂) :
    normalDerivVec nu u₁ x = normalDerivVec nu u₂ x :=
  euclideanFinTwo_ext
    (normalDerivScalar_congr_nhds nu (h.mono fun _ hy ↦ congr_arg (fun w ↦ w 0) hy))
    (normalDerivScalar_congr_nhds nu (h.mono fun _ hy ↦ congr_arg (fun w ↦ w 1) hy))

/-- Negation commutes with `normalDerivVec`. -/
@[simp] lemma normalDerivVec_neg (nu : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    normalDerivVec nu (fun y ↦ -u y) x = -normalDerivVec nu u x :=
  euclideanFinTwo_ext (by simp) (by simp)

/-- Constant complex scalar multiplication commutes with `normalDerivVec`. -/
@[simp] lemma normalDerivVec_const_smul (nu : EuclideanSpace ℝ (Fin 2)) (c : ℂ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    normalDerivVec nu (fun y ↦ c • u y) x = c • normalDerivVec nu u x :=
  euclideanFinTwo_ext (by simp) (by simp)

/-- Additivity of `normalDerivVec` for vector fields differentiable at `x`. -/
lemma normalDerivVec_add (nu : EuclideanSpace ℝ (Fin 2))
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (h₁ : DifferentiableAt ℝ u₁ x)
    (h₂ : DifferentiableAt ℝ u₂ x) :
    normalDerivVec nu (fun y ↦ u₁ y + u₂ y) x = normalDerivVec nu u₁ x + normalDerivVec nu u₂ x :=
  euclideanFinTwo_ext
    (by simp [normalDerivScalar_add nu (h₁.coord 0) (h₂.coord 0)])
    (by simp [normalDerivScalar_add nu (h₁.coord 1) (h₂.coord 1)])

/-- Subtractivity of `normalDerivVec` for vector fields differentiable at `x`. -/
lemma normalDerivVec_sub (nu : EuclideanSpace ℝ (Fin 2))
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (h₁ : DifferentiableAt ℝ u₁ x)
    (h₂ : DifferentiableAt ℝ u₂ x) :
    normalDerivVec nu (fun y ↦ u₁ y - u₂ y) x = normalDerivVec nu u₁ x - normalDerivVec nu u₂ x :=
  euclideanFinTwo_ext
    (by simp [normalDerivScalar_sub nu (h₁.coord 0) (h₂.coord 0)])
    (by simp [normalDerivScalar_sub nu (h₁.coord 1) (h₂.coord 1)])

/-- Vector tangential directional derivative `du/ds(x) = ∂_{ν^⊥} u(x)` along `ν^⊥`. -/
noncomputable def tangentialDerivVec (nu : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  normalDerivVec (orthogVec nu) u x

/-- Definitional unfolding of `tangentialDerivVec`. -/
lemma tangentialDerivVec_def (nu : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    tangentialDerivVec nu u x = normalDerivVec (orthogVec nu) u x := rfl

/-- Coordinate evaluation of `tangentialDerivVec nu u x`. -/
@[simp, grind =] lemma tangentialDerivVec_apply (nu : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    tangentialDerivVec nu u x i = tangentialDerivScalar nu (fun y ↦ u y i) x := by
  fin_cases i <;> rfl

/-- When `u` is Fréchet differentiable at `x`, `tangentialDerivVec nu u x` coincides with
`fderiv ℝ u x (orthogVec nu)`. -/
lemma _root_.DifferentiableAt.tangentialDerivVec_eq_fderiv
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) (nu : EuclideanSpace ℝ (Fin 2)) :
    tangentialDerivVec nu u x = fderiv ℝ u x (orthogVec nu) :=
  hu.normalDerivVec_eq_fderiv (orthogVec nu)

/-- The vector tangential derivative in the zero direction vanishes. -/
@[simp, grind =] lemma tangentialDerivVec_zero_dir
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    tangentialDerivVec 0 u x = 0 := by
  simp [tangentialDerivVec_def]

/-- The vector tangential derivative of a constant vector field vanishes. -/
@[simp] lemma tangentialDerivVec_const (nu : EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    tangentialDerivVec nu (fun _ ↦ v) x = 0 := by
  simp [tangentialDerivVec_def]

/-- The vector tangential derivative of the zero vector field vanishes. -/
@[simp, grind =] lemma tangentialDerivVec_zero (nu : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    tangentialDerivVec nu (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) x = 0 := by
  simp [tangentialDerivVec_def]

/-- Vector fields agreeing in a neighborhood of `x` have equal tangential derivatives at `x`. -/
lemma tangentialDerivVec_congr_nhds (nu : EuclideanSpace ℝ (Fin 2))
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (h : u₁ =ᶠ[𝓝 x] u₂) :
    tangentialDerivVec nu u₁ x = tangentialDerivVec nu u₂ x :=
  normalDerivVec_congr_nhds (orthogVec nu) h

/-- Negation commutes with `tangentialDerivVec`. -/
@[simp] lemma tangentialDerivVec_neg (nu : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    tangentialDerivVec nu (fun y ↦ -u y) x = -tangentialDerivVec nu u x := by
  simp [tangentialDerivVec_def]

/-- Constant complex scalar multiplication commutes with `tangentialDerivVec`. -/
@[simp] lemma tangentialDerivVec_const_smul (nu : EuclideanSpace ℝ (Fin 2)) (c : ℂ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    tangentialDerivVec nu (fun y ↦ c • u y) x = c • tangentialDerivVec nu u x := by
  simp [tangentialDerivVec_def]

/-- Additivity of `tangentialDerivVec` for vector fields differentiable at `x`. -/
lemma tangentialDerivVec_add (nu : EuclideanSpace ℝ (Fin 2))
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (h₁ : DifferentiableAt ℝ u₁ x)
    (h₂ : DifferentiableAt ℝ u₂ x) :
    tangentialDerivVec nu (fun y ↦ u₁ y + u₂ y) x =
      tangentialDerivVec nu u₁ x + tangentialDerivVec nu u₂ x :=
  normalDerivVec_add (orthogVec nu) h₁ h₂

/-- Subtractivity of `tangentialDerivVec` for vector fields differentiable at `x`. -/
lemma tangentialDerivVec_sub (nu : EuclideanSpace ℝ (Fin 2))
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (h₁ : DifferentiableAt ℝ u₁ x)
    (h₂ : DifferentiableAt ℝ u₂ x) :
    tangentialDerivVec nu (fun y ↦ u₁ y - u₂ y) x =
      tangentialDerivVec nu u₁ x - tangentialDerivVec nu u₂ x :=
  normalDerivVec_sub (orthogVec nu) h₁ h₂

end GunterMatrixAndDirectionalDerivs

/-! ### Planar Günter Differential Operator and Conormal Traction Decomposition -/

section GunterOperator

/-- Planar Günter surface differential operator
`(M(∂, ν) u)_i(x) = ∑ j, (ν_j ∂_i u_j(x) - ν_i ∂_j u_j(x))`. -/
noncomputable def gunterOp (nu : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    ∑ j : Fin 2, ((nu j : ℂ) * planarPartial i (fun y ↦ u y j) x -
      (nu i : ℂ) * planarPartial j (fun y ↦ u y j) x)

/-- Definitional unfolding of `gunterOp`. -/
lemma gunterOp_def (nu : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    gunterOp nu u x = WithLp.toLp 2 fun i ↦
      ∑ j : Fin 2, ((nu j : ℂ) * planarPartial i (fun y ↦ u y j) x -
        (nu i : ℂ) * planarPartial j (fun y ↦ u y j) x) := rfl

/-- Coordinate evaluation of `gunterOp nu u x`. -/
@[simp, grind =] lemma gunterOp_apply (nu : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    gunterOp nu u x i =
      ∑ j : Fin 2, ((nu j : ℂ) * planarPartial i (fun y ↦ u y j) x -
        (nu i : ℂ) * planarPartial j (fun y ↦ u y j) x) := rfl

/-- Zeroth coordinate `(M(∂, ν) u)_0 = ν_1 ∂_0 u_1 - ν_0 ∂_1 u_1` of `gunterOp`. -/
lemma gunterOp_zero_apply (nu : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    gunterOp nu u x 0 = (nu 1 : ℂ) * planarPartial 0 (fun y ↦ u y 1) x -
      (nu 0 : ℂ) * planarPartial 1 (fun y ↦ u y 1) x := by
  rw [gunterOp_apply, Fin.sum_univ_two]; ring

/-- First coordinate `(M(∂, ν) u)_1 = ν_0 ∂_1 u_0 - ν_1 ∂_0 u_0` of `gunterOp`. -/
lemma gunterOp_one_apply (nu : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    gunterOp nu u x 1 = (nu 0 : ℂ) * planarPartial 1 (fun y ↦ u y 0) x -
      (nu 1 : ℂ) * planarPartial 0 (fun y ↦ u y 0) x := by
  rw [gunterOp_apply, Fin.sum_univ_two]; ring

/-- The Günter operator vanishes for the zero direction `ν = 0`. -/
@[simp, grind =] lemma gunterOp_zero_dir
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    gunterOp 0 u x = 0 := euclideanFinTwo_ext (by simp) (by simp)

/-- The Günter operator of a constant vector field vanishes. -/
@[simp] lemma gunterOp_const (nu : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : gunterOp nu (fun _ ↦ v) x = 0 :=
  euclideanFinTwo_ext (by simp) (by simp)

/-- The Günter operator of the zero vector field vanishes. -/
@[simp, grind =] lemma gunterOp_zero (nu : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    gunterOp nu (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) x = 0 :=
  euclideanFinTwo_ext (by simp) (by simp)

/-- Vector fields agreeing in a neighborhood of `x` have the same Günter derivative at `x`. -/
lemma gunterOp_congr_nhds (nu : EuclideanSpace ℝ (Fin 2))
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (h : u₁ =ᶠ[𝓝 x] u₂) :
    gunterOp nu u₁ x = gunterOp nu u₂ x := by
  apply euclideanFinTwo_ext <;>
    (simp only [gunterOp_zero_apply, gunterOp_one_apply];
     simp only [planarPartial_congr_nhds 0 (h.mono fun _ hy ↦ congr_arg (fun w ↦ w 0) hy),
       planarPartial_congr_nhds 0 (h.mono fun _ hy ↦ congr_arg (fun w ↦ w 1) hy),
       planarPartial_congr_nhds 1 (h.mono fun _ hy ↦ congr_arg (fun w ↦ w 0) hy),
       planarPartial_congr_nhds 1 (h.mono fun _ hy ↦ congr_arg (fun w ↦ w 1) hy)])

/-- Negation commutes with `gunterOp`. -/
@[simp] lemma gunterOp_neg (nu : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    gunterOp nu (fun y ↦ -u y) x = -gunterOp nu u x :=
  euclideanFinTwo_ext (by simp only [gunterOp_zero_apply, PiLp.neg_apply, planarPartial_neg]; ring)
    (by simp only [gunterOp_one_apply, PiLp.neg_apply, planarPartial_neg]; ring)

/-- Constant complex scalar multiplication commutes with `gunterOp`. -/
@[simp] lemma gunterOp_const_smul (nu : EuclideanSpace ℝ (Fin 2)) (c : ℂ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    gunterOp nu (fun y ↦ c • u y) x = c • gunterOp nu u x :=
  euclideanFinTwo_ext
    (by
      simp only [gunterOp_zero_apply, PiLp.smul_apply, smul_eq_mul, planarPartial_const_mul]
      ring)
    (by
      simp only [gunterOp_one_apply, PiLp.smul_apply, smul_eq_mul, planarPartial_const_mul]
      ring)

/-- Real scalar homogeneity of `gunterOp` in the direction vector `ν`. -/
lemma gunterOp_smul_dir (c : ℝ) (nu : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    gunterOp (c • nu) u x = (c : ℂ) • gunterOp nu u x :=
  euclideanFinTwo_ext
    (by simp only [gunterOp_zero_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; ring)
    (by simp only [gunterOp_one_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; ring)

/-- Additivity of `gunterOp` in the direction vector `ν`. -/
lemma gunterOp_add_dir (nu₁ nu₂ : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    gunterOp (nu₁ + nu₂) u x = gunterOp nu₁ u x + gunterOp nu₂ u x :=
  euclideanFinTwo_ext (by simp only [gunterOp_zero_apply, PiLp.add_apply]; push_cast; ring)
    (by simp only [gunterOp_one_apply, PiLp.add_apply]; push_cast; ring)

/-- Additivity of `gunterOp` for displacement fields differentiable at `x`. -/
lemma gunterOp_add (nu : EuclideanSpace ℝ (Fin 2))
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (h₁ : DifferentiableAt ℝ u₁ x)
    (h₂ : DifferentiableAt ℝ u₂ x) :
    gunterOp nu (fun y ↦ u₁ y + u₂ y) x = gunterOp nu u₁ x + gunterOp nu u₂ x := by
  apply euclideanFinTwo_ext
  · simp only [gunterOp_zero_apply, PiLp.add_apply,
      planarPartial_add 0 (h₁.coord 1) (h₂.coord 1),
      planarPartial_add 1 (h₁.coord 1) (h₂.coord 1)]
    ring
  · simp only [gunterOp_one_apply, PiLp.add_apply,
      planarPartial_add 1 (h₁.coord 0) (h₂.coord 0),
      planarPartial_add 0 (h₁.coord 0) (h₂.coord 0)]
    ring

/-- Subtractivity of `gunterOp` for displacement fields differentiable at `x`. -/
lemma gunterOp_sub (nu : EuclideanSpace ℝ (Fin 2))
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (h₁ : DifferentiableAt ℝ u₁ x)
    (h₂ : DifferentiableAt ℝ u₂ x) :
    gunterOp nu (fun y ↦ u₁ y - u₂ y) x = gunterOp nu u₁ x - gunterOp nu u₂ x := by
  apply euclideanFinTwo_ext
  · simp only [gunterOp_zero_apply, PiLp.sub_apply,
      planarPartial_sub 0 (h₁.coord 1) (h₂.coord 1),
      planarPartial_sub 1 (h₁.coord 1) (h₂.coord 1)]
    ring
  · simp only [gunterOp_one_apply, PiLp.sub_apply,
      planarPartial_sub 1 (h₁.coord 0) (h₂.coord 0),
      planarPartial_sub 0 (h₁.coord 0) (h₂.coord 0)]
    ring

/-- Planar cross-curl identity for the Günter operator:
`M(∂, ν) u(x) = ∂_ν u(x) + ν × (curl_2 u)(x) - (div u(x)) ν`,
where `ν × (0, 0, c) = c (ν_1, -ν_0)`. -/
theorem gunterOp_eq_normalDeriv_add_cross_curl_sub_normal_div (nu : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    gunterOp nu u x =
      normalDerivVec nu u x + planarCurl u x • planarVecMk (nu 1 : ℂ) (-(nu 0 : ℂ)) -
        planarDiv u x • realToComplexVec nu := by
  apply euclideanFinTwo_ext
  · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      gunterOp_zero_apply, normalDerivVec_apply, normalDerivScalar_eq_sum, Fin.sum_univ_two,
      planarCurl_def, planarVecMk_zero_apply, planarDiv_def, realToComplexVec_apply]
    ring
  · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      gunterOp_one_apply, normalDerivVec_apply, normalDerivScalar_eq_sum, Fin.sum_univ_two,
      planarCurl_def, planarVecMk_one_apply, planarDiv_def, realToComplexVec_apply]
    ring

/-- Tangential factorization of the Günter operator: `M(∂, ν) u(x) = A (du/ds)(x)`
for `A = gunterMatrix`. -/
theorem gunterOp_eq_gunterMatrix_mulVec_tangentialDerivVec (nu : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    gunterOp nu u x = WithLp.toLp 2 (gunterMatrix *ᵥ tangentialDerivVec nu u x) := by
  apply euclideanFinTwo_ext
  · simp only [gunterOp_zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      gunterMatrix_apply, tangentialDerivVec_apply, tangentialDerivScalar_eq]
    norm_num; ring
  · simp only [gunterOp_one_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      gunterMatrix_apply, tangentialDerivVec_apply, tangentialDerivScalar_eq]
    norm_num; ring

/-- Conormal traction decomposition:
`T_{λ,μ}(u, ν)(x) = (λ + μ) (div u(x)) ν + μ ∂_ν u(x) + μ M(∂, ν) u(x)`. -/
theorem conormalTraction_eq_gunter_decomp (lam mu : ℝ) (nu : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    conormalTraction lam mu u nu x =
      ((lam + mu : ℝ) : ℂ) • (planarDiv u x • realToComplexVec nu) +
        (mu : ℂ) • normalDerivVec nu u x + (mu : ℂ) • gunterOp nu u x := by
  apply euclideanFinTwo_ext
  · simp only [conormalTraction_apply_eq_div_add_strain, Fin.sum_univ_two,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, realToComplexVec_apply,
      normalDerivVec_apply, normalDerivScalar_eq_sum, gunterOp_zero_apply, planarDiv_def]
    push_cast; ring
  · simp only [conormalTraction_apply_eq_div_add_strain, Fin.sum_univ_two,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, realToComplexVec_apply,
      normalDerivVec_apply, normalDerivScalar_eq_sum, gunterOp_one_apply, planarDiv_def]
    push_cast; ring

end GunterOperator

/-! ### Matrix Differential Operators and the Gradient–Hessian Commutator -/

section MatrixOperatorsAndCommutator

/-- Column-wise planar divergence `(∇ · E(x))_j = ∑ i, ∂_i E_{ij}(x)` of a `2 × 2` matrix field. -/
noncomputable def matColDiv (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun j ↦ ∑ i : Fin 2, planarPartial i (fun y ↦ E y i j) x

/-- Definitional unfolding of `matColDiv`. -/
lemma matColDiv_def (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    matColDiv E x = WithLp.toLp 2 fun j ↦ ∑ i : Fin 2, planarPartial i (fun y ↦ E y i j) x := rfl

/-- Coordinate evaluation of `matColDiv E x`. -/
@[simp, grind =] lemma matColDiv_apply (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    matColDiv E x j = ∑ i : Fin 2, planarPartial i (fun y ↦ E y i j) x := rfl

/-- Column-wise divergence coincides with `planarDiv` applied to each column of `E`. -/
lemma matColDiv_eq_planarDiv_col (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    matColDiv E x j = planarDiv (fun y ↦ planarVecMk (E y 0 j) (E y 1 j)) x := by
  rw [matColDiv_apply, Fin.sum_univ_two, planarDiv_def]; rfl

/-- Column-wise divergence of a constant matrix field vanishes. -/
@[simp] lemma matColDiv_const (M : Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matColDiv (fun _ ↦ M) x = 0 := euclideanFinTwo_ext (by simp) (by simp)

/-- Column-wise divergence of the zero matrix field vanishes. -/
@[simp, grind =] lemma matColDiv_zero (x : EuclideanSpace ℝ (Fin 2)) :
    matColDiv (0 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) x = 0 :=
  euclideanFinTwo_ext (by simp) (by simp)

/-- Negation commutes with `matColDiv`. -/
@[simp] lemma matColDiv_neg (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : matColDiv (fun y ↦ -E y) x = -matColDiv E x :=
  euclideanFinTwo_ext (by simp) (by simp)

/-- Constant scalar multiplication commutes with `matColDiv`. -/
@[simp] lemma matColDiv_const_smul (c : ℂ)
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matColDiv (fun y ↦ c • E y) x = c • matColDiv E x :=
  euclideanFinTwo_ext (by simp; ring) (by simp; ring)

/-- Matrix fields agreeing in a neighborhood of `x` have the same column divergence at `x`. -/
lemma matColDiv_congr_nhds {E₁ E₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (h : E₁ =ᶠ[𝓝 x] E₂) : matColDiv E₁ x = matColDiv E₂ x := by
  apply euclideanFinTwo_ext <;>
    (simp only [matColDiv_apply, Fin.sum_univ_two];
     rw [planarPartial_congr_nhds 0 (h.mono fun _ hy ↦ by rw [hy]),
       planarPartial_congr_nhds 1 (h.mono fun _ hy ↦ by rw [hy])])

/-- Column-wise divergence of a scalar multiple of the identity `f(y) I_2` equals `∇f(x)`. -/
@[simp] lemma matColDiv_smul_one (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    matColDiv (fun y ↦ f y • (1 : Matrix (Fin 2) (Fin 2) ℂ)) x = planarGrad f x := by
  apply euclideanFinTwo_ext <;> simp [Fin.sum_univ_two]

/-- Entrywise normal derivative `(∂_ν E(x))_{ij} = ∂_ν E_{ij}(x)` of a `2 × 2` matrix field. -/
noncomputable def matNormalDeriv (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ normalDerivScalar nu (fun y ↦ E y i j) x

/-- Definitional unfolding of `matNormalDeriv`. -/
lemma matNormalDeriv_def (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matNormalDeriv nu E x = Matrix.of fun i j ↦ normalDerivScalar nu (fun y ↦ E y i j) x := rfl

/-- Entrywise evaluation of `matNormalDeriv nu E x`. -/
@[simp, grind =] lemma matNormalDeriv_apply (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    matNormalDeriv nu E x i j = normalDerivScalar nu (fun y ↦ E y i j) x := rfl

/-- The matrix normal derivative in the zero direction vanishes. -/
@[simp, grind =] lemma matNormalDeriv_zero_dir
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matNormalDeriv 0 E x = 0 := by ext i j; simp

/-- The matrix normal derivative of a constant matrix field vanishes. -/
@[simp] lemma matNormalDeriv_const (nu : EuclideanSpace ℝ (Fin 2))
    (M : Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matNormalDeriv nu (fun _ ↦ M) x = 0 := by ext i j; simp

/-- The matrix normal derivative of the zero matrix field vanishes. -/
@[simp, grind =] lemma matNormalDeriv_zero (nu : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    matNormalDeriv nu (0 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) x = 0 := by
  ext i j; simp

/-- Negation commutes with `matNormalDeriv`. -/
@[simp] lemma matNormalDeriv_neg (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matNormalDeriv nu (fun y ↦ -E y) x = -matNormalDeriv nu E x := by ext i j; simp

/-- Constant complex scalar multiplication commutes with `matNormalDeriv`. -/
@[simp] lemma matNormalDeriv_const_smul (nu : EuclideanSpace ℝ (Fin 2)) (c : ℂ)
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matNormalDeriv nu (fun y ↦ c • E y) x = c • matNormalDeriv nu E x := by ext i j; simp

/-- Matrix fields agreeing in a neighborhood of `x` have the same `matNormalDeriv` at `x`. -/
lemma matNormalDeriv_congr_nhds (nu : EuclideanSpace ℝ (Fin 2))
    {E₁ E₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (h : E₁ =ᶠ[𝓝 x] E₂) :
    matNormalDeriv nu E₁ x = matNormalDeriv nu E₂ x := by
  ext i j
  exact normalDerivScalar_congr_nhds nu (h.mono fun _ hy ↦ congr_arg (fun M ↦ M i j) hy)

/-- Matrix normal derivative commutes with matrix transposition. -/
@[simp] lemma matNormalDeriv_transpose (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matNormalDeriv nu (fun y ↦ (E y).transpose) x = (matNormalDeriv nu E x).transpose := rfl

/-- Normal derivative of a scalar multiple of the identity `f(y) I_2`. -/
@[simp] lemma matNormalDeriv_smul_one (nu : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matNormalDeriv nu (fun y ↦ f y • (1 : Matrix (Fin 2) (Fin 2) ℂ)) x =
      normalDerivScalar nu f x • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Entrywise tangential derivative `(dE/ds(x))_{ij} = ∂_{ν^⊥} E_{ij}(x)` of a `2 × 2` matrix
field along `ν^⊥`. -/
noncomputable def matTangentialDeriv (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  matNormalDeriv (orthogVec nu) E x

/-- Definitional unfolding of `matTangentialDeriv`. -/
lemma matTangentialDeriv_def (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matTangentialDeriv nu E x = matNormalDeriv (orthogVec nu) E x := rfl

/-- Entrywise evaluation of `matTangentialDeriv nu E x`. -/
@[simp, grind =] lemma matTangentialDeriv_apply (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    matTangentialDeriv nu E x i j = tangentialDerivScalar nu (fun y ↦ E y i j) x := rfl

/-- The matrix tangential derivative in the zero direction vanishes. -/
@[simp, grind =] lemma matTangentialDeriv_zero_dir
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matTangentialDeriv 0 E x = 0 := by ext i j; simp

/-- The matrix tangential derivative of a constant matrix field vanishes. -/
@[simp] lemma matTangentialDeriv_const (nu : EuclideanSpace ℝ (Fin 2))
    (M : Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matTangentialDeriv nu (fun _ ↦ M) x = 0 := by ext i j; simp

/-- The matrix tangential derivative of the zero matrix field vanishes. -/
@[simp, grind =] lemma matTangentialDeriv_zero (nu : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    matTangentialDeriv nu (0 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) x = 0 := by
  ext i j; simp

/-- Negation commutes with `matTangentialDeriv`. -/
@[simp] lemma matTangentialDeriv_neg (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matTangentialDeriv nu (fun y ↦ -E y) x = -matTangentialDeriv nu E x := by ext i j; simp

/-- Constant complex scalar multiplication commutes with `matTangentialDeriv`. -/
@[simp] lemma matTangentialDeriv_const_smul (nu : EuclideanSpace ℝ (Fin 2)) (c : ℂ)
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matTangentialDeriv nu (fun y ↦ c • E y) x = c • matTangentialDeriv nu E x := by
  ext i j; simp

/-- Matrix tangential derivative commutes with matrix transposition. -/
@[simp] lemma matTangentialDeriv_transpose (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matTangentialDeriv nu (fun y ↦ (E y).transpose) x =
      (matTangentialDeriv nu E x).transpose := rfl

/-- Tangential derivative of a scalar multiple of the identity `f(y) I_2`. -/
@[simp] lemma matTangentialDeriv_smul_one (nu : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matTangentialDeriv nu (fun y ↦ f y • (1 : Matrix (Fin 2) (Fin 2) ℂ)) x =
      tangentialDerivScalar nu f x • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  matNormalDeriv_smul_one (orthogVec nu) f x

/-- Column-wise planar Günter operator on a `2 × 2` matrix field:
`(M(∂, ν) E(x))_{ij} = ∑ l, (ν_l ∂_i E_{lj}(x) - ν_i ∂_l E_{lj}(x))`. -/
noncomputable def matGunterOp (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    ∑ l : Fin 2, ((nu l : ℂ) * planarPartial i (fun y ↦ E y l j) x -
      (nu i : ℂ) * planarPartial l (fun y ↦ E y l j) x)

/-- Definitional unfolding of `matGunterOp`. -/
lemma matGunterOp_def (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matGunterOp nu E x = Matrix.of fun i j ↦
      ∑ l : Fin 2, ((nu l : ℂ) * planarPartial i (fun y ↦ E y l j) x -
        (nu i : ℂ) * planarPartial l (fun y ↦ E y l j) x) := rfl

/-- Entrywise evaluation of `matGunterOp nu E x`. -/
@[simp, grind =] lemma matGunterOp_apply (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    matGunterOp nu E x i j =
      ∑ l : Fin 2, ((nu l : ℂ) * planarPartial i (fun y ↦ E y l j) x -
        (nu i : ℂ) * planarPartial l (fun y ↦ E y l j) x) := rfl

/-- Each column of `matGunterOp nu E x` is `gunterOp` applied to the corresponding column of `E`. -/
lemma matGunterOp_apply_eq_gunterOp (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    matGunterOp nu E x i j = gunterOp nu (fun y ↦ planarVecMk (E y 0 j) (E y 1 j)) x i := by
  rw [matGunterOp_apply, gunterOp_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  fin_cases l <;> rfl

/-- The matrix Günter operator vanishes for the zero direction `ν = 0`. -/
@[simp, grind =] lemma matGunterOp_zero_dir
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matGunterOp 0 E x = 0 := by ext i j; simp

/-- The matrix Günter operator of a constant matrix field vanishes. -/
@[simp] lemma matGunterOp_const (nu : EuclideanSpace ℝ (Fin 2))
    (M : Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matGunterOp nu (fun _ ↦ M) x = 0 := by ext i j; simp

/-- The matrix Günter operator of the zero matrix field vanishes. -/
@[simp, grind =] lemma matGunterOp_zero (nu : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    matGunterOp nu (0 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) x = 0 := by
  ext i j; simp

/-- Negation commutes with `matGunterOp`. -/
@[simp] lemma matGunterOp_neg (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matGunterOp nu (fun y ↦ -E y) x = -matGunterOp nu E x := by
  ext i j; simp; ring

/-- Constant complex scalar multiplication commutes with `matGunterOp`. -/
@[simp] lemma matGunterOp_const_smul (nu : EuclideanSpace ℝ (Fin 2)) (c : ℂ)
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matGunterOp nu (fun y ↦ c • E y) x = c • matGunterOp nu E x := by
  ext i j; simp; ring

/-- Matrix tangential factorization `M(∂, ν) E(x) = A * (dE/ds)(x)` for `A = gunterMatrix`. -/
theorem matGunterOp_eq_gunterMatrix_mul_matTangentialDeriv (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matGunterOp nu E x = gunterMatrix * matTangentialDeriv nu E x := by
  ext i j
  rw [matGunterOp_apply_eq_gunterOp, gunterOp_eq_gunterMatrix_mulVec_tangentialDerivVec]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    tangentialDerivVec_apply, matTangentialDeriv_apply]
  rfl

/-- Transpose relation `(M(∂, ν) E(x))ᵀ = -(dE/ds(x))ᵀ * A` from `Aᵀ = -A`. -/
theorem transpose_matGunterOp (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    (matGunterOp nu E x).transpose = -(matTangentialDeriv nu E x).transpose * gunterMatrix := by
  rw [matGunterOp_eq_gunterMatrix_mul_matTangentialDeriv, Matrix.transpose_mul,
    transpose_gunterMatrix, Matrix.mul_neg, Matrix.neg_mul]

/-- Matrix Günter operator on a scalar multiple of the identity:
`M(∂, ν)(f(y) I_2) = (∂_s f(x)) A`. -/
@[simp] theorem matGunterOp_smul_one (nu : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matGunterOp nu (fun y ↦ f y • (1 : Matrix (Fin 2) (Fin 2) ℂ)) x =
      tangentialDerivScalar nu f x • gunterMatrix := by
  rw [matGunterOp_eq_gunterMatrix_mul_matTangentialDeriv, matTangentialDeriv_smul_one,
    Matrix.mul_smul, Matrix.mul_one]

/-- Skew-symmetry of the Günter operator on scalar multiples of the identity:
`(M(∂, ν)(f(y) I_2))ᵀ = -M(∂, ν)(f(y) I_2)`. -/
theorem transpose_matGunterOp_smul_one (nu : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    (matGunterOp nu (fun y ↦ f y • (1 : Matrix (Fin 2) (Fin 2) ℂ)) x).transpose =
      -matGunterOp nu (fun y ↦ f y • (1 : Matrix (Fin 2) (Fin 2) ℂ)) x := by
  rw [matGunterOp_smul_one, Matrix.transpose_smul, transpose_gunterMatrix, smul_neg]

/-- Column-wise matrix conormal traction `(T_{λ,μ}(E, ν))_{ij}` applying `conormalTraction` to
each column of `E`. -/
noncomputable def matConormalTraction (lam mu : ℝ) (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ conormalTraction lam mu (fun y ↦ planarVecMk (E y 0 j) (E y 1 j)) nu x i

/-- Definitional unfolding of `matConormalTraction`. -/
lemma matConormalTraction_def (lam mu : ℝ) (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matConormalTraction lam mu nu E x = Matrix.of fun i j ↦
      conormalTraction lam mu (fun y ↦ planarVecMk (E y 0 j) (E y 1 j)) nu x i := rfl

/-- Entrywise evaluation of `matConormalTraction lam mu nu E x`. -/
@[simp, grind =] lemma matConormalTraction_apply (lam mu : ℝ) (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    matConormalTraction lam mu nu E x i j =
      conormalTraction lam mu (fun y ↦ planarVecMk (E y 0 j) (E y 1 j)) nu x i := rfl

/-- The matrix conormal traction in the zero direction vanishes. -/
@[simp, grind =] lemma matConormalTraction_zero_dir (lam mu : ℝ)
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matConormalTraction lam mu 0 E x = 0 := by
  ext i j; simp [conormalTraction_eq_gunter_decomp]

/-- The matrix conormal traction of a constant matrix field vanishes. -/
@[simp] lemma matConormalTraction_const (lam mu : ℝ) (nu : EuclideanSpace ℝ (Fin 2))
    (M : Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matConormalTraction lam mu nu (fun _ ↦ M) x = 0 := by
  ext i j; simp [conormalTraction_eq_gunter_decomp, planarDiv_def]

/-- The matrix conormal traction of the zero matrix field vanishes. -/
@[simp, grind =] lemma matConormalTraction_zero (lam mu : ℝ) (nu : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    matConormalTraction lam mu nu (0 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) x =
      0 := by
  ext i j; simp [conormalTraction_eq_gunter_decomp, planarDiv_def]

/-- Column-wise Günter decomposition of matrix conormal traction:
`T_{λ,μ}(E, ν)(x) = (λ + μ) ν (∇ · E(x))ᵀ + μ ∂_ν E(x) + μ M(∂, ν) E(x)`. -/
theorem matConormalTraction_eq_gunter_decomp (lam mu : ℝ) (nu : EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    matConormalTraction lam mu nu E x =
      ((lam + mu : ℝ) : ℂ) • Matrix.of (fun i j ↦ (nu i : ℂ) * matColDiv E x j) +
        (mu : ℂ) • matNormalDeriv nu E x + (mu : ℂ) • matGunterOp nu E x := by
  ext i j
  simp only [matConormalTraction_apply, conormalTraction_eq_gunter_decomp, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, realToComplexVec_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, matColDiv_eq_planarDiv_col, matNormalDeriv_apply,
    matGunterOp_apply_eq_gunterOp, normalDerivVec_apply]
  fin_cases i <;> dsimp <;> ring

/-- Vector commutator `∂_ν u(x) - M(∂, ν) u(x) = (div u(x)) ν + (curl_2 u(x)) ν^⊥`. -/
theorem normalDerivVec_sub_gunterOp (nu : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    normalDerivVec nu u x - gunterOp nu u x =
      planarDiv u x • realToComplexVec nu + planarCurl u x • realToComplexVec (orthogVec nu) := by
  rw [gunterOp_eq_normalDeriv_add_cross_curl_sub_normal_div]
  apply euclideanFinTwo_ext <;>
    (simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
       realToComplexVec_apply, orthogVec_zero_apply, orthogVec_one_apply,
       planarVecMk_zero_apply, planarVecMk_one_apply];
     push_cast; ring)

/-- Gradient–Hessian Günter commutator: for any scalar function `R` that is `C^2` at `x`,
`∂_ν (∇R)(x) - M(∂, ν)(∇R)(x) = (ΔR(x)) ν`. -/
theorem normalDerivVec_planarGrad_sub_gunterOp (nu : EuclideanSpace ℝ (Fin 2))
    {R : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hR : ContDiffAt ℝ 2 R x) :
    normalDerivVec nu (planarGrad R) x - gunterOp nu (planarGrad R) x =
      planarScalarLaplacian R x • realToComplexVec nu := by
  rw [normalDerivVec_sub_gunterOp, planarDiv_planarGrad, planarCurl_planarGrad hR, zero_smul,
    add_zero]

end MatrixOperatorsAndCommutator

/-! ### Closed-Curve Periodic Integration by Parts -/

section ClosedCurveIBP

private lemma hasDerivAt_comp_tangentialDerivScalar {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {nu : EuclideanSpace ℝ (Fin 2)} {speed t : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hγ : HasDerivAt γ (speed • orthogVec nu) t) (hf : DifferentiableAt ℝ f (γ t)) :
    HasDerivAt (fun s ↦ f (γ s)) ((speed : ℂ) * tangentialDerivScalar nu f (γ t)) t := by
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt t hγ
  simpa [Function.comp_def, tangentialDerivScalar_def, normalDerivScalar_def, Complex.real_smul]
    using hcomp

private lemma intervalIntegrable_euclideanFinTwo {L : ℝ} {w : ℝ → EuclideanSpace ℂ (Fin 2)}
    (h0 : IntervalIntegrable (fun t ↦ w t 0) MeasureTheory.volume 0 L)
    (h1 : IntervalIntegrable (fun t ↦ w t 1) MeasureTheory.volume 0 L) :
    IntervalIntegrable w MeasureTheory.volume 0 L := by
  have hw : w = fun t ↦ (w t 0) • planarVecMk 1 0 + (w t 1) • planarVecMk 0 1 := by
    ext t i; fin_cases i <;> simp
  rw [hw]
  exact (h0.smul_continuousOn continuousOn_const).add (h1.smul_continuousOn continuousOn_const)

private lemma intervalIntegral_euclideanFinTwo_apply {L : ℝ}
    {w : ℝ → EuclideanSpace ℂ (Fin 2)}
    (hw : IntervalIntegrable w MeasureTheory.volume 0 L) (i : Fin 2) :
    (∫ t in (0 : ℝ)..L, w t) i = ∫ t in (0 : ℝ)..L, w t i := by
  let P : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℂ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℂ) i
  change P (∫ t in (0 : ℝ)..L, w t) = ∫ t in (0 : ℝ)..L, P (w t)
  exact (P.intervalIntegral_comp_comm hw).symm

/-- Closed-curve periodic integration by parts for scalar tangential derivatives: for any `C^1`
closed contour `γ` on `[0, L]` with `γ L = γ 0` and velocity `γ'(t) = speed(t) ν(t)^⊥`,
`∫ t in 0..L, speed(t) ∂_s f(γ(t)) g(γ(t)) = -∫ t in 0..L, f(γ(t)) (speed(t) ∂_s g(γ(t)))`. -/
theorem intervalIntegral_tangentialDerivScalar_mul_eq_neg
    {L : ℝ} {γ nu : ℝ → EuclideanSpace ℝ (Fin 2)} {speed : ℝ → ℝ}
    {f g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hγ_per : γ L = γ 0)
    (hγ : ∀ t ∈ Set.uIcc 0 L, HasDerivAt γ (speed t • orthogVec (nu t)) t)
    (hf : ∀ t ∈ Set.uIcc 0 L, DifferentiableAt ℝ f (γ t))
    (hg : ∀ t ∈ Set.uIcc 0 L, DifferentiableAt ℝ g (γ t))
    (hf_int : IntervalIntegrable
      (fun t ↦ (speed t : ℂ) * tangentialDerivScalar (nu t) f (γ t)) MeasureTheory.volume 0 L)
    (hg_int : IntervalIntegrable
      (fun t ↦ (speed t : ℂ) * tangentialDerivScalar (nu t) g (γ t)) MeasureTheory.volume 0 L) :
    ∫ t in (0 : ℝ)..L, (speed t : ℂ) * tangentialDerivScalar (nu t) f (γ t) * g (γ t) =
      -∫ t in (0 : ℝ)..L, f (γ t) * ((speed t : ℂ) * tangentialDerivScalar (nu t) g (γ t)) := by
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun s ↦ f (γ s)) ((speed t : ℂ) * tangentialDerivScalar (nu t) f (γ t)) t :=
    fun t ht ↦ hasDerivAt_comp_tangentialDerivScalar (hγ t ht) (hf t ht)
  have hG : ∀ t ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun s ↦ g (γ s)) ((speed t : ℂ) * tangentialDerivScalar (nu t) g (γ t)) t :=
    fun t ht ↦ hasDerivAt_comp_tangentialDerivScalar (hγ t ht) (hg t ht)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF hG hf_int hg_int
  rw [hγ_per, sub_self, zero_sub] at hibp
  rw [hibp, neg_neg]

/-- Closed-curve periodic integration by parts for the matrix Günter operator: for a closed `C^1`
contour `γ` on `[0, L]` with `γ L = γ 0` and velocity `γ'(t) = speed(t) ν(t)^⊥`,
`∫ t in 0..L, speed(t) • (M(∂, ν) E(γ(t)))ᵀ u(γ(t)) =`
`∫ t in 0..L, speed(t) • E(γ(t))ᵀ (M(∂, ν) u(γ(t)))`. -/
theorem intervalIntegral_matGunterOp_transpose_mulVec_eq
    {L : ℝ} {γ nu : ℝ → EuclideanSpace ℝ (Fin 2)} {speed : ℝ → ℝ}
    {E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hγ_per : γ L = γ 0)
    (hγ : ∀ t ∈ Set.uIcc 0 L, HasDerivAt γ (speed t • orthogVec (nu t)) t)
    (hE : ∀ t ∈ Set.uIcc 0 L, ∀ k i : Fin 2, DifferentiableAt ℝ (fun y ↦ E y k i) (γ t))
    (hu : ∀ t ∈ Set.uIcc 0 L, DifferentiableAt ℝ u (γ t))
    (hE_int : ∀ k i : Fin 2, IntervalIntegrable
      (fun t ↦ (speed t : ℂ) * tangentialDerivScalar (nu t) (fun y ↦ E y k i) (γ t))
      MeasureTheory.volume 0 L)
    (hu_int : ∀ j : Fin 2, IntervalIntegrable
      (fun t ↦ (speed t : ℂ) * tangentialDerivScalar (nu t) (fun y ↦ u y j) (γ t))
      MeasureTheory.volume 0 L) :
    ∫ t in (0 : ℝ)..L, (speed t : ℂ) •
        WithLp.toLp 2 ((matGunterOp (nu t) E (γ t)).transpose *ᵥ u (γ t)) =
      ∫ t in (0 : ℝ)..L, (speed t : ℂ) •
        WithLp.toLp 2 ((E (γ t)).transpose *ᵥ gunterOp (nu t) u (γ t)) := by
  let lhsFn : ℝ → EuclideanSpace ℂ (Fin 2) := fun t ↦
    (speed t : ℂ) • WithLp.toLp 2 ((matGunterOp (nu t) E (γ t)).transpose *ᵥ u (γ t))
  let rhsFn : ℝ → EuclideanSpace ℂ (Fin 2) := fun t ↦
    (speed t : ℂ) • WithLp.toLp 2 ((E (γ t)).transpose *ᵥ gunterOp (nu t) u (γ t))
  have hE_cont : ∀ k i : Fin 2, ContinuousOn (fun t ↦ E (γ t) k i) (Set.uIcc 0 L) :=
    fun k i t ht ↦ (hasDerivAt_comp_tangentialDerivScalar (hγ t ht) (hE t ht k i)).continuousAt
      |>.continuousWithinAt
  have hu_cont : ∀ j : Fin 2, ContinuousOn (fun t ↦ u (γ t) j) (Set.uIcc 0 L) :=
    fun j t ht ↦ (hasDerivAt_comp_tangentialDerivScalar (hγ t ht) ((hu t ht).coord j)).continuousAt
      |>.continuousWithinAt
  have hlhs_term_int (i j k : Fin 2) : IntervalIntegrable (fun t ↦ gunterMatrix j k *
      (((speed t : ℂ) * tangentialDerivScalar (nu t) (fun y ↦ E y k i) (γ t)) * u (γ t) j))
      MeasureTheory.volume 0 L :=
    ((hE_int k i).mul_continuousOn (hu_cont j)).const_mul _
  have hrhs_term_int (i k j : Fin 2) : IntervalIntegrable (fun t ↦ gunterMatrix k j *
      (E (γ t) k i * ((speed t : ℂ) * tangentialDerivScalar (nu t) (fun y ↦ u y j) (γ t))))
      MeasureTheory.volume 0 L :=
    ((hu_int j).continuousOn_mul (hE_cont k i)).const_mul _
  have hlhs_expand (i : Fin 2) (t : ℝ) : lhsFn t i = ∑ j : Fin 2, ∑ k : Fin 2, gunterMatrix j k *
      (((speed t : ℂ) * tangentialDerivScalar (nu t) (fun y ↦ E y k i) (γ t)) * u (γ t) j) := by
    simp only [lhsFn, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, matGunterOp_eq_gunterMatrix_mul_matTangentialDeriv,
      Matrix.mul_apply, matTangentialDeriv_apply, Fin.sum_univ_two]
    ring
  have hrhs_expand (i : Fin 2) (t : ℝ) : rhsFn t i = ∑ k : Fin 2, ∑ j : Fin 2, gunterMatrix k j *
      (E (γ t) k i * ((speed t : ℂ) * tangentialDerivScalar (nu t) (fun y ↦ u y j) (γ t))) := by
    simp only [rhsFn, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, gunterOp_eq_gunterMatrix_mulVec_tangentialDerivVec,
      tangentialDerivVec_apply, Fin.sum_univ_two]
    ring
  have hlhs_coord_int (i : Fin 2) :
      IntervalIntegrable (fun t ↦ lhsFn t i) MeasureTheory.volume 0 L := by
    simp_rw [hlhs_expand i, Fin.sum_univ_two]
    exact ((hlhs_term_int i 0 0).add (hlhs_term_int i 0 1)).add
      ((hlhs_term_int i 1 0).add (hlhs_term_int i 1 1))
  have hrhs_coord_int (i : Fin 2) :
      IntervalIntegrable (fun t ↦ rhsFn t i) MeasureTheory.volume 0 L := by
    simp_rw [hrhs_expand i, Fin.sum_univ_two]
    exact ((hrhs_term_int i 0 0).add (hrhs_term_int i 0 1)).add
      ((hrhs_term_int i 1 0).add (hrhs_term_int i 1 1))
  have hlhs_int : IntervalIntegrable lhsFn MeasureTheory.volume 0 L :=
    intervalIntegrable_euclideanFinTwo (hlhs_coord_int 0) (hlhs_coord_int 1)
  have hrhs_int : IntervalIntegrable rhsFn MeasureTheory.volume 0 L :=
    intervalIntegrable_euclideanFinTwo (hrhs_coord_int 0) (hrhs_coord_int 1)
  apply euclideanFinTwo_ext
  · rw [intervalIntegral_euclideanFinTwo_apply hlhs_int 0,
      intervalIntegral_euclideanFinTwo_apply hrhs_int 0]
    simp_rw [hlhs_expand 0, hrhs_expand 0, Fin.sum_univ_two]
    rw [intervalIntegral.integral_add ((hlhs_term_int 0 0 0).add (hlhs_term_int 0 0 1))
        ((hlhs_term_int 0 1 0).add (hlhs_term_int 0 1 1)),
      intervalIntegral.integral_add (hlhs_term_int 0 0 0) (hlhs_term_int 0 0 1),
      intervalIntegral.integral_add (hlhs_term_int 0 1 0) (hlhs_term_int 0 1 1),
      intervalIntegral.integral_add ((hrhs_term_int 0 0 0).add (hrhs_term_int 0 0 1))
        ((hrhs_term_int 0 1 0).add (hrhs_term_int 0 1 1)),
      intervalIntegral.integral_add (hrhs_term_int 0 0 0) (hrhs_term_int 0 0 1),
      intervalIntegral.integral_add (hrhs_term_int 0 1 0) (hrhs_term_int 0 1 1)]
    simp only [intervalIntegral.integral_const_mul]
    have h00 := intervalIntegral_tangentialDerivScalar_mul_eq_neg hγ_per hγ
      (fun t ht ↦ hE t ht 0 0) (fun t ht ↦ (hu t ht).coord 0) (hE_int 0 0) (hu_int 0)
    have h01 := intervalIntegral_tangentialDerivScalar_mul_eq_neg hγ_per hγ
      (fun t ht ↦ hE t ht 0 0) (fun t ht ↦ (hu t ht).coord 1) (hE_int 0 0) (hu_int 1)
    have h10 := intervalIntegral_tangentialDerivScalar_mul_eq_neg hγ_per hγ
      (fun t ht ↦ hE t ht 1 0) (fun t ht ↦ (hu t ht).coord 0) (hE_int 1 0) (hu_int 0)
    have h11 := intervalIntegral_tangentialDerivScalar_mul_eq_neg hγ_per hγ
      (fun t ht ↦ hE t ht 1 0) (fun t ht ↦ (hu t ht).coord 1) (hE_int 1 0) (hu_int 1)
    simp only [gunterMatrix_apply]
    rw [h00, h01, h10, h11]
    norm_num; ring
  · rw [intervalIntegral_euclideanFinTwo_apply hlhs_int 1,
      intervalIntegral_euclideanFinTwo_apply hrhs_int 1]
    simp_rw [hlhs_expand 1, hrhs_expand 1, Fin.sum_univ_two]
    rw [intervalIntegral.integral_add ((hlhs_term_int 1 0 0).add (hlhs_term_int 1 0 1))
        ((hlhs_term_int 1 1 0).add (hlhs_term_int 1 1 1)),
      intervalIntegral.integral_add (hlhs_term_int 1 0 0) (hlhs_term_int 1 0 1),
      intervalIntegral.integral_add (hlhs_term_int 1 1 0) (hlhs_term_int 1 1 1),
      intervalIntegral.integral_add ((hrhs_term_int 1 0 0).add (hrhs_term_int 1 0 1))
        ((hrhs_term_int 1 1 0).add (hrhs_term_int 1 1 1)),
      intervalIntegral.integral_add (hrhs_term_int 1 0 0) (hrhs_term_int 1 0 1),
      intervalIntegral.integral_add (hrhs_term_int 1 1 0) (hrhs_term_int 1 1 1)]
    simp only [intervalIntegral.integral_const_mul]
    have h00 := intervalIntegral_tangentialDerivScalar_mul_eq_neg hγ_per hγ
      (fun t ht ↦ hE t ht 0 1) (fun t ht ↦ (hu t ht).coord 0) (hE_int 0 1) (hu_int 0)
    have h01 := intervalIntegral_tangentialDerivScalar_mul_eq_neg hγ_per hγ
      (fun t ht ↦ hE t ht 0 1) (fun t ht ↦ (hu t ht).coord 1) (hE_int 0 1) (hu_int 1)
    have h10 := intervalIntegral_tangentialDerivScalar_mul_eq_neg hγ_per hγ
      (fun t ht ↦ hE t ht 1 1) (fun t ht ↦ (hu t ht).coord 0) (hE_int 1 1) (hu_int 0)
    have h11 := intervalIntegral_tangentialDerivScalar_mul_eq_neg hγ_per hγ
      (fun t ht ↦ hE t ht 1 1) (fun t ht ↦ (hu t ht).coord 1) (hE_int 1 1) (hu_int 1)
    simp only [gunterMatrix_apply]
    rw [h00, h01, h10, h11]
    norm_num; ring

/-- Closed-curve periodic integration by parts for a pointwise symmetric matrix field `E`
(`(E (γ t)).IsSymm`):
`∫ t in 0..L, speed(t) • (M(∂, ν) E(γ(t)))ᵀ u(γ(t)) =`
`∫ t in 0..L, speed(t) • E(γ(t)) (M(∂, ν) u(γ(t)))`. -/
theorem intervalIntegral_matGunterOp_transpose_mulVec_eq_of_isSymm
    {L : ℝ} {γ nu : ℝ → EuclideanSpace ℝ (Fin 2)} {speed : ℝ → ℝ}
    {E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hγ_per : γ L = γ 0)
    (hγ : ∀ t ∈ Set.uIcc 0 L, HasDerivAt γ (speed t • orthogVec (nu t)) t)
    (hE : ∀ t ∈ Set.uIcc 0 L, ∀ k i : Fin 2, DifferentiableAt ℝ (fun y ↦ E y k i) (γ t))
    (hu : ∀ t ∈ Set.uIcc 0 L, DifferentiableAt ℝ u (γ t))
    (hsymm : ∀ t ∈ Set.uIcc 0 L, (E (γ t)).IsSymm)
    (hE_int : ∀ k i : Fin 2, IntervalIntegrable
      (fun t ↦ (speed t : ℂ) * tangentialDerivScalar (nu t) (fun y ↦ E y k i) (γ t))
      MeasureTheory.volume 0 L)
    (hu_int : ∀ j : Fin 2, IntervalIntegrable
      (fun t ↦ (speed t : ℂ) * tangentialDerivScalar (nu t) (fun y ↦ u y j) (γ t))
      MeasureTheory.volume 0 L) :
    ∫ t in (0 : ℝ)..L, (speed t : ℂ) •
        WithLp.toLp 2 ((matGunterOp (nu t) E (γ t)).transpose *ᵥ u (γ t)) =
      ∫ t in (0 : ℝ)..L, (speed t : ℂ) •
        WithLp.toLp 2 (E (γ t) *ᵥ gunterOp (nu t) u (γ t)) := by
  rw [intervalIntegral_matGunterOp_transpose_mulVec_eq hγ_per hγ hE hu hE_int hu_int]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [(hsymm t ht).eq]

/-- Closed-curve periodic integration by parts for scalar multiples of the identity `f(y) I_2`:
`∫ t in 0..L, speed(t) • (M(∂, ν)(f(y) I_2)(γ(t)))ᵀ u(γ(t)) =`
`∫ t in 0..L, speed(t) • (f(γ(t)) • M(∂, ν) u(γ(t)))`. -/
theorem intervalIntegral_matGunterOp_smul_one_transpose_mulVec_eq
    {L : ℝ} {γ nu : ℝ → EuclideanSpace ℝ (Fin 2)} {speed : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hγ_per : γ L = γ 0)
    (hγ : ∀ t ∈ Set.uIcc 0 L, HasDerivAt γ (speed t • orthogVec (nu t)) t)
    (hf : ∀ t ∈ Set.uIcc 0 L, DifferentiableAt ℝ f (γ t))
    (hu : ∀ t ∈ Set.uIcc 0 L, DifferentiableAt ℝ u (γ t))
    (hf_int : IntervalIntegrable
      (fun t ↦ (speed t : ℂ) * tangentialDerivScalar (nu t) f (γ t)) MeasureTheory.volume 0 L)
    (hu_int : ∀ j : Fin 2, IntervalIntegrable
      (fun t ↦ (speed t : ℂ) * tangentialDerivScalar (nu t) (fun y ↦ u y j) (γ t))
      MeasureTheory.volume 0 L) :
    ∫ t in (0 : ℝ)..L, (speed t : ℂ) • WithLp.toLp 2
        ((matGunterOp (nu t) (fun y ↦ f y • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (γ t)).transpose *ᵥ
          u (γ t)) =
      ∫ t in (0 : ℝ)..L, (speed t : ℂ) • (f (γ t) • gunterOp (nu t) u (γ t)) := by
  let E : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun y ↦ f y • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hE : ∀ t ∈ Set.uIcc 0 L, ∀ k i : Fin 2, DifferentiableAt ℝ (fun y ↦ E y k i) (γ t) := by
    intro t ht k i
    by_cases hki : k = i
    · subst hki; simpa [E] using hf t ht
    · simp [E, Matrix.one_apply_ne hki]
  have hE_int : ∀ k i : Fin 2, IntervalIntegrable
      (fun t ↦ (speed t : ℂ) * tangentialDerivScalar (nu t) (fun y ↦ E y k i) (γ t))
      MeasureTheory.volume 0 L := by
    intro k i
    by_cases hki : k = i
    · subst hki; simpa [E] using hf_int
    · simp [E, Matrix.one_apply_ne hki]
  have hsymm : ∀ t ∈ Set.uIcc 0 L, (E (γ t)).IsSymm := fun t _ ↦ by
    ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · simp [E, hij, Matrix.one_apply_ne (Ne.symm hij)]
  rw [intervalIntegral_matGunterOp_transpose_mulVec_eq_of_isSymm hγ_per hγ hE hu hsymm hE_int
    hu_int]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1
  apply euclideanFinTwo_ext <;> simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Nontrivial closed-curve witness on the unit circle `γ(θ) = (cos θ, sin θ)` for `θ ∈ [0, 2π]`
with outward unit normal `ν(θ) = γ(θ)`, unit speed `1`, and coordinate fields `f(x) = x₀`,
`g(x) = x₁`, verifying all closed-curve integration-by-parts hypotheses with nonzero integral
`-π ≠ 0`. -/
theorem exists_closedCurve_gunter_ibp_witness :
    ∃ (L : ℝ) (γ nu : ℝ → EuclideanSpace ℝ (Fin 2)) (speed : ℝ → ℝ)
      (f g : EuclideanSpace ℝ (Fin 2) → ℂ),
      0 < L ∧ γ L = γ 0 ∧
      (∀ t ∈ Set.uIcc 0 L, HasDerivAt γ (speed t • orthogVec (nu t)) t) ∧
      (∀ t ∈ Set.uIcc 0 L, DifferentiableAt ℝ f (γ t)) ∧
      (∀ t ∈ Set.uIcc 0 L, DifferentiableAt ℝ g (γ t)) ∧
      IntervalIntegrable
        (fun t ↦ (speed t : ℂ) * tangentialDerivScalar (nu t) f (γ t)) MeasureTheory.volume 0 L ∧
      IntervalIntegrable
        (fun t ↦ (speed t : ℂ) * tangentialDerivScalar (nu t) g (γ t)) MeasureTheory.volume 0 L ∧
      ∫ t in (0 : ℝ)..L, (speed t : ℂ) * tangentialDerivScalar (nu t) f (γ t) * g (γ t) ≠ 0 := by
  let L : ℝ := 2 * Real.pi
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ planarRealVecMk (Real.cos t) (Real.sin t)
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (x 0 : ℂ)
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (x 1 : ℂ)
  have hf_glob : Differentiable ℝ f :=
    Complex.ofRealCLM.differentiable.comp
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0).differentiable
  have hg_glob : Differentiable ℝ g :=
    Complex.ofRealCLM.differentiable.comp
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1).differentiable
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ ((1 : ℝ) • orthogVec (γ t)) t := fun t ↦ by
    have hrep : γ = (fun s ↦ Real.cos s • planarBasis 0) +
        (fun s ↦ Real.sin s • planarBasis 1) := by
      ext s i; fin_cases i <;> simp [γ]
    have hd := ((Real.hasDerivAt_cos t).smul_const (planarBasis 0)).add
      ((Real.hasDerivAt_sin t).smul_const (planarBasis 1))
    rw [← hrep] at hd
    convert hd using 1
    apply euclideanRealFinTwo_ext <;> simp [γ]
  have hf_val (t : ℝ) : tangentialDerivScalar (γ t) f (γ t) = -(Real.sin t : ℂ) := by
    have hf0 : HasFDerivAt f
        (Complex.ofRealCLM.comp (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0))
        (γ t) :=
      (Complex.ofRealCLM.comp
        (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0)).hasFDerivAt
    rw [tangentialDerivScalar_def, hf0.normalDerivScalar]
    simp [γ]
  have hg_val (t : ℝ) : tangentialDerivScalar (γ t) g (γ t) = (Real.cos t : ℂ) := by
    have hg1 : HasFDerivAt g
        (Complex.ofRealCLM.comp (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1))
        (γ t) :=
      (Complex.ofRealCLM.comp
        (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1)).hasFDerivAt
    rw [tangentialDerivScalar_def, hg1.normalDerivScalar]
    simp [γ]
  refine ⟨L, γ, γ, fun _ ↦ 1, f, g, Real.two_pi_pos, ?_, fun t _ ↦ by dsimp only; exact hγ_deriv t,
    fun t _ ↦ hf_glob (γ t), fun t _ ↦ hg_glob (γ t), ?_, ?_, ?_⟩
  · apply euclideanRealFinTwo_ext <;> simp [L, γ]
  · simp_rw [hf_val, Complex.ofReal_one, one_mul]
    exact (Complex.continuous_ofReal.comp Real.continuous_sin).neg.intervalIntegrable 0 L
  · simp_rw [hg_val, Complex.ofReal_one, one_mul]
    exact (Complex.continuous_ofReal.comp Real.continuous_cos).intervalIntegrable 0 L
  · have heq : (fun t ↦ ((1 : ℝ) : ℂ) * tangentialDerivScalar (γ t) f (γ t) * g (γ t)) =
        fun t ↦ -((Real.sin t ^ 2 : ℝ) : ℂ) := by
      ext t; rw [hf_val]; simp [g, γ, sq]
    rw [heq, intervalIntegral.integral_neg, intervalIntegral.integral_ofReal, integral_sin_sq]
    simp [L]

end ClosedCurveIBP

end Elasticity
