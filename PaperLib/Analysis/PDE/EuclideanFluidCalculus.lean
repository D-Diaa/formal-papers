/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Euclidean Fluid Vector Calculus and the Two-Dimensional Poisson Jacobian Algebra

This module develops two- and three-dimensional Euclidean vector calculus on the canonical
inner-product spaces `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`, together with
coordinate partial derivatives, Schwarz symmetry of mixed second partials, the planar
streamfunction and Poisson Jacobian algebra, and three-dimensional curl, divergence, and
baroclinic torque identities. All proofs use only standard Lean axioms.

## Main declarations

* `FluidCalculus.Vec2`, `FluidCalculus.Vec3`: abbreviations for `EuclideanSpace ℝ (Fin 2)` and
  `EuclideanSpace ℝ (Fin 3)`.
* `FluidCalculus.partial2`, `FluidCalculus.partial3`: coordinate partial derivatives into any
  real normed space, with linearity, Leibniz, iterated-derivative, and Schwarz symmetry lemmas
  (`partial2_comm`, `partial3_comm`).
* `FluidCalculus.grad2`, `FluidCalculus.perpGrad2`, `FluidCalculus.div2`, `FluidCalculus.curl2`,
  `FluidCalculus.laplacian2`, `FluidCalculus.jacobian2`: planar fluid differential operators and
  the two-dimensional Jacobian bracket, including `fderiv_eq_inner_grad2`,
  `div2_perpGrad2_eq_zero`, `curl2_perpGrad2_eq_laplacian2`,
  `inner_perpGrad2_grad2_eq_jacobian2`, `jacobian2_mul_right`, and the Jacobi identity
  `jacobian2_jacobi`.
* `FluidCalculus.grad3`, `FluidCalculus.div3`, `FluidCalculus.cross3`, `FluidCalculus.curl3`:
  three-dimensional fluid differential operators, including `fderiv_eq_inner_grad3`,
  `curl3_grad3_eq_zero`, `div3_curl3_eq_zero`, the baroclinic torque identity
  `curl3_smul_grad3`, and `div3_cross3_grad3_eq_zero`.
* Explicit polynomial witnesses demonstrating non-vanishing `jacobian2`, `curl2`, `laplacian2`,
  and `curl3`.
-/

public section

noncomputable section

namespace FluidCalculus

open scoped InnerProductSpace

/-! ### Canonical Euclidean spaces and coordinate partial derivatives -/

/-- The canonical two-dimensional real Euclidean space `ℝ²`. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The canonical three-dimensional real Euclidean space `ℝ³`. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

section Partials

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `i`-th coordinate partial derivative of a map `f : Vec2 → F` at `x`. -/
@[expose]
def partial2 (i : Fin 2) (f : Vec2 → F) (x : Vec2) : F :=
  fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))

/-- The `i`-th coordinate partial derivative of a map `f : Vec3 → F` at `x`. -/
@[expose]
def partial3 (i : Fin 3) (f : Vec3 → F) (x : Vec3) : F :=
  fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))

/-- Unfolding formula for `partial2`. -/
theorem partial2_def (i : Fin 2) (f : Vec2 → F) (x : Vec2) :
    partial2 i f x = fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := rfl

/-- Unfolding formula for `partial3`. -/
theorem partial3_def (i : Fin 3) (f : Vec3 → F) (x : Vec3) :
    partial3 i f x = fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := rfl

@[simp]
theorem partial2_const (i : Fin 2) (c : F) (x : Vec2) :
    partial2 i (fun _ ↦ c) x = 0 := by
  simp [partial2_def]

@[simp]
theorem partial2_zero (i : Fin 2) (x : Vec2) :
    partial2 i (0 : Vec2 → F) x = 0 := by
  simp [partial2_def]

theorem partial2_add {f g : Vec2 → F} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 2) :
    partial2 i (fun y ↦ f y + g y) x = partial2 i f x + partial2 i g x := by
  simp [partial2_def, fderiv_fun_add hf hg]

theorem partial2_sub {f g : Vec2 → F} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 2) :
    partial2 i (fun y ↦ f y - g y) x = partial2 i f x - partial2 i g x := by
  simp [partial2_def, fderiv_fun_sub hf hg]

theorem partial2_neg (f : Vec2 → F) (x : Vec2) (i : Fin 2) :
    partial2 i (fun y ↦ -f y) x = -partial2 i f x := by
  simp [partial2_def, fderiv_fun_neg]

theorem partial2_smul {f : Vec2 → F} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (c : ℝ) (i : Fin 2) :
    partial2 i (fun y ↦ c • f y) x = c • partial2 i f x := by
  simp [partial2_def, fderiv_fun_const_smul hf]

theorem partial2_mul {f g : Vec2 → ℝ} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 2) :
    partial2 i (fun y ↦ f y * g y) x = partial2 i f x * g x + f x * partial2 i g x := by
  simp [partial2_def, fderiv_fun_mul hf hg]
  ring

theorem partial2_coord (i j : Fin 2) (x : Vec2) :
    partial2 i (fun y : Vec2 ↦ y j) x = if j = i then 1 else 0 := by
  have hproj : (fun y : Vec2 ↦ y j) = (EuclideanSpace.proj (𝕜 := ℝ) j) := rfl
  rw [partial2_def, hproj, ContinuousLinearMap.fderiv]
  simp [EuclideanSpace.single, PiLp.proj_apply, PiLp.single_apply, eq_comm]

theorem fderiv_partial2 {f : Vec2 → F} {x : Vec2}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (i : Fin 2) (v : Vec2) :
    fderiv ℝ (partial2 i f) x v = fderiv ℝ (fderiv ℝ f) x v (EuclideanSpace.single i (1 : ℝ)) := by
  have heq : partial2 i f =
      (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1 : ℝ))) ∘ fderiv ℝ f := rfl
  rw [heq, fderiv_comp x (ContinuousLinearMap.differentiableAt _) hf]
  simp

theorem differentiableAt_partial2_of_fderiv {f : Vec2 → F} {x : Vec2}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (i : Fin 2) :
    DifferentiableAt ℝ (partial2 i f) x := by
  have heq : partial2 i f =
      (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1 : ℝ))) ∘ fderiv ℝ f := rfl
  rw [heq]
  exact (ContinuousLinearMap.differentiableAt _).comp x hf

theorem differentiableAt_partial2 {f : Vec2 → F} {x : Vec2}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin 2) :
    DifferentiableAt ℝ (partial2 i f) x :=
  differentiableAt_partial2_of_fderiv
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) i

theorem partial2_partial2 {f : Vec2 → F} {x : Vec2}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (i j : Fin 2) :
    partial2 i (partial2 j f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) :=
  fderiv_partial2 hf j (EuclideanSpace.single i (1 : ℝ))

/-- Schwarz symmetry of mixed second partial derivatives on `ℝ²`. -/
theorem partial2_comm {f : Vec2 → F} {x : Vec2}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin 2) :
    partial2 i (partial2 j f) x = partial2 j (partial2 i f) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [partial2_partial2 hdf i j, partial2_partial2 hdf j i]
  exact hf.isSymmSndFDerivAt (by norm_num)
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

@[simp]
theorem partial3_const (i : Fin 3) (c : F) (x : Vec3) :
    partial3 i (fun _ ↦ c) x = 0 := by
  simp [partial3_def]

@[simp]
theorem partial3_zero (i : Fin 3) (x : Vec3) :
    partial3 i (0 : Vec3 → F) x = 0 := by
  simp [partial3_def]

theorem partial3_add {f g : Vec3 → F} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partial3 i (fun y ↦ f y + g y) x = partial3 i f x + partial3 i g x := by
  simp [partial3_def, fderiv_fun_add hf hg]

theorem partial3_sub {f g : Vec3 → F} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partial3 i (fun y ↦ f y - g y) x = partial3 i f x - partial3 i g x := by
  simp [partial3_def, fderiv_fun_sub hf hg]

theorem partial3_neg (f : Vec3 → F) (x : Vec3) (i : Fin 3) :
    partial3 i (fun y ↦ -f y) x = -partial3 i f x := by
  simp [partial3_def, fderiv_fun_neg]

theorem partial3_smul {f : Vec3 → F} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (c : ℝ) (i : Fin 3) :
    partial3 i (fun y ↦ c • f y) x = c • partial3 i f x := by
  simp [partial3_def, fderiv_fun_const_smul hf]

theorem partial3_mul {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partial3 i (fun y ↦ f y * g y) x = partial3 i f x * g x + f x * partial3 i g x := by
  simp [partial3_def, fderiv_fun_mul hf hg]
  ring

theorem partial3_coord (i j : Fin 3) (x : Vec3) :
    partial3 i (fun y : Vec3 ↦ y j) x = if j = i then 1 else 0 := by
  have hproj : (fun y : Vec3 ↦ y j) = (EuclideanSpace.proj (𝕜 := ℝ) j) := rfl
  rw [partial3_def, hproj, ContinuousLinearMap.fderiv]
  simp [EuclideanSpace.single, PiLp.proj_apply, PiLp.single_apply, eq_comm]

theorem fderiv_partial3 {f : Vec3 → F} {x : Vec3}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (i : Fin 3) (v : Vec3) :
    fderiv ℝ (partial3 i f) x v = fderiv ℝ (fderiv ℝ f) x v (EuclideanSpace.single i (1 : ℝ)) := by
  have heq : partial3 i f =
      (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1 : ℝ))) ∘ fderiv ℝ f := rfl
  rw [heq, fderiv_comp x (ContinuousLinearMap.differentiableAt _) hf]
  simp

theorem differentiableAt_partial3_of_fderiv {f : Vec3 → F} {x : Vec3}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (i : Fin 3) :
    DifferentiableAt ℝ (partial3 i f) x := by
  have heq : partial3 i f =
      (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1 : ℝ))) ∘ fderiv ℝ f := rfl
  rw [heq]
  exact (ContinuousLinearMap.differentiableAt _).comp x hf

theorem differentiableAt_partial3 {f : Vec3 → F} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin 3) :
    DifferentiableAt ℝ (partial3 i f) x :=
  differentiableAt_partial3_of_fderiv
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) i

theorem partial3_partial3 {f : Vec3 → F} {x : Vec3}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (i j : Fin 3) :
    partial3 i (partial3 j f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) :=
  fderiv_partial3 hf j (EuclideanSpace.single i (1 : ℝ))

/-- Schwarz symmetry of mixed second partial derivatives on `ℝ³`. -/
theorem partial3_comm {f : Vec3 → F} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    partial3 i (partial3 j f) x = partial3 j (partial3 i f) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [partial3_partial3 hdf i j, partial3_partial3 hdf j i]
  exact hf.isSymmSndFDerivAt (by norm_num)
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

end Partials

/-! ### Two-dimensional fluid differential operators and Poisson Jacobian algebra -/

/-- The gradient `∇ f = (∂₀ f, ∂₁ f)` of a scalar field on `ℝ²`. -/
@[expose]
def grad2 (f : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  WithLp.toLp 2 ![partial2 0 f x, partial2 1 f x]

/-- Unfolding formula for `grad2`. -/
theorem grad2_def (f : Vec2 → ℝ) (x : Vec2) :
    grad2 f x = WithLp.toLp 2 ![partial2 0 f x, partial2 1 f x] := rfl

@[simp]
theorem grad2_apply_zero (f : Vec2 → ℝ) (x : Vec2) :
    grad2 f x 0 = partial2 0 f x := rfl

@[simp]
theorem grad2_apply_one (f : Vec2 → ℝ) (x : Vec2) :
    grad2 f x 1 = partial2 1 f x := rfl

/-- The skew-gradient `∇⊥ ψ = (-∂₁ ψ, ∂₀ ψ)` associated to a streamfunction `ψ` on `ℝ²`. -/
@[expose]
def perpGrad2 (ψ : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  WithLp.toLp 2 ![-partial2 1 ψ x, partial2 0 ψ x]

/-- Unfolding formula for `perpGrad2`. -/
theorem perpGrad2_def (ψ : Vec2 → ℝ) (x : Vec2) :
    perpGrad2 ψ x = WithLp.toLp 2 ![-partial2 1 ψ x, partial2 0 ψ x] := rfl

@[simp]
theorem perpGrad2_apply_zero (ψ : Vec2 → ℝ) (x : Vec2) :
    perpGrad2 ψ x 0 = -partial2 1 ψ x := rfl

@[simp]
theorem perpGrad2_apply_one (ψ : Vec2 → ℝ) (x : Vec2) :
    perpGrad2 ψ x 1 = partial2 0 ψ x := rfl

/-- The two-dimensional divergence `∇ · u = ∂₀ u₀ + ∂₁ u₁`. -/
@[expose]
def div2 (u : Vec2 → Vec2) (x : Vec2) : ℝ :=
  partial2 0 (fun y ↦ u y 0) x + partial2 1 (fun y ↦ u y 1) x

/-- Unfolding formula for `div2`. -/
theorem div2_def (u : Vec2 → Vec2) (x : Vec2) :
    div2 u x = partial2 0 (fun y ↦ u y 0) x + partial2 1 (fun y ↦ u y 1) x := rfl

/-- The two-dimensional scalar curl `∂₀ u₁ - ∂₁ u₀`. -/
@[expose]
def curl2 (u : Vec2 → Vec2) (x : Vec2) : ℝ :=
  partial2 0 (fun y ↦ u y 1) x - partial2 1 (fun y ↦ u y 0) x

/-- Unfolding formula for `curl2`. -/
theorem curl2_def (u : Vec2 → Vec2) (x : Vec2) :
    curl2 u x = partial2 0 (fun y ↦ u y 1) x - partial2 1 (fun y ↦ u y 0) x := rfl

/-- The two-dimensional Laplacian `Δ f = ∂₀² f + ∂₁² f`. -/
@[expose]
def laplacian2 (f : Vec2 → ℝ) (x : Vec2) : ℝ :=
  partial2 0 (partial2 0 f) x + partial2 1 (partial2 1 f) x

/-- Unfolding formula for `laplacian2`. -/
theorem laplacian2_def (f : Vec2 → ℝ) (x : Vec2) :
    laplacian2 f x = partial2 0 (partial2 0 f) x + partial2 1 (partial2 1 f) x := rfl

/-- The two-dimensional Poisson Jacobian bracket `J(f, g) = ∂₀ f ∂₁ g - ∂₁ f ∂₀ g`. -/
@[expose]
def jacobian2 (f g : Vec2 → ℝ) (x : Vec2) : ℝ :=
  partial2 0 f x * partial2 1 g x - partial2 1 f x * partial2 0 g x

/-- Unfolding formula for `jacobian2`. -/
theorem jacobian2_def (f g : Vec2 → ℝ) (x : Vec2) :
    jacobian2 f g x = partial2 0 f x * partial2 1 g x - partial2 1 f x * partial2 0 g x := rfl

private theorem vec2_decomp (v : Vec2) :
    v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.single]

/-- Directional derivative representation of `grad2` as the Riesz dual of `fderiv`. -/
theorem fderiv_eq_inner_grad2 {f : Vec2 → ℝ} {x : Vec2} (v : Vec2) :
    fderiv ℝ f x v = ⟪grad2 f x, v⟫_ℝ := by
  conv_lhs => rw [vec2_decomp v]
  rw [map_add, map_smul, map_smul, ← partial2_def, ← partial2_def]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Every `C²` streamfunction velocity field `∇⊥ ψ` is divergence-free. -/
theorem div2_perpGrad2_eq_zero {ψ : Vec2 → ℝ} {x : Vec2} (hψ : ContDiffAt ℝ 2 ψ x) :
    div2 (perpGrad2 ψ) x = 0 := by
  rw [div2_def]
  simp only [perpGrad2_apply_zero, perpGrad2_apply_one, partial2_neg]
  rw [partial2_comm hψ 0 1]
  ring

/-- The scalar curl of the streamfunction velocity `∇⊥ ψ` equals the Laplacian `Δ ψ`. -/
theorem curl2_perpGrad2_eq_laplacian2 (ψ : Vec2 → ℝ) (x : Vec2) :
    curl2 (perpGrad2 ψ) x = laplacian2 ψ x := by
  rw [curl2_def, laplacian2_def]
  simp only [perpGrad2_apply_zero, perpGrad2_apply_one, partial2_neg]
  ring

/-- Advection of a scalar field `f` by the streamfunction velocity `∇⊥ ψ` equals `J(ψ, f)`. -/
theorem inner_perpGrad2_grad2_eq_jacobian2 (ψ f : Vec2 → ℝ) (x : Vec2) :
    ⟪perpGrad2 ψ x, grad2 f x⟫_ℝ = jacobian2 ψ f x := by
  rw [jacobian2_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- Skew-symmetric form of streamfunction advection: `⟪∇⊥ ψ, ∇ f⟫ = -J(f, ψ)`. -/
theorem inner_perpGrad2_grad2_eq_neg_jacobian2 (ψ f : Vec2 → ℝ) (x : Vec2) :
    ⟪perpGrad2 ψ x, grad2 f x⟫_ℝ = -jacobian2 f ψ x := by
  rw [inner_perpGrad2_grad2_eq_jacobian2, jacobian2_def, jacobian2_def]
  ring

/-- Skew-symmetry of the two-dimensional Poisson Jacobian bracket. -/
theorem jacobian2_skew (f g : Vec2 → ℝ) (x : Vec2) :
    jacobian2 f g x = -jacobian2 g f x := by
  rw [jacobian2_def, jacobian2_def]
  ring

@[simp]
theorem jacobian2_self (f : Vec2 → ℝ) (x : Vec2) :
    jacobian2 f f x = 0 := by
  rw [jacobian2_def]
  ring

theorem jacobian2_add_left {f₁ f₂ g : Vec2 → ℝ} {x : Vec2}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    jacobian2 (fun y ↦ f₁ y + f₂ y) g x = jacobian2 f₁ g x + jacobian2 f₂ g x := by
  rw [jacobian2_def, jacobian2_def, jacobian2_def, partial2_add hf₁ hf₂, partial2_add hf₁ hf₂]
  ring

theorem jacobian2_add_right {f g₁ g₂ : Vec2 → ℝ} {x : Vec2}
    (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x) :
    jacobian2 f (fun y ↦ g₁ y + g₂ y) x = jacobian2 f g₁ x + jacobian2 f g₂ x := by
  rw [jacobian2_def, jacobian2_def, jacobian2_def, partial2_add hg₁ hg₂, partial2_add hg₁ hg₂]
  ring

theorem jacobian2_smul_left {f g : Vec2 → ℝ} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (c : ℝ) :
    jacobian2 (fun y ↦ c * f y) g x = c * jacobian2 f g x := by
  have h0 : partial2 0 (fun y ↦ c * f y) x = c * partial2 0 f x := partial2_smul hf c 0
  have h1 : partial2 1 (fun y ↦ c * f y) x = c * partial2 1 f x := partial2_smul hf c 1
  rw [jacobian2_def, jacobian2_def, h0, h1]
  ring

theorem jacobian2_smul_right {f g : Vec2 → ℝ} {x : Vec2}
    (hg : DifferentiableAt ℝ g x) (c : ℝ) :
    jacobian2 f (fun y ↦ c * g y) x = c * jacobian2 f g x := by
  have h0 : partial2 0 (fun y ↦ c * g y) x = c * partial2 0 g x := partial2_smul hg c 0
  have h1 : partial2 1 (fun y ↦ c * g y) x = c * partial2 1 g x := partial2_smul hg c 1
  rw [jacobian2_def, jacobian2_def, h0, h1]
  ring

/-- Leibniz derivation rule in the second argument of the Poisson Jacobian bracket. -/
theorem jacobian2_mul_right {f g h : Vec2 → ℝ} {x : Vec2}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    jacobian2 f (fun y ↦ g y * h y) x =
      jacobian2 f g x * h x + g x * jacobian2 f h x := by
  rw [jacobian2_def, jacobian2_def, jacobian2_def, partial2_mul hg hh, partial2_mul hg hh]
  ring

/-- Leibniz derivation rule in the first argument of the Poisson Jacobian bracket. -/
theorem jacobian2_mul_left {f g h : Vec2 → ℝ} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    jacobian2 (fun y ↦ f y * g y) h x =
      jacobian2 f h x * g x + f x * jacobian2 g h x := by
  rw [jacobian2_def, jacobian2_def, jacobian2_def, partial2_mul hf hg, partial2_mul hf hg]
  ring

private theorem partial2_jacobian2 {f g : Vec2 → ℝ} {x : Vec2}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (i : Fin 2) :
    partial2 i (jacobian2 f g) x =
      (partial2 i (partial2 0 f) x * partial2 1 g x +
          partial2 0 f x * partial2 i (partial2 1 g) x) -
        (partial2 i (partial2 1 f) x * partial2 0 g x +
          partial2 1 f x * partial2 i (partial2 0 g) x) := by
  have hf0 := differentiableAt_partial2 hf 0
  have hf1 := differentiableAt_partial2 hf 1
  have hg0 := differentiableAt_partial2 hg 0
  have hg1 := differentiableAt_partial2 hg 1
  have hfun : jacobian2 f g =
      fun y ↦ partial2 0 f y * partial2 1 g y - partial2 1 f y * partial2 0 g y := by
    ext y
    exact jacobian2_def f g y
  rw [hfun, partial2_sub (hf0.fun_mul hg1) (hf1.fun_mul hg0), partial2_mul hf0 hg1,
    partial2_mul hf1 hg0]

/-- The Jacobi identity for the two-dimensional Poisson Jacobian bracket on `C²` fields. -/
theorem jacobian2_jacobi {f g h : Vec2 → ℝ} {x : Vec2}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    jacobian2 f (jacobian2 g h) x + jacobian2 g (jacobian2 h f) x +
      jacobian2 h (jacobian2 f g) x = 0 := by
  rw [jacobian2_def, jacobian2_def, jacobian2_def]
  rw [partial2_jacobian2 hg hh 0, partial2_jacobian2 hg hh 1,
      partial2_jacobian2 hh hf 0, partial2_jacobian2 hh hf 1,
      partial2_jacobian2 hf hg 0, partial2_jacobian2 hf hg 1]
  rw [partial2_comm hf 1 0, partial2_comm hg 1 0, partial2_comm hh 1 0]
  ring

/-! ### Three-dimensional fluid differential operators and baroclinic identities -/

/-- The gradient `∇ f = (∂₀ f, ∂₁ f, ∂₂ f)` of a scalar field on `ℝ³`. -/
@[expose]
def grad3 (f : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 ![partial3 0 f x, partial3 1 f x, partial3 2 f x]

/-- Unfolding formula for `grad3`. -/
theorem grad3_def (f : Vec3 → ℝ) (x : Vec3) :
    grad3 f x = WithLp.toLp 2 ![partial3 0 f x, partial3 1 f x, partial3 2 f x] := rfl

@[simp]
theorem grad3_apply_zero (f : Vec3 → ℝ) (x : Vec3) :
    grad3 f x 0 = partial3 0 f x := rfl

@[simp]
theorem grad3_apply_one (f : Vec3 → ℝ) (x : Vec3) :
    grad3 f x 1 = partial3 1 f x := rfl

@[simp]
theorem grad3_apply_two (f : Vec3 → ℝ) (x : Vec3) :
    grad3 f x 2 = partial3 2 f x := rfl

/-- The three-dimensional divergence `∇ · u = ∂₀ u₀ + ∂₁ u₁ + ∂₂ u₂`. -/
@[expose]
def div3 (u : Vec3 → Vec3) (x : Vec3) : ℝ :=
  partial3 0 (fun y ↦ u y 0) x + partial3 1 (fun y ↦ u y 1) x + partial3 2 (fun y ↦ u y 2) x

/-- Unfolding formula for `div3`. -/
theorem div3_def (u : Vec3 → Vec3) (x : Vec3) :
    div3 u x =
      partial3 0 (fun y ↦ u y 0) x + partial3 1 (fun y ↦ u y 1) x +
        partial3 2 (fun y ↦ u y 2) x := rfl

/-- The Euclidean cross product on `ℝ³`, built from `Matrix.crossProduct`. -/
@[expose]
def cross3 (a b : Vec3) : Vec3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp a) (WithLp.ofLp b))

/-- Unfolding formula for `cross3`. -/
theorem cross3_def (a b : Vec3) :
    cross3 a b = WithLp.toLp 2 (crossProduct (WithLp.ofLp a) (WithLp.ofLp b)) := rfl

@[simp]
theorem cross3_apply_zero (a b : Vec3) :
    cross3 a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

@[simp]
theorem cross3_apply_one (a b : Vec3) :
    cross3 a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

@[simp]
theorem cross3_apply_two (a b : Vec3) :
    cross3 a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

/-- The three-dimensional curl `∇ × u = (∂₁ u₂ - ∂₂ u₁, ∂₂ u₀ - ∂₀ u₂, ∂₀ u₁ - ∂₁ u₀)`. -/
@[expose]
def curl3 (u : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2
    ![partial3 1 (fun y ↦ u y 2) x - partial3 2 (fun y ↦ u y 1) x,
      partial3 2 (fun y ↦ u y 0) x - partial3 0 (fun y ↦ u y 2) x,
      partial3 0 (fun y ↦ u y 1) x - partial3 1 (fun y ↦ u y 0) x]

/-- Unfolding formula for `curl3`. -/
theorem curl3_def (u : Vec3 → Vec3) (x : Vec3) :
    curl3 u x = WithLp.toLp 2
      ![partial3 1 (fun y ↦ u y 2) x - partial3 2 (fun y ↦ u y 1) x,
        partial3 2 (fun y ↦ u y 0) x - partial3 0 (fun y ↦ u y 2) x,
        partial3 0 (fun y ↦ u y 1) x - partial3 1 (fun y ↦ u y 0) x] := rfl

@[simp]
theorem curl3_apply_zero (u : Vec3 → Vec3) (x : Vec3) :
    curl3 u x 0 = partial3 1 (fun y ↦ u y 2) x - partial3 2 (fun y ↦ u y 1) x := rfl

@[simp]
theorem curl3_apply_one (u : Vec3 → Vec3) (x : Vec3) :
    curl3 u x 1 = partial3 2 (fun y ↦ u y 0) x - partial3 0 (fun y ↦ u y 2) x := rfl

@[simp]
theorem curl3_apply_two (u : Vec3 → Vec3) (x : Vec3) :
    curl3 u x 2 = partial3 0 (fun y ↦ u y 1) x - partial3 1 (fun y ↦ u y 0) x := rfl

private theorem vec3_decomp (v : Vec3) :
    v = v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      v 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.single]

/-- Directional derivative representation of `grad3` as the Riesz dual of `fderiv`. -/
theorem fderiv_eq_inner_grad3 {f : Vec3 → ℝ} {x : Vec3} (v : Vec3) :
    fderiv ℝ f x v = ⟪grad3 f x, v⟫_ℝ := by
  conv_lhs => rw [vec3_decomp v]
  rw [map_add, map_add, map_smul, map_smul, map_smul,
      ← partial3_def, ← partial3_def, ← partial3_def]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm]

@[simp]
theorem cross3_self (a : Vec3) : cross3 a a = 0 := by
  ext i
  fin_cases i <;> simp <;> ring

theorem cross3_skew (a b : Vec3) : cross3 a b = -cross3 b a := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp]
theorem inner_cross3_left (a b : Vec3) : ⟪a, cross3 a b⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three]
  ring

@[simp]
theorem inner_cross3_right (a b : Vec3) : ⟪b, cross3 a b⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- The curl of a `C²` gradient field vanishes identically. -/
theorem curl3_grad3_eq_zero {f : Vec3 → ℝ} {x : Vec3} (hf : ContDiffAt ℝ 2 f x) :
    curl3 (grad3 f) x = 0 := by
  ext i
  fin_cases i
  · simp [partial3_comm hf 1 2]
  · simp [partial3_comm hf 2 0]
  · simp [partial3_comm hf 0 1]

private theorem contDiffAt_coord3 {u : Vec3 → Vec3} {x : Vec3}
    (hu : ContDiffAt ℝ 2 u x) (k : Fin 3) :
    ContDiffAt ℝ 2 (fun y ↦ u y k) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x hu

/-- The divergence of the curl of a `C²` vector field vanishes identically. -/
theorem div3_curl3_eq_zero {u : Vec3 → Vec3} {x : Vec3} (hu : ContDiffAt ℝ 2 u x) :
    div3 (curl3 u) x = 0 := by
  have h0 := contDiffAt_coord3 hu 0
  have h1 := contDiffAt_coord3 hu 1
  have h2 := contDiffAt_coord3 hu 2
  rw [div3_def]
  simp only [curl3_apply_zero, curl3_apply_one, curl3_apply_two]
  rw [partial3_sub (differentiableAt_partial3 h2 1) (differentiableAt_partial3 h1 2),
      partial3_sub (differentiableAt_partial3 h0 2) (differentiableAt_partial3 h2 0),
      partial3_sub (differentiableAt_partial3 h1 0) (differentiableAt_partial3 h0 1)]
  rw [partial3_comm h0 1 2, partial3_comm h1 2 0, partial3_comm h2 0 1]
  ring

/-- Baroclinic torque identity: `∇ × (f ∇ g) = ∇ f × ∇ g`. -/
theorem curl3_smul_grad3 {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : ContDiffAt ℝ 2 g x) :
    curl3 (fun y ↦ f y • grad3 g y) x = cross3 (grad3 f x) (grad3 g x) := by
  have hg0 := differentiableAt_partial3 hg 0
  have hg1 := differentiableAt_partial3 hg 1
  have hg2 := differentiableAt_partial3 hg 2
  ext i
  fin_cases i
  · change (curl3 (fun y ↦ f y • grad3 g y) x) 0 = (cross3 (grad3 f x) (grad3 g x)) 0
    simp only [curl3_apply_zero, cross3_apply_zero, grad3_apply_one,
      grad3_apply_two, PiLp.smul_apply, smul_eq_mul]
    rw [partial3_mul hf hg2, partial3_mul hf hg1, partial3_comm hg 1 2]
    ring
  · change (curl3 (fun y ↦ f y • grad3 g y) x) 1 = (cross3 (grad3 f x) (grad3 g x)) 1
    simp only [curl3_apply_one, cross3_apply_one, grad3_apply_zero,
      grad3_apply_two, PiLp.smul_apply, smul_eq_mul]
    rw [partial3_mul hf hg0, partial3_mul hf hg2, partial3_comm hg 2 0]
    ring
  · change (curl3 (fun y ↦ f y • grad3 g y) x) 2 = (cross3 (grad3 f x) (grad3 g x)) 2
    simp only [curl3_apply_two, cross3_apply_two, grad3_apply_zero, grad3_apply_one,
      PiLp.smul_apply, smul_eq_mul]
    rw [partial3_mul hf hg1, partial3_mul hf hg0, partial3_comm hg 0 1]
    ring

/-- The cross product `∇ f × ∇ g` of two `C²` gradients is solenoidal. -/
theorem div3_cross3_grad3_eq_zero {f g : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    div3 (fun y ↦ cross3 (grad3 f y) (grad3 g y)) x = 0 := by
  have hf0 := differentiableAt_partial3 hf 0
  have hf1 := differentiableAt_partial3 hf 1
  have hf2 := differentiableAt_partial3 hf 2
  have hg0 := differentiableAt_partial3 hg 0
  have hg1 := differentiableAt_partial3 hg 1
  have hg2 := differentiableAt_partial3 hg 2
  rw [div3_def]
  simp only [cross3_apply_zero, cross3_apply_one, cross3_apply_two,
    grad3_apply_zero, grad3_apply_one, grad3_apply_two]
  rw [partial3_sub (hf1.fun_mul hg2) (hf2.fun_mul hg1),
      partial3_sub (hf2.fun_mul hg0) (hf0.fun_mul hg2),
      partial3_sub (hf0.fun_mul hg1) (hf1.fun_mul hg0)]
  rw [partial3_mul hf1 hg2, partial3_mul hf2 hg1,
      partial3_mul hf2 hg0, partial3_mul hf0 hg2,
      partial3_mul hf0 hg1, partial3_mul hf1 hg0]
  rw [partial3_comm hf 1 0, partial3_comm hf 2 0, partial3_comm hf 2 1,
      partial3_comm hg 1 0, partial3_comm hg 2 0, partial3_comm hg 2 1]
  ring

/-! ### Non-degenerate polynomial witnesses -/

private theorem differentiableAt_coord2 (j : Fin 2) (x : Vec2) :
    DifferentiableAt ℝ (fun y : Vec2 ↦ y j) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt

private theorem differentiableAt_coord3 (j : Fin 3) (x : Vec3) :
    DifferentiableAt ℝ (fun y : Vec3 ↦ y j) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt

/-- Non-vanishing planar Poisson Jacobian witness: `J(x₀, x₁) = 1`. -/
theorem jacobian2_coord_witness (x : Vec2) :
    jacobian2 (fun y : Vec2 ↦ y 0) (fun y : Vec2 ↦ y 1) x = 1 := by
  rw [jacobian2_def, partial2_coord, partial2_coord, partial2_coord, partial2_coord]
  norm_num

/-- Non-vanishing planar curl witness: the rigid rotation `(-x₁, x₀)` has curl `2`. -/
theorem curl2_rotation_witness (x : Vec2) :
    curl2 (fun y : Vec2 ↦ WithLp.toLp 2 ![-y 1, y 0]) x = 2 := by
  rw [curl2_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [partial2_neg, partial2_coord, partial2_coord]
  norm_num

/-- Non-vanishing planar Laplacian witness: `Δ(x₀² + x₁²) = 4`. -/
theorem laplacian2_normSq_witness (x : Vec2) :
    laplacian2 (fun y : Vec2 ↦ y 0 * y 0 + y 1 * y 1) x = 4 := by
  have h0 : partial2 0 (fun y : Vec2 ↦ y 0 * y 0 + y 1 * y 1) = fun y ↦ (2 : ℝ) * y 0 := by
    ext y
    rw [partial2_add
          ((differentiableAt_coord2 0 y).fun_mul (differentiableAt_coord2 0 y))
          ((differentiableAt_coord2 1 y).fun_mul (differentiableAt_coord2 1 y)),
        partial2_mul (differentiableAt_coord2 0 y) (differentiableAt_coord2 0 y),
        partial2_mul (differentiableAt_coord2 1 y) (differentiableAt_coord2 1 y),
        partial2_coord, partial2_coord]
    norm_num
    ring
  have h1 : partial2 1 (fun y : Vec2 ↦ y 0 * y 0 + y 1 * y 1) = fun y ↦ (2 : ℝ) * y 1 := by
    ext y
    rw [partial2_add
          ((differentiableAt_coord2 0 y).fun_mul (differentiableAt_coord2 0 y))
          ((differentiableAt_coord2 1 y).fun_mul (differentiableAt_coord2 1 y)),
        partial2_mul (differentiableAt_coord2 0 y) (differentiableAt_coord2 0 y),
        partial2_mul (differentiableAt_coord2 1 y) (differentiableAt_coord2 1 y),
        partial2_coord, partial2_coord]
    norm_num
    ring
  rw [laplacian2_def, h0, h1]
  have hs0 : partial2 0 (fun y : Vec2 ↦ (2 : ℝ) * y 0) x = 2 * partial2 0 (fun y : Vec2 ↦ y 0) x :=
    partial2_smul (differentiableAt_coord2 0 x) 2 0
  have hs1 : partial2 1 (fun y : Vec2 ↦ (2 : ℝ) * y 1) x = 2 * partial2 1 (fun y : Vec2 ↦ y 1) x :=
    partial2_smul (differentiableAt_coord2 1 x) 2 1
  rw [hs0, hs1, partial2_coord, partial2_coord]
  norm_num

/-- Non-vanishing 3D curl witness: the rotation `(-x₁, x₀, 0)` has curl `(0, 0, 2)`. -/
theorem curl3_rotation_witness (x : Vec3) :
    curl3 (fun y : Vec3 ↦ WithLp.toLp 2 ![-y 1, y 0, 0]) x = WithLp.toLp 2 ![0, 0, 2] := by
  ext i
  fin_cases i
  · simp [partial3_coord]
  · simp [partial3_neg, partial3_coord]
  · simp [partial3_neg, partial3_coord]
    norm_num

/-- Non-vanishing 3D baroclinic witness: `∇ × (x₀ ∇ x₁) = (0, 0, 1)`. -/
theorem curl3_baroclinic_witness (x : Vec3) :
    curl3 (fun y : Vec3 ↦ y 0 • grad3 (fun z : Vec3 ↦ z 1) y) x = WithLp.toLp 2 ![0, 0, 1] := by
  have h1 : ContDiffAt ℝ 2 (fun z : Vec3 ↦ z 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt
  rw [curl3_smul_grad3 (differentiableAt_coord3 0 x) h1]
  ext i
  fin_cases i <;> simp [partial3_coord]

end FluidCalculus

end
