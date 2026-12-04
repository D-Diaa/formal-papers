module

public import PaperLib.Analysis.StokesOseenExterior.SpatialOperators

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Three-Dimensional Curl, Rigid-Motion Stream Potential, and Compactly Supported Solenoidal Lift

This module develops the three-dimensional classical curl operator on complex vector fields
`Vec3C`, the quadratic stream potential $\Psi_{\eta,\omega}(x) = \eta \times x - \|x\|^2 \omega$
whose half-curl recovers the rigid-body velocity field $\eta + \omega \times x$, and the truncated
compactly supported solenoidal rigid-motion lift
$\mathbf{U}(t, x) = \frac{1}{2} \nabla \times (\varphi(x) \Psi_{\eta(t), \omega(t)}(x))$
for exterior Oseen evolution problems:

1. **Classical 3D curl operator**: defines `OseenEvolution.curlVec3C` with `@[simp]` coordinate
   lemmas, smoothness preservation, product rule
   $\nabla \times (\varphi v) = \varphi (\nabla \times v) + (\nabla \varphi) \times v$, and
   everywhere trace-divergence annihilation `OseenEvolution.divOfGrad_classicalGrad_curlVec3C`.
2. **Rigid-motion stream potential**: defines `OseenEvolution.rigidVelocityVec3C` and
   `OseenEvolution.rigidStreamPotential`, proving coordinate formulas, norm bounds, $C^\infty$
   regularity, and $\frac{1}{2} \nabla \times (\eta \times x - \|x\|^2 \omega) = \eta + \omega
   \times x$
   (`OseenEvolution.half_curlVec3C_rigidStreamPotential`).
3. **Truncated solenoidal rigid-motion lift**: defines `OseenEvolution.rigidMotionLift`, proving
   everywhere trace-divergence vanishing (`OseenEvolution.divOfGrad_classicalGrad_rigidMotionLift`),
   agreement with the rigid velocity on open sets where $\varphi \equiv 1$
   (`OseenEvolution.rigidMotionLift_eq_rigidVelocity_of_eqOn`), compact support inheritance inside
   $B(0, 2)$ (`OseenEvolution.tsupport_rigidMotionLift_subset`), and Lipschitz-in-motion
   difference bounds (`OseenEvolution.norm_rigidMotionLift_sub_le`).
4. **Non-degenerate positive and negative witnesses**: constructs a smooth compactly supported
   cutoff on $B(0, 2)$ equal to $1$ on $B(0, 1)$ yielding a non-vanishing divergence-free lift on
   $B(0, 1)$, and verifies that the radial field $x \mapsto x^{\mathbb{C}}$ has trace divergence
   $3 \ne 0$.

## Main declarations

* `OseenEvolution.curlVec3C`, `OseenEvolution.divOfGrad_classicalGrad_curlVec3C`,
  `OseenEvolution.curlVec3C_real_smul_field`.
* `OseenEvolution.rigidVelocityVec3C`, `OseenEvolution.rigidStreamPotential`,
  `OseenEvolution.half_curlVec3C_rigidStreamPotential`.
* `OseenEvolution.rigidMotionLift`, `OseenEvolution.divOfGrad_classicalGrad_rigidMotionLift`,
  `OseenEvolution.rigidMotionLift_eq_rigidVelocity_of_eqOn`,
  `OseenEvolution.tsupport_rigidMotionLift_subset`, `OseenEvolution.norm_rigidMotionLift_sub_le`.
* `OseenEvolution.exists_smoothCutoff_rigidMotionLift_witness`,
  `OseenEvolution.not_divOfGrad_classicalGrad_radialField`.
-/

open Filter MeasureTheory Metric Set TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal InnerProductSpace Matrix Real

public section

namespace OseenEvolution

/-! ### 1. Classical Three-Dimensional Curl Operator on `Vec3C` -/

section CurlOperator

private lemma contDiff_vec3C_of_re_im {v : Euclid3 → Vec3C}
    (hv : ∀ j : Fin 3,
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x ↦ (v x j).re) ∧
        ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x ↦ (v x j).im)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) v := by
  refine contDiff_piLp' 2 fun j ↦ ?_
  have heq : (fun x ↦ v x j) =
      fun x ↦ ((v x j).re : ℂ) + Complex.I * ((v x j).im : ℂ) := by
    ext x; apply Complex.ext <;> simp
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp (hv j).1).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hv j).2))

private lemma partialDerivComplex_real_smul {φ : Euclid3 → ℝ} {g : Euclid3 → ℂ} {x : Euclid3}
    (hφ : DifferentiableAt ℝ φ x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDerivComplex i (fun y ↦ (φ y : ℂ) * g y) x =
      (partialDerivReal i φ x : ℂ) * g x + (φ x : ℂ) * partialDerivComplex i g x := by
  have hφc : HasFDerivAt (fun y ↦ (φ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hφ.hasFDerivAt
  have hprod := hφc.fun_mul hg.hasFDerivAt
  change fderiv ℝ (fun y ↦ (φ y : ℂ) * g y) x (EuclideanSpace.single i 1) = _
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    partialDerivReal_apply, partialDerivComplex_apply, smul_eq_mul]
  ring

private lemma partialDerivReal_coord (j k : Fin 3) (x : Euclid3) :
    partialDerivReal j (fun y : Euclid3 ↦ y k) x = if k = j then 1 else 0 := by
  let L : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj k
  change fderiv ℝ L x (EuclideanSpace.single j 1) = _
  rw [L.fderiv]
  simp [L, EuclideanSpace.single]

private lemma contDiff_coord (k : Fin 3) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : Euclid3 ↦ y k) :=
  (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ).contDiff

/-- Classical three-dimensional curl $\nabla \times v : \mathbb{R}^3 \to \mathbb{C}^3$ on
complex vector fields $v : \mathbb{R}^3 \to \mathbb{C}^3$. -/
@[expose] noncomputable def curlVec3C (v : Euclid3 → Vec3C) (x : Euclid3) : Vec3C :=
  classicalCurlVec3C v x

/-- Coordinate-vector unfolding formula for `curlVec3C`. -/
theorem curlVec3C_def (v : Euclid3 → Vec3C) (x : Euclid3) :
    curlVec3C v x = WithLp.toLp 2 ![
      partialDerivComplex 1 (fun y ↦ v y 2) x - partialDerivComplex 2 (fun y ↦ v y 1) x,
      partialDerivComplex 2 (fun y ↦ v y 0) x - partialDerivComplex 0 (fun y ↦ v y 2) x,
      partialDerivComplex 0 (fun y ↦ v y 1) x - partialDerivComplex 1 (fun y ↦ v y 0) x] :=
  rfl

/-- Zeroth coordinate $(\nabla \times v)_0 = \partial_1 v_2 - \partial_2 v_1$ of `curlVec3C`. -/
@[simp, grind =]
theorem curlVec3C_apply_zero (v : Euclid3 → Vec3C) (x : Euclid3) :
    curlVec3C v x 0 =
      partialDerivComplex 1 (fun y ↦ v y 2) x - partialDerivComplex 2 (fun y ↦ v y 1) x :=
  rfl

/-- First coordinate $(\nabla \times v)_1 = \partial_2 v_0 - \partial_0 v_2$ of `curlVec3C`. -/
@[simp, grind =]
theorem curlVec3C_apply_one (v : Euclid3 → Vec3C) (x : Euclid3) :
    curlVec3C v x 1 =
      partialDerivComplex 2 (fun y ↦ v y 0) x - partialDerivComplex 0 (fun y ↦ v y 2) x :=
  rfl

/-- Second coordinate $(\nabla \times v)_2 = \partial_0 v_1 - \partial_1 v_0$ of `curlVec3C`. -/
@[simp, grind =]
theorem curlVec3C_apply_two (v : Euclid3 → Vec3C) (x : Euclid3) :
    curlVec3C v x 2 =
      partialDerivComplex 0 (fun y ↦ v y 1) x - partialDerivComplex 1 (fun y ↦ v y 0) x :=
  rfl

/-- Identification of `OseenEvolution.curlVec3C` with `MeasureTheory.classicalCurlVec3C`. -/
theorem curlVec3C_eq_classicalCurlVec3C (v : Euclid3 → Vec3C) (x : Euclid3) :
    curlVec3C v x = classicalCurlVec3C v x :=
  rfl

/-- The curl of the zero vector field vanishes identically. -/
@[simp]
theorem curlVec3C_zero : curlVec3C 0 = 0 := by
  ext x j
  fin_cases j <;> simp [partialDerivComplex_apply]

/-- Smoothness preservation $v \in C^\infty \implies \nabla \times v \in C^\infty$. -/
theorem contDiff_curlVec3C {v : Euclid3 → Vec3C}
    (hv : ∀ j : Fin 3,
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x ↦ (v x j).re) ∧
        ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x ↦ (v x j).im)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (curlVec3C v) :=
  contDiff_classicalCurlVec3C (contDiff_vec3C_of_re_im hv)

/-- Exact trace-divergence annihilation $\mathrm{div}(\nabla(\nabla \times v))(x) = 0$ for every
componentwise $C^\infty$ complex vector field $v : \mathbb{R}^3 \to \mathbb{C}^3$. -/
theorem divOfGrad_classicalGrad_curlVec3C {v : Euclid3 → Vec3C}
    (hv : ∀ j : Fin 3,
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x ↦ (v x j).re) ∧
        ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x ↦ (v x j).im))
    (x : Euclid3) :
    divOfGrad (classicalGradVec3C (curlVec3C v) x) = 0 := by
  have hv_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) v := contDiff_vec3C_of_re_im hv
  have hcurl_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (curlVec3C v) := contDiff_classicalCurlVec3C hv_cd
  have hcomp_cd : ∀ k : Fin 3, ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y ↦ curlVec3C v y k) := fun k ↦
    (((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp hcurl_cd
  have hterm : ∀ k : Fin 3,
      classicalGradVec3C (curlVec3C v) x (k, k) =
        partialDerivComplex k (fun y ↦ curlVec3C v y k) x := fun k ↦ by
    rw [classicalGradVec3C_apply, partialDerivComplex_eq_re_add_I_im (hcomp_cd k) k x]
  rw [divOfGrad_def]
  simp_rw [hterm]
  exact classicalDivVec3C_classicalCurlVec3C (hv_cd.of_le (by simp)) x

/-- Product rule $\nabla \times (\varphi v)(x) = \varphi(x) (\nabla \times v)(x) +
(\nabla \varphi(x)) \times v(x)$ for real scalar multipliers
$\varphi : \mathbb{R}^3 \to \mathbb{R}$. -/
theorem curlVec3C_real_smul_field {φ : Euclid3 → ℝ} {v : Euclid3 → Vec3C} {x : Euclid3}
    (hφ : DifferentiableAt ℝ φ x) (hv : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ v y j) x) :
    curlVec3C (fun y ↦ (φ y : ℂ) • v y) x =
      (φ x : ℂ) • curlVec3C v x +
        crossVec3C
          (realToVec3C (WithLp.toLp 2 fun j : Fin 3 ↦ partialDerivReal j φ x)) (v x) := by
  ext j
  fin_cases j
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      curlVec3C_apply_zero, crossVec3C_apply_zero, realToVec3C_apply,
      partialDerivComplex_real_smul hφ (hv 2) 1,
      partialDerivComplex_real_smul hφ (hv 1) 2]
    ring
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      curlVec3C_apply_one, crossVec3C_apply_one, realToVec3C_apply,
      partialDerivComplex_real_smul hφ (hv 0) 2,
      partialDerivComplex_real_smul hφ (hv 2) 0]
    ring
  · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      curlVec3C_apply_two, crossVec3C_apply_two, realToVec3C_apply,
      partialDerivComplex_real_smul hφ (hv 1) 0,
      partialDerivComplex_real_smul hφ (hv 0) 1]
    ring

end CurlOperator

/-! ### 2. Rigid-Motion Stream Potential and Half-Curl Identity -/

section StreamPotential

/-- Complexified rigid-body velocity field $\eta + \omega \times x \in \mathbb{C}^3$ associated
with translational velocity $\eta \in \mathbb{R}^3$ and angular velocity $\omega \in \mathbb{R}^3$.
-/
@[expose] noncomputable def rigidVelocityVec3C (η ω x : Euclid3) : Vec3C :=
  realToVec3C (η + WithLp.toLp 2 (ω.ofLp ⨯₃ x.ofLp))

/-- Coordinate-vector unfolding formula for `rigidVelocityVec3C`. -/
theorem rigidVelocityVec3C_def (η ω x : Euclid3) :
    rigidVelocityVec3C η ω x = realToVec3C (η + WithLp.toLp 2 (ω.ofLp ⨯₃ x.ofLp)) :=
  rfl

/-- Zeroth coordinate $(\eta + \omega \times x)_0 = \eta_0 + \omega_1 x_2 - \omega_2 x_1$. -/
@[simp, grind =]
theorem rigidVelocityVec3C_apply_zero (η ω x : Euclid3) :
    rigidVelocityVec3C η ω x 0 = ((η 0 + (ω 1 * x 2 - ω 2 * x 1) : ℝ) : ℂ) :=
  rfl

/-- First coordinate $(\eta + \omega \times x)_1 = \eta_1 + \omega_2 x_0 - \omega_0 x_2$. -/
@[simp, grind =]
theorem rigidVelocityVec3C_apply_one (η ω x : Euclid3) :
    rigidVelocityVec3C η ω x 1 = ((η 1 + (ω 2 * x 0 - ω 0 * x 2) : ℝ) : ℂ) :=
  rfl

/-- Second coordinate $(\eta + \omega \times x)_2 = \eta_2 + \omega_0 x_1 - \omega_1 x_0$. -/
@[simp, grind =]
theorem rigidVelocityVec3C_apply_two (η ω x : Euclid3) :
    rigidVelocityVec3C η ω x 2 = ((η 2 + (ω 0 * x 1 - ω 1 * x 0) : ℝ) : ℂ) :=
  rfl

/-- Complexified rigid velocity vanishes when $\eta = 0$ and $\omega = 0$. -/
@[simp]
theorem rigidVelocityVec3C_zero_zero (x : Euclid3) :
    rigidVelocityVec3C 0 0 x = 0 := by
  ext j
  fin_cases j <;> simp

/-- Subtraction linearity of `rigidVelocityVec3C` in $(\eta, \omega)$. -/
theorem rigidVelocityVec3C_sub (η₁ ω₁ η₂ ω₂ x : Euclid3) :
    rigidVelocityVec3C η₁ ω₁ x - rigidVelocityVec3C η₂ ω₂ x =
      rigidVelocityVec3C (η₁ - η₂) (ω₁ - ω₂) x := by
  ext j
  fin_cases j <;> simp <;> ring

/-- Pointwise Euclidean norm bound $\|\eta + \omega \times x\| \le \|\eta\| + \|\omega\| \|x\|$. -/
theorem norm_rigidVelocityVec3C_le (η ω x : Euclid3) :
    ‖rigidVelocityVec3C η ω x‖ ≤ ‖η‖ + ‖ω‖ * ‖x‖ := by
  have heq : rigidVelocityVec3C η ω x =
      realToVec3C η + crossVec3C (realToVec3C ω) (realToVec3C x) := by
    ext j; fin_cases j <;> simp
  rw [heq]
  calc ‖realToVec3C η + crossVec3C (realToVec3C ω) (realToVec3C x)‖
      ≤ ‖realToVec3C η‖ + ‖crossVec3C (realToVec3C ω) (realToVec3C x)‖ := norm_add_le _ _
    _ ≤ ‖realToVec3C η‖ + ‖realToVec3C ω‖ * ‖realToVec3C x‖ :=
        add_le_add le_rfl (norm_crossVec3C_le _ _)
    _ = ‖η‖ + ‖ω‖ * ‖x‖ := by simp

/-- Quadratic rigid-motion stream potential
$\Psi_{\eta,\omega}(x) = \eta \times x - \|x\|^2 \omega \in \mathbb{C}^3$. -/
@[expose] noncomputable def rigidStreamPotential (η ω x : Euclid3) : Vec3C :=
  WithLp.toLp 2 ![
    ((η 1 * x 2 - η 2 * x 1 - ‖x‖ ^ 2 * ω 0 : ℝ) : ℂ),
    ((η 2 * x 0 - η 0 * x 2 - ‖x‖ ^ 2 * ω 1 : ℝ) : ℂ),
    ((η 0 * x 1 - η 1 * x 0 - ‖x‖ ^ 2 * ω 2 : ℝ) : ℂ)]

/-- Coordinate-vector unfolding formula for `rigidStreamPotential`. -/
theorem rigidStreamPotential_def (η ω x : Euclid3) :
    rigidStreamPotential η ω x = WithLp.toLp 2 ![
      ((η 1 * x 2 - η 2 * x 1 - ‖x‖ ^ 2 * ω 0 : ℝ) : ℂ),
      ((η 2 * x 0 - η 0 * x 2 - ‖x‖ ^ 2 * ω 1 : ℝ) : ℂ),
      ((η 0 * x 1 - η 1 * x 0 - ‖x‖ ^ 2 * ω 2 : ℝ) : ℂ)] :=
  rfl

/-- Zeroth coordinate $(\eta \times x - \|x\|^2 \omega)_0$. -/
@[simp, grind =]
theorem rigidStreamPotential_apply_zero (η ω x : Euclid3) :
    rigidStreamPotential η ω x 0 =
      ((η 1 * x 2 - η 2 * x 1 - ‖x‖ ^ 2 * ω 0 : ℝ) : ℂ) :=
  rfl

/-- First coordinate $(\eta \times x - \|x\|^2 \omega)_1$. -/
@[simp, grind =]
theorem rigidStreamPotential_apply_one (η ω x : Euclid3) :
    rigidStreamPotential η ω x 1 =
      ((η 2 * x 0 - η 0 * x 2 - ‖x‖ ^ 2 * ω 1 : ℝ) : ℂ) :=
  rfl

/-- Second coordinate $(\eta \times x - \|x\|^2 \omega)_2$. -/
@[simp, grind =]
theorem rigidStreamPotential_apply_two (η ω x : Euclid3) :
    rigidStreamPotential η ω x 2 =
      ((η 0 * x 1 - η 1 * x 0 - ‖x‖ ^ 2 * ω 2 : ℝ) : ℂ) :=
  rfl

/-- Stream potential vanishes identically when $\eta = 0$ and $\omega = 0$. -/
@[simp]
theorem rigidStreamPotential_zero_zero (x : Euclid3) :
    rigidStreamPotential 0 0 x = 0 := by
  ext j
  fin_cases j <;> simp

/-- Subtraction linearity of `rigidStreamPotential` in $(\eta, \omega)$. -/
theorem rigidStreamPotential_sub (η₁ ω₁ η₂ ω₂ x : Euclid3) :
    rigidStreamPotential η₁ ω₁ x - rigidStreamPotential η₂ ω₂ x =
      rigidStreamPotential (η₁ - η₂) (ω₁ - ω₂) x := by
  ext j
  fin_cases j <;> simp <;> ring

/-- Pointwise Euclidean norm bound $\|\eta \times x - \|x\|^2 \omega\| \le
\|x\| \|\eta\| + \|x\|^2 \|\omega\|$. -/
theorem norm_rigidStreamPotential_le (η ω x : Euclid3) :
    ‖rigidStreamPotential η ω x‖ ≤ ‖x‖ * ‖η‖ + ‖x‖ ^ 2 * ‖ω‖ := by
  have heq : rigidStreamPotential η ω x =
      crossVec3C (realToVec3C η) (realToVec3C x) - ((‖x‖ ^ 2 : ℝ) : ℂ) • realToVec3C ω := by
    ext j; fin_cases j <;> simp [sub_eq_add_neg]
  rw [heq]
  calc ‖crossVec3C (realToVec3C η) (realToVec3C x) -
          ((‖x‖ ^ 2 : ℝ) : ℂ) • realToVec3C ω‖
      ≤ ‖crossVec3C (realToVec3C η) (realToVec3C x)‖ +
          ‖((‖x‖ ^ 2 : ℝ) : ℂ) • realToVec3C ω‖ := norm_sub_le _ _
    _ ≤ ‖realToVec3C η‖ * ‖realToVec3C x‖ +
          ‖((‖x‖ ^ 2 : ℝ) : ℂ)‖ * ‖realToVec3C ω‖ :=
        add_le_add (norm_crossVec3C_le _ _) (by rw [norm_smul])
    _ = ‖x‖ * ‖η‖ + ‖x‖ ^ 2 * ‖ω‖ := by
        simp [Complex.norm_real, mul_comm]

private lemma norm_sq_euclid3 (x : Euclid3) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

private lemma contDiff_norm_sq : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : Euclid3 ↦ ‖y‖ ^ 2) := by
  have heq : (fun y : Euclid3 ↦ ‖y‖ ^ 2) =
      fun y : Euclid3 ↦ y 0 * y 0 + y 1 * y 1 + y 2 * y 2 := by
    ext y; rw [norm_sq_euclid3]; ring
  rw [heq]
  exact (((contDiff_coord 0).mul (contDiff_coord 0)).add
    ((contDiff_coord 1).mul (contDiff_coord 1))).add
    ((contDiff_coord 2).mul (contDiff_coord 2))

private lemma partialDerivReal_norm_sq (j : Fin 3) (x : Euclid3) :
    partialDerivReal j (fun y : Euclid3 ↦ ‖y‖ ^ 2) x = 2 * x j := by
  have heq : (fun y : Euclid3 ↦ ‖y‖ ^ 2) =
      fun y : Euclid3 ↦ y 0 * y 0 + y 1 * y 1 + y 2 * y 2 := by
    ext y; rw [norm_sq_euclid3]; ring
  have hd : ∀ k : Fin 3, DifferentiableAt ℝ (fun y : Euclid3 ↦ y k) x := fun k ↦
    (contDiff_coord k).differentiable (by simp) x
  have hf := (((hd 0).hasFDerivAt.fun_mul (hd 0).hasFDerivAt).fun_add
    ((hd 1).hasFDerivAt.fun_mul (hd 1).hasFDerivAt)).fun_add
    ((hd 2).hasFDerivAt.fun_mul (hd 2).hasFDerivAt)
  rw [heq, partialDerivReal_apply, hf.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [← partialDerivReal_apply, ← partialDerivReal_apply, ← partialDerivReal_apply,
    partialDerivReal_coord, partialDerivReal_coord, partialDerivReal_coord]
  fin_cases j <;> simp <;> ring

private lemma partialDerivReal_stream_coord (j : Fin 3) (a b c : ℝ) (i₁ i₂ : Fin 3)
    (x : Euclid3) :
    partialDerivReal j (fun y : Euclid3 ↦ a * y i₁ - b * y i₂ - ‖y‖ ^ 2 * c) x =
      a * (if i₁ = j then 1 else 0) - b * (if i₂ = j then 1 else 0) - 2 * x j * c := by
  have hd₁ : DifferentiableAt ℝ (fun y : Euclid3 ↦ y i₁) x :=
    (contDiff_coord i₁).differentiable (by simp) x
  have hd₂ : DifferentiableAt ℝ (fun y : Euclid3 ↦ y i₂) x :=
    (contDiff_coord i₂).differentiable (by simp) x
  have hd_nsq : DifferentiableAt ℝ (fun y : Euclid3 ↦ ‖y‖ ^ 2) x :=
    contDiff_norm_sq.differentiable (by simp) x
  have hf := (((hd₁.hasFDerivAt.const_mul a).fun_sub (hd₂.hasFDerivAt.const_mul b)).fun_sub
    (hd_nsq.hasFDerivAt.mul_const c))
  rw [partialDerivReal_apply, hf.fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul]
  rw [← partialDerivReal_apply, ← partialDerivReal_apply, ← partialDerivReal_apply,
    partialDerivReal_coord, partialDerivReal_coord, partialDerivReal_norm_sq]
  ring

/-- Smoothness $x \mapsto \Psi_{\eta,\omega}(x) \in C^\infty(\mathbb{R}^3; \mathbb{C}^3)$
of the quadratic rigid-motion stream potential. -/
theorem contDiff_rigidStreamPotential (η ω : Euclid3) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (rigidStreamPotential η ω) := by
  refine contDiff_piLp' 2 fun j ↦ ?_
  fin_cases j
  · exact Complex.ofRealCLM.contDiff.comp
      (((contDiff_const.mul (contDiff_coord 2)).sub
        (contDiff_const.mul (contDiff_coord 1))).sub (contDiff_norm_sq.mul contDiff_const))
  · exact Complex.ofRealCLM.contDiff.comp
      (((contDiff_const.mul (contDiff_coord 0)).sub
        (contDiff_const.mul (contDiff_coord 2))).sub (contDiff_norm_sq.mul contDiff_const))
  · exact Complex.ofRealCLM.contDiff.comp
      (((contDiff_const.mul (contDiff_coord 1)).sub
        (contDiff_const.mul (contDiff_coord 0))).sub (contDiff_norm_sq.mul contDiff_const))

/-- Exact vector-calculus identity
$\frac{1}{2} \nabla \times (\eta \times x - \|x\|^2 \omega) = \eta + \omega \times x$
for all $\eta, \omega, x \in \mathbb{R}^3$. -/
theorem half_curlVec3C_rigidStreamPotential (η ω x : Euclid3) :
    (1 / 2 : ℂ) • curlVec3C (rigidStreamPotential η ω) x =
      rigidVelocityVec3C η ω x := by
  have hcd := contDiff_rigidStreamPotential η ω
  have hcomp : ∀ k : Fin 3, ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y ↦ rigidStreamPotential η ω y k) :=
    fun k ↦ (((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp hcd
  have hpd (j k : Fin 3) :
      partialDerivComplex j (fun y ↦ rigidStreamPotential η ω y k) x =
        (partialDerivReal j (fun y ↦ (rigidStreamPotential η ω y k).re) x : ℂ) +
          Complex.I * (partialDerivReal j (fun y ↦ (rigidStreamPotential η ω y k).im) x : ℂ) :=
    partialDerivComplex_eq_re_add_I_im (hcomp k) j x
  have hre0 : (fun y ↦ (rigidStreamPotential η ω y 0).re) =
      fun y ↦ η 1 * y 2 - η 2 * y 1 - ‖y‖ ^ 2 * ω 0 :=
    funext fun y ↦ by rw [rigidStreamPotential_apply_zero, Complex.ofReal_re]
  have hre1 : (fun y ↦ (rigidStreamPotential η ω y 1).re) =
      fun y ↦ η 2 * y 0 - η 0 * y 2 - ‖y‖ ^ 2 * ω 1 :=
    funext fun y ↦ by rw [rigidStreamPotential_apply_one, Complex.ofReal_re]
  have hre2 : (fun y ↦ (rigidStreamPotential η ω y 2).re) =
      fun y ↦ η 0 * y 1 - η 1 * y 0 - ‖y‖ ^ 2 * ω 2 :=
    funext fun y ↦ by rw [rigidStreamPotential_apply_two, Complex.ofReal_re]
  have him : ∀ k : Fin 3, (fun y ↦ (rigidStreamPotential η ω y k).im) = fun _ ↦ 0 := fun k ↦ by
    ext y
    fin_cases k
    · rw [Fin.zero_eta, rigidStreamPotential_apply_zero, Complex.ofReal_im]
    · rw [Fin.mk_one, rigidStreamPotential_apply_one, Complex.ofReal_im]
    · dsimp
  ext j
  fin_cases j
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, curlVec3C_apply_zero,
      rigidVelocityVec3C_apply_zero, hpd 1 2, hpd 2 1, hre1, hre2, him,
      partialDerivReal_const, Pi.zero_apply, partialDerivReal_stream_coord]
    norm_num
    ring
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, curlVec3C_apply_one,
      rigidVelocityVec3C_apply_one, hpd 2 0, hpd 0 2, hre0, hre2, him,
      partialDerivReal_const, Pi.zero_apply, partialDerivReal_stream_coord]
    norm_num
    ring
  · simp only [Fin.reduceFinMk, PiLp.smul_apply, smul_eq_mul, curlVec3C_apply_two,
      rigidVelocityVec3C_apply_two, hpd 0 1, hpd 1 0, hre0, hre1, him,
      partialDerivReal_const, Pi.zero_apply, partialDerivReal_stream_coord]
    norm_num
    ring

end StreamPotential

/-! ### 3. Truncated Solenoidal Rigid-Motion Lift -/

section TruncatedLift

private lemma differentiableAt_rigidStreamPotential_coord (a b x : Euclid3) (j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ rigidStreamPotential a b y j) x :=
  ((((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp
    (contDiff_rigidStreamPotential a b)).differentiable (by simp) x

/-- Truncated solenoidal rigid-motion lift
$\mathbf{U}(t, x) = \frac{1}{2} \nabla \times (\varphi(x) (\eta(t) \times x - \|x\|^2 \omega(t)))$
associated with a spatial cutoff $\varphi : \mathbb{R}^3 \to \mathbb{R}$ and rigid-motion
velocities $\eta, \omega : \mathbb{R} \to \mathbb{R}^3$. -/
@[expose] noncomputable def rigidMotionLift (φ : Euclid3 → ℝ) (η ω : ℝ → Euclid3)
    (t : ℝ) (x : Euclid3) : Vec3C :=
  (1 / 2 : ℂ) • curlVec3C (fun y ↦ (φ y : ℂ) • rigidStreamPotential (η t) (ω t) y) x

/-- Definitional unfolding formula for `rigidMotionLift`. -/
theorem rigidMotionLift_def (φ : Euclid3 → ℝ) (η ω : ℝ → Euclid3) (t : ℝ) (x : Euclid3) :
    rigidMotionLift φ η ω t x =
      (1 / 2 : ℂ) • curlVec3C (fun y ↦ (φ y : ℂ) • rigidStreamPotential (η t) (ω t) y) x :=
  rfl

/-- Evaluation formula for `rigidMotionLift`. -/
@[simp, grind =]
theorem rigidMotionLift_apply (φ : Euclid3 → ℝ) (η ω : ℝ → Euclid3) (t : ℝ) (x : Euclid3) :
    rigidMotionLift φ η ω t x =
      (1 / 2 : ℂ) • curlVec3C (fun y ↦ (φ y : ℂ) • rigidStreamPotential (η t) (ω t) y) x :=
  rfl

/-- The lift induced by the zero cutoff vanishes identically. -/
@[simp]
theorem rigidMotionLift_zero_cutoff (η ω : ℝ → Euclid3) (t : ℝ) :
    rigidMotionLift 0 η ω t = 0 := by
  ext x j
  fin_cases j <;> simp [curlVec3C_def, partialDerivComplex_apply]

/-- The lift of the zero rigid motion vanishes identically. -/
@[simp]
theorem rigidMotionLift_zero_motion (φ : Euclid3 → ℝ) (t : ℝ) :
    rigidMotionLift φ 0 0 t = 0 := by
  ext x j
  fin_cases j <;> simp [curlVec3C_def, partialDerivComplex_apply]

/-- Smoothness $x \mapsto \mathbf{U}(t, x) \in C^\infty(\mathbb{R}^3; \mathbb{C}^3)$ of the
truncated solenoidal rigid-motion lift for smooth cutoff $\varphi \in C^\infty(\mathbb{R}^3;
\mathbb{R})$. -/
theorem contDiff_rigidMotionLift {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (η ω : ℝ → Euclid3) (t : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (rigidMotionLift φ η ω t) := by
  have hpot : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun y ↦ (φ y : ℂ) • rigidStreamPotential (η t) (ω t) y) :=
    (Complex.ofRealCLM.contDiff.comp hφ).smul (contDiff_rigidStreamPotential (η t) (ω t))
  exact (contDiff_const (c := (1 / 2 : ℂ))).smul (contDiff_classicalCurlVec3C hpot)

/-- Everywhere trace-divergence annihilation
$\mathrm{div}(\nabla(\mathbf{U}(t, \cdot)))(x) = 0$ for every smooth spatial cutoff
$\varphi \in C^\infty(\mathbb{R}^3; \mathbb{R})$. -/
theorem divOfGrad_classicalGrad_rigidMotionLift {φ : Euclid3 → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (η ω : ℝ → Euclid3) (t : ℝ) (x : Euclid3) :
    divOfGrad (classicalGradVec3C (rigidMotionLift φ η ω t) x) = 0 := by
  have hpot : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun y ↦ (φ y : ℂ) • rigidStreamPotential (η t) (ω t) y) :=
    (Complex.ofRealCLM.contDiff.comp hφ).smul (contDiff_rigidStreamPotential (η t) (ω t))
  have hcurl_cd := contDiff_classicalCurlVec3C hpot
  have hpot_smooth : ∀ j : Fin 3,
      ContDiff ℝ (↑(⊤ : ℕ∞))
          (fun y ↦ ((φ y : ℂ) • rigidStreamPotential (η t) (ω t) y j).re) ∧
        ContDiff ℝ (↑(⊤ : ℕ∞))
          (fun y ↦ ((φ y : ℂ) • rigidStreamPotential (η t) (ω t) y j).im) := fun j ↦ by
    have hj : ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun y ↦ ((φ y : ℂ) • rigidStreamPotential (η t) (ω t) y) j) :=
      (((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp hpot
    exact ⟨Complex.reCLM.contDiff.comp hj, Complex.imCLM.contDiff.comp hj⟩
  have hgrad_smul : classicalGradVec3C (rigidMotionLift φ η ω t) x =
      (1 / 2 : ℂ) • classicalGradVec3C
        (curlVec3C (fun y ↦ (φ y : ℂ) • rigidStreamPotential (η t) (ω t) y)) x := by
    ext p
    have hcomp : ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun y ↦ curlVec3C (fun z ↦ (φ z : ℂ) • rigidStreamPotential (η t) (ω t) z) y p.1) :=
      (((EuclideanSpace.proj p.1 : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp hcurl_cd
    have hre_cd : ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun y ↦ (curlVec3C (fun z ↦ (φ z : ℂ) • rigidStreamPotential (η t) (ω t) z) y p.1).re) :=
      Complex.reCLM.contDiff.comp hcomp
    have him_cd : ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun y ↦ (curlVec3C (fun z ↦ (φ z : ℂ) • rigidStreamPotential (η t) (ω t) z) y p.1).im) :=
      Complex.imCLM.contDiff.comp hcomp
    have hre : (fun y ↦ (rigidMotionLift φ η ω t y p.1).re) =
        fun y ↦ (1 / 2 : ℝ) *
          (curlVec3C (fun z ↦ (φ z : ℂ) • rigidStreamPotential (η t) (ω t) z) y p.1).re := by
      ext y; simp
    have him : (fun y ↦ (rigidMotionLift φ η ω t y p.1).im) =
        fun y ↦ (1 / 2 : ℝ) *
          (curlVec3C (fun z ↦ (φ z : ℂ) • rigidStreamPotential (η t) (ω t) z) y p.1).im := by
      ext y; simp
    have hfre := ((hre_cd.differentiable (by simp) x).hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv
    have hfim := ((him_cd.differentiable (by simp) x).hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv
    rw [PiLp.smul_apply, smul_eq_mul, classicalGradVec3C_apply, classicalGradVec3C_apply,
      hre, him, partialDerivReal_apply, partialDerivReal_apply, hfre, hfim]
    simp only [smul_apply, smul_eq_mul, partialDerivReal_apply]
    push_cast
    ring
  rw [hgrad_smul, divOfGrad_smul, divOfGrad_classicalGrad_curlVec3C hpot_smooth x, mul_zero]

/-- On any open set $U \subseteq \mathbb{R}^3$ where $\varphi \equiv 1$, the truncated lift
$\mathbf{U}(t, x)$ agrees pointwise with the complexified rigid velocity
$\eta(t) + \omega(t) \times x$. -/
theorem rigidMotionLift_eq_rigidVelocity_of_eqOn {φ : Euclid3 → ℝ} {U : Set Euclid3}
    (hU : IsOpen U) (hφ : Set.EqOn φ 1 U) (η ω : ℝ → Euclid3) (t : ℝ)
    {x : Euclid3} (hx : x ∈ U) :
    rigidMotionLift φ η ω t x = rigidVelocityVec3C (η t) (ω t) x := by
  have hev : φ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hφ
  have hdiff : DifferentiableAt ℝ φ x :=
    (differentiableAt_const (1 : ℝ)).congr_of_eventuallyEq hev
  have hfderiv : fderiv ℝ φ x = 0 := by rw [hev.fderiv_eq]; simp
  rw [rigidMotionLift_def,
    curlVec3C_real_smul_field hdiff (differentiableAt_rigidStreamPotential_coord (η t) (ω t) x),
    hφ hx]
  have hgrad_zero : (WithLp.toLp 2 fun j : Fin 3 ↦ partialDerivReal j φ x) = 0 := by
    ext j; simp [partialDerivReal_apply, hfderiv]
  rw [hgrad_zero, realToVec3C_zero, crossVec3C_zero_left, add_zero, Pi.one_apply,
    Complex.ofReal_one, one_smul, half_curlVec3C_rigidStreamPotential]

/-- Topological support inclusion $\mathrm{supp}(\mathbf{U}(t, \cdot)) \subseteq
\mathrm{supp}(\varphi)$ for every cutoff $\varphi : \mathbb{R}^3 \to \mathbb{R}$ and
$t \in \mathbb{R}$. -/
theorem tsupport_rigidMotionLift_subset_tsupport (φ : Euclid3 → ℝ) (η ω : ℝ → Euclid3)
    (t : ℝ) :
    tsupport (rigidMotionLift φ η ω t) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport φ)
  rw [Function.mem_support] at hx
  by_contra hnot
  have hev : φ =ᶠ[𝓝 x] 0 := Filter.eventuallyEq_of_mem
    ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot)
    (fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy)
  have hdiff : DifferentiableAt ℝ φ x :=
    (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev
  have hfderiv : fderiv ℝ φ x = 0 := by rw [hev.fderiv_eq]; simp
  apply hx
  rw [rigidMotionLift_def,
    curlVec3C_real_smul_field hdiff (differentiableAt_rigidStreamPotential_coord (η t) (ω t) x),
    image_eq_zero_of_notMem_tsupport hnot]
  have hgrad_zero : (WithLp.toLp 2 fun j : Fin 3 ↦ partialDerivReal j φ x) = 0 := by
    ext j; simp [partialDerivReal_apply, hfderiv]
  rw [hgrad_zero, realToVec3C_zero, crossVec3C_zero_left, add_zero, Complex.ofReal_zero,
    zero_smul, smul_zero]

/-- Compact support inheritance: if $\varphi$ has compact support contained in $B(0, 2)$, then
$\mathbf{U}(t, \cdot)$ has compact support contained in $B(0, 2)$ for every $t \in \mathbb{R}$. -/
theorem tsupport_rigidMotionLift_subset {φ : Euclid3 → ℝ}
    (hφ_supp : HasCompactSupport φ) (hφ_ball : tsupport φ ⊆ ball 0 2)
    (η ω : ℝ → Euclid3) (t : ℝ) :
    HasCompactSupport (rigidMotionLift φ η ω t) ∧
      tsupport (rigidMotionLift φ η ω t) ⊆ ball 0 2 := by
  have hsub := tsupport_rigidMotionLift_subset_tsupport φ η ω t
  exact ⟨HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact
      ((subset_tsupport _).trans hsub), hsub.trans hφ_ball⟩

private lemma rigidMotionLift_eq_add {φ : Euclid3 → ℝ} {x : Euclid3}
    (hφ : DifferentiableAt ℝ φ x) (η ω : ℝ → Euclid3) (t : ℝ) :
    rigidMotionLift φ η ω t x =
      (φ x : ℂ) • rigidVelocityVec3C (η t) (ω t) x +
        (1 / 2 : ℂ) • crossVec3C
          (realToVec3C (WithLp.toLp 2 fun j : Fin 3 ↦ partialDerivReal j φ x))
          (rigidStreamPotential (η t) (ω t) x) := by
  rw [rigidMotionLift_def,
    curlVec3C_real_smul_field hφ (differentiableAt_rigidStreamPotential_coord (η t) (ω t) x),
    smul_add, ← mul_smul, mul_comm (1 / 2 : ℂ) (φ x : ℂ), mul_smul,
    half_curlVec3C_rigidStreamPotential]

/-- Time-difference linearity $\mathbf{U}(t, x) - \mathbf{U}(\tau, x) =
\mathbf{U}_{\eta(\cdot) - \eta(\tau),\, \omega(\cdot) - \omega(\tau)}(t, x)$ whenever
$\varphi$ is differentiable at $x$. -/
theorem rigidMotionLift_sub_time {φ : Euclid3 → ℝ} {x : Euclid3}
    (hφ : DifferentiableAt ℝ φ x) (η ω : ℝ → Euclid3) (t τ : ℝ) :
    rigidMotionLift φ η ω t x - rigidMotionLift φ η ω τ x =
      rigidMotionLift φ (fun s ↦ η s - η τ) (fun s ↦ ω s - ω τ) t x := by
  rw [rigidMotionLift_eq_add hφ η ω t, rigidMotionLift_eq_add hφ η ω τ,
    rigidMotionLift_eq_add hφ (fun s ↦ η s - η τ) (fun s ↦ ω s - ω τ) t]
  ext j
  fin_cases j <;> simp <;> ring

private lemma norm_grad_phi_le {φ : Euclid3 → ℝ} (x : Euclid3) :
    ‖realToVec3C (WithLp.toLp 2 fun j : Fin 3 ↦ partialDerivReal j φ x)‖ ≤
      Real.sqrt 3 * ‖fderiv ℝ φ x‖ := by
  rw [norm_realToVec3C,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  have hcomp (j : Fin 3) : ‖partialDerivReal j φ x‖ ^ 2 ≤ ‖fderiv ℝ φ x‖ ^ 2 := by
    rw [partialDerivReal_apply]
    have hle : ‖fderiv ℝ φ x (EuclideanSpace.single j 1)‖ ≤
        ‖fderiv ℝ φ x‖ * ‖(EuclideanSpace.single j (1 : ℝ) : Euclid3)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have hunit : ‖(EuclideanSpace.single j (1 : ℝ) : Euclid3)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      fin_cases j <;> simp [EuclideanSpace.single]
    rw [hunit, mul_one] at hle
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  linarith [hcomp 0, hcomp 1, hcomp 2]

/-- Pointwise Euclidean norm bound on `rigidMotionLift φ η ω t x` in terms of $|\varphi(x)|$,
$\|D\varphi(x)\|$, $\|x\|$, $\|\eta(t)\|$, and $\|\omega(t)\|$. -/
theorem norm_rigidMotionLift_le {φ : Euclid3 → ℝ} {x : Euclid3}
    (hφ : DifferentiableAt ℝ φ x) (η ω : ℝ → Euclid3) (t : ℝ) :
    ‖rigidMotionLift φ η ω t x‖ ≤
      (|φ x| * (1 + ‖x‖) + (Real.sqrt 3 / 2) * ‖fderiv ℝ φ x‖ * (‖x‖ + ‖x‖ ^ 2)) *
        (‖η t‖ + ‖ω t‖) := by
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have hterm1 : ‖(φ x : ℂ) • rigidVelocityVec3C (η t) (ω t) x‖ ≤
      |φ x| * (1 + ‖x‖) * (‖η t‖ + ‖ω t‖) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hv : ‖rigidVelocityVec3C (η t) (ω t) x‖ ≤ (1 + ‖x‖) * (‖η t‖ + ‖ω t‖) := by
      have h1 := norm_rigidVelocityVec3C_le (η t) (ω t) x
      nlinarith [norm_nonneg (η t), norm_nonneg (ω t), norm_nonneg x]
    calc |φ x| * ‖rigidVelocityVec3C (η t) (ω t) x‖
        ≤ |φ x| * ((1 + ‖x‖) * (‖η t‖ + ‖ω t‖)) :=
          mul_le_mul_of_nonneg_left hv (abs_nonneg _)
      _ = |φ x| * (1 + ‖x‖) * (‖η t‖ + ‖ω t‖) := by ring
  have hterm2 : ‖(1 / 2 : ℂ) • crossVec3C
      (realToVec3C (WithLp.toLp 2 fun j : Fin 3 ↦ partialDerivReal j φ x))
      (rigidStreamPotential (η t) (ω t) x)‖ ≤
      (Real.sqrt 3 / 2) * ‖fderiv ℝ φ x‖ * (‖x‖ + ‖x‖ ^ 2) * (‖η t‖ + ‖ω t‖) := by
    rw [norm_smul, hhalf]
    have hpot_le : ‖rigidStreamPotential (η t) (ω t) x‖ ≤
        (‖x‖ + ‖x‖ ^ 2) * (‖η t‖ + ‖ω t‖) := by
      have h1 := norm_rigidStreamPotential_le (η t) (ω t) x
      nlinarith [norm_nonneg (η t), norm_nonneg (ω t), norm_nonneg x, sq_nonneg ‖x‖]
    have hcross_le := norm_crossVec3C_le
      (realToVec3C (WithLp.toLp 2 fun j : Fin 3 ↦ partialDerivReal j φ x))
      (rigidStreamPotential (η t) (ω t) x)
    have hprod_le : ‖realToVec3C (WithLp.toLp 2 fun j : Fin 3 ↦ partialDerivReal j φ x)‖ *
        ‖rigidStreamPotential (η t) (ω t) x‖ ≤
        (Real.sqrt 3 * ‖fderiv ℝ φ x‖) * ((‖x‖ + ‖x‖ ^ 2) * (‖η t‖ + ‖ω t‖)) :=
      mul_le_mul (norm_grad_phi_le x) hpot_le (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg _))
    linarith
  rw [rigidMotionLift_eq_add hφ η ω t]
  calc ‖(φ x : ℂ) • rigidVelocityVec3C (η t) (ω t) x +
          (1 / 2 : ℂ) • crossVec3C
            (realToVec3C (WithLp.toLp 2 fun j : Fin 3 ↦ partialDerivReal j φ x))
            (rigidStreamPotential (η t) (ω t) x)‖
      ≤ ‖(φ x : ℂ) • rigidVelocityVec3C (η t) (ω t) x‖ +
          ‖(1 / 2 : ℂ) • crossVec3C
            (realToVec3C (WithLp.toLp 2 fun j : Fin 3 ↦ partialDerivReal j φ x))
            (rigidStreamPotential (η t) (ω t) x)‖ := norm_add_le _ _
    _ ≤ |φ x| * (1 + ‖x‖) * (‖η t‖ + ‖ω t‖) +
          (Real.sqrt 3 / 2) * ‖fderiv ℝ φ x‖ * (‖x‖ + ‖x‖ ^ 2) * (‖η t‖ + ‖ω t‖) :=
        add_le_add hterm1 hterm2
    _ = (|φ x| * (1 + ‖x‖) + (Real.sqrt 3 / 2) * ‖fderiv ℝ φ x‖ * (‖x‖ + ‖x‖ ^ 2)) *
          (‖η t‖ + ‖ω t‖) := by ring

/-- Explicit Lipschitz-in-motion difference estimate
$\|\mathbf{U}(t, x) - \mathbf{U}(\tau, x)\| \le C(\varphi, x) (\|\eta(t) - \eta(\tau)\| +
\|\omega(t) - \omega(\tau)\|)$ with
$C(\varphi, x) = |\varphi(x)|(1 + \|x\|) + \frac{\sqrt{3}}{2}\|D\varphi(x)\|(\|x\| + \|x\|^2)$. -/
theorem norm_rigidMotionLift_sub_le {φ : Euclid3 → ℝ} {x : Euclid3}
    (hφ : DifferentiableAt ℝ φ x) (η ω : ℝ → Euclid3) (t τ : ℝ) :
    ‖rigidMotionLift φ η ω t x - rigidMotionLift φ η ω τ x‖ ≤
      (|φ x| * (1 + ‖x‖) + (Real.sqrt 3 / 2) * ‖fderiv ℝ φ x‖ * (‖x‖ + ‖x‖ ^ 2)) *
        (‖η t - η τ‖ + ‖ω t - ω τ‖) := by
  rw [rigidMotionLift_sub_time hφ η ω t τ]
  exact norm_rigidMotionLift_le hφ (fun s ↦ η s - η τ) (fun s ↦ ω s - ω τ) t

end TruncatedLift

/-! ### 4. Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: there exists a smooth compactly supported cutoff
$\varphi \in C_c^\infty(B(0, 2); \mathbb{R})$ equal to $1$ on $B(0, 1)$ such that for the unit
translational motion $\eta(t) = e_0$, $\omega(t) = 0$, the lift $\mathbf{U}(t, \cdot)$ is
everywhere divergence-free, compactly supported in $B(0, 2)$, and strictly non-vanishing on
$B(0, 1)$. -/
theorem exists_smoothCutoff_rigidMotionLift_witness :
    ∃ φ : Euclid3 → ℝ,
      HasCompactSupport φ ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) φ ∧ tsupport φ ⊆ ball 0 2 ∧
        Set.EqOn φ 1 (ball 0 1) ∧
        ∀ (t : ℝ) (x : Euclid3),
          divOfGrad (classicalGradVec3C
            (rigidMotionLift φ (fun _ ↦ EuclideanSpace.single 0 1) 0 t) x) = 0 ∧
          (x ∈ ball 0 1 →
            rigidMotionLift φ (fun _ ↦ EuclideanSpace.single 0 1) 0 t x =
              realToVec3C (EuclideanSpace.single 0 1) ∧
            rigidMotionLift φ (fun _ ↦ EuclideanSpace.single 0 1) 0 t x ≠ 0) := by
  obtain ⟨φ, hφ_cd, -, hφ_one, hφ_supp, hφ_ball⟩ :=
    (isCompact_closedBall (x := (0 : Euclid3)) (r := 1)).exists_contDiff_cutoff
      (Metric.isOpen_ball (x := (0 : Euclid3)) (ε := 2))
      (Metric.closedBall_subset_ball (by norm_num))
  have hφ_eqOn : Set.EqOn φ 1 (ball 0 1) := fun x hx ↦
    interior_subset (hφ_one (Metric.ball_subset_closedBall hx))
  refine ⟨φ, hφ_supp, hφ_cd, hφ_ball, hφ_eqOn, fun t x ↦ ⟨?_, fun hx ↦ ?_⟩⟩
  · exact divOfGrad_classicalGrad_rigidMotionLift hφ_cd _ _ t x
  · have heq := rigidMotionLift_eq_rigidVelocity_of_eqOn Metric.isOpen_ball hφ_eqOn
      (fun _ ↦ EuclideanSpace.single 0 1) 0 t hx
    have hvel : rigidVelocityVec3C (EuclideanSpace.single 0 1) ((0 : ℝ → Euclid3) t) x =
        realToVec3C (EuclideanSpace.single 0 1) := by
      ext j
      fin_cases j <;> simp [EuclideanSpace.single]
    rw [heq, hvel]
    refine ⟨rfl, fun hzero ↦ ?_⟩
    have h0 := congrArg (fun v : Vec3C ↦ v 0) hzero
    simp [EuclideanSpace.single] at h0

/-- Negative witness: the smooth radial vector field $x \mapsto x^{\mathbb{C}}$ is not
solenoidal, having constant trace divergence $\mathrm{div}(\nabla(x \mapsto x^{\mathbb{C}}))(x)
= 3 \ne 0$ at every $x \in \mathbb{R}^3$. -/
theorem not_divOfGrad_classicalGrad_radialField (x : Euclid3) :
    divOfGrad (classicalGradVec3C (fun y : Euclid3 ↦ realToVec3C y) x) = 3 ∧
      divOfGrad (classicalGradVec3C (fun y : Euclid3 ↦ realToVec3C y) x) ≠ 0 := by
  have hre (k : Fin 3) : (fun y : Euclid3 ↦ (realToVec3C y k).re) = fun y ↦ y k := by
    ext y; simp
  have him (k : Fin 3) : (fun y : Euclid3 ↦ (realToVec3C y k).im) = fun _ ↦ 0 := by
    ext y; simp
  have hval : divOfGrad (classicalGradVec3C (fun y : Euclid3 ↦ realToVec3C y) x) = 3 := by
    rw [divOfGrad_def, Fin.sum_univ_three]
    simp only [classicalGradVec3C_apply, hre, him, partialDerivReal_const, Pi.zero_apply,
      partialDerivReal_coord, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_zero,
      mul_zero, add_zero]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end Witnesses

end OseenEvolution
