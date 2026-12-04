/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.ConformalSymGrad.PlanarNewtonian

import TauCeti.Analysis.Complex.Pompeiu.Newtonian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Planar Conformal Symmetric-Gradient Decomposition and Schauder Bounds

This module constructs the canonical two-dimensional conformal symmetric-gradient decomposition
`D = ā(D) • 1 + symmGrad (Ψ̄(D))` for symmetric `2 × 2` matrix fields `D` whose traceless part is
compactly supported and globally Hölder continuous, together with algebraic linearity properties,
uniform fixed-disc Schauder estimates, and explicit non-vacuity and sharpness witnesses.

## Main declarations

* `TauCeti.PDE.traceless2D`, `TauCeti.PDE.traceless2DCLM`, `TauCeti.PDE.matrixEntryCLM`,
  `TauCeti.PDE.trace_traceless2D`, `TauCeti.PDE.traceless2D_add`, `TauCeti.PDE.traceless2D_sub`,
  `TauCeti.PDE.traceless2D_smul`, `TauCeti.PDE.norm_traceless2D_le`: traceless projection on
  real `2 × 2` matrices, its continuous linear map wrappers, and Frobenius-norm contractivity.
* `TauCeti.PDE.conformalPotentialP`, `TauCeti.PDE.conformalPotentialQ`,
  `TauCeti.PDE.conformalPotentials_c2_laplacian`, `TauCeti.PDE.conformalPotential_schauder`:
  conjugate conformal Newtonian potentials solving the planar Poisson equations for the traceless
  components of `D`, their $C^2$ regularity, and fixed-disc Schauder bounds.
* `TauCeti.PDE.conformalSymGradPsi`, `TauCeti.PDE.conformalSymGradScalar`: displacement field
  and conformal scalar factor, with zero/identity normalization, homogeneity, additivity,
  subtractivity, pointwise decomposition `TauCeti.PDE.eq_conformalSymGradScalar_smul_add_symmGrad`,
  and uniform fixed-disc Schauder estimates `TauCeti.PDE.exists_conformalSymGrad_bounds`.
* `TauCeti.PDE.traceless2D_diag_witness`, `TauCeti.PDE.conformalSymGrad_const_one_witness`,
  `TauCeti.PDE.not_eq_conformalSymGrad_of_skew`: positive witnesses and skew-symmetric sharpness
  obstruction.
-/

@[expose] public section

noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set
  TopologicalSpace
open scoped ContDiff Convolution ENNReal Matrix.Norms.Frobenius NNReal RealInnerProductSpace
  Topology

namespace TauCeti.PDE

open PaperLib.Analysis.PDE

/-! ### Traceless Projection and Conformal Symmetric-Gradient Potentials -/

section ConformalSymGrad

/-- The traceless part `A - (1 / 2) * tr(A) • I₂` of a real `2 × 2` matrix `A`. -/
def traceless2D (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  A - ((1 / 2 : ℝ) * A.trace) • 1

theorem traceless2D_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    traceless2D A = A - ((1 / 2 : ℝ) * A.trace) • 1 := rfl

@[simp, grind =]
theorem traceless2D_apply_zero_zero (A : Matrix (Fin 2) (Fin 2) ℝ) :
    traceless2D A 0 0 = (1 / 2 : ℝ) * (A 0 0 - A 1 1) := by
  simp only [traceless2D_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; ring

@[simp, grind =]
theorem traceless2D_apply_one_one (A : Matrix (Fin 2) (Fin 2) ℝ) :
    traceless2D A 1 1 = (1 / 2 : ℝ) * (A 1 1 - A 0 0) := by
  simp only [traceless2D_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; ring

@[simp, grind =]
theorem traceless2D_apply_zero_one (A : Matrix (Fin 2) (Fin 2) ℝ) :
    traceless2D A 0 1 = A 0 1 := by simp [traceless2D_def]

@[simp, grind =]
theorem traceless2D_apply_one_zero (A : Matrix (Fin 2) (Fin 2) ℝ) :
    traceless2D A 1 0 = A 1 0 := by simp [traceless2D_def]

/-- The traceless part `traceless2D A` has vanishing trace. -/
@[simp, grind =]
theorem trace_traceless2D (A : Matrix (Fin 2) (Fin 2) ℝ) : (traceless2D A).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    traceless2D_apply_zero_zero, traceless2D_apply_one_one]; ring

@[simp, grind =]
theorem traceless2D_zero : traceless2D 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem traceless2D_one : traceless2D 1 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `traceless2D` is additive. -/
@[simp, grind =]
theorem traceless2D_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    traceless2D (A + B) = traceless2D A + traceless2D B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `traceless2D` respects subtraction. -/
@[simp, grind =]
theorem traceless2D_sub (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    traceless2D (A - B) = traceless2D A - traceless2D B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `traceless2D` is homogeneous under real scalar multiplication. -/
@[simp, grind =]
theorem traceless2D_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    traceless2D (c • A) = c • traceless2D A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Continuous linear map extracting the `(i, j)`-entry of a real `2 × 2` matrix. -/
def matrixEntryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun A ↦ A i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

theorem matrixEntryCLM_def (i j : Fin 2) :
    matrixEntryCLM i j =
      LinearMap.toContinuousLinearMap ⟨⟨fun A ↦ A i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem matrixEntryCLM_apply (i j : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixEntryCLM i j A = A i j := rfl

/-- Continuous linear projection sending a real `2 × 2` matrix to its traceless part. -/
def traceless2DCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨traceless2D, traceless2D_add⟩, traceless2D_smul⟩

theorem traceless2DCLM_def :
    traceless2DCLM =
      LinearMap.toContinuousLinearMap ⟨⟨traceless2D, traceless2D_add⟩, traceless2D_smul⟩ := rfl

@[simp, grind =]
theorem traceless2DCLM_apply (A : Matrix (Fin 2) (Fin 2) ℝ) :
    traceless2DCLM A = traceless2D A := rfl

/-- The traceless projection `traceless2D` is contractive for the Frobenius norm. -/
theorem norm_traceless2D_le (A : Matrix (Fin 2) (Fin 2) ℝ) : ‖traceless2D A‖ ≤ ‖A‖ := by
  have hsq (M : Matrix (Fin 2) (Fin 2) ℝ) :
      ‖M‖ ^ 2 = M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 := by
    rw [Matrix.frobenius_norm_def]
    simp only [Fin.sum_univ_two, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]; ring
  have h1 := hsq (traceless2D A)
  rw [traceless2D_apply_zero_zero, traceless2D_apply_one_one, traceless2D_apply_zero_one,
    traceless2D_apply_one_zero] at h1
  nlinarith [norm_nonneg (traceless2D A), norm_nonneg A, h1, hsq A, sq_nonneg (A 0 0 + A 1 1)]

/-- First conformal Newtonian potential solving `Δ Φ₁ = (1 / 2) * (D₀₀ - D₁₁)`. -/
def conformalPotentialP (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) : ℂ → ℝ :=
  (-planarNewtonianKernel) ⋆ fun z ↦ (1 / 2 : ℝ) * (D (e2C.symm z) 0 0 - D (e2C.symm z) 1 1)

theorem conformalPotentialP_def (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) :
    conformalPotentialP D = (-planarNewtonianKernel) ⋆
      fun z ↦ (1 / 2 : ℝ) * (D (e2C.symm z) 0 0 - D (e2C.symm z) 1 1) := rfl

/-- Second conformal Newtonian potential solving `Δ Φ₂ = D₀₁`. -/
def conformalPotentialQ (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) : ℂ → ℝ :=
  (-planarNewtonianKernel) ⋆ fun z ↦ D (e2C.symm z) 0 1

theorem conformalPotentialQ_def (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) :
    conformalPotentialQ D = (-planarNewtonianKernel) ⋆ fun z ↦ D (e2C.symm z) 0 1 := rfl

/-- The displacement field `Ψ̄(D)` in `D = ā(D) • 1 + symmGrad (Ψ̄(D))`. -/
def conformalSymGradPsi (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![2 * (fderiv ℝ (conformalPotentialP D) (e2C x) 1 +
        fderiv ℝ (conformalPotentialQ D) (e2C x) Complex.I),
      2 * (fderiv ℝ (conformalPotentialQ D) (e2C x) 1 -
        fderiv ℝ (conformalPotentialP D) (e2C x) Complex.I)]

theorem conformalSymGradPsi_def (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    conformalSymGradPsi D x = (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      ![2 * (fderiv ℝ (conformalPotentialP D) (e2C x) 1 +
          fderiv ℝ (conformalPotentialQ D) (e2C x) Complex.I),
        2 * (fderiv ℝ (conformalPotentialQ D) (e2C x) 1 -
          fderiv ℝ (conformalPotentialP D) (e2C x) Complex.I)] := rfl

@[simp, grind =]
theorem conformalSymGradPsi_apply_zero (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    conformalSymGradPsi D x 0 = 2 * (fderiv ℝ (conformalPotentialP D) (e2C x) 1 +
      fderiv ℝ (conformalPotentialQ D) (e2C x) Complex.I) := rfl

@[simp, grind =]
theorem conformalSymGradPsi_apply_one (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    conformalSymGradPsi D x 1 = 2 * (fderiv ℝ (conformalPotentialQ D) (e2C x) 1 -
      fderiv ℝ (conformalPotentialP D) (e2C x) Complex.I) := rfl

/-- The scalar conformal factor `ā(D)` in `D = ā(D) • 1 + symmGrad (Ψ̄(D))`. -/
def conformalSymGradScalar (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (D x 0 0 + D x 1 1) -
    (fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialP D) z 1) (e2C x) 1 -
      fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialP D) z Complex.I) (e2C x) Complex.I) -
    2 * fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialQ D) z Complex.I) (e2C x) 1

theorem conformalSymGradScalar_def (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    conformalSymGradScalar D x = (1 / 2 : ℝ) * (D x 0 0 + D x 1 1) -
      (fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialP D) z 1) (e2C x) 1 -
        fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialP D) z Complex.I) (e2C x) Complex.I) -
      2 * fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialQ D) z Complex.I) (e2C x) 1 := rfl

/-- `conformalPotentialP D` equals the negated planar Newtonian convolution of the `(0, 0)`-entry
of `traceless2D (D ∘ e2C.symm)`. -/
theorem conformalPotentialP_eq_neg_conv
    (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) :
    conformalPotentialP D = -(planarNewtonianKernel ⋆ fun z ↦ traceless2D (D (e2C.symm z)) 0 0) :=
  funext fun _ ↦ by
    rw [conformalPotentialP_def, convolution_def, Pi.neg_apply, convolution_def, ← integral_neg]
    exact integral_congr_ae (.of_forall fun _ ↦ by simp [traceless2D_apply_zero_zero])

/-- `conformalPotentialQ D` equals the negated planar Newtonian convolution of the `(0, 1)`-entry
of `traceless2D (D ∘ e2C.symm)`. -/
theorem conformalPotentialQ_eq_neg_conv
    (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) :
    conformalPotentialQ D = -(planarNewtonianKernel ⋆ fun z ↦ traceless2D (D (e2C.symm z)) 0 1) :=
  funext fun _ ↦ by
    rw [conformalPotentialQ_def, convolution_def, Pi.neg_apply, convolution_def, ← integral_neg]
    exact integral_congr_ae (.of_forall fun _ ↦ by simp [traceless2D_apply_zero_one])

@[simp, grind =]
theorem conformalPotentialP_zero : conformalPotentialP 0 = 0 :=
  funext fun _ ↦ by simp [conformalPotentialP_def, convolution_def]

@[simp, grind =]
theorem conformalPotentialQ_zero : conformalPotentialQ 0 = 0 :=
  funext fun _ ↦ by simp [conformalPotentialQ_def, convolution_def]

@[simp, grind =]
theorem conformalSymGradPsi_zero (x : EuclideanSpace ℝ (Fin 2)) :
    conformalSymGradPsi 0 x = 0 := by ext i; fin_cases i <;> simp

@[simp, grind =]
theorem conformalSymGradScalar_zero (x : EuclideanSpace ℝ (Fin 2)) :
    conformalSymGradScalar 0 x = 0 := by simp [conformalSymGradScalar_def]

@[simp, grind =]
theorem conformalSymGradPsi_const_one (x : EuclideanSpace ℝ (Fin 2)) :
    conformalSymGradPsi (fun _ ↦ 1) x = 0 := by
  have hP : conformalPotentialP (fun _ ↦ 1) = 0 :=
    funext fun _ ↦ by simp [conformalPotentialP_def, convolution_def]
  have hQ : conformalPotentialQ (fun _ ↦ 1) = 0 :=
    funext fun _ ↦ by simp [conformalPotentialQ_def, convolution_def]
  ext i; fin_cases i <;> simp [hP, hQ]

@[simp, grind =]
theorem conformalSymGradScalar_const_one (x : EuclideanSpace ℝ (Fin 2)) :
    conformalSymGradScalar (fun _ ↦ 1) x = 1 := by
  have hP : conformalPotentialP (fun _ ↦ 1) = 0 :=
    funext fun _ ↦ by simp [conformalPotentialP_def, convolution_def]
  have hQ : conformalPotentialQ (fun _ ↦ 1) = 0 :=
    funext fun _ ↦ by simp [conformalPotentialQ_def, convolution_def]
  simp only [conformalSymGradScalar_def, Matrix.one_apply_eq, hP, hQ, fderiv_zero]; norm_num

private lemma fderiv_const_mul_uncond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : E → ℝ) (x : E) : fderiv ℝ (fun y ↦ c * f y) x = c • fderiv ℝ f x := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : DifferentiableAt ℝ f x
    · exact (hf.hasFDerivAt.const_mul c).fderiv
    · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) x := fun h ↦ hf <| by
        have h1 : DifferentiableAt ℝ (fun y ↦ c⁻¹ * (c * f y)) x := h.const_mul c⁻¹
        simpa [inv_mul_cancel_left₀ hc] using h1
      rw [fderiv_zero_of_not_differentiableAt hcf, fderiv_zero_of_not_differentiableAt hf,
        smul_zero]

private lemma conformalPotentials_smul (c : ℝ)
    (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) :
    conformalPotentialP (c • D) = (fun z ↦ c * conformalPotentialP D z) ∧
    conformalPotentialQ (c • D) = (fun z ↦ c * conformalPotentialQ D z) := by
  refine ⟨funext fun z ↦ ?_, funext fun z ↦ ?_⟩ <;>
  · simp only [conformalPotentialP_def, conformalPotentialQ_def, convolution_def, Pi.smul_apply,
      Matrix.smul_apply, smul_eq_mul, lsmul_apply, Pi.neg_apply, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)

/-- `conformalSymGradPsi` is homogeneous under real scalar multiplication. -/
theorem conformalSymGradPsi_smul (c : ℝ)
    (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    conformalSymGradPsi (c • D) x = c • conformalSymGradPsi D x := by
  obtain ⟨hP, hQ⟩ := conformalPotentials_smul c D
  ext i; fin_cases i
  · change conformalSymGradPsi (c • D) x 0 = c * conformalSymGradPsi D x 0
    simp only [conformalSymGradPsi_apply_zero, hP, hQ, fderiv_const_mul_uncond, smul_apply,
      smul_eq_mul]; ring
  · change conformalSymGradPsi (c • D) x 1 = c * conformalSymGradPsi D x 1
    simp only [conformalSymGradPsi_apply_one, hP, hQ, fderiv_const_mul_uncond, smul_apply,
      smul_eq_mul]; ring

/-- `conformalSymGradScalar` is homogeneous under real scalar multiplication. -/
theorem conformalSymGradScalar_smul (c : ℝ)
    (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    conformalSymGradScalar (c • D) x = c * conformalSymGradScalar D x := by
  obtain ⟨hP, hQ⟩ := conformalPotentials_smul c D
  simp only [conformalSymGradScalar_def, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, hP, hQ,
    fderiv_const_mul_uncond, smul_apply]
  ring

private lemma traceless_entry_holder_support {γ H : ℝ≥0}
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hs : HasCompactSupport (fun x ↦ traceless2D (D x)))
    (hH : HolderWith H γ (fun x ↦ traceless2D (D x))) (i j : Fin 2) :
    let f : ℂ → ℝ := fun z ↦ traceless2D (D (e2C.symm z)) i j
    HasCompactSupport f ∧ HolderWith H γ f := by
  intro f
  refine ⟨HasCompactSupport.of_support_subset_isCompact
      (hs.comp_homeomorph e2C.symm.toHomeomorph).isCompact fun z hz ↦ subset_tsupport _
        (fun h0 ↦ hz (by
          have h0' : traceless2D (D (e2C.symm z)) = 0 := h0
          change traceless2D (D (e2C.symm z)) i j = 0; rw [h0']; rfl)),
    holderOnWith_univ.mp <| HolderOnWith.of_dist_le fun x _ y _ ↦ ?_⟩
  calc dist (f x) (f y) = ‖(traceless2D (D (e2C.symm x)) - traceless2D (D (e2C.symm y))) i j‖ := by
        rw [dist_eq_norm]; rfl
    _ ≤ dist (traceless2D (D (e2C.symm x))) (traceless2D (D (e2C.symm y))) := by
        rw [dist_eq_norm]; exact Matrix.norm_apply_le_frobenius_norm _ i j
    _ ≤ (H : ℝ) * dist x y ^ (γ : ℝ) := by
        simpa only [e2C.symm.isometry.dist_eq] using hH.dist_le (e2C.symm x) (e2C.symm y)

/-- When `traceless2D ∘ D` is compactly supported and globally `γ`-Hölder (`0 < γ < 1`), the
conformal Newtonian potentials `conformalPotentialP D` and `conformalPotentialQ D` are `C²` on `ℂ`
and satisfy the pointwise Poisson equations for the `(0, 0)`- and `(0, 1)`-entries of
`traceless2D (D ∘ e2C.symm)`. -/
theorem conformalPotentials_c2_laplacian {γ H : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1)
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hs : HasCompactSupport (fun x ↦ traceless2D (D x)))
    (hH : HolderWith H γ (fun x ↦ traceless2D (D x))) :
    ContDiff ℝ 2 (conformalPotentialP D) ∧
    (∀ z, Δ (conformalPotentialP D) z = traceless2D (D (e2C.symm z)) 0 0) ∧
    ContDiff ℝ 2 (conformalPotentialQ D) ∧
    (∀ z, Δ (conformalPotentialQ D) z = traceless2D (D (e2C.symm z)) 0 1) := by
  have hsingle (i j : Fin 2) :
      let f : ℂ → ℝ := fun z ↦ traceless2D (D (e2C.symm z)) i j
      ContDiff ℝ 2 (-(planarNewtonianKernel ⋆ f)) ∧
        ∀ z, Δ (-(planarNewtonianKernel ⋆ f)) z = f z := by
    intro f
    obtain ⟨hfc, hfH⟩ := traceless_entry_holder_support hs hH i j
    obtain ⟨r, hr, hsub⟩ := hfc.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℂ)
    obtain ⟨M, hM⟩ := (hfH.continuous hγ).bounded_above_of_compact_support hfc
    obtain ⟨_, hC⟩ :=
      exists_contDiff_holderOnWith_iteratedFDeriv_two_planarNewtonianKernel_convolution
        hγ hγ1 0 hr.le le_rfl
    obtain ⟨hcd, hΔ, -⟩ := hC ((subset_tsupport f).trans hsub) hfH fun z ↦
      (hM z).trans (Real.le_coe_toNNReal M)
    refine ⟨hcd.neg, fun z ↦ ?_⟩
    have hlap : Δ (-(planarNewtonianKernel ⋆ f)) z = -Δ (planarNewtonianKernel ⋆ f) z := by
      rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
        show fderiv ℝ (-(planarNewtonianKernel ⋆ f)) = -(fderiv ℝ (planarNewtonianKernel ⋆ f)) from
          funext fun _ ↦ fderiv_fun_neg,
        show fderiv ℝ (-fderiv ℝ (planarNewtonianKernel ⋆ f)) z =
          -(fderiv ℝ (fderiv ℝ (planarNewtonianKernel ⋆ f)) z) from fderiv_fun_neg, map_neg]
    rw [hlap, congrFun hΔ z, Pi.neg_apply, neg_neg]
  rw [conformalPotentialP_eq_neg_conv, conformalPotentialQ_eq_neg_conv]
  exact ⟨(hsingle 0 0).1, (hsingle 0 0).2, (hsingle 0 1).1, (hsingle 0 1).2⟩

private lemma conformalPotentials_add {γ H₁ H₂ : ℝ≥0} (hγ : 0 < γ)
    {D₁ D₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hs₁ : HasCompactSupport (fun x ↦ traceless2D (D₁ x)))
    (hs₂ : HasCompactSupport (fun x ↦ traceless2D (D₂ x)))
    (hH₁ : HolderWith H₁ γ (fun x ↦ traceless2D (D₁ x)))
    (hH₂ : HolderWith H₂ γ (fun x ↦ traceless2D (D₂ x))) :
    conformalPotentialP (D₁ + D₂) = conformalPotentialP D₁ + conformalPotentialP D₂ ∧
    conformalPotentialQ (D₁ + D₂) = conformalPotentialQ D₁ + conformalPotentialQ D₂ := by
  have hadd (i j : Fin 2) :
      -(planarNewtonianKernel ⋆ fun z ↦ traceless2D ((D₁ + D₂) (e2C.symm z)) i j) =
        -(planarNewtonianKernel ⋆ fun z ↦ traceless2D (D₁ (e2C.symm z)) i j) +
          -(planarNewtonianKernel ⋆ fun z ↦ traceless2D (D₂ (e2C.symm z)) i j) := by
    obtain ⟨hc₁, hH₁'⟩ := traceless_entry_holder_support hs₁ hH₁ i j
    obtain ⟨hc₂, hH₂'⟩ := traceless_entry_holder_support hs₂ hH₂ i j
    have hsum : (fun w ↦ traceless2D ((D₁ + D₂) (e2C.symm w)) i j) =
        (fun w ↦ traceless2D (D₁ (e2C.symm w)) i j) -
          -(fun w ↦ traceless2D (D₂ (e2C.symm w)) i j) := by funext w; simp [sub_neg_eq_add]
    have h1 := planarNewtonianKernel_conv_sub_eq (hH₁'.continuous hγ) hc₁
      (hH₂'.continuous hγ).neg hc₂.neg
    funext z; rw [hsum, Pi.neg_apply, Pi.add_apply, Pi.neg_apply, Pi.neg_apply, ← neg_add]
    congr 1; rw [congrFun h1 z]; simp [convolution_def, integral_neg]
  rw [conformalPotentialP_eq_neg_conv, conformalPotentialP_eq_neg_conv,
    conformalPotentialP_eq_neg_conv, conformalPotentialQ_eq_neg_conv,
    conformalPotentialQ_eq_neg_conv, conformalPotentialQ_eq_neg_conv]
  exact ⟨hadd 0 0, hadd 0 1⟩

/-- Additivity of `conformalSymGradPsi` on matrix fields with compactly supported `γ`-Hölder
traceless parts (`0 < γ < 1`). -/
theorem conformalSymGradPsi_add {γ H₁ H₂ : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1)
    {D₁ D₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hs₁ : HasCompactSupport (fun x ↦ traceless2D (D₁ x)))
    (hs₂ : HasCompactSupport (fun x ↦ traceless2D (D₂ x)))
    (hH₁ : HolderWith H₁ γ (fun x ↦ traceless2D (D₁ x)))
    (hH₂ : HolderWith H₂ γ (fun x ↦ traceless2D (D₂ x))) (x : EuclideanSpace ℝ (Fin 2)) :
    conformalSymGradPsi (D₁ + D₂) x = conformalSymGradPsi D₁ x + conformalSymGradPsi D₂ x := by
  obtain ⟨hP₁, _, hQ₁, _⟩ := conformalPotentials_c2_laplacian hγ hγ1 hs₁ hH₁
  obtain ⟨hP₂, _, hQ₂, _⟩ := conformalPotentials_c2_laplacian hγ hγ1 hs₂ hH₂
  obtain ⟨hPa, hQa⟩ := conformalPotentials_add hγ hs₁ hs₂ hH₁ hH₂
  have hd (u : ℂ → ℝ) (hu : ContDiff ℝ 2 u) : DifferentiableAt ℝ u (e2C x) :=
    hu.differentiable (by norm_num) _
  ext i; fin_cases i
  · change conformalSymGradPsi (D₁ + D₂) x 0 =
      conformalSymGradPsi D₁ x 0 + conformalSymGradPsi D₂ x 0
    simp only [conformalSymGradPsi_apply_zero, hPa, hQa,
      fderiv_add (hd _ hP₁) (hd _ hP₂), fderiv_add (hd _ hQ₁) (hd _ hQ₂), add_apply]; ring
  · change conformalSymGradPsi (D₁ + D₂) x 1 =
      conformalSymGradPsi D₁ x 1 + conformalSymGradPsi D₂ x 1
    simp only [conformalSymGradPsi_apply_one, hPa, hQa,
      fderiv_add (hd _ hP₁) (hd _ hP₂), fderiv_add (hd _ hQ₁) (hd _ hQ₂), add_apply]; ring

/-- Additivity of `conformalSymGradScalar` on matrix fields with compactly supported `γ`-Hölder
traceless parts (`0 < γ < 1`). -/
theorem conformalSymGradScalar_add {γ H₁ H₂ : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1)
    {D₁ D₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hs₁ : HasCompactSupport (fun x ↦ traceless2D (D₁ x)))
    (hs₂ : HasCompactSupport (fun x ↦ traceless2D (D₂ x)))
    (hH₁ : HolderWith H₁ γ (fun x ↦ traceless2D (D₁ x)))
    (hH₂ : HolderWith H₂ γ (fun x ↦ traceless2D (D₂ x))) (x : EuclideanSpace ℝ (Fin 2)) :
    conformalSymGradScalar (D₁ + D₂) x =
      conformalSymGradScalar D₁ x + conformalSymGradScalar D₂ x := by
  obtain ⟨hP₁, _, hQ₁, _⟩ := conformalPotentials_c2_laplacian hγ hγ1 hs₁ hH₁
  obtain ⟨hP₂, _, hQ₂, _⟩ := conformalPotentials_c2_laplacian hγ hγ1 hs₂ hH₂
  obtain ⟨hPa, hQa⟩ := conformalPotentials_add hγ hs₁ hs₂ hH₁ hH₂
  have hd2 (u₁ u₂ : ℂ → ℝ) (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂) (v w : ℂ) :
      fderiv ℝ (fun z ↦ fderiv ℝ (u₁ + u₂) z v) (e2C x) w =
        fderiv ℝ (fun z ↦ fderiv ℝ u₁ z v) (e2C x) w +
          fderiv ℝ (fun z ↦ fderiv ℝ u₂ z v) (e2C x) w := by
    have hfun : (fun z ↦ fderiv ℝ (u₁ + u₂) z v) =
        (fun z ↦ fderiv ℝ u₁ z v) + (fun z ↦ fderiv ℝ u₂ z v) := funext fun z ↦ by
      rw [fderiv_add (hu₁.differentiable (by norm_num) z) (hu₂.differentiable (by norm_num) z)]; rfl
    rw [hfun, fderiv_add
      (((hu₁.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
        one_ne_zero _)
      (((hu₂.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
        one_ne_zero _), add_apply]
  simp only [conformalSymGradScalar_def, Pi.add_apply, Matrix.add_apply, hPa, hQa,
    hd2 _ _ hP₁ hP₂, hd2 _ _ hQ₁ hQ₂]; ring

private lemma neg_one_smul_traceless_props {γ H : ℝ≥0}
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hs : HasCompactSupport (fun x ↦ traceless2D (D x)))
    (hH : HolderWith H γ (fun x ↦ traceless2D (D x))) :
    HasCompactSupport (fun y ↦ traceless2D (((-1 : ℝ) • D) y)) ∧
    HolderWith H γ (fun y ↦ traceless2D (((-1 : ℝ) • D) y)) := by
  have heq : (fun y ↦ traceless2D (((-1 : ℝ) • D) y)) = fun y ↦ -traceless2D (D y) :=
    funext fun y ↦ by rw [Pi.smul_apply, traceless2D_smul, neg_one_smul]
  rw [heq]
  exact ⟨hs.neg, holderOnWith_univ.mp <| HolderOnWith.of_dist_le fun x _ y _ ↦ by
    simpa only [dist_neg_neg] using hH.dist_le x y⟩

/-- Subtractivity of `conformalSymGradPsi` on matrix fields with compactly supported `γ`-Hölder
traceless parts (`0 < γ < 1`). -/
theorem conformalSymGradPsi_sub {γ H₁ H₂ : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1)
    {D₁ D₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hs₁ : HasCompactSupport (fun x ↦ traceless2D (D₁ x)))
    (hs₂ : HasCompactSupport (fun x ↦ traceless2D (D₂ x)))
    (hH₁ : HolderWith H₁ γ (fun x ↦ traceless2D (D₁ x)))
    (hH₂ : HolderWith H₂ γ (fun x ↦ traceless2D (D₂ x))) (x : EuclideanSpace ℝ (Fin 2)) :
    conformalSymGradPsi (D₁ - D₂) x = conformalSymGradPsi D₁ x - conformalSymGradPsi D₂ x := by
  obtain ⟨hs₂', hH₂'⟩ := neg_one_smul_traceless_props hs₂ hH₂
  rw [show D₁ - D₂ = D₁ + (-1 : ℝ) • D₂ by ext y i j; simp [sub_eq_add_neg],
    conformalSymGradPsi_add hγ hγ1 hs₁ hs₂' hH₁ hH₂' x, conformalSymGradPsi_smul, neg_one_smul,
    sub_eq_add_neg]

/-- Subtractivity of `conformalSymGradScalar` on matrix fields with compactly supported `γ`-Hölder
traceless parts (`0 < γ < 1`). -/
theorem conformalSymGradScalar_sub {γ H₁ H₂ : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1)
    {D₁ D₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hs₁ : HasCompactSupport (fun x ↦ traceless2D (D₁ x)))
    (hs₂ : HasCompactSupport (fun x ↦ traceless2D (D₂ x)))
    (hH₁ : HolderWith H₁ γ (fun x ↦ traceless2D (D₁ x)))
    (hH₂ : HolderWith H₂ γ (fun x ↦ traceless2D (D₂ x))) (x : EuclideanSpace ℝ (Fin 2)) :
    conformalSymGradScalar (D₁ - D₂) x =
      conformalSymGradScalar D₁ x - conformalSymGradScalar D₂ x := by
  obtain ⟨hs₂', hH₂'⟩ := neg_one_smul_traceless_props hs₂ hH₂
  rw [show D₁ - D₂ = D₁ + (-1 : ℝ) • D₂ by ext y i j; simp [sub_eq_add_neg],
    conformalSymGradScalar_add hγ hγ1 hs₁ hs₂' hH₁ hH₂' x, conformalSymGradScalar_smul]; ring

/-- Scalar multiplication pulls out of `partialDeriv` for real-valued differentiable functions on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem partialDeriv_const_mul {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (k : Fin 2) (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    partialDeriv k (fun y ↦ c * f y) x = c * partialDeriv k f x :=
  partialDeriv_const_smul k c hf

private lemma contDiff_one_conformalSymGradPsi
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hP : ContDiff ℝ 2 (conformalPotentialP D)) (hQ : ContDiff ℝ 2 (conformalPotentialQ D)) :
    ContDiff ℝ 1 (conformalSymGradPsi D) := by
  have hfd (u : ℂ → ℝ) (hu : ContDiff ℝ 2 u) (v : ℂ) :
      ContDiff ℝ 1 fun x ↦ fderiv ℝ u (e2C x) v :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).comp
      e2C.toContinuousLinearMap.contDiff
  have heq : conformalSymGradPsi D = fun x ↦
      conformalSymGradPsi D x 0 • EuclideanSpace.single 0 (1 : ℝ) +
        conformalSymGradPsi D x 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    funext x; ext i; fin_cases i <;> simp
  rw [heq]
  exact ((contDiff_const.mul ((hfd _ hP 1).add (hfd _ hQ Complex.I))).smul contDiff_const).add
    ((contDiff_const.mul ((hfd _ hQ 1).sub (hfd _ hP Complex.I))).smul contDiff_const)

private lemma partialDeriv_conformalSymGradPsi_coords
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hP : ContDiff ℝ 2 (conformalPotentialP D)) (hQ : ContDiff ℝ 2 (conformalPotentialQ D))
    (hC1 : ContDiff ℝ 1 (conformalSymGradPsi D)) (i : Fin 2) :
    (fun x ↦ partialDeriv i (conformalSymGradPsi D) x 0) =
      (fun x ↦ 2 * (fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialP D) z 1) (e2C x)
            (e2C (EuclideanSpace.single i 1)) +
          fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialQ D) z Complex.I) (e2C x)
            (e2C (EuclideanSpace.single i 1)))) ∧
    (fun x ↦ partialDeriv i (conformalSymGradPsi D) x 1) =
      (fun x ↦ 2 * (fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialQ D) z 1) (e2C x)
            (e2C (EuclideanSpace.single i 1)) -
          fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialP D) z Complex.I) (e2C x)
            (e2C (EuclideanSpace.single i 1)))) := by
  have hd (u : ℂ → ℝ) (hu : ContDiff ℝ 2 u) (v : ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ u (e2C y) v) x :=
    (((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).comp
      e2C.toContinuousLinearMap.contDiff).differentiable one_ne_zero x
  refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩
  · rw [← partialDeriv_proj i 0 (hC1.differentiable one_ne_zero x),
      show (fun y ↦ conformalSymGradPsi D y 0) = fun y ↦
        2 * (fderiv ℝ (conformalPotentialP D) (e2C y) 1 +
          fderiv ℝ (conformalPotentialQ D) (e2C y) Complex.I) from rfl,
      partialDeriv_const_mul i 2 ((hd _ hP 1 x).fun_add (hd _ hQ Complex.I x)),
      partialDeriv_add i (hd _ hP 1 x) (hd _ hQ Complex.I x)]
    match i with
    | 0 =>
      rw [partialDeriv_zero_comp_e2C (fun z ↦ fderiv ℝ (conformalPotentialP D) z 1),
        partialDeriv_zero_comp_e2C (fun z ↦ fderiv ℝ (conformalPotentialQ D) z Complex.I),
        e2C_single_zero]
    | 1 =>
      rw [partialDeriv_one_comp_e2C (fun z ↦ fderiv ℝ (conformalPotentialP D) z 1),
        partialDeriv_one_comp_e2C (fun z ↦ fderiv ℝ (conformalPotentialQ D) z Complex.I),
        e2C_single_one]
  · rw [← partialDeriv_proj i 1 (hC1.differentiable one_ne_zero x),
      show (fun y ↦ conformalSymGradPsi D y 1) = fun y ↦
        2 * (fderiv ℝ (conformalPotentialQ D) (e2C y) 1 -
          fderiv ℝ (conformalPotentialP D) (e2C y) Complex.I) from rfl,
      partialDeriv_const_mul i 2 ((hd _ hQ 1 x).fun_sub (hd _ hP Complex.I x)),
      partialDeriv_sub i (hd _ hQ 1 x) (hd _ hP Complex.I x)]
    match i with
    | 0 =>
      rw [partialDeriv_zero_comp_e2C (fun z ↦ fderiv ℝ (conformalPotentialQ D) z 1),
        partialDeriv_zero_comp_e2C (fun z ↦ fderiv ℝ (conformalPotentialP D) z Complex.I),
        e2C_single_zero]
    | 1 =>
      rw [partialDeriv_one_comp_e2C (fun z ↦ fderiv ℝ (conformalPotentialQ D) z 1),
        partialDeriv_one_comp_e2C (fun z ↦ fderiv ℝ (conformalPotentialP D) z Complex.I),
        e2C_single_one]

/-- Pointwise 2D conformal symmetric-gradient decomposition: for any symmetric `2 × 2` matrix field
`D` whose traceless part is `γ`-Hölder (`0 < γ < 1`) with compact support,
`D x = conformalSymGradScalar D x • 1 + symmGrad (conformalSymGradPsi D) x`. -/
theorem eq_conformalSymGradScalar_smul_add_symmGrad {γ H : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1)
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hs : HasCompactSupport (fun x ↦ traceless2D (D x)))
    (hH : HolderWith H γ (fun x ↦ traceless2D (D x)))
    {x : EuclideanSpace ℝ (Fin 2)} (hsym : (D x).IsSymm) :
    D x = conformalSymGradScalar D x • 1 + symmGrad (conformalSymGradPsi D) x := by
  obtain ⟨hP, hΔP, hQ, hΔQ⟩ := conformalPotentials_c2_laplacian hγ hγ1 hs hH
  have hC1 := contDiff_one_conformalSymGradPsi hP hQ
  have hΔP_eq := hΔP (e2C x)
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
    ((hP.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _),
    e2C.symm_apply_apply, traceless2D_apply_zero_zero] at hΔP_eq
  have hΔQ_eq := hΔQ (e2C x)
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
    ((hQ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _),
    e2C.symm_apply_apply, traceless2D_apply_zero_one] at hΔQ_eq
  have hcomm (u : ℂ → ℝ) (hu : ContDiff ℝ 2 u) :
      fderiv ℝ (fun z ↦ fderiv ℝ u z 1) (e2C x) Complex.I =
        fderiv ℝ (fun z ↦ fderiv ℝ u z Complex.I) (e2C x) 1 := by
    have hcd : ContDiff ℝ 2 (fun y ↦ u (e2C y)) := hu.comp e2C.toContinuousLinearMap.contDiff
    have h := partialDeriv_comm hcd.contDiffAt (x := x) 1 0
    rw [show partialDeriv 0 (fun y ↦ u (e2C y)) = fun y ↦ fderiv ℝ u (e2C y) 1 from
        funext (partialDeriv_zero_comp_e2C u),
      show partialDeriv 1 (fun y ↦ u (e2C y)) = fun y ↦ fderiv ℝ u (e2C y) Complex.I from
        funext (partialDeriv_one_comp_e2C u),
      partialDeriv_one_comp_e2C (fun z ↦ fderiv ℝ u z 1),
      partialDeriv_zero_comp_e2C (fun z ↦ fderiv ℝ u z Complex.I)] at h
    exact h
  have hcommP := hcomm _ hP; have hcommQ := hcomm _ hQ
  have hsym01 : D x 1 0 = D x 0 1 := by simpa [Matrix.IsSymm] using congrFun (congrFun hsym 0) 1
  have hψ0 (k : Fin 2) := (partialDeriv_proj k 0 (hC1.differentiable one_ne_zero x)).trans
    (congrFun (partialDeriv_conformalSymGradPsi_coords hP hQ hC1 k).1 x)
  have hψ1 (k : Fin 2) := (partialDeriv_proj k 1 (hC1.differentiable one_ne_zero x)).trans
    (congrFun (partialDeriv_conformalSymGradPsi_coords hP hQ hC1 k).2 x)
  ext i j; fin_cases i <;> fin_cases j
  · change D x 0 0 = (conformalSymGradScalar D x • 1 + symmGrad (conformalSymGradPsi D) x) 0 0
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      symmGrad_apply, hψ0 0, e2C_single_zero, conformalSymGradScalar_def]; linarith
  · change D x 0 1 = (conformalSymGradScalar D x • 1 + symmGrad (conformalSymGradPsi D) x) 0 1
    simp only [Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_zero, zero_add,
      symmGrad_apply, hψ0 1, hψ1 0, e2C_single_zero, e2C_single_one]; linarith
  · change D x 1 0 = (conformalSymGradScalar D x • 1 + symmGrad (conformalSymGradPsi D) x) 1 0
    simp only [Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_zero, zero_add,
      symmGrad_apply, hψ0 1, hψ1 0, e2C_single_zero, e2C_single_one]; linarith
  · change D x 1 1 = (conformalSymGradScalar D x • 1 + symmGrad (conformalSymGradPsi D) x) 1 1
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      symmGrad_apply, hψ1 1, e2C_single_one, conformalSymGradScalar_def]; linarith

/-! ### Uniform Fixed-Disc Schauder Bounds -/

/-- Multiplying a real-valued `HolderOnWith` function on `s` by a constant `c` scales the Hölder
constant by `‖c‖₊`. -/
theorem holderOnWith_const_mul {X : Type*} [PseudoMetricSpace X] {γ K : ℝ≥0}
    {s : Set X} {f : X → ℝ} (c : ℝ) (hf : HolderOnWith K γ f s) :
    HolderOnWith (‖c‖₊ * K) γ (fun x ↦ c * f x) s :=
  HolderOnWith.of_dist_le fun x hx y hy ↦ by
    rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.dist_eq] using hf.dist_le hx hy) (abs_nonneg c)

/-- Uniform and Hölder bounds for directional second derivatives
`x ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z v) (e2C x) w` along unit vectors `v, w : ℂ`, extracted from
fixed-disc bounds on `iteratedFDeriv ℝ 2 u`. -/
theorem norm_and_holderOnWith_fderiv_fderiv_apply {γ K : ℝ≥0} {R : ℝ} {u : ℂ → ℝ}
    (hu : ContDiff ℝ 2 u) {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hH : HolderOnWith K γ (iteratedFDeriv ℝ 2 u) (closedBall 0 R))
    (hN : ∀ z ∈ closedBall (0 : ℂ) R, ‖iteratedFDeriv ℝ 2 u z‖ ≤ K) :
    (∀ x ∈ closedBall 0 R, |fderiv ℝ (fun z ↦ fderiv ℝ u z v) (e2C x) w| ≤ K) ∧
    HolderOnWith K γ (fun x ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z v) (e2C x) w) (closedBall 0 R) := by
  have hval (z : ℂ) : fderiv ℝ (fun t ↦ fderiv ℝ u t v) z w = iteratedFDeriv ℝ 2 u z ![w, v] := by
    rw [iteratedFDeriv_two_apply,
      fderiv_clm_apply ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z)
        (differentiableAt_const v)]
    simp
  have hmem {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closedBall 0 R) :
      e2C x ∈ closedBall (0 : ℂ) R := by
    simpa only [mem_closedBall, dist_zero_right, e2C.norm_map] using hx
  refine ⟨fun x hx ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  · rw [← Real.norm_eq_abs, hval]
    have hle := (iteratedFDeriv ℝ 2 u (e2C x)).le_opNorm ![w, v]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hv, hw, mul_one] at hle
    exact hle.trans (hN _ (hmem hx))
  · rw [dist_eq_norm, hval, hval]
    have hle := (iteratedFDeriv ℝ 2 u (e2C x) - iteratedFDeriv ℝ 2 u (e2C y)).le_opNorm ![w, v]
    simp only [sub_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hv, hw,
      mul_one] at hle
    have hdist := hH.dist_le (hmem hx) (hmem hy)
    rw [dist_eq_norm, e2C.isometry.dist_eq] at hdist
    exact hle.trans hdist

/-- Fixed-disc $C^{2,\gamma}$ Schauder estimates for the negated planar Newtonian potential of the
`(i, j)`-entry of `traceless2D (D ∘ e2C.symm)`. -/
theorem conformalPotential_schauder {γ Cs Hb Mb : ℝ≥0} {R : ℝ}
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} (i j : Fin 2)
    (hCs : ∀ {f : ℂ → ℝ} {H M : ℝ≥0}, Function.support f ⊆ closedBall 0 R → HolderWith H γ f →
      (∀ z, ‖f z‖ ≤ M) → let u := planarNewtonianKernel ⋆ f
      ContDiff ℝ 2 u ∧ Δ u = -f ∧
      HolderOnWith (Cs * (H + M)) γ (iteratedFDeriv ℝ 2 u) (closedBall 0 R) ∧
      (∀ z ∈ closedBall 0 R, ‖iteratedFDeriv ℝ 2 u z‖ ≤ Cs * (H + M)) ∧
      HolderOnWith (Cs * (H + M)) γ (fderiv ℝ u) (closedBall 0 R) ∧
      (∀ z ∈ closedBall 0 R, ‖fderiv ℝ u z‖ ≤ Cs * M) ∧
      (∀ z ∈ closedBall 0 R, ‖u z‖ ≤ Cs * M))
    (hs : Function.support (fun x ↦ traceless2D (D x)) ⊆ closedBall 0 R)
    (hHb : HolderWith Hb γ (fun x ↦ traceless2D (D x)))
    (hMb : ∀ x, ‖traceless2D (D x)‖ ≤ Mb) :
    let u := -(planarNewtonianKernel ⋆ fun z ↦ traceless2D (D (e2C.symm z)) i j)
    ContDiff ℝ 2 u ∧
    HolderOnWith (Cs * (Hb + Mb)) γ (iteratedFDeriv ℝ 2 u) (closedBall 0 R) ∧
    (∀ z ∈ closedBall 0 R, ‖iteratedFDeriv ℝ 2 u z‖ ≤ Cs * (Hb + Mb)) ∧
    HolderOnWith (Cs * (Hb + Mb)) γ (fderiv ℝ u) (closedBall 0 R) ∧
    (∀ z ∈ closedBall 0 R, ‖fderiv ℝ u z‖ ≤ Cs * Mb) := by
  intro u
  let f : ℂ → ℝ := fun z ↦ traceless2D (D (e2C.symm z)) i j
  have hfs : Function.support f ⊆ closedBall 0 R := fun z hz ↦ by
    have hne : traceless2D (D (e2C.symm z)) ≠ 0 := fun h0 ↦ hz (by simp [f, h0])
    simpa only [mem_closedBall, dist_zero_right, e2C.symm.norm_map] using hs hne
  have hfH : HolderWith Hb γ f :=
    (traceless_entry_holder_support
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hs) hHb i j).2
  obtain ⟨hcd, _, hH2, hN2, hH1, hN1, _⟩ := hCs hfs hfH fun z ↦
    (Matrix.norm_apply_le_frobenius_norm _ i j).trans (hMb _)
  have hfd : fderiv ℝ u = -(fderiv ℝ (planarNewtonianKernel ⋆ f)) := funext fun _ ↦ fderiv_fun_neg
  have hD2 : iteratedFDeriv ℝ 2 u = -(iteratedFDeriv ℝ 2 (planarNewtonianKernel ⋆ f)) :=
    funext fun _ ↦ iteratedFDeriv_neg_apply
  refine ⟨hcd.neg, ?_, fun z hz ↦ ?_, ?_, fun z hz ↦ ?_⟩
  · rw [hD2]; exact HolderOnWith.of_dist_le fun x hx y hy ↦ by
      simpa [dist_neg_neg] using hH2.dist_le hx hy
  · rw [hD2, Pi.neg_apply, norm_neg]; exact hN2 z hz
  · rw [hfd]; exact HolderOnWith.of_dist_le fun x hx y hy ↦ by
      simpa [dist_neg_neg] using hH1.dist_le hx hy
  · rw [hfd, Pi.neg_apply, norm_neg]; exact hN1 z hz

private lemma norm_euc2_le (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ≤ |v 0| + |v 1| := by
  have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
      v 1 • EuclideanSpace.single 1 (1 : ℝ) := by ext i; fin_cases i <;> simp
  have h0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    rw [show EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = PiLp.single 2 (0 : Fin 2) (1 : ℝ) from rfl,
      PiLp.norm_single, norm_one]
  have h1 : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by
    rw [show EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = PiLp.single 2 (1 : Fin 2) (1 : ℝ) from rfl,
      PiLp.norm_single, norm_one]
  calc ‖v‖ = ‖v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ)‖ :=
        congrArg norm hv
    _ ≤ ‖v 0 • EuclideanSpace.single 0 (1 : ℝ)‖ + ‖v 1 • EuclideanSpace.single 1 (1 : ℝ)‖ :=
        norm_add_le _ _
    _ = |v 0| + |v 1| := by simp only [norm_smul, Real.norm_eq_abs, h0, h1, mul_one]

private lemma holderOnWith_of_coords {γ K₀ K₁ : ℝ≥0} {s : Set (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h0 : HolderOnWith K₀ γ (fun x ↦ v x 0) s) (h1 : HolderOnWith K₁ γ (fun x ↦ v x 1) s) :
    HolderOnWith (K₀ + K₁) γ v s :=
  HolderOnWith.of_dist_le fun x hx y hy ↦ by
    rw [dist_eq_norm]
    have hle := add_le_add (h0.dist_le hx hy) (h1.dist_le hx hy)
    simp only [Real.dist_eq] at hle
    have hsub := norm_euc2_le (v x - v y)
    simp only [PiLp.sub_apply] at hsub
    exact hsub.trans (by push_cast; linarith)

private lemma opNorm_le_add_single_euc2
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ‖L‖ ≤ ‖L (EuclideanSpace.single 0 1)‖ + ‖L (EuclideanSpace.single 1 1)‖ :=
  ContinuousLinearMap.opNorm_le_bound L (by positivity) fun v ↦ by
    have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
        v 1 • EuclideanSpace.single 1 (1 : ℝ) := by ext i; fin_cases i <;> simp
    have hv0 : |v 0| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    have hv1 : |v 1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
    calc ‖L v‖ = ‖v 0 • L (EuclideanSpace.single 0 1) + v 1 • L (EuclideanSpace.single 1 1)‖ := by
          conv_lhs => rw [hv, map_add, map_smul, map_smul]
      _ ≤ |v 0| * ‖L (EuclideanSpace.single 0 1)‖ + |v 1| * ‖L (EuclideanSpace.single 1 1)‖ := by
          simpa [norm_smul] using
            norm_add_le (v 0 • L (EuclideanSpace.single 0 1)) (v 1 • L (EuclideanSpace.single 1 1))
      _ ≤ _ := by nlinarith [norm_nonneg (L (EuclideanSpace.single 0 1)),
          norm_nonneg (L (EuclideanSpace.single 1 1))]

private lemma holderOnWith_fderiv_comp_e2C_apply {γ K : ℝ≥0} {R : ℝ} (u : ℂ → ℝ)
    (hH : HolderOnWith K γ (fderiv ℝ u) (closedBall 0 R)) (v : ℂ) (hv : ‖v‖ = 1) :
    HolderOnWith K γ (fun x ↦ fderiv ℝ u (e2C x) v) (closedBall 0 R) :=
  HolderOnWith.of_dist_le fun x hx y hy ↦ by
    have hx' : e2C x ∈ closedBall (0 : ℂ) R := by
      simpa only [mem_closedBall, dist_zero_right, e2C.norm_map] using hx
    have hy' : e2C y ∈ closedBall (0 : ℂ) R := by
      simpa only [mem_closedBall, dist_zero_right, e2C.norm_map] using hy
    have hd := hH.dist_le hx' hy'; rw [dist_eq_norm, e2C.isometry.dist_eq] at hd
    calc dist (fderiv ℝ u (e2C x) v) (fderiv ℝ u (e2C y) v)
        = ‖(fderiv ℝ u (e2C x) - fderiv ℝ u (e2C y)) v‖ := by rw [dist_eq_norm]; rfl
      _ ≤ ‖fderiv ℝ u (e2C x) - fderiv ℝ u (e2C y)‖ := by
          simpa [hv] using (fderiv ℝ u (e2C x) - fderiv ℝ u (e2C y)).le_opNorm v
      _ ≤ (K : ℝ) * dist x y ^ (γ : ℝ) := hd

private lemma conformalSymGradScalar_bounds_of_potentials {γ Cs H M : ℝ≥0} {R : ℝ}
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hHD : HolderWith H γ D) (hMD : ∀ x, ‖D x‖ ≤ M)
    (hPcd : ContDiff ℝ 2 (conformalPotentialP D))
    (hPH : HolderOnWith (Cs * (H + M)) γ (iteratedFDeriv ℝ 2 (conformalPotentialP D))
      (closedBall 0 R))
    (hPN : ∀ z ∈ closedBall (0 : ℂ) R, ‖iteratedFDeriv ℝ 2 (conformalPotentialP D) z‖ ≤
      Cs * (H + M))
    (hQcd : ContDiff ℝ 2 (conformalPotentialQ D))
    (hQH : HolderOnWith (Cs * (H + M)) γ (iteratedFDeriv ℝ 2 (conformalPotentialQ D))
      (closedBall 0 R))
    (hQN : ∀ z ∈ closedBall (0 : ℂ) R, ‖iteratedFDeriv ℝ 2 (conformalPotentialQ D) z‖ ≤
      Cs * (H + M)) :
    (∀ x ∈ closedBall 0 R, |conformalSymGradScalar D x| ≤ (16 * Cs + 1) * (H + M)) ∧
    HolderOnWith ((16 * Cs + 1) * (H + M)) γ (conformalSymGradScalar D) (closedBall 0 R) := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have hD00 : |D x 0 0| ≤ M := by
      simpa only [Real.norm_eq_abs] using
        (Matrix.norm_apply_le_frobenius_norm (D x) 0 0).trans (hMD x)
    have hD11 : |D x 1 1| ≤ M := by
      simpa only [Real.norm_eq_abs] using
        (Matrix.norm_apply_le_frobenius_norm (D x) 1 1).trans (hMD x)
    have hP11 := (norm_and_holderOnWith_fderiv_fderiv_apply hPcd norm_one norm_one hPH hPN).1 x hx
    have hPII :=
      (norm_and_holderOnWith_fderiv_fderiv_apply hPcd Complex.norm_I Complex.norm_I hPH hPN).1 x hx
    have hQI1 :=
      (norm_and_holderOnWith_fderiv_fderiv_apply hQcd Complex.norm_I norm_one hQH hQN).1 x hx
    rw [conformalSymGradScalar_def]
    set tP11 : ℝ := fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialP D) z 1) (e2C x) 1
    set tPII : ℝ :=
      fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialP D) z Complex.I) (e2C x) Complex.I
    set tQI1 : ℝ := fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialQ D) z Complex.I) (e2C x) 1
    have h1 := abs_sub ((1 / 2 : ℝ) * (D x 0 0 + D x 1 1) - (tP11 - tPII)) (2 * tQI1)
    have h2 := abs_sub ((1 / 2 : ℝ) * (D x 0 0 + D x 1 1)) (tP11 - tPII)
    have h3 : |(1 / 2 : ℝ) * (D x 0 0 + D x 1 1)| ≤ M := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; linarith [abs_add_le (D x 0 0) (D x 1 1)]
    have h4 := abs_sub tP11 tPII
    have h5 : |2 * tQI1| ≤ 2 * (Cs * (H + M)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; push_cast at hQI1; linarith
    push_cast at hP11 hPII ⊢; nlinarith [Cs.coe_nonneg, H.coe_nonneg, M.coe_nonneg]
  · have hDentry (i j : Fin 2) : HolderOnWith H γ (fun x ↦ D x i j) (closedBall 0 R) :=
      HolderOnWith.of_dist_le fun x _ y _ ↦ by
        rw [dist_eq_norm]
        exact (Matrix.norm_apply_le_frobenius_norm (D x - D y) i j).trans
          (by rw [← dist_eq_norm]; exact hHD.dist_le x y)
    have h1 := holderOnWith_const_mul (1 / 2 : ℝ) ((hDentry 0 0).add (hDentry 1 1))
    have h2 := (norm_and_holderOnWith_fderiv_fderiv_apply hPcd norm_one norm_one hPH hPN).2.sub
      (norm_and_holderOnWith_fderiv_fderiv_apply hPcd Complex.norm_I Complex.norm_I hPH hPN).2
    have h3 := holderOnWith_const_mul 2
      (norm_and_holderOnWith_fderiv_fderiv_apply hQcd Complex.norm_I norm_one hQH hQN).2
    refine ((h1.sub h2).sub h3).mono_const ?_
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
    nlinarith [Cs.coe_nonneg, H.coe_nonneg, M.coe_nonneg]

/-- Uniform fixed-disc Schauder estimates for `conformalSymGradPsi` and `conformalSymGradScalar`
on `closedBall 0 R` when `0 < γ < 1` and `0 ≤ R`. -/
theorem exists_conformalSymGrad_bounds {γ : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ C : ℝ≥0, ∀ {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
      {H_tr M_tr H M : ℝ≥0},
      Function.support (fun x ↦ traceless2D (D x)) ⊆ closedBall 0 R →
      HolderWith H_tr γ (fun x ↦ traceless2D (D x)) →
      (∀ x, ‖traceless2D (D x)‖ ≤ M_tr) →
      HolderWith H γ D → (∀ x, ‖D x‖ ≤ M) →
      ContDiff ℝ 1 (conformalSymGradPsi D) ∧
      (∀ x ∈ closedBall 0 R, ‖conformalSymGradPsi D x‖ ≤ C * M_tr) ∧
      HolderOnWith (C * (H_tr + M_tr)) γ (conformalSymGradPsi D) (closedBall 0 R) ∧
      (∀ x ∈ closedBall 0 R, ‖fderiv ℝ (conformalSymGradPsi D) x‖ ≤ C * (H_tr + M_tr)) ∧
      HolderOnWith (C * (H_tr + M_tr)) γ (fderiv ℝ (conformalSymGradPsi D)) (closedBall 0 R) ∧
      (∀ x ∈ closedBall 0 R, |conformalSymGradScalar D x| ≤ C * (H + M)) ∧
      HolderOnWith (C * (H + M)) γ (conformalSymGradScalar D) (closedBall 0 R) := by
  obtain ⟨Cs, hCs⟩ :=
    exists_contDiff_holderOnWith_iteratedFDeriv_two_planarNewtonianKernel_convolution
      hγ hγ1 0 hR hR
  refine ⟨16 * Cs + 1, fun {D H_tr M_tr H M} hs hHtr hMtr hHD hMD ↦ ?_⟩
  have hP := conformalPotential_schauder 0 0 hCs hs hHtr hMtr
  have hQ := conformalPotential_schauder 0 1 hCs hs hHtr hMtr
  rw [← conformalPotentialP_eq_neg_conv] at hP; rw [← conformalPotentialQ_eq_neg_conv] at hQ
  have hH_tr_D : HolderWith H γ (fun x ↦ traceless2D (D x)) :=
    holderOnWith_univ.mp <| HolderOnWith.of_dist_le fun x _ y _ ↦ by
      rw [dist_eq_norm, ← traceless2D_sub]
      exact (norm_traceless2D_le _).trans (by rw [← dist_eq_norm]; exact hHD.dist_le x y)
  have hPD := conformalPotential_schauder 0 0 hCs hs hH_tr_D
    fun x ↦ (norm_traceless2D_le _).trans (hMD x)
  have hQD := conformalPotential_schauder 0 1 hCs hs hH_tr_D
    fun x ↦ (norm_traceless2D_le _).trans (hMD x)
  rw [← conformalPotentialP_eq_neg_conv] at hPD; rw [← conformalPotentialQ_eq_neg_conv] at hQD
  have hC1_psi : ContDiff ℝ 1 (conformalSymGradPsi D) :=
    contDiff_one_conformalSymGradPsi hP.1 hQ.1
  have hpart_psi (i : Fin 2) := partialDeriv_conformalSymGradPsi_coords hP.1 hQ.1 hC1_psi i
  have hnorm_e2C_single (i : Fin 2) : ‖e2C (EuclideanSpace.single i (1 : ℝ))‖ = 1 := by
    rw [e2C.norm_map, show EuclideanSpace.single i (1 : ℝ) = PiLp.single 2 i (1 : ℝ) from rfl,
      PiLp.norm_single, norm_one]
  have hsc := conformalSymGradScalar_bounds_of_potentials hHD hMD hPD.1 hPD.2.1 hPD.2.2.1
    hQD.1 hQD.2.1 hQD.2.2.1
  refine ⟨hC1_psi, fun x hx ↦ ?_, ?_, fun x hx ↦ ?_, ?_, hsc.1, hsc.2⟩
  · have hx' : e2C x ∈ closedBall (0 : ℂ) R := by
      simpa only [mem_closedBall, dist_zero_right, e2C.norm_map] using hx
    have hb (u : ℂ → ℝ) (hN : ‖fderiv ℝ u (e2C x)‖ ≤ Cs * M_tr) (v : ℂ) (hv : ‖v‖ = 1) :
        |fderiv ℝ u (e2C x) v| ≤ Cs * M_tr := by
      have h1 := (fderiv ℝ u (e2C x)).le_opNorm v
      rw [Real.norm_eq_abs, hv, mul_one] at h1; exact h1.trans hN
    have hP1 := hb _ (hP.2.2.2.2 _ hx') 1 norm_one
    have hPI := hb _ (hP.2.2.2.2 _ hx') Complex.I Complex.norm_I
    have hQ1 := hb _ (hQ.2.2.2.2 _ hx') 1 norm_one
    have hQI := hb _ (hQ.2.2.2.2 _ hx') Complex.I Complex.norm_I
    have h0 : |conformalSymGradPsi D x 0| ≤ 4 * (Cs * M_tr) := by
      rw [conformalSymGradPsi_apply_zero, abs_mul, abs_of_nonneg (by positivity)]
      linarith [abs_add_le (fderiv ℝ (conformalPotentialP D) (e2C x) 1)
        (fderiv ℝ (conformalPotentialQ D) (e2C x) Complex.I)]
    have h1 : |conformalSymGradPsi D x 1| ≤ 4 * (Cs * M_tr) := by
      rw [conformalSymGradPsi_apply_one, abs_mul, abs_of_nonneg (by positivity)]
      linarith [abs_sub (fderiv ℝ (conformalPotentialQ D) (e2C x) 1)
        (fderiv ℝ (conformalPotentialP D) (e2C x) Complex.I)]
    push_cast; nlinarith [norm_euc2_le (conformalSymGradPsi D x), Cs.coe_nonneg, M_tr.coe_nonneg]
  · have h0 := holderOnWith_const_mul 2 ((holderOnWith_fderiv_comp_e2C_apply _ hP.2.2.2.1 1
        norm_one).add (holderOnWith_fderiv_comp_e2C_apply _ hQ.2.2.2.1 Complex.I Complex.norm_I))
    have h1 := holderOnWith_const_mul 2 ((holderOnWith_fderiv_comp_e2C_apply _ hQ.2.2.2.1 1
        norm_one).sub (holderOnWith_fderiv_comp_e2C_apply _ hP.2.2.2.1 Complex.I Complex.norm_I))
    refine (holderOnWith_of_coords h0 h1).mono_const ?_
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
    nlinarith [Cs.coe_nonneg, H_tr.coe_nonneg, M_tr.coe_nonneg]
  · have hcoord (i : Fin 2) : ‖partialDeriv i (conformalSymGradPsi D) x‖ ≤
        8 * (Cs : ℝ) * (H_tr + M_tr) := by
      have hni := hnorm_e2C_single i
      have hP1 := (norm_and_holderOnWith_fderiv_fderiv_apply hP.1 norm_one hni
        hP.2.1 hP.2.2.1).1 x hx
      have hPI := (norm_and_holderOnWith_fderiv_fderiv_apply hP.1 Complex.norm_I hni
        hP.2.1 hP.2.2.1).1 x hx
      have hQ1 := (norm_and_holderOnWith_fderiv_fderiv_apply hQ.1 norm_one hni
        hQ.2.1 hQ.2.2.1).1 x hx
      have hQI := (norm_and_holderOnWith_fderiv_fderiv_apply hQ.1 Complex.norm_I hni
        hQ.2.1 hQ.2.2.1).1 x hx
      have h0 : |partialDeriv i (conformalSymGradPsi D) x 0| ≤ 4 * (Cs : ℝ) * (H_tr + M_tr) := by
        rw [congrFun (hpart_psi i).1 x, abs_mul, abs_of_nonneg (by positivity)]
        push_cast at hP1 hQI
        linarith [abs_add_le
          (fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialP D) z 1) (e2C x)
            (e2C (EuclideanSpace.single i 1)))
          (fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialQ D) z Complex.I) (e2C x)
            (e2C (EuclideanSpace.single i 1)))]
      have h1 : |partialDeriv i (conformalSymGradPsi D) x 1| ≤ 4 * (Cs : ℝ) * (H_tr + M_tr) := by
        rw [congrFun (hpart_psi i).2 x, abs_mul, abs_of_nonneg (by positivity)]
        push_cast at hQ1 hPI
        linarith [abs_sub
          (fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialQ D) z 1) (e2C x)
            (e2C (EuclideanSpace.single i 1)))
          (fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialP D) z Complex.I) (e2C x)
            (e2C (EuclideanSpace.single i 1)))]
      linarith [norm_euc2_le (partialDeriv i (conformalSymGradPsi D) x)]
    have hL := opNorm_le_add_single_euc2 (fderiv ℝ (conformalSymGradPsi D) x)
    change ‖fderiv ℝ (conformalSymGradPsi D) x‖ ≤
      ‖partialDeriv 0 (conformalSymGradPsi D) x‖ + ‖partialDeriv 1 (conformalSymGradPsi D) x‖ at hL
    push_cast; linarith [hcoord 0, hcoord 1, H_tr.coe_nonneg, M_tr.coe_nonneg]
  · have hcoord (i : Fin 2) :
        HolderOnWith (8 * (Cs * (H_tr + M_tr))) γ (partialDeriv i (conformalSymGradPsi D))
          (closedBall 0 R) := by
      have hni := hnorm_e2C_single i
      have h0 : HolderOnWith (‖(2 : ℝ)‖₊ * (Cs * (H_tr + M_tr) + Cs * (H_tr + M_tr))) γ
          (fun x ↦ partialDeriv i (conformalSymGradPsi D) x 0) (closedBall 0 R) := by
        rw [(hpart_psi i).1]
        exact holderOnWith_const_mul 2
          ((norm_and_holderOnWith_fderiv_fderiv_apply hP.1 norm_one hni hP.2.1 hP.2.2.1).2.add
            (norm_and_holderOnWith_fderiv_fderiv_apply hQ.1 Complex.norm_I hni hQ.2.1 hQ.2.2.1).2)
      have h1 : HolderOnWith (‖(2 : ℝ)‖₊ * (Cs * (H_tr + M_tr) + Cs * (H_tr + M_tr))) γ
          (fun x ↦ partialDeriv i (conformalSymGradPsi D) x 1) (closedBall 0 R) := by
        rw [(hpart_psi i).2]
        exact holderOnWith_const_mul 2
          ((norm_and_holderOnWith_fderiv_fderiv_apply hQ.1 norm_one hni hQ.2.1 hQ.2.2.1).2.sub
            (norm_and_holderOnWith_fderiv_fderiv_apply hP.1 Complex.norm_I hni hP.2.1 hP.2.2.1).2)
      refine (holderOnWith_of_coords h0 h1).mono_const ?_
      rw [← NNReal.coe_le_coe]; push_cast; norm_num; linarith
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [dist_eq_norm]
    have hL := opNorm_le_add_single_euc2
      (fderiv ℝ (conformalSymGradPsi D) x - fderiv ℝ (conformalSymGradPsi D) y)
    have h0 := (hcoord 0).dist_le hx hy; have h1 := (hcoord 1).dist_le hx hy
    rw [dist_eq_norm] at h0 h1
    have hd : 0 ≤ dist x y ^ (γ : ℝ) := Real.rpow_nonneg dist_nonneg _
    simp only [sub_apply] at hL
    change ‖fderiv ℝ (conformalSymGradPsi D) x - fderiv ℝ (conformalSymGradPsi D) y‖ ≤
      ‖partialDeriv 0 (conformalSymGradPsi D) x - partialDeriv 0 (conformalSymGradPsi D) y‖ +
      ‖partialDeriv 1 (conformalSymGradPsi D) x - partialDeriv 1 (conformalSymGradPsi D) y‖ at hL
    push_cast at h0 h1 ⊢; nlinarith [Cs.coe_nonneg, H_tr.coe_nonneg, M_tr.coe_nonneg]

end ConformalSymGrad

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: `traceless2D` preserves a nonzero traceless diagonal matrix. -/
theorem traceless2D_diag_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
    traceless2D A = A ∧ A ≠ 0 := by
  intro A
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num, fun h0 ↦ ?_⟩
  have h := congrFun (congrFun h0 0) 0; simp [A] at h

/-- Positive witness: on the constant identity field, `1 = 1 • 1 + symmGrad 0`. -/
theorem conformalSymGrad_const_one_witness (x : EuclideanSpace ℝ (Fin 2)) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      conformalSymGradScalar (fun _ ↦ 1) x • 1 + symmGrad (conformalSymGradPsi (fun _ ↦ 1)) x := by
  have hs : HasCompactSupport (fun _ : EuclideanSpace ℝ (Fin 2) ↦ traceless2D 1) := by
    simp only [traceless2D_one]; exact HasCompactSupport.zero
  have hH : HolderWith 0 (1 / 2 : ℝ≥0) (fun _ : EuclideanSpace ℝ (Fin 2) ↦ traceless2D 1) := by
    simp
  exact eq_conformalSymGradScalar_smul_add_symmGrad (by norm_num) (by norm_num) hs hH
    Matrix.isSymm_one

/-- Negative witness (sharpness of symmetry): a nonzero skew-symmetric matrix cannot equal
`a • 1 + symmGrad Ψ x`. -/
theorem not_eq_conformalSymGrad_of_skew :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    ∀ (a : ℝ) (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)), J ≠ a • 1 + symmGrad Ψ x := by
  intro J a Ψ x hEq
  have hsym : (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + symmGrad Ψ x).IsSymm :=
    (Matrix.isSymm_one.smul a).add (isSymm_symmGrad Ψ x)
  rw [← hEq] at hsym
  have h01 := congrFun (congrFun hsym 0) 1
  simp [J] at h01; norm_num at h01

end Witnesses

end TauCeti.PDE
