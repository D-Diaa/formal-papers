module

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Incompressible Kinematics, Jacobi Determinant Variation, and Nanson Surface Calculus

Finite-strain incompressible continuum kinematics on real matrix spaces: volume-preserving
deformation gradients, Jacobi's first variation of the determinant and inverse matrix along
entrywise-differentiable paths, pullback differential operators (pullback matrix gradient,
pullback divergence, pullback vector gradient) with first and second kinematic incompressibility
identities, neo-Hookean stored energy with first Piola–Kirchhoff stress and frame indifference,
and 3D cross-product / Nanson cofactor surface-normal calculus.

## Main declarations

- `Elasticity.IsVolumePreserving`, `Elasticity.isVolumePreserving_def`,
  `Elasticity.isVolumePreserving_iff`, `Elasticity.isVolumePreserving_one`,
  `Elasticity.IsVolumePreserving.mul`, `Elasticity.IsVolumePreserving.inv`,
  `Elasticity.IsVolumePreserving.transpose`, `Elasticity.IsVolumePreserving.isUnit_det`,
  `Elasticity.IsVolumePreserving.inv_eq_adjugate`,
  `Elasticity.IsVolumePreserving.adjugate_eq_inv`.
- `Elasticity.hasDerivAt_det_fin3`, `Elasticity.hasDerivAt_det_add_smul_fin3`,
  `Elasticity.hasDerivAt_det_one_add_smul_fin3`, `Elasticity.hasDerivAt_det_of_isUnit_fin3`,
  `Elasticity.hasDerivAt_adjugate_fin3`, `Elasticity.hasDerivAt_inv_fin3`.
- `Elasticity.pullbackMat`, `Elasticity.pullbackDiv`, `Elasticity.pullbackGrad`,
  `Elasticity.pullbackMat_one`, `Elasticity.pullbackDiv_one`, `Elasticity.pullbackGrad_one`,
  `Elasticity.pullbackDiv_eq_trace_mul_adjugate`, `Elasticity.pullbackDiv_eq_trace_adjugate_mul`,
  `Elasticity.pullbackGrad_eq_adjugate_transpose_mulVec`,
  `Elasticity.pullbackDiv_eq_zero_of_isVolumePreserving`,
  `Elasticity.hasDerivAt_pullbackDiv_fin3`,
  `Elasticity.pullbackDiv_accel_eq_trace_sq_of_isVolumePreserving`.
- `Elasticity.neoHookeanEnergy`, `Elasticity.neoHookeanEnergy_def`,
  `Elasticity.neoHookeanEnergy_eq_half_trace_rightCauchyGreen`,
  `Elasticity.neoHookeanEnergy_nonneg`, `Elasticity.neoHookeanEnergy_eq_zero_iff`,
  `Elasticity.neoHookeanEnergy_add_smul`, `Elasticity.hasDerivAt_neoHookeanEnergy`,
  `Elasticity.neoHookeanEnergy_orthogonal_invariant`.
- `Elasticity.hasDerivAt_dotProduct`, `Elasticity.hasDerivAt_crossProduct`,
  `Elasticity.crossProduct_mulVec_eq_adjugate_transpose_mulVec`,
  `Elasticity.dotProduct_adjugate_transpose_mulVec`,
  `Elasticity.dotProduct_adjugate_transpose_mulVec_eq_zero_of_orthog`,
  `Elasticity.surfaceNormalMap`, `Elasticity.surfaceNormalMap_def`,
  `Elasticity.surfaceNormalMap_one`, `Elasticity.surfaceNormalMap_dot_mulVec_eq_zero_of_orthog`,
  `Elasticity.hasDerivAt_surfaceNormalMap_add_smul`.
- Non-vacuity and sharpness witnesses: `Elasticity.exists_isVolumePreserving_fin3`,
  `Elasticity.exists_not_isVolumePreserving_fin3`,
  `Elasticity.shearDeformation_isVolumePreserving`,
  `Elasticity.shearDeformation_pullbackDiv_eq_zero`,
  `Elasticity.shearDeformation_pullbackDiv_accel_eq_trace_sq`,
  `Elasticity.exists_mulVec_not_orthog_of_orthog`.
-/

public section

namespace Elasticity

open Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Volume-Preserving Deformations -/

section VolumePreserving

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A deformation gradient `F : Matrix ι ι ℝ` is volume-preserving if `F.det = 1`. -/
def IsVolumePreserving (F : Matrix ι ι ℝ) : Prop := F.det = 1

theorem isVolumePreserving_def (F : Matrix ι ι ℝ) :
    IsVolumePreserving F = (F.det = 1) := by rfl

@[simp, grind =]
theorem isVolumePreserving_iff {F : Matrix ι ι ℝ} :
    IsVolumePreserving F ↔ F.det = 1 := by rfl

/-- The identity deformation gradient is volume-preserving. -/
theorem isVolumePreserving_one : IsVolumePreserving (1 : Matrix ι ι ℝ) := by
  simp [isVolumePreserving_iff]

/-- Composition of volume-preserving deformation gradients is volume-preserving. -/
theorem IsVolumePreserving.mul {F G : Matrix ι ι ℝ}
    (hF : IsVolumePreserving F) (hG : IsVolumePreserving G) :
    IsVolumePreserving (F * G) := by
  rw [isVolumePreserving_iff, det_mul, hF, hG, mul_one]

/-- A volume-preserving deformation gradient has unit determinant. -/
theorem IsVolumePreserving.isUnit_det {F : Matrix ι ι ℝ} (hF : IsVolumePreserving F) :
    IsUnit F.det := by
  rw [isVolumePreserving_iff.mp hF]
  exact isUnit_one

/-- A volume-preserving deformation gradient has nonzero determinant. -/
theorem IsVolumePreserving.det_ne_zero {F : Matrix ι ι ℝ} (hF : IsVolumePreserving F) :
    F.det ≠ 0 :=
  hF.isUnit_det.ne_zero

/-- The inverse of a volume-preserving deformation gradient is volume-preserving. -/
theorem IsVolumePreserving.inv {F : Matrix ι ι ℝ} (hF : IsVolumePreserving F) :
    IsVolumePreserving F⁻¹ := by
  rw [isVolumePreserving_iff, det_nonsing_inv, hF, Ring.inverse_one]

/-- The transpose of a volume-preserving deformation gradient is volume-preserving. -/
theorem IsVolumePreserving.transpose {F : Matrix ι ι ℝ} (hF : IsVolumePreserving F) :
    IsVolumePreserving Fᵀ := by
  rw [isVolumePreserving_iff, det_transpose, hF]

/-- For a volume-preserving matrix `F`, `F⁻¹ = F.adjugate`. -/
theorem IsVolumePreserving.inv_eq_adjugate {F : Matrix ι ι ℝ} (hF : IsVolumePreserving F) :
    F⁻¹ = F.adjugate := by
  rw [inv_def, isVolumePreserving_iff.mp hF, Ring.inverse_one, one_smul]

/-- For a volume-preserving matrix `F`, `F.adjugate = F⁻¹`. -/
theorem IsVolumePreserving.adjugate_eq_inv {F : Matrix ι ι ℝ} (hF : IsVolumePreserving F) :
    F.adjugate = F⁻¹ :=
  hF.inv_eq_adjugate.symm

/-- For a volume-preserving matrix `F`, `F * F⁻¹ = 1`. -/
theorem IsVolumePreserving.mul_inv {F : Matrix ι ι ℝ} (hF : IsVolumePreserving F) :
    F * F⁻¹ = 1 :=
  mul_nonsing_inv F hF.isUnit_det

/-- For a volume-preserving matrix `F`, `F⁻¹ * F = 1`. -/
theorem IsVolumePreserving.inv_mul {F : Matrix ι ι ℝ} (hF : IsVolumePreserving F) :
    F⁻¹ * F = 1 :=
  nonsing_inv_mul F hF.isUnit_det

end VolumePreserving

/-! ### Jacobi Determinant, Adjugate, and Inverse Derivatives in 3D -/

section JacobiDerivFin3

private lemma hasDerivAt_mul3 {f g h : ℝ → ℝ} {f' g' h' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ f s * g s * h s)
      ((f' * g t + f t * g') * h t + f t * g t * h') t :=
  (hf.mul hg).mul hh

private lemma hasDerivAt_minor2 {a b c d : ℝ → ℝ} {a' b' c' d' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) :
    HasDerivAt (fun s ↦ a s * d s - b s * c s)
      (a' * d t + a t * d' - (b' * c t + b t * c')) t :=
  (ha.mul hd).sub (hb.mul hc)

private lemma hasDerivAt_minor2_neg {a b c d : ℝ → ℝ} {a' b' c' d' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) :
    HasDerivAt (fun s ↦ -(a s * d s) + b s * c s)
      (-(a' * d t + a t * d' - (b' * c t + b t * c'))) t := by
  have h := (ha.mul hd).neg.add (hb.mul hc)
  exact h.congr_deriv (by ring)

/-- Entrywise Jacobi derivative formula for the determinant of a `3 × 3` real matrix curve:
if each entry `s ↦ F s i j` has derivative `F' t i j` at `t`, then `s ↦ (F s).det` has
derivative `(Matrix.adjugate (F t) * F' t).trace` at `t`. -/
theorem hasDerivAt_det_fin3 {F F' : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hF : ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' t i j) t) :
    HasDerivAt (fun s ↦ (F s).det) ((Matrix.adjugate (F t) * F' t).trace) t := by
  have h1 := hasDerivAt_mul3 (hF 0 0) (hF 1 1) (hF 2 2)
  have h2 := hasDerivAt_mul3 (hF 0 1) (hF 1 2) (hF 2 0)
  have h3 := hasDerivAt_mul3 (hF 0 2) (hF 1 0) (hF 2 1)
  have h4 := hasDerivAt_mul3 (hF 0 0) (hF 1 2) (hF 2 1)
  have h5 := hasDerivAt_mul3 (hF 0 1) (hF 1 0) (hF 2 2)
  have h6 := hasDerivAt_mul3 (hF 0 2) (hF 1 1) (hF 2 0)
  have hcomb := ((((h1.add h2).add h3).sub h4).sub h5).sub h6
  have hfun :
      (fun s ↦ (F s).det) =
        fun s ↦
          F s 0 0 * F s 1 1 * F s 2 2 + F s 0 1 * F s 1 2 * F s 2 0 +
            F s 0 2 * F s 1 0 * F s 2 1 - F s 0 0 * F s 1 2 * F s 2 1 -
            F s 0 1 * F s 1 0 * F s 2 2 - F s 0 2 * F s 1 1 * F s 2 0 := by
    funext s
    rw [det_fin_three]
    ring
  rw [hfun]
  refine hcomb.congr_deriv ?_
  simp only [trace, diag_apply, Matrix.mul_apply, adjugate_fin_three, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- First variation of the `3 × 3` determinant along a line `s ↦ A + s • B` at `s = 0`. -/
theorem hasDerivAt_det_add_smul_fin3 (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ ↦ (A + s • B).det) ((Matrix.adjugate A * B).trace) 0 := by
  have hF : ∀ i j, HasDerivAt (fun s : ℝ ↦ (A + s • B) i j) (B i j) 0 := fun i j ↦ by
    have h := ((hasDerivAt_id' (0 : ℝ)).mul_const (B i j)).const_add (A i j)
    simpa only [one_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using h
  have hdet := hasDerivAt_det_fin3 (F := fun s : ℝ ↦ A + s • B) (F' := fun _ ↦ B) (t := 0) hF
  simpa only [zero_smul, add_zero] using hdet

/-- First variation of the `3 × 3` determinant at the identity along `s ↦ 1 + s • B` is
`B.trace`. -/
theorem hasDerivAt_det_one_add_smul_fin3 (B : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 + s • B).det) B.trace 0 := by
  simpa only [adjugate_one, Matrix.one_mul] using hasDerivAt_det_add_smul_fin3 1 B

/-- At an invertible `3 × 3` matrix `F t`, Jacobi's formula can be written using `F⁻¹ * F'` or
`F' * F⁻¹`. -/
theorem hasDerivAt_det_of_isUnit_fin3 {F F' : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hF : ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' t i j) t) (hU : IsUnit (F t).det) :
    HasDerivAt (fun s ↦ (F s).det) ((F t).det * ((F t)⁻¹ * F' t).trace) t ∧
      HasDerivAt (fun s ↦ (F s).det) ((F t).det * (F' t * (F t)⁻¹).trace) t := by
  have hdet := hasDerivAt_det_fin3 hF
  have hadj : (F t).adjugate = (F t).det • (F t)⁻¹ :=
    adjugate_eq_det_smul_of_mul_eq_one (mul_nonsing_inv (F t) hU)
  have heq₁ : (Matrix.adjugate (F t) * F' t).trace = (F t).det * ((F t)⁻¹ * F' t).trace := by
    rw [hadj, Matrix.smul_mul, trace_smul, smul_eq_mul]
  have heq₂ : (Matrix.adjugate (F t) * F' t).trace = (F t).det * (F' t * (F t)⁻¹).trace := by
    rw [heq₁, trace_mul_comm]
  exact ⟨heq₁ ▸ hdet, heq₂ ▸ hdet⟩

/-- Entrywise derivative of the adjugate of a `3 × 3` real matrix curve. -/
theorem hasDerivAt_adjugate_fin3 {F F' : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hF : ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' t i j) t) :
    ∀ i j, HasDerivAt (fun s ↦ (F s).adjugate i j)
      (match i, j with
      | 0, 0 => F' t 1 1 * F t 2 2 + F t 1 1 * F' t 2 2 -
          (F' t 1 2 * F t 2 1 + F t 1 2 * F' t 2 1)
      | 0, 1 => -(F' t 0 1 * F t 2 2 + F t 0 1 * F' t 2 2 -
          (F' t 0 2 * F t 2 1 + F t 0 2 * F' t 2 1))
      | 0, 2 => F' t 0 1 * F t 1 2 + F t 0 1 * F' t 1 2 -
          (F' t 0 2 * F t 1 1 + F t 0 2 * F' t 1 1)
      | 1, 0 => -(F' t 1 0 * F t 2 2 + F t 1 0 * F' t 2 2 -
          (F' t 1 2 * F t 2 0 + F t 1 2 * F' t 2 0))
      | 1, 1 => F' t 0 0 * F t 2 2 + F t 0 0 * F' t 2 2 -
          (F' t 0 2 * F t 2 0 + F t 0 2 * F' t 2 0)
      | 1, 2 => -(F' t 0 0 * F t 1 2 + F t 0 0 * F' t 1 2 -
          (F' t 0 2 * F t 1 0 + F t 0 2 * F' t 1 0))
      | 2, 0 => F' t 1 0 * F t 2 1 + F t 1 0 * F' t 2 1 -
          (F' t 1 1 * F t 2 0 + F t 1 1 * F' t 2 0)
      | 2, 1 => -(F' t 0 0 * F t 2 1 + F t 0 0 * F' t 2 1 -
          (F' t 0 1 * F t 2 0 + F t 0 1 * F' t 2 0))
      | 2, 2 => F' t 0 0 * F t 1 1 + F t 0 0 * F' t 1 1 -
          (F' t 0 1 * F t 1 0 + F t 0 1 * F' t 1 0)) t := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [adjugate_fin_three, Matrix.of_apply]
  · exact hasDerivAt_minor2 (hF 1 1) (hF 1 2) (hF 2 1) (hF 2 2)
  · exact hasDerivAt_minor2_neg (hF 0 1) (hF 0 2) (hF 2 1) (hF 2 2)
  · exact hasDerivAt_minor2 (hF 0 1) (hF 0 2) (hF 1 1) (hF 1 2)
  · exact hasDerivAt_minor2_neg (hF 1 0) (hF 1 2) (hF 2 0) (hF 2 2)
  · exact hasDerivAt_minor2 (hF 0 0) (hF 0 2) (hF 2 0) (hF 2 2)
  · exact hasDerivAt_minor2_neg (hF 0 0) (hF 0 2) (hF 1 0) (hF 1 2)
  · exact hasDerivAt_minor2 (hF 1 0) (hF 1 1) (hF 2 0) (hF 2 1)
  · exact hasDerivAt_minor2_neg (hF 0 0) (hF 0 1) (hF 2 0) (hF 2 1)
  · exact hasDerivAt_minor2 (hF 0 0) (hF 0 1) (hF 1 0) (hF 1 1)

private lemma hasDerivAt_matrix_mul {ι κ μ : Type*} [Fintype κ]
    {A A' : ℝ → Matrix ι κ ℝ} {B B' : ℝ → Matrix κ μ ℝ} {t : ℝ}
    (hA : ∀ i k, HasDerivAt (fun s ↦ A s i k) (A' t i k) t)
    (hB : ∀ k j, HasDerivAt (fun s ↦ B s k j) (B' t k j) t) (i : ι) (j : μ) :
    HasDerivAt (fun s ↦ (A s * B s) i j) ((A' t * B t + A t * B' t) i j) t := by
  have hsum :
      HasDerivAt (fun s ↦ ∑ k : κ, A s i k * B s k j)
        (∑ k : κ, (A' t i k * B t k j + A t i k * B' t k j)) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hA i k).mul (hB k j)
  have hfun : (fun s ↦ (A s * B s) i j) = fun s ↦ ∑ k : κ, A s i k * B s k j := by
    funext s; simp only [Matrix.mul_apply]
  rw [hfun]
  refine hsum.congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

/-- Entrywise derivative of the matrix inverse `s ↦ (F s)⁻¹` at a point `t` where `F t` has
invertible determinant:
`(F⁻¹)'(t) = -(F t)⁻¹ * F' t * (F t)⁻¹`. -/
theorem hasDerivAt_inv_fin3 {F F' : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hF : ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' t i j) t) (hU : IsUnit (F t).det) :
    ∀ i j, HasDerivAt (fun s ↦ (F s)⁻¹ i j) ((-(F t)⁻¹ * F' t * (F t)⁻¹) i j) t := by
  have hdet := hasDerivAt_det_fin3 hF
  have hdet_ne : (F t).det ≠ 0 := hU.ne_zero
  have hdet_inv : HasDerivAt (fun s ↦ ((F s).det)⁻¹)
      (-((Matrix.adjugate (F t) * F' t).trace) / (F t).det ^ 2) t :=
    hdet.inv hdet_ne
  have hadj_deriv := hasDerivAt_adjugate_fin3 hF
  -- First establish entrywise differentiability of `s ↦ (F s)⁻¹` via `F⁻¹ = (det F)⁻¹ • adj F`.
  have hinv_exists : ∀ i j, ∃ d : ℝ, HasDerivAt (fun s ↦ (F s)⁻¹ i j) d t := by
    intro i j
    refine ⟨_, (hdet_inv.mul (hadj_deriv i j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)⟩
    simp only [Pi.mul_apply, inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  choose G hG using hinv_exists
  -- Differentiate `F s * (F s)⁻¹ = 1` near `t` to identify `G = -(F t)⁻¹ * F' t * (F t)⁻¹`.
  have hev_det : ∀ᶠ s in nhds t, (F s).det ≠ 0 :=
    hdet.continuousAt.eventually (isOpen_ne.mem_nhds hdet_ne)
  have hprod_eq : ∀ i j,
      (fun s ↦ (F s * (F s)⁻¹) i j) =ᶠ[nhds t] (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
    intro i j
    filter_upwards [hev_det] with s hs
    rw [mul_nonsing_inv (F s) (isUnit_iff_ne_zero.mpr hs)]
  have hprod_zero : F' t * (F t)⁻¹ + F t * Matrix.of G = 0 := by
    ext i j
    have h1 := hasDerivAt_matrix_mul (A := F) (A' := F')
      (B := fun s ↦ (F s)⁻¹) (B' := fun _ ↦ Matrix.of G) hF
      (fun k l ↦ by simpa only [Matrix.of_apply] using hG k l) i j
    have h2 : HasDerivAt (fun s ↦ (F s * (F s)⁻¹) i j) 0 t :=
      (hasDerivAt_const t ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).congr_of_eventuallyEq (hprod_eq i j)
    exact h1.unique h2
  have hG_eq : Matrix.of G = -(F t)⁻¹ * F' t * (F t)⁻¹ := by
    have h1 : F t * Matrix.of G = -(F' t * (F t)⁻¹) := eq_neg_of_add_eq_zero_right hprod_zero
    calc Matrix.of G
        = ((F t)⁻¹ * F t) * Matrix.of G := by rw [nonsing_inv_mul (F t) hU, Matrix.one_mul]
      _ = (F t)⁻¹ * (F t * Matrix.of G) := by rw [Matrix.mul_assoc]
      _ = (F t)⁻¹ * (-(F' t * (F t)⁻¹)) := by rw [h1]
      _ = -(F t)⁻¹ * F' t * (F t)⁻¹ := by
          rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]
  intro i j
  have hij : G i j = (-(F t)⁻¹ * F' t * (F t)⁻¹) i j := by
    simpa only [Matrix.of_apply] using congrFun (congrFun hG_eq i) j
  exact hij ▸ hG i j

end JacobiDerivFin3

/-! ### Pullback Differential Operators and Kinematic Incompressibility Identities -/

section PullbackCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The pullback matrix gradient `M * F⁻¹`, representing `D_η v = Dv · (Dη)⁻¹`. -/
noncomputable def pullbackMat (F M : Matrix ι ι ℝ) : Matrix ι ι ℝ := M * F⁻¹

theorem pullbackMat_def (F M : Matrix ι ι ℝ) : pullbackMat F M = M * F⁻¹ := by rfl

@[simp, grind =]
theorem pullbackMat_one (M : Matrix ι ι ℝ) : pullbackMat 1 M = M := by
  simp [pullbackMat_def]

@[simp, grind =]
theorem pullbackMat_zero (F : Matrix ι ι ℝ) : pullbackMat F 0 = 0 := by
  simp [pullbackMat_def]

theorem pullbackMat_add (F M₁ M₂ : Matrix ι ι ℝ) :
    pullbackMat F (M₁ + M₂) = pullbackMat F M₁ + pullbackMat F M₂ := by
  rw [pullbackMat_def, pullbackMat_def, pullbackMat_def, add_mul]

theorem pullbackMat_smul (F M : Matrix ι ι ℝ) (c : ℝ) :
    pullbackMat F (c • M) = c • pullbackMat F M := by
  rw [pullbackMat_def, pullbackMat_def, Matrix.smul_mul]

/-- When `IsVolumePreserving F`, `pullbackMat F M = M * F.adjugate`. -/
theorem pullbackMat_eq_mul_adjugate {F : Matrix ι ι ℝ} (hF : IsVolumePreserving F)
    (M : Matrix ι ι ℝ) : pullbackMat F M = M * F.adjugate := by
  rw [pullbackMat_def, hF.inv_eq_adjugate]

/-- The pullback divergence `tr(M * F⁻¹)`, representing `div_η v = tr(Dv · (Dη)⁻¹)`. -/
noncomputable def pullbackDiv (F M : Matrix ι ι ℝ) : ℝ := (pullbackMat F M).trace

theorem pullbackDiv_def (F M : Matrix ι ι ℝ) : pullbackDiv F M = (pullbackMat F M).trace := by rfl

@[simp, grind =]
theorem pullbackDiv_one (M : Matrix ι ι ℝ) : pullbackDiv 1 M = M.trace := by
  simp [pullbackDiv_def]

@[simp, grind =]
theorem pullbackDiv_zero (F : Matrix ι ι ℝ) : pullbackDiv F 0 = 0 := by
  simp [pullbackDiv_def]

theorem pullbackDiv_add (F M₁ M₂ : Matrix ι ι ℝ) :
    pullbackDiv F (M₁ + M₂) = pullbackDiv F M₁ + pullbackDiv F M₂ := by
  rw [pullbackDiv_def, pullbackMat_add, trace_add, pullbackDiv_def, pullbackDiv_def]

theorem pullbackDiv_smul (F M : Matrix ι ι ℝ) (c : ℝ) :
    pullbackDiv F (c • M) = c * pullbackDiv F M := by
  rw [pullbackDiv_def, pullbackMat_smul, trace_smul, smul_eq_mul, pullbackDiv_def]

/-- When `IsVolumePreserving F`, `pullbackDiv F M = (M * F.adjugate).trace`. -/
theorem pullbackDiv_eq_trace_mul_adjugate {F : Matrix ι ι ℝ} (hF : IsVolumePreserving F)
    (M : Matrix ι ι ℝ) : pullbackDiv F M = (M * F.adjugate).trace := by
  rw [pullbackDiv_def, pullbackMat_eq_mul_adjugate hF]

/-- When `IsVolumePreserving F`, `pullbackDiv F M = (F.adjugate * M).trace`. -/
theorem pullbackDiv_eq_trace_adjugate_mul {F : Matrix ι ι ℝ} (hF : IsVolumePreserving F)
    (M : Matrix ι ι ℝ) : pullbackDiv F M = (F.adjugate * M).trace := by
  rw [pullbackDiv_eq_trace_mul_adjugate hF, trace_mul_comm]

/-- The pullback vector gradient `(F⁻¹)ᵀ *ᵥ g`, representing `∇_η q = (Dη)^{-T} ∇q`. -/
noncomputable def pullbackGrad (F : Matrix ι ι ℝ) (g : ι → ℝ) : ι → ℝ := F⁻¹ᵀ.mulVec g

theorem pullbackGrad_def (F : Matrix ι ι ℝ) (g : ι → ℝ) :
    pullbackGrad F g = F⁻¹ᵀ.mulVec g := by rfl

@[simp, grind =]
theorem pullbackGrad_one (g : ι → ℝ) : pullbackGrad 1 g = g := by
  simp [pullbackGrad_def]

@[simp, grind =]
theorem pullbackGrad_zero (F : Matrix ι ι ℝ) : pullbackGrad F 0 = 0 := by
  simp [pullbackGrad_def]

theorem pullbackGrad_add (F : Matrix ι ι ℝ) (g₁ g₂ : ι → ℝ) :
    pullbackGrad F (g₁ + g₂) = pullbackGrad F g₁ + pullbackGrad F g₂ := by
  rw [pullbackGrad_def, pullbackGrad_def, pullbackGrad_def, mulVec_add]

theorem pullbackGrad_smul (F : Matrix ι ι ℝ) (c : ℝ) (g : ι → ℝ) :
    pullbackGrad F (c • g) = c • pullbackGrad F g := by
  rw [pullbackGrad_def, pullbackGrad_def, mulVec_smul]

/-- When `IsVolumePreserving F`, `pullbackGrad F g = F.adjugateᵀ.mulVec g`. -/
theorem pullbackGrad_eq_adjugate_transpose_mulVec {F : Matrix ι ι ℝ}
    (hF : IsVolumePreserving F) (g : ι → ℝ) :
    pullbackGrad F g = F.adjugateᵀ.mulVec g := by
  rw [pullbackGrad_def, hF.inv_eq_adjugate]

/-- Adjoint pairing between `pullbackGrad F g` and `F.mulVec v`: for invertible `F`,
`pullbackGrad F g ⬝ᵥ F.mulVec v = g ⬝ᵥ v`. -/
theorem dotProduct_pullbackGrad_mulVec {F : Matrix ι ι ℝ} (hU : IsUnit F.det)
    (g v : ι → ℝ) : pullbackGrad F g ⬝ᵥ F.mulVec v = g ⬝ᵥ v := by
  rw [pullbackGrad_def, dotProduct_mulVec, mulVec_transpose, vecMul_vecMul,
    nonsing_inv_mul F hU, vecMul_one]

end PullbackCalculus

section IncompressibilityIdentitiesFin3

/-- **First kinematic incompressibility identity** (`div_η η̇ = 0`): if
`F : ℝ → Matrix (Fin 3) (Fin 3) ℝ` is volume-preserving at every time `t` and has entrywise time
derivative `V t₀` at `t₀`, then `pullbackDiv (F t₀) (V t₀) = 0`. -/
theorem pullbackDiv_eq_zero_of_isVolumePreserving
    {F V : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {t₀ : ℝ}
    (hvol : ∀ t, IsVolumePreserving (F t))
    (hF : ∀ i j, HasDerivAt (fun t ↦ F t i j) (V t₀ i j) t₀) :
    pullbackDiv (F t₀) (V t₀) = 0 := by
  have h1 := hasDerivAt_det_fin3 hF
  have hconst : (fun t ↦ (F t).det) = fun _ ↦ (1 : ℝ) := by
    funext t; exact isVolumePreserving_iff.mp (hvol t)
  have h2 : HasDerivAt (fun t ↦ (F t).det) 0 t₀ := by
    rw [hconst]; exact hasDerivAt_const t₀ (1 : ℝ)
  have htr : (Matrix.adjugate (F t₀) * V t₀).trace = 0 := h1.unique h2
  rw [pullbackDiv_eq_trace_adjugate_mul (hvol t₀), htr]

/-- **Time derivative of the pullback divergence**: along a twice-differentiable `3 × 3` matrix
curve with velocity `V = F'` and acceleration `A = V'` at an invertible configuration `F t₀`,
`d/dt (pullbackDiv (F t) (V t)) |_{t₀} =`
`pullbackDiv (F t₀) (A t₀) - tr((pullbackMat (F t₀) (V t₀))^2)`. -/
theorem hasDerivAt_pullbackDiv_fin3
    {F V A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {t₀ : ℝ}
    (hF : ∀ i j, HasDerivAt (fun t ↦ F t i j) (V t₀ i j) t₀)
    (hV : ∀ i j, HasDerivAt (fun t ↦ V t i j) (A t₀ i j) t₀)
    (hU : IsUnit (F t₀).det) :
    HasDerivAt (fun t ↦ pullbackDiv (F t) (V t))
      (pullbackDiv (F t₀) (A t₀) - ((pullbackMat (F t₀) (V t₀)) ^ 2).trace) t₀ := by
  have hinv := hasDerivAt_inv_fin3 hF hU
  have hmat := hasDerivAt_matrix_mul (A := V) (A' := A)
    (B := fun t ↦ (F t)⁻¹) (B' := fun _ ↦ -(F t₀)⁻¹ * V t₀ * (F t₀)⁻¹) hV hinv
  have htr :
      HasDerivAt (fun t ↦ ∑ i : Fin 3, (V t * (F t)⁻¹) i i)
        (∑ i : Fin 3, (A t₀ * (F t₀)⁻¹ + V t₀ * (-(F t₀)⁻¹ * V t₀ * (F t₀)⁻¹)) i i) t₀ :=
    HasDerivAt.fun_sum fun i _ ↦ hmat i i
  have hfun : (fun t ↦ pullbackDiv (F t) (V t)) = fun t ↦ ∑ i : Fin 3, (V t * (F t)⁻¹) i i := by
    funext t; simp only [pullbackDiv_def, pullbackMat_def, trace, diag_apply]
  rw [hfun]
  refine htr.congr_deriv ?_
  have hsum :
      ∑ i : Fin 3, (A t₀ * (F t₀)⁻¹ + V t₀ * (-(F t₀)⁻¹ * V t₀ * (F t₀)⁻¹)) i i =
        (A t₀ * (F t₀)⁻¹ + V t₀ * (-(F t₀)⁻¹ * V t₀ * (F t₀)⁻¹)).trace := by
    simp only [trace, diag_apply]
  rw [hsum, trace_add, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, trace_neg,
    ← sub_eq_add_neg, pullbackDiv_def, pullbackMat_def, pullbackMat_def, sq]
  simp only [Matrix.mul_assoc]

/-- **Second kinematic incompressibility identity** (`div_η η̈ = tr((D_η η̇)^2)`): if `F` is
volume-preserving for all `t`, has entrywise velocity `V` everywhere, and `V` has entrywise
acceleration `A` at `t₀`, then
`pullbackDiv (F t₀) (A t₀) = ((pullbackMat (F t₀) (V t₀)) ^ 2).trace`. -/
theorem pullbackDiv_accel_eq_trace_sq_of_isVolumePreserving
    {F V A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {t₀ : ℝ}
    (hvol : ∀ t, IsVolumePreserving (F t))
    (hF : ∀ t i j, HasDerivAt (fun s ↦ F s i j) (V t i j) t)
    (hV : ∀ i j, HasDerivAt (fun s ↦ V s i j) (A t₀ i j) t₀) :
    pullbackDiv (F t₀) (A t₀) = ((pullbackMat (F t₀) (V t₀)) ^ 2).trace := by
  have h1 := hasDerivAt_pullbackDiv_fin3 (hF t₀) hV (hvol t₀).isUnit_det
  have hzero : (fun t ↦ pullbackDiv (F t) (V t)) = fun _ ↦ (0 : ℝ) := by
    funext t
    exact pullbackDiv_eq_zero_of_isVolumePreserving hvol (hF t)
  have h2 : HasDerivAt (fun t ↦ pullbackDiv (F t) (V t)) 0 t₀ := by
    rw [hzero]; exact hasDerivAt_const t₀ (0 : ℝ)
  exact sub_eq_zero.mp (h1.unique h2)

end IncompressibilityIdentitiesFin3

/-! ### Neo-Hookean Stored Energy and First Piola–Kirchhoff Stress -/

section NeoHookeanEnergy

variable {ι : Type*} [Fintype ι]

/-- The incompressible neo-Hookean stored energy density `W(F) = (1 / 2) * ‖F‖_F ^ 2`, using the
Frobenius norm from `Matrix.Norms.Frobenius`. -/
noncomputable def neoHookeanEnergy (F : Matrix ι ι ℝ) : ℝ := (1 / 2 : ℝ) * ‖F‖ ^ 2

theorem neoHookeanEnergy_def (F : Matrix ι ι ℝ) :
    neoHookeanEnergy F = (1 / 2 : ℝ) * ‖F‖ ^ 2 := by rfl

/-- The neo-Hookean stored energy equals
`(1 / 2) * tr(Fᵀ * F) = (1 / 2) * tr(rightCauchyGreen F)`. -/
theorem neoHookeanEnergy_eq_half_trace_rightCauchyGreen (F : Matrix ι ι ℝ) :
    neoHookeanEnergy F = (1 / 2 : ℝ) * (Matrix.rightCauchyGreen F).trace := by
  rw [neoHookeanEnergy_def, ← real_inner_self_eq_norm_sq,
    frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    Matrix.rightCauchyGreen_def]

/-- The neo-Hookean stored energy is nonnegative. -/
theorem neoHookeanEnergy_nonneg (F : Matrix ι ι ℝ) : 0 ≤ neoHookeanEnergy F := by
  rw [neoHookeanEnergy_def]; positivity

/-- The neo-Hookean stored energy vanishes iff `F = 0`. -/
@[simp, grind =]
theorem neoHookeanEnergy_eq_zero_iff {F : Matrix ι ι ℝ} :
    neoHookeanEnergy F = 0 ↔ F = 0 := by
  rw [neoHookeanEnergy_def, mul_eq_zero]
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  simp only [hhalf, false_or, sq_eq_zero_iff, norm_eq_zero]

@[simp]
theorem neoHookeanEnergy_zero : neoHookeanEnergy (0 : Matrix ι ι ℝ) = 0 :=
  neoHookeanEnergy_eq_zero_iff.mpr rfl

/-- Exact quadratic expansion of `neoHookeanEnergy` along a variation `F + s • V`. -/
theorem neoHookeanEnergy_add_smul (F V : Matrix ι ι ℝ) (s : ℝ) :
    neoHookeanEnergy (F + s • V) =
      neoHookeanEnergy F + s * ⟪F, V⟫_ℝ + (s ^ 2 / 2) * ‖V‖ ^ 2 := by
  have hinner : ⟪F, s • V⟫_ℝ = s * ⟪F, V⟫_ℝ := by
    rw [real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]
  rw [neoHookeanEnergy_def, neoHookeanEnergy_def, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, hinner]
  ring

/-- First variation of the neo-Hookean stored energy:
`d/ds neoHookeanEnergy (F + s • V) |_{s = 0} = ⟪F, V⟫_ℝ`,
identifying the first Piola–Kirchhoff stress tensor as `W'(F) = F`. -/
theorem hasDerivAt_neoHookeanEnergy (F V : Matrix ι ι ℝ) :
    HasDerivAt (fun s : ℝ ↦ neoHookeanEnergy (F + s • V)) ⟪F, V⟫_ℝ 0 := by
  have hfun :
      (fun s : ℝ ↦ neoHookeanEnergy (F + s • V)) =
        fun s : ℝ ↦ neoHookeanEnergy F + s * ⟪F, V⟫_ℝ + (s ^ 2 / 2) * ‖V‖ ^ 2 := by
    funext s; exact neoHookeanEnergy_add_smul F V s
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ neoHookeanEnergy F + s * ⟪F, V⟫_ℝ) ⟪F, V⟫_ℝ 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).mul_const ⟪F, V⟫_ℝ).const_add (neoHookeanEnergy F)
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 * ‖V‖ ^ 2) 0 0 := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
      hasDerivAt_pow 2 (0 : ℝ)
    exact ((hsq.div_const 2).mul_const (‖V‖ ^ 2)).congr_deriv (by norm_num)
  exact (h1.add h2).congr_deriv (by ring)

/-- **Frame indifference (objectivity)** of the neo-Hookean stored energy: for every left
isometric matrix `Q` satisfying `Qᵀ * Q = 1`, `neoHookeanEnergy (Q * F) = neoHookeanEnergy F`. -/
theorem neoHookeanEnergy_orthogonal_invariant [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Qᵀ * Q = 1) (F : Matrix ι ι ℝ) :
    neoHookeanEnergy (Q * F) = neoHookeanEnergy F := by
  rw [neoHookeanEnergy_eq_half_trace_rightCauchyGreen,
    neoHookeanEnergy_eq_half_trace_rightCauchyGreen,
    Matrix.rightCauchyGreen_mul_of_transpose_mul_self_eq_one hQ F]

end NeoHookeanEnergy

/-! ### 3D Cross-Product Calculus and Nanson Surface-Normal Transport -/

section CrossProductAndNanson

/-- Product rule for the finite dot product `u s ⬝ᵥ v s`. -/
theorem hasDerivAt_dotProduct {ι : Type*} [Fintype ι]
    {u u' v v' : ℝ → ι → ℝ} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun s ↦ u s i) (u' t i) t)
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (v' t i) t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ v s) (u' t ⬝ᵥ v t + u t ⬝ᵥ v' t) t := by
  have hsum :
      HasDerivAt (fun s ↦ ∑ i : ι, u s i * v s i)
        (∑ i : ι, (u' t i * v t i + u t i * v' t i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hu i).mul (hv i)
  have hfun : (fun s ↦ u s ⬝ᵥ v s) = fun s ↦ ∑ i : ι, u s i * v s i := by
    funext s; rfl
  rw [hfun]
  refine hsum.congr_deriv ?_
  simp only [dotProduct, Finset.sum_add_distrib]

/-- Componentwise product rule for the 3D cross product `u s ⨯₃ v s`. -/
theorem hasDerivAt_crossProduct {u u' v v' : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun s ↦ u s i) (u' t i) t)
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (v' t i) t) :
    ∀ i, HasDerivAt (fun s ↦ (u s ⨯₃ v s) i) ((u' t ⨯₃ v t + u t ⨯₃ v' t) i) t := by
  intro i
  fin_cases i
  · have h := hasDerivAt_minor2 (hu 1) (hu 2) (hv 1) (hv 2)
    have hfun : (fun s ↦ (u s ⨯₃ v s) (0 : Fin 3)) =
        fun s ↦ u s 1 * v s 2 - u s 2 * v s 1 := by
      funext s; simp only [cross_apply, Matrix.cons_val_zero]
    change HasDerivAt (fun s ↦ (u s ⨯₃ v s) (0 : Fin 3))
      ((u' t ⨯₃ v t + u t ⨯₃ v' t) (0 : Fin 3)) t
    rw [hfun]
    refine h.congr_deriv ?_
    simp only [Pi.add_apply, cross_apply, Matrix.cons_val_zero]; ring
  · have h := hasDerivAt_minor2 (hu 2) (hu 0) (hv 2) (hv 0)
    have hfun : (fun s ↦ (u s ⨯₃ v s) (1 : Fin 3)) =
        fun s ↦ u s 2 * v s 0 - u s 0 * v s 2 := by
      funext s; simp only [cross_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    change HasDerivAt (fun s ↦ (u s ⨯₃ v s) (1 : Fin 3))
      ((u' t ⨯₃ v t + u t ⨯₃ v' t) (1 : Fin 3)) t
    rw [hfun]
    refine h.congr_deriv ?_
    simp only [Pi.add_apply, cross_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · have h := hasDerivAt_minor2 (hu 0) (hu 1) (hv 0) (hv 1)
    have hfun : (fun s ↦ (u s ⨯₃ v s) (2 : Fin 3)) =
        fun s ↦ u s 0 * v s 1 - u s 1 * v s 0 := by
      funext s
      simp only [cross_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    change HasDerivAt (fun s ↦ (u s ⨯₃ v s) (2 : Fin 3))
      ((u' t ⨯₃ v t + u t ⨯₃ v' t) (2 : Fin 3)) t
    rw [hfun]
    refine h.congr_deriv ?_
    simp only [Pi.add_apply, cross_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring

/-- **Nanson's cofactor-area formula**: for any `3 × 3` matrix `F` and vectors `u, v ∈ ℝ³`,
`(F *ᵥ u) ⨯₃ (F *ᵥ v) = (adj F)ᵀ *ᵥ (u ⨯₃ v)`. -/
theorem crossProduct_mulVec_eq_adjugate_transpose_mulVec
    (F : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    F.mulVec u ⨯₃ F.mulVec v = F.adjugateᵀ.mulVec (u ⨯₃ v) := by
  ext i
  fin_cases i <;>
    simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, adjugate_fin_three] <;> ring

/-- **Deformed normal–tangent pairing**: for any `3 × 3` matrix `F` and vectors `N, T ∈ ℝ³`,
`(adj F)ᵀ *ᵥ N ⬝ᵥ F *ᵥ T = det F * (N ⬝ᵥ T)`. -/
theorem dotProduct_adjugate_transpose_mulVec
    (F : Matrix (Fin 3) (Fin 3) ℝ) (N T : Fin 3 → ℝ) :
    F.adjugateᵀ.mulVec N ⬝ᵥ F.mulVec T = F.det * (N ⬝ᵥ T) := by
  rw [dotProduct_mulVec, mulVec_transpose, vecMul_vecMul, adjugate_mul, vecMul_smul,
    vecMul_one, smul_dotProduct, smul_eq_mul]

/-- If `N` and `T` are orthogonal (`N ⬝ᵥ T = 0`), then the cofactor-transported normal
`(adj F)ᵀ *ᵥ N` is orthogonal to the pushed-forward tangent `F *ᵥ T`. -/
theorem dotProduct_adjugate_transpose_mulVec_eq_zero_of_orthog
    (F : Matrix (Fin 3) (Fin 3) ℝ) {N T : Fin 3 → ℝ} (hNT : N ⬝ᵥ T = 0) :
    F.adjugateᵀ.mulVec N ⬝ᵥ F.mulVec T = 0 := by
  rw [dotProduct_adjugate_transpose_mulVec, hNT, mul_zero]

/-- Nanson's surface-normal transport map `N ↦ (adj F)ᵀ *ᵥ N`, sending a reference area-element
normal vector to the deformed cofactor normal vector. -/
def surfaceNormalMap (F : Matrix (Fin 3) (Fin 3) ℝ) (N : Fin 3 → ℝ) : Fin 3 → ℝ :=
  F.adjugateᵀ.mulVec N

theorem surfaceNormalMap_def (F : Matrix (Fin 3) (Fin 3) ℝ) (N : Fin 3 → ℝ) :
    surfaceNormalMap F N = F.adjugateᵀ.mulVec N := by rfl

@[simp, grind =]
theorem surfaceNormalMap_one (N : Fin 3 → ℝ) : surfaceNormalMap 1 N = N := by
  simp [surfaceNormalMap_def]

@[simp, grind =]
theorem surfaceNormalMap_zero_vec (F : Matrix (Fin 3) (Fin 3) ℝ) :
    surfaceNormalMap F 0 = 0 := by
  simp [surfaceNormalMap_def]

theorem surfaceNormalMap_add (F : Matrix (Fin 3) (Fin 3) ℝ) (N₁ N₂ : Fin 3 → ℝ) :
    surfaceNormalMap F (N₁ + N₂) = surfaceNormalMap F N₁ + surfaceNormalMap F N₂ := by
  rw [surfaceNormalMap_def, surfaceNormalMap_def, surfaceNormalMap_def, mulVec_add]

theorem surfaceNormalMap_smul (F : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (N : Fin 3 → ℝ) :
    surfaceNormalMap F (c • N) = c • surfaceNormalMap F N := by
  rw [surfaceNormalMap_def, surfaceNormalMap_def, mulVec_smul]

/-- For a volume-preserving deformation gradient `F`, `surfaceNormalMap F` coincides with
`pullbackGrad F`. -/
theorem surfaceNormalMap_eq_pullbackGrad {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : IsVolumePreserving F) (N : Fin 3 → ℝ) :
    surfaceNormalMap F N = pullbackGrad F N := by
  rw [surfaceNormalMap_def, pullbackGrad_eq_adjugate_transpose_mulVec hF]

/-- Nanson's cofactor transport maps `u ⨯₃ v` to `(F *ᵥ u) ⨯₃ (F *ᵥ v)`. -/
theorem surfaceNormalMap_crossProduct (F : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    surfaceNormalMap F (u ⨯₃ v) = F.mulVec u ⨯₃ F.mulVec v :=
  (crossProduct_mulVec_eq_adjugate_transpose_mulVec F u v).symm

/-- Deformed normal–tangent orthogonality: if `N ⬝ᵥ T = 0`, then
`surfaceNormalMap F N ⬝ᵥ F.mulVec T = 0`. -/
theorem surfaceNormalMap_dot_mulVec_eq_zero_of_orthog
    (F : Matrix (Fin 3) (Fin 3) ℝ) {N T : Fin 3 → ℝ} (hNT : N ⬝ᵥ T = 0) :
    surfaceNormalMap F N ⬝ᵥ F.mulVec T = 0 :=
  dotProduct_adjugate_transpose_mulVec_eq_zero_of_orthog F hNT

/-- First variation of `surfaceNormalMap` at the identity along `s ↦ 1 + s • B`:
`d/ds surfaceNormalMap (1 + s • B) N |_{s = 0} = (tr B) • N - Bᵀ *ᵥ N`. -/
theorem hasDerivAt_surfaceNormalMap_add_smul (B : Matrix (Fin 3) (Fin 3) ℝ) (N : Fin 3 → ℝ) :
    ∀ i, HasDerivAt (fun s : ℝ ↦ surfaceNormalMap (1 + s • B) N i)
      ((B.trace • N - Bᵀ.mulVec N) i) 0 := by
  have hF : ∀ j k, HasDerivAt (fun s : ℝ ↦ (1 + s • B) j k) (B j k) 0 := fun j k ↦ by
    have h := ((hasDerivAt_id' (0 : ℝ)).mul_const (B j k)).const_add
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) j k)
    simpa only [one_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using h
  have hadj := hasDerivAt_adjugate_fin3 (F := fun s : ℝ ↦ 1 + s • B) (F' := fun _ ↦ B) (t := 0) hF
  intro i
  have hrow :
      HasDerivAt (fun s : ℝ ↦ ∑ j : Fin 3, (1 + s • B).adjugate j i * N j)
        (∑ j : Fin 3,
          ((match j, i with
            | 0, 0 => B 1 1 * (1 + (0 : ℝ) • B) 2 2 + (1 + (0 : ℝ) • B) 1 1 * B 2 2 -
                (B 1 2 * (1 + (0 : ℝ) • B) 2 1 + (1 + (0 : ℝ) • B) 1 2 * B 2 1)
            | 0, 1 => -(B 0 1 * (1 + (0 : ℝ) • B) 2 2 + (1 + (0 : ℝ) • B) 0 1 * B 2 2 -
                (B 0 2 * (1 + (0 : ℝ) • B) 2 1 + (1 + (0 : ℝ) • B) 0 2 * B 2 1))
            | 0, 2 => B 0 1 * (1 + (0 : ℝ) • B) 1 2 + (1 + (0 : ℝ) • B) 0 1 * B 1 2 -
                (B 0 2 * (1 + (0 : ℝ) • B) 1 1 + (1 + (0 : ℝ) • B) 0 2 * B 1 1)
            | 1, 0 => -(B 1 0 * (1 + (0 : ℝ) • B) 2 2 + (1 + (0 : ℝ) • B) 1 0 * B 2 2 -
                (B 1 2 * (1 + (0 : ℝ) • B) 2 0 + (1 + (0 : ℝ) • B) 1 2 * B 2 0))
            | 1, 1 => B 0 0 * (1 + (0 : ℝ) • B) 2 2 + (1 + (0 : ℝ) • B) 0 0 * B 2 2 -
                (B 0 2 * (1 + (0 : ℝ) • B) 2 0 + (1 + (0 : ℝ) • B) 0 2 * B 2 0)
            | 1, 2 => -(B 0 0 * (1 + (0 : ℝ) • B) 1 2 + (1 + (0 : ℝ) • B) 0 0 * B 1 2 -
                (B 0 2 * (1 + (0 : ℝ) • B) 1 0 + (1 + (0 : ℝ) • B) 0 2 * B 1 0))
            | 2, 0 => B 1 0 * (1 + (0 : ℝ) • B) 2 1 + (1 + (0 : ℝ) • B) 1 0 * B 2 1 -
                (B 1 1 * (1 + (0 : ℝ) • B) 2 0 + (1 + (0 : ℝ) • B) 1 1 * B 2 0)
            | 2, 1 => -(B 0 0 * (1 + (0 : ℝ) • B) 2 1 + (1 + (0 : ℝ) • B) 0 0 * B 2 1 -
                (B 0 1 * (1 + (0 : ℝ) • B) 2 0 + (1 + (0 : ℝ) • B) 0 1 * B 2 0))
            | 2, 2 => B 0 0 * (1 + (0 : ℝ) • B) 1 1 + (1 + (0 : ℝ) • B) 0 0 * B 1 1 -
                (B 0 1 * (1 + (0 : ℝ) • B) 1 0 + (1 + (0 : ℝ) • B) 0 1 * B 1 0)) * N j)) 0 :=
    HasDerivAt.fun_sum fun j _ ↦ (hadj j i).mul_const (N j)
  have hfun :
      (fun s : ℝ ↦ surfaceNormalMap (1 + s • B) N i) =
        fun s : ℝ ↦ ∑ j : Fin 3, (1 + s • B).adjugate j i * N j := by
    funext s
    simp only [surfaceNormalMap_def, mulVec, dotProduct, transpose_apply]
  rw [hfun]
  refine hrow.congr_deriv ?_
  fin_cases i <;>
    simp [Fin.sum_univ_three, trace, diag_apply, mulVec, dotProduct, transpose_apply] <;> ring

end CrossProductAndNanson

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Time-dependent 3D simple-shear deformation gradient with quadratic shear profile `t^2`:
`F(t) = I + t^2 E_{0,1}`. -/
def shearDeformation (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 else if i = 0 ∧ j = 1 then t ^ 2 else 0

theorem shearDeformation_def (t : ℝ) :
    shearDeformation t =
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then t ^ 2 else 0 := by rfl

@[simp, grind =]
theorem shearDeformation_apply (t : ℝ) (i j : Fin 3) :
    shearDeformation t i j =
      if i = j then 1 else if i = 0 ∧ j = 1 then t ^ 2 else 0 := by rfl

/-- Velocity matrix `V(t) = 2 t E_{0,1}` of `shearDeformation`. -/
def shearVelocity (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 * t else 0

theorem shearVelocity_def (t : ℝ) :
    shearVelocity t = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 * t else 0 := by rfl

@[simp, grind =]
theorem shearVelocity_apply (t : ℝ) (i j : Fin 3) :
    shearVelocity t i j = if i = 0 ∧ j = 1 then 2 * t else 0 := by rfl

/-- Acceleration matrix `A(t) = 2 E_{0,1}` of `shearDeformation`. -/
def shearAccel : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else 0

theorem shearAccel_def :
    shearAccel = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else 0 := by rfl

@[simp, grind =]
theorem shearAccel_apply (i j : Fin 3) :
    shearAccel i j = if i = 0 ∧ j = 1 then 2 else 0 := by rfl

/-- `shearDeformation t` is volume-preserving for all `t : ℝ`. -/
theorem shearDeformation_isVolumePreserving (t : ℝ) :
    IsVolumePreserving (shearDeformation t) := by
  rw [isVolumePreserving_iff, det_fin_three]
  simp only [shearDeformation_apply]
  norm_num

/-- Entrywise velocity derivative of `shearDeformation`. -/
theorem hasDerivAt_shearDeformation (t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s ↦ shearDeformation s i j) (shearVelocity t i j) t := by
  by_cases hij : i = j
  · subst hij
    have h01 : ¬ (i = 0 ∧ i = 1) := by
      rintro ⟨h0, h1⟩; exact absurd (h0.symm.trans h1) (by decide)
    simpa only [shearDeformation_apply, shearVelocity_apply, ite_true, ite_eq_right h01] using
      hasDerivAt_const t (1 : ℝ)
  · by_cases h01 : i = 0 ∧ j = 1
    · have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) ((2 : ℕ) * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
      simpa only [shearDeformation_apply, shearVelocity_apply, ite_eq_right hij,
        ite_eq_left h01] using hsq.congr_deriv (by norm_num)
    · simpa only [shearDeformation_apply, shearVelocity_apply, ite_eq_right hij,
        ite_eq_right h01] using hasDerivAt_const t (0 : ℝ)

/-- Entrywise acceleration derivative of `shearVelocity`. -/
theorem hasDerivAt_shearVelocity (t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s ↦ shearVelocity s i j) (shearAccel i j) t := by
  by_cases h01 : i = 0 ∧ j = 1
  · have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) (2 * 1) t := (hasDerivAt_id' t).const_mul 2
    simpa only [shearVelocity_apply, shearAccel_apply, ite_eq_left h01] using
      hlin.congr_deriv (by norm_num)
  · simpa only [shearVelocity_apply, shearAccel_apply, ite_eq_right h01] using
      hasDerivAt_const t (0 : ℝ)

/-- Explicit non-vacuous witness of the first kinematic incompressibility identity on the
time-dependent shear curve `shearDeformation`. -/
theorem shearDeformation_pullbackDiv_eq_zero (t : ℝ) :
    pullbackDiv (shearDeformation t) (shearVelocity t) = 0 :=
  pullbackDiv_eq_zero_of_isVolumePreserving shearDeformation_isVolumePreserving
    (hasDerivAt_shearDeformation t)

/-- Explicit non-vacuous witness of the second kinematic incompressibility identity on the
time-dependent shear curve `shearDeformation`. -/
theorem shearDeformation_pullbackDiv_accel_eq_trace_sq (t : ℝ) :
    pullbackDiv (shearDeformation t) shearAccel =
      ((pullbackMat (shearDeformation t) (shearVelocity t)) ^ 2).trace :=
  pullbackDiv_accel_eq_trace_sq_of_isVolumePreserving (A := fun _ ↦ shearAccel)
    shearDeformation_isVolumePreserving hasDerivAt_shearDeformation
    (hasDerivAt_shearVelocity t)

/-- Positive non-vacuity witness for `IsVolumePreserving` on `Matrix (Fin 3) (Fin 3) ℝ`
(nontrivial shear deformation `shearDeformation 1 ≠ 1`). -/
theorem exists_isVolumePreserving_fin3 :
    ∃ F : Matrix (Fin 3) (Fin 3) ℝ, F ≠ 1 ∧ IsVolumePreserving F := by
  refine ⟨shearDeformation 1, ?_, shearDeformation_isVolumePreserving 1⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [shearDeformation_apply] at h01

/-- Negative non-tautology witness for `IsVolumePreserving` on `Matrix (Fin 3) (Fin 3) ℝ`
(`2 • 1` has determinant `8 ≠ 1`). -/
theorem exists_not_isVolumePreserving_fin3 :
    ∃ F : Matrix (Fin 3) (Fin 3) ℝ, ¬ IsVolumePreserving F := by
  refine ⟨(2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ), ?_⟩
  rw [isVolumePreserving_iff, det_smul, det_one, Fintype.card_fin]
  norm_num

/-- Sharpness witness for Nanson normal transport: for the orthogonal pair `e₀ ⊥ e₁` and the
volume-preserving shear `F = shearDeformation 1`, the cofactor-transported normal
`surfaceNormalMap F e₀` remains orthogonal to `F *ᵥ e₁`, whereas `F *ᵥ e₀` and `F *ᵥ e₁` fail to
be orthogonal (`(F *ᵥ e₀) ⬝ᵥ (F *ᵥ e₁) = 1 ≠ 0`). -/
theorem exists_mulVec_not_orthog_of_orthog :
    ∃ (F : Matrix (Fin 3) (Fin 3) ℝ) (N T : Fin 3 → ℝ),
      IsVolumePreserving F ∧
      N ⬝ᵥ T = 0 ∧
      surfaceNormalMap F N ⬝ᵥ F.mulVec T = 0 ∧
      F.mulVec N ⬝ᵥ F.mulVec T ≠ 0 := by
  refine ⟨shearDeformation 1, ![1, 0, 0], ![0, 1, 0], shearDeformation_isVolumePreserving 1,
    ?_, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_three]
  · exact surfaceNormalMap_dot_mulVec_eq_zero_of_orthog (shearDeformation 1)
      (by simp [dotProduct, Fin.sum_univ_three])
  · simp [shearDeformation_apply, mulVec, dotProduct, Fin.sum_univ_three]

end Witnesses

end Elasticity
