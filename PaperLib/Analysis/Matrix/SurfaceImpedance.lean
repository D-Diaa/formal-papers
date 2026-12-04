module

public import PaperLib.Analysis.Matrix.RotationalSignIntegral
public import PaperLib.Analysis.Matrix.StrohPencil
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Topology.Instances.Matrix

/-!
# Surface-Impedance Matrix, Riccati Uniqueness, and Half-Space Decay

Given real square matrices `T R Q : Matrix n n ℝ`, this module constructs the real skew-impedance
factor `surfaceImpedanceSkew`, the complex surface-impedance matrix `surfaceImpedance`, and the
half-space decay generator `surfaceDecayGenerator` from the Barnett–Lothe integral matrices
`barnettLotheH` and `barnettLotheS`. Under rotational positive definiteness `IsRotationalPosDef`,
we establish the Fu–Mielke existence, uniqueness, Hermiticity, and parametric continuity theorem
for the algebraic Riccati and quadratic matrix equations, exponential norm decay and the boundary
traction identity for the half-space second-order differential system, and an explicit coupled
two-dimensional example.

## Main declarations

- **Surface-impedance matrix and half-space decay generator**:
  `Matrix.surfaceImpedanceSkew`, `Matrix.surfaceImpedanceSkew_def`,
  `Matrix.surfaceImpedance`, `Matrix.surfaceImpedance_def`,
  `Matrix.surfaceImpedance_eq_real_sub_I_skew`, `Matrix.surfaceDecayGenerator`,
  `Matrix.surfaceDecayGenerator_def`,
  `Matrix.surfaceImpedance_eq_mul_surfaceDecayGenerator_of_isUnit`,
  `Matrix.surfaceImpedance_eq_mul_surfaceDecayGenerator`,
  `Matrix.surfaceImpedanceSkew_one_zero_one`, `Matrix.surfaceImpedance_one_zero_one`,
  `Matrix.surfaceDecayGenerator_one_zero_one`.
- **Fu–Mielke existence, uniqueness, Hermiticity, and parametric continuity**:
  `Matrix.IsRotationalPosDef.rotationalResolvent_strohBlock_eq`,
  `Matrix.IsRotationalPosDef.rotationalSignIntegral_strohBlock_inl_inl`,
  `Matrix.IsRotationalPosDef.rotationalSignIntegral_strohBlock_inl_inr`,
  `Matrix.IsRotationalPosDef.rotationalSignIntegral_strohBlock_inr_inr`,
  `Matrix.IsRotationalPosDef.barnettLotheS_mul_barnettLotheH_add`,
  `Matrix.transpose_surfaceImpedanceSkew`,
  `Matrix.IsRotationalPosDef.transpose_surfaceImpedanceSkew`,
  `Matrix.IsRotationalPosDef.isHermitian_surfaceImpedance`,
  `Matrix.IsRotationalPosDef.re_pos_of_mem_spectrum_surfaceDecayGenerator`,
  `Matrix.IsRotationalPosDef.quadratic_eq_surfaceDecayGenerator`,
  `Matrix.IsRotationalPosDef.eq_surfaceDecayGenerator_of_quadratic_eq`,
  `Matrix.IsRotationalPosDef.existsUnique_quadratic_eq`,
  `Matrix.IsRotationalPosDef.riccati_eq_surfaceImpedance`,
  `Matrix.IsRotationalPosDef.eq_surfaceImpedance_of_riccati_eq`,
  `Matrix.IsRotationalPosDef.existsUnique_riccati_eq`,
  `Matrix.continuousAt_surfaceImpedance`, `Matrix.continuousAt_surfaceDecayGenerator`.
- **Half-space exponential ODE solution, norm decay, and Neumann traction identity**:
  `Matrix.spectrum_exp_complex`, `Matrix.exists_norm_exp_neg_smul_le_of_re_pos`,
  `Matrix.tendsto_exp_neg_smul_atTop_zero`,
  `Matrix.tendsto_exp_neg_mul_smul_mulVec_atTop_zero`,
  `Matrix.hasDerivAt_exp_neg_mul_smul_mulVec`, `Matrix.deriv_exp_neg_mul_smul_mulVec`,
  `Matrix.deriv_deriv_exp_neg_mul_smul_mulVec`,
  `Matrix.IsRotationalPosDef.halfSpace_ode_surfaceDecayGenerator`,
  `Matrix.IsRotationalPosDef.boundary_traction_surfaceDecayGenerator`,
  `Matrix.IsRotationalPosDef.boundary_traction_eq_zero_iff`.
- **Two-dimensional coupled example**:
  `Matrix.surfaceDecayGenerator_one_strohCoupledWitnessR_four`,
  `Matrix.surfaceImpedance_one_strohCoupledWitnessR_four`,
  `Matrix.surfaceImpedance_one_strohCoupledWitnessR_four_apply_zero_one_ne_zero`,
  `Matrix.det_surfaceImpedance_one_strohCoupledWitnessR_four`.

## References

- D. M. Barnett and J. Lothe, *Synthesis of the sextic and the integral formalism for
  dislocations, Greens functions, and surface waves in anisotropic elastic solids*, Phys. Norv. 7
  (1973), 13–19.
- S. V. Biryukov, *Impedance method in the theory of elastic surface waves*, Sov. Phys. Acoust.
  31 (1985), 350–354.
- Y. B. Fu and A. Mielke, *A new identity for the surface-impedance matrix and its application to
  the determination of surface-wave speeds*, Proc. R. Soc. Lond. A 458 (2002), 2523–2543.
- A. Mielke and Y. B. Fu, *Uniqueness of the surface-wave speed: a proof that is independent of
  the Stroh formalism*, Math. Mech. Solids 9 (2004), 5–15.
-/

public section

open Filter MeasureTheory Topology
open scoped Matrix Matrix.Norms.L2Operator NNReal ENNReal

namespace Matrix

/-! ### 1. Surface-Impedance Matrix and Half-Space Decay Generator -/

section HelperMaps

private lemma real_smul_complex_matrix {m n : Type*} (r : ℝ) (A : Matrix m n ℂ) :
    r • A = (r : ℂ) • A := by
  apply Matrix.ext; intro i j
  simp [Complex.real_smul]

private lemma map_real_add {m n : Type*} (A B : Matrix m n ℝ) :
    (A + B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) + B.map (algebraMap ℝ ℂ) := by
  apply Matrix.ext; intro i j
  simp [Matrix.add_apply]

private lemma map_real_sub {m n : Type*} (A B : Matrix m n ℝ) :
    (A - B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) - B.map (algebraMap ℝ ℂ) := by
  apply Matrix.ext; intro i j
  simp [Matrix.sub_apply]

private lemma map_real_neg {m n : Type*} (A : Matrix m n ℝ) :
    (-A).map (algebraMap ℝ ℂ) = -A.map (algebraMap ℝ ℂ) := by
  apply Matrix.ext; intro i j
  simp [Matrix.neg_apply]

private lemma map_real_smul {m n : Type*} (r : ℝ) (A : Matrix m n ℝ) :
    (r • A).map (algebraMap ℝ ℂ) = r • A.map (algebraMap ℝ ℂ) := by
  apply Matrix.ext; intro i j
  simp [Matrix.smul_apply, Complex.real_smul]

private lemma map_real_mul {l m n : Type*} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) * B.map (algebraMap ℝ ℂ) := by
  apply Matrix.ext; intro i j
  simp [Matrix.mul_apply]

private lemma map_real_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map (algebraMap ℝ ℂ) = (1 : Matrix n n ℂ) :=
  Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)

private lemma map_real_zero {m n : Type*} :
    (0 : Matrix m n ℝ).map (algebraMap ℝ ℂ) = (0 : Matrix m n ℂ) :=
  Matrix.map_zero (algebraMap ℝ ℂ) (map_zero _)

private lemma conjTranspose_map_real {m n : Type*} (A : Matrix m n ℝ) :
    (A.map (algebraMap ℝ ℂ))ᴴ = (Aᵀ).map (algebraMap ℝ ℂ) := by
  apply Matrix.ext; intro i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

private lemma map_real_mul_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) :
    A.map (algebraMap ℝ ℂ) * (A⁻¹).map (algebraMap ℝ ℂ) = 1 := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [← map_real_mul, Matrix.mul_nonsing_inv A hdet, map_real_one]

private lemma map_real_inv_mul_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) :
    (A⁻¹).map (algebraMap ℝ ℂ) * A.map (algebraMap ℝ ℂ) = 1 := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [← map_real_mul, Matrix.nonsing_inv_mul A hdet, map_real_one]

end HelperMaps

section Definitions

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real skew-impedance factor `(barnettLotheH T R Q)⁻¹ * barnettLotheS T R Q` entering the
imaginary part of the surface-impedance matrix. -/
noncomputable def surfaceImpedanceSkew (T R Q : Matrix n n ℝ) : Matrix n n ℝ :=
  (barnettLotheH T R Q)⁻¹ * barnettLotheS T R Q

/-- Definitional expansion of `Matrix.surfaceImpedanceSkew`. -/
theorem surfaceImpedanceSkew_def (T R Q : Matrix n n ℝ) :
    surfaceImpedanceSkew T R Q = (barnettLotheH T R Q)⁻¹ * barnettLotheS T R Q := by
  rw [surfaceImpedanceSkew]

/-- The complex surface-impedance matrix
`((barnettLotheH T R Q)⁻¹)_ℂ * (π • 1 - i • (barnettLotheS T R Q)_ℂ)` of a Stroh coefficient
triple `(T, R, Q)`. -/
noncomputable def surfaceImpedance (T R Q : Matrix n n ℝ) : Matrix n n ℂ :=
  ((barnettLotheH T R Q)⁻¹).map (algebraMap ℝ ℂ) *
    (Real.pi • (1 : Matrix n n ℂ) -
      Complex.I • (barnettLotheS T R Q).map (algebraMap ℝ ℂ))

/-- Definitional expansion of `Matrix.surfaceImpedance`. -/
theorem surfaceImpedance_def (T R Q : Matrix n n ℝ) :
    surfaceImpedance T R Q =
      ((barnettLotheH T R Q)⁻¹).map (algebraMap ℝ ℂ) *
        (Real.pi • (1 : Matrix n n ℂ) -
          Complex.I • (barnettLotheS T R Q).map (algebraMap ℝ ℂ)) := by
  rw [surfaceImpedance]

/-- Real-and-imaginary decomposition of `Matrix.surfaceImpedance` in terms of
`π • (barnettLotheH T R Q)⁻¹` and `surfaceImpedanceSkew T R Q`. -/
theorem surfaceImpedance_eq_real_sub_I_skew (T R Q : Matrix n n ℝ) :
    surfaceImpedance T R Q =
      (Real.pi • (barnettLotheH T R Q)⁻¹).map (algebraMap ℝ ℂ) -
        Complex.I • (surfaceImpedanceSkew T R Q).map (algebraMap ℝ ℂ) := by
  rw [surfaceImpedance_def, surfaceImpedanceSkew_def, mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_smul, map_real_smul, map_real_mul]

/-- The half-space decay generator
`(T⁻¹)_ℂ * (surfaceImpedance T R Q + i • (Rᵀ)_ℂ)` governing exponential spatial attenuation into
the half-space `x ≥ 0`. -/
noncomputable def surfaceDecayGenerator (T R Q : Matrix n n ℝ) : Matrix n n ℂ :=
  (T⁻¹).map (algebraMap ℝ ℂ) *
    (surfaceImpedance T R Q + Complex.I • (Rᵀ).map (algebraMap ℝ ℂ))

/-- Definitional expansion of `Matrix.surfaceDecayGenerator`. -/
theorem surfaceDecayGenerator_def (T R Q : Matrix n n ℝ) :
    surfaceDecayGenerator T R Q =
      (T⁻¹).map (algebraMap ℝ ℂ) *
        (surfaceImpedance T R Q + Complex.I • (Rᵀ).map (algebraMap ℝ ℂ)) := by
  rw [surfaceDecayGenerator]

/-- Whenever `T` is invertible, `surfaceImpedance T R Q` is recovered from
`surfaceDecayGenerator T R Q` via `M = T_ℂ * E - i • (Rᵀ)_ℂ`. -/
theorem surfaceImpedance_eq_mul_surfaceDecayGenerator_of_isUnit {T R Q : Matrix n n ℝ}
    (hT : IsUnit T) :
    surfaceImpedance T R Q =
      T.map (algebraMap ℝ ℂ) * surfaceDecayGenerator T R Q -
        Complex.I • (Rᵀ).map (algebraMap ℝ ℂ) := by
  rw [surfaceDecayGenerator_def, ← Matrix.mul_assoc, map_real_mul_inv_of_isUnit hT,
    Matrix.one_mul, add_sub_cancel_right]

/-- Whenever `T` is symmetric positive definite, `surfaceImpedance T R Q` satisfies
`M = T_ℂ * surfaceDecayGenerator T R Q - i • (Rᵀ)_ℂ`. -/
theorem surfaceImpedance_eq_mul_surfaceDecayGenerator {T R Q : Matrix n n ℝ} (hT : T.PosDef) :
    surfaceImpedance T R Q =
      T.map (algebraMap ℝ ℂ) * surfaceDecayGenerator T R Q -
        Complex.I • (Rᵀ).map (algebraMap ℝ ℂ) :=
  surfaceImpedance_eq_mul_surfaceDecayGenerator_of_isUnit hT.isUnit

omit [Fintype n] in
private lemma isRotationalPosDef_one_zero_one :
    IsRotationalPosDef (1 : Matrix n n ℝ) 0 1 := by
  rw [isRotationalPosDef_iff]
  intro θ _
  have h1 : strohRotatedT (1 : Matrix n n ℝ) 0 1 θ = 1 := by
    apply Matrix.ext; intro i j
    simp only [strohRotatedT_apply, Matrix.zero_apply, add_zero, mul_zero, sub_zero]
    linear_combination Real.cos_sq_add_sin_sq θ * (1 : Matrix n n ℝ) i j
  rw [h1]
  exact PosDef.one

private lemma barnettLotheS_one_zero_one :
    barnettLotheS (1 : Matrix n n ℝ) 0 1 = 0 := by
  have hrot := isRotationalPosDef_one_zero_one (n := n)
  apply Matrix.ext; intro i j
  rw [hrot.barnettLotheS_apply i j]
  have hR0 : ∀ θ : ℝ, strohRotatedR (1 : Matrix n n ℝ) 0 1 θ = 0 := fun θ ↦ by
    apply Matrix.ext; intro a b
    simp [strohRotatedR_apply]
  simp [hR0]

private lemma barnettLotheH_one_zero_one :
    barnettLotheH (1 : Matrix n n ℝ) 0 1 = Real.pi • (1 : Matrix n n ℝ) := by
  have hrot := isRotationalPosDef_one_zero_one (n := n)
  apply Matrix.ext; intro i j
  rw [hrot.barnettLotheH_apply i j]
  have hT1 : ∀ θ : ℝ, strohRotatedT (1 : Matrix n n ℝ) 0 1 θ = 1 := fun θ ↦ by
    apply Matrix.ext; intro a b
    simp only [strohRotatedT_apply, Matrix.zero_apply, add_zero, mul_zero, sub_zero]
    linear_combination Real.cos_sq_add_sin_sq θ * (1 : Matrix n n ℝ) a b
  simp [hT1]

/-- For the isotropic unit triple `(1, 0, 1)`, `surfaceImpedanceSkew 1 0 1 = 0`. -/
@[simp, grind =]
theorem surfaceImpedanceSkew_one_zero_one :
    surfaceImpedanceSkew (1 : Matrix n n ℝ) 0 1 = 0 := by
  rw [surfaceImpedanceSkew_def, barnettLotheS_one_zero_one, Matrix.mul_zero]

/-- For the isotropic unit triple `(1, 0, 1)`, `surfaceImpedance 1 0 1 = 1`. -/
@[simp, grind =]
theorem surfaceImpedance_one_zero_one :
    surfaceImpedance (1 : Matrix n n ℝ) 0 1 = 1 := by
  have hinv : (Real.pi • (1 : Matrix n n ℝ))⁻¹ = Real.pi⁻¹ • (1 : Matrix n n ℝ) :=
    Matrix.inv_eq_right_inv (by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ Real.pi_ne_zero, one_smul, Matrix.mul_one])
  rw [surfaceImpedance_def, barnettLotheH_one_zero_one, barnettLotheS_one_zero_one, hinv,
    map_real_smul, map_real_one, map_real_zero, smul_zero, sub_zero, smul_mul_smul_comm,
    inv_mul_cancel₀ Real.pi_ne_zero, one_smul, Matrix.mul_one]

/-- For the isotropic unit triple `(1, 0, 1)`, `surfaceDecayGenerator 1 0 1 = 1`. -/
@[simp, grind =]
theorem surfaceDecayGenerator_one_zero_one :
    surfaceDecayGenerator (1 : Matrix n n ℝ) 0 1 = 1 := by
  rw [surfaceDecayGenerator_def, surfaceImpedance_one_zero_one, inv_one, Matrix.transpose_zero,
    map_real_one, map_real_zero, smul_zero, add_zero, Matrix.mul_one]

end Definitions

/-! ### 2. Fu–Mielke Existence, Uniqueness, Hermiticity, and Parametric Continuity -/

section FuMielke

private def blockCol {n k α : Type*} (A B : Matrix n k α) : Matrix (n ⊕ n) k α :=
  Matrix.of fun r j ↦ Sum.casesOn r (fun i ↦ A i j) (fun i ↦ B i j)

private lemma fromBlocks_mul_blockCol {n k : Type*} [Fintype n]
    (M₁₁ M₁₂ M₂₁ M₂₂ : Matrix n n ℂ) (A B : Matrix n k ℂ) :
    Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ * blockCol A B =
      blockCol (M₁₁ * A + M₁₂ * B) (M₂₁ * A + M₂₂ * B) := by
  apply Matrix.ext; intro r j
  rcases r with i | i <;>
    simp [blockCol, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply]

private lemma blockCol_mul {n k l : Type*} [Fintype k]
    (A B : Matrix n k ℂ) (C : Matrix k l ℂ) :
    blockCol A B * C = blockCol (A * C) (B * C) := by
  apply Matrix.ext; intro r j
  rcases r with i | i <;> simp [blockCol, Matrix.mul_apply]

private lemma blockCol_eq_iff {n k : Type*} {A₁ B₁ A₂ B₂ : Matrix n k ℂ} :
    blockCol A₁ B₁ = blockCol A₂ B₂ ↔ A₁ = A₂ ∧ B₁ = B₂ := by
  constructor
  · intro h
    refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
    · exact congrArg (fun M ↦ M (Sum.inl i) j) h
    · exact congrArg (fun M ↦ M (Sum.inr i) j) h
  · rintro ⟨rfl, rfl⟩; rfl

private lemma continuous_strohRotatedR_local {n : Type*} (T R Q : Matrix n n ℝ) :
    Continuous (strohRotatedR T R Q) := by
  apply continuous_matrix fun i j ↦ ?_
  simp only [strohRotatedR_apply]
  fun_prop

section FixedTriple

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Rotational resolvent identity for the Stroh operator**: under `IsRotationalPosDef T R Q`,
the rotational resolvent of `strohBlock T R Q` at angle `θ` coincides with the rotated Stroh block
matrix `strohRotatedBlock T R Q θ`. -/
theorem IsRotationalPosDef.rotationalResolvent_strohBlock_eq {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) (θ : ℝ) :
    rotationalResolvent (strohBlock T R Q) θ = strohRotatedBlock T R Q θ := by
  set N := strohBlock T R Q
  set A := Real.cos θ • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) + (Complex.I * Real.sin θ) • N
  set B := Real.cos θ • N + (Complex.I * Real.sin θ) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)
  have hN_spec : ∀ μ ∈ spectrum ℂ N, μ.re ≠ 0 :=
    fun _ hμ ↦ hrot.re_ne_zero_of_mem_spectrum_strohBlock hμ
  have hAu : IsUnit A := isUnit_cos_add_I_sin_smul_of_re_ne_zero hN_spec θ
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAu
  have hAB : A * B = B * A := by
    simp only [A, B, real_smul_complex_matrix, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      Matrix.one_mul, Matrix.mul_one]
    apply Matrix.ext; intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hrot_law : strohRotatedBlock T R Q θ * A = B :=
    strohRotatedBlock_mul_cos_add_I_sin_smul θ hrot.isSymm_left hrot.isSymm_right
      hrot.isUnit_left (hrot.posDef θ).isUnit
  rw [rotationalResolvent_def]
  calc
    A⁻¹ * B = A⁻¹ * (B * (A * A⁻¹)) := by
      rw [Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one]
    _ = A⁻¹ * ((B * A) * A⁻¹) := by rw [Matrix.mul_assoc B A A⁻¹]
    _ = (A⁻¹ * A) * (B * A⁻¹) := by
      rw [← hAB, Matrix.mul_assoc A B A⁻¹, ← Matrix.mul_assoc A⁻¹ A (B * A⁻¹)]
    _ = B * A⁻¹ := by rw [Matrix.nonsing_inv_mul A hAdet, Matrix.one_mul]
    _ = (strohRotatedBlock T R Q θ * A) * A⁻¹ := by rw [hrot_law]
    _ = strohRotatedBlock T R Q θ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one]

/-- Upper-left `(1, 1)` block of `rotationalSignIntegral (strohBlock T R Q)`:
equals `(i / π) • (barnettLotheS T R Q)_ℂ`. -/
theorem IsRotationalPosDef.rotationalSignIntegral_strohBlock_inl_inl {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) (i j : n) :
    rotationalSignIntegral (strohBlock T R Q) (Sum.inl i) (Sum.inl j) =
      ((Real.pi : ℂ)⁻¹ * Complex.I) * (barnettLotheS T R Q).map (algebraMap ℝ ℂ) i j := by
  have hN : ∀ μ ∈ spectrum ℂ (strohBlock T R Q), μ.re ≠ 0 :=
    fun _ hμ ↦ hrot.re_ne_zero_of_mem_spectrum_strohBlock hμ
  rw [rotationalSignIntegral_apply_of_re_ne_zero hN]
  have hcongr : (fun θ : ℝ ↦ rotationalResolvent (strohBlock T R Q) θ (Sum.inl i) (Sum.inl j)) =
      fun θ : ℝ ↦
        Complex.I *
          (((strohRotatedT T R Q θ)⁻¹ * (strohRotatedR T R Q θ)ᵀ) i j : ℂ) := by
    funext θ
    rw [hrot.rotationalResolvent_strohBlock_eq θ, strohRotatedBlock_def, strohBlock_def]
    simp
  have hint_real : IntervalIntegrable
      (fun θ : ℝ ↦ ((strohRotatedT T R Q θ)⁻¹ * (strohRotatedR T R Q θ)ᵀ) i j)
      volume 0 Real.pi := by
    have hcont : Continuous fun θ : ℝ ↦
        ((strohRotatedT T R Q θ)⁻¹ * (strohRotatedR T R Q θ)ᵀ) i j :=
      (continuous_apply_apply i j).comp
        (hrot.continuous_inv_strohRotatedT.mul
          (continuous_strohRotatedR_local T R Q).matrix_transpose)
    exact hcont.intervalIntegrable 0 Real.pi
  have hint_ofReal :
      (∫ θ in (0 : ℝ)..Real.pi,
          (((strohRotatedT T R Q θ)⁻¹ * (strohRotatedR T R Q θ)ᵀ) i j : ℂ)) =
        ((∫ θ in (0 : ℝ)..Real.pi,
          ((strohRotatedT T R Q θ)⁻¹ * (strohRotatedR T R Q θ)ᵀ) i j : ℝ) : ℂ) := by
    simpa using (Complex.ofRealCLM.intervalIntegral_comp_comm hint_real)
  rw [hcongr, intervalIntegral.integral_const_mul, hint_ofReal, ← hrot.barnettLotheS_apply i j]
  simp [mul_assoc]

/-- Upper-right `(1, 2)` block of `rotationalSignIntegral (strohBlock T R Q)`:
equals `π⁻¹ • (barnettLotheH T R Q)_ℂ`. -/
theorem IsRotationalPosDef.rotationalSignIntegral_strohBlock_inl_inr {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) (i j : n) :
    rotationalSignIntegral (strohBlock T R Q) (Sum.inl i) (Sum.inr j) =
      (Real.pi : ℂ)⁻¹ * (barnettLotheH T R Q).map (algebraMap ℝ ℂ) i j := by
  have hN : ∀ μ ∈ spectrum ℂ (strohBlock T R Q), μ.re ≠ 0 :=
    fun _ hμ ↦ hrot.re_ne_zero_of_mem_spectrum_strohBlock hμ
  rw [rotationalSignIntegral_apply_of_re_ne_zero hN]
  have hcongr : (fun θ : ℝ ↦ rotationalResolvent (strohBlock T R Q) θ (Sum.inl i) (Sum.inr j)) =
      fun θ : ℝ ↦ (((strohRotatedT T R Q θ)⁻¹ i j : ℝ) : ℂ) := by
    funext θ
    rw [hrot.rotationalResolvent_strohBlock_eq θ, strohRotatedBlock_def, strohBlock_def]
    simp
  have hint_real : IntervalIntegrable
      (fun θ : ℝ ↦ (strohRotatedT T R Q θ)⁻¹ i j) volume 0 Real.pi :=
    ((continuous_apply_apply i j).comp hrot.continuous_inv_strohRotatedT).intervalIntegrable
      0 Real.pi
  have hint_ofReal :
      (∫ θ in (0 : ℝ)..Real.pi, (((strohRotatedT T R Q θ)⁻¹ i j : ℝ) : ℂ)) =
        ((∫ θ in (0 : ℝ)..Real.pi, (strohRotatedT T R Q θ)⁻¹ i j : ℝ) : ℂ) := by
    simpa using (Complex.ofRealCLM.intervalIntegral_comp_comm hint_real)
  rw [hcongr, hint_ofReal, ← hrot.barnettLotheH_apply i j]
  simp

/-- Lower-right `(2, 2)` block of `rotationalSignIntegral (strohBlock T R Q)`:
equals `(i / π) • ((barnettLotheS T R Q)ᵀ)_ℂ`. -/
theorem IsRotationalPosDef.rotationalSignIntegral_strohBlock_inr_inr {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) (i j : n) :
    rotationalSignIntegral (strohBlock T R Q) (Sum.inr i) (Sum.inr j) =
      ((Real.pi : ℂ)⁻¹ * Complex.I) * ((barnettLotheS T R Q)ᵀ).map (algebraMap ℝ ℂ) i j := by
  have hN : ∀ μ ∈ spectrum ℂ (strohBlock T R Q), μ.re ≠ 0 :=
    fun _ hμ ↦ hrot.re_ne_zero_of_mem_spectrum_strohBlock hμ
  rw [rotationalSignIntegral_apply_of_re_ne_zero hN]
  have hcongr : (fun θ : ℝ ↦ rotationalResolvent (strohBlock T R Q) θ (Sum.inr i) (Sum.inr j)) =
      fun θ : ℝ ↦
        Complex.I *
          (((strohRotatedT T R Q θ)⁻¹ * (strohRotatedR T R Q θ)ᵀ) j i : ℂ) := by
    funext θ
    rw [hrot.rotationalResolvent_strohBlock_eq θ, strohRotatedBlock_def, strohBlock_def]
    have hTθ_symm : ((strohRotatedT T R Q θ)⁻¹)ᵀ = (strohRotatedT T R Q θ)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv,
        (isSymm_strohRotatedT hrot.isSymm_left hrot.isSymm_right θ).eq]
    have hentry : (strohRotatedR T R Q θ * (strohRotatedT T R Q θ)⁻¹) i j =
        ((strohRotatedT T R Q θ)⁻¹ * (strohRotatedR T R Q θ)ᵀ) j i := by
      calc
        (strohRotatedR T R Q θ * (strohRotatedT T R Q θ)⁻¹) i j
          = ((strohRotatedR T R Q θ * (strohRotatedT T R Q θ)⁻¹)ᵀ) j i := rfl
        _ = ((strohRotatedT T R Q θ)⁻¹ * (strohRotatedR T R Q θ)ᵀ) j i := by
          rw [Matrix.transpose_mul, hTθ_symm]
    simp [hentry]
  have hint_real : IntervalIntegrable
      (fun θ : ℝ ↦ ((strohRotatedT T R Q θ)⁻¹ * (strohRotatedR T R Q θ)ᵀ) j i)
      volume 0 Real.pi := by
    have hcont : Continuous fun θ : ℝ ↦
        ((strohRotatedT T R Q θ)⁻¹ * (strohRotatedR T R Q θ)ᵀ) j i :=
      (continuous_apply_apply j i).comp
        (hrot.continuous_inv_strohRotatedT.mul
          (continuous_strohRotatedR_local T R Q).matrix_transpose)
    exact hcont.intervalIntegrable 0 Real.pi
  have hint_ofReal :
      (∫ θ in (0 : ℝ)..Real.pi,
          (((strohRotatedT T R Q θ)⁻¹ * (strohRotatedR T R Q θ)ᵀ) j i : ℂ)) =
        ((∫ θ in (0 : ℝ)..Real.pi,
          ((strohRotatedT T R Q θ)⁻¹ * (strohRotatedR T R Q θ)ᵀ) j i : ℝ) : ℂ) := by
    simpa using (Complex.ofRealCLM.intervalIntegral_comp_comm hint_real)
  rw [hcongr, intervalIntegral.integral_const_mul, hint_ofReal, ← hrot.barnettLotheS_apply j i]
  simp [Matrix.transpose_apply, mul_assoc]

private lemma toBlocks₁₁_rotationalSignIntegral_strohBlock {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    (rotationalSignIntegral (strohBlock T R Q)).toBlocks₁₁ =
      ((Real.pi : ℂ)⁻¹ * Complex.I) • (barnettLotheS T R Q).map (algebraMap ℝ ℂ) := by
  apply Matrix.ext; intro i j
  exact hrot.rotationalSignIntegral_strohBlock_inl_inl i j

private lemma toBlocks₁₂_rotationalSignIntegral_strohBlock {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    (rotationalSignIntegral (strohBlock T R Q)).toBlocks₁₂ =
      (Real.pi : ℂ)⁻¹ • (barnettLotheH T R Q).map (algebraMap ℝ ℂ) := by
  apply Matrix.ext; intro i j
  exact hrot.rotationalSignIntegral_strohBlock_inl_inr i j

private lemma toBlocks₂₂_rotationalSignIntegral_strohBlock {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    (rotationalSignIntegral (strohBlock T R Q)).toBlocks₂₂ =
      ((Real.pi : ℂ)⁻¹ * Complex.I) • ((barnettLotheS T R Q)ᵀ).map (algebraMap ℝ ℂ) := by
  apply Matrix.ext; intro i j
  exact hrot.rotationalSignIntegral_strohBlock_inr_inr i j

private lemma mul_toBlocks₁₂_cancel_left {T R Q : Matrix n n ℝ} {k : Type*}
    (hrot : IsRotationalPosDef T R Q) {X Y : Matrix n k ℂ}
    (hXY : (rotationalSignIntegral (strohBlock T R Q)).toBlocks₁₂ * X =
      (rotationalSignIntegral (strohBlock T R Q)).toBlocks₁₂ * Y) :
    X = Y := by
  rw [toBlocks₁₂_rotationalSignIntegral_strohBlock hrot] at hXY
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set Hinv := ((barnettLotheH T R Q)⁻¹).map (algebraMap ℝ ℂ)
  have hleft : ((Real.pi : ℂ) • Hinv) *
      ((Real.pi : ℂ)⁻¹ • (barnettLotheH T R Q).map (algebraMap ℝ ℂ)) = 1 := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hpi, one_smul,
      map_real_inv_mul_of_isUnit hrot.isUnit_barnettLotheH]
  calc
    X = 1 * X := (Matrix.one_mul X).symm
    _ = (((Real.pi : ℂ) • Hinv) *
          ((Real.pi : ℂ)⁻¹ • (barnettLotheH T R Q).map (algebraMap ℝ ℂ))) * X := by
      rw [hleft]
    _ = ((Real.pi : ℂ) • Hinv) *
          (((Real.pi : ℂ)⁻¹ • (barnettLotheH T R Q).map (algebraMap ℝ ℂ)) * Y) := by
      rw [Matrix.mul_assoc, hXY]
    _ = (((Real.pi : ℂ) • Hinv) *
          ((Real.pi : ℂ)⁻¹ • (barnettLotheH T R Q).map (algebraMap ℝ ℂ))) * Y :=
      (Matrix.mul_assoc _ _ _).symm
    _ = Y := by rw [hleft, Matrix.one_mul]

/-- **Barnett–Lothe orthogonality relation**: under `IsRotationalPosDef T R Q`,
`barnettLotheS T R Q * barnettLotheH T R Q + barnettLotheH T R Q * (barnettLotheS T R Q)ᵀ = 0`. -/
theorem IsRotationalPosDef.barnettLotheS_mul_barnettLotheH_add {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    barnettLotheS T R Q * barnettLotheH T R Q +
      barnettLotheH T R Q * (barnettLotheS T R Q)ᵀ = 0 := by
  set S_N := rotationalSignIntegral (strohBlock T R Q)
  have hN : ∀ μ ∈ spectrum ℂ (strohBlock T R Q), μ.re ≠ 0 :=
    fun _ hμ ↦ hrot.re_ne_zero_of_mem_spectrum_strohBlock hμ
  have hsq : S_N * S_N = 1 := rotationalSignIntegral_mul_self hN
  rw [← Matrix.fromBlocks_toBlocks S_N, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one] at hsq
  have h12 : S_N.toBlocks₁₁ * S_N.toBlocks₁₂ + S_N.toBlocks₁₂ * S_N.toBlocks₂₂ = 0 :=
    (Matrix.fromBlocks_inj.mp hsq).2.1
  rw [toBlocks₁₁_rotationalSignIntegral_strohBlock hrot,
    toBlocks₁₂_rotationalSignIntegral_strohBlock hrot,
    toBlocks₂₂_rotationalSignIntegral_strohBlock hrot,
    smul_mul_smul_comm, smul_mul_smul_comm,
    mul_comm (Real.pi : ℂ)⁻¹ ((Real.pi : ℂ)⁻¹ * Complex.I), ← smul_add,
    ← map_real_mul, ← map_real_mul, ← map_real_add] at h12
  have hpi : (Real.pi : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcoef : ((Real.pi : ℂ)⁻¹ * Complex.I) * (Real.pi : ℂ)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hpi Complex.I_ne_zero) hpi
  have hmap0 : (barnettLotheS T R Q * barnettLotheH T R Q +
      barnettLotheH T R Q * (barnettLotheS T R Q)ᵀ).map (algebraMap ℝ ℂ) = 0 :=
    (smul_eq_zero.mp h12).resolve_left hcoef
  apply Matrix.ext; intro i j
  exact Complex.ofReal_injective (by simpa using congrArg (fun M ↦ M i j) hmap0)

/-- **Skew-symmetry of `surfaceImpedanceSkew`**: under `IsRotationalPosDef T R Q`,
`(surfaceImpedanceSkew T R Q)ᵀ = -surfaceImpedanceSkew T R Q`. -/
theorem transpose_surfaceImpedanceSkew {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    (surfaceImpedanceSkew T R Q)ᵀ = -surfaceImpedanceSkew T R Q := by
  set H := barnettLotheH T R Q
  set S := barnettLotheS T R Q
  have hHdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hrot.isUnit_barnettLotheH
  have hHinv_symm : (H⁻¹)ᵀ = H⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hrot.isSymm_barnettLotheH.eq]
  have hsum : H⁻¹ * S + (H⁻¹ * S)ᵀ = 0 := by
    rw [Matrix.transpose_mul, hHinv_symm]
    calc
      H⁻¹ * S + Sᵀ * H⁻¹
        = H⁻¹ * S * (H * H⁻¹) + (H⁻¹ * H) * Sᵀ * H⁻¹ := by
          rw [Matrix.mul_nonsing_inv H hHdet, Matrix.nonsing_inv_mul H hHdet,
            Matrix.mul_one, Matrix.one_mul]
      _ = H⁻¹ * (S * H + H * Sᵀ) * H⁻¹ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by
          rw [hrot.barnettLotheS_mul_barnettLotheH_add, Matrix.mul_zero, Matrix.zero_mul]
  rw [surfaceImpedanceSkew_def]
  exact eq_neg_of_add_eq_zero_right hsum

/-- Dot-notation alias for `Matrix.transpose_surfaceImpedanceSkew`. -/
theorem IsRotationalPosDef.transpose_surfaceImpedanceSkew {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    (surfaceImpedanceSkew T R Q)ᵀ = -surfaceImpedanceSkew T R Q :=
  Matrix.transpose_surfaceImpedanceSkew hrot

/-- **Hermiticity of the surface-impedance matrix**: under `IsRotationalPosDef T R Q`,
`surfaceImpedance T R Q` is Hermitian (`Mᴴ = M`). -/
theorem IsRotationalPosDef.isHermitian_surfaceImpedance {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    (surfaceImpedance T R Q).IsHermitian := by
  rw [Matrix.IsHermitian, surfaceImpedance_eq_real_sub_I_skew, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, conjTranspose_map_real, conjTranspose_map_real,
    Matrix.transpose_smul, Matrix.transpose_nonsing_inv, hrot.isSymm_barnettLotheH.eq,
    hrot.transpose_surfaceImpedanceSkew, map_real_neg, Complex.star_def, Complex.conj_I,
    neg_smul, smul_neg, neg_neg]

private lemma toBlocks₁₂_mul_surfaceImpedance {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    (rotationalSignIntegral (strohBlock T R Q)).toBlocks₁₂ * surfaceImpedance T R Q =
      1 - (rotationalSignIntegral (strohBlock T R Q)).toBlocks₁₁ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [toBlocks₁₂_rotationalSignIntegral_strohBlock hrot,
    toBlocks₁₁_rotationalSignIntegral_strohBlock hrot, surfaceImpedance_def,
    smul_mul_assoc, ← Matrix.mul_assoc, map_real_mul_inv_of_isUnit hrot.isUnit_barnettLotheH,
    Matrix.one_mul, real_smul_complex_matrix Real.pi, smul_sub, smul_smul, inv_mul_cancel₀ hpi,
    one_smul, smul_smul]

private lemma rotationalSignIntegral_strohBlock_mul_blockCol_surfaceImpedance
    {T R Q : Matrix n n ℝ} (hrot : IsRotationalPosDef T R Q) :
    rotationalSignIntegral (strohBlock T R Q) *
      blockCol (1 : Matrix n n ℂ) (surfaceImpedance T R Q) =
        blockCol (1 : Matrix n n ℂ) (surfaceImpedance T R Q) := by
  set S_N := rotationalSignIntegral (strohBlock T R Q)
  set M := surfaceImpedance T R Q
  have hN : ∀ μ ∈ spectrum ℂ (strohBlock T R Q), μ.re ≠ 0 :=
    fun _ hμ ↦ hrot.re_ne_zero_of_mem_spectrum_strohBlock hμ
  have hsq : S_N * S_N = 1 := rotationalSignIntegral_mul_self hN
  rw [← Matrix.fromBlocks_toBlocks S_N, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one] at hsq
  have h11 : S_N.toBlocks₁₁ * S_N.toBlocks₁₁ + S_N.toBlocks₁₂ * S_N.toBlocks₂₁ = 1 :=
    (Matrix.fromBlocks_inj.mp hsq).1
  have h12 : S_N.toBlocks₁₁ * S_N.toBlocks₁₂ + S_N.toBlocks₁₂ * S_N.toBlocks₂₂ = 0 :=
    (Matrix.fromBlocks_inj.mp hsq).2.1
  have hS12M : S_N.toBlocks₁₂ * M = 1 - S_N.toBlocks₁₁ := toBlocks₁₂_mul_surfaceImpedance hrot
  have hupper : S_N.toBlocks₁₁ * 1 + S_N.toBlocks₁₂ * M = 1 := by
    rw [Matrix.mul_one, hS12M, add_sub_cancel]
  have hlower : S_N.toBlocks₂₁ * 1 + S_N.toBlocks₂₂ * M = M := by
    rw [Matrix.mul_one]
    apply mul_toBlocks₁₂_cancel_left hrot
    have h21 : S_N.toBlocks₁₂ * S_N.toBlocks₂₁ = 1 - S_N.toBlocks₁₁ * S_N.toBlocks₁₁ :=
      eq_sub_of_add_eq' h11
    have h22 : S_N.toBlocks₁₂ * S_N.toBlocks₂₂ = -(S_N.toBlocks₁₁ * S_N.toBlocks₁₂) :=
      eq_neg_of_add_eq_zero_right h12
    calc
      S_N.toBlocks₁₂ * (S_N.toBlocks₂₁ + S_N.toBlocks₂₂ * M)
        = S_N.toBlocks₁₂ * S_N.toBlocks₂₁ + (S_N.toBlocks₁₂ * S_N.toBlocks₂₂) * M := by
          rw [Matrix.mul_add, Matrix.mul_assoc]
      _ = (1 - S_N.toBlocks₁₁ * S_N.toBlocks₁₁) -
            S_N.toBlocks₁₁ * (S_N.toBlocks₁₂ * M) := by
          rw [h21, h22, Matrix.neg_mul, Matrix.mul_assoc]
          abel
      _ = (1 - S_N.toBlocks₁₁ * S_N.toBlocks₁₁) -
            S_N.toBlocks₁₁ * (1 - S_N.toBlocks₁₁) := by rw [hS12M]
      _ = 1 - S_N.toBlocks₁₁ := by
          rw [Matrix.mul_sub, Matrix.mul_one, sub_sub_sub_cancel_right]
      _ = S_N.toBlocks₁₂ * M := hS12M.symm
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks S_N]
  rw [fromBlocks_mul_blockCol, hupper, hlower]

private lemma eq_surfaceImpedance_mul_of_rotationalSignIntegral_mul_blockCol_eq
    {T R Q : Matrix n n ℝ} {k : Type*} (hrot : IsRotationalPosDef T R Q)
    {W₁ W₂ : Matrix n k ℂ}
    (hW : rotationalSignIntegral (strohBlock T R Q) * blockCol W₁ W₂ = blockCol W₁ W₂) :
    W₂ = surfaceImpedance T R Q * W₁ := by
  set S_N := rotationalSignIntegral (strohBlock T R Q)
  conv_lhs at hW => rw [← Matrix.fromBlocks_toBlocks S_N]
  rw [fromBlocks_mul_blockCol, blockCol_eq_iff] at hW
  have hupper : S_N.toBlocks₁₂ * W₂ = (1 - S_N.toBlocks₁₁) * W₁ := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    exact eq_sub_of_add_eq' hW.1
  rw [← toBlocks₁₂_mul_surfaceImpedance hrot, Matrix.mul_assoc] at hupper
  exact mul_toBlocks₁₂_cancel_left hrot hupper

private lemma strohBlock_mul_blockCol_surfaceImpedance {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    strohBlock T R Q * blockCol (1 : Matrix n n ℂ) (surfaceImpedance T R Q) =
      blockCol (1 : Matrix n n ℂ) (surfaceImpedance T R Q) * surfaceDecayGenerator T R Q ∧
    surfaceImpedance T R Q * surfaceDecayGenerator T R Q =
      (Q - R * T⁻¹ * Rᵀ).map (algebraMap ℝ ℂ) +
        Complex.I • (R * T⁻¹).map (algebraMap ℝ ℂ) * surfaceImpedance T R Q := by
  set N := strohBlock T R Q
  set M := surfaceImpedance T R Q
  set E := surfaceDecayGenerator T R Q
  set V := blockCol (1 : Matrix n n ℂ) M
  have hN : ∀ μ ∈ spectrum ℂ N, μ.re ≠ 0 :=
    fun _ hμ ↦ hrot.re_ne_zero_of_mem_spectrum_strohBlock hμ
  have hSV : rotationalSignIntegral N * V = V :=
    rotationalSignIntegral_strohBlock_mul_blockCol_surfaceImpedance hrot
  have hSNV : rotationalSignIntegral N * (N * V) = N * V := by
    rw [← Matrix.mul_assoc, (commute_rotationalSignIntegral hN).eq, Matrix.mul_assoc, hSV]
  have hNV_blocks : N * V =
      blockCol E ((Q - R * T⁻¹ * Rᵀ).map (algebraMap ℝ ℂ) +
        Complex.I • (R * T⁻¹).map (algebraMap ℝ ℂ) * M) := by
    simp only [N, V, strohBlock_def, fromBlocks_mul_blockCol, Matrix.mul_one]
    congr 1
    simp only [E, M, surfaceDecayGenerator_def]
    rw [Matrix.mul_add, Matrix.mul_smul, ← map_real_mul, add_comm]
  rw [hNV_blocks] at hSNV
  have hME := eq_surfaceImpedance_mul_of_rotationalSignIntegral_mul_blockCol_eq hrot hSNV
  refine ⟨?_, hME.symm⟩
  rw [hNV_blocks, hME, blockCol_mul, Matrix.one_mul]

/-- **Open right-half-plane spectrum of `surfaceDecayGenerator`**: under
`IsRotationalPosDef T R Q`, every eigenvalue of `surfaceDecayGenerator T R Q` has strictly
positive real part. -/
theorem IsRotationalPosDef.re_pos_of_mem_spectrum_surfaceDecayGenerator {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    ∀ μ ∈ spectrum ℂ (surfaceDecayGenerator T R Q), 0 < μ.re := by
  let L : Matrix n (n ⊕ n) ℂ :=
    Matrix.of fun i c ↦ Sum.casesOn c (fun j ↦ (1 : Matrix n n ℂ) i j) (fun _ ↦ 0)
  have hLV : L * blockCol (1 : Matrix n n ℂ) (surfaceImpedance T R Q) = 1 := by
    apply Matrix.ext; intro i j
    have hmul1 : ∑ x : n, (1 : Matrix n n ℂ) i x * (1 : Matrix n n ℂ) x j =
        (1 : Matrix n n ℂ) i j := by
      rw [← Matrix.mul_apply, Matrix.mul_one]
    simpa [L, blockCol, Matrix.mul_apply, Fintype.sum_sum_type] using hmul1
  exact re_pos_of_rotationalSignIntegral_mul_eq_of_mul_eq_one hLV
    (strohBlock_mul_blockCol_surfaceImpedance hrot).1
    (fun _ hμ ↦ hrot.re_ne_zero_of_mem_spectrum_strohBlock hμ)
    (rotationalSignIntegral_strohBlock_mul_blockCol_surfaceImpedance hrot)

/-- **Algebraic Riccati equation for `surfaceImpedance`**: under `IsRotationalPosDef T R Q`,
`surfaceImpedance T R Q` satisfies
`(M - i • R_ℂ) * (T⁻¹)_ℂ * (M + i • (Rᵀ)_ℂ) - Q_ℂ = 0`. -/
theorem IsRotationalPosDef.riccati_eq_surfaceImpedance {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    (surfaceImpedance T R Q - Complex.I • R.map (algebraMap ℝ ℂ)) *
        (T⁻¹).map (algebraMap ℝ ℂ) *
        (surfaceImpedance T R Q + Complex.I • (Rᵀ).map (algebraMap ℝ ℂ)) -
      Q.map (algebraMap ℝ ℂ) = 0 := by
  set M := surfaceImpedance T R Q
  have hME := (strohBlock_mul_blockCol_surfaceImpedance hrot).2
  have hterm : (Complex.I • R.map (algebraMap ℝ ℂ)) * surfaceDecayGenerator T R Q =
      Complex.I • (R * T⁻¹).map (algebraMap ℝ ℂ) * M -
        (R * T⁻¹ * Rᵀ).map (algebraMap ℝ ℂ) := by
    rw [surfaceDecayGenerator_def, smul_mul_assoc, Matrix.mul_add, Matrix.mul_add,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_real_mul R T⁻¹, Matrix.mul_smul, smul_add,
      smul_smul, Complex.I_mul_I, neg_one_smul, ← map_real_mul (R * T⁻¹) Rᵀ, smul_mul_assoc,
      sub_eq_add_neg]
  rw [Matrix.mul_assoc, ← surfaceDecayGenerator_def, Matrix.sub_mul, hME, hterm,
    map_real_sub Q (R * T⁻¹ * Rᵀ)]
  abel

/-- **Quadratic matrix equation for `surfaceDecayGenerator`**: under `IsRotationalPosDef T R Q`,
`surfaceDecayGenerator T R Q` satisfies
`T_ℂ * E ^ 2 - i • (R + Rᵀ)_ℂ * E - Q_ℂ = 0`. -/
theorem IsRotationalPosDef.quadratic_eq_surfaceDecayGenerator {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    T.map (algebraMap ℝ ℂ) * surfaceDecayGenerator T R Q ^ 2 -
        Complex.I • (R + Rᵀ).map (algebraMap ℝ ℂ) * surfaceDecayGenerator T R Q -
      Q.map (algebraMap ℝ ℂ) = 0 := by
  set E := surfaceDecayGenerator T R Q
  have hric := hrot.riccati_eq_surfaceImpedance
  rw [Matrix.mul_assoc, ← surfaceDecayGenerator_def,
    surfaceImpedance_eq_mul_surfaceDecayGenerator hrot.posDef_left] at hric
  have hsub : T.map (algebraMap ℝ ℂ) * E - Complex.I • (Rᵀ).map (algebraMap ℝ ℂ) -
      Complex.I • R.map (algebraMap ℝ ℂ) =
        T.map (algebraMap ℝ ℂ) * E - Complex.I • (R + Rᵀ).map (algebraMap ℝ ℂ) := by
    rw [map_real_add, smul_add, sub_sub, add_comm (Complex.I • (Rᵀ).map _)]
  rw [hsub, Matrix.sub_mul, Matrix.mul_assoc, ← sq] at hric
  exact hric

/-- **Uniqueness for the algebraic Riccati equation** (without assuming `M.IsHermitian` a priori):
under `IsRotationalPosDef T R Q`, any complex matrix `M` whose associated generator
`(T⁻¹)_ℂ * (M + i • (Rᵀ)_ℂ)` has spectrum in `{Re > 0}` and which solves the algebraic Riccati
equation equals `surfaceImpedance T R Q`. -/
theorem IsRotationalPosDef.eq_surfaceImpedance_of_riccati_eq {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) {M : Matrix n n ℂ}
    (hspec : ∀ μ ∈ spectrum ℂ
        ((T⁻¹).map (algebraMap ℝ ℂ) * (M + Complex.I • (Rᵀ).map (algebraMap ℝ ℂ))),
      0 < μ.re)
    (hric : (M - Complex.I • R.map (algebraMap ℝ ℂ)) * (T⁻¹).map (algebraMap ℝ ℂ) *
        (M + Complex.I • (Rᵀ).map (algebraMap ℝ ℂ)) - Q.map (algebraMap ℝ ℂ) = 0) :
    M = surfaceImpedance T R Q := by
  set E' := (T⁻¹).map (algebraMap ℝ ℂ) * (M + Complex.I • (Rᵀ).map (algebraMap ℝ ℂ))
  have hME' : M * E' = (Q - R * T⁻¹ * Rᵀ).map (algebraMap ℝ ℂ) +
      Complex.I • (R * T⁻¹).map (algebraMap ℝ ℂ) * M := by
    have hprod : (M - Complex.I • R.map (algebraMap ℝ ℂ)) * E' = Q.map (algebraMap ℝ ℂ) := by
      rw [Matrix.mul_assoc] at hric
      exact sub_eq_zero.mp hric
    have h1 : M * E' = Q.map (algebraMap ℝ ℂ) +
        (Complex.I • R.map (algebraMap ℝ ℂ)) * E' := by
      rw [Matrix.sub_mul] at hprod
      exact sub_eq_iff_eq_add.mp hprod
    have hterm : (Complex.I • R.map (algebraMap ℝ ℂ)) * E' =
        Complex.I • (R * T⁻¹).map (algebraMap ℝ ℂ) * M -
          (R * T⁻¹ * Rᵀ).map (algebraMap ℝ ℂ) := by
      simp only [E']
      rw [smul_mul_assoc, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← map_real_mul R T⁻¹, Matrix.mul_smul, smul_add, smul_smul, Complex.I_mul_I,
        neg_one_smul, ← map_real_mul (R * T⁻¹) Rᵀ, smul_mul_assoc, sub_eq_add_neg]
    rw [h1, hterm, map_real_sub Q (R * T⁻¹ * Rᵀ)]
    abel
  have hinter : strohBlock T R Q * blockCol (1 : Matrix n n ℂ) M =
      blockCol (1 : Matrix n n ℂ) M * E' := by
    rw [strohBlock_def, fromBlocks_mul_blockCol, blockCol_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul, hME']
    congr 1
    simp only [E']
    rw [Matrix.mul_add, Matrix.mul_smul, ← map_real_mul T⁻¹ Rᵀ, add_comm]
  have hSV : rotationalSignIntegral (strohBlock T R Q) * blockCol (1 : Matrix n n ℂ) M =
      blockCol (1 : Matrix n n ℂ) M :=
    rotationalSignIntegral_mul_eq_of_re_pos hinter
      (fun _ hμ ↦ hrot.re_ne_zero_of_mem_spectrum_strohBlock hμ) hspec
  have hM := eq_surfaceImpedance_mul_of_rotationalSignIntegral_mul_blockCol_eq hrot hSV
  rwa [Matrix.mul_one] at hM

/-- **Existence and uniqueness for the algebraic Riccati equation**: under
`IsRotationalPosDef T R Q`, `surfaceImpedance T R Q` is the unique matrix `M : Matrix n n ℂ` with
right-half-plane generator solving the algebraic Riccati equation. -/
theorem IsRotationalPosDef.existsUnique_riccati_eq {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    ∃! M : Matrix n n ℂ,
      (∀ μ ∈ spectrum ℂ
          ((T⁻¹).map (algebraMap ℝ ℂ) * (M + Complex.I • (Rᵀ).map (algebraMap ℝ ℂ))),
        0 < μ.re) ∧
        (M - Complex.I • R.map (algebraMap ℝ ℂ)) * (T⁻¹).map (algebraMap ℝ ℂ) *
          (M + Complex.I • (Rᵀ).map (algebraMap ℝ ℂ)) - Q.map (algebraMap ℝ ℂ) = 0 :=
  ⟨surfaceImpedance T R Q,
    ⟨by simpa only [← surfaceDecayGenerator_def] using
        hrot.re_pos_of_mem_spectrum_surfaceDecayGenerator,
      hrot.riccati_eq_surfaceImpedance⟩,
    fun _ hM ↦ hrot.eq_surfaceImpedance_of_riccati_eq hM.1 hM.2⟩

/-- **Uniqueness for the quadratic matrix equation**: under `IsRotationalPosDef T R Q`, any
complex matrix `E` with spectrum in `{Re > 0}` satisfying
`T_ℂ * E ^ 2 - i • (R + Rᵀ)_ℂ * E - Q_ℂ = 0` equals `surfaceDecayGenerator T R Q`. -/
theorem IsRotationalPosDef.eq_surfaceDecayGenerator_of_quadratic_eq {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) {E : Matrix n n ℂ}
    (hspec : ∀ μ ∈ spectrum ℂ E, 0 < μ.re)
    (hquad : T.map (algebraMap ℝ ℂ) * E ^ 2 -
        Complex.I • (R + Rᵀ).map (algebraMap ℝ ℂ) * E - Q.map (algebraMap ℝ ℂ) = 0) :
    E = surfaceDecayGenerator T R Q := by
  set M' := T.map (algebraMap ℝ ℂ) * E - Complex.I • (Rᵀ).map (algebraMap ℝ ℂ)
  have hE'_eq :
      (T⁻¹).map (algebraMap ℝ ℂ) * (M' + Complex.I • (Rᵀ).map (algebraMap ℝ ℂ)) = E := by
    simp only [M', sub_add_cancel]
    rw [← Matrix.mul_assoc, map_real_inv_mul_of_isUnit hrot.isUnit_left, Matrix.one_mul]
  have hric : (M' - Complex.I • R.map (algebraMap ℝ ℂ)) * (T⁻¹).map (algebraMap ℝ ℂ) *
      (M' + Complex.I • (Rᵀ).map (algebraMap ℝ ℂ)) - Q.map (algebraMap ℝ ℂ) = 0 := by
    rw [Matrix.mul_assoc, hE'_eq]
    have hsub : M' - Complex.I • R.map (algebraMap ℝ ℂ) =
        T.map (algebraMap ℝ ℂ) * E - Complex.I • (R + Rᵀ).map (algebraMap ℝ ℂ) := by
      simp only [M']
      rw [map_real_add, smul_add, sub_sub, add_comm (Complex.I • (Rᵀ).map _)]
    rw [hsub, Matrix.sub_mul, Matrix.mul_assoc, ← sq]
    exact hquad
  have hM'_eq : M' = surfaceImpedance T R Q :=
    hrot.eq_surfaceImpedance_of_riccati_eq (by rwa [hE'_eq]) hric
  rw [← hE'_eq, hM'_eq, ← surfaceDecayGenerator_def]

/-- **Existence and uniqueness for the quadratic matrix equation**: under
`IsRotationalPosDef T R Q`, `surfaceDecayGenerator T R Q` is the unique matrix `E : Matrix n n ℂ`
with spectrum in `{Re > 0}` solving `T_ℂ * E ^ 2 - i • (R + Rᵀ)_ℂ * E - Q_ℂ = 0`. -/
theorem IsRotationalPosDef.existsUnique_quadratic_eq {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    ∃! E : Matrix n n ℂ,
      (∀ μ ∈ spectrum ℂ E, 0 < μ.re) ∧
        T.map (algebraMap ℝ ℂ) * E ^ 2 -
          Complex.I • (R + Rᵀ).map (algebraMap ℝ ℂ) * E - Q.map (algebraMap ℝ ℂ) = 0 :=
  ⟨surfaceDecayGenerator T R Q,
    ⟨hrot.re_pos_of_mem_spectrum_surfaceDecayGenerator,
      hrot.quadratic_eq_surfaceDecayGenerator⟩,
    fun _ hE ↦ hrot.eq_surfaceDecayGenerator_of_quadratic_eq hE.1 hE.2⟩

end FixedTriple

section ParametricContinuity

private lemma continuous_map_ofReal (m n : Type*) :
    Continuous fun A : Matrix m n ℝ ↦ A.map (algebraMap ℝ ℂ) := by
  apply continuous_matrix fun i j ↦ ?_
  change Continuous fun A : Matrix m n ℝ ↦ ((A i j : ℝ) : ℂ)
  exact Complex.continuous_ofReal.comp (continuous_apply_apply i j)

/-- **Parametric continuity of `surfaceImpedance`**: if `p ↦ (T p, R p, Q p)` is continuous
at `p₀` and `IsRotationalPosDef (T p₀) (R p₀) (Q p₀)` holds, then
`p ↦ surfaceImpedance (T p) (R p) (Q p)` is continuous at `p₀`. -/
theorem continuousAt_surfaceImpedance {P n : Type*} [TopologicalSpace P]
    [Fintype n] [DecidableEq n] {T R Q : P → Matrix n n ℝ} {p₀ : P}
    (hrot₀ : IsRotationalPosDef (T p₀) (R p₀) (Q p₀))
    (hT : ContinuousAt T p₀) (hR : ContinuousAt R p₀) (hQ : ContinuousAt Q p₀) :
    ContinuousAt (fun p ↦ surfaceImpedance (T p) (R p) (Q p)) p₀ := by
  have hH_inv : ContinuousAt (fun p ↦ (barnettLotheH (T p) (R p) (Q p))⁻¹) p₀ :=
    (hrot₀.continuousAt_barnettLotheH hT hR hQ).matrix_inv
      hrot₀.posDef_barnettLotheH.det_pos.ne'
  have hH_map : ContinuousAt
      (fun p ↦ ((barnettLotheH (T p) (R p) (Q p))⁻¹).map (algebraMap ℝ ℂ)) p₀ :=
    (continuous_map_ofReal n n).continuousAt.comp hH_inv
  have hS_map : ContinuousAt
      (fun p ↦ (barnettLotheS (T p) (R p) (Q p)).map (algebraMap ℝ ℂ)) p₀ :=
    (continuous_map_ofReal n n).continuousAt.comp (hrot₀.continuousAt_barnettLotheS hT hR hQ)
  have hfun : (fun p ↦ surfaceImpedance (T p) (R p) (Q p)) =
      fun p ↦ ((barnettLotheH (T p) (R p) (Q p))⁻¹).map (algebraMap ℝ ℂ) *
        (Real.pi • (1 : Matrix n n ℂ) -
          Complex.I • (barnettLotheS (T p) (R p) (Q p)).map (algebraMap ℝ ℂ)) :=
    funext fun p ↦ surfaceImpedance_def (T p) (R p) (Q p)
  rw [hfun]
  exact hH_map.mul (continuousAt_const.sub (hS_map.const_smul Complex.I))

/-- **Parametric continuity of `surfaceDecayGenerator`**: if `p ↦ (T p, R p, Q p)` is continuous
at `p₀` and `IsRotationalPosDef (T p₀) (R p₀) (Q p₀)` holds, then
`p ↦ surfaceDecayGenerator (T p) (R p) (Q p)` is continuous at `p₀`. -/
theorem continuousAt_surfaceDecayGenerator {P n : Type*} [TopologicalSpace P]
    [Fintype n] [DecidableEq n] {T R Q : P → Matrix n n ℝ} {p₀ : P}
    (hrot₀ : IsRotationalPosDef (T p₀) (R p₀) (Q p₀))
    (hT : ContinuousAt T p₀) (hR : ContinuousAt R p₀) (hQ : ContinuousAt Q p₀) :
    ContinuousAt (fun p ↦ surfaceDecayGenerator (T p) (R p) (Q p)) p₀ := by
  have hT_inv : ContinuousAt (fun p ↦ (T p)⁻¹) p₀ :=
    hT.matrix_inv hrot₀.posDef_left.det_pos.ne'
  have hT_map : ContinuousAt (fun p ↦ ((T p)⁻¹).map (algebraMap ℝ ℂ)) p₀ :=
    (continuous_map_ofReal n n).continuousAt.comp hT_inv
  have hRtr_map : ContinuousAt (fun p ↦ ((R p)ᵀ).map (algebraMap ℝ ℂ)) p₀ :=
    (continuous_map_ofReal n n).continuousAt.comp
      (continuous_id.matrix_transpose.continuousAt.comp hR)
  have hM : ContinuousAt (fun p ↦ surfaceImpedance (T p) (R p) (Q p)) p₀ :=
    continuousAt_surfaceImpedance hrot₀ hT hR hQ
  have hfun : (fun p ↦ surfaceDecayGenerator (T p) (R p) (Q p)) =
      fun p ↦ ((T p)⁻¹).map (algebraMap ℝ ℂ) *
        (surfaceImpedance (T p) (R p) (Q p) + Complex.I • ((R p)ᵀ).map (algebraMap ℝ ℂ)) :=
    funext fun p ↦ surfaceDecayGenerator_def (T p) (R p) (Q p)
  rw [hfun]
  exact hT_map.mul (hM.add (hRtr_map.const_smul Complex.I))

end ParametricContinuity

end FuMielke

/-! ### 3. Half-Space Exponential ODE Solution and Exponential Norm Decay -/

section HalfSpaceODE

private lemma real_smul_vec {n : Type*} (r : ℝ) (v : n → ℂ) : r • v = (r : ℂ) • v := by
  ext i
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma mem_spectrum_of_mulVec_eq_smul_local {M : Matrix n n ℂ} {μ : ℂ} {v : n → ℂ}
    (hv : v ≠ 0) (hMv : M *ᵥ v = μ • v) : μ ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMv, sub_self]⟩

private lemma exists_eigenvector_of_mem_spectrum_local {M : Matrix n n ℂ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ M) : ∃ v : n → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not] at hμ
  obtain ⟨v, hv, hsub⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
  exact ⟨v, hv, hsub.symm⟩

/-- **Spectral mapping theorem for the complex matrix exponential**: for any `A : Matrix n n ℂ`,
`spectrum ℂ (NormedSpace.exp A) = NormedSpace.exp '' spectrum ℂ A`. -/
@[simp, grind =]
theorem spectrum_exp_complex (A : Matrix n n ℂ) :
    spectrum ℂ (NormedSpace.exp A) = NormedSpace.exp '' spectrum ℂ A := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let ψ : Matrix n n ℂ ≃ₐ[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv
  have hψ_cont : Continuous ψ := by
    refine AddMonoidHomClass.continuous_of_bound ψ 1 fun M ↦ ?_
    rw [one_mul, ← Matrix.l2_opNorm_toEuclideanCLM]
    rfl
  have hψ_exp : ψ (NormedSpace.exp A) = NormedSpace.exp (ψ A) :=
    NormedSpace.map_exp ψ.toAlgHom hψ_cont A
  rw [← AlgEquiv.spectrum_eq ψ (NormedSpace.exp A), hψ_exp,
    ContinuousLinearMap.spectrum_exp, AlgEquiv.spectrum_eq ψ A]

/-- **Exponential norm decay for open right-half-plane complex matrices**: if every eigenvalue of
`E : Matrix n n ℂ` satisfies `0 < μ.re`, there exist `C > 0` and `α > 0` such that
`‖NormedSpace.exp ((-x) • E)‖ ≤ C * Real.exp (-α * x)` for all `x ≥ 0` in the `ℓ²` operator
norm. -/
theorem exists_norm_exp_neg_smul_le_of_re_pos {E : Matrix n n ℂ}
    (hE : ∀ μ ∈ spectrum ℂ E, 0 < μ.re) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ x : ℝ, 0 ≤ x → ‖NormedSpace.exp ((-x) • E)‖ ≤ C * Real.exp (-α * x) := by
  by_cases hn : Nonempty n
  · let : Nonempty n := hn
    let : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
    obtain ⟨μ₀, hμ₀_mem, hμ₀_min⟩ :=
      (spectrum.isCompact E).exists_isMinOn (spectrum.nonempty E)
        Complex.continuous_re.continuousOn
    have hμ₀_pos : 0 < μ₀.re := hE μ₀ hμ₀_mem
    set α : ℝ := μ₀.re / 2
    have hα : 0 < α := half_pos hμ₀_pos
    have hα_eq : 2 * α = μ₀.re := by dsimp [α]; ring
    set X : Matrix n n ℂ := (α : ℂ) • (1 : Matrix n n ℂ) - E
    have hX_spec : ∀ ν ∈ spectrum ℂ X, ν.re < 0 := by
      intro ν hν
      obtain ⟨v, hv, hXv⟩ := exists_eigenvector_of_mem_spectrum_local hν
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at hXv
      have hEv : E *ᵥ v = ((α : ℂ) - ν) • v := by
        rw [sub_smul]; exact eq_sub_of_add_eq' hXv.symm
      have hmem : (α : ℂ) - ν ∈ spectrum ℂ E := mem_spectrum_of_mulVec_eq_smul_local hv hEv
      have hmin : μ₀.re ≤ ((α : ℂ) - ν).re := hμ₀_min hmem
      simp only [Complex.sub_re, Complex.ofReal_re] at hmin
      linarith
    set Y : Matrix n n ℂ := NormedSpace.exp X
    have hY_rad : spectralRadius ℂ Y < (1 : ℝ≥0) := by
      refine spectrum.spectralRadius_lt_of_forall_lt Y fun z hz ↦ ?_
      rw [spectrum_exp_complex X] at hz
      obtain ⟨ν, hν, rfl⟩ := hz
      rw [← Complex.exp_eq_exp_ℂ, ← NNReal.coe_lt_coe, NNReal.coe_one, coe_nnNorm,
        Complex.norm_exp]
      exact Real.exp_lt_one_iff.mpr (hX_spec ν hν)
    have htend := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius Y
    have hev := htend.eventually (gt_mem_nhds hY_rad)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    let N₁ : ℕ := max N₀ 1
    have htail : ∀ m ≥ N₁, ‖Y ^ m‖ ≤ 1 := by
      intro m hm
      have hm_pos : 0 < (m : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hm))
      have hlt : ENNReal.ofReal (‖Y ^ m‖ ^ (1 / (m : ℝ))) < ENNReal.ofReal 1 := by
        simpa using hN₀ m ((le_max_left N₀ 1).trans hm)
      have hlt_real : ‖Y ^ m‖ ^ (1 / (m : ℝ)) < 1 :=
        (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hlt
      by_contra hnot
      have h1lt : 1 < ‖Y ^ m‖ := not_le.mp hnot
      have h1lt_pow : 1 < ‖Y ^ m‖ ^ (1 / (m : ℝ)) :=
        Real.one_lt_rpow h1lt (by positivity : (0 : ℝ) < 1 / (m : ℝ))
      linarith
    let S : Finset ℝ := (Finset.range N₁).image fun m : ℕ ↦ ‖Y ^ m‖
    have hN₁_pos : 0 < N₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1)
    have hS_ne : S.Nonempty :=
      ⟨‖Y ^ 0‖, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hN₁_pos)⟩
    let M₀ : ℝ := max 1 (S.sup' hS_ne id)
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hpow_le : ∀ m : ℕ, ‖NormedSpace.exp X ^ m‖ ≤ M₀ := by
      intro m
      by_cases hm : m < N₁
      · exact (Finset.le_sup' (f := id)
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hm))).trans
          (le_max_right (1 : ℝ) (S.sup' hS_ne id))
      · exact (htail m (not_lt.mp hm)).trans (le_max_left (1 : ℝ) (S.sup' hS_ne id))
    let C : ℝ := M₀ * Real.exp ‖X‖
    have hC_pos : 0 < C := mul_pos hM₀_pos (Real.exp_pos _)
    refine ⟨C, α, hC_pos, hα, fun x hx ↦ ?_⟩
    have hboundX : ‖NormedSpace.exp ((x : ℂ) • X)‖ ≤ C :=
      TauCeti.norm_exp_smul_le_mul_exp_norm_of_norm_exp_pow_le
        Matrix.l2_opNorm_one_le hpow_le hx
    have hsplit : ((-x) • E : Matrix n n ℂ) =
        ((-α * x : ℝ) • (1 : Matrix n n ℂ)) + (x : ℂ) • X := by
      simp only [X, real_smul_complex_matrix, smul_sub, smul_smul]
      apply Matrix.ext; intro i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.ofReal_mul,
        Complex.ofReal_neg, smul_eq_mul]
      ring
    have hcomm : Commute ((-α * x : ℝ) • (1 : Matrix n n ℂ)) ((x : ℂ) • X) :=
      (Commute.one_left _).smul_left _
    rw [hsplit, NormedSpace.exp_add_of_commute hcomm, NormedSpace.exp_real_smul_one,
      smul_mul_assoc, Matrix.one_mul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      mul_comm (Real.exp (-α * x))]
    exact mul_le_mul_of_nonneg_right hboundX (Real.exp_nonneg _)
  · have : IsEmpty n := not_nonempty_iff.mp hn
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun x _ ↦ ?_⟩
    have hzero : NormedSpace.exp ((-x) • E) = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero, one_mul]
    exact Real.exp_nonneg _

/-- If every eigenvalue of `E : Matrix n n ℂ` satisfies `0 < μ.re`, then
`NormedSpace.exp ((-x) • E) → 0` as `x → +∞`. -/
theorem tendsto_exp_neg_smul_atTop_zero {E : Matrix n n ℂ}
    (hE : ∀ μ ∈ spectrum ℂ E, 0 < μ.re) :
    Tendsto (fun x : ℝ ↦ NormedSpace.exp ((-x) • E)) atTop (𝓝 0) := by
  obtain ⟨C, α, _, hα, hdecay⟩ := exists_norm_exp_neg_smul_le_of_re_pos hE
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  refine squeeze_zero_norm' (a := fun x : ℝ ↦ C * Real.exp (-α * x)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (Matrix.norm_apply_le_l2_opNorm (NormedSpace.exp ((-x) • E)) i j).trans (hdecay x hx)
  · have harg : Tendsto (fun x : ℝ ↦ -α * x) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul C

/-- If every eigenvalue of `E : Matrix n n ℂ` satisfies `0 < μ.re` and `0 < k`, then for every
initial vector `y₀ : n → ℂ`, `NormedSpace.exp ((-k * x) • E) *ᵥ y₀ → 0` as `x → +∞`. -/
theorem tendsto_exp_neg_mul_smul_mulVec_atTop_zero {E : Matrix n n ℂ}
    (hE : ∀ μ ∈ spectrum ℂ E, 0 < μ.re) {k : ℝ} (hk : 0 < k) (y₀ : n → ℂ) :
    Tendsto (fun x : ℝ ↦ NormedSpace.exp ((-k * x) • E) *ᵥ y₀) atTop (𝓝 0) := by
  have hscale : Tendsto (fun x : ℝ ↦ k * x) atTop atTop :=
    tendsto_id.const_mul_atTop hk
  have hexp : Tendsto (fun x : ℝ ↦ NormedSpace.exp ((-k * x) • E)) atTop (𝓝 0) := by
    refine ((tendsto_exp_neg_smul_atTop_zero hE).comp hscale).congr fun x ↦ ?_
    dsimp only [Function.comp_apply]
    rw [neg_mul]
  have hcont : Continuous (fun M : Matrix n n ℂ ↦ M *ᵥ y₀) :=
    continuous_id.matrix_mulVec continuous_const
  have hmul := (hcont.tendsto (0 : Matrix n n ℂ)).comp hexp
  rw [Matrix.zero_mulVec] at hmul
  exact hmul.congr fun _ ↦ rfl

private def mulVecConstCLM (y₀ : n → ℂ) : Matrix n n ℂ →L[ℝ] (n → ℂ) where
  toFun M := M *ᵥ y₀
  map_add' M N := Matrix.add_mulVec M N y₀
  map_smul' c M := Matrix.smul_mulVec c M y₀
  cont := continuous_id.matrix_mulVec continuous_const

/-- First derivative `HasDerivAt` for the half-space exponential trajectory
`x ↦ NormedSpace.exp ((-k * x) • E) *ᵥ y₀`. -/
theorem hasDerivAt_exp_neg_mul_smul_mulVec (E : Matrix n n ℂ) (k : ℝ) (y₀ : n → ℂ) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-k * s) • E) *ᵥ y₀)
      ((-k) • (E *ᵥ (NormedSpace.exp ((-k * x) • E) *ᵥ y₀))) x := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hlin : HasDerivAt (fun s : ℝ ↦ -k * s) (-k) x := by
    simpa using (hasDerivAt_id x).const_mul (-k)
  have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • E))
      (E * NormedSpace.exp ((-k * x) • E)) (-k * x) :=
    hasDerivAt_exp_smul_const' E (-k * x)
  have hcomp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-k * s) • E))
      ((-k) • (E * NormedSpace.exp ((-k * x) • E))) x :=
    hexp.scomp x hlin
  refine ((mulVecConstCLM y₀).hasFDerivAt.comp_hasDerivAt x hcomp).congr_deriv ?_
  change (mulVecConstCLM y₀) ((-k) • (E * NormedSpace.exp ((-k * x) • E))) =
    (-k) • (E *ᵥ (NormedSpace.exp ((-k * x) • E) *ᵥ y₀))
  rw [map_smul]
  dsimp only [mulVecConstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  rw [Matrix.mulVec_mulVec]

/-- First `deriv` identity for `y x = NormedSpace.exp ((-k * x) • E) *ᵥ y₀`:
`deriv y x = (-k) • (E *ᵥ y x)`. -/
theorem deriv_exp_neg_mul_smul_mulVec (E : Matrix n n ℂ) (k : ℝ) (y₀ : n → ℂ) (x : ℝ) :
    deriv (fun s : ℝ ↦ NormedSpace.exp ((-k * s) • E) *ᵥ y₀) x =
      (-k) • (E *ᵥ (NormedSpace.exp ((-k * x) • E) *ᵥ y₀)) :=
  (hasDerivAt_exp_neg_mul_smul_mulVec E k y₀ x).deriv

/-- Second `deriv` identity for `y x = NormedSpace.exp ((-k * x) • E) *ᵥ y₀`:
`deriv (deriv y) x = (k ^ 2) • ((E ^ 2) *ᵥ y x)`. -/
theorem deriv_deriv_exp_neg_mul_smul_mulVec (E : Matrix n n ℂ) (k : ℝ) (y₀ : n → ℂ) (x : ℝ) :
    deriv (deriv fun s : ℝ ↦ NormedSpace.exp ((-k * s) • E) *ᵥ y₀) x =
      (k ^ 2) • ((E ^ 2) *ᵥ (NormedSpace.exp ((-k * x) • E) *ᵥ y₀)) := by
  set y : ℝ → n → ℂ := fun s ↦ NormedSpace.exp ((-k * s) • E) *ᵥ y₀
  have hdy : deriv y = fun s ↦ (-k) • (E *ᵥ y s) :=
    funext fun s ↦ deriv_exp_neg_mul_smul_mulVec E k y₀ s
  rw [hdy]
  let L : (n → ℂ) →L[ℝ] (n → ℂ) :=
    { toFun := fun v ↦ (-k) • (E *ᵥ v)
      map_add' := fun u v ↦ by rw [Matrix.mulVec_add, smul_add]
      map_smul' := fun r v ↦ by rw [Matrix.mulVec_smul, smul_comm (-k) r, RingHom.id_apply]
      cont := (continuous_const.matrix_mulVec continuous_id).const_smul (-k) }
  have h2 : HasDerivAt (fun s : ℝ ↦ L (y s)) (L ((-k) • (E *ᵥ y x))) x :=
    L.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_exp_neg_mul_smul_mulVec E k y₀ x)
  refine h2.deriv.trans ?_
  change (-k) • (E *ᵥ ((-k) • (E *ᵥ y x))) = (k ^ 2) • ((E ^ 2) *ᵥ y x)
  rw [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, ← pow_two E]
  congr 1
  ring

/-- **Second-order half-space ODE for `surfaceDecayGenerator`**: under `IsRotationalPosDef T R Q`
and `k ≠ 0`, `y x := NormedSpace.exp ((-k * x) • surfaceDecayGenerator T R Q) *ᵥ y₀` solves
`(1 / k²) • (T_ℂ *ᵥ y'' x) + (i / k) • ((R + Rᵀ)_ℂ *ᵥ y' x) - Q_ℂ *ᵥ y x = 0` for all `x : ℝ`. -/
theorem IsRotationalPosDef.halfSpace_ode_surfaceDecayGenerator {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) {k : ℝ} (hk : k ≠ 0) (y₀ : n → ℂ) (x : ℝ) :
    let y : ℝ → n → ℂ := fun s ↦ NormedSpace.exp ((-k * s) • surfaceDecayGenerator T R Q) *ᵥ y₀
    (1 / (k : ℂ) ^ 2) • (T.map (algebraMap ℝ ℂ) *ᵥ deriv (deriv y) x) +
      (Complex.I / (k : ℂ)) • ((R + Rᵀ).map (algebraMap ℝ ℂ) *ᵥ deriv y x) -
      Q.map (algebraMap ℝ ℂ) *ᵥ y x = 0 := by
  intro y
  set E := surfaceDecayGenerator T R Q
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hkc2 : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hkc
  have hd1 : deriv y x = (-(k : ℂ)) • (E *ᵥ y x) := by
    change deriv (fun s : ℝ ↦ NormedSpace.exp ((-k * s) • E) *ᵥ y₀) x = (-(k : ℂ)) • (E *ᵥ y x)
    rw [deriv_exp_neg_mul_smul_mulVec, real_smul_vec, Complex.ofReal_neg]
  have hd2 : deriv (deriv y) x = ((k : ℂ) ^ 2) • ((E ^ 2) *ᵥ y x) := by
    change deriv (deriv fun s : ℝ ↦ NormedSpace.exp ((-k * s) • E) *ᵥ y₀) x =
      ((k : ℂ) ^ 2) • ((E ^ 2) *ᵥ y x)
    rw [deriv_deriv_exp_neg_mul_smul_mulVec, real_smul_vec, Complex.ofReal_pow]
  have hc2 : (Complex.I / (k : ℂ)) * (-(k : ℂ)) = -Complex.I := by
    field_simp [hkc]
  rw [hd2, hd1, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul, smul_smul,
    one_div_mul_cancel hkc2, hc2, one_smul, neg_smul,
    Matrix.mulVec_mulVec (y x) (T.map (algebraMap ℝ ℂ)) (E ^ 2),
    Matrix.mulVec_mulVec (y x) ((R + Rᵀ).map (algebraMap ℝ ℂ)) E,
    ← sub_eq_add_neg, ← Matrix.smul_mulVec, ← smul_mul_assoc,
    ← Matrix.sub_mulVec, ← Matrix.sub_mulVec, hrot.quadratic_eq_surfaceDecayGenerator,
    Matrix.zero_mulVec]

/-- **Boundary Neumann traction identity at `x = 0`**: under `IsRotationalPosDef T R Q` and
`k ≠ 0`, for `y x := NormedSpace.exp ((-k * x) • surfaceDecayGenerator T R Q) *ᵥ y₀`, the
normalized boundary traction at `x = 0` equals
`-(1 / (k : ℂ)) • (surfaceImpedance T R Q *ᵥ y₀)`. -/
theorem IsRotationalPosDef.boundary_traction_surfaceDecayGenerator {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) {k : ℝ} (hk : k ≠ 0) (y₀ : n → ℂ) :
    let y : ℝ → n → ℂ := fun s ↦ NormedSpace.exp ((-k * s) • surfaceDecayGenerator T R Q) *ᵥ y₀
    (1 / (k : ℂ) ^ 2) • (T.map (algebraMap ℝ ℂ) *ᵥ deriv y 0) +
      (Complex.I / (k : ℂ)) • ((Rᵀ).map (algebraMap ℝ ℂ) *ᵥ y 0) =
      -(1 / (k : ℂ)) • (surfaceImpedance T R Q *ᵥ y₀) := by
  intro y
  set E := surfaceDecayGenerator T R Q
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hy0 : y 0 = y₀ := by
    simp [y]
  have hd0 : deriv y 0 = (-(k : ℂ)) • (E *ᵥ y₀) := by
    change deriv (fun s : ℝ ↦ NormedSpace.exp ((-k * s) • E) *ᵥ y₀) 0 = (-(k : ℂ)) • (E *ᵥ y₀)
    rw [deriv_exp_neg_mul_smul_mulVec, mul_zero, zero_smul, NormedSpace.exp_zero,
      Matrix.one_mulVec, real_smul_vec, Complex.ofReal_neg]
  have hscalar : (1 / (k : ℂ) ^ 2) * (-(k : ℂ)) = -(1 / (k : ℂ)) := by
    field_simp [hkc]
  rw [hy0, hd0, Matrix.mulVec_smul, smul_smul, hscalar, Matrix.mulVec_mulVec,
    surfaceImpedance_eq_mul_surfaceDecayGenerator hrot.posDef_left, Matrix.sub_mulVec,
    Matrix.smul_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv, one_mul]
  ring

/-- **Zero-traction boundary criterion**: under `IsRotationalPosDef T R Q` and `k ≠ 0`, the
boundary traction of `y x := NormedSpace.exp ((-k * x) • surfaceDecayGenerator T R Q) *ᵥ y₀` at
`x = 0` vanishes if and only if `surfaceImpedance T R Q *ᵥ y₀ = 0`. -/
theorem IsRotationalPosDef.boundary_traction_eq_zero_iff {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) {k : ℝ} (hk : k ≠ 0) (y₀ : n → ℂ) :
    (let y : ℝ → n → ℂ := fun s ↦ NormedSpace.exp ((-k * s) • surfaceDecayGenerator T R Q) *ᵥ y₀
     (1 / (k : ℂ) ^ 2) • (T.map (algebraMap ℝ ℂ) *ᵥ deriv y 0) +
       (Complex.I / (k : ℂ)) • ((Rᵀ).map (algebraMap ℝ ℂ) *ᵥ y 0) = 0) ↔
      surfaceImpedance T R Q *ᵥ y₀ = 0 := by
  dsimp only
  rw [hrot.boundary_traction_surfaceDecayGenerator hk y₀, smul_eq_zero]
  have hne : -(1 / (k : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (one_div_ne_zero (Complex.ofReal_ne_zero.mpr hk))
  exact ⟨fun h ↦ h.resolve_left hne, fun h ↦ Or.inr h⟩

end HalfSpaceODE

/-! ### 4. Concrete Two-Dimensional Coupled Surface-Impedance Witness -/

section Witness

/-- Explicit evaluation of `surfaceDecayGenerator` on the coupled `Fin 2` witness
`(1, strohCoupledWitnessR, 4 • 1)`: equals `(2 : ℂ) • 1`. -/
theorem surfaceDecayGenerator_one_strohCoupledWitnessR_four :
    surfaceDecayGenerator (1 : Matrix (Fin 2) (Fin 2) ℝ) strohCoupledWitnessR ((4 : ℝ) • 1) =
      (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hrot := isRotationalPosDef_one_strohCoupledWitnessR_four.1
  symm
  refine hrot.eq_surfaceDecayGenerator_of_quadratic_eq ?_ ?_
  · intro μ hμ
    obtain ⟨v, hv, hEv⟩ := exists_eigenvector_of_mem_spectrum_local hμ
    rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hEv
    have hμ2 : (2 : ℂ) = μ := smul_left_injective ℂ hv hEv
    rw [← hμ2]; norm_num
  · have hskew : strohCoupledWitnessR + strohCoupledWitnessRᵀ = 0 := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [strohCoupledWitnessR_def]
    rw [hskew, map_real_zero, smul_zero, Matrix.zero_mul, sub_zero, map_real_one,
      Matrix.one_mul, map_real_smul, map_real_one, real_smul_complex_matrix]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [sq] <;> norm_num

/-- Explicit evaluation of `surfaceImpedance` on the coupled `Fin 2` witness
`(1, strohCoupledWitnessR, 4 • 1)`: equals the non-diagonal Hermitian matrix
`![![2, Complex.I], ![-Complex.I, 2]]`. -/
theorem surfaceImpedance_one_strohCoupledWitnessR_four :
    surfaceImpedance (1 : Matrix (Fin 2) (Fin 2) ℝ) strohCoupledWitnessR ((4 : ℝ) • 1) =
      Matrix.of ![![(2 : ℂ), Complex.I], ![-Complex.I, 2]] := by
  rw [surfaceImpedance_eq_mul_surfaceDecayGenerator PosDef.one,
    surfaceDecayGenerator_one_strohCoupledWitnessR_four, map_real_one, Matrix.one_mul]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [strohCoupledWitnessR_def]

/-- Non-diagonality of `surfaceImpedance` on `(1, strohCoupledWitnessR, 4 • 1)`: its `(0, 1)`
entry is `Complex.I ≠ 0`. -/
theorem surfaceImpedance_one_strohCoupledWitnessR_four_apply_zero_one_ne_zero :
    surfaceImpedance (1 : Matrix (Fin 2) (Fin 2) ℝ) strohCoupledWitnessR ((4 : ℝ) • 1) 0 1 ≠
      0 := by
  rw [surfaceImpedance_one_strohCoupledWitnessR_four]
  simp [Complex.I_ne_zero]

/-- Determinant of `surfaceImpedance` on the coupled `Fin 2` witness
`(1, strohCoupledWitnessR, 4 • 1)`: equals `3`. -/
theorem det_surfaceImpedance_one_strohCoupledWitnessR_four :
    (surfaceImpedance (1 : Matrix (Fin 2) (Fin 2) ℝ) strohCoupledWitnessR ((4 : ℝ) • 1)).det =
      3 := by
  rw [surfaceImpedance_one_strohCoupledWitnessR_four, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, sub_neg_eq_add]
  linear_combination Complex.I_sq

end Witness

end Matrix
