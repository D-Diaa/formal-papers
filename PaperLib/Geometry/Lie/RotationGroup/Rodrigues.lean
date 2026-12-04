/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Quaternion.AttitudeRotation
public import PaperLib.Geometry.Lie.RotationGroup.Algebra
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Frame

/-!
# Rodrigues' Exponential Formula, Axis–Angle Surjectivity, and Matrix Logarithm on $\mathrm{SO}(3)$

This module formalizes Rodrigues' exponential formula for the matrix exponential on
$\mathfrak{so}(3)$, agreement with the Hamilton rotation matrix on $\mathrm{Sp}(1)$,
axis–angle surjectivity on $\mathrm{SO}(3)$, the closed-form matrix logarithm off the cut locus
$\{\mathrm{tr}(R) > -1\}$, and non-uniqueness along the cut locus $\{\mathrm{tr}(R) = -1\}$.

## Main declarations

* **Exponential membership & Rodrigues' formula**:
  `Matrix.exp_mem_specialOrthogonalGroup_of_transpose_eq_neg`,
  `Matrix.exp_smul_crossProductMatrix`, `Matrix.exp_crossProductMatrix_of_ne_zero`,
  `Matrix.exp_crossProductMatrix`, `Matrix.exp_smul_crossProductMatrix_mulVec`,
  `Matrix.exp_smul_crossProductMatrix_eq_rotMatrix`,
  `Matrix.exp_crossProductMatrix_mem_specialOrthogonalGroup`,
  `Matrix.exp_smul_crossProductMatrix_mem_specialOrthogonalGroup`,
  `Matrix.specialOrthogonalGroup_conj_crossProductMatrix`,
  `Matrix.specialOrthogonalGroup_conj_exp_crossProductMatrix`.
* **Trace, skew-symmetric part, and surjectivity**:
  `Matrix.trace_exp_smul_crossProductMatrix`,
  `Matrix.exp_smul_crossProductMatrix_sub_transpose`,
  `Matrix.exists_axisAngle_eq_of_mem_specialOrthogonalGroup`,
  `Matrix.eq_one_iff_trace_eq_three_of_mem_specialOrthogonalGroup`,
  `Matrix.exists_crossProductMatrix_le_pi_exp_eq_of_mem_specialOrthogonalGroup`.
* **Matrix logarithm off the cut locus**:
  `Matrix.so3LogVec`, `Matrix.so3Log`, `Matrix.so3LogVec_def`, `Matrix.so3Log_def`,
  `Matrix.so3LogVec_one`, `Matrix.so3Log_one`, `Matrix.so3LogVec_of_ne_one`,
  `Matrix.so3Log_mem_so`, `Matrix.transpose_so3Log`, `Matrix.skewAxialVec_so3Log`,
  `Matrix.so3Log_eq_smul_sub_transpose`, `Matrix.so3LogVec_dotProduct_self_lt_pi_sq`,
  `Matrix.exp_so3Log_eq_of_trace_gt_neg_one`, `Matrix.so3LogVec_exp_crossProductMatrix`,
  `Matrix.so3Log_exp_crossProductMatrix`, `Matrix.existsUnique_crossProductMatrix_lt_pi_exp_eq`.
* **Cut-locus non-uniqueness & witnesses**:
  `Matrix.exp_pi_smul_crossProductMatrix`, `Matrix.exp_pi_smul_eq_exp_neg_pi_smul`,
  `Matrix.exp_pi_smul_so3Basis_two_witness`, `Matrix.exp_pi_div_two_so3Basis_two_witness`,
  `Matrix.exp_one_not_mem_specialOrthogonalGroup_witness`.
-/

@[expose] public section

open PaperLib

namespace Matrix

/-! ### 1. Exponential of skew-symmetric matrices in $\mathrm{SO}(n)$ -/

/-- The matrix exponential of any real skew-symmetric matrix `A` (`Aᵀ = -A`) belongs to the
special orthogonal group `Matrix.specialOrthogonalGroup n ℝ`. -/
theorem exp_mem_specialOrthogonalGroup_of_transpose_eq_neg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : Aᵀ = -A) :
    NormedSpace.exp A ∈ specialOrthogonalGroup n ℝ := by
  have horth : ∀ t : ℝ, NormedSpace.exp (t • A) ∈ orthogonalGroup n ℝ := fun t ↦ by
    rw [mem_orthogonalGroup_iff']
    have hneg : (t • A)ᵀ = -(t • A) := by
      rw [transpose_smul, hA, smul_neg]
    rw [← exp_transpose, hneg, ← exp_add_of_commute _ _ ((Commute.refl (t • A)).neg_left),
      neg_add_cancel, NormedSpace.exp_zero]
  have hdet_sq : Set.EqOn ((fun t : ℝ ↦ (NormedSpace.exp (t • A)).det) ^ 2)
      ((fun _ : ℝ ↦ (1 : ℝ)) ^ 2) Set.univ := fun t _ ↦ by
    simp only [Pi.pow_apply]
    have hmul := congrArg det ((mem_orthogonalGroup_iff' n ℝ).mp (horth t))
    rw [det_mul, det_transpose, det_one, ← sq] at hmul
    simpa [one_pow] using hmul
  have hcont : Continuous fun t : ℝ ↦ (NormedSpace.exp (t • A)).det := by
    open scoped Matrix.Norms.Frobenius in
    exact (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).matrix_det
  have hone := (isPreconnected_univ : IsPreconnected (Set.univ : Set ℝ)).eq_of_sq_eq
    hcont.continuousOn continuous_const.continuousOn hdet_sq
    (fun _ ↦ one_ne_zero) (y := 0) (Set.mem_univ 0) (by simp)
  have h1 := horth 1
  rw [one_smul] at h1
  have hd1 : (NormedSpace.exp A).det = 1 := by
    simpa using hone (Set.mem_univ (1 : ℝ))
  exact mem_specialOrthogonalGroup_iff.mpr ⟨h1, hd1⟩

/-! ### 2. Rodrigues' exponential formula and $\mathrm{SO}(3)$ equivariance -/

section Rodrigues

open TauCeti (crossProductMatrix crossProductMatrix_mulVec transpose_crossProductMatrix)

/-- **Unit-axis Rodrigues exponential formula**: for a unit vector `v : Fin 3 → ℝ`
(`v ⬝ᵥ v = 1`) and any angle `θ : ℝ`,
$\exp(\theta \widehat{v}) = I + \sin\theta\,\widehat{v} + (1 - \cos\theta)\widehat{v}^2$. -/
theorem exp_smul_crossProductMatrix {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (θ : ℝ) :
    NormedSpace.exp (θ • crossProductMatrix ℝ v) =
      1 + Real.sin θ • crossProductMatrix ℝ v +
        (1 - Real.cos θ) • (crossProductMatrix ℝ v ^ 2) := by
  let K : Matrix (Fin 3) (Fin 3) ℝ := crossProductMatrix ℝ v
  let E : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun t ↦ 1 + Real.sin t • K + (1 - Real.cos t) • (K ^ 2)
  have hK3 : K ^ 3 = -K := by
    rw [show K = crossProductMatrix ℝ v from rfl, crossProductMatrix_pow_three, hv, neg_smul,
      one_smul]
  have hODE : ∀ t : ℝ, K * E t = Real.cos t • K + Real.sin t • (K ^ 2) := fun t ↦ by
    dsimp [E]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
      ← sq, ← pow_succ', hK3, smul_neg, sub_smul, one_smul, neg_sub]
    abel
  have hFθ : NormedSpace.exp ((-θ) • K) * E θ = 1 := by
    open scoped Matrix.Norms.Frobenius in
    let F : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ NormedSpace.exp ((-t) • K) * E t
    have hderiv : ∀ t : ℝ, deriv F t = 0 := fun t ↦ by
      have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • K))
          (NormedSpace.exp ((-t) • K) * (-K)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • K))
            (NormedSpace.exp ((-t) • K) * K) (-t) :=
          hasDerivAt_exp_smul_const K (-t)
        have h2 := HasDerivAt.scomp t h1 (hasDerivAt_neg t)
        refine h2.congr_deriv ?_
        simp
      have hE := ((hasDerivAt_const t (1 : Matrix (Fin 3) (Fin 3) ℝ)).fun_add
        ((Real.hasDerivAt_sin t).smul_const K)).fun_add
        (((hasDerivAt_const t (1 : ℝ)).fun_sub (Real.hasDerivAt_cos t)).smul_const (K ^ 2))
      have hF : HasDerivAt F 0 t := by
        refine (hexp.fun_mul hE).congr_deriv ?_
        simp only [zero_add, zero_sub, neg_neg]
        change NormedSpace.exp ((-t) • K) * (-K) * E t +
          NormedSpace.exp ((-t) • K) * (Real.cos t • K + Real.sin t • (K ^ 2)) = 0
        rw [Matrix.mul_assoc, Matrix.neg_mul, ← hODE t, Matrix.mul_neg, neg_add_cancel]
      exact hF.deriv
    have hdiff : Differentiable ℝ F := fun t ↦ by
      have h1 : DifferentiableAt ℝ (fun s : ℝ ↦ NormedSpace.exp ((-s) • K)) t :=
        ((differentiable_exp_smul_const ℝ K).comp differentiable_neg).differentiableAt
      have h2 : DifferentiableAt ℝ E t := by
        have hs : DifferentiableAt ℝ (fun s : ℝ ↦ Real.sin s • K) t :=
          Real.differentiableAt_sin.smul_const K
        have hsub : DifferentiableAt ℝ (fun s : ℝ ↦ 1 - Real.cos s) t :=
          (differentiableAt_const (1 : ℝ)).fun_sub Real.differentiableAt_cos
        exact ((differentiableAt_const _).fun_add hs).fun_add (hsub.smul_const (K ^ 2))
      exact h1.fun_mul h2
    have hconst := is_const_of_deriv_eq_zero hdiff hderiv θ 0
    have hF0 : F 0 = 1 := by
      simp [F, E]
    exact hconst.trans hF0
  have hinv : NormedSpace.exp (θ • K) * NormedSpace.exp ((-θ) • K) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl K).smul_left θ).smul_right (-θ)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  calc
    NormedSpace.exp (θ • K)
      = NormedSpace.exp (θ • K) * (NormedSpace.exp ((-θ) • K) * E θ) := by
        rw [hFθ, Matrix.mul_one]
    _ = (NormedSpace.exp (θ • K) * NormedSpace.exp ((-θ) • K)) * E θ := by
      rw [Matrix.mul_assoc]
    _ = E θ := by rw [hinv, Matrix.one_mul]

private lemma dotProduct_self_pos_of_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have hnonneg : 0 ≤ x ⬝ᵥ x := by
    rw [dotProduct, Fin.sum_univ_three]
    simp only [← sq]
    positivity
  exact lt_of_le_of_ne hnonneg (fun h ↦ hx (dotProduct_self_eq_zero.mp h.symm))

private lemma unitVec_of_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ((√(x ⬝ᵥ x))⁻¹ • x) ⬝ᵥ ((√(x ⬝ᵥ x))⁻¹ • x) = 1 := by
  have hpos := dotProduct_self_pos_of_ne_zero hx
  rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
    Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- **Nonzero divided-difference Rodrigues formula**: for `x : Fin 3 → ℝ` with `x ≠ 0` and
`θ = √(x ⬝ᵥ x)`,
$\exp(\widehat{x}) = I + \frac{\sin\theta}{\theta}\widehat{x} +
\frac{1 - \cos\theta}{\theta^2}\widehat{x}^2$. -/
theorem exp_crossProductMatrix_of_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    NormedSpace.exp (crossProductMatrix ℝ x) =
      1 + (Real.sin √(x ⬝ᵥ x) / √(x ⬝ᵥ x)) • crossProductMatrix ℝ x +
        ((1 - Real.cos √(x ⬝ᵥ x)) / √(x ⬝ᵥ x) ^ 2) • (crossProductMatrix ℝ x ^ 2) := by
  have hpos : 0 < x ⬝ᵥ x := dotProduct_self_pos_of_ne_zero hx
  have hθ_pos : 0 < √(x ⬝ᵥ x) := Real.sqrt_pos.mpr hpos
  have hθ_ne : √(x ⬝ᵥ x) ≠ 0 := hθ_pos.ne'
  set θ := √(x ⬝ᵥ x)
  set v := θ⁻¹ • x
  have hv : v ⬝ᵥ v = 1 := unitVec_of_ne_zero hx
  have hx_eq : x = θ • v := by
    dsimp [v]
    rw [smul_inv_smul₀ hθ_ne]
  have hhat : crossProductMatrix ℝ x = θ • crossProductMatrix ℝ v := by
    conv_lhs => rw [hx_eq, map_smul]
  have hhat_sq : (θ • crossProductMatrix ℝ v) ^ 2 = θ ^ 2 • (crossProductMatrix ℝ v ^ 2) :=
    smul_pow _ _ _
  rw [hhat, exp_smul_crossProductMatrix hv θ, hhat_sq]
  congr 1
  · congr 1
    rw [smul_smul, div_mul_cancel₀ _ hθ_ne]
  · rw [smul_smul, div_mul_cancel₀ _ (pow_ne_zero 2 hθ_ne)]

/-- **Global divided-difference Rodrigues formula on `ℝ³`**: for every `x : Fin 3 → ℝ`,
$\exp(\widehat{x}) = I + \mathrm{sinc}(\|x\|)\widehat{x} +
\frac{1}{2}\mathrm{sinc}(\|x\|/2)^2 \widehat{x}^2$. -/
theorem exp_crossProductMatrix (x : Fin 3 → ℝ) :
    NormedSpace.exp (crossProductMatrix ℝ x) =
      1 + Real.sinc √(x ⬝ᵥ x) • crossProductMatrix ℝ x +
        ((1 / 2 : ℝ) * Real.sinc (√(x ⬝ᵥ x) / 2) ^ 2) • (crossProductMatrix ℝ x ^ 2) := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hpos : 0 < x ⬝ᵥ x := dotProduct_self_pos_of_ne_zero hx
    have hθ_ne : √(x ⬝ᵥ x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hhalf_ne : √(x ⬝ᵥ x) / 2 ≠ 0 := div_ne_zero hθ_ne two_ne_zero
    have hsinc1 : Real.sinc √(x ⬝ᵥ x) = Real.sin √(x ⬝ᵥ x) / √(x ⬝ᵥ x) :=
      Real.sinc_of_ne_zero hθ_ne
    have hsinc2 : (1 / 2 : ℝ) * Real.sinc (√(x ⬝ᵥ x) / 2) ^ 2 =
        (1 - Real.cos √(x ⬝ᵥ x)) / √(x ⬝ᵥ x) ^ 2 := by
      rw [Real.sinc_of_ne_zero hhalf_ne, div_pow, Real.sin_sq_eq_half_sub, two_mul, add_halves]
      field_simp [hθ_ne]
    rw [hsinc1, hsinc2]
    exact exp_crossProductMatrix_of_ne_zero hx

/-- Action of `exp (θ • crossProductMatrix ℝ v)` on a vector `w : Fin 3 → ℝ` for unit `v`. -/
theorem exp_smul_crossProductMatrix_mulVec {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (θ : ℝ)
    (w : Fin 3 → ℝ) :
    NormedSpace.exp (θ • crossProductMatrix ℝ v) *ᵥ w =
      Real.cos θ • w + Real.sin θ • (v ⨯₃ w) + ((1 - Real.cos θ) * (v ⬝ᵥ w)) • v := by
  rw [exp_smul_crossProductMatrix hv θ, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, crossProductMatrix_mulVec, crossProductMatrix_sq,
    hv, one_smul, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, Matrix.one_mulVec, smul_sub,
    op_smul_eq_smul, smul_smul]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Equality between the matrix exponential Rodrigues rotation and Hamilton's quaternion rotation
matrix `Quaternion.rotMatrix (Quaternion.axisAngle θ v)` for unit axis `v` (`v ⬝ᵥ v = 1`). -/
theorem exp_smul_crossProductMatrix_eq_rotMatrix {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (θ : ℝ) :
    NormedSpace.exp (θ • crossProductMatrix ℝ v) =
      Quaternion.rotMatrix (Quaternion.axisAngle θ v) := by
  refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  rw [exp_smul_crossProductMatrix_mulVec hv θ, Quaternion.rotMatrix_axisAngle_mulVec hv θ]

/-- Every matrix exponential `NormedSpace.exp (crossProductMatrix ℝ x)` belongs to `SO(3)`. -/
theorem exp_crossProductMatrix_mem_specialOrthogonalGroup (x : Fin 3 → ℝ) :
    NormedSpace.exp (crossProductMatrix ℝ x) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Matrix.exp_mem_specialOrthogonalGroup_of_transpose_eq_neg (transpose_crossProductMatrix x)

/-- Every scaled exponential `NormedSpace.exp (θ • crossProductMatrix ℝ v)` belongs to `SO(3)`. -/
theorem exp_smul_crossProductMatrix_mem_specialOrthogonalGroup (θ : ℝ) (v : Fin 3 → ℝ) :
    NormedSpace.exp (θ • crossProductMatrix ℝ v) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [← map_smul]
  exact exp_crossProductMatrix_mem_specialOrthogonalGroup (θ • v)

/-- Conjugation equivariance of the hat map under `SO(3)`:
`R * crossProductMatrix ℝ x * Rᵀ = crossProductMatrix ℝ (R *ᵥ x)` for `R ∈ SO(3)`. -/
theorem specialOrthogonalGroup_conj_crossProductMatrix {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    R * crossProductMatrix ℝ x * Rᵀ = crossProductMatrix ℝ (R *ᵥ x) := by
  refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  have hRR : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR.1
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, crossProductMatrix_mulVec,
    ← Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hR, Matrix.mulVec_mulVec, hRR,
    Matrix.one_mulVec, crossProductMatrix_mulVec]

/-- Conjugation equivariance of the matrix exponential of a hat matrix under `SO(3)`:
`R * exp (crossProductMatrix ℝ x) * Rᵀ = exp (crossProductMatrix ℝ (R *ᵥ x))`. -/
theorem specialOrthogonalGroup_conj_exp_crossProductMatrix {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    R * NormedSpace.exp (crossProductMatrix ℝ x) * Rᵀ =
      NormedSpace.exp (crossProductMatrix ℝ (R *ᵥ x)) := by
  have hRR : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR.1
  have hRR' : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR.1
  let U : (Matrix (Fin 3) (Fin 3) ℝ)ˣ := ⟨R, Rᵀ, hRR, hRR'⟩
  have hU : (↑U : Matrix (Fin 3) (Fin 3) ℝ) = R := rfl
  have hUinv : (↑U⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = Rᵀ := rfl
  have hconj := (Matrix.exp_units_conj U (crossProductMatrix ℝ x)).symm
  rw [hU, hUinv] at hconj
  rw [hconj, specialOrthogonalGroup_conj_crossProductMatrix hR x]

end Rodrigues

/-! ### 3. Trace, skew-symmetric part, and axis–angle surjectivity -/

section Surjectivity

open TauCeti (crossProductMatrix crossProductMatrix_apply transpose_crossProductMatrix)

/-- Trace of a unit-axis rotation matrix:
$\mathrm{tr}(\exp(\theta \widehat{v})) = 1 + 2\cos\theta$ when $v \cdot v = 1$. -/
theorem trace_exp_smul_crossProductMatrix {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (θ : ℝ) :
    (NormedSpace.exp (θ • crossProductMatrix ℝ v)).trace = 1 + 2 * Real.cos θ := by
  rw [exp_smul_crossProductMatrix hv θ, Matrix.trace_add, Matrix.trace_add, Matrix.trace_one,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_crossProductMatrix,
    Matrix.trace_crossProductMatrix_sq, hv, Fintype.card_fin]
  norm_num
  ring

/-- Skew-symmetric part of a unit-axis rotation matrix:
$\exp(\theta \widehat{v}) - \exp(\theta \widehat{v})^\top = 2\sin\theta\,\widehat{v}$
when $v \cdot v = 1$. -/
theorem exp_smul_crossProductMatrix_sub_transpose {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (θ : ℝ) :
    NormedSpace.exp (θ • crossProductMatrix ℝ v) -
        (NormedSpace.exp (θ • crossProductMatrix ℝ v))ᵀ =
      (2 * Real.sin θ) • crossProductMatrix ℝ v := by
  rw [exp_smul_crossProductMatrix hv θ, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_smul,
    transpose_crossProductMatrix,
    (Matrix.isSymm_sq_of_transpose_eq_neg (transpose_crossProductMatrix v)).eq, smul_neg, two_mul,
    add_smul]
  abel

private lemma exists_unit_fixed_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ R *ᵥ v = v := by
  have hR_orth' : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR.1
  have hR_det : R.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).2
  have hdet0 : (1 - R).det = 0 := by
    have hneg : (1 - R).det = -(1 - R).det := by
      calc
        (1 - R).det = Rᵀ.det * (1 - R).det := by rw [Matrix.det_transpose, hR_det, one_mul]
        _ = (Rᵀ * (1 - R)).det := (Matrix.det_mul _ _).symm
        _ = (Rᵀ - 1).det := by rw [Matrix.mul_sub, Matrix.mul_one, hR_orth']
        _ = ((R - 1)ᵀ).det := by rw [Matrix.transpose_sub, Matrix.transpose_one]
        _ = (-(1 - R)).det := by rw [Matrix.det_transpose, neg_sub]
        _ = (-1 : ℝ) ^ Fintype.card (Fin 3) * (1 - R).det := Matrix.det_neg (1 - R)
        _ = -(1 - R).det := by norm_num
    linarith
  obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hw_fix : R *ᵥ w = w := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw_ker
    exact hw_ker.symm
  refine ⟨(√(w ⬝ᵥ w))⁻¹ • w, unitVec_of_ne_zero hw_ne, ?_⟩
  rw [Matrix.mulVec_smul, hw_fix]

private lemma exists_unit_orth_of_unit {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) :
    ∃ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ u ⬝ᵥ v = 0 := by
  have hv_sum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hv
  by_cases h01 : v 0 ^ 2 + v 1 ^ 2 = 0
  · have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    refine ⟨![1, 0, 0], ?_, ?_⟩ <;> simp [dotProduct, Fin.sum_univ_three, hv0]
  · set a : Fin 3 → ℝ := ![-v 1, v 0, 0]
    have ha_ne : a ≠ 0 := by
      intro h0
      have ha0 : -v 1 = 0 := by simpa [a] using congrFun h0 0
      have ha1 : v 0 = 0 := by simpa [a] using congrFun h0 1
      exact h01 (by rw [ha1, neg_eq_zero.mp ha0]; norm_num)
    have hav : a ⬝ᵥ v = 0 := by
      simp [a, dotProduct, Fin.sum_univ_three]
      ring
    refine ⟨(√(a ⬝ᵥ a))⁻¹ • a, unitVec_of_ne_zero ha_ne, ?_⟩
    rw [smul_dotProduct, hav, smul_eq_mul, mul_zero]

private lemma specialOrthogonalGroup_eq_exp_of_col_two_eq {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hcol2 : M.col 2 = Pi.single 2 1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      M = NormedSpace.exp (θ • crossProductMatrix ℝ (Pi.single 2 1)) ∨
        M = NormedSpace.exp (θ • crossProductMatrix ℝ (-(Pi.single 2 1))) := by
  have hM_orth' : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hM.1
  have hM_det : M.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hM).2
  have hcol_dot (i j : Fin 3) : M.col i ⬝ᵥ M.col j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    rw [← hM_orth', Matrix.mul_apply']
    rfl
  have h20 : M 2 0 = 0 := by
    have h := hcol_dot 2 0
    rw [hcol2, single_one_dotProduct] at h
    simpa [Matrix.col_apply] using h
  have h21 : M 2 1 = 0 := by
    have h := hcol_dot 2 1
    rw [hcol2, single_one_dotProduct] at h
    simpa [Matrix.col_apply] using h
  have h22 : M 2 2 = 1 := by
    have h := congrFun hcol2 2
    simpa [Matrix.col_apply] using h
  have h02 : M 0 2 = 0 := by
    have h := congrFun hcol2 0
    simpa [Matrix.col_apply] using h
  have h12 : M 1 2 = 0 := by
    have h := congrFun hcol2 1
    simpa [Matrix.col_apply] using h
  set c : ℝ := M 0 0
  set s : ℝ := M 1 0
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h := hcol_dot 0 0
    simp only [dotProduct, Fin.sum_univ_three, Matrix.col_apply, h20, Matrix.one_apply_eq] at h
    simpa [c, s, sq] using h
  have hdot01 : c * M 0 1 + s * M 1 1 = 0 := by
    have h := hcol_dot 0 1
    simp only [dotProduct, Fin.sum_univ_three, Matrix.col_apply, h20, h21] at h
    simpa [c, s] using h
  have hdet' : c * M 1 1 - M 0 1 * s = 1 := by
    rw [Matrix.det_fin_three] at hM_det
    simp only [h02, h12, h20, h21, h22] at hM_det
    linarith
  have hM01 : M 0 1 = -s := by
    linear_combination -M 0 1 * hcs + c * hdot01 - s * hdet'
  have hM11 : M 1 1 = c := by
    linear_combination -M 1 1 * hcs + s * hdot01 + c * hdet'
  have hc_le : |c| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg s]
  set θ := Real.arccos c
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩
  have hcos : Real.cos θ = c := Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
  have hsin_sq : Real.sin θ ^ 2 = s ^ 2 := by
    have h := Real.sin_sq_add_cos_sq θ
    rw [hcos] at h
    linarith
  have hsingle : (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ Pi.single 2 1 = 1 := by simp
  have hnsingle : (-(Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) ⬝ᵥ -(Pi.single 2 1) = 1 := by simp
  refine ⟨θ, hθ_mem, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hs | hs
  · left
    rw [exp_smul_crossProductMatrix hsingle θ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [crossProductMatrix_apply, sq, hcos, ← hs, hM01, hM11, h02, h12, h20, h21, h22, c, s]
  · right
    rw [exp_smul_crossProductMatrix hnsingle θ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [crossProductMatrix_apply, sq, hcos, hs, hM01, hM11, h02, h12, h20, h21, h22, c, s]

/-- **Axis–angle surjectivity on `SO(3)`**: every `R ∈ specialOrthogonalGroup (Fin 3) ℝ` equals
`NormedSpace.exp (θ • crossProductMatrix ℝ v)` for some `θ ∈ Set.Icc 0 Real.pi` and unit vector
`v` (`v ⬝ᵥ v = 1`). -/
theorem exists_axisAngle_eq_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ v : Fin 3 → ℝ,
      v ⬝ᵥ v = 1 ∧ R = NormedSpace.exp (θ • crossProductMatrix ℝ v) := by
  obtain ⟨v, hv_unit, hv_fix⟩ := exists_unit_fixed_of_mem_specialOrthogonalGroup hR
  obtain ⟨u₁, hu₁, hu₁v⟩ := exists_unit_orth_of_unit hv_unit
  set u₂ := v ⨯₃ u₁
  have hu₂ : u₂ ⬝ᵥ u₂ = 1 := by
    dsimp [u₂]
    rw [cross_dot_cross, hv_unit, hu₁, dotProduct_comm v u₁, hu₁v]
    ring
  have hu₁u₂ : u₁ ⬝ᵥ u₂ = 0 := by
    dsimp [u₂]
    rw [dot_cross_self]
  have hcross12 : u₁ ⨯₃ u₂ = v := by
    dsimp [u₂]
    rw [cross_cross_eq_smul_sub_smul', hu₁, dotProduct_comm v u₁, hu₁v, one_smul, zero_smul,
      sub_zero]
  set P := TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u₁ u₂
  have hP : P ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mpr ⟨hu₁, hu₂, hu₁u₂⟩
  have hP_orth' : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hP.1
  have hP_orth : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hP.1
  have hP_col2 : P *ᵥ Pi.single 2 1 = v := by
    rw [Matrix.mulVec_single_one]
    simpa [P, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_two] using hcross12
  set M := Pᵀ * R * P
  have hPt : Pᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff',
      Matrix.transpose_transpose, Matrix.det_transpose]
    exact ⟨hP_orth, (Matrix.mem_specialOrthogonalGroup_iff.mp hP).2⟩
  have hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hPt hR) hP
  have hM_col2 : M.col 2 = Pi.single 2 1 := by
    rw [← Matrix.mulVec_single_one]
    dsimp [M]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP_col2, hv_fix,
      ← hP_col2, Matrix.mulVec_mulVec, hP_orth', Matrix.one_mulVec]
  obtain ⟨θ, hθ_mem, hM_eq⟩ := specialOrthogonalGroup_eq_exp_of_col_two_eq hM hM_col2
  have hR_eq : R = P * M * Pᵀ := by
    dsimp [M]
    calc
      R = 1 * R * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (P * Pᵀ) * R * (P * Pᵀ) := by rw [hP_orth]
      _ = P * (Pᵀ * R * P) * Pᵀ := by simp only [Matrix.mul_assoc]
  rcases hM_eq with hM_pos | hM_neg
  · refine ⟨θ, hθ_mem, v, hv_unit, ?_⟩
    rw [hR_eq, hM_pos, ← map_smul, specialOrthogonalGroup_conj_exp_crossProductMatrix hP,
      Matrix.mulVec_smul, hP_col2, map_smul]
  · have hnv : (-v) ⬝ᵥ (-v) = 1 := by simpa [neg_dotProduct, dotProduct_neg] using hv_unit
    refine ⟨θ, hθ_mem, -v, hnv, ?_⟩
    rw [hR_eq, hM_neg, ← map_smul, specialOrthogonalGroup_conj_exp_crossProductMatrix hP,
      Matrix.mulVec_smul, Matrix.mulVec_neg, hP_col2, map_smul]

/-- Identity characterization by trace on `SO(3)`: `R = 1 ↔ R.trace = 3` for `R ∈ SO(3)`. -/
theorem eq_one_iff_trace_eq_three_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : R = 1 ↔ R.trace = 3 :=
  (Matrix.trace_eq_three_iff_eq_one_of_mem_specialOrthogonalGroup hR).symm

/-- Surjectivity of `crossProductMatrix ℝ` restricted to the closed ball of radius `π` onto
`SO(3)`: every `R ∈ specialOrthogonalGroup (Fin 3) ℝ` has the form
`NormedSpace.exp (crossProductMatrix ℝ u)` with `u ⬝ᵥ u ≤ Real.pi ^ 2`. -/
theorem exists_crossProductMatrix_le_pi_exp_eq_of_mem_specialOrthogonalGroup
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ u : Fin 3 → ℝ, u ⬝ᵥ u ≤ Real.pi ^ 2 ∧ NormedSpace.exp (crossProductMatrix ℝ u) = R := by
  obtain ⟨θ, hθ_mem, v, hv, hR_eq⟩ := exists_axisAngle_eq_of_mem_specialOrthogonalGroup hR
  refine ⟨θ • v, ?_, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hv, mul_one, ← sq]
    nlinarith [hθ_mem.1, hθ_mem.2]
  · rw [map_smul, ← hR_eq]

end Surjectivity

/-! ### 4. Matrix logarithm off the cut locus and cut-locus non-uniqueness -/

section Logarithm

open TauCeti
  (crossProductMatrix crossProductMatrix_mem_so transpose_crossProductMatrix)

/-- Axial logarithm vector `so3LogVec M : Fin 3 → ℝ` for `3 × 3` real matrices off the cut locus:
`0` when `M = 1`, and `(θ / (2 * Real.sin θ)) • Dynamics.skewAxialVec (M - Mᵀ)` otherwise, where
`θ = Real.arccos ((M.trace - 1) / 2)`. -/
noncomputable def so3LogVec (M : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  let θ := Real.arccos ((M.trace - 1) / 2)
  by classical exact
    if M = 1 then 0 else (θ / (2 * Real.sin θ)) • Dynamics.skewAxialVec (M - Mᵀ)

/-- Explicit matrix logarithm `so3Log M : Matrix (Fin 3) (Fin 3) ℝ` on $\mathrm{SO}(3)$ off the
cut locus, defined as the hat matrix `TauCeti.crossProductMatrix ℝ (so3LogVec M)`. -/
noncomputable def so3Log (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  crossProductMatrix ℝ (so3LogVec M)

/-- Definitional expansion of `Matrix.so3LogVec`. -/
theorem so3LogVec_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    so3LogVec M =
      let θ := Real.arccos ((M.trace - 1) / 2)
      by classical exact
        if M = 1 then 0 else (θ / (2 * Real.sin θ)) • Dynamics.skewAxialVec (M - Mᵀ) :=
  rfl

/-- Definitional expansion of `Matrix.so3Log`. -/
theorem so3Log_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    so3Log M = crossProductMatrix ℝ (so3LogVec M) :=
  rfl

@[simp, grind =] theorem so3LogVec_one : so3LogVec (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  classical
  simp [so3LogVec_def]

@[simp, grind =] theorem so3Log_one : so3Log (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  simp [so3Log_def]

/-- Off-identity evaluation of `Matrix.so3LogVec`. -/
theorem so3LogVec_of_ne_one {M : Matrix (Fin 3) (Fin 3) ℝ} (hne : M ≠ 1) :
    so3LogVec M =
      (Real.arccos ((M.trace - 1) / 2) /
          (2 * Real.sin (Real.arccos ((M.trace - 1) / 2)))) •
        Dynamics.skewAxialVec (M - Mᵀ) := by
  classical
  simp [so3LogVec_def, hne]

/-- Every matrix logarithm `Matrix.so3Log M` belongs to $\mathfrak{so}(3)$. -/
theorem so3Log_mem_so (M : Matrix (Fin 3) (Fin 3) ℝ) :
    so3Log M ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  crossProductMatrix_mem_so _

@[simp, grind =] theorem transpose_so3Log (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (so3Log M)ᵀ = -so3Log M :=
  transpose_crossProductMatrix _

@[simp, grind =] theorem skewAxialVec_so3Log (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Dynamics.skewAxialVec (so3Log M) = so3LogVec M :=
  Dynamics.skewAxialVec_crossProductMatrix _

private lemma skewAxialVec_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Dynamics.skewAxialVec (c • A) = c • Dynamics.skewAxialVec A := by
  ext i
  fin_cases i <;> simp [Dynamics.skewAxialVec_def]

private lemma so3LogVec_eq_axisAngle_of_ne_one {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hne : M ≠ 1) (htr : -1 < M.trace) :
    ∃ φ ∈ Set.Ioo (0 : ℝ) Real.pi, ∃ v : Fin 3 → ℝ,
      v ⬝ᵥ v = 1 ∧ M = NormedSpace.exp (φ • crossProductMatrix ℝ v) ∧
        Real.arccos ((M.trace - 1) / 2) = φ ∧
        M - Mᵀ = (2 * Real.sin φ) • crossProductMatrix ℝ v ∧
        so3LogVec M = φ • v := by
  obtain ⟨φ, hφ_mem, v, hv, hM_eq⟩ := exists_axisAngle_eq_of_mem_specialOrthogonalGroup hM
  have hφ_pos : 0 < φ := by
    refine lt_of_le_of_ne hφ_mem.1 fun h0 ↦ hne ?_
    rw [hM_eq, ← h0, zero_smul, NormedSpace.exp_zero]
  have htr' : -1 < 1 + 2 * Real.cos φ := by
    rwa [hM_eq, trace_exp_smul_crossProductMatrix hv φ] at htr
  have hcos_gt : -1 < Real.cos φ := by linarith
  have hφ_lt : φ < Real.pi := by
    refine lt_of_le_of_ne hφ_mem.2 fun hpi ↦ ?_
    rw [hpi, Real.cos_pi] at hcos_gt
    exact lt_irrefl (-1 : ℝ) hcos_gt
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt
  have hθ : Real.arccos ((M.trace - 1) / 2) = φ := by
    rw [hM_eq, trace_exp_smul_crossProductMatrix hv φ]
    have hdiv : (1 + 2 * Real.cos φ - 1) / 2 = Real.cos φ := by ring
    rw [hdiv, Real.arccos_cos hφ_mem.1 hφ_mem.2]
  have hsub : M - Mᵀ = (2 * Real.sin φ) • crossProductMatrix ℝ v := by
    rw [hM_eq]
    exact exp_smul_crossProductMatrix_sub_transpose hv φ
  have hvec : so3LogVec M = φ • v := by
    rw [so3LogVec_of_ne_one hne, hθ, hsub, skewAxialVec_smul,
      Dynamics.skewAxialVec_crossProductMatrix, smul_smul,
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hsin_pos.ne')]
  exact ⟨φ, ⟨hφ_pos, hφ_lt⟩, v, hv, hM_eq, hθ, hsub, hvec⟩

/-- Closed-form skew-symmetric matrix formula for `Matrix.so3Log M` when `M ∈ SO(3)`, `M ≠ 1`,
and `-1 < M.trace`: `so3Log M = (θ / (2 * sin θ)) • (M - Mᵀ)` with
`θ = arccos ((M.trace - 1) / 2)`. -/
theorem so3Log_eq_smul_sub_transpose {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hne : M ≠ 1) (htr : -1 < M.trace) :
    so3Log M =
      (Real.arccos ((M.trace - 1) / 2) /
          (2 * Real.sin (Real.arccos ((M.trace - 1) / 2)))) •
        (M - Mᵀ) := by
  obtain ⟨φ, hφ_mem, v, _, _, hθ, hsub, hvec⟩ := so3LogVec_eq_axisAngle_of_ne_one hM hne htr
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_mem.1 hφ_mem.2
  rw [so3Log_def, hvec, map_smul, hθ, hsub, smul_smul,
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hsin_pos.ne')]

/-- Strict ball bound `so3LogVec M ⬝ᵥ so3LogVec M < π ^ 2` off the cut locus (`-1 < M.trace`). -/
theorem so3LogVec_dotProduct_self_lt_pi_sq {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (htr : -1 < M.trace) :
    so3LogVec M ⬝ᵥ so3LogVec M < Real.pi ^ 2 := by
  by_cases hne : M = 1
  · subst hne
    simp [sq_pos_iff.mpr Real.pi_ne_zero]
  · obtain ⟨φ, hφ_mem, v, hv, _, _, _, hvec⟩ := so3LogVec_eq_axisAngle_of_ne_one hM hne htr
    rw [hvec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hv, mul_one, ← sq]
    nlinarith [hφ_mem.1, hφ_mem.2]

/-- Right-inverse identity off the cut locus: for `M ∈ SO(3)` with `-1 < M.trace`,
`NormedSpace.exp (so3Log M) = M`. -/
theorem exp_so3Log_eq_of_trace_gt_neg_one {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (htr : -1 < M.trace) :
    NormedSpace.exp (so3Log M) = M := by
  by_cases hne : M = 1
  · subst hne
    simp
  · obtain ⟨φ, _, v, _, hM_eq, _, _, hvec⟩ := so3LogVec_eq_axisAngle_of_ne_one hM hne htr
    rw [so3Log_def, hvec, map_smul, ← hM_eq]

/-- Left-inverse identity on the open ball `u ⬝ᵥ u < π ^ 2`:
`so3LogVec (NormedSpace.exp (crossProductMatrix ℝ u)) = u`. -/
theorem so3LogVec_exp_crossProductMatrix {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u < Real.pi ^ 2) :
    so3LogVec (NormedSpace.exp (crossProductMatrix ℝ u)) = u := by
  by_cases hu0 : u = 0
  · subst hu0
    simp
  · have hpos : 0 < u ⬝ᵥ u := dotProduct_self_pos_of_ne_zero hu0
    set θ := √(u ⬝ᵥ u)
    have hθ_pos : 0 < θ := Real.sqrt_pos.mpr hpos
    have hθ_lt : θ < Real.pi := by
      have hsq : θ ^ 2 < Real.pi ^ 2 := by
        simpa [θ, Real.sq_sqrt hpos.le] using hu
      nlinarith [hθ_pos, Real.pi_pos]
    set v := θ⁻¹ • u
    have hv : v ⬝ᵥ v = 1 := unitVec_of_ne_zero hu0
    have hu_eq : u = θ • v := by
      dsimp [v]
      rw [smul_inv_smul₀ hθ_pos.ne']
    have hexp_eq : NormedSpace.exp (crossProductMatrix ℝ u) =
        NormedSpace.exp (θ • crossProductMatrix ℝ v) := by
      conv_lhs => rw [hu_eq, map_smul]
    let M := NormedSpace.exp (crossProductMatrix ℝ u)
    have htr : M.trace = 1 + 2 * Real.cos θ := by
      dsimp [M]
      rw [hexp_eq, trace_exp_smul_crossProductMatrix hv θ]
    have hcos_lt : Real.cos θ < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_lt.le⟩ hθ_pos
    have hne : M ≠ 1 := by
      intro h1
      have htr1 : M.trace = 3 := by simp [h1]
      linarith
    have hθ_arccos : Real.arccos ((M.trace - 1) / 2) = θ := by
      rw [htr]
      have hdiv : (1 + 2 * Real.cos θ - 1) / 2 = Real.cos θ := by ring
      rw [hdiv, Real.arccos_cos hθ_pos.le hθ_lt.le]
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hsub : M - Mᵀ = (2 * Real.sin θ) • crossProductMatrix ℝ v := by
      dsimp [M]
      rw [hexp_eq]
      exact exp_smul_crossProductMatrix_sub_transpose hv θ
    change so3LogVec M = u
    rw [so3LogVec_of_ne_one hne, hθ_arccos, hsub, skewAxialVec_smul,
      Dynamics.skewAxialVec_crossProductMatrix, smul_smul,
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hsin_pos.ne'), ← hu_eq]

/-- Matrix left-inverse identity on the open ball `u ⬝ᵥ u < π ^ 2`:
`so3Log (NormedSpace.exp (crossProductMatrix ℝ u)) = crossProductMatrix ℝ u`. -/
theorem so3Log_exp_crossProductMatrix {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u < Real.pi ^ 2) :
    so3Log (NormedSpace.exp (crossProductMatrix ℝ u)) = crossProductMatrix ℝ u := by
  rw [so3Log_def, so3LogVec_exp_crossProductMatrix hu]

/-- **Existence and uniqueness of the logarithm off the cut locus**: for every `R ∈ SO(3)` with
`-1 < R.trace`, there is a unique `u : Fin 3 → ℝ` with `u ⬝ᵥ u < π ^ 2` and
`NormedSpace.exp (crossProductMatrix ℝ u) = R`. -/
theorem existsUnique_crossProductMatrix_lt_pi_exp_eq {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (htr : -1 < R.trace) :
    ∃! u : Fin 3 → ℝ, u ⬝ᵥ u < Real.pi ^ 2 ∧ NormedSpace.exp (crossProductMatrix ℝ u) = R := by
  refine ⟨so3LogVec R,
    ⟨so3LogVec_dotProduct_self_lt_pi_sq hR htr, exp_so3Log_eq_of_trace_gt_neg_one hR htr⟩, ?_⟩
  rintro u ⟨hu, hexp⟩
  rw [← so3LogVec_exp_crossProductMatrix hu, hexp]

/-- Cut-locus half-turn formula: for any unit vector `v` (`v ⬝ᵥ v = 1`),
$\exp(\pi \widehat{v}) = 2 v v^\top - I$. -/
theorem exp_pi_smul_crossProductMatrix {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) :
    NormedSpace.exp (Real.pi • crossProductMatrix ℝ v) = (2 : ℝ) • Matrix.vecMulVec v v - 1 := by
  rw [exp_smul_crossProductMatrix hv Real.pi, Real.sin_pi, Real.cos_pi, zero_smul, add_zero,
    crossProductMatrix_sq, hv, one_smul, sub_neg_eq_add]
  norm_num [smul_sub]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

/-- Non-uniqueness on the cut locus: for any unit vector `v` (`v ⬝ᵥ v = 1`),
`NormedSpace.exp (Real.pi • crossProductMatrix ℝ v) =`
`NormedSpace.exp ((-Real.pi) • crossProductMatrix ℝ v)`. -/
theorem exp_pi_smul_eq_exp_neg_pi_smul {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) :
    NormedSpace.exp (Real.pi • crossProductMatrix ℝ v) =
      NormedSpace.exp ((-Real.pi) • crossProductMatrix ℝ v) := by
  rw [exp_smul_crossProductMatrix hv Real.pi, exp_smul_crossProductMatrix hv (-Real.pi),
    Real.sin_pi, Real.sin_neg, Real.sin_pi, Real.cos_neg, neg_zero, zero_smul]

end Logarithm

/-! ### 5. Positive and negative witnesses -/

section Witnesses

open TauCeti (crossProductMatrix crossProductMatrix_apply)

/-- Cut-locus non-uniqueness witness: `π • so3Basis ℝ 2` and `(-π) • so3Basis ℝ 2` are distinct
elements of $\mathfrak{so}(3)$ that exponentiate to the same cut-locus rotation
`Matrix.diagonal ![-1, -1, 1] ∈ SO(3)` of trace `-1`. -/
theorem exp_pi_smul_so3Basis_two_witness :
    let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, -1, 1]
    NormedSpace.exp (Real.pi • so3Basis ℝ (2 : Fin 3)) = D ∧
      NormedSpace.exp ((-Real.pi) • so3Basis ℝ (2 : Fin 3)) = D ∧
      Real.pi • so3Basis ℝ (2 : Fin 3) ≠ (-Real.pi) • so3Basis ℝ (2 : Fin 3) ∧
      D.trace = -1 ∧
      D ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  intro D
  have hv : (Pi.single (2 : Fin 3) (1 : ℝ)) ⬝ᵥ Pi.single 2 1 = 1 := by
    simp
  have hexp : NormedSpace.exp (Real.pi • so3Basis ℝ (2 : Fin 3)) = D := by
    rw [so3Basis_def, exp_pi_smul_crossProductMatrix hv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.vecMulVec_apply]
    norm_num
  have hexp_neg : NormedSpace.exp ((-Real.pi) • so3Basis ℝ (2 : Fin 3)) = D := by
    rw [so3Basis_def, ← exp_pi_smul_eq_exp_neg_pi_smul hv, ← so3Basis_def]
    exact hexp
  have hne : Real.pi • so3Basis ℝ (2 : Fin 3) ≠ (-Real.pi) • so3Basis ℝ (2 : Fin 3) := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [so3Basis_def, crossProductMatrix_apply] at h01
    linarith [Real.pi_pos]
  have htr : D.trace = -1 := by
    simp [D, Fin.sum_univ_three]
  have hmem : D ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [← hexp, so3Basis_def, ← map_smul]
    exact exp_crossProductMatrix_mem_specialOrthogonalGroup _
  exact ⟨hexp, hexp_neg, hne, htr, hmem⟩

/-- Positive off-cut-locus witness: the quarter-turn `R = exp ((π / 2) • so3Basis ℝ 2)` equals
`!![0, -1, 0; 1, 0, 0; 0, 0, 1] ∈ SO(3)`, has trace `1 > -1`, and is inverted exactly by
`so3LogVec` and `so3Log`. -/
theorem exp_pi_div_two_so3Basis_two_witness :
    let R : Matrix (Fin 3) (Fin 3) ℝ := NormedSpace.exp ((Real.pi / 2) • so3Basis ℝ (2 : Fin 3))
    R = Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] ∧
      R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      R.trace = 1 ∧
      so3LogVec R = (Real.pi / 2) • Pi.single (2 : Fin 3) 1 ∧
      so3Log R = (Real.pi / 2) • so3Basis ℝ (2 : Fin 3) ∧
      NormedSpace.exp (so3Log R) = R := by
  intro R
  have hv : (Pi.single (2 : Fin 3) (1 : ℝ)) ⬝ᵥ Pi.single 2 1 = 1 := by
    simp
  have hR_mat : R = Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] := by
    dsimp [R]
    rw [so3Basis_def, exp_smul_crossProductMatrix hv (Real.pi / 2), Real.sin_pi_div_two,
      Real.cos_pi_div_two, sub_zero, one_smul, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [crossProductMatrix_apply, sq]
  have hmem : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    dsimp [R]
    rw [so3Basis_def]
    exact exp_smul_crossProductMatrix_mem_specialOrthogonalGroup (Real.pi / 2) _
  have htr : R.trace = 1 := by
    dsimp [R]
    rw [so3Basis_def, trace_exp_smul_crossProductMatrix hv, Real.cos_pi_div_two]
    norm_num
  have hdot : ((Real.pi / 2) • Pi.single (2 : Fin 3) (1 : ℝ)) ⬝ᵥ
      ((Real.pi / 2) • Pi.single (2 : Fin 3) (1 : ℝ)) < Real.pi ^ 2 := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hv, mul_one]
    nlinarith [Real.pi_pos]
  have hlog_vec : so3LogVec R = (Real.pi / 2) • Pi.single (2 : Fin 3) 1 := by
    have hR' : R = NormedSpace.exp (crossProductMatrix ℝ ((Real.pi / 2) • Pi.single 2 1)) := by
      dsimp [R]
      rw [map_smul, so3Basis_def]
    rw [hR']
    exact so3LogVec_exp_crossProductMatrix hdot
  have hlog : so3Log R = (Real.pi / 2) • so3Basis ℝ (2 : Fin 3) := by
    rw [so3Log_def, hlog_vec, map_smul, so3Basis_def]
  have hexp_log : NormedSpace.exp (so3Log R) = R := by
    rw [hlog]
  exact ⟨hR_mat, hmem, htr, hlog_vec, hlog, hexp_log⟩

/-- Negative sharpness witness: the identity matrix `1` is not skew-symmetric, and its matrix
exponential `NormedSpace.exp (1 : Matrix (Fin 3) (Fin 3) ℝ)` does not belong to `SO(3)`. -/
theorem exp_one_not_mem_specialOrthogonalGroup_witness :
    (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ ≠ -(1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      NormedSpace.exp (1 : Matrix (Fin 3) (Fin 3) ℝ) ∉ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine ⟨fun h ↦ ?_, fun hmem ↦ ?_⟩
  · have h00 := congrFun (congrFun h 0) 0
    simp at h00
    norm_num at h00
  · have horth := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hmem.1
    have hexp1 : NormedSpace.exp (1 : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal (fun _ : Fin 3 ↦ Real.exp 1) := by
      rw [← Matrix.diagonal_one, Matrix.exp_diagonal]
      congr 1
      ext i
      rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
    rw [hexp1, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal] at horth
    have h00 := congrFun (congrFun horth 0) 0
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h00
    have h1lt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    nlinarith

end Witnesses

end Matrix
