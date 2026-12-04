/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryWeylIntegration
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Characteristic Polynomials and Logarithmic Derivatives for the Circular Unitary Ensemble

This module develops foundational algebraic, analytic, and trigonometric identities for the
characteristic polynomial and logarithmic derivative of unitary matrices
$U \in U(N) = \mathrm{Matrix.unitaryGroup}\,(\mathrm{Fin}\,N)\,\mathbb{C}$ in the circular
unitary ensemble (CUE), together with Cauchy circle-average representations for powers of
holomorphic functions on discs and the Poisson-kernel and cotangent Mittag-Leffler expansions for
$e^s / (e^s - e^{i\theta})$ on the left half-plane.

## Main declarations

* **Characteristic polynomial and logarithmic derivative**: `ProbabilityTheory.unitaryCharPoly`,
  `ProbabilityTheory.unitaryCharPoly_def`, `ProbabilityTheory.unitaryCharPoly_unitaryTorusDiag`,
  `ProbabilityTheory.isClassFunction_unitaryCharPoly`,
  `ProbabilityTheory.continuous_eval_unitaryCharPoly`,
  `ProbabilityTheory.eval_unitaryCharPoly_ne_zero_of_norm_ne_one`,
  `ProbabilityTheory.unitaryLogDeriv`, `ProbabilityTheory.unitaryLogDeriv_def`,
  `ProbabilityTheory.isClassFunction_unitaryLogDeriv`,
  `ProbabilityTheory.unitaryLogDeriv_unitaryTorusDiag`,
  `ProbabilityTheory.unitaryLogDeriv_unitaryTorusDiag_of_norm_ne_one`.
* **Conjugate-transpose, continuity, and holomorphicity properties**:
  `ProbabilityTheory.unitaryCharPoly_star`, `ProbabilityTheory.unitaryCharPoly_star_eval`,
  `ProbabilityTheory.unitaryLogDeriv_star`, `ProbabilityTheory.norm_unitaryLogDeriv_sq`,
  `ProbabilityTheory.norm_unitaryLogDeriv_pow_two_mul`,
  `ProbabilityTheory.continuous_unitaryLogDeriv_of_norm_ne_one`,
  `ProbabilityTheory.differentiableOn_unitaryLogDeriv_ball`,
  `ProbabilityTheory.differentiableAt_unitaryLogDeriv_of_norm_lt_one`.
* **Cauchy circle-average representation and maximum modulus on a circle**:
  `Complex.circleAverage_eq_of_differentiableOn`,
  `ProbabilityTheory.pow_eq_integral_unitaryTorusMeasure`,
  `Complex.exists_circle_norm_le`.
* **Poisson-kernel real-part and cotangent Mittag-Leffler identities**:
  `Complex.half_sub_re_div_eq_poisson`,
  `ProbabilityTheory.sum_inv_norm_sq_unitaryTorusDiag_eq`,
  `ProbabilityTheory.expSubLogDeriv`, `ProbabilityTheory.expSubLogDeriv_def`,
  `ProbabilityTheory.expSubLogDeriv_add_two_pi`,
  `ProbabilityTheory.exp_mul_unitaryLogDeriv_unitaryTorusDiag`,
  `ProbabilityTheory.expSubLogDeriv_eq_half_add_cot`,
  `ProbabilityTheory.expSubLogDeriv_eq_half_add_tsum`,
  `ProbabilityTheory.re_expSubLogDeriv_eq`,
  `ProbabilityTheory.neg_re_div_norm_sq_le_half_sub_re_expSubLogDeriv`.
* **Concrete `N = 1` and `N = 2` witnesses**:
  `ProbabilityTheory.unitaryCharPoly_unitaryTorusDiag_one_zero`,
  `ProbabilityTheory.unitaryLogDeriv_unitaryTorusDiag_one_zero_at_zero`,
  `ProbabilityTheory.unitaryCharPoly_unitaryTorusDiag_two_zero_pi`,
  `ProbabilityTheory.unitaryLogDeriv_unitaryTorusDiag_two_zero_pi_zero`,
  `ProbabilityTheory.unitaryLogDeriv_unitaryTorusDiag_two_zero_pi_half`,
  `ProbabilityTheory.expSubLogDeriv_witness`.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Matrix Topology

namespace ProbabilityTheory

/-! ### Characteristic polynomial and logarithmic derivative of unitary matrices -/

section UnitaryCharPoly

variable {N : ℕ}

/-- The characteristic polynomial $\det(X I - U) \in \mathbb{C}[X]$ of a unitary matrix
`U : Matrix.unitaryGroup (Fin N) ℂ`. -/
noncomputable def unitaryCharPoly (U : Matrix.unitaryGroup (Fin N) ℂ) : Polynomial ℂ :=
  (U : Matrix (Fin N) (Fin N) ℂ).charpoly

/-- Definitional unfolding of `ProbabilityTheory.unitaryCharPoly`. -/
theorem unitaryCharPoly_def (U : Matrix.unitaryGroup (Fin N) ℂ) :
    unitaryCharPoly U = (U : Matrix (Fin N) (Fin N) ℂ).charpoly := (rfl)

/-- On a diagonal torus element `TauCeti.unitaryTorusDiag N θ`, the characteristic polynomial
factors as $\prod_{j=0}^{N-1} (X - e^{i\theta_j})$. -/
@[simp, grind =]
theorem unitaryCharPoly_unitaryTorusDiag (θ : Fin N → ℝ) :
    unitaryCharPoly (TauCeti.unitaryTorusDiag N θ) =
      ∏ j : Fin N, (Polynomial.X - Polynomial.C (Complex.exp (Complex.I * (θ j : ℂ)))) := by
  rw [unitaryCharPoly_def, TauCeti.coe_unitaryTorusDiag, Matrix.charpoly_diagonal]

/-- The characteristic polynomial `ProbabilityTheory.unitaryCharPoly` is a class function on
`Matrix.unitaryGroup (Fin N) ℂ`. -/
theorem isClassFunction_unitaryCharPoly :
    TauCeti.IsClassFunction (unitaryCharPoly (N := N)) :=
  TauCeti.isClassFunction_iff.mpr fun U V ↦ by
    rw [unitaryCharPoly_def, unitaryCharPoly_def, Submonoid.coe_mul, Submonoid.coe_mul,
      Matrix.charpoly_mul_comm, ← mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel,
      Submonoid.coe_one, one_mul]

/-- Evaluating `ProbabilityTheory.unitaryCharPoly U` at `z` equals $\det(z I - U)$. -/
theorem eval_unitaryCharPoly (U : Matrix.unitaryGroup (Fin N) ℂ) (z : ℂ) :
    (unitaryCharPoly U).eval z =
      (Matrix.scalar (Fin N) z - (U : Matrix (Fin N) (Fin N) ℂ)).det := by
  rw [unitaryCharPoly_def, Matrix.eval_charpoly]

/-- For every fixed `z : ℂ`, `U ↦ (unitaryCharPoly U).eval z` is continuous on
`Matrix.unitaryGroup (Fin N) ℂ`. -/
@[fun_prop]
theorem continuous_eval_unitaryCharPoly (z : ℂ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ (unitaryCharPoly U).eval z) := by
  have heq : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ (unitaryCharPoly U).eval z) =
      fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
        (Matrix.scalar (Fin N) z - (U : Matrix (Fin N) (Fin N) ℂ)).det :=
    funext fun U ↦ eval_unitaryCharPoly U z
  rw [heq]
  simp_rw [Matrix.det_apply]
  refine continuous_finsetSum _ fun σ _ ↦ Continuous.const_smul ?_ _
  refine continuous_finsetProd _ fun i _ ↦ ?_
  have hsub : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      Matrix.scalar (Fin N) z - (U : Matrix (Fin N) (Fin N) ℂ)) :=
    continuous_const.sub continuous_subtype_val
  exact (continuous_apply i).comp ((continuous_apply (σ i)).comp hsub)

/-- Every root of `ProbabilityTheory.unitaryCharPoly U` lies on the unit circle: if `‖z‖ ≠ 1`,
then `(unitaryCharPoly U).eval z ≠ 0`. -/
theorem eval_unitaryCharPoly_ne_zero_of_norm_ne_one (U : Matrix.unitaryGroup (Fin N) ℂ)
    {z : ℂ} (hz : ‖z‖ ≠ 1) : (unitaryCharPoly U).eval z ≠ 0 := by
  intro heval
  rw [eval_unitaryCharPoly] at heval
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr heval
  have heig : (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v = z • v := by
    have hsc : Matrix.scalar (Fin N) z *ᵥ v = z • v := by
      ext i
      simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rw [Matrix.sub_mulVec, hsc] at hv_eq
    exact (sub_eq_zero.mp hv_eq).symm
  have hnorm_v : star v ⬝ᵥ v ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i : Fin N, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv_ne (funext h)
    intro h0
    have hre : (star v ⬝ᵥ v).re = 0 := by rw [h0]; simp
    have hsum : (star v ⬝ᵥ v).re = ∑ j : Fin N, ‖v j‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsum] at hre
    have hpos : 0 < ∑ j : Fin N, ‖v j‖ ^ 2 :=
      Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
        ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
    linarith
  have hpres : star ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) ⬝ᵥ
      ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    change (star v ᵥ* (star (U : Matrix (Fin N) (Fin N) ℂ) *
      (U : Matrix (Fin N) (Fin N) ℂ))) ⬝ᵥ v = _
    rw [Matrix.UnitaryGroup.star_mul_self, Matrix.vecMul_one]
  have hscal : star (z • v) ⬝ᵥ (z • v) = ((‖z‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ v) := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [heig, hscal] at hpres
  have hsqC : ((‖z‖ ^ 2 : ℝ) : ℂ) = 1 :=
    mul_right_cancel₀ hnorm_v (by simpa using hpres)
  have hsq : ‖z‖ ^ 2 = 1 := by exact_mod_cast hsqC
  have h1 : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  exact hz h1

/-- The logarithmic derivative $P_U'(z) / P_U(z)$ of the characteristic polynomial of a unitary
matrix `U : Matrix.unitaryGroup (Fin N) ℂ`. -/
noncomputable def unitaryLogDeriv (U : Matrix.unitaryGroup (Fin N) ℂ) (z : ℂ) : ℂ :=
  (Polynomial.derivative (unitaryCharPoly U)).eval z / (unitaryCharPoly U).eval z

/-- Definitional unfolding of `ProbabilityTheory.unitaryLogDeriv`. -/
theorem unitaryLogDeriv_def (U : Matrix.unitaryGroup (Fin N) ℂ) (z : ℂ) :
    unitaryLogDeriv U z =
      (Polynomial.derivative (unitaryCharPoly U)).eval z / (unitaryCharPoly U).eval z := (rfl)

/-- For every fixed `z : ℂ`, `U ↦ unitaryLogDeriv U z` is a class function on
`Matrix.unitaryGroup (Fin N) ℂ`. -/
theorem isClassFunction_unitaryLogDeriv (z : ℂ) :
    TauCeti.IsClassFunction (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ unitaryLogDeriv U z) :=
  isClassFunction_unitaryCharPoly.comp fun p ↦ (Polynomial.derivative p).eval z / p.eval z

/-- Partial-fraction expansion of `ProbabilityTheory.unitaryLogDeriv` on a diagonal torus element
`TauCeti.unitaryTorusDiag N θ` away from its eigenvalues $e^{i\theta_j}$. -/
theorem unitaryLogDeriv_unitaryTorusDiag (θ : Fin N → ℝ) {z : ℂ}
    (hz : ∀ j : Fin N, z ≠ Complex.exp (Complex.I * (θ j : ℂ))) :
    unitaryLogDeriv (TauCeti.unitaryTorusDiag N θ) z =
      ∑ j : Fin N, (z - Complex.exp (Complex.I * (θ j : ℂ)))⁻¹ := by
  rw [unitaryLogDeriv_def, unitaryCharPoly_unitaryTorusDiag, Polynomial.derivative_prod_finset,
    ← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_prod,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.derivative_X_sub_C, mul_one, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hsub : z - Complex.exp (Complex.I * (θ j : ℂ)) ≠ 0 := sub_ne_zero.mpr (hz j)
  have hprod : ∏ k ∈ Finset.univ.erase j, (z - Complex.exp (Complex.I * (θ k : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hz k)
  rw [← Finset.mul_prod_erase Finset.univ
    (fun k ↦ z - Complex.exp (Complex.I * (θ k : ℂ))) (Finset.mem_univ j)]
  field_simp

/-- Partial-fraction expansion of `ProbabilityTheory.unitaryLogDeriv` on
`TauCeti.unitaryTorusDiag N θ` at any `z : ℂ` with `‖z‖ ≠ 1`. -/
theorem unitaryLogDeriv_unitaryTorusDiag_of_norm_ne_one (θ : Fin N → ℝ) {z : ℂ} (hz : ‖z‖ ≠ 1) :
    unitaryLogDeriv (TauCeti.unitaryTorusDiag N θ) z =
      ∑ j : Fin N, (z - Complex.exp (Complex.I * (θ j : ℂ)))⁻¹ :=
  unitaryLogDeriv_unitaryTorusDiag θ fun j hj ↦ hz (hj ▸ Complex.norm_exp_I_mul_ofReal (θ j))

/-- The characteristic polynomial of the conjugate transpose `star U` is obtained by conjugating
every coefficient of `ProbabilityTheory.unitaryCharPoly U`. -/
theorem unitaryCharPoly_star (U : Matrix.unitaryGroup (Fin N) ℂ) :
    unitaryCharPoly (star U) = (unitaryCharPoly U).map (starRingEnd ℂ) := by
  rw [unitaryCharPoly_def, unitaryCharPoly_def, Unitary.coe_star]
  change ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ).charpoly = _
  have hct : (U : Matrix (Fin N) (Fin N) ℂ)ᴴ =
      ((U : Matrix (Fin N) (Fin N) ℂ)ᵀ).map (starRingEnd ℂ) := by
    ext i j; rfl
  rw [hct, Matrix.charpoly_map, Matrix.charpoly_transpose]

/-- Conjugate-transpose evaluation identity for `ProbabilityTheory.unitaryCharPoly`. -/
@[simp, grind =]
theorem unitaryCharPoly_star_eval (U : Matrix.unitaryGroup (Fin N) ℂ) (z : ℂ) :
    (unitaryCharPoly (star U)).eval (starRingEnd ℂ z) =
      starRingEnd ℂ ((unitaryCharPoly U).eval z) := by
  rw [unitaryCharPoly_star, Polynomial.eval_map, Polynomial.eval₂_at_apply]

/-- Conjugate-transpose identity for `ProbabilityTheory.unitaryLogDeriv`. -/
@[simp, grind =]
theorem unitaryLogDeriv_star (U : Matrix.unitaryGroup (Fin N) ℂ) (z : ℂ) :
    unitaryLogDeriv (star U) (starRingEnd ℂ z) = starRingEnd ℂ (unitaryLogDeriv U z) := by
  rw [unitaryLogDeriv_def, unitaryLogDeriv_def, unitaryCharPoly_star, Polynomial.derivative_map,
    Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_at_apply,
    Polynomial.eval₂_at_apply, map_div₀]

/-- Squared-modulus factorization
$|P_U'(z) / P_U(z)|^2 = (P_U'(z) / P_U(z)) \cdot (P_{U^*}'(\bar{z}) / P_{U^*}(\bar{z}))$. -/
theorem norm_unitaryLogDeriv_sq (U : Matrix.unitaryGroup (Fin N) ℂ) (z : ℂ) :
    ((‖unitaryLogDeriv U z‖ ^ 2 : ℝ) : ℂ) =
      unitaryLogDeriv U z * unitaryLogDeriv (star U) (starRingEnd ℂ z) := by
  rw [unitaryLogDeriv_star, Complex.ofReal_pow, ← Complex.mul_conj']

/-- Even-power modulus factorization
$|P_U'(z) / P_U(z)|^{2K} = (P_U'(z) / P_U(z))^K \cdot (P_{U^*}'(\bar{z}) / P_{U^*}(\bar{z}))^K$.
-/
theorem norm_unitaryLogDeriv_pow_two_mul (U : Matrix.unitaryGroup (Fin N) ℂ) (z : ℂ) (K : ℕ) :
    ((‖unitaryLogDeriv U z‖ ^ (2 * K) : ℝ) : ℂ) =
      unitaryLogDeriv U z ^ K * unitaryLogDeriv (star U) (starRingEnd ℂ z) ^ K := by
  rw [pow_mul, Complex.ofReal_pow, norm_unitaryLogDeriv_sq, mul_pow]

private theorem continuous_coeff_prod {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) (f : ι → α → Polynomial ℂ)
    (hf : ∀ i ∈ s, ∀ k : ℕ, Continuous fun x ↦ (f i x).coeff k) :
    ∀ k : ℕ, Continuous fun x ↦ (∏ i ∈ s, f i x).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simpa only [Finset.prod_empty] using
      (continuous_const : Continuous fun _ : α ↦ (1 : Polynomial ℂ).coeff k)
  | @insert a s ha ih =>
    intro k
    have hmul : (fun x ↦ (∏ i ∈ insert a s, f i x).coeff k) =
        fun x ↦ ∑ p ∈ Finset.antidiagonal k, (f a x).coeff p.1 * (∏ i ∈ s, f i x).coeff p.2 := by
      funext x
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    rw [hmul]
    refine continuous_finsetSum _ fun p _ ↦
      (hf a (Finset.mem_insert_self a s) p.1).mul
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) p.2)

private theorem continuous_unitaryEntry (i j : Fin N) :
    Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ (U : Matrix (Fin N) (Fin N) ℂ) i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

private theorem continuous_coeff_unitaryCharPoly (k : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ (unitaryCharPoly U).coeff k) := by
  have heq : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ (unitaryCharPoly U).coeff k) =
      fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ ∑ σ : Equiv.Perm (Fin N),
        (Equiv.Perm.sign σ : ℤ) •
          (∏ i : Fin N, Matrix.charmatrix (U : Matrix (Fin N) (Fin N) ℂ) (σ i) i).coeff k := by
    funext U
    rw [unitaryCharPoly_def, Matrix.charpoly, Matrix.det_apply]
    change Polynomial.lcoeff ℂ k (∑ σ : Equiv.Perm (Fin N), _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change (Equiv.Perm.sign σ •
      ∏ i : Fin N, Matrix.charmatrix (U : Matrix (Fin N) (Fin N) ℂ) (σ i) i).coeff k = _
    rw [Units.smul_def, AddMonoidAlgebra.coeff_smul_apply]
  rw [heq]
  refine continuous_finsetSum _ fun σ _ ↦ Continuous.const_smul ?_ _
  refine continuous_coeff_prod Finset.univ
    (fun i (U : Matrix.unitaryGroup (Fin N) ℂ) ↦
      Matrix.charmatrix (U : Matrix (Fin N) (Fin N) ℂ) (σ i) i) (fun i _ m ↦ ?_) k
  by_cases hσ : σ i = i
  · have hcm : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
        (Matrix.charmatrix (U : Matrix (Fin N) (Fin N) ℂ) (σ i) i).coeff m) =
        fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ Polynomial.X.coeff m -
          (Polynomial.C ((U : Matrix (Fin N) (Fin N) ℂ) i i)).coeff m := by
      funext U
      rw [hσ, Matrix.charmatrix_apply_eq, Polynomial.coeff_sub]
    rw [hcm]
    refine continuous_const.sub ?_
    cases m with
    | zero =>
      simp only [Polynomial.coeff_C_zero]
      exact continuous_unitaryEntry i i
    | succ m =>
      simp only [Polynomial.coeff_C_succ]
      exact continuous_const
  · have hcm : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
        (Matrix.charmatrix (U : Matrix (Fin N) (Fin N) ℂ) (σ i) i).coeff m) =
        fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
          -(Polynomial.C ((U : Matrix (Fin N) (Fin N) ℂ) (σ i) i)).coeff m := by
      funext U
      rw [Matrix.charmatrix_apply_ne _ _ _ hσ, Polynomial.coeff_neg]
    rw [hcm]
    refine Continuous.neg ?_
    cases m with
    | zero =>
      simp only [Polynomial.coeff_C_zero]
      exact continuous_unitaryEntry (σ i) i
    | succ m =>
      simp only [Polynomial.coeff_C_succ]
      exact continuous_const

private theorem continuous_eval_derivative_unitaryCharPoly (z : ℂ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      (Polynomial.derivative (unitaryCharPoly U)).eval z) := by
  have heq : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      (Polynomial.derivative (unitaryCharPoly U)).eval z) =
      fun U ↦ ∑ k ∈ Finset.range (N + 1),
        (unitaryCharPoly U).coeff (k + 1) * ((k + 1 : ℕ) : ℂ) * z ^ k := by
    funext U
    have hdeg : (Polynomial.derivative (unitaryCharPoly U)).natDegree < N + 1 := by
      have h1 := Polynomial.natDegree_derivative_le (unitaryCharPoly U)
      have h2 : (unitaryCharPoly U).natDegree = N := by
        rw [unitaryCharPoly_def, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      omega
    rw [Polynomial.eval_eq_sum_range' hdeg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_derivative]; push_cast; rfl
  rw [heq]
  refine continuous_finsetSum _ fun k _ ↦ ?_
  exact ((continuous_coeff_unitaryCharPoly (k + 1)).mul continuous_const).mul continuous_const

/-- For any `z : ℂ` off the unit circle (`‖z‖ ≠ 1`), `U ↦ unitaryLogDeriv U z` is continuous on
`Matrix.unitaryGroup (Fin N) ℂ`. -/
@[fun_prop]
theorem continuous_unitaryLogDeriv_of_norm_ne_one {z : ℂ} (hz : ‖z‖ ≠ 1) :
    Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ unitaryLogDeriv U z) := by
  have heq : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ unitaryLogDeriv U z) =
      fun U ↦ (Polynomial.derivative (unitaryCharPoly U)).eval z / (unitaryCharPoly U).eval z :=
    funext fun U ↦ unitaryLogDeriv_def U z
  rw [heq]
  exact (continuous_eval_derivative_unitaryCharPoly z).div (continuous_eval_unitaryCharPoly z)
    fun U ↦ eval_unitaryCharPoly_ne_zero_of_norm_ne_one U hz

/-- For every unitary matrix `U : Matrix.unitaryGroup (Fin N) ℂ`, `unitaryLogDeriv U` is
holomorphic on the open unit disc `Metric.ball 0 1`. -/
theorem differentiableOn_unitaryLogDeriv_ball (U : Matrix.unitaryGroup (Fin N) ℂ) :
    DifferentiableOn ℂ (unitaryLogDeriv U) (Metric.ball 0 1) := by
  have heq : unitaryLogDeriv U = fun z ↦
      (Polynomial.derivative (unitaryCharPoly U)).eval z / (unitaryCharPoly U).eval z :=
    funext (unitaryLogDeriv_def U)
  rw [heq]
  refine (Polynomial.derivative (unitaryCharPoly U)).differentiableOn.div
    (unitaryCharPoly U).differentiableOn fun z hz ↦ ?_
  have hnorm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  exact eval_unitaryCharPoly_ne_zero_of_norm_ne_one U hnorm.ne

/-- For every unitary matrix `U : Matrix.unitaryGroup (Fin N) ℂ` and every `z : ℂ` with `‖z‖ < 1`,
`unitaryLogDeriv U` is complex differentiable at `z`. -/
theorem differentiableAt_unitaryLogDeriv_of_norm_lt_one (U : Matrix.unitaryGroup (Fin N) ℂ)
    {z : ℂ} (hz : ‖z‖ < 1) : DifferentiableAt ℂ (unitaryLogDeriv U) z :=
  (differentiableOn_unitaryLogDeriv_ball U).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hz))

end UnitaryCharPoly

end ProbabilityTheory

/-! ### Cauchy circle-average representation and maximum modulus on circles -/

namespace Complex

/-- **Cauchy circle-average representation**: if `f : ℂ → ℂ` is complex differentiable on the
closed disc `Metric.closedBall z₀ R` of radius `R > 0`, then its normalized average over the
boundary circle equals `f z₀`. -/
theorem circleAverage_eq_of_differentiableOn {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall z₀ R)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          f (z₀ + (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
      f z₀ := by
  have hcl : DiffContOnCl ℂ f (Metric.ball z₀ |R|) := by
    rw [abs_of_pos hR]
    exact (hf.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  have havg := hcl.circleAverage
  rw [Real.circleAverage_def, Complex.real_smul, Complex.ofReal_inv] at havg
  convert havg using 2
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  simp only [circleMap, mul_comm (φ : ℂ) Complex.I]

/-- **Maximum modulus witness on a circle**: if `f : ℂ → ℂ` is complex differentiable on the
closed disc `Metric.closedBall z₀ r` of radius `r > 0`, then there exists `w ∈ Metric.sphere z₀ r`
with `‖f z₀‖ ≤ ‖f w‖`. -/
theorem exists_circle_norm_le {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.closedBall z₀ r)) :
    ∃ w ∈ Metric.sphere z₀ r, ‖f z₀‖ ≤ ‖f w‖ := by
  have hcl : DiffContOnCl ℂ f (Metric.ball z₀ r) :=
    (hf.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  obtain ⟨w, hw_fr, hw_max⟩ :=
    Complex.exists_mem_frontier_isMaxOn_norm Metric.isBounded_ball (Metric.nonempty_ball.mpr hr) hcl
  rw [frontier_ball z₀ hr.ne'] at hw_fr
  exact ⟨w, hw_fr, hw_max (subset_closure (Metric.mem_ball_self hr))⟩

/-- **Poisson-kernel real-part identity**: for `w : ℂ` on the unit circle (`‖w‖ = 1`) and
`z ≠ w`, $\frac{1}{2} - \mathrm{Re}\!\left(\frac{z}{z - w}\right) =
\frac{1 - |z|^2}{2 |z - w|^2}$. -/
theorem half_sub_re_div_eq_poisson {z w : ℂ} (hw : ‖w‖ = 1) (hzw : z ≠ w) :
    (1 / 2 : ℝ) - (z / (z - w)).re = (1 - ‖z‖ ^ 2) / (2 * ‖z - w‖ ^ 2) := by
  have hne : z - w ≠ 0 := sub_ne_zero.mpr hzw
  have hden : ‖z - w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hnsq_w : w.re * w.re + w.im * w.im = 1 := by
    have h1 : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
    simpa [Complex.normSq_apply] using h1
  have hnsq_z : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hnsq_sub : ‖z - w‖ ^ 2 = (z.re - w.re) * (z.re - w.re) + (z.im - w.im) * (z.im - w.im) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  have hre : (z / (z - w)).re = (z.re * (z.re - w.re) + z.im * (z.im - w.im)) / ‖z - w‖ ^ 2 := by
    rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.normSq_eq_norm_sq,
      Complex.sub_re, Complex.sub_im]
    ring
  rw [hre]
  field_simp [hden]
  nlinarith [hnsq_w, hnsq_z, hnsq_sub]

end Complex

namespace ProbabilityTheory

section CircleAverage

/-- **Product circle-average representation for powers of holomorphic functions**: if `f : ℂ → ℂ`
is differentiable on `Metric.closedBall z₀ r` and `rad : Fin K → ℝ` satisfies
`0 < rad k ≤ r` for all `k`, then `f z₀ ^ K` equals the integral of
`∏ k, f (z₀ + rad k * exp (I * φ k))` against `TauCeti.unitaryTorusMeasure K`. -/
theorem pow_eq_integral_unitaryTorusMeasure {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} {K : ℕ}
    {rad : Fin K → ℝ} (hrad : ∀ k : Fin K, 0 < rad k ∧ rad k ≤ r)
    (hf : DifferentiableOn ℂ f (Metric.closedBall z₀ r)) :
    f z₀ ^ K =
      ∫ φ : Fin K → ℝ,
        (∏ k : Fin K, f (z₀ + (rad k : ℂ) * Complex.exp (Complex.I * (φ k : ℂ))))
        ∂(TauCeti.unitaryTorusMeasure K) := by
  have hμ₀ : IsProbabilityMeasure
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) :=
    ⟨by
      simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
        ENNReal.ofReal_ne_top⟩
  rw [TauCeti.unitaryTorusMeasure_def,
    MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : Fin K ↦ ℝ)
      (fun k x ↦ f (z₀ + (rad k : ℂ) * Complex.exp (Complex.I * (x : ℂ))))]
  have hfactor : ∀ k : Fin K,
      ∫ x : ℝ, f (z₀ + (rad k : ℂ) * Complex.exp (Complex.I * (x : ℂ)))
        ∂((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) =
        f z₀ := fun k ↦ by
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le, Complex.real_smul, Complex.ofReal_inv]
    exact Complex.circleAverage_eq_of_differentiableOn (hrad k).1
      (hf.mono (Metric.closedBall_subset_closedBall (hrad k).2))
  simp_rw [hfactor]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end CircleAverage

/-! ### Poisson-kernel real-part identity and cotangent Mittag-Leffler expansion -/

section PoissonCotangent

/-- **Poisson sum identity for diagonal unitary matrices**: for `θ : Fin N → ℝ` and `‖z‖ < 1`,
$\frac{1 - |z|^2}{2} \sum_{j=0}^{N-1} |z - e^{i\theta_j}|^{-2} =
\frac{N}{2} - \mathrm{Re}\!\left(z \cdot \frac{P_U'(z)}{P_U(z)}\right)$
for $U = \mathrm{diag}(e^{i\theta})$. -/
theorem sum_inv_norm_sq_unitaryTorusDiag_eq {N : ℕ} (θ : Fin N → ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    ((1 - ‖z‖ ^ 2) / 2) * ∑ j : Fin N, (‖z - Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2)⁻¹ =
      (N : ℝ) / 2 - (z * unitaryLogDeriv (TauCeti.unitaryTorusDiag N θ) z).re := by
  rw [unitaryLogDeriv_unitaryTorusDiag_of_norm_ne_one θ hz.ne, Finset.mul_sum, Finset.mul_sum,
    Complex.re_sum]
  have hN : (N : ℝ) / 2 = ∑ _j : Fin N, (1 / 2 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hN, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw : ‖Complex.exp (Complex.I * (θ j : ℂ))‖ = 1 := Complex.norm_exp_I_mul_ofReal (θ j)
  have hne : z ≠ Complex.exp (Complex.I * (θ j : ℂ)) := fun h ↦ hz.ne (h ▸ hw)
  rw [← div_eq_mul_inv z, Complex.half_sub_re_div_eq_poisson hw hne]
  ring

/-- The exponential logarithmic-derivative kernel $e^s / (e^s - e^{i\theta})$ on the left
half-plane $\mathrm{Re}(s) < 0$. -/
noncomputable def expSubLogDeriv (θ : ℝ) (s : ℂ) : ℂ :=
  Complex.exp s / (Complex.exp s - Complex.exp (Complex.I * (θ : ℂ)))

/-- Definitional unfolding of `ProbabilityTheory.expSubLogDeriv`. -/
theorem expSubLogDeriv_def (θ : ℝ) (s : ℂ) :
    expSubLogDeriv θ s = Complex.exp s / (Complex.exp s - Complex.exp (Complex.I * (θ : ℂ))) :=
  (rfl)

/-- `ProbabilityTheory.expSubLogDeriv` is $2\pi$-periodic in the eigenangle `θ`. -/
@[simp, grind =]
theorem expSubLogDeriv_add_two_pi (θ : ℝ) (s : ℂ) :
    expSubLogDeriv (θ + 2 * Real.pi) s = expSubLogDeriv θ s := by
  rw [expSubLogDeriv_def, expSubLogDeriv_def]
  have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp]

/-- Expresses `exp s * unitaryLogDeriv (unitaryTorusDiag N θ) (exp s)` as the sum of
`ProbabilityTheory.expSubLogDeriv (θ j) s` for `s.re < 0`. -/
theorem exp_mul_unitaryLogDeriv_unitaryTorusDiag {N : ℕ} (θ : Fin N → ℝ) {s : ℂ} (hs : s.re < 0) :
    Complex.exp s * unitaryLogDeriv (TauCeti.unitaryTorusDiag N θ) (Complex.exp s) =
      ∑ j : Fin N, expSubLogDeriv (θ j) s := by
  have hnorm : ‖Complex.exp s‖ ≠ 1 := by
    rw [Complex.norm_exp]; exact (Real.exp_lt_one_iff.mpr hs).ne
  rw [unitaryLogDeriv_unitaryTorusDiag_of_norm_ne_one θ hnorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [expSubLogDeriv_def, div_eq_mul_inv]

/-- **Cotangent representation of `ProbabilityTheory.expSubLogDeriv`**: for `s.re < 0`,
$e^s / (e^s - e^{i\theta}) = \frac{1}{2} + \frac{1}{2i}\cot((s - i\theta)/(2i))$. -/
theorem expSubLogDeriv_eq_half_add_cot {θ : ℝ} {s : ℂ} (hs : s.re < 0) :
    expSubLogDeriv θ s =
      1 / 2 + (1 / (2 * Complex.I)) *
        Complex.cot ((s - Complex.I * (θ : ℂ)) / (2 * Complex.I)) := by
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have harg : 2 * Complex.I * ((s - Complex.I * (θ : ℂ)) / (2 * Complex.I)) =
      s - Complex.I * (θ : ℂ) := mul_div_cancel₀ _ h2I
  set w : ℂ := Complex.exp (s - Complex.I * (θ : ℂ))
  have hw_norm : ‖w‖ < 1 := by
    simp only [w, Complex.norm_exp, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, sub_zero]
    exact Real.exp_lt_one_iff.mpr hs
  have hw_ne1 : w - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hw_norm.ne (by rw [h, norm_one])
  have h1w_ne : 1 - w ≠ 0 := sub_ne_zero.mpr fun h ↦ hw_norm.ne (by rw [← h, norm_one])
  have hexp_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hlhs : expSubLogDeriv θ s = w / (w - 1) := by
    rw [expSubLogDeriv_def]
    have hsplit : Complex.exp s = w * Complex.exp (Complex.I * (θ : ℂ)) := by
      simp only [w, ← Complex.exp_add, sub_add_cancel]
    rw [hsplit, show w * Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ)) =
      (w - 1) * Complex.exp (Complex.I * (θ : ℂ)) by ring, mul_div_mul_right _ _ hexp_ne]
  rw [hlhs, Complex.cot_eq_exp_ratio, harg]
  change w / (w - 1) = 1 / 2 + 1 / (2 * Complex.I) * ((w + 1) / (Complex.I * (1 - w)))
  field_simp [Complex.I_ne_zero, hw_ne1, h1w_ne]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem cot_arg_im_pos {θ : ℝ} {s : ℂ} (hs : s.re < 0) :
    0 < ((s - Complex.I * (θ : ℂ)) / (2 * (Real.pi : ℂ) * Complex.I)).im := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hval : (s - Complex.I * (θ : ℂ)) / (2 * (Real.pi : ℂ) * Complex.I) =
      ((-Complex.I) * (s - Complex.I * (θ : ℂ))) / ((2 * Real.pi : ℝ) : ℂ) := by
    have hpiC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
    push_cast at hpiC ⊢
    field_simp [Complex.I_ne_zero, hpiC]
    simp [Complex.I_sq]
  rw [hval, Complex.div_ofReal_im]
  have him : ((-Complex.I) * (s - Complex.I * (θ : ℂ))).im = -s.re := by
    simp [Complex.mul_im, Complex.sub_re, Complex.sub_im]
  rw [him]
  exact div_pos (neg_pos.mpr hs) hpi

private theorem summable_expSubLogDeriv_terms {θ : ℝ} {s : ℂ} (hs : s.re < 0) :
    Summable fun n : ℕ+ ↦
      ((s - Complex.I * ((θ + 2 * (n : ℝ) * Real.pi : ℝ) : ℂ))⁻¹ +
        (s - Complex.I * ((θ - 2 * (n : ℝ) * Real.pi : ℝ) : ℂ))⁻¹) := by
  set x : ℂ := (s - Complex.I * (θ : ℂ)) / (2 * (Real.pi : ℂ) * Complex.I)
  have hx : x ∈ Complex.integerComplement :=
    UpperHalfPlane.coe_mem_integerComplement ⟨x, cot_arg_im_pos hs⟩
  have hsum_nat : Summable fun m : ℕ ↦ cotTerm x m := summable_cotTerm hx
  have hsum_pnat : Summable fun n : ℕ+ ↦ (1 / (x - (n : ℂ)) + 1 / (x + (n : ℂ))) := by
    have heqv :=
      (Equiv.pnatEquivNat.summable_iff (f := fun m : ℕ ↦ cotTerm x m)).mpr hsum_nat
    refine heqv.congr fun n ↦ ?_
    simp only [Function.comp_apply, cotTerm, Equiv.pnatEquivNat_apply]
    have hn : (n.natPred : ℂ) + 1 = (n : ℂ) := by exact_mod_cast PNat.natPred_add_one n
    rw [hn]
  have hscaled := hsum_pnat.mul_left (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  refine hscaled.congr fun n ↦ ?_
  have hmul : (2 * (Real.pi : ℂ) * Complex.I) * x = s - Complex.I * (θ : ℂ) :=
    mul_div_cancel₀ _ h2piI
  have h1 : (2 * (Real.pi : ℂ) * Complex.I) * (x - (n : ℂ)) =
      s - Complex.I * ((θ + 2 * (n : ℝ) * Real.pi : ℝ) : ℂ) := by
    rw [mul_sub, hmul]; push_cast; ring
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) * (x + (n : ℂ)) =
      s - Complex.I * ((θ - 2 * (n : ℝ) * Real.pi : ℝ) : ℂ) := by
    rw [mul_add, hmul]; push_cast; ring
  rw [mul_add, one_div, one_div, ← mul_inv_rev, ← mul_inv_rev, mul_comm (x - _), mul_comm (x + _),
    h1, h2]

/-- **Mittag-Leffler partial-fraction expansion of `ProbabilityTheory.expSubLogDeriv`**: for
`s.re < 0`,
$\frac{e^s}{e^s - e^{i\theta}} = \frac{1}{2} + (s - i\theta)^{-1} +
\sum_{n \ge 1} \bigl((s - i(\theta + 2n\pi))^{-1} + (s - i(\theta - 2n\pi))^{-1}\bigr)$. -/
theorem expSubLogDeriv_eq_half_add_tsum {θ : ℝ} {s : ℂ} (hs : s.re < 0) :
    expSubLogDeriv θ s =
      1 / 2 + (s - Complex.I * (θ : ℂ))⁻¹ +
        ∑' n : ℕ+,
          ((s - Complex.I * ((θ + 2 * (n : ℝ) * Real.pi : ℝ) : ℂ))⁻¹ +
            (s - Complex.I * ((θ - 2 * (n : ℝ) * Real.pi : ℝ) : ℂ))⁻¹) := by
  set x : ℂ := (s - Complex.I * (θ : ℂ)) / (2 * (Real.pi : ℂ) * Complex.I)
  have hx : x ∈ Complex.integerComplement :=
    UpperHalfPlane.coe_mem_integerComplement ⟨x, cot_arg_im_pos hs⟩
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpiC) Complex.I_ne_zero
  have hcot := cot_series_rep hx
  have hpi_x : (Real.pi : ℂ) * x = (s - Complex.I * (θ : ℂ)) / (2 * Complex.I) := by
    simp only [x]
    field_simp [hpiC, Complex.I_ne_zero]
  have hmul : (2 * (Real.pi : ℂ) * Complex.I) * x = s - Complex.I * (θ : ℂ) :=
    mul_div_cancel₀ _ h2piI
  have hterm : (1 / (2 * Complex.I)) * Complex.cot ((s - Complex.I * (θ : ℂ)) / (2 * Complex.I)) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x)) := by
    rw [hpi_x]
    field_simp [hpiC, Complex.I_ne_zero]
  rw [expSubLogDeriv_eq_half_add_cot hs, hterm, hcot, mul_add, ← add_assoc, ← tsum_mul_left]
  congr 1
  · congr 1
    rw [one_div, ← mul_inv_rev, mul_comm x, hmul]
  · refine tsum_congr fun n ↦ ?_
    have h1 : (2 * (Real.pi : ℂ) * Complex.I) * (x - (n : ℂ)) =
        s - Complex.I * ((θ + 2 * (n : ℝ) * Real.pi : ℝ) : ℂ) := by
      rw [mul_sub, hmul]; push_cast; ring
    have h2 : (2 * (Real.pi : ℂ) * Complex.I) * (x + (n : ℂ)) =
        s - Complex.I * ((θ - 2 * (n : ℝ) * Real.pi : ℝ) : ℂ) := by
      rw [mul_add, hmul]; push_cast; ring
    rw [mul_add, one_div, one_div, ← mul_inv_rev, ← mul_inv_rev, mul_comm (x - _), mul_comm (x + _),
      h1, h2]

private theorem re_inv_sub_I_mul_ofReal (s : ℂ) (y : ℝ) :
    ((s - Complex.I * (y : ℂ))⁻¹).re = s.re / ‖s - Complex.I * (y : ℂ)‖ ^ 2 := by
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  simp [Complex.sub_re, Complex.mul_re]

/-- **Real part of the Mittag-Leffler expansion of `ProbabilityTheory.expSubLogDeriv`**: for
`s.re < 0`,
$\mathrm{Re}\!\left(\frac{e^s}{e^s - e^{i\theta}}\right) = \frac{1}{2} +
\frac{\mathrm{Re}(s)}{|s - i\theta|^2} +
\sum_{n \ge 1} \left(\frac{\mathrm{Re}(s)}{|s - i(\theta + 2n\pi)|^2} +
\frac{\mathrm{Re}(s)}{|s - i(\theta - 2n\pi)|^2}\right)$. -/
theorem re_expSubLogDeriv_eq {θ : ℝ} {s : ℂ} (hs : s.re < 0) :
    (expSubLogDeriv θ s).re =
      1 / 2 + s.re / ‖s - Complex.I * (θ : ℂ)‖ ^ 2 +
        ∑' n : ℕ+,
          (s.re / ‖s - Complex.I * ((θ + 2 * (n : ℝ) * Real.pi : ℝ) : ℂ)‖ ^ 2 +
            s.re / ‖s - Complex.I * ((θ - 2 * (n : ℝ) * Real.pi : ℝ) : ℂ)‖ ^ 2) := by
  rw [expSubLogDeriv_eq_half_add_tsum hs, Complex.add_re, Complex.add_re, re_inv_sub_I_mul_ofReal]
  have hhalf : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by simp
  rw [hhalf]
  congr 1
  change Complex.reCLM (∑' n : ℕ+, _) = _
  rw [Complex.reCLM.map_tsum (summable_expSubLogDeriv_terms hs)]
  refine tsum_congr fun n ↦ ?_
  rw [Complex.reCLM_apply, Complex.add_re, re_inv_sub_I_mul_ofReal, re_inv_sub_I_mul_ofReal]

/-- **Single-pole lower bound**: for `s.re < 0` and every `θ : ℝ`,
$-\mathrm{Re}(s) / |s - i\theta|^2 \le \frac{1}{2} - \mathrm{Re}(e^s / (e^s - e^{i\theta}))$. -/
theorem neg_re_div_norm_sq_le_half_sub_re_expSubLogDeriv {θ : ℝ} {s : ℂ} (hs : s.re < 0) :
    -s.re / ‖s - Complex.I * (θ : ℂ)‖ ^ 2 ≤ 1 / 2 - (expSubLogDeriv θ s).re := by
  rw [re_expSubLogDeriv_eq hs]
  have htail : ∑' n : ℕ+,
      (s.re / ‖s - Complex.I * ((θ + 2 * (n : ℝ) * Real.pi : ℝ) : ℂ)‖ ^ 2 +
        s.re / ‖s - Complex.I * ((θ - 2 * (n : ℝ) * Real.pi : ℝ) : ℂ)‖ ^ 2) ≤ 0 :=
    tsum_nonpos fun n ↦ add_nonpos
      (div_nonpos_of_nonpos_of_nonneg hs.le (sq_nonneg _))
      (div_nonpos_of_nonpos_of_nonneg hs.le (sq_nonneg _))
  rw [neg_div]
  linarith

end PoissonCotangent

/-! ### Concrete `N = 1` and `N = 2` witnesses -/

section Witnesses

/-- **`N = 1` characteristic polynomial witness**: the diagonal unitary matrix `diag(1) ∈ U(1)`
has characteristic polynomial `X - 1`. -/
theorem unitaryCharPoly_unitaryTorusDiag_one_zero :
    unitaryCharPoly (TauCeti.unitaryTorusDiag 1 ![0]) = Polynomial.X - 1 := by
  rw [unitaryCharPoly_unitaryTorusDiag, Fin.prod_univ_one]
  simp

/-- **`N = 1` logarithmic derivative witness**: at `z = 0`, `unitaryLogDeriv (diag(1)) 0 = -1`. -/
theorem unitaryLogDeriv_unitaryTorusDiag_one_zero_at_zero :
    unitaryLogDeriv (TauCeti.unitaryTorusDiag 1 ![0]) 0 = -1 := by
  rw [unitaryLogDeriv_unitaryTorusDiag_of_norm_ne_one _ (by simp), Fin.sum_univ_one]
  simp

/-- **`N = 2` characteristic polynomial witness**: `diag(1, -1) ∈ U(2)` has characteristic
polynomial `X ^ 2 - 1`. -/
theorem unitaryCharPoly_unitaryTorusDiag_two_zero_pi :
    unitaryCharPoly (TauCeti.unitaryTorusDiag 2 ![0, Real.pi]) = Polynomial.X ^ 2 - 1 := by
  rw [unitaryCharPoly_unitaryTorusDiag, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, map_one]
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  rw [hpi, map_neg, map_one, sub_neg_eq_add]
  ring

/-- **`N = 2` vanishing logarithmic derivative witness**: `diag(1, -1) ∈ U(2)` satisfies
`unitaryLogDeriv (diag(1, -1)) 0 = 0`. -/
theorem unitaryLogDeriv_unitaryTorusDiag_two_zero_pi_zero :
    unitaryLogDeriv (TauCeti.unitaryTorusDiag 2 ![0, Real.pi]) 0 = 0 := by
  rw [unitaryLogDeriv_unitaryTorusDiag_of_norm_ne_one _ (by simp), Fin.sum_univ_two]
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  simp [hpi]

/-- **`N = 2` nonvanishing logarithmic derivative witness**: `diag(1, -1) ∈ U(2)` satisfies
`unitaryLogDeriv (diag(1, -1)) (1 / 2) = -4 / 3 ≠ 0`. -/
theorem unitaryLogDeriv_unitaryTorusDiag_two_zero_pi_half :
    unitaryLogDeriv (TauCeti.unitaryTorusDiag 2 ![0, Real.pi]) (1 / 2) = -(4 / 3 : ℂ) ∧
      unitaryLogDeriv (TauCeti.unitaryTorusDiag 2 ![0, Real.pi]) (1 / 2) ≠ 0 := by
  have hnorm : ‖(1 / 2 : ℂ)‖ ≠ 1 := by norm_num
  have heval :
      unitaryLogDeriv (TauCeti.unitaryTorusDiag 2 ![0, Real.pi]) (1 / 2) = -(4 / 3 : ℂ) := by
    rw [unitaryLogDeriv_unitaryTorusDiag_of_norm_ne_one _ hnorm, Fin.sum_univ_two]
    have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, hpi, sub_neg_eq_add]
    norm_num
  exact ⟨heval, by rw [heval]; norm_num⟩

/-- **Concrete witness for `ProbabilityTheory.expSubLogDeriv`**: at `s = -log 2` (`s.re < 0`),
`expSubLogDeriv 0 (-log 2) = -1` and `expSubLogDeriv π (-log 2) = 1 / 3`. -/
theorem expSubLogDeriv_witness :
    expSubLogDeriv 0 (-(Real.log 2 : ℂ)) = -1 ∧
      expSubLogDeriv Real.pi (-(Real.log 2 : ℂ)) = 1 / 3 := by
  have hexp : Complex.exp (-(Real.log 2 : ℂ)) = 1 / 2 := by
    rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  constructor
  · rw [expSubLogDeriv_def, hexp]; simp; norm_num
  · rw [expSubLogDeriv_def, hexp, hpi]; norm_num

end Witnesses

end ProbabilityTheory
