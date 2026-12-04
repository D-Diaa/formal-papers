module

public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# $\ell_\infty$ Operator Perturbation, Minimum-Norm Lasso Selection, and Primal–Dual Witness

This module develops vector and matrix $\ell_\infty$ perturbation theory under Mathlib's
`Matrix.Norms.Operator` ($\ell_\infty$ operator norm), the quadratic empirical-Gram reformulation
and minimum-$\ell_2$-norm selection rule for the Lasso, and the Primal–Dual Witness (PDW)
optimality and support-certification framework on arbitrary finite index types:

1. **Vector $\ell_\infty$ and matrix $\ell_\infty$ operator norm API**: row-sum characterizations
   (`Matrix.sum_abs_row_le_linfty_opNorm`, `Matrix.linfty_opNorm_le_iff`), entrywise and
   $\ell_\infty$/$\ell_1$ duality bounds, and submatrix contraction
   (`Matrix.linfty_opNorm_submatrix_le`).
2. **Neumann invertibility and inverse perturbation in `Matrix.Norms.Operator`**:
   `Matrix.isUnit_one_add_of_linfty_opNorm_lt_one`, `Matrix.linfty_opNorm_inv_one_add_le`,
   `Matrix.isUnit_add_of_linfty_opNorm_inv_mul_lt_one`, `Matrix.linfty_opNorm_inv_add_le`,
   `Matrix.linfty_opNorm_inv_add_sub_inv_le`, and strict positivity `Matrix.linfty_opNorm_inv_pos`.
3. **Quadratic Lasso program, Fermat KKT conditions, and minimum-$\ell_2$-norm selector**:
   `Matrix.quadLassoObj`, `Matrix.IsQuadLassoMinimizer`, equivalence
   `Matrix.isLassoMinimizer_iff_isQuadLassoMinimizer` with `IsLassoMinimizer Matrix`, first-order
   coordinatewise KKT conditions, and existence and uniqueness of the canonical
   minimum-$\ell_2$-norm Lasso minimizer `Matrix.minNormLasso` (`Matrix.existsUnique_minNormLasso`)
   for all $\lambda \ge 0$.
4. **Primal–Dual Witness construction and certification**: `Matrix.pdwActiveOracle`,
   `Matrix.pdwPrimalMargin`, `Matrix.pdwDualMargin`, the strict uniqueness and signed-support
   recovery theorem `Matrix.pdw_unique_minimizer`, and its specialization
   `Matrix.pdw_minNormLasso_eq` to `Matrix.minNormLasso`.
5. **Nontrivial positive, negative, and sharpness witnesses**: exact PDW certification on
   `Matrix.hadamardTwo`, failure of uniqueness/optimality when either `Matrix.pdwDualMargin` or
   `Matrix.pdwPrimalMargin` is nonpositive, and sharp $2 \times 2$ Neumann inverse-perturbation and
   unit-norm singularity witnesses.

## Main declarations

- `Matrix.linfty_opNorm_one_le`, `Matrix.sum_abs_row_le_linfty_opNorm`,
  `Matrix.linfty_opNorm_le_iff`, `Matrix.abs_dotProduct_le_norm_mul_vecL1Norm`,
  `Matrix.linfty_opNorm_le_card_mul_of_forall_abs_le`, `Matrix.norm_le_vecL1Norm`,
  `Matrix.vecL1Norm_le_card_mul_norm`, `Matrix.linfty_opNorm_submatrix_le`.
- `Matrix.isUnit_one_add_of_linfty_opNorm_lt_one`, `Matrix.linfty_opNorm_inv_one_add_le`,
  `Matrix.isUnit_add_of_linfty_opNorm_inv_mul_lt_one`, `Matrix.linfty_opNorm_inv_add_le`,
  `Matrix.linfty_opNorm_inv_add_sub_inv_le`, `Matrix.linfty_opNorm_inv_pos`.
- `Matrix.quadLassoObj`, `Matrix.IsQuadLassoMinimizer`,
  `Matrix.isLassoMinimizer_iff_isQuadLassoMinimizer`, `Matrix.posSemidef_empiricalGram`,
  `Matrix.IsQuadLassoMinimizer.mulVec_sub_add_lam_eq_zero`,
  `Matrix.IsQuadLassoMinimizer.abs_sub_mulVec_le`, `Matrix.existsUnique_minNormLasso`,
  `Matrix.minNormLasso`, `Matrix.minNormLasso_isLassoMinimizer`,
  `Matrix.minNormLasso_vecL2NormSq_le`, `Matrix.eq_minNormLasso_of_unique`.
- `Matrix.pdwActiveOracle`, `Matrix.pdwPrimalMargin`, `Matrix.pdwDualMargin`,
  `Matrix.pdw_unique_minimizer`, `Matrix.pdw_minNormLasso_eq`.
- `Matrix.hadamardTwo_pdw_minNormLasso_eq`,
  `Matrix.hadamardTwo_pdwDualMargin_nonpos_not_minimizer`,
  `Matrix.hadamardTwo_pdwPrimalMargin_nonpos_not_minimizer`,
  `Matrix.neumann_fin_two_sharp_witness`,
  `Matrix.not_isUnit_one_add_fin_two_norm_one_witness`.
-/

public section

open scoped NNReal

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Vector $\ell_\infty$ and matrix $\ell_\infty$ operator norm API -/

section VecInfAndLinftyOpNorm

open scoped Matrix.Norms.Operator

variable {J m n m' n' : Type*} [Fintype J] [Fintype m] [Fintype n]

/-- The $\ell_\infty$ operator norm of the identity matrix is at most `1`
(even when `m` is empty). -/
lemma linfty_opNorm_one_le [DecidableEq m] : ‖(1 : Matrix m m ℝ)‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def, ← NNReal.coe_one, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Matrix.one_apply_ne hji.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Every absolute row sum $\sum_j |M_{i,j}|$ is bounded by `‖M‖` under `Matrix.Norms.Operator`. -/
lemma sum_abs_row_le_linfty_opNorm (M : Matrix m n ℝ) (i : m) :
    (∑ j : n, |M i j|) ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hs : (∑ j : n, |M i j|) = ((∑ j : n, ‖M i j‖₊ : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
  rw [hs, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun r : m ↦ ∑ j : n, ‖M r j‖₊) (Finset.mem_univ i)

/-- Row-sum characterization `‖M‖ ≤ r` for $r \ge 0$ under `Matrix.Norms.Operator`. -/
lemma linfty_opNorm_le_iff {M : Matrix m n ℝ} {r : ℝ} (hr : 0 ≤ r) :
    ‖M‖ ≤ r ↔ ∀ i : m, (∑ j : n, |M i j|) ≤ r := by
  refine ⟨fun h i ↦ (sum_abs_row_le_linfty_opNorm M i).trans h, fun h ↦ ?_⟩
  rw [Matrix.linfty_opNorm_def]
  lift r to ℝ≥0 using hr
  rw [NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  simpa only [coe_nnNorm, Real.norm_eq_abs] using h i

/-- Hölder $\ell_\infty$–$\ell_1$ duality bound $|u \cdot v| \le \|u\|_\infty \|v\|_1$. -/
theorem abs_dotProduct_le_norm_mul_vecL1Norm (u v : J → ℝ) :
    |dotProduct u v| ≤ ‖u‖ * vecL1Norm v := by
  rw [dotProduct, vecL1Norm_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, ← Real.norm_eq_abs (u j)]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm u j) (abs_nonneg (v j))

/-- Entrywise bound $|M_{i,j}| \le C$ ($C \ge 0$) implies `‖M‖ ≤ |n| * C`. -/
theorem linfty_opNorm_le_card_mul_of_forall_abs_le {M : Matrix m n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ i j, |M i j| ≤ C) : ‖M‖ ≤ (Fintype.card n : ℝ) * C := by
  rw [linfty_opNorm_le_iff (mul_nonneg (Nat.cast_nonneg _) hC)]
  intro i
  calc ∑ j : n, |M i j|
    _ ≤ ∑ _j : n, C := Finset.sum_le_sum fun j _ ↦ hM i j
    _ = (Fintype.card n : ℝ) * C := by simp [Finset.sum_const, nsmul_eq_mul]

/-- The $\ell_\infty$ vector norm is bounded above by the $\ell_1$ vector norm. -/
lemma norm_le_vecL1Norm (v : J → ℝ) : ‖v‖ ≤ vecL1Norm v := by
  rw [pi_norm_le_iff_of_nonneg (vecL1Norm_nonneg v), vecL1Norm_def]
  intro j
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (v k)) (Finset.mem_univ j)

/-- The $\ell_1$ vector norm is bounded above by $|J| \cdot \|v\|_\infty$. -/
lemma vecL1Norm_le_card_mul_norm (v : J → ℝ) :
    vecL1Norm v ≤ (Fintype.card J : ℝ) * ‖v‖ := by
  rw [vecL1Norm_def]
  calc ∑ j : J, |v j|
    _ ≤ ∑ _j : J, ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v j
    _ = (Fintype.card J : ℝ) * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Submatrix contraction under `Matrix.Norms.Operator` for arbitrary row selection and injective
column selection. -/
theorem linfty_opNorm_submatrix_le [Fintype m'] [Fintype n'] (M : Matrix m n ℝ) (f : m' → m)
    {g : n' → n} (hg : Function.Injective g) :
    ‖M.submatrix f g‖ ≤ ‖M‖ := by
  classical
  rw [linfty_opNorm_le_iff (norm_nonneg M)]
  intro i'
  calc ∑ j' : n', |M (f i') (g j')|
    _ = ∑ j ∈ Finset.univ.image g, |M (f i') j| :=
        (Finset.sum_image (f := fun j ↦ |M (f i') j|) fun _ _ _ _ hab ↦ hg hab).symm
    _ ≤ ∑ j : n, |M (f i') j| :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
    _ ≤ ‖M‖ := sum_abs_row_le_linfty_opNorm M (f i')

end VecInfAndLinftyOpNorm

/-! ### 2. Neumann invertibility and inverse perturbation bounds in `Matrix.Norms.Operator` -/

section NeumannPerturbation

open scoped Matrix.Norms.Operator

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Contractive lower bound $\|(I + B) w\|_\infty \ge (1 - \|B\|_\infty) \|w\|_\infty$. -/
private lemma one_sub_linfty_opNorm_mul_norm_le (B : Matrix m m ℝ) (w : m → ℝ) :
    (1 - ‖B‖) * ‖w‖ ≤ ‖(1 + B) *ᵥ w‖ := by
  have hw : w = (1 + B) *ᵥ w - B *ᵥ w := by
    rw [add_mulVec, one_mulVec, add_sub_cancel_right]
  have htri : ‖w‖ ≤ ‖(1 + B) *ᵥ w‖ + ‖B *ᵥ w‖ := by
    conv_lhs => rw [hw]
    exact norm_sub_le _ _
  have hmul : ‖B *ᵥ w‖ ≤ ‖B‖ * ‖w‖ := Matrix.linfty_opNorm_mulVec B w
  linarith

/-- **Neumann invertibility criterion**: if `‖B‖ < 1` under `Matrix.Norms.Operator`, then
`1 + B` is invertible. -/
theorem isUnit_one_add_of_linfty_opNorm_lt_one {B : Matrix m m ℝ} (hB : ‖B‖ < 1) :
    IsUnit (1 + B) := by
  rw [← mulVec_injective_iff_isUnit]
  intro u v huv
  have hw0 : (1 + B) *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
  have hlow := one_sub_linfty_opNorm_mul_norm_le B (u - v)
  rw [hw0, norm_zero] at hlow
  have hle : ‖u - v‖ ≤ 0 := nonpos_of_mul_nonpos_right hlow (sub_pos.mpr hB)
  have h0 : ‖u - v‖ = 0 := le_antisymm hle (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- **Neumann resolvent norm bound**: if `‖B‖ < 1` under `Matrix.Norms.Operator`, then
`‖(1 + B)⁻¹‖ ≤ 1 / (1 - ‖B‖)`. -/
theorem linfty_opNorm_inv_one_add_le {B : Matrix m m ℝ} (hB : ‖B‖ < 1) :
    ‖(1 + B)⁻¹‖ ≤ 1 / (1 - ‖B‖) := by
  have hUnit : IsUnit (1 + B) := isUnit_one_add_of_linfty_opNorm_lt_one hB
  have hDet : IsUnit (1 + B).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  have hMul : (1 + B) * (1 + B)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hDet
  have hInv : (1 + B)⁻¹ = 1 - B * (1 + B)⁻¹ := by
    rw [add_mul, one_mul] at hMul
    exact eq_sub_of_add_eq hMul
  have hBound : ‖(1 + B)⁻¹‖ ≤ 1 + ‖B‖ * ‖(1 + B)⁻¹‖ := by
    calc ‖(1 + B)⁻¹‖
      _ = ‖1 - B * (1 + B)⁻¹‖ := congrArg norm hInv
      _ ≤ ‖(1 : Matrix m m ℝ)‖ + ‖B * (1 + B)⁻¹‖ := norm_sub_le _ _
      _ ≤ 1 + ‖B‖ * ‖(1 + B)⁻¹‖ :=
          add_le_add linfty_opNorm_one_le (Matrix.linfty_opNorm_mul B (1 + B)⁻¹)
  rw [le_div_iff₀ (sub_pos.mpr hB)]
  linarith

/-- **Additive matrix perturbation invertibility**: if `A` is invertible and
`‖A⁻¹‖ * ‖E‖ < 1` under `Matrix.Norms.Operator`, then `A + E` is invertible. -/
theorem isUnit_add_of_linfty_opNorm_inv_mul_lt_one {A E : Matrix m m ℝ} (hA : IsUnit A)
    (hE : ‖A⁻¹‖ * ‖E‖ < 1) : IsUnit (A + E) := by
  have hDetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hFac : A + E = A * (1 + A⁻¹ * E) := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hDetA, one_mul]
  have hNorm : ‖A⁻¹ * E‖ < 1 := (Matrix.linfty_opNorm_mul A⁻¹ E).trans_lt hE
  rw [hFac]
  exact hA.mul (isUnit_one_add_of_linfty_opNorm_lt_one hNorm)

/-- **Perturbed inverse norm bound**: if `A` is invertible and `‖A⁻¹‖ * ‖E‖ < 1` under
`Matrix.Norms.Operator`, then `‖(A + E)⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖E‖)`. -/
theorem linfty_opNorm_inv_add_le {A E : Matrix m m ℝ} (hA : IsUnit A)
    (hE : ‖A⁻¹‖ * ‖E‖ < 1) :
    ‖(A + E)⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖E‖) := by
  have hDetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hNorm : ‖A⁻¹ * E‖ < 1 := (Matrix.linfty_opNorm_mul A⁻¹ E).trans_lt hE
  have hUnitB : IsUnit (1 + A⁻¹ * E) := isUnit_one_add_of_linfty_opNorm_lt_one hNorm
  have hDetB : IsUnit (1 + A⁻¹ * E).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnitB
  have hFac : A + E = A * (1 + A⁻¹ * E) := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hDetA, one_mul]
  have hInvEq : (A + E)⁻¹ = (1 + A⁻¹ * E)⁻¹ * A⁻¹ := by
    refine Matrix.inv_eq_right_inv (A := A + E) (B := (1 + A⁻¹ * E)⁻¹ * A⁻¹) ?_
    rw [hFac, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + A⁻¹ * E),
      Matrix.mul_nonsing_inv _ hDetB, one_mul, Matrix.mul_nonsing_inv A hDetA]
  have hDenPos : 0 < 1 - ‖A⁻¹‖ * ‖E‖ := sub_pos.mpr hE
  have hFrac : 1 / (1 - ‖A⁻¹ * E‖) ≤ 1 / (1 - ‖A⁻¹‖ * ‖E‖) :=
    one_div_le_one_div_of_le hDenPos (by linarith [Matrix.linfty_opNorm_mul A⁻¹ E])
  calc ‖(A + E)⁻¹‖
    _ = ‖(1 + A⁻¹ * E)⁻¹ * A⁻¹‖ := congrArg norm hInvEq
    _ ≤ ‖(1 + A⁻¹ * E)⁻¹‖ * ‖A⁻¹‖ := Matrix.linfty_opNorm_mul (1 + A⁻¹ * E)⁻¹ A⁻¹
    _ ≤ (1 / (1 - ‖A⁻¹ * E‖)) * ‖A⁻¹‖ :=
        mul_le_mul_of_nonneg_right (linfty_opNorm_inv_one_add_le hNorm) (norm_nonneg A⁻¹)
    _ ≤ (1 / (1 - ‖A⁻¹‖ * ‖E‖)) * ‖A⁻¹‖ :=
        mul_le_mul_of_nonneg_right hFrac (norm_nonneg A⁻¹)
    _ = ‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖E‖) := by ring

/-- **Perturbed inverse difference bound**: if `A` is invertible and `‖A⁻¹‖ * ‖E‖ < 1` under
`Matrix.Norms.Operator`, then `‖(A + E)⁻¹ - A⁻¹‖ ≤ ‖A⁻¹‖ ^ 2 * ‖E‖ / (1 - ‖A⁻¹‖ * ‖E‖)`. -/
theorem linfty_opNorm_inv_add_sub_inv_le {A E : Matrix m m ℝ} (hA : IsUnit A)
    (hE : ‖A⁻¹‖ * ‖E‖ < 1) :
    ‖(A + E)⁻¹ - A⁻¹‖ ≤ ‖A⁻¹‖ ^ 2 * ‖E‖ / (1 - ‖A⁻¹‖ * ‖E‖) := by
  have hDetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hAE : IsUnit (A + E) := isUnit_add_of_linfty_opNorm_inv_mul_lt_one hA hE
  have hDetAE : IsUnit (A + E).det := (Matrix.isUnit_iff_isUnit_det _).mp hAE
  have hRes : (A + E)⁻¹ - A⁻¹ = -((A + E)⁻¹ * E * A⁻¹) := by
    calc (A + E)⁻¹ - A⁻¹
      _ = (A + E)⁻¹ * (A - (A + E)) * A⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hDetA,
            Matrix.mul_one, Matrix.nonsing_inv_mul (A + E) hDetAE, Matrix.one_mul]
      _ = -((A + E)⁻¹ * E * A⁻¹) := by
          rw [show A - (A + E) = -E by abel, Matrix.mul_neg, Matrix.neg_mul]
  calc ‖(A + E)⁻¹ - A⁻¹‖
    _ = ‖(A + E)⁻¹ * E * A⁻¹‖ := by rw [hRes, norm_neg]
    _ ≤ ‖(A + E)⁻¹ * E‖ * ‖A⁻¹‖ := Matrix.linfty_opNorm_mul _ _
    _ ≤ (‖(A + E)⁻¹‖ * ‖E‖) * ‖A⁻¹‖ :=
        mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg A⁻¹)
    _ ≤ (‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖E‖) * ‖E‖) * ‖A⁻¹‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (linfty_opNorm_inv_add_le hA hE) (norm_nonneg E))
          (norm_nonneg A⁻¹)
    _ = ‖A⁻¹‖ ^ 2 * ‖E‖ / (1 - ‖A⁻¹‖ * ‖E‖) := by ring

/-- Every invertible matrix on a nonempty finite index type has strictly positive
`Matrix.Norms.Operator` inverse norm. -/
theorem linfty_opNorm_inv_pos [Nonempty m] {A : Matrix m m ℝ} (hA : IsUnit A) :
    0 < ‖A⁻¹‖ := by
  have hDet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have h1 : (1 : ℝ) ≤ ‖A‖ * ‖A⁻¹‖ := by
    calc (1 : ℝ)
      _ = ‖(1 : Matrix m m ℝ)‖ := norm_one.symm
      _ = ‖A * A⁻¹‖ := by rw [Matrix.mul_nonsing_inv A hDet]
      _ ≤ ‖A‖ * ‖A⁻¹‖ := Matrix.linfty_opNorm_mul A A⁻¹
  by_contra hle
  push Not at hle
  have h0 : ‖A‖ * ‖A⁻¹‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg A) hle
  linarith

end NeumannPerturbation

/-! ### 3. Quadratic Lasso objective, Fermat KKT conditions, and minimum-`ℓ_2`-norm selector -/

section QuadLassoAndMinNorm

variable {M J : Type*} [Fintype M] [Fintype J]

/-- Quadratic Gram-form Lasso objective
$\frac{1}{2} b^\top \Sigma b - a^\top b + \lambda \|b\|_1$. -/
@[expose] noncomputable def quadLassoObj (Sgm : Matrix J J ℝ) (a : J → ℝ) (lam : ℝ)
    (b : J → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct b (Sgm.mulVec b) - dotProduct a b + lam * vecL1Norm b

/-- Definitional unfolding of `Matrix.quadLassoObj`. -/
lemma quadLassoObj_def (Sgm : Matrix J J ℝ) (a : J → ℝ) (lam : ℝ) (b : J → ℝ) :
    quadLassoObj Sgm a lam b =
      (1 / 2 : ℝ) * dotProduct b (Sgm.mulVec b) - dotProduct a b + lam * vecL1Norm b := rfl

/-- Evaluating `Matrix.quadLassoObj` at `0` gives `0`. -/
@[simp, grind =] lemma quadLassoObj_zero_right (Sgm : Matrix J J ℝ) (a : J → ℝ) (lam : ℝ) :
    quadLassoObj Sgm a lam 0 = 0 := by
  simp [quadLassoObj]

/-- Global minimizer predicate for `Matrix.quadLassoObj`. -/
@[expose] def IsQuadLassoMinimizer (Sgm : Matrix J J ℝ) (a : J → ℝ) (lam : ℝ)
    (θHat : J → ℝ) : Prop :=
  ∀ b : J → ℝ, quadLassoObj Sgm a lam θHat ≤ quadLassoObj Sgm a lam b

/-- Definitional unfolding of `Matrix.IsQuadLassoMinimizer`. -/
lemma isQuadLassoMinimizer_def (Sgm : Matrix J J ℝ) (a : J → ℝ) (lam : ℝ) (θHat : J → ℝ) :
    IsQuadLassoMinimizer Sgm a lam θHat =
      (∀ b : J → ℝ, quadLassoObj Sgm a lam θHat ≤ quadLassoObj Sgm a lam b) := rfl

/-- Characterization of `Matrix.IsQuadLassoMinimizer`. -/
@[simp, grind =] lemma isQuadLassoMinimizer_iff {Sgm : Matrix J J ℝ} {a : J → ℝ} {lam : ℝ}
    {θHat : J → ℝ} :
    IsQuadLassoMinimizer Sgm a lam θHat ↔
      ∀ b : J → ℝ, quadLassoObj Sgm a lam θHat ≤ quadLassoObj Sgm a lam b := Iff.rfl

/-- Applying `Matrix.IsQuadLassoMinimizer` to an arbitrary competitor vector. -/
lemma IsQuadLassoMinimizer.le {Sgm : Matrix J J ℝ} {a : J → ℝ} {lam : ℝ} {θHat : J → ℝ}
    (h : IsQuadLassoMinimizer Sgm a lam θHat) (b : J → ℝ) :
    quadLassoObj Sgm a lam θHat ≤ quadLassoObj Sgm a lam b := h b

/-- Exact identity relating `lassoObjective Matrix` and `Matrix.quadLassoObj`. -/
lemma lassoObjective_eq_quadLassoObj_add [Nonempty M] (X : Matrix M J ℝ) (y : M → ℝ) (lam : ℝ)
    (b : J → ℝ) :
    lassoObjective X y lam b =
      quadLassoObj (empiricalGram X) ((1 / (Fintype.card M : ℝ)) • Xᵀ.mulVec y) lam b +
        (1 / (2 * (Fintype.card M : ℝ))) * ∑ i : M, (y i) ^ 2 := by
  have hM_ne : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h_quad : (1 / (2 * (Fintype.card M : ℝ))) * ∑ i : M, (X.mulVec b i) ^ 2 =
      (1 / 2 : ℝ) * dotProduct b ((empiricalGram X).mulVec b) := by
    rw [← designNormSq_eq_dotProduct_empiricalGram, designNormSq_def]
    ring
  have h_cross : (1 / (Fintype.card M : ℝ)) * ∑ i : M, y i * X.mulVec b i =
      dotProduct ((1 / (Fintype.card M : ℝ)) • Xᵀ.mulVec y) b := by
    change (1 / (Fintype.card M : ℝ)) * dotProduct y (X.mulVec b) =
      dotProduct ((1 / (Fintype.card M : ℝ)) • Xᵀ.mulVec y) b
    rw [smul_dotProduct, smul_eq_mul, dotProduct_mulVec]
    congr 2
    ext j
    simp [vecMul, mulVec, dotProduct, mul_comm]
  have h_expand : (1 / (2 * (Fintype.card M : ℝ))) * ∑ i : M, (y i - X.mulVec b i) ^ 2 =
      (1 / (2 * (Fintype.card M : ℝ))) * ∑ i : M, (y i) ^ 2 -
        (1 / (Fintype.card M : ℝ)) * ∑ i : M, y i * X.mulVec b i +
          (1 / (2 * (Fintype.card M : ℝ))) * ∑ i : M, (X.mulVec b i) ^ 2 := by
    have hpt : ∀ i : M, (y i - X.mulVec b i) ^ 2 =
        (y i) ^ 2 - 2 * (y i * X.mulVec b i) + (X.mulVec b i) ^ 2 := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
  rw [lassoObjective_def, quadLassoObj_def, h_expand, h_quad, h_cross]
  ring

/-- Equivalence between `IsLassoMinimizer Matrix` and `Matrix.IsQuadLassoMinimizer`. -/
theorem isLassoMinimizer_iff_isQuadLassoMinimizer [Nonempty M] (X : Matrix M J ℝ) (y : M → ℝ)
    (lam : ℝ) (b : J → ℝ) :
    IsLassoMinimizer X y lam b ↔
      IsQuadLassoMinimizer (empiricalGram X) ((1 / (Fintype.card M : ℝ)) • Xᵀ.mulVec y) lam b := by
  rw [isLassoMinimizer_iff, isQuadLassoMinimizer_iff]
  refine forall_congr' fun θ ↦ ?_
  rw [lassoObjective_eq_quadLassoObj_add X y lam b, lassoObjective_eq_quadLassoObj_add X y lam θ]
  exact add_le_add_iff_right _

omit [Fintype J] in
/-- Every empirical Gram matrix `empiricalGram X` is positive semidefinite. -/
theorem posSemidef_empiricalGram (X : Matrix M J ℝ) : (empiricalGram X).PosSemidef := by
  refine ⟨isHermitian_iff_isSymm.mpr (empiricalGram_transpose X), fun x ↦ ?_⟩
  have h_eq : (x.sum fun j xj ↦ x.sum fun k xk ↦ star xj * empiricalGram X j k * xk) =
      (1 / (Fintype.card M : ℝ)) * ∑ i : M, (x.sum fun j xj ↦ X i j * xj) ^ 2 := by
    simp only [star_trivial, empiricalGram_apply, Finsupp.sum]
    calc ∑ j ∈ x.support, ∑ k ∈ x.support,
          x j * (1 / (Fintype.card M : ℝ) * ∑ i : M, X i j * X i k) * x k
      _ = ∑ j ∈ x.support, ∑ k ∈ x.support, ∑ i : M,
            (1 / (Fintype.card M : ℝ)) * ((X i j * x j) * (X i k * x k)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = ∑ j ∈ x.support, ∑ i : M, ∑ k ∈ x.support,
            (1 / (Fintype.card M : ℝ)) * ((X i j * x j) * (X i k * x k)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : M, ∑ j ∈ x.support, ∑ k ∈ x.support,
            (1 / (Fintype.card M : ℝ)) * ((X i j * x j) * (X i k * x k)) :=
          Finset.sum_comm
      _ = (1 / (Fintype.card M : ℝ)) * ∑ i : M, (∑ j ∈ x.support, X i j * x j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  rw [h_eq]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma quadLassoObj_add_single_smul {Sgm : Matrix J J ℝ} (hSgm : Sgm.IsSymm)
    (a : J → ℝ) (lam : ℝ) (θ : J → ℝ) (j : J) (t : ℝ) [DecidableEq J] :
    quadLassoObj Sgm a lam (θ + t • Pi.single j (1 : ℝ)) - quadLassoObj Sgm a lam θ =
      t * (Sgm.mulVec θ j - a j) + (1 / 2 : ℝ) * t ^ 2 * Sgm j j +
        lam * (|θ j + t| - |θ j|) := by
  classical
  set e : J → ℝ := Pi.single j (1 : ℝ)
  have hDot_e_r : ∀ v : J → ℝ, dotProduct v e = v j := fun v ↦ by
    simp [e]
  have hDot_e_l : ∀ v : J → ℝ, dotProduct e v = v j := fun v ↦ by
    simp [e]
  have hSym : dotProduct θ (Sgm.mulVec e) = dotProduct e (Sgm.mulVec θ) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hkl : Sgm k l = Sgm l k := by
      simpa only [transpose_apply] using congrFun (congrFun hSgm.eq l) k
    rw [hkl]; ring
  have hQuad : dotProduct (θ + t • e) (Sgm.mulVec (θ + t • e)) - dotProduct θ (Sgm.mulVec θ) =
      2 * t * Sgm.mulVec θ j + t ^ 2 * Sgm j j := by
    rw [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul, hSym, hDot_e_l]
    have hSe : Sgm.mulVec e j = Sgm j j := by simp [mulVec, e]
    rw [hSe]
    ring
  have hLin : dotProduct a (θ + t • e) - dotProduct a θ = t * a j := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hDot_e_r]
    ring
  have hL1 : vecL1Norm (θ + t • e) - vecL1Norm θ = |θ j + t| - |θ j| := by
    rw [vecL1Norm_def, vecL1Norm_def, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single j _ (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
    · simp [e]
    · intro k _ hkj; simp [e, hkj]
  rw [quadLassoObj_def, quadLassoObj_def]
  linear_combination (1 / 2 : ℝ) * hQuad - hLin + lam * hL1

/-- **Fermat active-coordinate KKT condition**: if `θHat` minimizes `quadLassoObj Sgm a lam` for a
symmetric matrix `Sgm`, then at every nonzero coordinate `θHat j ≠ 0`,
`(Sgm *ᵥ θHat) j - a j + lam * sign(θHat j) = 0`. -/
theorem IsQuadLassoMinimizer.mulVec_sub_add_lam_eq_zero {Sgm : Matrix J J ℝ} (hSgm : Sgm.IsSymm)
    {a : J → ℝ} {lam : ℝ} {θHat : J → ℝ} (hMin : IsQuadLassoMinimizer Sgm a lam θHat)
    {j : J} (hj : θHat j ≠ 0) :
    Sgm.mulVec θHat j - a j + lam * (if 0 < θHat j then 1 else -1) = 0 := by
  classical
  set sgn : ℝ := if 0 < θHat j then 1 else -1
  set g : ℝ := Sgm.mulVec θHat j - a j
  set d : ℝ := Sgm j j
  set r : ℝ := g + lam * sgn
  have h_abs_small : ∀ t : ℝ, |t| ≤ |θHat j| → |θHat j + t| - |θHat j| = sgn * t := fun t ht ↦ by
    rcases lt_or_gt_of_ne hj with hneg | hpos
    · have hs : sgn = -1 := ite_eq_right (not_lt.mpr hneg.le)
      rw [abs_of_neg hneg] at ht
      have h1 : θHat j + t ≤ 0 := by linarith [(abs_le.mp ht).2]
      rw [hs, abs_of_neg hneg, abs_of_nonpos h1]; ring
    · have hs : sgn = 1 := ite_eq_left hpos
      rw [abs_of_pos hpos] at ht
      have h1 : 0 ≤ θHat j + t := by linarith [(abs_le.mp ht).1]
      rw [hs, abs_of_pos hpos, abs_of_nonneg h1]; ring
  have h_ineq : ∀ t : ℝ, |t| ≤ |θHat j| → 0 ≤ t * r + (1 / 2 : ℝ) * t ^ 2 * d := fun t ht ↦ by
    have hopt := sub_nonneg.mpr (hMin.le (θHat + t • Pi.single j (1 : ℝ)))
    rw [quadLassoObj_add_single_smul hSgm a lam θHat j t, h_abs_small t ht] at hopt
    linarith
  by_contra hr
  set c : ℝ := min |θHat j| (|r| / (|d| + 1))
  have hc_pos : 0 < c := lt_min (abs_pos.mpr hj) (div_pos (abs_pos.mpr hr) (by positivity))
  set t : ℝ := if 0 < r then -c else c
  have ht_abs : |t| = c := by
    by_cases hrp : 0 < r
    · simp [t, hrp, abs_of_pos hc_pos]
    · simp [t, hrp, abs_of_pos hc_pos]
  have h_main := h_ineq t (ht_abs ▸ min_le_left _ _)
  have htr : t * r = -c * |r| := by
    rcases lt_or_gt_of_ne hr with hrn | hrp
    · simp [t, not_lt.mpr hrn.le, abs_of_neg hrn]
    · simp [t, hrp, abs_of_pos hrp]
  have h_quad : (1 / 2 : ℝ) * t ^ 2 * d ≤ (1 / 2 : ℝ) * c * |r| := by
    have ht2 : t ^ 2 = c ^ 2 := by rw [← sq_abs, ht_abs]
    have hcd : c * |d| ≤ |r| := by
      have h1 : c ≤ |r| / (|d| + 1) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg d)
      have h3 : |r| / (|d| + 1) * |d| ≤ |r| := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg r]
      exact h2.trans h3
    calc (1 / 2 : ℝ) * t ^ 2 * d
      _ ≤ (1 / 2 : ℝ) * t ^ 2 * |d| :=
          mul_le_mul_of_nonneg_left (le_abs_self d) (by positivity)
      _ = (1 / 2 : ℝ) * c * (c * |d|) := by rw [ht2]; ring
      _ ≤ (1 / 2 : ℝ) * c * |r| := mul_le_mul_of_nonneg_left hcd (by positivity)
  linarith [mul_pos hc_pos (abs_pos.mpr hr)]

/-- **Fermat dual-feasibility KKT condition**: if `θHat` minimizes `quadLassoObj Sgm a lam` for a
symmetric matrix `Sgm` and `0 ≤ lam`, then `|a j - (Sgm *ᵥ θHat) j| ≤ lam` for every `j`. -/
theorem IsQuadLassoMinimizer.abs_sub_mulVec_le {Sgm : Matrix J J ℝ} (hSgm : Sgm.IsSymm)
    {a : J → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) {θHat : J → ℝ}
    (hMin : IsQuadLassoMinimizer Sgm a lam θHat) (j : J) :
    |a j - Sgm.mulVec θHat j| ≤ lam := by
  classical
  set g : ℝ := Sgm.mulVec θHat j - a j
  set d : ℝ := Sgm j j
  have h_bound : ∀ t : ℝ, 0 ≤ t * g + (1 / 2 : ℝ) * t ^ 2 * d + lam * |t| := fun t ↦ by
    have hopt := sub_nonneg.mpr (hMin.le (θHat + t • Pi.single j (1 : ℝ)))
    rw [quadLassoObj_add_single_smul hSgm a lam θHat j t] at hopt
    have htri : |θHat j + t| - |θHat j| ≤ |t| := by
      linarith [abs_add_le (θHat j) t]
    nlinarith [mul_le_mul_of_nonneg_left htri hlam]
  have h_neg_le : -g ≤ lam := by
    by_contra hlt
    push Not at hlt
    set t : ℝ := (-g - lam) / (|d| + 1)
    have ht_pos : 0 < t := div_pos (by linarith) (by positivity)
    have ht_main := h_bound t
    rw [abs_of_pos ht_pos] at ht_main
    have htd : t * |d| < -g - lam := by
      have h1 : (-g - lam) * |d| < (-g - lam) * (|d| + 1) := by nlinarith
      simpa [t, div_mul_eq_mul_div] using
        (div_lt_iff₀ (show (0 : ℝ) < |d| + 1 by positivity)).mpr h1
    have hquad : (1 / 2 : ℝ) * t ^ 2 * d ≤ (1 / 2 : ℝ) * t * (-g - lam) := by
      calc (1 / 2 : ℝ) * t ^ 2 * d
        _ ≤ (1 / 2 : ℝ) * t ^ 2 * |d| :=
            mul_le_mul_of_nonneg_left (le_abs_self d) (by positivity)
        _ = (1 / 2 : ℝ) * t * (t * |d|) := by ring
        _ ≤ (1 / 2 : ℝ) * t * (-g - lam) :=
            mul_le_mul_of_nonneg_left htd.le (by positivity)
    have h_pos_gap : 0 < t * (-g - lam) := mul_pos ht_pos (by linarith)
    linarith
  have h_pos_le : g ≤ lam := by
    by_contra hlt
    push Not at hlt
    set s : ℝ := (g - lam) / (|d| + 1)
    have hs_pos : 0 < s := div_pos (by linarith) (by positivity)
    have hs_main := h_bound (-s)
    rw [abs_neg, abs_of_pos hs_pos] at hs_main
    have hsd : s * |d| < g - lam := by
      have h1 : (g - lam) * |d| < (g - lam) * (|d| + 1) := by nlinarith
      simpa [s, div_mul_eq_mul_div] using
        (div_lt_iff₀ (show (0 : ℝ) < |d| + 1 by positivity)).mpr h1
    have hquad : (1 / 2 : ℝ) * (-s) ^ 2 * d ≤ (1 / 2 : ℝ) * s * (g - lam) := by
      calc (1 / 2 : ℝ) * (-s) ^ 2 * d
        _ ≤ (1 / 2 : ℝ) * (-s) ^ 2 * |d| :=
            mul_le_mul_of_nonneg_left (le_abs_self d) (by positivity)
        _ = (1 / 2 : ℝ) * s * (s * |d|) := by ring
        _ ≤ (1 / 2 : ℝ) * s * (g - lam) :=
            mul_le_mul_of_nonneg_left hsd.le (by positivity)
    have h_pos_gap : 0 < s * (g - lam) := mul_pos hs_pos (by linarith)
    linarith
  rw [abs_sub_comm]
  exact abs_le.mpr ⟨by linarith, h_pos_le⟩

private lemma continuous_lassoObjective (X : Matrix M J ℝ) (y : M → ℝ) (lam : ℝ) :
    Continuous (lassoObjective X y lam) := by
  have h_mul : Continuous (fun θ : J → ℝ ↦ X.mulVec θ) := by
    rw [show (fun θ : J → ℝ ↦ X.mulVec θ) = fun θ i ↦ ∑ j : J, X i j * θ j from rfl]
    fun_prop
  have h_l1 : Continuous (fun θ : J → ℝ ↦ vecL1Norm θ) := by
    rw [show (vecL1Norm : (J → ℝ) → ℝ) = fun θ ↦ ∑ j : J, |θ j| from
      funext vecL1Norm_def]
    fun_prop
  rw [show lassoObjective X y lam = fun θ : J → ℝ ↦
      (1 / (2 * (Fintype.card M : ℝ))) * ∑ i : M, (y i - X.mulVec θ i) ^ 2 +
        lam * vecL1Norm θ from funext (lassoObjective_def X y lam)]
  fun_prop

private lemma lassoObjective_convex_combination (X : Matrix M J ℝ) (y : M → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : J → ℝ) :
    lassoObjective X y lam (a • u + b • v) ≤
      a * lassoObjective X y lam u + b * lassoObjective X y lam v := by
  have h_quad_pt : ∀ i : M, (y i - X.mulVec (a • u + b • v) i) ^ 2 ≤
      a * (y i - X.mulVec u i) ^ 2 + b * (y i - X.mulVec v i) ^ 2 := fun i ↦ by
    have h_lin : y i - X.mulVec (a • u + b • v) i =
        a * (y i - X.mulVec u i) + b * (y i - X.mulVec v i) := by
      simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (y i) * hab.symm
    rw [h_lin]
    have h_id : a * (y i - X.mulVec u i) ^ 2 + b * (y i - X.mulVec v i) ^ 2 -
        (a * (y i - X.mulVec u i) + b * (y i - X.mulVec v i)) ^ 2 =
        a * b * ((y i - X.mulVec u i) - (y i - X.mulVec v i)) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']
      ring
    nlinarith [mul_nonneg (mul_nonneg ha hb)
      (sq_nonneg ((y i - X.mulVec u i) - (y i - X.mulVec v i)))]
  have h_l1_pt : ∀ j : J, |(a • u + b • v) j| ≤ a * |u j| + b * |v j| := fun j ↦ by
    calc |(a • u + b • v) j|
      _ = |a * u j + b * v j| := by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      _ ≤ |a * u j| + |b * v j| := abs_add_le _ _
      _ = a * |u j| + b * |v j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h_c0 : (0 : ℝ) ≤ 1 / (2 * (Fintype.card M : ℝ)) := by positivity
  rw [lassoObjective_def, lassoObjective_def, lassoObjective_def]
  have hsum1 := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := (Finset.univ : Finset M)) fun i _ ↦ h_quad_pt i) h_c0
  have hsum2 := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := (Finset.univ : Finset J)) fun j _ ↦ h_l1_pt j) hlam
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1 hsum2
  simp only [vecL1Norm_def, mul_add, mul_left_comm] at hsum1 hsum2 ⊢
  linarith

private lemma exists_lassoMinimizer (X : Matrix M J ℝ) (y : M → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ θ₀ : J → ℝ, IsLassoMinimizer X y lam θ₀ := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · let T : (J → ℝ) →ₗ[ℝ] EuclideanSpace ℝ M :=
      { toFun := fun θ ↦ WithLp.toLp 2 (X.mulVec θ)
        map_add' := fun u v ↦ by ext i; simp [mulVec_add]
        map_smul' := fun c u ↦ by ext i; simp [mulVec_smul] }
    let K : Submodule ℝ (EuclideanSpace ℝ M) := LinearMap.range T
    let yE : EuclideanSpace ℝ M := WithLp.toLp 2 y
    let C : Set (EuclideanSpace ℝ M) := (K : Set (EuclideanSpace ℝ M)) ∩ Metric.closedBall yE ‖yE‖
    have h0C : (0 : EuclideanSpace ℝ M) ∈ C := by
      refine ⟨K.zero_mem, ?_⟩
      simp only [Metric.mem_closedBall, dist_zero_left, le_refl]
    have hK_closed : IsClosed (K : Set (EuclideanSpace ℝ M)) := K.isClosed_of_finiteDimensional
    have hC_compact : IsCompact C := (isCompact_closedBall yE ‖yE‖).inter_left hK_closed
    obtain ⟨z₀, hz₀C, hz₀_min⟩ :=
      hC_compact.exists_isMinOn ⟨0, h0C⟩ (continuous_const.dist continuous_id).continuousOn
    obtain ⟨θ₀, hθ₀_eq⟩ := hz₀C.1
    refine ⟨θ₀, fun θ ↦ ?_⟩
    rw [lassoObjective_zero_lam, lassoObjective_zero_lam]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h_dist_sq : ∀ v : J → ℝ,
        ∑ i : M, (y i - X.mulVec v i) ^ 2 = (dist yE (T v)) ^ 2 := fun v ↦ by
      rw [EuclideanSpace.dist_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [T, yE, Real.dist_eq, sq_abs]
    rw [h_dist_sq θ₀, h_dist_sq θ, hθ₀_eq]
    by_cases hTθ : T θ ∈ Metric.closedBall yE ‖yE‖
    · have hle := hz₀_min ⟨LinearMap.mem_range_self T θ, hTθ⟩
      exact pow_le_pow_left₀ dist_nonneg hle 2
    · rw [Metric.mem_closedBall, dist_comm, not_le] at hTθ
      have h0_le : dist yE z₀ ≤ ‖yE‖ := by
        have hle : dist yE z₀ ≤ dist yE 0 := hz₀_min h0C
        rwa [dist_zero_right] at hle
      exact pow_le_pow_left₀ dist_nonneg (h0_le.trans hTθ.le) 2
  · let R : ℝ := lassoObjective X y lam 0 / lam
    have hR : 0 ≤ R := div_nonneg (lassoObjective_nonneg hlam_pos.le 0) hlam_pos.le
    let B : Set (J → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-R) R
    have hB_compact : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have h0B : (0 : J → ℝ) ∈ B := fun _ _ ↦ by
      simp only [Pi.zero_apply, Set.mem_Icc]
      exact ⟨by linarith, hR⟩
    obtain ⟨θ₀, _, hθ₀_min⟩ :=
      hB_compact.exists_isMinOn ⟨0, h0B⟩ (continuous_lassoObjective X y lam).continuousOn
    refine ⟨θ₀, fun θ ↦ ?_⟩
    by_cases hθB : θ ∈ B
    · exact hθ₀_min hθB
    · have h_l1_gt : R < vecL1Norm θ := by
        by_contra h_le
        push Not at h_le
        exact hθB fun j _ ↦ abs_le.mp <|
          (Finset.single_le_sum (fun k _ ↦ abs_nonneg (θ k)) (Finset.mem_univ j)).trans h_le
      have h_obj_gt : lassoObjective X y lam 0 < lassoObjective X y lam θ := by
        have h_ls : 0 ≤ (1 / (2 * (Fintype.card M : ℝ))) * ∑ i : M, (y i - X.mulVec θ i) ^ 2 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have h_lam_l1 : lassoObjective X y lam 0 < lam * vecL1Norm θ := by
          have := mul_lt_mul_of_pos_left h_l1_gt hlam_pos
          rwa [mul_div_cancel₀ _ hlam_pos.ne'] at this
        have h_eq := lassoObjective_def X y lam θ
        linarith
      exact (hθ₀_min h0B).trans h_obj_gt.le

/-- **Existence and uniqueness of the minimum-$\ell_2$-norm Lasso minimizer** for every design
matrix $X$, response $y$, and penalty $\lambda \ge 0$. -/
theorem existsUnique_minNormLasso (X : Matrix M J ℝ) (y : M → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ∃! θHat : J → ℝ, IsLassoMinimizer X y lam θHat ∧
      ∀ b : J → ℝ, IsLassoMinimizer X y lam b → vecL2NormSq θHat ≤ vecL2NormSq b := by
  obtain ⟨θ₁, hθ₁⟩ := exists_lassoMinimizer X y hlam
  let Smin : Set (J → ℝ) := {θ | IsLassoMinimizer X y lam θ}
  have hSmin_closed : IsClosed Smin := by
    have hSmin_eq : Smin =
        ⋂ b : J → ℝ, {θ | lassoObjective X y lam θ ≤ lassoObjective X y lam b} := by
      ext θ; simp [Smin, isLassoMinimizer_iff]
    rw [hSmin_eq]
    exact isClosed_iInter fun b ↦
      isClosed_le (continuous_lassoObjective X y lam) continuous_const
  have hSmin_convex : Convex ℝ Smin := by
    intro u hu v hv a b ha hb hab θ
    calc lassoObjective X y lam (a • u + b • v)
      _ ≤ a * lassoObjective X y lam u + b * lassoObjective X y lam v :=
          lassoObjective_convex_combination X y hlam ha hb hab u v
      _ ≤ a * lassoObjective X y lam θ + b * lassoObjective X y lam θ :=
          add_le_add (mul_le_mul_of_nonneg_left (hu θ) ha) (mul_le_mul_of_nonneg_left (hv θ) hb)
      _ = lassoObjective X y lam θ := by linear_combination lassoObjective X y lam θ * hab
  let R : ℝ := Real.sqrt (vecL2NormSq θ₁)
  let B : Set (J → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-R) R
  have hB_compact : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_compact : IsCompact (B ∩ Smin) := hB_compact.inter_right hSmin_closed
  have hθ₁B : θ₁ ∈ B := fun j _ ↦ abs_le.mp <| by
    rw [← Real.sqrt_sq (abs_nonneg (θ₁ j)), sq_abs]
    exact Real.sqrt_le_sqrt <|
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (θ₁ k)) (Finset.mem_univ j)
  have h_l2_cont : Continuous (fun θ : J → ℝ ↦ vecL2NormSq θ) := by
    rw [show (fun θ : J → ℝ ↦ vecL2NormSq θ) = fun θ ↦ ∑ j : J, θ j ^ 2 from
      funext fun θ ↦ vecL2NormSq_def θ]
    fun_prop
  obtain ⟨θHat, hθHat_mem, hθHat_min⟩ :=
    hK_compact.exists_isMinOn ⟨θ₁, hθ₁B, hθ₁⟩ h_l2_cont.continuousOn
  have hθHat_global :
      ∀ b : J → ℝ, IsLassoMinimizer X y lam b → vecL2NormSq θHat ≤ vecL2NormSq b := by
    intro b hb
    by_cases hbB : b ∈ B
    · exact hθHat_min ⟨hbB, hb⟩
    · have h_lt : vecL2NormSq θ₁ < vecL2NormSq b := by
        by_contra h_le
        push Not at h_le
        exact hbB fun j _ ↦ abs_le.mp <| by
          rw [← Real.sqrt_sq (abs_nonneg (b j)), sq_abs]
          exact Real.sqrt_le_sqrt <|
            (Finset.single_le_sum (fun k _ ↦ sq_nonneg (b k)) (Finset.mem_univ j)).trans h_le
      exact (hθHat_min ⟨hθ₁B, hθ₁⟩).trans h_lt.le
  refine ⟨θHat, ⟨hθHat_mem.2, hθHat_global⟩, fun θ' ⟨hθ'_min, hθ'_l2⟩ ↦ ?_⟩
  let mid : J → ℝ := (1 / 2 : ℝ) • θHat + (1 / 2 : ℝ) • θ'
  have hmid_min : mid ∈ Smin :=
    hSmin_convex hθHat_mem.2 hθ'_min (by norm_num) (by norm_num) (by norm_num)
  have h_le_mid : vecL2NormSq θHat ≤ vecL2NormSq mid := hθHat_global mid hmid_min
  have h_eq_l2 : vecL2NormSq θ' = vecL2NormSq θHat :=
    le_antisymm (hθ'_l2 θHat hθHat_mem.2) (hθHat_global θ' hθ'_min)
  have h_para : vecL2NormSq (θHat - θ') =
      2 * vecL2NormSq θHat + 2 * vecL2NormSq θ' - 4 * vecL2NormSq mid := by
    simp only [vecL2NormSq_def, Pi.sub_apply, mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h_nonpos : vecL2NormSq (θHat - θ') ≤ 0 := by linarith
  have h0 : vecL2NormSq (θHat - θ') = 0 := le_antisymm h_nonpos (vecL2NormSq_nonneg _)
  exact (sub_eq_zero.mp (vecL2NormSq_eq_zero_iff.mp h0)).symm

/-- Canonical minimum-$\ell_2$-norm Lasso minimizer $\hat{\theta}^\lambda(X, y)$ (returning `0`
when `lam < 0`). -/
noncomputable def minNormLasso (X : Matrix M J ℝ) (y : M → ℝ) (lam : ℝ) : J → ℝ := by
  classical
  exact if hlam : 0 ≤ lam then
    Classical.choose (existsUnique_minNormLasso X y hlam).exists
  else 0

/-- `Matrix.minNormLasso` is a global Lasso minimizer whenever `0 ≤ lam`. -/
theorem minNormLasso_isLassoMinimizer (X : Matrix M J ℝ) (y : M → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) : IsLassoMinimizer X y lam (minNormLasso X y lam) := by
  classical
  have hspec := Classical.choose_spec (existsUnique_minNormLasso X y hlam).exists
  simpa [minNormLasso, dite_eq_left hlam] using hspec.1

/-- `Matrix.minNormLasso` has minimum squared $\ell_2$ norm among all Lasso minimizers. -/
theorem minNormLasso_vecL2NormSq_le (X : Matrix M J ℝ) (y : M → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) {b : J → ℝ} (hb : IsLassoMinimizer X y lam b) :
    vecL2NormSq (minNormLasso X y lam) ≤ vecL2NormSq b := by
  classical
  have hspec := Classical.choose_spec (existsUnique_minNormLasso X y hlam).exists
  simpa [minNormLasso, dite_eq_left hlam] using hspec.2 b hb

/-- Whenever a vector `β` is the unique Lasso minimizer, `Matrix.minNormLasso X y lam = β`. -/
theorem eq_minNormLasso_of_unique {X : Matrix M J ℝ} {y : M → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) {β : J → ℝ} (huniq : ∀ b : J → ℝ, IsLassoMinimizer X y lam b → b = β) :
    minNormLasso X y lam = β :=
  huniq (minNormLasso X y lam) (minNormLasso_isLassoMinimizer X y hlam)

end QuadLassoAndMinNorm

/-! ### 4. Primal–Dual Witness (PDW) construction and uniqueness theorem -/

section PrimalDualWitness

/-- Active-set PDW oracle solution
$\vartheta_A = \Sigma_{A,A}^{-1}(a_A - \lambda q_A)$ on $A \subseteq J$. -/
@[expose] noncomputable def pdwActiveOracle {J : Type*} [DecidableEq J] (Sgm : Matrix J J ℝ)
    (a : J → ℝ) (lam : ℝ) (q : J → ℝ) (A : Finset J) : A → ℝ :=
  (Sgm.submatrix (Subtype.val : A → J) Subtype.val)⁻¹.mulVec (fun j : A ↦ a j.1 - lam * q j.1)

/-- Definitional unfolding of `Matrix.pdwActiveOracle`. -/
lemma pdwActiveOracle_def {J : Type*} [DecidableEq J] (Sgm : Matrix J J ℝ) (a : J → ℝ)
    (lam : ℝ) (q : J → ℝ) (A : Finset J) :
    pdwActiveOracle Sgm a lam q A =
      (Sgm.submatrix (Subtype.val : A → J) Subtype.val)⁻¹.mulVec
        (fun j : A ↦ a j.1 - lam * q j.1) := rfl

/-- Primal KKT margin $\min_{j \in A} q_j \vartheta_{A, j}$
(guarded to `0` when $A = \emptyset$). -/
@[expose] noncomputable def pdwPrimalMargin {J : Type*} [DecidableEq J] (Sgm : Matrix J J ℝ)
    (a : J → ℝ) (lam : ℝ) (q : J → ℝ) (A : Finset J) : ℝ :=
  if hA : A.Nonempty then
    A.inf' hA (fun j ↦ if hj : j ∈ A then q j * pdwActiveOracle Sgm a lam q A ⟨j, hj⟩ else 0)
  else 0

/-- Definitional unfolding of `Matrix.pdwPrimalMargin`. -/
lemma pdwPrimalMargin_def {J : Type*} [DecidableEq J] (Sgm : Matrix J J ℝ) (a : J → ℝ)
    (lam : ℝ) (q : J → ℝ) (A : Finset J) :
    pdwPrimalMargin Sgm a lam q A =
      if hA : A.Nonempty then
        A.inf' hA (fun j ↦ if hj : j ∈ A then q j * pdwActiveOracle Sgm a lam q A ⟨j, hj⟩ else 0)
      else 0 := rfl

/-- Dual KKT margin $\lambda - \max_{j \notin A} |a_j - \Sigma_{j, A} \vartheta_A|$ (guarded to
$\lambda$ when $A^c = \emptyset$). -/
@[expose] noncomputable def pdwDualMargin {J : Type*} [Fintype J] [DecidableEq J]
    (Sgm : Matrix J J ℝ) (a : J → ℝ) (lam : ℝ) (q : J → ℝ) (A : Finset J) : ℝ :=
  let θA := pdwActiveOracle Sgm a lam q A
  if hAc : Aᶜ.Nonempty then lam - Aᶜ.sup' hAc (fun j ↦ |a j - ∑ k : A, Sgm j k.1 * θA k|)
  else lam

/-- Definitional unfolding of `Matrix.pdwDualMargin`. -/
lemma pdwDualMargin_def {J : Type*} [Fintype J] [DecidableEq J] (Sgm : Matrix J J ℝ)
    (a : J → ℝ) (lam : ℝ) (q : J → ℝ) (A : Finset J) :
    pdwDualMargin Sgm a lam q A =
      let θA := pdwActiveOracle Sgm a lam q A
      if hAc : Aᶜ.Nonempty then lam - Aᶜ.sup' hAc (fun j ↦ |a j - ∑ k : A, Sgm j k.1 * θA k|)
      else lam := rfl

/-- **Primal–Dual Witness (PDW) uniqueness and signed-support theorem**: if $\Sigma$ is positive
semidefinite, $\Sigma_{A,A}$ is invertible, $q_A \in \{\pm 1\}^A$, and both PDW margins are
strictly positive, then the zero-padded active oracle $\beta$ is the unique global minimizer of
`Matrix.quadLassoObj Sgm a lam`, has support exactly $A$, and satisfies
$\mathrm{sign}(\beta_A) = q_A$. -/
theorem pdw_unique_minimizer {J : Type*} [Fintype J] [DecidableEq J] {Sgm : Matrix J J ℝ}
    {a : J → ℝ} {lam : ℝ} {q : J → ℝ} {A : Finset J} (hSgm : Sgm.PosSemidef)
    (hUnit : IsUnit (Sgm.submatrix (Subtype.val : A → J) (Subtype.val : A → J)))
    (hq : ∀ j ∈ A, q j = 1 ∨ q j = -1) (hprimal : 0 < pdwPrimalMargin Sgm a lam q A)
    (hdual : 0 < pdwDualMargin Sgm a lam q A) :
    let β : J → ℝ := fun j ↦ if hj : j ∈ A then pdwActiveOracle Sgm a lam q A ⟨j, hj⟩ else 0
    (∀ b : J → ℝ, b ≠ β → quadLassoObj Sgm a lam β < quadLassoObj Sgm a lam b) ∧
      IsQuadLassoMinimizer Sgm a lam β ∧
      Finset.univ.filter (fun j ↦ β j ≠ 0) = A ∧
      ∀ j ∈ A, (if 0 < β j then (1 : ℝ) else -1) = q j := by
  intro β
  set θA : A → ℝ := pdwActiveOracle Sgm a lam q A
  set SgmAA : Matrix A A ℝ := Sgm.submatrix (Subtype.val : A → J) (Subtype.val : A → J)
  have hDetAA : IsUnit SgmAA.det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  have hA_ne : A.Nonempty := by
    by_contra h_empty
    rw [pdwPrimalMargin_def, dite_eq_right h_empty] at hprimal
    exact lt_irrefl 0 hprimal
  have h_primal_pt : ∀ j ∈ A, 0 < q j * β j := by
    intro j hj
    rw [pdwPrimalMargin_def, dite_eq_left hA_ne] at hprimal
    have hle := hprimal.trans_le (Finset.inf'_le _ hj)
    simpa only [β, dite_eq_left hj, θA] using hle
  have h_sgn_A : ∀ j ∈ A, (if 0 < β j then (1 : ℝ) else -1) = q j := by
    intro j hj
    have hqβ := h_primal_pt j hj
    rcases hq j hj with h1 | hm1
    · rw [h1, one_mul] at hqβ; rw [ite_eq_left hqβ, h1]
    · rw [hm1, neg_one_mul, neg_pos] at hqβ; rw [ite_eq_right (not_lt.mpr hqβ.le), hm1]
  have h_q_mul_β : ∀ j ∈ A, q j * β j = |β j| := by
    intro j hj
    have hqβ := h_primal_pt j hj
    rcases hq j hj with h1 | hm1
    · rw [h1, one_mul] at hqβ ⊢; exact (abs_of_pos hqβ).symm
    · rw [hm1, neg_one_mul, neg_pos] at hqβ; rw [hm1, neg_one_mul, abs_of_neg hqβ]
  have h_β_ne : ∀ j ∈ A, β j ≠ 0 := fun j hj h0 ↦ by
    have hqβ := h_primal_pt j hj
    rw [h0, mul_zero] at hqβ
    exact lt_irrefl 0 hqβ
  have h_supp : Finset.univ.filter (fun j ↦ β j ≠ 0) = A := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hne ↦ ?_, h_β_ne j⟩
    by_contra hjA
    exact hne (by simp [β, hjA])
  have h_mulVec_β : ∀ j : J, Sgm.mulVec β j = ∑ k : A, Sgm j k.1 * θA k := fun j ↦ by
    rw [mulVec, dotProduct, ← Finset.sum_add_sum_compl A]
    have h_off : ∑ k ∈ Aᶜ, Sgm j k * β k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [β, Finset.mem_compl.mp hk]
    rw [h_off, add_zero, ← Finset.sum_coe_sort A]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [β, dite_eq_left k.2, θA]
  have h_kkt_A : ∀ j ∈ A, a j - Sgm.mulVec β j = lam * q j := by
    intro j hj
    have h_eq : SgmAA.mulVec θA ⟨j, hj⟩ = a j - lam * q j := by
      have hmul : SgmAA *ᵥ θA = fun k : A ↦ a k.1 - lam * q k.1 := by
        rw [show θA = SgmAA⁻¹.mulVec (fun k : A ↦ a k.1 - lam * q k.1) from rfl,
          mulVec_mulVec, Matrix.mul_nonsing_inv SgmAA hDetAA, one_mulVec]
      exact congr_fun hmul ⟨j, hj⟩
    have h_sum_eq : Sgm.mulVec β j = SgmAA.mulVec θA ⟨j, hj⟩ := by
      rw [h_mulVec_β j]
      rfl
    rw [h_sum_eq, h_eq]
    ring
  have h_lam_pos : 0 < lam := by
    by_cases hAc : Aᶜ.Nonempty
    · rw [pdwDualMargin_def] at hdual
      dsimp only at hdual
      rw [dite_eq_left hAc] at hdual
      have ⟨j₀, hj₀⟩ := hAc
      have h_sup : |a j₀ - ∑ k : A, Sgm j₀ k.1 * θA k| ≤
          Aᶜ.sup' hAc (fun j ↦ |a j - ∑ k : A, Sgm j k.1 * θA k|) :=
        Finset.le_sup' (fun j ↦ |a j - ∑ k : A, Sgm j k.1 * θA k|) hj₀
      linarith [abs_nonneg (a j₀ - ∑ k : A, Sgm j₀ k.1 * θA k)]
    · rw [pdwDualMargin_def] at hdual
      dsimp only at hdual
      rw [dite_eq_right hAc] at hdual
      exact hdual
  have h_kkt_Ac : ∀ j ∉ A, |a j - Sgm.mulVec β j| < lam := by
    intro j hjA
    have hjc : j ∈ Aᶜ := Finset.mem_compl.mpr hjA
    have hAc : Aᶜ.Nonempty := ⟨j, hjc⟩
    rw [pdwDualMargin_def] at hdual
    dsimp only at hdual
    rw [dite_eq_left hAc] at hdual
    have hle : |a j - ∑ k : A, Sgm j k.1 * θA k| ≤
        Aᶜ.sup' hAc (fun r ↦ |a r - ∑ k : A, Sgm r k.1 * θA k|) :=
      Finset.le_sup' (fun r ↦ |a r - ∑ k : A, Sgm r k.1 * θA k|) hjc
    rw [← h_mulVec_β j] at hle
    linarith
  have hSgm_symm : Sgmᵀ = Sgm := isHermitian_iff_isSymm.mp hSgm.isHermitian
  have h_diff_eq : ∀ b : J → ℝ,
      quadLassoObj Sgm a lam b - quadLassoObj Sgm a lam β =
        (1 / 2 : ℝ) * dotProduct (b - β) (Sgm.mulVec (b - β)) +
          ∑ j : J, (lam * (|b j| - |β j|) - (a j - Sgm.mulVec β j) * (b j - β j)) := by
    intro b
    set Δ := b - β
    have hb_eq : b = β + Δ := (add_sub_cancel β b).symm
    have hSym : dotProduct β (Sgm.mulVec Δ) = dotProduct Δ (Sgm.mulVec β) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hkl : Sgm k l = Sgm l k := by
        simpa only [transpose_apply] using congrFun (congrFun hSgm_symm l) k
      rw [hkl]; ring
    have h_quad : dotProduct b (Sgm.mulVec b) - dotProduct β (Sgm.mulVec β) =
        2 * dotProduct Δ (Sgm.mulVec β) + dotProduct Δ (Sgm.mulVec Δ) := by
      conv_lhs => rw [hb_eq]
      rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hSym]
      ring
    have h_lin : dotProduct a b - dotProduct a β = dotProduct a Δ := by
      rw [← dotProduct_sub]
    have h_l1 : vecL1Norm b - vecL1Norm β = ∑ j : J, (|b j| - |β j|) := by
      rw [vecL1Norm_def, vecL1Norm_def, ← Finset.sum_sub_distrib]
    have h_sum_term : lam * (vecL1Norm b - vecL1Norm β) -
        (dotProduct a Δ - dotProduct Δ (Sgm.mulVec β)) =
        ∑ j : J, (lam * (|b j| - |β j|) - (a j - Sgm.mulVec β j) * Δ j) := by
      rw [h_l1, Finset.mul_sum, dotProduct, dotProduct, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [quadLassoObj_def, quadLassoObj_def]
    linear_combination (1 / 2 : ℝ) * h_quad - h_lin + h_sum_term
  have h_term_A : ∀ b : J → ℝ, ∀ j ∈ A,
      0 ≤ lam * (|b j| - |β j|) - (a j - Sgm.mulVec β j) * (b j - β j) := by
    intro b j hj
    rw [h_kkt_A j hj, ← h_q_mul_β j hj]
    have h_id : lam * (|b j| - q j * β j) - lam * q j * (b j - β j) =
        lam * (|b j| - q j * b j) := by ring
    rw [h_id]
    refine mul_nonneg h_lam_pos.le (sub_nonneg.mpr ?_)
    rcases hq j hj with h1 | hm1
    · rw [h1, one_mul]; exact le_abs_self (b j)
    · rw [hm1, neg_one_mul]; exact neg_le_abs (b j)
  have h_term_Ac : ∀ b : J → ℝ, ∀ j ∉ A,
      (lam - |a j - Sgm.mulVec β j|) * |b j| ≤
        lam * (|b j| - |β j|) - (a j - Sgm.mulVec β j) * (b j - β j) := by
    intro b j hjA
    have hβ0 : β j = 0 := by simp [β, hjA]
    rw [hβ0, abs_zero, sub_zero, sub_zero]
    have h_abs : (a j - Sgm.mulVec β j) * b j ≤ |a j - Sgm.mulVec β j| * |b j| := by
      rw [← abs_mul]
      exact le_abs_self _
    linarith
  have h_strict : ∀ b : J → ℝ, b ≠ β → quadLassoObj Sgm a lam β < quadLassoObj Sgm a lam b := by
    intro b hne
    rw [← sub_pos, h_diff_eq b]
    have h_quad_nn : 0 ≤ (1 / 2 : ℝ) * dotProduct (b - β) (Sgm.mulVec (b - β)) :=
      mul_nonneg (by positivity) (by simpa using hSgm.dotProduct_mulVec_nonneg (b - β))
    have h_sum_split : ∑ j : J, (lam * (|b j| - |β j|) - (a j - Sgm.mulVec β j) * (b j - β j)) =
        ∑ j ∈ A, (lam * (|b j| - |β j|) - (a j - Sgm.mulVec β j) * (b j - β j)) +
          ∑ j ∈ Aᶜ, (lam * (|b j| - |β j|) - (a j - Sgm.mulVec β j) * (b j - β j)) := by
      rw [← Finset.sum_add_sum_compl A]
    have h_sum_A_nn : 0 ≤ ∑ j ∈ A, (lam * (|b j| - |β j|) - (a j - Sgm.mulVec β j) * (b j - β j)) :=
      Finset.sum_nonneg fun j hj ↦ h_term_A b j hj
    have h_term_Ac_nn : ∀ j ∈ Aᶜ,
        0 ≤ lam * (|b j| - |β j|) - (a j - Sgm.mulVec β j) * (b j - β j) := fun j hj ↦
      (mul_nonneg (sub_nonneg.mpr (h_kkt_Ac j (Finset.mem_compl.mp hj)).le) (abs_nonneg _)).trans
        (h_term_Ac b j (Finset.mem_compl.mp hj))
    by_cases h_off : ∃ j ∉ A, b j ≠ 0
    · obtain ⟨j₀, hj₀A, hj₀_ne⟩ := h_off
      have hj₀c : j₀ ∈ Aᶜ := Finset.mem_compl.mpr hj₀A
      have h_pos_j₀ : 0 < lam * (|b j₀| - |β j₀|) - (a j₀ - Sgm.mulVec β j₀) * (b j₀ - β j₀) := by
        have h_lt : 0 < (lam - |a j₀ - Sgm.mulVec β j₀|) * |b j₀| :=
          mul_pos (sub_pos.mpr (h_kkt_Ac j₀ hj₀A)) (abs_pos.mpr hj₀_ne)
        exact h_lt.trans_le (h_term_Ac b j₀ hj₀A)
      have h_Ac_pos : 0 < ∑ j ∈ Aᶜ,
          (lam * (|b j| - |β j|) - (a j - Sgm.mulVec β j) * (b j - β j)) :=
        lt_of_lt_of_le h_pos_j₀ (Finset.single_le_sum h_term_Ac_nn hj₀c)
      linarith
    · push Not at h_off
      have h_Δ_off : ∀ j ∉ A, (b - β) j = 0 := fun j hjA ↦ by
        simp [Pi.sub_apply, h_off j hjA, β, hjA]
      let ΔA : A → ℝ := fun k ↦ (b - β) k.1
      have hΔA_ne : ΔA ≠ 0 := by
        intro h0
        apply hne
        ext j
        by_cases hjA : j ∈ A
        · exact sub_eq_zero.mp (congr_fun h0 ⟨j, hjA⟩)
        · exact (sub_eq_zero.mp (h_Δ_off j hjA))
      have h_posDef_AA : SgmAA.PosDef := (hSgm.submatrix Subtype.val).posDef_iff_isUnit.mpr hUnit
      have h_quad_AA_pos : 0 < dotProduct ΔA (SgmAA.mulVec ΔA) := by
        simpa using h_posDef_AA.dotProduct_mulVec_pos hΔA_ne
      have h_quad_eq :
          dotProduct (b - β) (Sgm.mulVec (b - β)) = dotProduct ΔA (SgmAA.mulVec ΔA) := by
        rw [dotProduct, ← Finset.sum_add_sum_compl A]
        have h_zero_off : ∑ j ∈ Aᶜ, (b - β) j * Sgm.mulVec (b - β) j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [h_Δ_off j (Finset.mem_compl.mp hj), zero_mul]
        rw [h_zero_off, add_zero, ← Finset.sum_coe_sort A, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h_mv : Sgm.mulVec (b - β) j.1 = SgmAA.mulVec ΔA j := by
          rw [mulVec, dotProduct, ← Finset.sum_add_sum_compl A]
          have h_off2 : ∑ k ∈ Aᶜ, Sgm j.1 k * (b - β) k = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              rw [h_Δ_off k (Finset.mem_compl.mp hk), mul_zero]
          rw [h_off2, add_zero, ← Finset.sum_coe_sort A]
          rfl
        rw [h_mv]
      have h_Ac_nn : 0 ≤ ∑ j ∈ Aᶜ,
          (lam * (|b j| - |β j|) - (a j - Sgm.mulVec β j) * (b j - β j)) :=
        Finset.sum_nonneg h_term_Ac_nn
      rw [h_quad_eq, h_sum_split]
      linarith
  refine ⟨h_strict, fun b ↦ ?_, h_supp, h_sgn_A⟩
  by_cases h_eq : b = β
  · rw [h_eq]
  · exact (h_strict b h_eq).le

/-- **Empirical PDW certification for `Matrix.minNormLasso`**: when the empirical active Gram block
$\widehat{\Sigma}_{A,A}$ is invertible and both PDW margins of
$(\widehat{\Sigma}, \frac{1}{|M|} X^\top y, \lambda, q, A)$ are strictly positive,
`Matrix.minNormLasso X y lam` equals the zero-padded active oracle, has exact support $A$, and
matches the sign pattern $q$ on $A$. -/
theorem pdw_minNormLasso_eq {M J : Type*} [Fintype M] [Nonempty M] [Fintype J] [DecidableEq J]
    (X : Matrix M J ℝ) (y : M → ℝ) {lam : ℝ} {q : J → ℝ} {A : Finset J}
    (hUnit : IsUnit ((empiricalGram X).submatrix (Subtype.val : A → J) (Subtype.val : A → J)))
    (hq : ∀ j ∈ A, q j = 1 ∨ q j = -1)
    (hprimal : 0 < pdwPrimalMargin (empiricalGram X)
      ((1 / (Fintype.card M : ℝ)) • Xᵀ.mulVec y) lam q A)
    (hdual : 0 < pdwDualMargin (empiricalGram X)
      ((1 / (Fintype.card M : ℝ)) • Xᵀ.mulVec y) lam q A) :
    let a : J → ℝ := (1 / (Fintype.card M : ℝ)) • Xᵀ.mulVec y
    let β : J → ℝ := fun j ↦
      if hj : j ∈ A then pdwActiveOracle (empiricalGram X) a lam q A ⟨j, hj⟩ else 0
    minNormLasso X y lam = β ∧
      Finset.univ.filter (fun j ↦ minNormLasso X y lam j ≠ 0) = A ∧
      ∀ j ∈ A, (if 0 < minNormLasso X y lam j then (1 : ℝ) else -1) = q j := by
  intro a β
  obtain ⟨h_strict, h_min, h_supp, h_sgn⟩ :=
    pdw_unique_minimizer (posSemidef_empiricalGram X) hUnit hq hprimal hdual
  have hlam_pos : 0 < lam := by
    by_cases hAc : Aᶜ.Nonempty
    · rw [pdwDualMargin_def] at hdual
      dsimp only at hdual
      rw [dite_eq_left hAc] at hdual
      have ⟨j₀, hj₀⟩ := hAc
      have hsup : |a j₀ - ∑ k : A, empiricalGram X j₀ k.1 *
          pdwActiveOracle (empiricalGram X) a lam q A k| ≤
          Aᶜ.sup' hAc (fun j ↦ |a j - ∑ k : A, empiricalGram X j k.1 *
            pdwActiveOracle (empiricalGram X) a lam q A k|) :=
        Finset.le_sup' (fun j ↦ |a j - ∑ k : A, empiricalGram X j k.1 *
          pdwActiveOracle (empiricalGram X) a lam q A k|) hj₀
      linarith [abs_nonneg (a j₀ - ∑ k : A, empiricalGram X j₀ k.1 *
        pdwActiveOracle (empiricalGram X) a lam q A k)]
    · rw [pdwDualMargin_def] at hdual
      dsimp only at hdual
      rw [dite_eq_right hAc] at hdual
      exact hdual
  have huniq : ∀ b : J → ℝ, IsLassoMinimizer X y lam b → b = β := by
    intro b hb
    rw [isLassoMinimizer_iff_isQuadLassoMinimizer] at hb
    by_contra hne
    have hlt := h_strict b hne
    have hle := hb.le β
    linarith
  have heq : minNormLasso X y lam = β := eq_minNormLasso_of_unique hlam_pos.le huniq
  exact ⟨heq, heq ▸ h_supp, fun j hj ↦ by simpa only [heq] using h_sgn j hj⟩

end PrimalDualWitness

/-! ### 5. Nontrivial positive, negative, and Neumann perturbation witnesses -/

section Witnesses

private lemma hadamardTwo_empiricalGram_eq_one :
    empiricalGram hadamardTwo = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [empiricalGram_apply, hadamardTwo_def, Fin.sum_univ_two]; norm_num

private lemma hadamardTwo_submatrix_singleton_zero :
    (empiricalGram hadamardTwo).submatrix (Subtype.val : ({0} : Finset (Fin 2)) → Fin 2)
      (Subtype.val : ({0} : Finset (Fin 2)) → Fin 2) =
      (1 : Matrix ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2)) ℝ) := by
  ext i j
  have hi : i = j := Subtype.ext (by
    have hi0 := Finset.mem_singleton.mp i.2
    have hj0 := Finset.mem_singleton.mp j.2
    exact hi0.trans hj0.symm)
  subst hi
  simp [hadamardTwo_empiricalGram_eq_one]

private lemma hadamardTwo_pdwActiveOracle_zero (a q : Fin 2 → ℝ) (lam : ℝ) :
    pdwActiveOracle (empiricalGram hadamardTwo) a lam q {0} ⟨0, by simp⟩ = a 0 - lam * q 0 := by
  rw [pdwActiveOracle_def, hadamardTwo_submatrix_singleton_zero, inv_one, one_mulVec]

private lemma hadamardTwo_pdwPrimalMargin_zero (a q : Fin 2 → ℝ) (lam : ℝ) :
    pdwPrimalMargin (empiricalGram hadamardTwo) a lam q {0} = q 0 * (a 0 - lam * q 0) := by
  rw [pdwPrimalMargin_def, dite_eq_left (Finset.singleton_nonempty 0),
    Finset.inf'_singleton, dite_eq_left (Finset.mem_singleton_self 0),
    hadamardTwo_pdwActiveOracle_zero]

private lemma hadamardTwo_pdwDualMargin_zero (a q : Fin 2 → ℝ) (lam : ℝ) :
    pdwDualMargin (empiricalGram hadamardTwo) a lam q {0} = lam - |a 1| := by
  have hAc : ({0} : Finset (Fin 2))ᶜ = {1} := by ext j; fin_cases j <;> simp
  rw [pdwDualMargin_def]
  dsimp only
  rw [dite_eq_left ⟨1, by simp⟩]
  have hsup : ({0} : Finset (Fin 2))ᶜ.sup' ⟨1, by simp⟩
      (fun j ↦ |a j - ∑ k : ({0} : Finset (Fin 2)),
        empiricalGram hadamardTwo j k.1 *
          pdwActiveOracle (empiricalGram hadamardTwo) a lam q {0} k|) = |a 1| := by
    simp only [hAc, Finset.sup'_singleton, hadamardTwo_empiricalGram_eq_one]
    have hsum : ∑ k : ({0} : Finset (Fin 2)),
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 k.1 *
          pdwActiveOracle 1 a lam q {0} k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hk0 : k.1 = 0 := Finset.mem_singleton.mp k.2
        simp [hk0]
    rw [hsum, sub_zero]
  rw [hsup]

/-- **Positive PDW witness on `Matrix.hadamardTwo`**: with $y = (2, 2)^\top$, $\lambda = 1$,
$A = \{0\}$, and $q = (1, 1)^\top$, both PDW margins equal `1 > 0` and
`Matrix.minNormLasso hadamardTwo ![2, 2] 1 = ![1, 0]`. -/
theorem hadamardTwo_pdw_minNormLasso_eq :
    let y : Fin 2 → ℝ := ![2, 2]
    let q : Fin 2 → ℝ := ![1, 1]
    let a : Fin 2 → ℝ := (1 / (Fintype.card (Fin 2) : ℝ)) • hadamardTwoᵀ.mulVec y
    pdwPrimalMargin (empiricalGram hadamardTwo) a 1 q {0} = 1 ∧
      pdwDualMargin (empiricalGram hadamardTwo) a 1 q {0} = 1 ∧
      minNormLasso hadamardTwo y 1 = ![1, 0] ∧
      Finset.univ.filter (fun j ↦ minNormLasso hadamardTwo y 1 j ≠ 0) = {0} := by
  intro y q a
  have ha0 : a 0 = 2 := by
    simp only [a, Pi.smul_apply, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num [y, hadamardTwo_def]
  have ha1 : a 1 = 0 := by
    simp only [a, Pi.smul_apply, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num [y, hadamardTwo_def]
  have hUnit : IsUnit ((empiricalGram hadamardTwo).submatrix
      (Subtype.val : ({0} : Finset (Fin 2)) → Fin 2)
      (Subtype.val : ({0} : Finset (Fin 2)) → Fin 2)) := by
    rw [hadamardTwo_submatrix_singleton_zero]; exact isUnit_one
  have hPrimal : pdwPrimalMargin (empiricalGram hadamardTwo) a 1 q {0} = 1 := by
    rw [hadamardTwo_pdwPrimalMargin_zero, ha0]; simp [q]; norm_num
  have hDual : pdwDualMargin (empiricalGram hadamardTwo) a 1 q {0} = 1 := by
    rw [hadamardTwo_pdwDualMargin_zero, ha1]; norm_num
  have hqA : ∀ j ∈ ({0} : Finset (Fin 2)), q j = 1 ∨ q j = -1 := fun j hj ↦ by
    rw [Finset.mem_singleton.mp hj]
    exact Or.inl (by simp [q])
  obtain ⟨hMinEq, _, _⟩ := pdw_minNormLasso_eq (lam := 1) hadamardTwo y hUnit hqA
    (by linarith) (by linarith)
  have hβ : (fun j : Fin 2 ↦
      if hj : j ∈ ({0} : Finset (Fin 2)) then
        pdwActiveOracle (empiricalGram hadamardTwo) a 1 q {0} ⟨j, hj⟩
      else 0) = ![1, 0] := by
    ext j; fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [dite_eq_left (Finset.mem_singleton_self 0), hadamardTwo_pdwActiveOracle_zero, ha0]
      simp [q]; norm_num
    · simp [Finset.mem_singleton]
  have hMin_vec : minNormLasso hadamardTwo y 1 = ![1, 0] := hMinEq.trans hβ
  refine ⟨hPrimal, hDual, hMin_vec, ?_⟩
  rw [hMin_vec]
  ext j; fin_cases j <;> simp

/-- **Negative PDW witness (dual-margin failure)**: on `hadamardTwo` with $y = (4, 0)^\top$,
$\lambda = 1$, $A = \{0\}$, and $q = (1, 1)^\top$, the primal margin is `1 > 0` but the dual margin
is `-1 ≤ 0`, and the zero-padded active oracle `![1, 0]` is not a Lasso minimizer. -/
theorem hadamardTwo_pdwDualMargin_nonpos_not_minimizer :
    let y : Fin 2 → ℝ := ![4, 0]
    let q : Fin 2 → ℝ := ![1, 1]
    let a : Fin 2 → ℝ := (1 / (Fintype.card (Fin 2) : ℝ)) • hadamardTwoᵀ.mulVec y
    let β : Fin 2 → ℝ := fun j ↦
      if hj : j ∈ ({0} : Finset (Fin 2)) then
        pdwActiveOracle (empiricalGram hadamardTwo) a 1 q {0} ⟨j, hj⟩
      else 0
    0 < pdwPrimalMargin (empiricalGram hadamardTwo) a 1 q {0} ∧
      pdwDualMargin (empiricalGram hadamardTwo) a 1 q {0} ≤ 0 ∧
      β = ![1, 0] ∧
      ¬ IsLassoMinimizer hadamardTwo y 1 β := by
  intro y q a β
  have ha0 : a 0 = 2 := by
    simp only [a, Pi.smul_apply, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num [y, hadamardTwo_def]
  have ha1 : a 1 = 2 := by
    simp only [a, Pi.smul_apply, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num [y, hadamardTwo_def]
  have hPrimal : 0 < pdwPrimalMargin (empiricalGram hadamardTwo) a 1 q {0} := by
    rw [hadamardTwo_pdwPrimalMargin_zero, ha0]; simp [q]
  have hDual : pdwDualMargin (empiricalGram hadamardTwo) a 1 q {0} ≤ 0 := by
    rw [hadamardTwo_pdwDualMargin_zero, ha1]; norm_num
  have hβ : β = ![1, 0] := by
    ext j; fin_cases j
    · simp only [β, Fin.zero_eta, Fin.isValue]
      rw [dite_eq_left (Finset.mem_singleton_self 0), hadamardTwo_pdwActiveOracle_zero, ha0]
      simp [q]; norm_num
    · simp [β, Finset.mem_singleton]
  refine ⟨hPrimal, hDual, hβ, fun hMin ↦ ?_⟩
  rw [hβ] at hMin
  have hle := hMin ![1, 1]
  simp only [lassoObjective_def, vecL1Norm_def, mulVec, dotProduct, hadamardTwo_def,
    Fin.sum_univ_two, Matrix.of_apply, Fintype.card_fin, y] at hle
  norm_num at hle

/-- **Negative PDW witness (primal-margin failure)**: on `hadamardTwo` with $y = (1/2, 1/2)^\top$,
$\lambda = 1$, $A = \{0\}$, and $q = (1, 1)^\top$, the dual margin is `1 > 0` but the primal margin
is `-1/2 ≤ 0`, and the zero-padded active oracle `![-1/2, 0]` is not a Lasso minimizer. -/
theorem hadamardTwo_pdwPrimalMargin_nonpos_not_minimizer :
    let y : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let q : Fin 2 → ℝ := ![1, 1]
    let a : Fin 2 → ℝ := (1 / (Fintype.card (Fin 2) : ℝ)) • hadamardTwoᵀ.mulVec y
    let β : Fin 2 → ℝ := fun j ↦
      if hj : j ∈ ({0} : Finset (Fin 2)) then
        pdwActiveOracle (empiricalGram hadamardTwo) a 1 q {0} ⟨j, hj⟩
      else 0
    0 < pdwDualMargin (empiricalGram hadamardTwo) a 1 q {0} ∧
      pdwPrimalMargin (empiricalGram hadamardTwo) a 1 q {0} ≤ 0 ∧
      β = ![-1 / 2, 0] ∧
      ¬ IsLassoMinimizer hadamardTwo y 1 β := by
  intro y q a β
  have ha0 : a 0 = 1 / 2 := by
    simp only [a, Pi.smul_apply, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num [y, hadamardTwo_def]
  have ha1 : a 1 = 0 := by
    simp only [a, Pi.smul_apply, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num [y, hadamardTwo_def]
  have hPrimal : pdwPrimalMargin (empiricalGram hadamardTwo) a 1 q {0} ≤ 0 := by
    rw [hadamardTwo_pdwPrimalMargin_zero, ha0]; simp [q]; norm_num
  have hDual : 0 < pdwDualMargin (empiricalGram hadamardTwo) a 1 q {0} := by
    rw [hadamardTwo_pdwDualMargin_zero, ha1]; norm_num
  have hβ : β = ![-1 / 2, 0] := by
    ext j; fin_cases j
    · simp only [β, Fin.zero_eta, Fin.isValue]
      rw [dite_eq_left (Finset.mem_singleton_self 0), hadamardTwo_pdwActiveOracle_zero, ha0]
      simp [q]; norm_num
    · simp [β, Finset.mem_singleton]
  refine ⟨hDual, hPrimal, hβ, fun hMin ↦ ?_⟩
  rw [hβ] at hMin
  have hle := hMin 0
  simp only [lassoObjective_def, vecL1Norm_def, mulVec, dotProduct, hadamardTwo_def,
    Fin.sum_univ_two, Matrix.of_apply, Fintype.card_fin, y] at hle
  norm_num at hle

section NeumannWitnesses

open scoped Matrix.Norms.Operator

private lemma linfty_opNorm_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖M‖ = max (|M 0 0| + |M 0 1|) (|M 1 0| + |M 1 1|) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [linfty_opNorm_le_iff (le_max_of_le_left (add_nonneg (abs_nonneg _) (abs_nonneg _)))]
    intro i; fin_cases i
    · simp [Fin.sum_univ_two]
    · simp [Fin.sum_univ_two]
  · simpa [Fin.sum_univ_two] using sum_abs_row_le_linfty_opNorm M 0
  · simpa [Fin.sum_univ_two] using sum_abs_row_le_linfty_opNorm M 1

/-- **Sharp $2 \times 2$ Neumann perturbation witness**: for
$E = -\frac{1}{4}\mathbf{1}\mathbf{1}^\top$, $\|E\|_\infty = \frac{1}{2} < 1$, $I + E$ is
invertible, and both the resolvent norm bound $\|(I + E)^{-1}\|_\infty = 2$ and the perturbation
bound $\|(I + E)^{-1} - I\|_\infty = 1$ attain equality. -/
theorem neumann_fin_two_sharp_witness :
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun (_ _ : Fin 2) ↦ -1 / 4
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 3 / 2 else 1 / 2
    ‖E‖ = 1 / 2 ∧
      IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) + E) ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) + E)⁻¹ = V ∧
      ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) + E)⁻¹‖ = 1 / (1 - ‖E‖) ∧
      ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) + E)⁻¹ - 1‖ = ‖E‖ / (1 - ‖E‖) := by
  intro E V
  have hEnorm : ‖E‖ = 1 / 2 := by rw [linfty_opNorm_fin_two]; norm_num [E]
  have hUnit : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) + E) :=
    isUnit_one_add_of_linfty_opNorm_lt_one (by rw [hEnorm]; norm_num)
  have hMul : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + E) * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E, V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hInv : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + E)⁻¹ = V :=
    Matrix.inv_eq_right_inv hMul
  have hVnorm : ‖V‖ = 2 := by rw [linfty_opNorm_fin_two]; norm_num [V]
  have hDiffNorm : ‖V - 1‖ = 1 := by rw [linfty_opNorm_fin_two]; norm_num [V]
  refine ⟨hEnorm, hUnit, hInv, ?_, ?_⟩
  · rw [hInv, hVnorm, hEnorm]; norm_num
  · rw [hInv, hDiffNorm, hEnorm]; norm_num

/-- **Sharpness of `< 1` in Neumann invertibility**: for $B = \mathrm{diag}(-1, 0)$,
$\|B\|_\infty = 1$ and $I + B$ is singular. -/
theorem not_isUnit_one_add_fin_two_norm_one_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then -1 else 0
    ‖B‖ = 1 ∧ ¬ IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) + B) := by
  intro B
  have hBnorm : ‖B‖ = 1 := by rw [linfty_opNorm_fin_two]; norm_num [B]
  refine ⟨hBnorm, fun hUnit ↦ ?_⟩
  have hDet : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) + B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  have h0 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + B).det = 0 := by
    rw [det_fin_two]
    simp [B]
  rw [h0] at hDet
  exact not_isUnit_zero hDet

end NeumannWitnesses

end Witnesses

end Matrix
