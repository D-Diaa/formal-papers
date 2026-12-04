module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.Matrix.Interlacing

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Ellipsoid Method Cuts, Determinant Contraction, and Spectral Bounds

For a positive definite matrix `W : Matrix (Fin m) (Fin m) ℝ` (`1 ≤ m`), cut normal
`u : Fin m → ℝ` with `0 < u ⬝ᵥ (W *ᵥ u)`, and cut depth `β : ℝ`, this module develops the
geometry, volume contraction, and minimum-eigenvalue bounds of the central and shallow-cut
Löwner–John ellipsoid updates:

1. **Ellipsoid slice and linear support**: `Optimization.ellipsoidSlice`, its membership API,
   and `Optimization.support_ellipsoidSlice`, showing that `u ⬝ᵥ ·` attains its maximum
   `√(u ⬝ᵥ (W *ᵥ u))` on `{v | v ⬝ᵥ (W⁻¹ *ᵥ v) ≤ 1}` at
   `Optimization.ellipsoidCutStepDir W u`.
2. **Cut center, update matrix, and positive definiteness**: `Optimization.ellipsoidCutCenter`,
   `Optimization.ellipsoidCutMatrix` (handling both `m = 1` interval reduction and the rank-one
   update for `2 ≤ m`), Hermiticity `Optimization.isHermitian_ellipsoidCutMatrix`, and positive
   definiteness `Optimization.posDef_ellipsoidCutMatrix` for `-(1 : ℝ) / m < β < 1`.
3. **Exact half-space containment**: `Optimization.subset_ellipsoidSlice_cut`, proving that every
   `v ∈ ellipsoidSlice W` with `β * √(u ⬝ᵥ (W *ᵥ u)) ≤ u ⬝ᵥ v` lies inside the shifted cut
   ellipsoid centered at `ellipsoidCutCenter m W u β` with shape `ellipsoidCutMatrix m W u β`.
4. **Determinant contraction**: `Optimization.det_ellipsoidCutMatrix_center_le` (`β = 0`, rate
   `exp (-1 / m)`) via a two-derivative antitone logarithmic inequality on `[0, 1)`, and
   `Optimization.det_ellipsoidCutMatrix_shallow_le` (`-(1 : ℝ) / (2 * m) ≤ β ≤ 0`, rate
   `exp (-1 / (20 * m))`) via `Real.add_one_le_exp`.
5. **Minimum-eigenvalue bounds and non-vacuity**:
   `Optimization.eigenvaluesInc_zero_ellipsoidCutMatrix_ge_mul` showing the worst-case shrinkage
   factor `(m / (m + 1)) ^ 2` for `-(1 : ℝ) / m < β ≤ 0`,
   `Optimization.eigenvaluesInc_zero_ellipsoidCutMatrix_ge_of_diag_small` (Cohen–Lobel–Paes Leme
   smallest-eigenvalue preservation for diagonal matrices with `λ_min(W) ≤ (ε / (10 * m)) ^ 2`),
   and an explicit non-degenerate `Fin 2` witness.

## Main declarations

- `Optimization.ellipsoidSlice`, `Optimization.ellipsoidSlice_def`,
  `Optimization.mem_ellipsoidSlice_iff`, `Optimization.zero_mem_ellipsoidSlice`,
  `Optimization.support_ellipsoidSlice`.
- `Optimization.ellipsoidCutStepDir`, `Optimization.ellipsoidCutStepDir_def`,
  `Optimization.dotProduct_ellipsoidCutStepDir`, `Optimization.inv_mulVec_ellipsoidCutStepDir`,
  `Optimization.ellipsoidCutStepDir_dotProduct_inv`,
  `Optimization.ellipsoidCutStepDir_mem_ellipsoidSlice`.
- `Optimization.ellipsoidCutCenter`, `Optimization.ellipsoidCutCenter_def`,
  `Optimization.ellipsoidCutMatrix`, `Optimization.ellipsoidCutMatrix_def`,
  `Optimization.ellipsoidCutMatrix_one`, `Optimization.ellipsoidCutMatrix_of_two_le`,
  `Optimization.isHermitian_ellipsoidCutMatrix`, `Optimization.posDef_ellipsoidCutMatrix`.
- `Optimization.subset_ellipsoidSlice_cut`.
- `Optimization.det_ellipsoidCutMatrix_of_two_le`,
  `Optimization.det_ellipsoidCutMatrix_center_le`,
  `Optimization.det_ellipsoidCutMatrix_shallow_le`.
- `Optimization.eigenvaluesInc_zero_ellipsoidCutMatrix_ge_mul`,
  `Optimization.eigenvaluesInc_zero_ellipsoidCutMatrix_ge_of_diag_small`,
  `Optimization.exists_fin_two_ellipsoidCut_diag_small_witness`.
-/

public section

open Matrix

namespace Optimization

/-! ### 1. Ellipsoid Slices, Step Direction, and Linear Support Function -/

section EllipsoidSlice

/-- The centered ellipsoid `{v : Fin m → ℝ | v ⬝ᵥ (W⁻¹ *ᵥ v) ≤ 1}` associated with a shape
matrix `W : Matrix (Fin m) (Fin m) ℝ`. -/
noncomputable def ellipsoidSlice {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) : Set (Fin m → ℝ) :=
  {v | v ⬝ᵥ (W⁻¹ *ᵥ v) ≤ 1}

/-- Defining formula for `Optimization.ellipsoidSlice`. -/
theorem ellipsoidSlice_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    ellipsoidSlice W = {v | v ⬝ᵥ (W⁻¹ *ᵥ v) ≤ 1} := by rfl

/-- Membership characterization for `Optimization.ellipsoidSlice`. -/
@[simp, grind =]
theorem mem_ellipsoidSlice_iff {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} {v : Fin m → ℝ} :
    v ∈ ellipsoidSlice W ↔ v ⬝ᵥ (W⁻¹ *ᵥ v) ≤ 1 := by rfl

/-- The origin belongs to `ellipsoidSlice W` for every matrix `W`. -/
theorem zero_mem_ellipsoidSlice {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    (0 : Fin m → ℝ) ∈ ellipsoidSlice W := by
  simp [ellipsoidSlice_def]

/-- The ellipsoid cut step direction `(Real.sqrt (u ⬝ᵥ (W *ᵥ u)))⁻¹ • (W *ᵥ u)` achieving the
maximum of `u ⬝ᵥ ·` on `ellipsoidSlice W`. -/
noncomputable def ellipsoidCutStepDir {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) : Fin m → ℝ :=
  (Real.sqrt (u ⬝ᵥ (W *ᵥ u)))⁻¹ • (W *ᵥ u)

/-- Defining formula for `Optimization.ellipsoidCutStepDir`. -/
theorem ellipsoidCutStepDir_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    ellipsoidCutStepDir W u = (Real.sqrt (u ⬝ᵥ (W *ᵥ u)))⁻¹ • (W *ᵥ u) := by rfl

private lemma posDef_inv_mulVec_mulVec {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef)
    (u : Fin m → ℝ) : W⁻¹ *ᵥ (W *ᵥ u) = u := by
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W hdet, Matrix.one_mulVec]

private lemma posDef_mulVec_inv_mulVec {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef)
    (u : Fin m → ℝ) : W *ᵥ (W⁻¹ *ᵥ u) = u := by
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hdet, Matrix.one_mulVec]

private lemma dotProduct_mulVec_comm_of_isHermitian {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (x y : Fin m → ℝ) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  have hT : Aᵀ = A := by simpa using hA.eq
  rw [dotProduct_mulVec, ← Matrix.vecMul_transpose, hT, dotProduct_comm]

/-- For positive definite `W`, `u ⬝ᵥ ellipsoidCutStepDir W u = Real.sqrt (u ⬝ᵥ (W *ᵥ u))`. -/
theorem dotProduct_ellipsoidCutStepDir {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef)
    (u : Fin m → ℝ) : u ⬝ᵥ ellipsoidCutStepDir W u = Real.sqrt (u ⬝ᵥ (W *ᵥ u)) := by
  rw [ellipsoidCutStepDir_def, dotProduct_smul, smul_eq_mul]
  have hnn : 0 ≤ u ⬝ᵥ (W *ᵥ u) := hW.posSemidef.dotProduct_mulVec_nonneg u
  rcases hnn.eq_or_lt with h0 | hpos
  · simp [← h0]
  · have hr : 0 < Real.sqrt (u ⬝ᵥ (W *ᵥ u)) := Real.sqrt_pos.mpr hpos
    calc (Real.sqrt (u ⬝ᵥ (W *ᵥ u)))⁻¹ * (u ⬝ᵥ (W *ᵥ u))
        = (Real.sqrt (u ⬝ᵥ (W *ᵥ u)))⁻¹ *
            (Real.sqrt (u ⬝ᵥ (W *ᵥ u)) * Real.sqrt (u ⬝ᵥ (W *ᵥ u))) := by
          rw [Real.mul_self_sqrt hnn]
      _ = Real.sqrt (u ⬝ᵥ (W *ᵥ u)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

/-- Action of `W⁻¹` on `ellipsoidCutStepDir W u` for positive definite `W`. -/
theorem inv_mulVec_ellipsoidCutStepDir {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef)
    (u : Fin m → ℝ) :
    W⁻¹ *ᵥ ellipsoidCutStepDir W u = (Real.sqrt (u ⬝ᵥ (W *ᵥ u)))⁻¹ • u := by
  rw [ellipsoidCutStepDir_def, Matrix.mulVec_smul, posDef_inv_mulVec_mulVec hW]

/-- Normalization `b ⬝ᵥ (W⁻¹ *ᵥ b) = 1` for `b = ellipsoidCutStepDir W u` when
`0 < u ⬝ᵥ (W *ᵥ u)`. -/
theorem ellipsoidCutStepDir_dotProduct_inv {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef)
    {u : Fin m → ℝ} (hq : 0 < u ⬝ᵥ (W *ᵥ u)) :
    ellipsoidCutStepDir W u ⬝ᵥ (W⁻¹ *ᵥ ellipsoidCutStepDir W u) = 1 := by
  rw [inv_mulVec_ellipsoidCutStepDir hW, dotProduct_smul, smul_eq_mul,
    dotProduct_comm _ u, dotProduct_ellipsoidCutStepDir hW]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hq).ne'

/-- `ellipsoidCutStepDir W u` always lies in `ellipsoidSlice W` for positive definite `W`. -/
theorem ellipsoidCutStepDir_mem_ellipsoidSlice {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.PosDef) (u : Fin m → ℝ) : ellipsoidCutStepDir W u ∈ ellipsoidSlice W := by
  rw [mem_ellipsoidSlice_iff]
  have hnn : 0 ≤ u ⬝ᵥ (W *ᵥ u) := hW.posSemidef.dotProduct_mulVec_nonneg u
  rcases hnn.eq_or_lt with h0 | hpos
  · simp [ellipsoidCutStepDir_def, ← h0]
  · rw [ellipsoidCutStepDir_dotProduct_inv hW hpos]

/-- **Support function of an ellipsoid**: for positive definite `W` and any `u`, the linear
functional `v ↦ u ⬝ᵥ v` attains its maximum `Real.sqrt (u ⬝ᵥ (W *ᵥ u))` on `ellipsoidSlice W`. -/
theorem support_ellipsoidSlice {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef)
    (u : Fin m → ℝ) :
    IsGreatest ((fun v ↦ u ⬝ᵥ v) '' ellipsoidSlice W) (Real.sqrt (u ⬝ᵥ (W *ᵥ u))) := by
  refine ⟨⟨ellipsoidCutStepDir W u, ellipsoidCutStepDir_mem_ellipsoidSlice hW u,
    dotProduct_ellipsoidCutStepDir hW u⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_ellipsoidSlice_iff] at hv
  have hcs := hW.inv.star_dotProduct_mulVec_mul_le (W *ᵥ u) v
  simp only [star_trivial] at hcs
  have h1 : (W *ᵥ u) ⬝ᵥ (W⁻¹ *ᵥ v) = u ⬝ᵥ v := by
    rw [dotProduct_mulVec_comm_of_isHermitian hW.isHermitian, posDef_mulVec_inv_mulVec hW]
  have h2 : (W *ᵥ u) ⬝ᵥ (W⁻¹ *ᵥ (W *ᵥ u)) = u ⬝ᵥ (W *ᵥ u) := by
    rw [posDef_inv_mulVec_mulVec hW, dotProduct_comm]
  rw [h1, h2] at hcs
  have hsq : (u ⬝ᵥ v) ^ 2 ≤ u ⬝ᵥ (W *ᵥ u) := by
    rw [sq]
    exact hcs.trans (mul_le_of_le_one_right (hW.posSemidef.dotProduct_mulVec_nonneg u) hv)
  exact Real.le_sqrt_of_sq_le hsq

end EllipsoidSlice

/-! ### 2. Cut Center, Shape Update Matrix, Hermiticity, and Positive Definiteness -/

section EllipsoidCutDefs

/-- Center shift `((1 + m * β) / (m + 1)) • ellipsoidCutStepDir W u` for an ellipsoid cut at
depth `β`. -/
noncomputable def ellipsoidCutCenter (m : ℕ) (W : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ)
    (β : ℝ) : Fin m → ℝ :=
  ((1 + (m : ℝ) * β) / ((m : ℝ) + 1)) • ellipsoidCutStepDir W u

/-- Defining formula for `Optimization.ellipsoidCutCenter`. -/
theorem ellipsoidCutCenter_def (m : ℕ) (W : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ)
    (β : ℝ) :
    ellipsoidCutCenter m W u β = ((1 + (m : ℝ) * β) / ((m : ℝ) + 1)) • ellipsoidCutStepDir W u :=
  by rfl

/-- Shape matrix update for an ellipsoid cut at depth `β`. For `m = 1`, it reduces to
`((1 - β) ^ 2 / 4) • W`; for `m ≠ 1`, it applies the rank-one Löwner–John update along
`ellipsoidCutStepDir W u`. -/
noncomputable def ellipsoidCutMatrix (m : ℕ) (W : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ)
    (β : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  if m = 1 then
    ((1 - β) ^ 2 / 4) • W
  else
    (((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1)) * (1 - β ^ 2)) •
      (W - (2 * (1 + (m : ℝ) * β) / (((m : ℝ) + 1) * (1 + β))) •
        Matrix.vecMulVec (ellipsoidCutStepDir W u) (ellipsoidCutStepDir W u))

/-- Defining formula for `Optimization.ellipsoidCutMatrix`. -/
theorem ellipsoidCutMatrix_def (m : ℕ) (W : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ)
    (β : ℝ) :
    ellipsoidCutMatrix m W u β =
      if m = 1 then
        ((1 - β) ^ 2 / 4) • W
      else
        (((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1)) * (1 - β ^ 2)) •
          (W - (2 * (1 + (m : ℝ) * β) / (((m : ℝ) + 1) * (1 + β))) •
            Matrix.vecMulVec (ellipsoidCutStepDir W u) (ellipsoidCutStepDir W u)) := by rfl

/-- Specialization of `ellipsoidCutMatrix` at dimension `m = 1`. -/
@[simp, grind =]
theorem ellipsoidCutMatrix_one (W : Matrix (Fin 1) (Fin 1) ℝ) (u : Fin 1 → ℝ) (β : ℝ) :
    ellipsoidCutMatrix 1 W u β = ((1 - β) ^ 2 / 4) • W := by
  simp [ellipsoidCutMatrix_def]

/-- Specialization of `ellipsoidCutMatrix` for `2 ≤ m`. -/
theorem ellipsoidCutMatrix_of_two_le {m : ℕ} (hm : 2 ≤ m) (W : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) (β : ℝ) :
    ellipsoidCutMatrix m W u β =
      (((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1)) * (1 - β ^ 2)) •
        (W - (2 * (1 + (m : ℝ) * β) / (((m : ℝ) + 1) * (1 + β))) •
          Matrix.vecMulVec (ellipsoidCutStepDir W u) (ellipsoidCutStepDir W u)) := by
  have hne : m ≠ 1 := by omega
  simp [ellipsoidCutMatrix_def, hne]

private lemma isHermitian_vecMulVec_self_real {m : ℕ} (b : Fin m → ℝ) :
    (Matrix.vecMulVec b b).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_trivial]
  ring

private lemma isHermitian_smul_real {m : ℕ} (c : ℝ) {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) : (c • A).IsHermitian :=
  IsSelfAdjoint.smul (IsSelfAdjoint.all c) hA

/-- `ellipsoidCutMatrix m W u β` is Hermitian (symmetric) whenever `W` is Hermitian. -/
theorem isHermitian_ellipsoidCutMatrix {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.IsHermitian) (u : Fin m → ℝ) (β : ℝ) :
    (ellipsoidCutMatrix m W u β).IsHermitian := by
  rw [ellipsoidCutMatrix_def]
  split_ifs
  · exact isHermitian_smul_real _ hW
  · exact isHermitian_smul_real _
      (hW.sub (isHermitian_smul_real _ (isHermitian_vecMulVec_self_real _)))

private lemma dotProduct_vecMulVec_self_mulVec {m : ℕ} (b x : Fin m → ℝ) :
    x ⬝ᵥ (Matrix.vecMulVec b b *ᵥ x) = (b ⬝ᵥ x) ^ 2 := by
  rw [dotProduct_mulVec, Matrix.vecMul_vecMulVec, smul_dotProduct, smul_eq_mul, sq,
    dotProduct_comm x b]

private lemma sq_dotProduct_stepDir_le {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef)
    {u : Fin m → ℝ} (hq : 0 < u ⬝ᵥ (W *ᵥ u)) (x : Fin m → ℝ) :
    (ellipsoidCutStepDir W u ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ (W *ᵥ x) := by
  have hcs := hW.star_dotProduct_mulVec_mul_le x u
  simp only [star_trivial] at hcs
  rw [dotProduct_comm x (W *ᵥ u)] at hcs
  rw [ellipsoidCutStepDir_def, smul_dotProduct, smul_eq_mul, mul_pow, inv_pow,
    Real.sq_sqrt hq.le, inv_mul_le_iff₀ hq]
  nlinarith [sq (W *ᵥ u ⬝ᵥ x)]

private lemma one_add_mul_pos_of_neg_one_div_lt {m : ℕ} (hm : 1 ≤ m) {β : ℝ}
    (hβ1 : -(1 : ℝ) / m < β) : 0 < 1 + (m : ℝ) * β := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt := mul_lt_mul_of_pos_left hβ1 hm0
  rw [mul_div_cancel₀ _ hm0.ne'] at hlt
  linarith

private lemma neg_one_lt_of_neg_one_div_lt {m : ℕ} (hm : 1 ≤ m) {β : ℝ}
    (hβ1 : -(1 : ℝ) / m < β) : -1 < β := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hle : -(1 : ℝ) ≤ -(1 : ℝ) / m := by
    rw [neg_div, neg_le_neg_iff]
    exact div_le_one_of_le₀ hm1 (by linarith)
  linarith

private lemma cut_scale_pos_of_two_le {m : ℕ} (hm : 2 ≤ m) {β : ℝ} (hβ1 : -(1 : ℝ) / m < β)
    (hβ2 : β < 1) : 0 < ((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1)) * (1 - β ^ 2) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hβ_gt : -1 < β := neg_one_lt_of_neg_one_div_lt (by omega) hβ1
  exact mul_pos (div_pos (by nlinarith) (by nlinarith)) (by nlinarith)

private lemma cut_alpha_pos_and_lt_one {m : ℕ} (hm : 2 ≤ m) {β : ℝ} (hβ1 : -(1 : ℝ) / m < β)
    (hβ2 : β < 1) :
    0 < 2 * (1 + (m : ℝ) * β) / (((m : ℝ) + 1) * (1 + β)) ∧
      2 * (1 + (m : ℝ) * β) / (((m : ℝ) + 1) * (1 + β)) < 1 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1mβ : 0 < 1 + (m : ℝ) * β := one_add_mul_pos_of_neg_one_div_lt (by omega) hβ1
  have h1β : 0 < 1 + β := by linarith [neg_one_lt_of_neg_one_div_lt (by omega) hβ1]
  have hden : 0 < ((m : ℝ) + 1) * (1 + β) := mul_pos (by linarith) h1β
  have hsub : 1 - 2 * (1 + (m : ℝ) * β) / (((m : ℝ) + 1) * (1 + β)) =
      ((m : ℝ) - 1) * (1 - β) / (((m : ℝ) + 1) * (1 + β)) := by
    field_simp
    ring
  refine ⟨div_pos (by linarith) hden, ?_⟩
  rw [← sub_pos, hsub]
  exact div_pos (mul_pos (by linarith) (by linarith)) hden

/-- **Positive definiteness of the ellipsoid cut matrix**: for `1 ≤ m`, `W.PosDef`,
`0 < u ⬝ᵥ (W *ᵥ u)`, and cut depth `-(1 : ℝ) / m < β < 1`, `ellipsoidCutMatrix m W u β` is
positive definite. -/
theorem posDef_ellipsoidCutMatrix {m : ℕ} (hm : 1 ≤ m) {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.PosDef) {u : Fin m → ℝ} (hq : 0 < u ⬝ᵥ (W *ᵥ u)) {β : ℝ}
    (hβ1 : -(1 : ℝ) / m < β) (hβ2 : β < 1) :
    (ellipsoidCutMatrix m W u β).PosDef := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [ellipsoidCutMatrix_one]
    exact hW.smul (div_pos (sq_pos_of_pos (sub_pos.mpr hβ2)) (by norm_num))
  · have hm2' : 2 ≤ m := hm2
    rw [ellipsoidCutMatrix_of_two_le hm2']
    set c := ((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1)) * (1 - β ^ 2)
    set α := 2 * (1 + (m : ℝ) * β) / (((m : ℝ) + 1) * (1 + β))
    have hc : 0 < c := cut_scale_pos_of_two_le hm2' hβ1 hβ2
    obtain ⟨hα0, hα1⟩ := cut_alpha_pos_and_lt_one hm2' hβ1 hβ2
    refine PosDef.smul (α := ℝ) ?_ hc
    refine PosDef.of_dotProduct_mulVec_pos
      (hW.isHermitian.sub (isHermitian_smul_real _ (isHermitian_vecMulVec_self_real _))) ?_
    intro x hx
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_self_mulVec]
    have hquad : 0 < x ⬝ᵥ (W *ᵥ x) := by simpa using hW.dotProduct_mulVec_pos hx
    have hcs := sq_dotProduct_stepDir_le hW hq x
    nlinarith

end EllipsoidCutDefs

/-! ### 3. Exact Half-Space Containment Under the Cut Ellipsoid -/

section EllipsoidCutContainment

private lemma fin_one_dotProduct_inv_eq_sq {W : Matrix (Fin 1) (Fin 1) ℝ} (hW : W.PosDef)
    {u : Fin 1 → ℝ} (hq : 0 < u ⬝ᵥ (W *ᵥ u)) (v : Fin 1 → ℝ) :
    v ⬝ᵥ (W⁻¹ *ᵥ v) = (ellipsoidCutStepDir W u ⬝ᵥ (W⁻¹ *ᵥ v)) ^ 2 := by
  set b := ellipsoidCutStepDir W u
  have hb := ellipsoidCutStepDir_dotProduct_inv hW hq
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one] at hb ⊢
  calc v 0 * (W⁻¹ 0 0 * v 0)
      = 1 * (v 0 * (W⁻¹ 0 0 * v 0)) := (one_mul _).symm
    _ = (b 0 * (W⁻¹ 0 0 * b 0)) * (v 0 * (W⁻¹ 0 0 * v 0)) := by rw [hb]
    _ = (b 0 * (W⁻¹ 0 0 * v 0)) ^ 2 := by ring

private lemma smul_inv_of_ne_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det)
    {c : ℝ} (hc : c ≠ 0) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have h := Matrix.inv_smul' A (Units.mk0 c hc) hA
  simpa [Units.smul_def] using h

/-- **Exact ellipsoid cut containment**: if `v ∈ ellipsoidSlice W` and
`β * Real.sqrt (u ⬝ᵥ (W *ᵥ u)) ≤ u ⬝ᵥ v` for `1 ≤ m` and `-(1 : ℝ) / m < β < 1`, then
`v - ellipsoidCutCenter m W u β` lies in the unit ellipsoid of `ellipsoidCutMatrix m W u β`. -/
theorem subset_ellipsoidSlice_cut {m : ℕ} (hm : 1 ≤ m) {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.PosDef) {u : Fin m → ℝ} (hq : 0 < u ⬝ᵥ (W *ᵥ u)) {β : ℝ}
    (hβ1 : -(1 : ℝ) / m < β) (hβ2 : β < 1) {v : Fin m → ℝ} (hv : v ∈ ellipsoidSlice W)
    (hcut : β * Real.sqrt (u ⬝ᵥ (W *ᵥ u)) ≤ u ⬝ᵥ v) :
    (v - ellipsoidCutCenter m W u β) ⬝ᵥ
      ((ellipsoidCutMatrix m W u β)⁻¹ *ᵥ (v - ellipsoidCutCenter m W u β)) ≤ 1 := by
  set r := Real.sqrt (u ⬝ᵥ (W *ᵥ u))
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  set b := ellipsoidCutStepDir W u
  set γ := (1 + (m : ℝ) * β) / ((m : ℝ) + 1)
  set s := (u ⬝ᵥ v) / r
  have hs_lo : β ≤ s := (le_div_iff₀ hr).mpr hcut
  have hs_hi : s ≤ 1 := (div_le_one hr).mpr ((support_ellipsoidSlice hW u).2 ⟨v, hv, rfl⟩)
  have hb_inv_b : b ⬝ᵥ (W⁻¹ *ᵥ b) = 1 := ellipsoidCutStepDir_dotProduct_inv hW hq
  have hb_inv_v : b ⬝ᵥ (W⁻¹ *ᵥ v) = s := by
    rw [← dotProduct_mulVec_comm_of_isHermitian hW.inv.isHermitian,
      inv_mulVec_ellipsoidCutStepDir hW, smul_dotProduct, smul_eq_mul, inv_mul_eq_div]
  have hv_inv_b : v ⬝ᵥ (W⁻¹ *ᵥ b) = s := by
    rw [← dotProduct_mulVec_comm_of_isHermitian hW.inv.isHermitian, dotProduct_comm, hb_inv_v]
  have hxa : (v - γ • b) ⬝ᵥ (W⁻¹ *ᵥ (v - γ • b)) =
      v ⬝ᵥ (W⁻¹ *ᵥ v) - 2 * γ * s + γ ^ 2 := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [hb_inv_b, hb_inv_v, hv_inv_b]
    ring
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [ellipsoidCutCenter_def, ellipsoidCutMatrix_one]
    have hc1 : (1 - β) ^ 2 / 4 ≠ 0 :=
      (div_pos (sq_pos_of_pos (sub_pos.mpr hβ2)) (by norm_num)).ne'
    have hdetW : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
    rw [smul_inv_of_ne_zero hdetW hc1, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    change ((1 - β) ^ 2 / 4)⁻¹ * ((v - γ • b) ⬝ᵥ (W⁻¹ *ᵥ (v - γ • b))) ≤ 1
    rw [hxa, fin_one_dotProduct_inv_eq_sq hW hq v, hb_inv_v]
    have hγ1 : γ = (1 + β) / 2 := by simp [γ]; ring
    have h1β : 0 < 1 - β := sub_pos.mpr hβ2
    have hsq : ((2 * s - (1 + β)) / (1 - β)) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos h1β, div_le_one h1β, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hid : ((1 - β) ^ 2 / 4)⁻¹ * (s ^ 2 - 2 * γ * s + γ ^ 2) =
        ((2 * s - (1 + β)) / (1 - β)) ^ 2 := by
      rw [hγ1]; field_simp [h1β.ne']; ring
    rwa [hid]
  · have hm2' : 2 ≤ m := hm2
    rw [ellipsoidCutCenter_def, ellipsoidCutMatrix_of_two_le hm2']
    set c := ((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1)) * (1 - β ^ 2)
    set α := 2 * (1 + (m : ℝ) * β) / (((m : ℝ) + 1) * (1 + β))
    have hc : 0 < c := cut_scale_pos_of_two_le hm2' hβ1 hβ2
    have hsm_den : 1 + (-α) * (b ⬝ᵥ (W⁻¹ *ᵥ b)) ≠ 0 := by
      obtain ⟨_, hα1⟩ := cut_alpha_pos_and_lt_one hm2' hβ1 hβ2
      rw [hb_inv_b]; linarith
    have hsub_eq : W - α • Matrix.vecMulVec b b = W + (-α) • Matrix.vecMulVec b b := by
      rw [neg_smul, sub_eq_add_neg]
    have hdet_sub : IsUnit (W + (-α) • Matrix.vecMulVec b b).det := by
      rw [← Matrix.isUnit_iff_isUnit_det]
      exact (Matrix.sherman_morrison_isUnit_add_smul_iff hW.isUnit (-α) b b).mpr hsm_den
    rw [hsub_eq, smul_inv_of_ne_zero hdet_sub hc.ne',
      Matrix.sherman_morrison_inv_add_smul_vecMulVec hW.isUnit (-α) hsm_den]
    have hden_val : 1 + (-α) * (b ⬝ᵥ (W⁻¹ *ᵥ b)) = 1 - α := by rw [hb_inv_b]; ring
    have hvec_eq : (b ᵥ* W⁻¹) = W⁻¹ *ᵥ b := by
      have hT : (W⁻¹)ᵀ = W⁻¹ := by simpa using hW.inv.isHermitian.eq
      rw [← Matrix.vecMul_transpose, hT]
    have hdot_bx : (W⁻¹ *ᵥ b) ⬝ᵥ (v - γ • b) = s - γ := by
      rw [dotProduct_comm, sub_dotProduct, smul_dotProduct, smul_eq_mul, hv_inv_b, hb_inv_b,
        mul_one]
    have hquad_sherman : (v - γ • b) ⬝ᵥ ((W⁻¹ - (-α / (1 - α)) •
        Matrix.vecMulVec (W⁻¹ *ᵥ b) (W⁻¹ *ᵥ b)) *ᵥ (v - γ • b)) =
        (v - γ • b) ⬝ᵥ (W⁻¹ *ᵥ (v - γ • b)) + (α / (1 - α)) * (s - γ) ^ 2 := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      rw [dotProduct_vecMulVec_self_mulVec, hdot_bx]
      ring
    rw [hden_val, hvec_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad_sherman, hxa]
    rw [inv_mul_le_iff₀ hc, mul_one]
    rw [mem_ellipsoidSlice_iff] at hv
    have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm2'
    have h1mβ : 0 < 1 + (m : ℝ) * β := one_add_mul_pos_of_neg_one_div_lt (by omega) hβ1
    have h1β_pos : 0 < 1 + β := by linarith [neg_one_lt_of_neg_one_div_lt (by omega) hβ1]
    have h1β_sub : 0 < 1 - β := sub_pos.mpr hβ2
    have h1sub : 1 - α = ((m : ℝ) - 1) * (1 - β) / (((m : ℝ) + 1) * (1 + β)) := by
      dsimp only [α]
      field_simp [(by linarith : (m : ℝ) + 1 ≠ 0), h1β_pos.ne']
      ring
    have hα_val : α / (1 - α) = 2 * (1 + (m : ℝ) * β) / (((m : ℝ) - 1) * (1 - β)) := by
      rw [h1sub]
      dsimp only [α]
      field_simp [h1β_pos.ne', h1β_sub.ne', (by linarith : (m : ℝ) + 1 ≠ 0),
        (by linarith : (m : ℝ) - 1 ≠ 0)]
    have hid : c - (1 - 2 * γ * s + γ ^ 2 + (α / (1 - α)) * (s - γ) ^ 2) =
        2 * (s - β) * (1 - s) * (1 + (m : ℝ) * β) / ((1 - β) * ((m : ℝ) - 1)) := by
      rw [hα_val]
      dsimp only [c, γ]
      field_simp [h1β_pos.ne', h1β_sub.ne', (by linarith : (m : ℝ) + 1 ≠ 0),
        (by linarith : (m : ℝ) - 1 ≠ 0), (by nlinarith : (m : ℝ) ^ 2 - 1 ≠ 0)]
      ring
    have hnonneg : 0 ≤ c - (1 - 2 * γ * s + γ ^ 2 + (α / (1 - α)) * (s - γ) ^ 2) := by
      rw [hid]
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hs_lo))
        (sub_nonneg.mpr hs_hi)) h1mβ.le) (mul_nonneg h1β_sub.le (by linarith))
    linarith

end EllipsoidCutContainment

/-! ### 4. Determinant Contraction for Center and Shallow Cuts -/

section EllipsoidCutDet

private lemma det_sub_smul_vecMulVec_stepDir {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.PosDef) {u : Fin m → ℝ} (hq : 0 < u ⬝ᵥ (W *ᵥ u)) (α : ℝ) :
    (W - α • Matrix.vecMulVec (ellipsoidCutStepDir W u) (ellipsoidCutStepDir W u)).det =
      (1 - α) * W.det := by
  set b := ellipsoidCutStepDir W u
  have hsmul : W - α • Matrix.vecMulVec b b = W + Matrix.vecMulVec ((-α) • b) b := by
    rw [sub_eq_add_neg, ← neg_smul, Matrix.smul_vecMulVec]
  rw [hsmul, Matrix.det_add_vecMulVec hW.isUnit ((-α) • b) b, Matrix.mulVec_smul,
    dotProduct_smul, smul_eq_mul, ellipsoidCutStepDir_dotProduct_inv hW hq]
  ring

/-- Exact determinant formula for `ellipsoidCutMatrix` when `2 ≤ m` and `β ≠ -1`. -/
theorem det_ellipsoidCutMatrix_of_two_le {m : ℕ} (hm : 2 ≤ m) {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.PosDef) {u : Fin m → ℝ} (hq : 0 < u ⬝ᵥ (W *ᵥ u)) {β : ℝ} (hβ : β ≠ -1) :
    (ellipsoidCutMatrix m W u β).det =
      (((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1)) * (1 - β ^ 2)) ^ m *
        (((m : ℝ) - 1) * (1 - β) / (((m : ℝ) + 1) * (1 + β))) * W.det := by
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (m : ℝ) + 1 ≠ 0 := by linarith
  have h1β : 1 + β ≠ 0 := fun h ↦ hβ (by linarith)
  rw [ellipsoidCutMatrix_of_two_le hm, Matrix.det_smul, Fintype.card_fin,
    det_sub_smul_vecMulVec_stepDir hW hq]
  have hsub : 1 - 2 * (1 + (m : ℝ) * β) / (((m : ℝ) + 1) * (1 + β)) =
      ((m : ℝ) - 1) * (1 - β) / (((m : ℝ) + 1) * (1 + β)) := by
    field_simp [hm1, h1β]
    ring
  rw [hsub]
  ring

private lemma hasDerivAt_log_one_sub {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s ↦ Real.log (1 - s)) (-(1 - t)⁻¹) t := by
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.ne'
  simpa [Function.comp_def] using
    (Real.hasDerivAt_log hne).comp t ((hasDerivAt_id t).const_sub 1)

private lemma hasDerivAt_log_one_add {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s ↦ Real.log (1 + s)) (1 + t)⁻¹ t := by
  have hne : 1 + t ≠ 0 := by linarith
  simpa [Function.comp_def] using
    (Real.hasDerivAt_log hne).comp t ((hasDerivAt_id t).const_add 1)

private lemma hasDerivAt_log_one_sub_sq {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (fun s ↦ Real.log (1 - s ^ 2)) (-2 * t / (1 - t ^ 2)) t := by
  have hne : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_sub 1
  simpa [Function.comp_def, div_eq_inv_mul, mul_comm, mul_assoc] using
    (Real.hasDerivAt_log hne).comp t hd

private lemma log_center_cut_ineq_unit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    -Real.log (1 - t ^ 2) + t * Real.log (1 - t) - t * Real.log (1 + t) + t ^ 2 ≤ 0 := by
  let g : ℝ → ℝ := fun s ↦ Real.log (1 - s) - Real.log (1 + s) + 2 * s
  let f : ℝ → ℝ := fun s ↦
    -Real.log (1 - s ^ 2) + s * Real.log (1 - s) - s * Real.log (1 + s) + s ^ 2
  have hg_deriv : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g (-2 * s ^ 2 / (1 - s ^ 2)) s := fun s hs ↦ by
    have h0 : 0 ≤ s := hs.1
    have h1 : s < 1 := hs.2
    have hne1 : 1 - s ≠ 0 := sub_ne_zero.mpr h1.ne'
    have hne2 : 1 + s ≠ 0 := by linarith
    have hne_sq : 1 - s ^ 2 ≠ 0 := by nlinarith
    have hd2s : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    refine (((hasDerivAt_log_one_sub h1).fun_sub
      (hasDerivAt_log_one_add (by linarith))).fun_add hd2s).congr_deriv ?_
    field_simp [hne1, hne2, hne_sq]
    ring
  have hg_anti : AntitoneOn g (Set.Ico (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs' := interior_subset hs
    rw [(hg_deriv s hs').deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg s)) (by nlinarith [hs'.1, hs'.2])
  have hg_nonpos : ∀ s ∈ Set.Ico (0 : ℝ) 1, g s ≤ 0 := fun s hs ↦
    (hg_anti ⟨le_rfl, zero_lt_one⟩ hs hs.1).trans_eq (by simp [g])
  have hf_deriv : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (g s) s := fun s hs ↦ by
    have h0 : 0 ≤ s := hs.1
    have h1 : s < 1 := hs.2
    have hne1 : 1 - s ≠ 0 := sub_ne_zero.mpr h1.ne'
    have hne2 : 1 + s ≠ 0 := by linarith
    have hne_sq : 1 - s ^ 2 ≠ 0 := by nlinarith
    have hd1 := (hasDerivAt_log_one_sub_sq (by linarith) h1).fun_neg
    have hd2 := (hasDerivAt_id s).fun_mul (hasDerivAt_log_one_sub h1)
    have hd3 := (hasDerivAt_id s).fun_mul (hasDerivAt_log_one_add (by linarith))
    refine (((hd1.fun_add hd2).fun_sub hd3).fun_add (hasDerivAt_pow 2 s)).congr_deriv ?_
    dsimp [g]
    field_simp [hne1, hne2, hne_sq]
    ring
  have hf_anti : AntitoneOn f (Set.Ico (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
      (fun s hs ↦ (hf_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hf_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hs' := interior_subset hs
        rw [(hf_deriv s hs').deriv]
        exact hg_nonpos s hs'
  exact (hf_anti ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0).trans_eq (by simp [f])

/-- **Center-cut determinant contraction**: for `1 ≤ m`, `W.PosDef`, and `0 < u ⬝ᵥ (W *ᵥ u)`,
the `β = 0` ellipsoid cut shrinks the determinant by at least `Real.exp (-(1 : ℝ) / m)`. -/
theorem det_ellipsoidCutMatrix_center_le {m : ℕ} (hm : 1 ≤ m) {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.PosDef) {u : Fin m → ℝ} (hq : 0 < u ⬝ᵥ (W *ᵥ u)) :
    (ellipsoidCutMatrix m W u 0).det ≤ Real.exp (-(1 : ℝ) / m) * W.det := by
  have hWdet : 0 < W.det := hW.det_pos
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [ellipsoidCutMatrix_one, Matrix.det_smul, Fintype.card_fin, pow_one]
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hsq : (1 - (0 : ℝ)) ^ 2 / 4 ≤ Real.exp (-1 / 2) ^ 2 := by
      have h2 := pow_le_pow_left₀ (by norm_num) hhalf 2
      linarith
    have hexp_eq : Real.exp (-1 / 2 : ℝ) ^ 2 = Real.exp (-(1 : ℝ) / (1 : ℕ)) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp_eq] at hsq
    exact mul_le_mul_of_nonneg_right hsq hWdet.le
  · have hm2' : 2 ≤ m := hm2
    rw [det_ellipsoidCutMatrix_of_two_le hm2' hW hq (by norm_num)]
    have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm2'
    have hm0 : (0 : ℝ) < m := by linarith
    have hm_sq : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by nlinarith
    have hcoeff : (((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1)) * (1 - (0 : ℝ) ^ 2)) ^ m *
        (((m : ℝ) - 1) * (1 - 0) / (((m : ℝ) + 1) * (1 + 0))) =
        ((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1)) ^ m * (((m : ℝ) - 1) / ((m : ℝ) + 1)) := by
      ring_nf
    rw [hcoeff]
    refine mul_le_mul_of_nonneg_right ?_ hWdet.le
    set t : ℝ := 1 / m
    have ht0 : 0 ≤ t := by positivity
    have htpos : 0 < t := by positivity
    have ht1 : t < 1 := by rw [div_lt_one hm0]; linarith
    have hterm1 : (m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1) = (1 - t ^ 2)⁻¹ := by
      dsimp only [t]
      field_simp [hm0.ne', hm_sq.ne', (by nlinarith [ht0, ht1] : 1 - (1 / (m : ℝ)) ^ 2 ≠ 0)]
    have hterm2 : ((m : ℝ) - 1) / ((m : ℝ) + 1) = (1 - t) / (1 + t) := by
      dsimp only [t]
      field_simp [hm0.ne', (by linarith : (m : ℝ) + 1 ≠ 0), (by linarith : 1 + 1 / (m : ℝ) ≠ 0)]
    have hpow_pos : 0 < ((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1)) ^ m :=
      pow_pos (div_pos (by nlinarith) hm_sq) m
    have hfrac_pos : 0 < ((m : ℝ) - 1) / ((m : ℝ) + 1) := div_pos (by linarith) (by linarith)
    have hpos_lhs : 0 < ((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1)) ^ m *
        (((m : ℝ) - 1) / ((m : ℝ) + 1)) := mul_pos hpow_pos hfrac_pos
    rw [← Real.exp_log hpos_lhs, Real.exp_le_exp, Real.log_mul hpow_pos.ne' hfrac_pos.ne',
      Real.log_pow, hterm1, Real.log_inv, hterm2,
      Real.log_div (sub_ne_zero.mpr ht1.ne') (by linarith)]
    have hineq := log_center_cut_ineq_unit ht0 ht1
    refine le_of_mul_le_mul_left ?_ htpos
    have hmul : t * ((m : ℝ) * -Real.log (1 - t ^ 2) + (Real.log (1 - t) - Real.log (1 + t))) =
        -Real.log (1 - t ^ 2) + t * Real.log (1 - t) - t * Real.log (1 + t) := by
      dsimp only [t]; field_simp [hm0.ne']; ring
    have hrhs : t * (-(1 : ℝ) / m) = -t ^ 2 := by dsimp only [t]; ring
    rw [hmul, hrhs]
    linarith

/-- **Shallow-cut determinant contraction**: for `1 ≤ m`, `W.PosDef`, `0 < u ⬝ᵥ (W *ᵥ u)`, and
`-(1 : ℝ) / (2 * m) ≤ β ≤ 0`, the ellipsoid cut shrinks the determinant by at least
`Real.exp (-(1 : ℝ) / (20 * m))`. -/
theorem det_ellipsoidCutMatrix_shallow_le {m : ℕ} (hm : 1 ≤ m) {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.PosDef) {u : Fin m → ℝ} (hq : 0 < u ⬝ᵥ (W *ᵥ u)) {β : ℝ}
    (hβ1 : -(1 : ℝ) / (2 * m) ≤ β) (hβ2 : β ≤ 0) :
    (ellipsoidCutMatrix m W u β).det ≤ Real.exp (-(1 : ℝ) / (20 * m)) * W.det := by
  have hWdet : 0 < W.det := hW.det_pos
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [ellipsoidCutMatrix_one, Matrix.det_smul, Fintype.card_fin, pow_one]
    have hβ_lo : -(1 / 2 : ℝ) ≤ β := by linarith
    have hratio : (1 - β) ^ 2 / 4 ≤ 19 / 20 := by nlinarith
    have hexp : (19 / 20 : ℝ) ≤ Real.exp (-(1 : ℝ) / (20 * (1 : ℕ))) := by
      linarith [Real.add_one_le_exp (-(1 : ℝ) / (20 * (1 : ℕ)))]
    exact mul_le_mul_of_nonneg_right (hratio.trans hexp) hWdet.le
  · have hm2' : 2 ≤ m := hm2
    have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm2'
    have hm0 : (0 : ℝ) < m := by linarith
    have hm_sq : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by nlinarith
    have h1mβ : 1 / 2 ≤ 1 + (m : ℝ) * β := by
      have hmul : (m : ℝ) * (-(1 : ℝ) / (2 * m)) = -1 / 2 := by field_simp [hm0.ne']
      linarith [mul_le_mul_of_nonneg_left hβ1 hm0.le]
    have h1β : 0 < 1 + β := by
      have hle : -(1 / 4 : ℝ) ≤ -(1 : ℝ) / (2 * m) := by
        rw [neg_div, neg_le, neg_neg]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      linarith
    rw [det_ellipsoidCutMatrix_of_two_le hm2' hW hq (by linarith)]
    refine mul_le_mul_of_nonneg_right ?_ hWdet.le
    set c := ((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1)) * (1 - β ^ 2)
    set r := (m : ℝ) * (1 - β) / ((m : ℝ) + 1)
    have hc_pos : 0 < c := by
      have h1βsq : 0 < 1 - β ^ 2 := by nlinarith
      exact mul_pos (div_pos (by nlinarith) hm_sq) h1βsq
    have hr_pos : 0 < r := div_pos (mul_pos hm0 (by linarith)) (by linarith)
    have hsplit : c ^ m * (((m : ℝ) - 1) * (1 - β) / (((m : ℝ) + 1) * (1 + β))) =
        c ^ (m - 1) * r ^ 2 := by
      have hm_pow : c ^ m = c ^ (m - 1) * c := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
      rw [hm_pow, mul_assoc]
      congr 1
      dsimp only [c, r]
      field_simp [hm_sq.ne', h1β.ne', (by linarith : (m : ℝ) + 1 ≠ 0)]
      ring
    rw [hsplit]
    have hc_exp : c ^ (m - 1) ≤ Real.exp ((1 - (m : ℝ) ^ 2 * β ^ 2) / ((m : ℝ) + 1)) := by
      have h2 : c ^ (m - 1) ≤ Real.exp (c - 1) ^ (m - 1) :=
        pow_le_pow_left₀ hc_pos.le (by simpa using Real.add_one_le_exp (c - 1)) (m - 1)
      rw [← Real.exp_nat_mul] at h2
      refine h2.trans (Real.exp_le_exp.mpr (le_of_eq ?_))
      rw [Nat.cast_sub hm, Nat.cast_one]
      dsimp only [c]
      field_simp [hm_sq.ne', (by linarith : (m : ℝ) + 1 ≠ 0)]
      ring
    have hr_exp : r ^ 2 ≤ Real.exp (-2 * (1 + (m : ℝ) * β) / ((m : ℝ) + 1)) := by
      have h2 : r ^ 2 ≤ Real.exp (r - 1) ^ 2 :=
        pow_le_pow_left₀ hr_pos.le (by simpa using Real.add_one_le_exp (r - 1)) 2
      rw [← Real.exp_nat_mul] at h2
      refine h2.trans (Real.exp_le_exp.mpr (le_of_eq ?_))
      dsimp only [r]
      field_simp [(by linarith : (m : ℝ) + 1 ≠ 0)]
      ring
    have hprod : c ^ (m - 1) * r ^ 2 ≤
        Real.exp ((1 - (m : ℝ) ^ 2 * β ^ 2) / ((m : ℝ) + 1)) *
          Real.exp (-2 * (1 + (m : ℝ) * β) / ((m : ℝ) + 1)) :=
      mul_le_mul hc_exp hr_exp (sq_nonneg r) (Real.exp_pos _).le
    refine hprod.trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have hsum_eq : (1 - (m : ℝ) ^ 2 * β ^ 2) / ((m : ℝ) + 1) +
        -2 * (1 + (m : ℝ) * β) / ((m : ℝ) + 1) =
        -(1 + (m : ℝ) * β) ^ 2 / ((m : ℝ) + 1) := by
      field_simp [(by linarith : (m : ℝ) + 1 ≠ 0)]
      ring
    rw [hsum_eq]
    have hsq_ge : (1 / 4 : ℝ) ≤ (1 + (m : ℝ) * β) ^ 2 := by nlinarith
    have hstep1 : -(1 + (m : ℝ) * β) ^ 2 / ((m : ℝ) + 1) ≤ -(1 : ℝ) / (4 * ((m : ℝ) + 1)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hstep2 : -(1 : ℝ) / (4 * ((m : ℝ) + 1)) ≤ -(1 : ℝ) / (20 * m) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    exact hstep1.trans hstep2

end EllipsoidCutDet

/-! ### 5. Smallest-Eigenvalue Bounds and Non-Vacuity Witness -/

section EllipsoidCutEigenvalues

private lemma eigenvaluesInc_zero_mul_dotProduct_le {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) (x : Fin m → ℝ) :
    hA.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; exact hm⟩ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hray := hA.eigenvaluesInc_zero_le_rayleighQuotient hx
    have hidx : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin m))) =
        ⟨0, by rw [Fintype.card_fin]; exact hm⟩ := Fin.ext rfl
    rwa [hidx, Matrix.le_rayleighQuotient_iff hx] at hray

private lemma le_eigenvaluesInc_zero_of_mul_dotProduct_le {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hquad : ∀ x : Fin m → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) :
    c ≤ hA.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; exact hm⟩ := by
  let i0 : Fin (Fintype.card (Fin m)) := ⟨0, by rw [Fintype.card_fin]; exact hm⟩
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  let j : Fin m := e i0.rev
  let v := hA.eigenvectorBasis j
  have hnorm : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hA.eigenvectorBasis.norm_eq_one j, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [dotProduct, Real.norm_eq_abs, sq] using h1
  have heig : hA.eigenvalues j = hA.eigenvaluesInc i0 := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def]
    simp only [Matrix.IsHermitian.eigenvalues, j, e, Equiv.symm_apply_apply]
  have hmul : A *ᵥ v.ofLp = hA.eigenvaluesInc i0 • v.ofLp := by
    rw [← heig]
    exact hA.mulVec_eigenvectorBasis j
  have hq := hquad v.ofLp
  simp only [hmul, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hq
  exact hq

/-- **Worst-case smallest-eigenvalue bound**: for `1 ≤ m`, `W.PosDef`, `0 < u ⬝ᵥ (W *ᵥ u)`, and
`-(1 : ℝ) / m < β ≤ 0`, the smallest eigenvalue shrinks by at most `(m / (m + 1)) ^ 2`. -/
theorem eigenvaluesInc_zero_ellipsoidCutMatrix_ge_mul {m : ℕ} (hm : 1 ≤ m)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef) {u : Fin m → ℝ} (hq : 0 < u ⬝ᵥ (W *ᵥ u))
    {β : ℝ} (hβ1 : -(1 : ℝ) / m < β) (hβ2 : β ≤ 0) :
    ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 *
        hW.isHermitian.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; exact hm⟩ ≤
      (isHermitian_ellipsoidCutMatrix hW.isHermitian u β).eigenvaluesInc
        ⟨0, by rw [Fintype.card_fin]; exact hm⟩ := by
  refine le_eigenvaluesInc_zero_of_mul_dotProduct_le hm
    (isHermitian_ellipsoidCutMatrix hW.isHermitian u β) fun x ↦ ?_
  have hWquad := eigenvaluesInc_zero_mul_dotProduct_le hm hW.isHermitian x
  have hWnn : 0 ≤ x ⬝ᵥ (W *ᵥ x) := hW.posSemidef.dotProduct_mulVec_nonneg x
  have hfactor : ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 * (x ⬝ᵥ (W *ᵥ x)) ≤
      x ⬝ᵥ (ellipsoidCutMatrix m W u β *ᵥ x) := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [ellipsoidCutMatrix_one, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Nat.cast_one]
      have hsq : ((1 : ℝ) / ((1 : ℝ) + 1)) ^ 2 ≤ (1 - β) ^ 2 / 4 := by nlinarith
      exact mul_le_mul_of_nonneg_right hsq hWnn
    · have hm2' : 2 ≤ m := hm2
      rw [ellipsoidCutMatrix_of_two_le hm2', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        dotProduct_vecMulVec_self_mulVec]
      set c := ((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1)) * (1 - β ^ 2)
      set α := 2 * (1 + (m : ℝ) * β) / (((m : ℝ) + 1) * (1 + β))
      have hc : 0 < c := cut_scale_pos_of_two_le hm2' hβ1 (by linarith)
      obtain ⟨hα0, _⟩ := cut_alpha_pos_and_lt_one hm2' hβ1 (by linarith)
      have hcs := sq_dotProduct_stepDir_le hW hq x
      have hlow : c * (1 - α) * (x ⬝ᵥ (W *ᵥ x)) ≤
          c * (x ⬝ᵥ (W *ᵥ x) - α * (ellipsoidCutStepDir W u ⬝ᵥ x) ^ 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith [hα0, hcs]) hc.le
      have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm2'
      have h1β_pos : 0 < 1 + β := by linarith [neg_one_lt_of_neg_one_div_lt (by omega) hβ1]
      have hca : c * (1 - α) = ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 * (1 - β) ^ 2 := by
        dsimp only [c, α]
        field_simp [(by linarith : (m : ℝ) + 1 ≠ 0), (by nlinarith : (m : ℝ) ^ 2 - 1 ≠ 0),
          h1β_pos.ne']
        ring
      have h1β_sq : 1 ≤ (1 - β) ^ 2 := by nlinarith
      have hle : ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 * (x ⬝ᵥ (W *ᵥ x)) ≤
          c * (1 - α) * (x ⬝ᵥ (W *ᵥ x)) := by
        rw [hca]
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (sq_nonneg _) h1β_sq) hWnn
      exact hle.trans hlow
  rw [show ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 *
      hW.isHermitian.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; exact hm⟩ * (x ⬝ᵥ x) =
      ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 *
        (hW.isHermitian.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; exact hm⟩ * (x ⬝ᵥ x))
      by ring]
  exact (mul_le_mul_of_nonneg_left hWquad (sq_nonneg _)).trans hfactor

private lemma dotProduct_self_le_one_of_norm_toLp_le_one {m : ℕ} {u : Fin m → ℝ}
    (hu : ‖WithLp.toLp 2 u‖ ≤ 1) : u ⬝ᵥ u ≤ 1 := by
  have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (WithLp.toLp 2 u)]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa [dotProduct, Real.norm_eq_abs, sq] using hsq

private lemma diagonal_mulVec_dotProduct {m : ℕ} (w x y : Fin m → ℝ) :
    x ⬝ᵥ (Matrix.diagonal w *ᵥ y) = ∑ i : Fin m, w i * x i * y i := by
  simp [dotProduct, Matrix.mulVec_diagonal, mul_assoc, mul_left_comm]

private lemma eigenvaluesInc_zero_pos_of_posDef {m : ℕ} (hm : 1 ≤ m)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef) :
    0 < hW.isHermitian.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; exact hm⟩ := by
  rw [Matrix.IsHermitian.eigenvaluesInc_def]
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  have heq : hW.isHermitian.eigenvalues₀
      (⟨0, by rw [Fintype.card_fin]; exact hm⟩ : Fin (Fintype.card (Fin m))).rev =
      hW.isHermitian.eigenvalues
        (e (⟨0, by rw [Fintype.card_fin]; exact hm⟩ : Fin (Fintype.card (Fin m))).rev) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [heq]
  exact hW.eigenvalues_pos _

private lemma eigenvaluesInc_zero_le_diagonal_entry {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ)
    (i : Fin m) :
    (Matrix.isHermitian_diagonal w).eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; exact hm⟩ ≤
      w i := by
  have hq := eigenvaluesInc_zero_mul_dotProduct_le hm (Matrix.isHermitian_diagonal w)
    (Pi.single i (1 : ℝ))
  have hnorm : (Pi.single i (1 : ℝ) : Fin m → ℝ) ⬝ᵥ Pi.single i (1 : ℝ) = 1 := by
    rw [dotProduct_single, Pi.single_eq_same, mul_one]
  have hdiag : (Pi.single i (1 : ℝ) : Fin m → ℝ) ⬝ᵥ
      (Matrix.diagonal w *ᵥ Pi.single i (1 : ℝ)) = w i := by
    rw [dotProduct_comm, dotProduct_single, Matrix.mulVec_diagonal, Pi.single_eq_same,
      mul_one, mul_one]
  rwa [hnorm, hdiag, mul_one] at hq

private lemma diag_small_sum_big_le {m : ℕ} {w u : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {α q wMin lam0 : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 2 / 3) (hq : 0 < q)
    (hq_eq : q = u ⬝ᵥ (Matrix.diagonal w *ᵥ u)) (hlam0_lt : lam0 < wMin)
    (hd_pos : ∀ i, 0 < w i - lam0) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ 10 * wMin ≤ w i),
        (α / q) * (w i ^ 2 / (w i - lam0)) * u i ^ 2 ≤ 20 / 27 := by
  let Sbig := Finset.univ.filter (fun i ↦ 10 * wMin ≤ w i)
  have hterm : ∀ i ∈ Sbig, (α / q) * (w i ^ 2 / (w i - lam0)) * u i ^ 2 ≤
      (α / q) * (10 / 9) * (w i * u i ^ 2) := fun i hi ↦ by
    have hwi : 10 * wMin ≤ w i := (Finset.mem_filter.mp hi).2
    have hdi_ge : (9 / 10 : ℝ) * w i ≤ w i - lam0 := by linarith
    have hdiv_le : w i ^ 2 / (w i - lam0) ≤ (10 / 9 : ℝ) * w i := by
      rw [div_le_iff₀ (hd_pos i)]; nlinarith [hw i]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiv_le (div_nonneg hα_pos.le hq.le)) (sq_nonneg _)).trans_eq
      (by ring)
  have hsum1 : ∑ i ∈ Sbig, (α / q) * (w i ^ 2 / (w i - lam0)) * u i ^ 2 ≤
      (α / q) * (10 / 9) * ∑ i ∈ Sbig, w i * u i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have hsum2 : ∑ i ∈ Sbig, w i * u i ^ 2 ≤ q := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun i ↦ 10 * wMin ≤ w i) Finset.univ)
      fun i _ _ ↦ mul_nonneg (hw i).le (sq_nonneg (u i))
    refine hle.trans_eq ?_
    rw [hq_eq, diagonal_mulVec_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  calc ∑ i ∈ Sbig, (α / q) * (w i ^ 2 / (w i - lam0)) * u i ^ 2
      ≤ (α / q) * (10 / 9) * ∑ i ∈ Sbig, w i * u i ^ 2 := hsum1
    _ ≤ (α / q) * (10 / 9) * q :=
        mul_le_mul_of_nonneg_left hsum2 (mul_nonneg (div_nonneg hα_pos.le hq.le) (by norm_num))
    _ = α * (10 / 9) := by field_simp [hq.ne']
    _ ≤ (2 / 3) * (10 / 9) := by nlinarith
    _ = 20 / 27 := by norm_num

private lemma diag_small_sum_small_le {m : ℕ} (hm0 : (0 : ℝ) < m) {w u : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (hu : u ⬝ᵥ u ≤ 1) {α q c wMin : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ 2 / 3) (hq : 0 < q) (hc_pos : 0 < c)
    (h1_sub_inv_c : 3 / (4 * (m : ℝ) ^ 2) ≤ 1 - c⁻¹) (hwMin_le : ∀ i, wMin ≤ w i)
    (hwMin_lt_q : wMin < q / (100 * (m : ℝ) ^ 2)) (hd_pos : ∀ i, 0 < w i - wMin / c) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ (10 * wMin ≤ w i)),
        (α / q) * (w i ^ 2 / (w i - wMin / c)) * u i ^ 2 ≤ 4 / 45 := by
  let Ssmall := Finset.univ.filter (fun i ↦ ¬ (10 * wMin ≤ w i))
  have hterm : ∀ i ∈ Ssmall, (α / q) * (w i ^ 2 / (w i - wMin / c)) * u i ^ 2 ≤
      (α * (2 / 15)) * u i ^ 2 := fun i hi ↦ by
    have hwi_lt : w i < 10 * wMin := by linarith [(Finset.mem_filter.mp hi).2]
    have hdi_ge : w i * (3 / (4 * (m : ℝ) ^ 2)) ≤ w i - wMin / c := by
      have hlam_le : wMin / c ≤ w i * c⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hwMin_le i) (inv_nonneg.mpr hc_pos.le)
      exact (mul_le_mul_of_nonneg_left h1_sub_inv_c (hw i).le).trans (by linarith)
    have hfrac_le : w i ^ 2 / (w i - wMin / c) ≤ (4 * (m : ℝ) ^ 2 / 3) * w i := by
      rw [div_le_iff₀ (hd_pos i)]
      have hcancel : (4 * (m : ℝ) ^ 2 / 3) * w i * (w i * (3 / (4 * (m : ℝ) ^ 2))) = w i ^ 2 := by
        field_simp [hm0.ne']
      calc w i ^ 2 = (4 * (m : ℝ) ^ 2 / 3) * w i * (w i * (3 / (4 * (m : ℝ) ^ 2))) := hcancel.symm
        _ ≤ (4 * (m : ℝ) ^ 2 / 3) * w i * (w i - wMin / c) :=
            mul_le_mul_of_nonneg_left hdi_ge (mul_nonneg (by positivity) (hw i).le)
    have hw_bound : (4 * (m : ℝ) ^ 2 / 3) * w i ≤ (2 / 15 : ℝ) * q := by
      have h1 : (4 * (m : ℝ) ^ 2 / 3) * w i ≤ (4 * (m : ℝ) ^ 2 / 3) * (10 * wMin) :=
        mul_le_mul_of_nonneg_left hwi_lt.le (by positivity)
      have h2 : (4 * (m : ℝ) ^ 2 / 3) * (10 * wMin) ≤
          (4 * (m : ℝ) ^ 2 / 3) * (10 * (q / (100 * (m : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwMin_lt_q.le (by norm_num))
          (by positivity)
      have h3 : (4 * (m : ℝ) ^ 2 / 3) * (10 * (q / (100 * (m : ℝ) ^ 2))) = (2 / 15 : ℝ) * q := by
        field_simp [hm0.ne']; ring
      exact h1.trans (h2.trans_eq h3)
    have hcoeff_le : (α / q) * (w i ^ 2 / (w i - wMin / c)) ≤ α * (2 / 15) := by
      calc (α / q) * (w i ^ 2 / (w i - wMin / c))
          ≤ (α / q) * ((2 / 15 : ℝ) * q) :=
            mul_le_mul_of_nonneg_left (hfrac_le.trans hw_bound) (div_nonneg hα_pos.le hq.le)
        _ = α * (2 / 15) := by field_simp [hq.ne']
    exact mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)
  have hsum1 : ∑ i ∈ Ssmall, (α / q) * (w i ^ 2 / (w i - wMin / c)) * u i ^ 2 ≤
      (α * (2 / 15)) * ∑ i ∈ Ssmall, u i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have hsum2 : ∑ i ∈ Ssmall, u i ^ 2 ≤ 1 := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun i ↦ ¬ 10 * wMin ≤ w i) Finset.univ)
      fun i _ _ ↦ sq_nonneg (u i)
    exact hle.trans (by simpa [dotProduct, sq] using hu)
  calc ∑ i ∈ Ssmall, (α / q) * (w i ^ 2 / (w i - wMin / c)) * u i ^ 2
      ≤ (α * (2 / 15)) * ∑ i ∈ Ssmall, u i ^ 2 := hsum1
    _ ≤ (α * (2 / 15)) * 1 := mul_le_mul_of_nonneg_left hsum2 (mul_nonneg hα_pos.le (by norm_num))
    _ ≤ (2 / 3) * (2 / 15) := by linarith
    _ = 4 / 45 := by norm_num

/-- **Cohen–Lobel–Paes Leme smallest-eigenvalue preservation**: for `2 ≤ m`, a positive diagonal
matrix `W = Matrix.diagonal w`, `‖WithLp.toLp 2 u‖ ≤ 1`, `ε > 0` with `ε ^ 2 < u ⬝ᵥ (W *ᵥ u)`,
shallow cut `-(1 : ℝ) / (2 * m) ≤ β ≤ 0`, and small minimum eigenvalue
`λ_min(W) ≤ (ε / (10 * m)) ^ 2`, the ellipsoid cut does not decrease the smallest eigenvalue. -/
theorem eigenvaluesInc_zero_ellipsoidCutMatrix_ge_of_diag_small {m : ℕ} (hm : 2 ≤ m)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {u : Fin m → ℝ} (hu : ‖WithLp.toLp 2 u‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hq_gt : ε ^ 2 < u ⬝ᵥ (Matrix.diagonal w *ᵥ u))
    {β : ℝ} (hβ1 : -(1 : ℝ) / (2 * m) ≤ β) (hβ2 : β ≤ 0)
    (hmin : (Matrix.isHermitian_diagonal w).eigenvaluesInc
      ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤ (ε / (10 * m)) ^ 2) :
    (Matrix.isHermitian_diagonal w).eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤
      (isHermitian_ellipsoidCutMatrix (Matrix.isHermitian_diagonal w) u β).eigenvaluesInc
        ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
  have hm1 : 1 ≤ m := by omega
  have hW : (Matrix.diagonal w).PosDef := Matrix.PosDef.diagonal hw
  set wMin := (Matrix.isHermitian_diagonal w).eigenvaluesInc
    ⟨0, by rw [Fintype.card_fin]; exact hm1⟩
  have hwMin_pos : 0 < wMin := eigenvaluesInc_zero_pos_of_posDef hm1 hW
  have hwMin_le : ∀ i, wMin ≤ w i := eigenvaluesInc_zero_le_diagonal_entry hm1 w
  set q := u ⬝ᵥ (Matrix.diagonal w *ᵥ u)
  have hq : 0 < q := lt_trans (sq_pos_of_pos hε) hq_gt
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hβ_lt : -(1 : ℝ) / m < β := by
    have : -(1 : ℝ) / m < -(1 : ℝ) / (2 * m) := by
      rw [neg_div, neg_div, neg_lt_neg_iff]
      exact div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
    linarith
  have hβ_gt_neg1 : -1 < β := neg_one_lt_of_neg_one_div_lt hm1 hβ_lt
  have hβ_sq : (m : ℝ) ^ 2 * β ^ 2 ≤ 1 / 4 := by
    have hmul : (m : ℝ) * (-(1 : ℝ) / (2 * m)) = -1 / 2 := by field_simp [hm0.ne']
    have hmul1 : -1 / 2 ≤ (m : ℝ) * β := by
      linarith [mul_le_mul_of_nonneg_left hβ1 hm0.le]
    have hmul2 : (m : ℝ) * β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm0.le hβ2
    nlinarith [sq ((m : ℝ) * β)]
  set c := ((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1)) * (1 - β ^ 2)
  set α := 2 * (1 + (m : ℝ) * β) / (((m : ℝ) + 1) * (1 + β))
  have hm_sq : 0 < (m : ℝ) ^ 2 - 1 := by nlinarith
  have hc_pos : 0 < c := cut_scale_pos_of_two_le hm hβ_lt (by linarith)
  have hc_gt_one : 1 < c := by
    rw [← sub_pos]
    have hsub : c - 1 = (1 - (m : ℝ) ^ 2 * β ^ 2) / ((m : ℝ) ^ 2 - 1) := by
      dsimp only [c]; field_simp [hm_sq.ne']; ring
    rw [hsub]
    exact div_pos (by linarith) hm_sq
  have h1_sub_inv_c : 3 / (4 * (m : ℝ) ^ 2) ≤ 1 - c⁻¹ := by
    have h1βsq : 0 < 1 - β ^ 2 := by nlinarith
    have heq : 1 - c⁻¹ = (1 - (m : ℝ) ^ 2 * β ^ 2) / ((m : ℝ) ^ 2 * (1 - β ^ 2)) := by
      dsimp only [c]; field_simp [hm_sq.ne', hm0.ne', h1βsq.ne']; ring
    have hnum : 3 ≤ 4 * (1 - (m : ℝ) ^ 2 * β ^ 2) := by linarith
    rw [heq, div_le_div_iff₀ (by positivity) (mul_pos (sq_pos_of_pos hm0) h1βsq)]
    calc 3 * ((m : ℝ) ^ 2 * (1 - β ^ 2))
        ≤ 3 * (m : ℝ) ^ 2 := by nlinarith [sq_nonneg β, sq_pos_of_pos hm0]
      _ ≤ 4 * (m : ℝ) ^ 2 * (1 - (m : ℝ) ^ 2 * β ^ 2) := by
          nlinarith [sq_pos_of_pos hm0, hnum]
      _ = (1 - (m : ℝ) ^ 2 * β ^ 2) * (4 * (m : ℝ) ^ 2) := by ring
  have hα_pos : 0 < α := (cut_alpha_pos_and_lt_one hm hβ_lt (by linarith)).1
  have hα_le : α ≤ 2 / 3 := by
    have h1β : 0 < 1 + β := by linarith
    have hmβ_le : 1 + (m : ℝ) * β ≤ 1 + β := by nlinarith
    dsimp only [α]
    rw [div_le_div_iff₀ (mul_pos (by linarith) h1β) (by norm_num)]
    nlinarith
  set lam0 := wMin / c
  have hlam0_lt : lam0 < wMin := div_lt_self hwMin_pos hc_gt_one
  set d : Fin m → ℝ := fun i ↦ w i - lam0
  have hd_pos : ∀ i, 0 < d i := fun i ↦ by linarith [hwMin_le i]
  set D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal d
  have hD : D.PosDef := Matrix.PosDef.diagonal hd_pos
  set v : Fin m → ℝ := Real.sqrt α • ellipsoidCutStepDir (Matrix.diagonal w) u
  have hv_def : ∀ i, v i ^ 2 = (α / q) * w i ^ 2 * u i ^ 2 := fun i ↦ by
    simp only [v, Pi.smul_apply, smul_eq_mul, ellipsoidCutStepDir_def, Matrix.mulVec_diagonal,
      mul_pow, Real.sq_sqrt hα_pos.le]
    rw [inv_pow, Real.sq_sqrt hq.le]
    dsimp only [q]
    ring
  have hD_inv_sum : v ⬝ᵥ (D⁻¹ *ᵥ v) = ∑ i : Fin m, (α / q) * (w i ^ 2 / d i) * u i ^ 2 := by
    have hDinv : D⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; exact mul_inv_cancel₀ (hd_pos i).ne'
    rw [hDinv]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hvi : v i * ((d i)⁻¹ * v i) = v i ^ 2 / d i := by ring
    rw [hvi, hv_def]
    ring
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin m ↦ 10 * wMin ≤ w i) (fun i ↦ (α / q) * (w i ^ 2 / d i) * u i ^ 2)
  have hbig := diag_small_sum_big_le hw hα_pos hα_le hq rfl hlam0_lt hd_pos
  have hwMin_lt_q : wMin < q / (100 * (m : ℝ) ^ 2) := by
    have heps : (ε / (10 * m)) ^ 2 < q / (100 * (m : ℝ) ^ 2) := by
      rw [div_pow, show (10 * (m : ℝ)) ^ 2 = 100 * (m : ℝ) ^ 2 by ring]
      exact div_lt_div_of_pos_right hq_gt (by positivity)
    exact hmin.trans_lt heps
  have hsmall := diag_small_sum_small_le hm0 hw (dotProduct_self_le_one_of_norm_toLp_le_one hu)
    hα_pos hα_le hq hc_pos h1_sub_inv_c hwMin_le hwMin_lt_q hd_pos
  have hv_quad_le : v ⬝ᵥ (D⁻¹ *ᵥ v) ≤ 1 := by
    rw [hD_inv_sum, ← hsplit]
    exact (add_le_add hbig hsmall).trans (by norm_num)
  refine le_eigenvaluesInc_zero_of_mul_dotProduct_le hm1
    (isHermitian_ellipsoidCutMatrix (Matrix.isHermitian_diagonal w) u β) fun x ↦ ?_
  have hcs := hD.inv.star_dotProduct_mulVec_mul_le v (D *ᵥ x)
  simp only [star_trivial] at hcs
  have h1 : v ⬝ᵥ (D⁻¹ *ᵥ (D *ᵥ x)) = v ⬝ᵥ x := by rw [posDef_inv_mulVec_mulVec hD]
  have h2 : (D *ᵥ x) ⬝ᵥ (D⁻¹ *ᵥ (D *ᵥ x)) = x ⬝ᵥ (D *ᵥ x) := by
    rw [posDef_inv_mulVec_mulVec hD, dotProduct_comm]
  rw [h1, h2] at hcs
  have hDnn : 0 ≤ x ⬝ᵥ (D *ᵥ x) := hD.posSemidef.dotProduct_mulVec_nonneg x
  have hvx_sq : (v ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ (D *ᵥ x) := by
    rw [sq]; exact hcs.trans (mul_le_of_le_one_left hDnn hv_quad_le)
  have hD_expand : x ⬝ᵥ (D *ᵥ x) = x ⬝ᵥ (Matrix.diagonal w *ᵥ x) - lam0 * (x ⬝ᵥ x) := by
    simp only [D, d, dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hvx_expand : (v ⬝ᵥ x) ^ 2 = α * (ellipsoidCutStepDir (Matrix.diagonal w) u ⬝ᵥ x) ^ 2 := by
    dsimp only [v]; rw [smul_dotProduct, smul_eq_mul, mul_pow, Real.sq_sqrt hα_pos.le]
  have hmul_c : 0 ≤ c * (x ⬝ᵥ (D *ᵥ x) - (v ⬝ᵥ x) ^ 2) :=
    mul_nonneg hc_pos.le (sub_nonneg.mpr hvx_sq)
  have hclam : c * lam0 = wMin := mul_div_cancel₀ wMin hc_pos.ne'
  have hN_expand : x ⬝ᵥ (ellipsoidCutMatrix m (Matrix.diagonal w) u β *ᵥ x) - wMin * (x ⬝ᵥ x) =
      c * (x ⬝ᵥ (D *ᵥ x) - (v ⬝ᵥ x) ^ 2) := by
    rw [ellipsoidCutMatrix_of_two_le hm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_vecMulVec_self_mulVec]
    change c * (x ⬝ᵥ (Matrix.diagonal w *ᵥ x) -
        α * (ellipsoidCutStepDir (Matrix.diagonal w) u ⬝ᵥ x) ^ 2) - wMin * (x ⬝ᵥ x) =
      c * (x ⬝ᵥ (D *ᵥ x) - (v ⬝ᵥ x) ^ 2)
    rw [hD_expand, hvx_expand, mul_sub, mul_sub, mul_sub, ← mul_assoc c lam0, hclam]
    ring
  linarith

/-- Non-vacuity witness on `Fin 2`: a non-isotropic diagonal ellipsoid satisfying all hypotheses
of `eigenvaluesInc_zero_ellipsoidCutMatrix_ge_of_diag_small` and `subset_ellipsoidSlice_cut`,
together with a half-space witness `v` in the updated ellipsoid and strict eigenvalue growth
from `1 / 400` to `1 / 320`. -/
theorem exists_fin_two_ellipsoidCut_diag_small_witness :
    ∃ (w u v : Fin 2 → ℝ) (ε β : ℝ),
      (∀ i, 0 < w i) ∧ 0 < ε ∧ ε ^ 2 < u ⬝ᵥ (Matrix.diagonal w *ᵥ u) ∧
      ‖WithLp.toLp 2 u‖ ≤ 1 ∧ -(1 : ℝ) / (2 * 2) ≤ β ∧ β ≤ 0 ∧
      (Matrix.isHermitian_diagonal w).eigenvaluesInc ⟨0, by simp⟩ ≤ (ε / (10 * 2)) ^ 2 ∧
      v ∈ ellipsoidSlice (Matrix.diagonal w) ∧
      β * Real.sqrt (u ⬝ᵥ (Matrix.diagonal w *ᵥ u)) ≤ u ⬝ᵥ v ∧
      (v - ellipsoidCutCenter 2 (Matrix.diagonal w) u β) ⬝ᵥ
        ((ellipsoidCutMatrix 2 (Matrix.diagonal w) u β)⁻¹ *ᵥ
          (v - ellipsoidCutCenter 2 (Matrix.diagonal w) u β)) ≤ 1 ∧
      (Matrix.isHermitian_diagonal w).eigenvaluesInc ⟨0, by simp⟩ <
        (isHermitian_ellipsoidCutMatrix (Matrix.isHermitian_diagonal w) u β).eigenvaluesInc
          ⟨0, by simp⟩ := by
  let w : Fin 2 → ℝ := ![1 / 400, 2]
  have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  let u : Fin 2 → ℝ := ![0, 1]
  have hq : (1 : ℝ) ^ 2 < u ⬝ᵥ (Matrix.diagonal w *ᵥ u) := by
    simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, w, u]
  have hq_pos : 0 < u ⬝ᵥ (Matrix.diagonal w *ᵥ u) := lt_trans (by norm_num) hq
  have hu : ‖WithLp.toLp 2 u‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, u]
  let v : Fin 2 → ℝ := ![0, (Real.sqrt 2)⁻¹]
  have hv : v ∈ ellipsoidSlice (Matrix.diagonal w) := by
    rw [mem_ellipsoidSlice_iff]
    have hDinv : (Matrix.diagonal w)⁻¹ = Matrix.diagonal (fun i ↦ (w i)⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; exact mul_inv_cancel₀ (hw i).ne'
    rw [hDinv]
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Fin.isValue, v, w,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
    rw [show (√2)⁻¹ * ((2 : ℝ)⁻¹ * (√2)⁻¹) = (√2)⁻¹ ^ 2 * 2⁻¹ by ring,
      inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hcut : (-1 / 4 : ℝ) * Real.sqrt (u ⬝ᵥ (Matrix.diagonal w *ᵥ u)) ≤ u ⬝ᵥ v := by
    have huv : 0 ≤ u ⬝ᵥ v := by
      simp [dotProduct, Fin.sum_univ_two, u, v]
    have hneg : (-1 / 4 : ℝ) * Real.sqrt (u ⬝ᵥ (Matrix.diagonal w *ᵥ u)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)
    exact hneg.trans huv
  have hcut_mem := subset_ellipsoidSlice_cut (by norm_num) (Matrix.PosDef.diagonal hw) hq_pos
    (by norm_num) (by norm_num) hv hcut
  have hw_mono : Monotone w := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [w]
  have hmin_eq : (Matrix.isHermitian_diagonal w).eigenvaluesInc ⟨0, by simp⟩ = 1 / 400 := by
    rw [Matrix.IsHermitian.eigenvaluesInc_diagonal hw_mono]; rfl
  let w' : Fin 2 → ℝ := ![1 / 320, 25 / 18]
  have hN_eq : ellipsoidCutMatrix 2 (Matrix.diagonal w) u (-1 / 4) = Matrix.diagonal w' := by
    rw [ellipsoidCutMatrix_of_two_le (le_refl 2)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ellipsoidCutStepDir_def, Matrix.mulVec_diagonal, Matrix.vecMulVec_apply,
        dotProduct, Fin.sum_univ_two, w, u, w']
    · norm_num
    · ring_nf; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hw'_mono : Monotone w' := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [w']
  have hminN_eq : (isHermitian_ellipsoidCutMatrix (Matrix.isHermitian_diagonal w) u
      (-1 / 4)).eigenvaluesInc ⟨0, by simp⟩ = 1 / 320 := by
    rw [Matrix.IsHermitian.eigenvaluesInc_congr hN_eq _ (Matrix.isHermitian_diagonal w'),
      Matrix.IsHermitian.eigenvaluesInc_diagonal hw'_mono]
    rfl
  refine ⟨w, u, v, 1, -1 / 4, hw, one_pos, hq, hu, by norm_num, by norm_num, ?_, hv, hcut,
    hcut_mem, ?_⟩
  · rw [hmin_eq]; norm_num
  · rw [hmin_eq, hminN_eq]; norm_num

end EllipsoidCutEigenvalues

end Optimization
