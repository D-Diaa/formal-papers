/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Congruence Invariance and Two-by-Two Sylvester Criteria

Algebraic matrix-definiteness tools for real square matrices and real $2 \times 2$ symmetric
matrices:

1. **Congruence and positive scalar scaling**: `Matrix.posDef_congruence_iff_of_isUnit_det`,
   `Matrix.posSemidef_congruence_iff_of_isUnit_det`, `Matrix.smul_posDef_of_pos`, and
   `Matrix.smul_posSemidef_of_nonneg`.
2. **Exact $2 \times 2$ Sylvester criteria**: `Matrix.sylvester_finTwo_posDef_iff`,
   `Matrix.sylvester_finTwo_posDef_iff_snd`, `Matrix.sylvester_finTwo_posSemidef_iff`,
   `Matrix.sylvester_finTwo_posSemidef_of_pos_topLeft`, and
   `Matrix.sylvester_finTwo_posSemidef_of_pos_botRight`.
3. **Semidefinite corner-case sharpness**: `Matrix.not_posSemidef_zero_top_left_finTwo` showing
   that `0 ≤ M 0 0` and `0 ≤ M 0 0 * M 1 1 - M 0 1 ^ 2` alone do not imply `M.PosSemidef` when
   `M 0 0 = 0`.

## Formalization notes

None.
-/

public section

namespace Matrix

section CongruenceAndScaling

variable {m : ℕ}

/-- Congruence by an invertible real matrix `P` preserves and reflects positive definiteness. -/
theorem posDef_congruence_iff_of_isUnit_det {P H : Matrix (Fin m) (Fin m) ℝ}
    (hP : IsUnit P.det) : (Pᵀ * H * P).PosDef ↔ H.PosDef := by
  have hP_unit : IsUnit P := P.isUnit_iff_isUnit_det.mpr hP
  have hP_inj : Function.Injective P.mulVec := mulVec_injective_iff_isUnit.mpr hP_unit
  have hPi_inj : Function.Injective P⁻¹.mulVec :=
    mulVec_injective_iff_isUnit.mpr (isUnit_nonsing_inv_iff.mpr hP_unit)
  refine ⟨fun hcong ↦ ?_, fun hH ↦ ?_⟩
  · have hc := hcong.conjTranspose_mul_mul_same hPi_inj
    rw [conjTranspose_eq_transpose_of_trivial] at hc
    have hcancel : (P⁻¹)ᵀ * (Pᵀ * H * P) * P⁻¹ = H := by
      calc (P⁻¹)ᵀ * (Pᵀ * H * P) * P⁻¹
          = (P * P⁻¹)ᵀ * H * (P * P⁻¹) := by simp [transpose_mul, Matrix.mul_assoc]
        _ = H := by rw [mul_nonsing_inv P hP, transpose_one, Matrix.one_mul, Matrix.mul_one]
    rwa [hcancel] at hc
  · have hc := hH.conjTranspose_mul_mul_same hP_inj
    rwa [conjTranspose_eq_transpose_of_trivial] at hc

/-- Congruence by an invertible real matrix `P` preserves and reflects positive semidefiniteness. -/
theorem posSemidef_congruence_iff_of_isUnit_det {P H : Matrix (Fin m) (Fin m) ℝ}
    (hP : IsUnit P.det) : (Pᵀ * H * P).PosSemidef ↔ H.PosSemidef := by
  refine ⟨fun hcong ↦ ?_, fun hH ↦ ?_⟩
  · have hc := hcong.conjTranspose_mul_mul_same P⁻¹
    rw [conjTranspose_eq_transpose_of_trivial] at hc
    have hcancel : (P⁻¹)ᵀ * (Pᵀ * H * P) * P⁻¹ = H := by
      calc (P⁻¹)ᵀ * (Pᵀ * H * P) * P⁻¹
          = (P * P⁻¹)ᵀ * H * (P * P⁻¹) := by simp [transpose_mul, Matrix.mul_assoc]
        _ = H := by rw [mul_nonsing_inv P hP, transpose_one, Matrix.one_mul, Matrix.mul_one]
    rwa [hcancel] at hc
  · have hc := hH.conjTranspose_mul_mul_same P
    rwa [conjTranspose_eq_transpose_of_trivial] at hc

/-- Positive scalar multiples of positive definite real matrices are positive definite. -/
theorem smul_posDef_of_pos {c : ℝ} (hc : 0 < c) {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) : (c • H).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (by rw [IsHermitian, conjTranspose_smul, star_trivial, hH.isHermitian.eq]) fun x hx ↦ ?_
  simp only [star_trivial, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc (by simpa [star_trivial] using hH.dotProduct_mulVec_pos hx)

/-- Nonnegative scalar multiples of positive semidefinite real matrices are positive
semidefinite. -/
theorem smul_posSemidef_of_nonneg {c : ℝ} (hc : 0 ≤ c) {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosSemidef) : (c • H).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [IsHermitian, conjTranspose_smul, star_trivial, hH.isHermitian.eq]) fun x ↦ ?_
  simp only [star_trivial, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hc (by simpa [star_trivial] using hH.dotProduct_mulVec_nonneg x)

end CongruenceAndScaling

section SylvesterFinTwo

private lemma isHermitian_finTwo_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.IsHermitian ↔ M 0 1 = M 1 0 := by
  rw [isHermitian_iff_isSymm]
  refine ⟨fun h ↦ h.apply 1 0, fun h ↦ ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h]

private lemma dotProduct_mulVec_finTwo {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : M 0 1 = M 1 0) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 := by
  simp only [dotProduct, mulVec, Fin.sum_univ_two, ← hsym]
  ring

private lemma pos_quad_of_sylvester {a b d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - b ^ 2)
    {x0 x1 : ℝ} (hx : x0 ≠ 0 ∨ x1 ≠ 0) :
    0 < a * x0 ^ 2 + 2 * b * x0 * x1 + d * x1 ^ 2 := by
  have hid : a * (a * x0 ^ 2 + 2 * b * x0 * x1 + d * x1 ^ 2) =
      (a * x0 + b * x1) ^ 2 + (a * d - b ^ 2) * x1 ^ 2 := by ring
  have hprod : 0 < a * (a * x0 ^ 2 + 2 * b * x0 * x1 + d * x1 ^ 2) := by
    rw [hid]
    rcases hx with hx0 | hx1
    · by_cases h1 : x1 = 0
      · subst h1
        have hax : a * x0 ≠ 0 := mul_ne_zero ha.ne' hx0
        nlinarith [sq_pos_of_ne_zero hax]
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero h1))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero hx1))
  exact pos_of_mul_pos_right hprod ha.le

/-- **Sylvester's criterion** for a real $2 \times 2$ matrix to be positive definite (using the
top-left entry `M 0 0` and determinant). -/
theorem sylvester_finTwo_posDef_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.PosDef ↔ M 0 1 = M 1 0 ∧ 0 < M 0 0 ∧ 0 < M 0 0 * M 1 1 - M 0 1 ^ 2 := by
  refine ⟨fun hM ↦ ?_, ?_⟩
  · have hsym : M 0 1 = M 1 0 := (isHermitian_finTwo_iff M).mp hM.isHermitian
    have h00 : 0 < M 0 0 := by simpa using hM.diag_pos (i := (0 : Fin 2))
    let v : Fin 2 → ℝ := ![-M 0 1, M 0 0]
    have hv : v ≠ 0 := fun hv0 ↦ h00.ne' (by simpa [v] using congrFun hv0 1)
    have hq := hM.dotProduct_mulVec_pos hv
    rw [star_trivial, dotProduct_mulVec_finTwo hsym] at hq
    have hmul : M 0 0 * (M 0 0 * M 1 1 - M 0 1 ^ 2) =
        M 0 0 * (-M 0 1) ^ 2 + 2 * M 0 1 * (-M 0 1) * M 0 0 + M 1 1 * M 0 0 ^ 2 := by ring
    have hpos : 0 < M 0 0 * (M 0 0 * M 1 1 - M 0 1 ^ 2) := by
      simpa [v, hmul] using hq
    exact ⟨hsym, h00, pos_of_mul_pos_right hpos h00.le⟩
  · rintro ⟨hsym, h00, hdet⟩
    refine PosDef.of_dotProduct_mulVec_pos ((isHermitian_finTwo_iff M).mpr hsym) fun x hx ↦ ?_
    have hxy : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hnone
      obtain ⟨hx0, hx1⟩ := not_or.mp hnone
      exact hx (funext fun i ↦ by fin_cases i <;> [exact not_not.mp hx0; exact not_not.mp hx1])
    rw [star_trivial, dotProduct_mulVec_finTwo hsym]
    exact pos_quad_of_sylvester h00 hdet hxy

/-- **Sylvester's criterion** for a real $2 \times 2$ matrix to be positive definite (using the
bottom-right entry `M 1 1` and determinant). -/
theorem sylvester_finTwo_posDef_iff_snd (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.PosDef ↔ M 0 1 = M 1 0 ∧ 0 < M 1 1 ∧ 0 < M 0 0 * M 1 1 - M 0 1 ^ 2 := by
  rw [sylvester_finTwo_posDef_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h00, hdet⟩ ↦ ?_, fun ⟨h11, hdet⟩ ↦ ?_⟩
  · refine ⟨?_, hdet⟩
    have h01 : 0 < M 0 0 * M 1 1 := lt_of_le_of_lt (sq_nonneg _) (sub_pos.mp hdet)
    exact pos_of_mul_pos_right h01 h00.le
  · refine ⟨?_, hdet⟩
    have h01 : 0 < M 0 0 * M 1 1 := lt_of_le_of_lt (sq_nonneg _) (sub_pos.mp hdet)
    exact pos_of_mul_pos_left h01 h11.le

/-- **Sylvester's criterion** for a real $2 \times 2$ matrix to be positive semidefinite. -/
theorem sylvester_finTwo_posSemidef_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.PosSemidef ↔
      M 0 1 = M 1 0 ∧ 0 ≤ M 0 0 ∧ 0 ≤ M 1 1 ∧ 0 ≤ M 0 0 * M 1 1 - M 0 1 ^ 2 := by
  refine ⟨fun hM ↦ ?_, ?_⟩
  · have hsym : M 0 1 = M 1 0 := (isHermitian_finTwo_iff M).mp hM.isHermitian
    have h00 : 0 ≤ M 0 0 := by simpa using hM.diag_nonneg (i := (0 : Fin 2))
    have h11 : 0 ≤ M 1 1 := by simpa using hM.diag_nonneg (i := (1 : Fin 2))
    refine ⟨hsym, h00, h11, ?_⟩
    rcases eq_or_lt_of_le h00 with h0 | h0
    · have h01 : M 0 1 = 0 := by
        by_contra hne
        let t : ℝ := -(M 1 1 + 1) / (2 * M 0 1)
        have hq := hM.dotProduct_mulVec_nonneg ![t, 1]
        rw [star_trivial, dotProduct_mulVec_finTwo hsym] at hq
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hq
        have hneg : M 0 0 * t ^ 2 + 2 * M 0 1 * t * 1 + M 1 1 * 1 ^ 2 = -1 := by
          rw [← h0]; dsimp [t]; field_simp [hne]; ring
        linarith
      rw [← h0, h01]; norm_num
    · have hq := hM.dotProduct_mulVec_nonneg ![-M 0 1, M 0 0]
      rw [star_trivial, dotProduct_mulVec_finTwo hsym] at hq
      have hmul : M 0 0 * (M 0 0 * M 1 1 - M 0 1 ^ 2) =
          M 0 0 * (-M 0 1) ^ 2 + 2 * M 0 1 * (-M 0 1) * M 0 0 + M 1 1 * M 0 0 ^ 2 := by ring
      have hnn : 0 ≤ M 0 0 * (M 0 0 * M 1 1 - M 0 1 ^ 2) := by simpa [hmul] using hq
      exact nonneg_of_mul_nonneg_right hnn h0
  · rintro ⟨hsym, h00, h11, hdet⟩
    refine PosSemidef.of_dotProduct_mulVec_nonneg ((isHermitian_finTwo_iff M).mpr hsym) fun x ↦ ?_
    rw [star_trivial, dotProduct_mulVec_finTwo hsym]
    rcases eq_or_lt_of_le h00 with h0 | h0
    · have h01_sq : M 0 1 ^ 2 = 0 := by
        have : 0 ≤ -M 0 1 ^ 2 := by simpa [← h0] using hdet
        nlinarith [sq_nonneg (M 0 1)]
      have h01 : M 0 1 = 0 := sq_eq_zero_iff.mp h01_sq
      rw [← h0, h01]
      nlinarith [sq_nonneg (x 1), h11]
    · have hid : M 0 0 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) =
          (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 1 ^ 2 := by ring
      have hprod : 0 ≤ M 0 0 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) := by
        rw [hid]
        exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
      exact nonneg_of_mul_nonneg_right hprod h0

/-- When `M 0 0 > 0` and `det M ≥ 0`, `M 1 1 ≥ 0` follows automatically and `M.PosSemidef`. -/
theorem sylvester_finTwo_posSemidef_of_pos_topLeft {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : M 0 1 = M 1 0) (h00 : 0 < M 0 0) (hdet : 0 ≤ M 0 0 * M 1 1 - M 0 1 ^ 2) :
    M.PosSemidef := by
  have h11 : 0 ≤ M 1 1 := nonneg_of_mul_nonneg_right (by linarith [sq_nonneg (M 0 1)]) h00
  exact (sylvester_finTwo_posSemidef_iff M).mpr ⟨hsym, h00.le, h11, hdet⟩

/-- When `M 1 1 > 0` and `det M ≥ 0`, `M 0 0 ≥ 0` follows automatically and `M.PosSemidef`. -/
theorem sylvester_finTwo_posSemidef_of_pos_botRight {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : M 0 1 = M 1 0) (h11 : 0 < M 1 1) (hdet : 0 ≤ M 0 0 * M 1 1 - M 0 1 ^ 2) :
    M.PosSemidef := by
  have h00 : 0 ≤ M 0 0 := nonneg_of_mul_nonneg_left (by linarith [sq_nonneg (M 0 1)]) h11
  exact (sylvester_finTwo_posSemidef_iff M).mpr ⟨hsym, h00, h11.le, hdet⟩

/-- Sharpness witness for `sylvester_finTwo_posSemidef_iff`: when `M 0 0 = 0`, checking only
`0 ≤ M 0 0` and `0 ≤ M 0 0 * M 1 1 - M 0 1 ^ 2` does not prevent `M 1 1 < 0`, so `M = diag(0, -1)`
satisfies both inequalities yet fails `PosSemidef`. -/
theorem not_posSemidef_zero_top_left_finTwo :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![0, -1]]
    M 0 1 = M 1 0 ∧ 0 ≤ M 0 0 ∧ 0 ≤ M 0 0 * M 1 1 - M 0 1 ^ 2 ∧ ¬ M.PosSemidef := by
  intro M
  refine ⟨by norm_num [M], by norm_num [M], by norm_num [M], fun hpsd ↦ ?_⟩
  have h11 : 0 ≤ M 1 1 := by simpa using hpsd.diag_nonneg (i := (1 : Fin 2))
  norm_num [M] at h11

end SylvesterFinTwo

end Matrix
