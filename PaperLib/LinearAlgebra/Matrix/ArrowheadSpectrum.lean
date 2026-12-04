/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.Arrowhead

/-!
# Spectral Theory and Sylvester Minors of Arrowhead Matrices

This module develops, under standard Lean axioms, the spectral decomposition, $2 \times 2$
orthonormal factorization, and leading principal minor (Sylvester/Schur) criteria for
$(n + 1) \times (n + 1)$ symmetric arrowhead matrices.

## Main definitions

- `Matrix.arrowheadLeadingMinor`: leading `(m + 1) × (m + 1)` principal submatrix of
  `arrowheadMatrix d v`.

## Main results

- `Matrix.posDef_smul_one_sub_hollowArrowhead_iff`: `γ • 1 - hollowArrowhead v` is positive
  definite over `ℝ` iff `Real.sqrt (∑ k, v k ^ 2) < γ`.
- `Matrix.hollowArrowhead_mulVec_eigenvector`, `Matrix.exists_eigenvector_hollowArrowhead`,
  `Matrix.eigenvalue_hollowArrowhead_mem`, `Matrix.hollowArrowhead_thin_spectral`: explicit
  eigenvalues, eigenvectors, and thin `2 × 2` orthonormal spectral factorization of
  `hollowArrowhead v`.
- `Matrix.dotProduct_arrowheadMatrix_mulVec_schur`, `Matrix.posDef_arrowheadMatrix_iff_schur`:
  Schur-complement quadratic form identity and positive definiteness criterion.
- `Matrix.det_arrowheadMatrix_succ`, `Matrix.det_arrowheadMatrix`,
  `Matrix.arrowheadLeadingMinor_eq`, `Matrix.det_arrowheadLeadingMinor_succ`: recursive and
  closed-form determinant and leading-minor formulas for bordered arrowhead matrices.
- `Matrix.posDef_arrowheadMatrix_iff_leadingMinors_pos`,
  `Matrix.posDef_arrowheadMatrix_iff_sylvester`, `Matrix.exists_posDef_nonneg_arrowheadMatrix`:
  Sylvester's leading principal minor criterion and existence of doubly nonnegative positive
  definite completions.

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 9780521548236, doi:10.1017/cbo9781139020411.
- D. P. O'Leary and G. W. Stewart, *Computing the eigenvalues and eigenvectors of symmetric
  arrowhead matrices*, Journal of Computational Physics (1990), doi:10.1016/0021-9991(90)90177-3.
- N. Jakovčević Stor, I. Slapničar, and J. L. Barlow, *Accurate eigenvalue decomposition of real
  symmetric arrowhead matrices and applications*, Linear Algebra and its Applications (2013),
  doi:10.1016/j.laa.2013.10.007.
-/

public section

noncomputable section

open Finset Matrix

namespace Matrix

/-! ### Spectral Characterization and $2 \times 2$ Orthonormal Factorization -/

section ArrowheadSpectrum

/-- `γ • 1 - hollowArrowhead v` is positive definite over `ℝ` if and only if
`Real.sqrt (∑ k, v k ^ 2) < γ`. -/
theorem posDef_smul_one_sub_hollowArrowhead_iff {n : ℕ} (γ : ℝ) (v : Fin n → ℝ) :
    (γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) - hollowArrowhead v).PosDef ↔
      Real.sqrt (∑ k : Fin n, v k ^ 2) < γ := by
  set s : ℝ := Real.sqrt (∑ k : Fin n, v k ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hsum_sq : ∑ k : Fin n, v k ^ 2 = s ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg (v k))).symm
  have hsym : (γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) -
      hollowArrowhead v).IsHermitian := by
    simp [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  rw [posDef_iff_dotProduct_mulVec]
  have hquad : ∀ x : Fin (n + 1) → ℝ,
      x ⬝ᵥ ((γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) - hollowArrowhead v) *ᵥ x) =
        γ * (x 0 ^ 2 + ∑ k : Fin n, x k.succ ^ 2) - 2 * x 0 * ∑ k : Fin n, v k * x k.succ := by
    intro x
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_hollowArrowhead_mulVec]
    simp only [dotProduct, Fin.sum_univ_succ, sq]
  refine ⟨fun ⟨_, hpos⟩ ↦ ?_, fun hlt ↦ ⟨hsym, fun x hx ↦ ?_⟩⟩
  · by_contra hle
    rw [not_lt] at hle
    by_cases hs0 : s = 0
    · let x : Fin (n + 1) → ℝ := basisZero ℝ n
      have hx_ne : x ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
      have hlt := hpos hx_ne
      simp only [star_trivial] at hlt
      have hval : x ⬝ᵥ ((γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) -
          hollowArrowhead v) *ᵥ x) = γ := by
        rw [hquad]
        simp [x]
      rw [hval] at hlt
      linarith
    · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
      let x : Fin (n + 1) → ℝ := Fin.cases s v
      have hx_ne : x ≠ 0 := fun h0 ↦ hs_pos.ne' (congrFun h0 0)
      have hlt := hpos hx_ne
      simp only [star_trivial] at hlt
      rw [hquad] at hlt
      have hval : γ * (x 0 ^ 2 + ∑ k : Fin n, x k.succ ^ 2) -
          2 * x 0 * ∑ k : Fin n, v k * x k.succ = 2 * s ^ 2 * (γ - s) := by
        simp only [x, Fin.cases_zero, Fin.cases_succ, ← sq, hsum_sq]
        ring
      have hnonpos : 2 * s ^ 2 * (γ - s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (sq_nonneg s)) (sub_nonpos.mpr hle)
      linarith
  · simp only [star_trivial]
    rw [hquad]
    have hcs : (∑ k : Fin n, v k * x k.succ) ^ 2 ≤
        (∑ k : Fin n, v k ^ 2) * (∑ k : Fin n, x k.succ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun k ↦ x k.succ)
    rw [hsum_sq] at hcs
    set r : ℝ := Real.sqrt (∑ k : Fin n, x k.succ ^ 2)
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = ∑ k : Fin n, x k.succ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg (x k.succ))
    have hcs' : (∑ k : Fin n, v k * x k.succ) ^ 2 ≤ (s * r) ^ 2 := by
      rw [mul_pow, hr_sq]
      exact hcs
    have hlin : |∑ k : Fin n, v k * x k.succ| ≤ s * r :=
      abs_le.mpr (abs_le_of_sq_le_sq' hcs' (mul_nonneg hs_nn hr_nn))
    have hprod_le : x 0 * ∑ k : Fin n, v k * x k.succ ≤ |x 0| * (s * r) := by
      calc x 0 * ∑ k : Fin n, v k * x k.succ
        _ ≤ |x 0 * ∑ k : Fin n, v k * x k.succ| := le_abs_self _
        _ = |x 0| * |∑ k : Fin n, v k * x k.succ| := abs_mul _ _
        _ ≤ |x 0| * (s * r) := mul_le_mul_of_nonneg_left hlin (abs_nonneg _)
    have hquad_ge : γ * (x 0 ^ 2 + r ^ 2) - 2 * (|x 0| * (s * r)) ≤
        γ * (x 0 ^ 2 + ∑ k : Fin n, x k.succ ^ 2) - 2 * x 0 * ∑ k : Fin n, v k * x k.succ := by
      rw [hr_sq]
      linarith
    have hdecomp : γ * (x 0 ^ 2 + r ^ 2) - 2 * (|x 0| * (s * r)) =
        (γ - s) * (x 0 ^ 2 + r ^ 2) + s * (|x 0| - r) ^ 2 := by
      calc γ * (x 0 ^ 2 + r ^ 2) - 2 * (|x 0| * (s * r))
        _ = (γ - s) * (x 0 ^ 2 + r ^ 2) + s * (|x 0| - r) ^ 2 + s * (x 0 ^ 2 - |x 0| ^ 2) := by
          ring
        _ = (γ - s) * (x 0 ^ 2 + r ^ 2) + s * (|x 0| - r) ^ 2 := by
          rw [sq_abs, sub_self, mul_zero, add_zero]
    have hnorm_pos : 0 < x 0 ^ 2 + r ^ 2 := by
      by_contra hle
      rw [not_lt] at hle
      have hx0_0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg r]
      have hr_0 : r = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg r]
      have hsum_0 : ∑ k : Fin n, x k.succ ^ 2 = 0 := by rw [← hr_sq, hr_0, sq, zero_mul]
      have hxk_0 : ∀ k : Fin n, x k.succ = 0 := fun k ↦ by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ Finset.univ) ↦
          sq_nonneg (x j.succ)).mp hsum_0 k (Finset.mem_univ k)
        exact sq_eq_zero_iff.mp this
      exact hx (funext (Fin.cases hx0_0 hxk_0))
    have h1 : 0 < (γ - s) * (x 0 ^ 2 + r ^ 2) := mul_pos (sub_pos.mpr hlt) hnorm_pos
    have h2 : 0 ≤ s * (|x 0| - r) ^ 2 := mul_nonneg hs_nn (sq_nonneg _)
    linarith

/-- Explicit eigenvector identity: for `s = ±Real.sqrt (∑ k, v k ^ 2)`, the vector
`(Fin.cases s v : Fin (n + 1) → ℝ)` satisfies
`hollowArrowhead v *ᵥ Fin.cases s v = s • Fin.cases s v`. -/
theorem hollowArrowhead_mulVec_eigenvector {n : ℕ} (v : Fin n → ℝ) (s : ℝ)
    (hs : s ^ 2 = ∑ k : Fin n, v k ^ 2) :
    hollowArrowhead v *ᵥ (Fin.cases s v : Fin (n + 1) → ℝ) =
      s • (Fin.cases s v : Fin (n + 1) → ℝ) := by
  ext i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp [mulVec, dotProduct, Fin.sum_univ_succ, ← sq, hs]
  · simp [mulVec, dotProduct, Fin.sum_univ_succ, smul_eq_mul, mul_comm]

private lemma sum_sq_pos_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < ∑ k : Fin n, v k ^ 2 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (v j)) ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk⟩

/-- If `v ≠ 0`, both `+Real.sqrt (∑ k, v k ^ 2)` and `-Real.sqrt (∑ k, v k ^ 2)` are eigenvalues of
`hollowArrowhead v` with nonzero eigenvectors `Fin.cases s v` and `Fin.cases (-s) v`. -/
theorem exists_eigenvector_hollowArrowhead {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    let s : ℝ := Real.sqrt (∑ k : Fin n, v k ^ 2)
    0 < s ∧
      (hollowArrowhead v *ᵥ (Fin.cases s v : Fin (n + 1) → ℝ) =
        s • (Fin.cases s v : Fin (n + 1) → ℝ) ∧
        (Fin.cases s v : Fin (n + 1) → ℝ) ≠ 0) ∧
      (hollowArrowhead v *ᵥ (Fin.cases (-s) v : Fin (n + 1) → ℝ) =
        (-s) • (Fin.cases (-s) v : Fin (n + 1) → ℝ) ∧
        (Fin.cases (-s) v : Fin (n + 1) → ℝ) ≠ 0) := by
  intro s
  have hsum_pos : 0 < ∑ k : Fin n, v k ^ 2 := sum_sq_pos_of_ne_zero hv
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hsum_pos
  have hs_sq : s ^ 2 = ∑ k : Fin n, v k ^ 2 := Real.sq_sqrt hsum_pos.le
  refine ⟨hs_pos, ?_, ?_⟩
  · refine ⟨hollowArrowhead_mulVec_eigenvector v s hs_sq, fun h0 ↦ ?_⟩
    exact hs_pos.ne' (congrArg (fun u : Fin (n + 1) → ℝ ↦ u 0) h0)
  · have hns_sq : (-s) ^ 2 = ∑ k : Fin n, v k ^ 2 := by simpa using hs_sq
    refine ⟨hollowArrowhead_mulVec_eigenvector v (-s) hns_sq, fun h0 ↦ ?_⟩
    exact neg_ne_zero.mpr hs_pos.ne' (congrArg (fun u : Fin (n + 1) → ℝ ↦ u 0) h0)

/-- Every real eigenvalue `μ` of `hollowArrowhead v` satisfies
`μ = 0 ∨ μ = Real.sqrt (∑ k, v k ^ 2) ∨ μ = -Real.sqrt (∑ k, v k ^ 2)`. -/
theorem eigenvalue_hollowArrowhead_mem {n : ℕ} (v : Fin n → ℝ) (μ : ℝ)
    (x : Fin (n + 1) → ℝ) (hx : x ≠ 0) (heig : hollowArrowhead v *ᵥ x = μ • x) :
    μ = 0 ∨ μ = Real.sqrt (∑ k : Fin n, v k ^ 2) ∨ μ = -Real.sqrt (∑ k : Fin n, v k ^ 2) := by
  by_cases hμ : μ = 0
  · exact Or.inl hμ
  · right
    have h0 : ∑ k : Fin n, v k * x k.succ = μ * x 0 := by
      have := congrFun heig 0
      simpa [mulVec, dotProduct, Fin.sum_univ_succ, smul_eq_mul] using this
    have hk : ∀ k : Fin n, v k * x 0 = μ * x k.succ := fun k ↦ by
      have := congrFun heig k.succ
      simpa [mulVec, dotProduct, Fin.sum_univ_succ, smul_eq_mul] using this
    have hx0_ne : x 0 ≠ 0 := fun hx0 ↦ hx <| by
      refine funext (Fin.cases hx0 fun k ↦ ?_)
      have hmul : μ * x k.succ = 0 := by simpa [hx0] using (hk k).symm
      exact (mul_eq_zero.mp hmul).resolve_left hμ
    have hsq : μ ^ 2 * x 0 = (∑ k : Fin n, v k ^ 2) * x 0 := by
      calc μ ^ 2 * x 0
        _ = μ * (μ * x 0) := by ring
        _ = μ * ∑ k : Fin n, v k * x k.succ := by rw [h0]
        _ = ∑ k : Fin n, v k * (μ * x k.succ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
        _ = ∑ k : Fin n, v k * (v k * x 0) := by simp_rw [hk]
        _ = (∑ k : Fin n, v k ^ 2) * x 0 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    have hμ_sq : μ ^ 2 = ∑ k : Fin n, v k ^ 2 := mul_right_cancel₀ hx0_ne hsq
    have habs : |μ| = Real.sqrt (∑ k : Fin n, v k ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs, hμ_sq]
    exact (abs_eq (Real.sqrt_nonneg _)).mp habs

private def thinSpectralFactor {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin 2) ℝ :=
  let s : ℝ := Real.sqrt (∑ k : Fin n, v k ^ 2)
  let c : ℝ := (Real.sqrt 2)⁻¹
  Matrix.of (Fin.cases (fun _ ↦ c)
    (fun k j ↦ if j = 0 then c * (v k / s) else -(c * (v k / s))))

@[simp]
private lemma thinSpectralFactor_zero {n : ℕ} (v : Fin n → ℝ) (j : Fin 2) :
    thinSpectralFactor v 0 j = (Real.sqrt 2)⁻¹ := rfl

@[simp]
private lemma thinSpectralFactor_succ_zero {n : ℕ} (v : Fin n → ℝ) (k : Fin n) :
    thinSpectralFactor v k.succ 0 = (Real.sqrt 2)⁻¹ * (v k / Real.sqrt (∑ m : Fin n, v m ^ 2)) :=
  rfl

@[simp]
private lemma thinSpectralFactor_succ_one {n : ℕ} (v : Fin n → ℝ) (k : Fin n) :
    thinSpectralFactor v k.succ 1 =
      -((Real.sqrt 2)⁻¹ * (v k / Real.sqrt (∑ m : Fin n, v m ^ 2))) :=
  rfl

private lemma thinSpectralFactor_transpose_mul {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    (thinSpectralFactor v)ᵀ * thinSpectralFactor v = 1 := by
  set s : ℝ := Real.sqrt (∑ k : Fin n, v k ^ 2)
  set c : ℝ := (Real.sqrt 2)⁻¹
  have hsum_pos : 0 < ∑ k : Fin n, v k ^ 2 := sum_sq_pos_of_ne_zero hv
  have hs_sq : s ^ 2 = ∑ k : Fin n, v k ^ 2 := Real.sq_sqrt hsum_pos.le
  have hc_sq : c ^ 2 = 1 / 2 := by
    simp only [c, inv_pow, Real.sq_sqrt zero_le_two, one_div]
  have hunit_sum : ∑ k : Fin n, (v k / s) ^ 2 = 1 := by
    rw [show (∑ k : Fin n, (v k / s) ^ 2) = (∑ k : Fin n, v k ^ 2) / s ^ 2 by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ div_pow (v k) s 2,
      hs_sq, div_self hsum_pos.ne']
  have hpos_sum : ∑ k : Fin n, c * (v k / s) * (c * (v k / s)) = c ^ 2 := by
    rw [show (∑ k : Fin n, c * (v k / s) * (c * (v k / s))) = c ^ 2 * ∑ k : Fin n, (v k / s) ^ 2
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hunit_sum, mul_one]
  have hneg_sum : ∑ k : Fin n, c * (v k / s) * -(c * (v k / s)) = -c ^ 2 := by
    simp_rw [mul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg hpos_sum
  have hneg_sum' : ∑ k : Fin n, -(c * (v k / s)) * (c * (v k / s)) = -c ^ 2 := by
    simp_rw [neg_mul, Finset.sum_neg_distrib]
    exact congrArg Neg.neg hpos_sum
  have hneg_neg_sum : ∑ k : Fin n, -(c * (v k / s)) * -(c * (v k / s)) = c ^ 2 := by
    simp_rw [neg_mul_neg]
    exact hpos_sum
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_succ, thinSpectralFactor_zero,
      one_apply_eq]
  · change c * c + ∑ k : Fin n, c * (v k / s) * (c * (v k / s)) = 1
    rw [hpos_sum, ← sq, hc_sq]; norm_num
  · rw [one_apply_ne (by decide)]
    change c * c + ∑ k : Fin n, c * (v k / s) * -(c * (v k / s)) = 0
    rw [hneg_sum, ← sq]; ring
  · rw [one_apply_ne (by decide)]
    change c * c + ∑ k : Fin n, -(c * (v k / s)) * (c * (v k / s)) = 0
    rw [hneg_sum', ← sq]; ring
  · change c * c + ∑ k : Fin n, -(c * (v k / s)) * -(c * (v k / s)) = 1
    rw [hneg_neg_sum, ← sq, hc_sq]; norm_num

/-- Explicit thin orthonormal spectral factorization
`hollowArrowhead v = Q * diagonal ![s, -s] * Qᵀ` with `Qᵀ * Q = 1` whenever `v ≠ 0` and
`s = Real.sqrt (∑ k, v k ^ 2)`. -/
theorem hollowArrowhead_thin_spectral {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    let s : ℝ := Real.sqrt (∑ k : Fin n, v k ^ 2)
    let Q : Matrix (Fin (n + 1)) (Fin 2) ℝ :=
      Matrix.of (Fin.cases (fun _ ↦ (Real.sqrt 2)⁻¹)
        (fun k j ↦ if j = 0 then (Real.sqrt 2)⁻¹ * (v k / s)
          else -((Real.sqrt 2)⁻¹ * (v k / s))))
    Qᵀ * Q = 1 ∧ hollowArrowhead v = Q * diagonal ![s, -s] * Qᵀ := by
  intro s Q
  change (thinSpectralFactor v)ᵀ * thinSpectralFactor v = 1 ∧
    hollowArrowhead v = thinSpectralFactor v * diagonal ![s, -s] * (thinSpectralFactor v)ᵀ
  refine ⟨thinSpectralFactor_transpose_mul hv, ?_⟩
  set c : ℝ := (Real.sqrt 2)⁻¹
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sum_sq_pos_of_ne_zero hv)
  have hc_sq : c ^ 2 = 1 / 2 := by
    simp only [c, inv_pow, Real.sq_sqrt zero_le_two, one_div]
  have hD00 : diagonal ![s, -s] 0 0 = s := rfl
  have hD01 : diagonal ![s, -s] 0 1 = 0 := rfl
  have hD10 : diagonal ![s, -s] 1 0 = 0 := rfl
  have hD11 : diagonal ![s, -s] 1 1 = -s := rfl
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j <;>
    simp only [hollowArrowhead_zero_zero, hollowArrowhead_zero_succ,
      hollowArrowhead_succ_zero, hollowArrowhead_succ_succ,
      Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, thinSpectralFactor_zero,
      thinSpectralFactor_succ_zero, thinSpectralFactor_succ_one, hD00, hD01, hD10, hD11]
  · ring
  · have hcancel : (c * s + 0) * (c * (v l / s)) + (0 + c * -s) * -(c * (v l / s)) =
        2 * c ^ 2 * v l := by
      have : s ≠ 0 := hs_pos.ne'
      field_simp; ring
    have hrhs : ((c * s + c * 0) * (c * (v l / s)) +
        (c * 0 + c * -s) * -(c * (v l / s))) = 2 * c ^ 2 * v l := by
      simpa using hcancel
    change v l = (c * s + c * 0) * (c * (v l / s)) + (c * 0 + c * -s) * -(c * (v l / s))
    rw [hrhs, hc_sq]; ring
  · have hcancel : (c * (v k / s) * s + 0) * c + (0 + -(c * (v k / s)) * -s) * c =
        2 * c ^ 2 * v k := by
      have : s ≠ 0 := hs_pos.ne'
      field_simp; ring
    have hrhs : ((c * (v k / s) * s + -(c * (v k / s)) * 0) * c +
        (c * (v k / s) * 0 + -(c * (v k / s)) * -s) * c) = 2 * c ^ 2 * v k := by
      simpa using hcancel
    change v k = (c * (v k / s) * s + -(c * (v k / s)) * 0) * c +
      (c * (v k / s) * 0 + -(c * (v k / s)) * -s) * c
    rw [hrhs, hc_sq]; ring
  · ring

end ArrowheadSpectrum

/-! ### Leading Principal Minors and Positive Definiteness of Bordered Arrowhead Matrices -/

section ArrowheadSylvester

/-- Schur-complement quadratic form identity for `arrowheadMatrix d v`:
for any `d : Fin (n + 1) → ℝ` with `∀ k, d k.succ ≠ 0` and any `x : Fin (n + 1) → ℝ`,
`x ⬝ᵥ (arrowheadMatrix d v *ᵥ x) = (d 0 - ∑ k, v k ^ 2 / d k.succ) * x 0 ^ 2 +
  ∑ k, d k.succ * (x k.succ + (v k / d k.succ) * x 0) ^ 2`. -/
theorem dotProduct_arrowheadMatrix_mulVec_schur {n : ℕ}
    (d : Fin (n + 1) → ℝ) (hd_succ : ∀ k : Fin n, d k.succ ≠ 0) (v : Fin n → ℝ)
    (x : Fin (n + 1) → ℝ) :
    x ⬝ᵥ (arrowheadMatrix d v *ᵥ x) =
      (d 0 - ∑ k : Fin n, v k ^ 2 / d k.succ) * x 0 ^ 2 +
        ∑ k : Fin n, d k.succ * (x k.succ + (v k / d k.succ) * x 0) ^ 2 := by
  rw [arrowheadMatrix_eq_diagonal_add_hollowArrowhead, add_mulVec, dotProduct_add,
    dotProduct_hollowArrowhead_mulVec]
  have hdiag : x ⬝ᵥ (diagonal d *ᵥ x) = d 0 * x 0 ^ 2 + ∑ k : Fin n, d k.succ * x k.succ ^ 2 := by
    simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_succ]
    have h0 : x 0 * (d 0 * x 0) = d 0 * x 0 ^ 2 := by ring
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hdiag]
  have hterm : ∀ k : Fin n,
      d k.succ * (x k.succ + (v k / d k.succ) * x 0) ^ 2 =
        d k.succ * x k.succ ^ 2 + 2 * x 0 * (v k * x k.succ) +
          (v k ^ 2 / d k.succ) * x 0 ^ 2 := fun k ↦ by
    have hk := hd_succ k
    field_simp
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- A real bordered arrowhead matrix `arrowheadMatrix d v` is positive definite if and only if
every trailing diagonal entry `d k.succ > 0` and the Schur complement satisfies
`∑ k, v k ^ 2 / d k.succ < d 0`. -/
theorem posDef_arrowheadMatrix_iff_schur {n : ℕ} (d : Fin (n + 1) → ℝ) (v : Fin n → ℝ) :
    (arrowheadMatrix d v).PosDef ↔
      (∀ k : Fin n, 0 < d k.succ) ∧ ∑ k : Fin n, v k ^ 2 / d k.succ < d 0 := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ ↦ ?_, fun ⟨hd_pos, hschur⟩ ↦ ⟨isHermitian_arrowheadMatrix d v, ?_⟩⟩
  · have hd_pos : ∀ k : Fin n, 0 < d k.succ := fun k ↦ by
      let e : Fin (n + 1) → ℝ := Pi.single (k.succ : Fin (n + 1)) (1 : ℝ)
      have hk_ne : e ≠ 0 := fun h0 ↦
        (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [e] using congrFun h0 (k.succ : Fin (n + 1)))
      have hk := hpos hk_ne
      have heval : e ⬝ᵥ (arrowheadMatrix d v *ᵥ e) = d k.succ := by
        simp [e, mulVec_single]
      simp only [star_trivial] at hk
      linarith
    refine ⟨hd_pos, ?_⟩
    let x : Fin (n + 1) → ℝ := Fin.cases 1 (fun k ↦ -(v k / d k.succ))
    have hx_ne : x ≠ 0 := fun h0 ↦ one_ne_zero (congrArg (fun u : Fin (n + 1) → ℝ ↦ u 0) h0)
    have hquad := dotProduct_arrowheadMatrix_mulVec_schur d (fun k ↦ (hd_pos k).ne') v x
    have hzero : ∀ k : Fin n, x k.succ + (v k / d k.succ) * x 0 = 0 := fun k ↦ by
      simp [x]
    have hx0 : x 0 = 1 := rfl
    simp_rw [hzero, hx0] at hquad
    have hsum0 : (∑ x_1 : Fin n, d x_1.succ * (0 : ℝ) ^ 2) = 0 := by simp
    rw [hsum0] at hquad
    have hx_pos := hpos hx_ne
    simp only [star_trivial] at hx_pos
    linarith
  · intro x hx
    simp only [star_trivial]
    rw [dotProduct_arrowheadMatrix_mulVec_schur d (fun k ↦ (hd_pos k).ne') v x]
    have h1 : 0 ≤ (d 0 - ∑ k : Fin n, v k ^ 2 / d k.succ) * x 0 ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hschur.le) (sq_nonneg _)
    have h2 : 0 ≤ ∑ k : Fin n, d k.succ * (x k.succ + (v k / d k.succ) * x 0) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hd_pos k).le (sq_nonneg _)
    by_cases hx0 : x 0 = 0
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · exact False.elim (hi hx0)
      · have hterm_pos : 0 < d k.succ * (x k.succ + (v k / d k.succ) * x 0) ^ 2 := by
          rw [hx0, mul_zero, add_zero]
          exact mul_pos (hd_pos k) (sq_pos_of_ne_zero hi)
        have hsum_pos : 0 < ∑ j : Fin n, d j.succ * (x j.succ + (v j / d j.succ) * x 0) ^ 2 :=
          Finset.sum_pos' (fun j _ ↦ mul_nonneg (hd_pos j).le (sq_nonneg _))
            ⟨k, Finset.mem_univ k, hterm_pos⟩
        linarith
    · have h1_pos : 0 < (d 0 - ∑ k : Fin n, v k ^ 2 / d k.succ) * x 0 ^ 2 :=
        mul_pos (sub_pos.mpr hschur) (sq_pos_of_ne_zero hx0)
      linarith

/-- Exact recursive determinant formula for `(k + 2) × (k + 2)` bordered arrowhead matrices:
`(arrowheadMatrix d v).det =
  d (Fin.last (k + 1)) * (arrowheadMatrix (d ∘ Fin.castSucc) (v ∘ Fin.castSucc)).det -
    v (Fin.last k) ^ 2 * ∏ j : Fin k, d j.succ.castSucc`. -/
theorem det_arrowheadMatrix_succ {R : Type*} [CommRing R] {k : ℕ}
    (d : Fin (k + 2) → R) (v : Fin (k + 1) → R) :
    (arrowheadMatrix d v).det =
      d (Fin.last (k + 1)) *
        (arrowheadMatrix (fun i : Fin (k + 1) ↦ d i.castSucc)
          (fun j : Fin k ↦ v j.castSucc)).det -
        v (Fin.last k) ^ 2 * ∏ j : Fin k, d j.succ.castSucc := by
  rw [Matrix.det_succ_row (arrowheadMatrix d v) (Fin.last (k + 1))]
  rw [Fin.sum_univ_succ]
  set B : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    (arrowheadMatrix d v).submatrix (Fin.last (k + 1)).succAbove (0 : Fin (k + 2)).succAbove
  have hB_det : B.det = (-1 : R) ^ k * v (Fin.last k) * ∏ j : Fin k, d j.succ.castSucc := by
    rw [← Matrix.det_transpose B, Matrix.det_succ_row Bᵀ (Fin.last k), Fin.sum_univ_succ]
    have hcol_tail : ∀ r : Fin k, Bᵀ (Fin.last k) r.succ = 0 := fun r ↦ by
      simp only [B, transpose_apply, submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last,
        Fin.castSucc_succ]
      rw [arrowheadMatrix_succ_succ, ite_eq_right_iff]
      intro h
      exact absurd h (Fin.castSucc_ne_last r)
    have hdiag_minor :
        Bᵀ.submatrix (Fin.last k).succAbove (0 : Fin (k + 1)).succAbove =
          diagonal (fun j : Fin k ↦ d j.succ.castSucc) := by
      ext p q
      simp only [B, transpose_apply, submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last,
        Fin.castSucc_succ, arrowheadMatrix_succ_succ, diagonal_apply]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : q.castSucc ≠ p.castSucc := fun h ↦ hpq (Fin.castSucc_inj.mp h).symm
        simp [hpq, hne]
    simp only [hcol_tail, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hdiag_minor,
      det_diagonal, Fin.val_zero, Fin.val_last]
    have hB0 : Bᵀ (Fin.last k) 0 = v (Fin.last k) := by
      simp only [B, transpose_apply, submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last,
        Fin.castSucc_zero, arrowheadMatrix_zero_succ]
    rw [hB0]
  have htail_zero : ∀ j : Fin k,
      (-1 : R) ^ ((Fin.last (k + 1)).val + j.castSucc.succ.val) *
        arrowheadMatrix d v (Fin.last (k + 1)) j.castSucc.succ *
        ((arrowheadMatrix d v).submatrix (Fin.last (k + 1)).succAbove
          j.castSucc.succ.succAbove).det = 0 := fun j ↦ by
    have hent : arrowheadMatrix d v (Fin.last (k + 1)) j.castSucc.succ = 0 := by
      rw [show (Fin.last (k + 1) : Fin (k + 2)) = (Fin.last k).succ from Fin.succ_last k,
        arrowheadMatrix_succ_succ, ite_eq_right_iff]
      intro h
      exact absurd (congrArg Fin.val h) (Nat.ne_of_gt j.isLt)
    simp [hent]
  have hsum_succ :
      (∑ j : Fin (k + 1),
        (-1 : R) ^ ((Fin.last (k + 1)).val + j.succ.val) *
          arrowheadMatrix d v (Fin.last (k + 1)) j.succ *
          ((arrowheadMatrix d v).submatrix (Fin.last (k + 1)).succAbove j.succ.succAbove).det) =
      d (Fin.last (k + 1)) *
        (arrowheadMatrix (fun i : Fin (k + 1) ↦ d i.castSucc)
          (fun j : Fin k ↦ v j.castSucc)).det := by
    rw [Fin.sum_univ_castSucc]
    have hsum0 :
        (∑ j : Fin k,
          (-1 : R) ^ ((Fin.last (k + 1)).val + j.castSucc.succ.val) *
            arrowheadMatrix d v (Fin.last (k + 1)) j.castSucc.succ *
            ((arrowheadMatrix d v).submatrix (Fin.last (k + 1)).succAbove
              j.castSucc.succ.succAbove).det) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ htail_zero j
    rw [hsum0, zero_add, Fin.succ_last]
    have hsign : (-1 : R) ^ ((Fin.last (k + 1)).val + (Fin.last (k + 1)).val) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    have hsub :
        (arrowheadMatrix d v).submatrix (Fin.last (k + 1)).succAbove (Fin.last (k + 1)).succAbove =
          arrowheadMatrix (fun i : Fin (k + 1) ↦ d i.castSucc) (fun j : Fin k ↦ v j.castSucc) := by
      ext i j
      refine Fin.cases ?_ (fun p ↦ ?_) i <;> refine Fin.cases ?_ (fun q ↦ ?_) j <;>
        simp [Fin.succAbove_last, Fin.castSucc_succ]
    have hdiag_last : arrowheadMatrix d v (Fin.last (k + 1)) (Fin.last (k + 1)) =
        d (Fin.last (k + 1)) := by
      rw [← Fin.succ_last k, arrowheadMatrix_succ_succ, ite_eq_left_iff]
      intro h; exact absurd rfl h
    rw [hsign, one_mul, hsub, hdiag_last]
  have hfirst_ent : arrowheadMatrix d v (Fin.last (k + 1)) 0 = v (Fin.last k) := by
    rw [show (Fin.last (k + 1) : Fin (k + 2)) = (Fin.last k).succ from Fin.succ_last k,
      arrowheadMatrix_succ_zero]
  rw [hsum_succ, hfirst_ent, hB_det]
  simp only [Fin.val_last, Fin.val_zero, add_zero]
  have hneg : (-1 : R) ^ (k + 1) * v (Fin.last k) * ((-1 : R) ^ k * v (Fin.last k) *
      ∏ j : Fin k, d j.succ.castSucc) =
      -(v (Fin.last k) ^ 2 * ∏ j : Fin k, d j.succ.castSucc) := by
    calc (-1 : R) ^ (k + 1) * v (Fin.last k) * ((-1 : R) ^ k * v (Fin.last k) *
          ∏ j : Fin k, d j.succ.castSucc)
      _ = ((-1 : R) ^ k * (-1 : R) ^ k) * (-1) * v (Fin.last k) ^ 2 *
          ∏ j : Fin k, d j.succ.castSucc := by
        rw [pow_succ]; ring
      _ = 1 * (-1) * v (Fin.last k) ^ 2 * ∏ j : Fin k, d j.succ.castSucc := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      _ = -(v (Fin.last k) ^ 2 * ∏ j : Fin k, d j.succ.castSucc) := by ring
  rw [hneg]
  ring

/-- Closed-form determinant formula for any bordered arrowhead matrix over a commutative ring:
`(arrowheadMatrix d v).det =
  d 0 * ∏ k, d k.succ - ∑ k, v k ^ 2 * ∏ j ∈ Finset.univ.erase k, d j.succ`. -/
theorem det_arrowheadMatrix {R : Type*} [CommRing R] {n : ℕ}
    (d : Fin (n + 1) → R) (v : Fin n → R) :
    (arrowheadMatrix d v).det =
      d 0 * (∏ k : Fin n, d k.succ) -
        ∑ k : Fin n, v k ^ 2 * ∏ j ∈ Finset.univ.erase k, d j.succ := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    rw [det_arrowheadMatrix_succ]
    rw [ih (fun i : Fin (k + 1) ↦ d i.castSucc) (fun j : Fin k ↦ v j.castSucc)]
    have hprod : d (Fin.last (k + 1)) * ∏ j : Fin k, d j.succ.castSucc =
        ∏ j : Fin (k + 1), d j.succ := by
      simp_rw [Fin.castSucc_succ]
      rw [Fin.prod_univ_castSucc, Fin.succ_last, mul_comm]
    have hsum_cast :
        d (Fin.last (k + 1)) *
          (∑ j : Fin k, v j.castSucc ^ 2 *
            ∏ i ∈ Finset.univ.erase j, d i.succ.castSucc) +
          v (Fin.last k) ^ 2 * ∏ j : Fin k, d j.succ.castSucc =
        ∑ j : Fin (k + 1), v j ^ 2 * ∏ i ∈ Finset.univ.erase j, d i.succ := by
      rw [Fin.sum_univ_castSucc, Finset.mul_sum (a := d (Fin.last (k + 1)))]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hlast_mem : Fin.last k ∈ (Finset.univ : Finset (Fin (k + 1))).erase j.castSucc :=
          Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last j).symm, Finset.mem_univ _⟩
        have herase :
            ∏ i ∈ (Finset.univ : Finset (Fin (k + 1))).erase j.castSucc, d i.succ =
              d (Fin.last (k + 1)) *
                ∏ i ∈ (Finset.univ : Finset (Fin k)).erase j, d i.succ.castSucc := by
          rw [← Finset.mul_prod_erase ((Finset.univ : Finset (Fin (k + 1))).erase j.castSucc)
            (fun i : Fin (k + 1) ↦ d i.succ) hlast_mem, Fin.succ_last]
          congr 1
          have herase_last :
              ((Finset.univ : Finset (Fin (k + 1))).erase j.castSucc).erase (Fin.last k) =
                Finset.image Fin.castSucc ((Finset.univ : Finset (Fin k)).erase j) := by
            ext i
            simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Finset.mem_image]
            constructor
            · rintro ⟨hi_last, hi_j⟩
              obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr hi_last
              exact ⟨a, fun h ↦ hi_j (congrArg Fin.castSucc h), rfl⟩
            · rintro ⟨a, ha_j, rfl⟩
              exact ⟨Fin.castSucc_ne_last a, fun h ↦ ha_j (Fin.castSucc_inj.mp h)⟩
          rw [herase_last, Finset.prod_image (fun a _ b _ ↦ Fin.castSucc_inj.mp)]
          rfl
        rw [herase]
        ring
      · have herase_last :
            (Finset.univ : Finset (Fin (k + 1))).erase (Fin.last k) =
              Finset.image Fin.castSucc Finset.univ := by
          ext i
          simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Finset.mem_image,
            true_and]
          exact ⟨fun hi ↦ Fin.exists_castSucc_eq.mpr hi,
            fun ⟨a, ha⟩ ↦ ha ▸ Fin.castSucc_ne_last a⟩
        rw [herase_last, Finset.prod_image (fun a _ b _ ↦ Fin.castSucc_inj.mp)]
        rfl
    have hd0 : (0 : Fin (k + 1)).castSucc = 0 := rfl
    rw [hd0]
    linear_combination d 0 * hprod - hsum_cast

/-- Leading principal submatrix of `arrowheadMatrix d v` of order `m + 1` (`m ≤ n`). -/
@[expose]
def arrowheadLeadingMinor {α : Type*} [Zero α] {n : ℕ}
    (d : Fin (n + 1) → α) (v : Fin n → α) (m : Fin (n + 1)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) α :=
  (arrowheadMatrix d v).submatrix (Fin.castLE (Nat.succ_le_succ (Nat.lt_succ_iff.mp m.isLt)))
    (Fin.castLE (Nat.succ_le_succ (Nat.lt_succ_iff.mp m.isLt)))

/-- The leading principal submatrix `arrowheadLeadingMinor d v m` agrees with `arrowheadMatrix`
on the restricted diagonal and border vectors. -/
theorem arrowheadLeadingMinor_eq {α : Type*} [Zero α] {n : ℕ}
    (d : Fin (n + 1) → α) (v : Fin n → α) (m : Fin (n + 1)) :
    arrowheadLeadingMinor d v m =
      arrowheadMatrix
        (fun i : Fin (m + 1) ↦ d (Fin.castLE (Nat.succ_le_succ (Nat.lt_succ_iff.mp m.isLt)) i))
        (fun k : Fin m ↦ v (Fin.castLE (Nat.lt_succ_iff.mp m.isLt) k)) := by
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j <;>
    simp [arrowheadLeadingMinor]

/-- Exact leading principal minor determinant recurrence: for any `k : Fin n`,
`Δ_{k+1} = d (k.succ) * Δ_k - (∏ j < k, d j.succ) * v k ^ 2` where
`Δ_m = (arrowheadLeadingMinor d v m).det`. -/
theorem det_arrowheadLeadingMinor_succ {R : Type*} [CommRing R] {n : ℕ}
    (d : Fin (n + 1) → R) (v : Fin n → R) (k : Fin n) :
    (arrowheadLeadingMinor d v k.succ).det =
      d k.succ * (arrowheadLeadingMinor d v k.castSucc).det -
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val), d j.succ) * v k ^ 2 := by
  rw [arrowheadLeadingMinor_eq d v k.succ, det_arrowheadMatrix_succ,
    arrowheadLeadingMinor_eq d v k.castSucc]
  have hd_last :
      d ((Fin.last (k.1 + 1)).castLE (Nat.succ_le_succ (Nat.lt_succ_iff.mp k.succ.isLt))) =
        d k.succ := by
    congr 1
  have hv_last :
      v ((Fin.last k.1).castLE (Nat.lt_succ_iff.mp k.succ.isLt)) = v k := by
    congr 1
  rw [hd_last, hv_last, mul_comm (v k ^ 2)]
  refine congrArg₂ (· - ·) rfl (congrArg₂ (· * ·) ?_ rfl)
  refine Finset.prod_bij (s := (Finset.univ : Finset (Fin k)))
    (t := Finset.univ.filter (fun j : Fin n ↦ j.val < k.val))
    (fun j _ ↦ ⟨j.1, lt_trans j.isLt k.isLt⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
    (fun j _ ↦ by congr 1)

/-- Sylvester's leading principal minor criterion for bordered arrowhead matrices:
`arrowheadMatrix d v` is positive definite over `ℝ` if and only if every leading principal minor
`(arrowheadLeadingMinor d v m).det` (`m : Fin (n + 1)`) is strictly positive. -/
theorem posDef_arrowheadMatrix_iff_leadingMinors_pos {n : ℕ}
    (d : Fin (n + 1) → ℝ) (v : Fin n → ℝ) :
    (arrowheadMatrix d v).PosDef ↔
      ∀ m : Fin (n + 1), 0 < (arrowheadLeadingMinor d v m).det := by
  constructor
  · intro hpd m
    exact (hpd.submatrix
      (Fin.castLE_injective (Nat.succ_le_succ (Nat.lt_succ_iff.mp m.isLt)))).det_pos
  · intro hmin
    have hind : ∀ (m : ℕ) (hm : m ≤ n),
        0 < (arrowheadLeadingMinor d v ⟨m, Nat.lt_succ_of_le hm⟩).det ∧
          ∀ j : Fin m, 0 < d (Fin.succ ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) := by
      intro m
      induction m with
      | zero =>
        intro hm
        exact ⟨hmin 0, fun j ↦ j.elim0⟩
      | succ m ih =>
        intro hm
        obtain ⟨hprev_det, hprev_d⟩ := ih (Nat.le_of_succ_le hm)
        set k : Fin n := ⟨m, hm⟩
        have hcur_det : 0 < (arrowheadLeadingMinor d v k.succ).det := hmin k.succ
        have hrec := det_arrowheadLeadingMinor_succ d v k
        have hprod_pos :
            0 < ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val), d j.succ :=
          Finset.prod_pos fun j hj ↦ hprev_d ⟨j.1, (Finset.mem_filter.mp hj).2⟩
        have hdk_pos : 0 < d k.succ := by
          have hmul : 0 < d k.succ * (arrowheadLeadingMinor d v k.castSucc).det := by
            have hnonneg : 0 ≤ (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val),
                d j.succ) * v k ^ 2 := mul_nonneg hprod_pos.le (sq_nonneg _)
            linarith
          exact pos_of_mul_pos_left hmul hprev_det.le
        refine ⟨hcur_det, fun j ↦ ?_⟩
        by_cases hj : j.1 < m
        · exact hprev_d ⟨j.1, hj⟩
        · have heq : (⟨j.1, lt_of_lt_of_le j.isLt hm⟩ : Fin n) = k :=
            Fin.ext (Nat.eq_of_lt_succ_of_not_lt j.isLt hj)
          rw [heq]
          exact hdk_pos
    obtain ⟨hlast_det, hd_succ_pos_nat⟩ := hind n le_rfl
    have hd_succ_pos : ∀ k : Fin n, 0 < d k.succ := fun k ↦ hd_succ_pos_nat k
    have hdet_pos : 0 < (arrowheadMatrix d v).det := by
      have heq : arrowheadLeadingMinor d v ⟨n, Nat.lt_succ_self n⟩ = arrowheadMatrix d v := by
        ext i j; simp [arrowheadLeadingMinor]
      simpa [heq] using hlast_det
    rw [det_arrowheadMatrix] at hdet_pos
    have hprod_all_pos : 0 < ∏ k : Fin n, d k.succ :=
      Finset.prod_pos fun k _ ↦ hd_succ_pos k
    have hschur : ∑ k : Fin n, v k ^ 2 / d k.succ < d 0 := by
      have hsum_eq : (∑ k : Fin n, v k ^ 2 / d k.succ) * (∏ k : Fin n, d k.succ) =
          ∑ k : Fin n, v k ^ 2 * ∏ j ∈ Finset.univ.erase k, d j.succ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hdk_ne : d k.succ ≠ 0 := (hd_succ_pos k).ne'
        rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin n ↦ d j.succ) (Finset.mem_univ k)]
        field_simp
      nlinarith
    exact (posDef_arrowheadMatrix_iff_schur d v).mpr ⟨hd_succ_pos, hschur⟩

/-- Exact recurrence formulation of Sylvester's criterion matching incremental bordered matrix
construction: `arrowheadMatrix d v` is positive definite if and only if `d 0 > 0` and for every
`k : Fin n`,
`(∏ j < k, d j.succ) * v k ^ 2 < d k.succ * (arrowheadLeadingMinor d v k.castSucc).det`. -/
theorem posDef_arrowheadMatrix_iff_sylvester {n : ℕ}
    (d : Fin (n + 1) → ℝ) (v : Fin n → ℝ) :
    (arrowheadMatrix d v).PosDef ↔
      0 < d 0 ∧ ∀ k : Fin n,
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val), d j.succ) * v k ^ 2 <
          d k.succ * (arrowheadLeadingMinor d v k.castSucc).det := by
  rw [posDef_arrowheadMatrix_iff_leadingMinors_pos]
  have hdet0 : (arrowheadLeadingMinor d v ⟨0, Nat.succ_pos n⟩).det = d 0 := by
    have hsub0 : arrowheadLeadingMinor d v ⟨0, Nat.succ_pos n⟩ =
        arrowheadMatrix
          (fun _ : Fin 1 ↦ d 0)
          (fun k : Fin 0 ↦ v (Fin.castLE (Nat.zero_le n) k)) := by
      ext i j
      fin_cases i; fin_cases j
      rfl
    rw [hsub0, det_arrowheadMatrix]
    simp
  constructor
  · intro hmin
    refine ⟨hdet0 ▸ hmin ⟨0, Nat.succ_pos n⟩, fun k ↦ ?_⟩
    have hpos := hmin k.succ
    rw [det_arrowheadLeadingMinor_succ] at hpos
    linarith
  · rintro ⟨hd0, hstep⟩ m
    obtain ⟨m_nat, hm_lt⟩ := m
    induction m_nat with
    | zero =>
      exact hdet0 ▸ hd0
    | succ m_nat _ =>
      have hm_n : m_nat < n := Nat.lt_of_succ_lt_succ hm_lt
      have hpos := hstep ⟨m_nat, hm_n⟩
      have heq : (⟨m_nat + 1, hm_lt⟩ : Fin (n + 1)) = (⟨m_nat, hm_n⟩ : Fin n).succ := rfl
      rw [heq, det_arrowheadLeadingMinor_succ]
      linarith

/-- For any entrywise nonnegative border vector `v : Fin n → ℝ`, there exists a doubly nonnegative
positive definite matrix `A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ` whose first row and first
column match `v` on off-diagonal entries. -/
theorem exists_posDef_nonneg_arrowheadMatrix {n : ℕ} {v : Fin n → ℝ}
    (hv : ∀ k : Fin n, 0 ≤ v k) :
    ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      A.PosDef ∧ (∀ i j : Fin (n + 1), 0 ≤ A i j) ∧
        (∀ k : Fin n, A 0 k.succ = v k ∧ A k.succ 0 = v k) := by
  let d : Fin (n + 1) → ℝ := Fin.cases (∑ k : Fin n, v k ^ 2 + 1) (fun _ ↦ 1)
  refine ⟨arrowheadMatrix d v, ?_, ?_, ?_⟩
  · rw [posDef_arrowheadMatrix_iff_schur]
    refine ⟨fun _ ↦ zero_lt_one, ?_⟩
    simp [d]
  · refine arrowheadMatrix_nonneg d v (Fin.cases ?_ fun _ ↦ zero_le_one) hv
    exact add_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg (v k)) zero_le_one
  · intro k
    exact ⟨rfl, rfl⟩

end ArrowheadSylvester

end Matrix

end
