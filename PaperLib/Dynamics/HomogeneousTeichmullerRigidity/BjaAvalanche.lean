module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AmoLowerChambers

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Singular Value Decomposition and the Goldstein–Schlag Avalanche Principle

Under standard Lean axioms, elementary proof of the $\mathrm{SU}(2)$ singular value decomposition
for
$\mathrm{SL}(2, \mathbb{C})$ and the deterministic Goldstein–Schlag Avalanche Principle for finite
matrix products in $\mathrm{SL}(2, \mathbb{C})$.

## Main declarations

- `su2Mat`: the $\mathrm{SU}(2)$ matrix whose first column is a given unit vector.
- `exists_svd_sl2`: explicit $\mathrm{SU}(2)$ singular value decomposition
  $M = U \mathrm{diag}(\|M\|, \|M\|^{-1}) V^*$ for every $M \in \mathrm{SL}(2, \mathbb{C})$.
- `matPrefixProd`: ordered prefix product $A_{k-1} \cdots A_0$.
- `bja_avalanche_principle`: deterministic Goldstein–Schlag Avalanche Principle with explicit error
  $14(n - 1)/\mu$ for $\mu \ge 16$.
-/

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology

namespace Dynamics

public section

local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Vec2" => EuclideanSpace ℂ (Fin 2)

/-! ### 1. Explicit $\mathrm{SU}(2)$ Singular Value Decomposition -/

/-- The $\mathrm{SU}(2)$ matrix whose first column is $w \in \mathbb{C}^2$. -/
@[expose] def su2Mat (w : Vec2) : Mat2ℂ :=
  Matrix.of ![![w 0, -(starRingEnd ℂ (w 1))], ![w 1, starRingEnd ℂ (w 0)]]

private lemma norm_sq_vec2 (w : Vec2) :
    ‖w‖ ^ 2 = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq w
  simpa [Fin.sum_univ_two] using h

private lemma inner_vec2 (u v : Vec2) :
    ⟪u, v⟫_ℂ = starRingEnd ℂ (u 0) * v 0 + starRingEnd ℂ (u 1) * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma inner_self_vec2 (x : Vec2) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simp

private lemma su2Mat_conjTranspose_mul {w : Vec2} (hw : ‖w‖ = 1) :
    (su2Mat w)ᴴ * su2Mat w = 1 := by
  have h1 : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 1 := by rw [← norm_sq_vec2, hw, one_pow]
  have hc : starRingEnd ℂ (w 0) * w 0 + starRingEnd ℂ (w 1) * w 1 = 1 := by
    have h0 : starRingEnd ℂ (w 0) * w 0 = ((‖w 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1' : starRingEnd ℂ (w 1) * w 1 = ((‖w 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h0, h1', ← Complex.ofReal_add, h1, Complex.ofReal_one]
  ext i j
  fin_cases i <;> fin_cases j
  · change ((su2Mat w)ᴴ * su2Mat w) 0 0 = (1 : Mat2ℂ) 0 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, su2Mat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Matrix.one_apply_eq,
      Complex.star_def]
    exact hc
  · change ((su2Mat w)ᴴ * su2Mat w) 0 1 = (1 : Mat2ℂ) 0 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, su2Mat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Matrix.one_apply_ne,
      ne_eq, Fin.reduceEq, not_false_eq_true, Complex.star_def]
    ring
  · change ((su2Mat w)ᴴ * su2Mat w) 1 0 = (1 : Mat2ℂ) 1 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, su2Mat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Matrix.one_apply_ne,
      ne_eq, Fin.reduceEq, not_false_eq_true, Complex.star_def, map_neg, starRingEnd_self_apply]
    ring
  · change ((su2Mat w)ᴴ * su2Mat w) 1 1 = (1 : Mat2ℂ) 1 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, su2Mat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Matrix.one_apply_eq,
      Complex.star_def, map_neg, starRingEnd_self_apply]
    linear_combination hc

private lemma su2Mat_mul_conjTranspose {w : Vec2} (hw : ‖w‖ = 1) :
    su2Mat w * (su2Mat w)ᴴ = 1 := by
  have h1 : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 1 := by rw [← norm_sq_vec2, hw, one_pow]
  have hc : w 0 * starRingEnd ℂ (w 0) + w 1 * starRingEnd ℂ (w 1) = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_add, h1, Complex.ofReal_one]
  ext i j
  fin_cases i <;> fin_cases j
  · change (su2Mat w * (su2Mat w)ᴴ) 0 0 = (1 : Mat2ℂ) 0 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, su2Mat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Matrix.one_apply_eq,
      Complex.star_def, map_neg, starRingEnd_self_apply]
    linear_combination hc
  · change (su2Mat w * (su2Mat w)ᴴ) 0 1 = (1 : Mat2ℂ) 0 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, su2Mat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Matrix.one_apply_ne,
      ne_eq, Fin.reduceEq, not_false_eq_true, Complex.star_def, starRingEnd_self_apply]
    ring
  · change (su2Mat w * (su2Mat w)ᴴ) 1 0 = (1 : Mat2ℂ) 1 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, su2Mat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Matrix.one_apply_ne,
      ne_eq, Fin.reduceEq, not_false_eq_true, Complex.star_def, map_neg, starRingEnd_self_apply]
    ring
  · change (su2Mat w * (su2Mat w)ᴴ) 1 1 = (1 : Mat2ℂ) 1 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, su2Mat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Matrix.one_apply_eq,
      Complex.star_def, starRingEnd_self_apply]
    linear_combination hc

private lemma su2Mat_det {w : Vec2} (hw : ‖w‖ = 1) : (su2Mat w).det = 1 := by
  have h1 : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 1 := by rw [← norm_sq_vec2, hw, one_pow]
  rw [Matrix.det_fin_two]
  simp only [su2Mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 : w 0 * starRingEnd ℂ (w 0) = ((‖w 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1' : w 1 * starRingEnd ℂ (w 1) = ((‖w 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have : w 0 * starRingEnd ℂ (w 0) - -(starRingEnd ℂ (w 1)) * w 1 =
      w 0 * starRingEnd ℂ (w 0) + w 1 * starRingEnd ℂ (w 1) := by ring
  rw [this, h0, h1', ← Complex.ofReal_add, h1, Complex.ofReal_one]

private lemma toEuclideanCLM_coord (M : Mat2ℂ) (v : Vec2) (i : Fin 2) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M v i = M i 0 * v 0 + M i 1 * v 1 := by
  simp [Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma l2_opNorm_unitary_mul {U : Mat2ℂ} (hU : Uᴴ * U = 1) (_hU' : U * Uᴴ = 1)
    (M : Mat2ℂ) : ‖U * M‖ = ‖M‖ := by
  have hiso : ∀ v : Vec2, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U v‖ = ‖v‖ := by
    intro v
    have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U v‖ ^ 2 = ‖v‖ ^ 2 := by
      have hU_in : ⟪Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U v,
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U v⟫_ℂ = ⟪v, v⟫_ℂ := by
        rw [inner_vec2, inner_vec2, toEuclideanCLM_coord, toEuclideanCLM_coord]
        simp only [map_add, map_mul]
        have h00 := congrArg (fun A : Mat2ℂ ↦ A 0 0) hU
        have h01 := congrArg (fun A : Mat2ℂ ↦ A 0 1) hU
        have h10 := congrArg (fun A : Mat2ℂ ↦ A 1 0) hU
        have h11 := congrArg (fun A : Mat2ℂ ↦ A 1 1) hU
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          Fin.sum_univ_two, Fin.isValue, Complex.star_def, ite_true, ite_false,
          Fin.reduceEq] at h00 h01 h10 h11
        linear_combination (starRingEnd ℂ (v 0) * v 0) * h00 +
          (starRingEnd ℂ (v 0) * v 1) * h01 + (starRingEnd ℂ (v 1) * v 0) * h10 +
          (starRingEnd ℂ (v 1) * v 1) * h11
      rw [inner_self_vec2, inner_self_vec2] at hU_in
      exact Complex.ofReal_injective hU_in
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U v), norm_nonneg v]
  rw [← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (U * M),
    ← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M]
  have hcomp : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (U * M) =
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U).comp
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M) := by
    ext v i; simp [Matrix.mulVec_mulVec]
  rw [hcomp]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hiso]
    exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M).le_opNorm v
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    rw [← hiso ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M) v)]
    exact ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U).comp
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M)).le_opNorm v

private lemma l2_opNorm_conjTranspose (M : Mat2ℂ) : ‖Mᴴ‖ = ‖M‖ := by
  have h1 : ∀ A : Mat2ℂ, ‖Aᴴ‖ ≤ ‖A‖ := fun A ↦ by
    rw [← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Aᴴ,
      ← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    set w : Vec2 := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Aᴴ v
    have hinner : ⟪w, w⟫_ℂ = ⟪v, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A w⟫_ℂ := by
      have hw0 : w 0 = starRingEnd ℂ (A 0 0) * v 0 + starRingEnd ℂ (A 1 0) * v 1 := by
        simpa [w, Matrix.conjTranspose_apply] using toEuclideanCLM_coord Aᴴ v 0
      have hw1 : w 1 = starRingEnd ℂ (A 0 1) * v 0 + starRingEnd ℂ (A 1 1) * v 1 := by
        simpa [w, Matrix.conjTranspose_apply] using toEuclideanCLM_coord Aᴴ v 1
      rw [inner_vec2, inner_vec2, toEuclideanCLM_coord A w 0, toEuclideanCLM_coord A w 1, hw0, hw1]
      simp only [map_add, map_mul, starRingEnd_self_apply]
      ring
    have hsq : ‖w‖ ^ 2 ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A‖ * ‖w‖ * ‖v‖ := by
      have h1 : ‖⟪w, w⟫_ℂ‖ = ‖w‖ ^ 2 := by
        rw [inner_self_vec2, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      rw [← h1, hinner]
      calc ‖⟪v, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A w⟫_ℂ‖
          ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A w‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left
              ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A).le_opNorm w) (norm_nonneg v)
        _ = ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A‖ * ‖w‖ * ‖v‖ := by ring
    by_cases hw : ‖w‖ = 0
    · rw [hw]; positivity
    · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
      nlinarith
  exact le_antisymm (h1 M) (by simpa [Matrix.conjTranspose_conjTranspose] using h1 Mᴴ)

private lemma l2_opNorm_mul_unitary {U : Mat2ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (M : Mat2ℂ) :
    ‖M * U‖ = ‖M‖ := by
  rw [← l2_opNorm_conjTranspose (M * U), Matrix.conjTranspose_mul,
    l2_opNorm_unitary_mul (by simpa using hU') (by simpa using hU), l2_opNorm_conjTranspose]

private lemma l2_opNorm_le_frobenius (M : Mat2ℂ) :
    ‖M‖ ^ 2 ≤ ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M]
  have hbd : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M‖ ≤
      Real.sqrt (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M v‖ ^ 2 ≤
        (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) * ‖v‖ ^ 2 := by
      rw [norm_sq_vec2, norm_sq_vec2]
      have hmv0 : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M v) 0 =
          M 0 0 * v 0 + M 0 1 * v 1 := by
        simp [Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hmv1 : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M v) 1 =
          M 1 0 * v 0 + M 1 1 * v 1 := by
        simp [Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hmv0, hmv1]
      have hcs : ∀ a b x y : ℂ, ‖a * x + b * y‖ ^ 2 ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
        fun a b x y ↦ by
          have h1 : ‖a * x + b * y‖ ≤ ‖a‖ * ‖x‖ + ‖b‖ * ‖y‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          have h2 : ‖a * x + b * y‖ ^ 2 ≤ (‖a‖ * ‖x‖ + ‖b‖ * ‖y‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖a‖ * ‖y‖ - ‖b‖ * ‖x‖)]
      have r0 := hcs (M 0 0) (M 0 1) (v 0) (v 1)
      have r1 := hcs (M 1 0) (M 1 1) (v 0) (v 1)
      linarith
    have hnn : 0 ≤ ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2 := by positivity
    have hsq' : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M v‖ ^ 2 ≤
        (Real.sqrt (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnn]; exact hsq
    exact le_of_sq_le_sq hsq' (by positivity)
  have hnn : 0 ≤ ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2 := by positivity
  calc ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M‖ ^ 2
      ≤ Real.sqrt (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbd 2
    _ = ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2 := Real.sq_sqrt hnn

/-- Explicit $\mathrm{SU}(2)$ singular value decomposition for every
$M \in \mathrm{SL}(2, \mathbb{C})$: there exist unit vectors $u, v \in \mathbb{C}^2$ such that
$M = U_u \mathrm{diag}(\|M\|, \|M\|^{-1}) U_v^*$, where $U_w$ is the $\mathrm{SU}(2)$ matrix
with first column $w$. -/
theorem exists_svd_sl2 (M : SL2ℂ) :
    ∃ u v : Vec2, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      (M : Mat2ℂ) = su2Mat u *
        Matrix.of ![![(‖(M : Mat2ℂ)‖ : ℂ), 0], ![0, ((‖(M : Mat2ℂ)‖ : ℂ))⁻¹]] *
        (su2Mat v)ᴴ := by
  set σ : ℝ := ‖(M : Mat2ℂ)‖
  have hσ1 : 1 ≤ σ := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe M
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ1
  let T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M : Mat2ℂ)
  have hT_norm : ‖T‖ = σ := Matrix.l2_opNorm_toEuclideanCLM (M : Mat2ℂ)
  obtain ⟨v, hvS, hvmax⟩ := (isCompact_sphere (0 : Vec2) 1).exists_isMaxOn
    ⟨EuclideanSpace.single 0 1, by simp⟩ (continuous_norm.comp T.continuous).continuousOn
  have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hvS
  have hTv_eq : ‖T v‖ = σ := by
    refine le_antisymm (by simpa [hT_norm, hv_norm] using T.le_opNorm v) ?_
    rw [← hT_norm]
    refine T.opNorm_le_bound (norm_nonneg (T v)) fun y ↦ ?_
    by_cases hy : y = 0
    · simp [hy]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hyS : (((‖y‖ : ℂ)⁻¹) • y) ∈ Metric.sphere (0 : Vec2) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hy_pos.le, inv_mul_cancel₀ hy_pos.ne']
      have hle : ‖T (((‖y‖ : ℂ)⁻¹) • y)‖ ≤ ‖T v‖ := isMaxOn_iff.mp hvmax _ hyS
      rw [T.map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hy_pos.le] at hle
      rw [mul_comm]; exact (inv_mul_le_iff₀ hy_pos).mp hle
  set u : Vec2 := ((σ : ℂ)⁻¹) • T v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le, hTv_eq,
      inv_mul_cancel₀ hσ_pos.ne']
  have hTv_u : T v = (σ : ℂ) • u := by
    ext i
    simp [u, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hσ_pos.ne')]
  clear_value u
  let v₂ : Vec2 := WithLp.toLp 2 ![-(starRingEnd ℂ (v 1)), starRingEnd ℂ (v 0)]
  have hv₂_norm : ‖v₂‖ = 1 := by
    have hsq : ‖v₂‖ ^ 2 = 1 := by
      rw [norm_sq_vec2]
      have h0 : ‖v₂ 0‖ = ‖v 1‖ := by simp [v₂]
      have h1 : ‖v₂ 1‖ = ‖v 0‖ := by simp [v₂]
      rw [h0, h1, add_comm, ← norm_sq_vec2, hv_norm, one_pow]
    nlinarith [norm_nonneg v₂]
  have hv_orth : ⟪v, v₂⟫_ℂ = 0 := by
    rw [inner_vec2]; simp [v₂]; ring
  have horth : ⟪u, T v₂⟫_ℂ = 0 := by
    by_contra hne
    set c : ℂ := ⟪u, T v₂⟫_ℂ
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hne
    let ω : ℂ := (starRingEnd ℂ c) / (‖c‖ : ℂ)
    have hω_norm : ‖ω‖ = 1 := by
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
        div_self hc_pos.ne']
    have hωc : ω * c = (‖c‖ : ℂ) := by
      dsimp only [ω]
      rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hne' : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      field_simp [hne']; push_cast; ring
    have hbound : ∀ t : ℝ, 0 < t → 2 * σ * ‖c‖ ≤ t * (σ ^ 2 - ‖T v₂‖ ^ 2) := by
      intro t ht
      let z : Vec2 := v + ((t : ℂ) * ω) • v₂
      have hz_sq : ‖z‖ ^ 2 = 1 + t ^ 2 := by
        have h1 : ⟪z, z⟫_ℂ = ((1 + t ^ 2 : ℝ) : ℂ) := by
          dsimp only [z]
          rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right, hv_orth, inner_self_vec2, inner_self_vec2,
            hv_norm, hv₂_norm]
          have hv21 : ⟪v₂, v⟫_ℂ = 0 := by
            rw [← inner_conj_symm, hv_orth, map_zero]
          rw [hv21]
          have hω2 : starRingEnd ℂ ω * ω = 1 := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm, one_pow,
              Complex.ofReal_one]
          simp only [mul_zero, add_zero, zero_add, one_pow, Complex.ofReal_one, mul_one,
            map_mul, Complex.conj_ofReal]
          push_cast
          linear_combination (t : ℂ) ^ 2 * hω2
        rw [inner_self_vec2] at h1
        exact Complex.ofReal_injective h1
      have hTz_le : ‖T z‖ ^ 2 ≤ σ ^ 2 * (1 + t ^ 2) := by
        have hle := T.le_opNorm z
        rw [hT_norm] at hle
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
        rw [mul_pow, hz_sq] at hsq
        exact hsq
      have hTz_eq : ‖T z‖ ^ 2 = σ ^ 2 + 2 * t * σ * ‖c‖ + t ^ 2 * ‖T v₂‖ ^ 2 := by
        have hTz_exp : T z = (σ : ℂ) • u + ((t : ℂ) * ω) • T v₂ := by
          dsimp only [z]; rw [map_add, map_smul, hTv_u]
        have h1 : ⟪T z, T z⟫_ℂ = ((σ ^ 2 + 2 * t * σ * ‖c‖ + t ^ 2 * ‖T v₂‖ ^ 2 : ℝ) : ℂ) := by
          rw [hTz_exp, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
            inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right, inner_self_vec2, inner_self_vec2, hu_norm]
          have hc' : ⟪T v₂, u⟫_ℂ = starRingEnd ℂ c := (inner_conj_symm _ _).symm
          have hωc' : starRingEnd ℂ ω * starRingEnd ℂ c = (‖c‖ : ℂ) := by
            rw [← map_mul, hωc, Complex.conj_ofReal]
          have hω2 : starRingEnd ℂ ω * ω = 1 := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm, one_pow,
              Complex.ofReal_one]
          simp only [Complex.conj_ofReal, map_mul, one_pow, Complex.ofReal_one,
            mul_one, hc']
          push_cast
          linear_combination (σ : ℂ) * (t : ℂ) * hωc + (σ : ℂ) * (t : ℂ) * hωc' +
            (t : ℂ) ^ 2 * (‖T v₂‖ : ℂ) ^ 2 * hω2
        rw [inner_self_vec2] at h1
        exact Complex.ofReal_injective h1
      rw [hTz_eq] at hTz_le
      nlinarith
    have ht_pos : 0 < (σ * ‖c‖) / (σ ^ 2 + 1) := by positivity
    have hbd := hbound ((σ * ‖c‖) / (σ ^ 2 + 1)) ht_pos
    have hdiff_le : σ ^ 2 - ‖T v₂‖ ^ 2 ≤ σ ^ 2 + 1 := by nlinarith [sq_nonneg ‖T v₂‖]
    have hle1 : ((σ * ‖c‖) / (σ ^ 2 + 1)) * (σ ^ 2 - ‖T v₂‖ ^ 2) ≤ σ * ‖c‖ := by
      calc ((σ * ‖c‖) / (σ ^ 2 + 1)) * (σ ^ 2 - ‖T v₂‖ ^ 2)
          ≤ ((σ * ‖c‖) / (σ ^ 2 + 1)) * (σ ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left hdiff_le ht_pos.le
        _ = σ * ‖c‖ := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_pos hσ_pos hc_pos]
  let D : Mat2ℂ := (su2Mat u)ᴴ * (M : Mat2ℂ) * su2Mat v
  have hcol0 : ∀ i : Fin 2, ((M : Mat2ℂ) * su2Mat v) i 0 = (σ : ℂ) * u i := fun i ↦ by
    have h1 := congrArg (fun w : Vec2 ↦ w i) hTv_u
    simpa [T, Matrix.toEuclideanCLM_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, su2Mat,
      Fin.sum_univ_two] using h1
  have hcol1 : ∀ i : Fin 2, ((M : Mat2ℂ) * su2Mat v) i 1 = (T v₂) i := fun i ↦ by
    simp [T, Matrix.toEuclideanCLM_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, su2Mat,
      v₂, Fin.sum_univ_two]
  have hD00 : D 0 0 = (σ : ℂ) := by
    have h1 : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := by rw [← norm_sq_vec2, hu_norm, one_pow]
    have hc : starRingEnd ℂ (u 0) * u 0 + starRingEnd ℂ (u 1) * u 1 = 1 := by
      rw [mul_comm _ (u 0), Complex.mul_conj, mul_comm _ (u 1), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← Complex.ofReal_add, h1,
        Complex.ofReal_one]
    dsimp only [D]
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two, hcol0 0, hcol0 1]
    simp only [Matrix.conjTranspose_apply, su2Mat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.star_def]
    linear_combination (σ : ℂ) * hc
  have hD10 : D 1 0 = 0 := by
    dsimp only [D]
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two, hcol0 0, hcol0 1]
    simp only [Matrix.conjTranspose_apply, su2Mat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.star_def, map_neg, starRingEnd_self_apply]
    ring
  have hD01 : D 0 1 = 0 := by
    dsimp only [D]
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two, hcol1 0, hcol1 1]
    simp only [Matrix.conjTranspose_apply, su2Mat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.star_def]
    rw [← inner_vec2]; exact horth
  have hD_det : D.det = 1 := by
    dsimp only [D]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, su2Mat_det hu_norm,
      su2Mat_det hv_norm, Matrix.SpecialLinearGroup.det_coe]
    simp
  have hD11 : D 1 1 = ((σ : ℂ))⁻¹ := by
    rw [Matrix.det_fin_two, hD00, hD01, hD10, mul_zero, sub_zero] at hD_det
    exact eq_inv_of_mul_eq_one_right hD_det
  have hD_eq : D = Matrix.of ![![(σ : ℂ), 0], ![0, ((σ : ℂ))⁻¹]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hD00, hD01, hD10, hD11]
  refine ⟨u, v, hu_norm, hv_norm, ?_⟩
  rw [← hD_eq]
  dsimp [D]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, su2Mat_mul_conjTranspose hu_norm, Matrix.one_mul,
    Matrix.mul_assoc, su2Mat_mul_conjTranspose hv_norm, Matrix.mul_one]

/-! ### 2. Two-Matrix Product Bounds and Angle Contraction -/

private lemma sl2_mul_norm_bounds (A B : SL2ℂ) {uA vA uB vB : Vec2}
    (huA : ‖uA‖ = 1) (hvA : ‖vA‖ = 1) (huB : ‖uB‖ = 1) (hvB : ‖vB‖ = 1)
    (hA : (A : Mat2ℂ) = su2Mat uA *
      Matrix.of ![![(‖(A : Mat2ℂ)‖ : ℂ), 0], ![0, ((‖(A : Mat2ℂ)‖ : ℂ))⁻¹]] * (su2Mat vA)ᴴ)
    (hB : (B : Mat2ℂ) = su2Mat uB *
      Matrix.of ![![(‖(B : Mat2ℂ)‖ : ℂ), 0], ![0, ((‖(B : Mat2ℂ)‖ : ℂ))⁻¹]] * (su2Mat vB)ᴴ) :
    ‖(B : Mat2ℂ)‖ * ‖(A : Mat2ℂ)‖ * ‖⟪vB, uA⟫_ℂ‖ ≤ ‖((B * A : SL2ℂ) : Mat2ℂ)‖ ∧
    ‖((B * A : SL2ℂ) : Mat2ℂ)‖ ^ 2 ≤
      (‖(B : Mat2ℂ)‖ * ‖(A : Mat2ℂ)‖) ^ 2 *
        (‖⟪vB, uA⟫_ℂ‖ ^ 2 + ‖(A : Mat2ℂ)‖⁻¹ ^ 4 + ‖(B : Mat2ℂ)‖⁻¹ ^ 4 +
          (‖(A : Mat2ℂ)‖ * ‖(B : Mat2ℂ)‖)⁻¹ ^ 4) := by
  set a : ℝ := ‖(A : Mat2ℂ)‖
  set b : ℝ := ‖(B : Mat2ℂ)‖
  have ha1 : 1 ≤ a := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe A
  have hb1 : 1 ≤ b := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe B
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  let DA : Mat2ℂ := Matrix.of ![![(a : ℂ), 0], ![0, ((a : ℂ))⁻¹]]
  let DB : Mat2ℂ := Matrix.of ![![(b : ℂ), 0], ![0, ((b : ℂ))⁻¹]]
  let W : Mat2ℂ := (su2Mat vB)ᴴ * su2Mat uA
  have hBA_norm : ‖((B * A : SL2ℂ) : Mat2ℂ)‖ = ‖DB * W * DA‖ := by
    rw [Matrix.SpecialLinearGroup.coe_mul, hB, hA]
    have hassoc : su2Mat uB * DB * (su2Mat vB)ᴴ * (su2Mat uA * DA * (su2Mat vA)ᴴ) =
        su2Mat uB * (DB * W * DA) * (su2Mat vA)ᴴ := by
      dsimp [W]; simp only [Matrix.mul_assoc]
    rw [hassoc, l2_opNorm_mul_unitary (by simpa using su2Mat_mul_conjTranspose hvA)
      (by simpa using su2Mat_conjTranspose_mul hvA),
      l2_opNorm_unitary_mul (su2Mat_conjTranspose_mul huB) (su2Mat_mul_conjTranspose huB)]
  have hW00 : W 0 0 = ⟪vB, uA⟫_ℂ := by
    rw [inner_vec2]
    simp [W, Matrix.mul_apply, Matrix.conjTranspose_apply, su2Mat, Fin.sum_univ_two]
  have hW_unit : Wᴴ * W = 1 := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (su2Mat vB), su2Mat_mul_conjTranspose hvB, Matrix.one_mul,
      su2Mat_conjTranspose_mul huA]
  have hW_norm_le : ∀ i j : Fin 2, ‖W i j‖ ≤ 1 := fun i j ↦ by
    have hjj := congrArg (fun M : Mat2ℂ ↦ M j j) hW_unit
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_two, Complex.star_def] at hjj
    have hre : ‖W 0 j‖ ^ 2 + ‖W 1 j‖ ^ 2 = 1 := by
      have h0 : starRingEnd ℂ (W 0 j) * W 0 j = ((‖W 0 j‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h1 : starRingEnd ℂ (W 1 j) * W 1 j = ((‖W 1 j‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h0, h1, ← Complex.ofReal_add] at hjj
      exact Complex.ofReal_injective (by simpa using hjj)
    fin_cases i
    · change ‖W 0 j‖ ≤ 1; nlinarith [sq_nonneg ‖W 1 j‖, norm_nonneg (W 0 j)]
    · change ‖W 1 j‖ ≤ 1; nlinarith [sq_nonneg ‖W 0 j‖, norm_nonneg (W 1 j)]
  have hM00 : (DB * W * DA) 0 0 = (b : ℂ) * (a : ℂ) * W 0 0 := by
    simp [DB, DA, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hM01 : (DB * W * DA) 0 1 = (b : ℂ) * ((a : ℂ))⁻¹ * W 0 1 := by
    simp [DB, DA, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hM10 : (DB * W * DA) 1 0 = ((b : ℂ))⁻¹ * (a : ℂ) * W 1 0 := by
    simp [DB, DA, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hM11 : (DB * W * DA) 1 1 = ((b : ℂ))⁻¹ * ((a : ℂ))⁻¹ * W 1 1 := by
    simp [DB, DA, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hBA_norm]
  constructor
  · have hle := norm_entry_le_l2_opNorm (DB * W * DA) 0 0
    rw [hM00, hW00, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hb_pos.le, Real.norm_of_nonneg ha_pos.le] at hle
    exact hle
  · have hf := l2_opNorm_le_frobenius (DB * W * DA)
    rw [hM00, hM01, hM10, hM11, hW00] at hf
    have h00 : ‖(b : ℂ) * (a : ℂ) * ⟪vB, uA⟫_ℂ‖ ^ 2 = (b * a) ^ 2 * ‖⟪vB, uA⟫_ℂ‖ ^ 2 := by
      simp [Real.norm_of_nonneg ha_pos.le, Real.norm_of_nonneg hb_pos.le]; ring
    have h01 : ‖(b : ℂ) * ((a : ℂ))⁻¹ * W 0 1‖ ^ 2 ≤ (b * a) ^ 2 * a⁻¹ ^ 4 := by
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hb_pos.le, Real.norm_of_nonneg ha_pos.le, mul_pow, mul_pow]
      have hw : ‖W 0 1‖ ^ 2 ≤ 1 := by nlinarith [hW_norm_le 0 1, norm_nonneg (W 0 1)]
      have heq : (b * a) ^ 2 * a⁻¹ ^ 4 = b ^ 2 * a⁻¹ ^ 2 := by field_simp [ha_pos.ne']
      rw [heq]
      nlinarith [sq_nonneg (b * a⁻¹)]
    have h10 : ‖((b : ℂ))⁻¹ * (a : ℂ) * W 1 0‖ ^ 2 ≤ (b * a) ^ 2 * b⁻¹ ^ 4 := by
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hb_pos.le, Real.norm_of_nonneg ha_pos.le, mul_pow, mul_pow]
      have hw : ‖W 1 0‖ ^ 2 ≤ 1 := by nlinarith [hW_norm_le 1 0, norm_nonneg (W 1 0)]
      have heq : (b * a) ^ 2 * b⁻¹ ^ 4 = b⁻¹ ^ 2 * a ^ 2 := by field_simp [hb_pos.ne']
      rw [heq]
      nlinarith [sq_nonneg (b⁻¹ * a)]
    have h11 : ‖((b : ℂ))⁻¹ * ((a : ℂ))⁻¹ * W 1 1‖ ^ 2 ≤ (b * a) ^ 2 * (a * b)⁻¹ ^ 4 := by
      rw [norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hb_pos.le, Real.norm_of_nonneg ha_pos.le, mul_pow, mul_pow]
      have hw : ‖W 1 1‖ ^ 2 ≤ 1 := by nlinarith [hW_norm_le 1 1, norm_nonneg (W 1 1)]
      have heq : (b * a) ^ 2 * (a * b)⁻¹ ^ 4 = b⁻¹ ^ 2 * a⁻¹ ^ 2 := by
        field_simp [ha_pos.ne', hb_pos.ne']
      rw [heq]
      nlinarith [sq_nonneg (b⁻¹ * a⁻¹)]
    linarith

private lemma sl2_left_singular_align (A B : SL2ℂ) {uB vB uBA vBA : Vec2}
    (huB : ‖uB‖ = 1) (hvB : ‖vB‖ = 1) (_huBA : ‖uBA‖ = 1) (hvBA : ‖vBA‖ = 1)
    (hB : (B : Mat2ℂ) = su2Mat uB *
      Matrix.of ![![(‖(B : Mat2ℂ)‖ : ℂ), 0], ![0, ((‖(B : Mat2ℂ)‖ : ℂ))⁻¹]] * (su2Mat vB)ᴴ)
    (hBA : ((B * A : SL2ℂ) : Mat2ℂ) = su2Mat uBA *
      Matrix.of ![![(‖((B * A : SL2ℂ) : Mat2ℂ)‖ : ℂ), 0],
        ![0, ((‖((B * A : SL2ℂ) : Mat2ℂ)‖ : ℂ))⁻¹]] * (su2Mat vBA)ᴴ) :
    let uB₂ : Vec2 := WithLp.toLp 2 ![-(starRingEnd ℂ (uB 1)), starRingEnd ℂ (uB 0)]
    ‖⟪uB₂, uBA⟫_ℂ‖ ≤ ‖(A : Mat2ℂ)‖ / (‖(B : Mat2ℂ)‖ * ‖((B * A : SL2ℂ) : Mat2ℂ)‖) := by
  intro uB₂
  set b : ℝ := ‖(B : Mat2ℂ)‖
  set c : ℝ := ‖((B * A : SL2ℂ) : Mat2ℂ)‖
  have hb_pos : 0 < b :=
    lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe B)
  have hc_pos : 0 < c :=
    lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe (B * A))
  let DB : Mat2ℂ := Matrix.of ![![(b : ℂ), 0], ![0, ((b : ℂ))⁻¹]]
  let DBA : Mat2ℂ := Matrix.of ![![(c : ℂ), 0], ![0, ((c : ℂ))⁻¹]]
  let L : Mat2ℂ := (su2Mat uB)ᴴ * ((B * A : SL2ℂ) : Mat2ℂ) * su2Mat vBA
  have hL1 : L = (su2Mat uB)ᴴ * su2Mat uBA * DBA := by
    dsimp [L]
    rw [← Matrix.SpecialLinearGroup.coe_mul, hBA]
    simp only [Matrix.mul_assoc]
    rw [su2Mat_conjTranspose_mul hvBA, Matrix.mul_one]
  have hL2 : L = DB * ((su2Mat vB)ᴴ * (A : Mat2ℂ) * su2Mat vBA) := by
    dsimp [L]
    rw [hB]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (su2Mat uB)ᴴ, su2Mat_conjTranspose_mul huB, Matrix.one_mul]
  have hL10_lhs : L 1 0 = (c : ℂ) * ⟪uB₂, uBA⟫_ℂ := by
    rw [hL1, inner_vec2]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, DBA, su2Mat, uB₂,
      Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, map_neg, starRingEnd_self_apply]
    ring
  have hL10_rhs : L 1 0 = ((b : ℂ))⁻¹ * (((su2Mat vB)ᴴ * (A : Mat2ℂ) * su2Mat vBA) 1 0) := by
    rw [hL2]
    simp [DB, Matrix.mul_apply, Fin.sum_univ_two]
  have hnorm_rhs : ‖((su2Mat vB)ᴴ * (A : Mat2ℂ) * su2Mat vBA) 1 0‖ ≤ ‖(A : Mat2ℂ)‖ := by
    refine (norm_entry_le_l2_opNorm _ 1 0).trans_eq ?_
    rw [l2_opNorm_mul_unitary (su2Mat_conjTranspose_mul hvBA) (su2Mat_mul_conjTranspose hvBA),
      l2_opNorm_unitary_mul (by simpa using su2Mat_mul_conjTranspose hvB)
        (by simpa using su2Mat_conjTranspose_mul hvB)]
  have hmul_le : c * ‖⟪uB₂, uBA⟫_ℂ‖ ≤ b⁻¹ * ‖(A : Mat2ℂ)‖ := by
    have heq := congrArg norm (hL10_lhs.symm.trans hL10_rhs)
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le, Real.norm_of_nonneg hb_pos.le] at heq
    rw [heq]
    exact mul_le_mul_of_nonneg_left hnorm_rhs (inv_nonneg.mpr hb_pos.le)
  rw [le_div_iff₀ (mul_pos hb_pos hc_pos)]
  have := mul_le_mul_of_nonneg_left hmul_le hb_pos.le
  rw [← mul_assoc b b⁻¹, mul_inv_cancel₀ hb_pos.ne', one_mul] at this
  linarith

private lemma log_div_near_one_le {t δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (ht : |t - 1| ≤ δ) : |Real.log t| ≤ 2 * δ := by
  have ht_pos : 0 < t := by linarith [(abs_le.mp ht).1]
  have ht_ge : 1 / 2 ≤ t := by linarith [(abs_le.mp ht).1]
  rw [abs_le]
  constructor
  · have hinv : t⁻¹ - 1 ≤ 2 * δ := by
      have h1 : 1 - t ≤ δ := by linarith [(abs_le.mp ht).1]
      have h2 : t⁻¹ - 1 = (1 - t) / t := by field_simp [ht_pos.ne']
      rw [h2, div_le_iff₀ ht_pos]
      nlinarith
    have hlog_inv : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
    rw [Real.log_inv] at hlog_inv
    linarith
  · have hlog : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
    linarith [(abs_le.mp ht).2]

/-! ### 3. Deterministic Goldstein–Schlag Avalanche Principle -/

/-- Ordered product $A_{k-1} \cdots A_1 A_0$ of the first $k$ matrices in a sequence. -/
@[expose] def matPrefixProd (A : ℕ → SL2ℂ) : ℕ → SL2ℂ
  | 0 => 1
  | k + 1 => A k * matPrefixProd A k

lemma matPrefixProd_zero (A : ℕ → SL2ℂ) : matPrefixProd A 0 = 1 := rfl

lemma matPrefixProd_succ (A : ℕ → SL2ℂ) (k : ℕ) :
    matPrefixProd A (k + 1) = A k * matPrefixProd A k := rfl

private lemma log_mul_sl2_approx (A B : SL2ℂ) {uA vA uB vB : Vec2} {μ : ℝ}
    (hμ : 16 ≤ μ)
    (huA : ‖uA‖ = 1) (hvA : ‖vA‖ = 1) (huB : ‖uB‖ = 1) (hvB : ‖vB‖ = 1)
    (hA : (A : Mat2ℂ) = su2Mat uA *
      Matrix.of ![![(‖(A : Mat2ℂ)‖ : ℂ), 0], ![0, ((‖(A : Mat2ℂ)‖ : ℂ))⁻¹]] * (su2Mat vA)ᴴ)
    (hB : (B : Mat2ℂ) = su2Mat uB *
      Matrix.of ![![(‖(B : Mat2ℂ)‖ : ℂ), 0], ![0, ((‖(B : Mat2ℂ)‖ : ℂ))⁻¹]] * (su2Mat vB)ᴴ)
    (ha_ge : μ ≤ ‖(A : Mat2ℂ)‖) (hb_ge : μ ≤ ‖(B : Mat2ℂ)‖)
    (hα_ge : (1 / 3 : ℝ) * μ ^ (-(1 / 2 : ℝ)) ≤ ‖⟪vB, uA⟫_ℂ‖) :
    0 ≤ Real.log ‖((B * A : SL2ℂ) : Mat2ℂ)‖ - Real.log ‖(B : Mat2ℂ)‖ -
        Real.log ‖(A : Mat2ℂ)‖ - Real.log ‖⟪vB, uA⟫_ℂ‖ ∧
    Real.log ‖((B * A : SL2ℂ) : Mat2ℂ)‖ - Real.log ‖(B : Mat2ℂ)‖ -
        Real.log ‖(A : Mat2ℂ)‖ - Real.log ‖⟪vB, uA⟫_ℂ‖ ≤ 1 / μ := by
  have hμ_pos : 0 < μ := by linarith
  have ha_pos : 0 < ‖(A : Mat2ℂ)‖ := lt_of_lt_of_le hμ_pos ha_ge
  have hb_pos : 0 < ‖(B : Mat2ℂ)‖ := lt_of_lt_of_le hμ_pos hb_ge
  have hα_pos : 0 < ‖⟪vB, uA⟫_ℂ‖ := lt_of_lt_of_le (by positivity) hα_ge
  have hbd := sl2_mul_norm_bounds A B huA hvA huB hvB hA hB
  have hlow_log : Real.log ‖(B : Mat2ℂ)‖ + Real.log ‖(A : Mat2ℂ)‖ + Real.log ‖⟪vB, uA⟫_ℂ‖ ≤
      Real.log ‖((B * A : SL2ℂ) : Mat2ℂ)‖ := by
    rw [← Real.log_mul hb_pos.ne' ha_pos.ne',
      ← Real.log_mul (mul_pos hb_pos ha_pos).ne' hα_pos.ne']
    exact Real.log_le_log (by positivity) hbd.1
  refine ⟨by linarith, ?_⟩
  have hinv_a : ‖(A : Mat2ℂ)‖⁻¹ ^ 4 ≤ μ⁻¹ ^ 4 :=
    pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ((inv_le_inv₀ ha_pos hμ_pos).mpr ha_ge) 4
  have hinv_b : ‖(B : Mat2ℂ)‖⁻¹ ^ 4 ≤ μ⁻¹ ^ 4 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hb_pos.le) ((inv_le_inv₀ hb_pos hμ_pos).mpr hb_ge) 4
  have hinv_ab : (‖(A : Mat2ℂ)‖ * ‖(B : Mat2ℂ)‖)⁻¹ ^ 4 ≤ μ⁻¹ ^ 4 := by
    have hμ_le_ab : μ ≤ ‖(A : Mat2ℂ)‖ * ‖(B : Mat2ℂ)‖ := by nlinarith
    exact pow_le_pow_left₀ (by positivity)
      ((inv_le_inv₀ (mul_pos ha_pos hb_pos) hμ_pos).mpr hμ_le_ab) 4
  have hα_sq : (1 / 9 : ℝ) * μ⁻¹ ≤ ‖⟪vB, uA⟫_ℂ‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hα_ge 2
    rw [mul_pow, ← Real.rpow_natCast (μ ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hμ_pos.le] at hsq
    norm_num at hsq
    rwa [Real.rpow_neg_one] at hsq
  have hratio_sq : ‖((B * A : SL2ℂ) : Mat2ℂ)‖ ^ 2 ≤
      (‖(B : Mat2ℂ)‖ * ‖(A : Mat2ℂ)‖ * ‖⟪vB, uA⟫_ℂ‖) ^ 2 * (1 + 27 * μ⁻¹ ^ 3) := by
    have hsum_le : ‖(A : Mat2ℂ)‖⁻¹ ^ 4 + ‖(B : Mat2ℂ)‖⁻¹ ^ 4 +
        (‖(A : Mat2ℂ)‖ * ‖(B : Mat2ℂ)‖)⁻¹ ^ 4 ≤ 27 * μ⁻¹ ^ 3 * ‖⟪vB, uA⟫_ℂ‖ ^ 2 := by
      have h1 : 3 * μ⁻¹ ^ 4 = 27 * μ⁻¹ ^ 3 * ((1 / 9 : ℝ) * μ⁻¹) := by ring
      have h2 := mul_le_mul_of_nonneg_left hα_sq (by positivity : 0 ≤ 27 * μ⁻¹ ^ 3)
      linarith
    calc ‖((B * A : SL2ℂ) : Mat2ℂ)‖ ^ 2
        ≤ (‖(B : Mat2ℂ)‖ * ‖(A : Mat2ℂ)‖) ^ 2 *
            (‖⟪vB, uA⟫_ℂ‖ ^ 2 + 27 * μ⁻¹ ^ 3 * ‖⟪vB, uA⟫_ℂ‖ ^ 2) :=
          hbd.2.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
      _ = (‖(B : Mat2ℂ)‖ * ‖(A : Mat2ℂ)‖ * ‖⟪vB, uA⟫_ℂ‖) ^ 2 * (1 + 27 * μ⁻¹ ^ 3) := by ring
  have hlog2 : 2 * (Real.log ‖((B * A : SL2ℂ) : Mat2ℂ)‖ - Real.log ‖(B : Mat2ℂ)‖ -
      Real.log ‖(A : Mat2ℂ)‖ - Real.log ‖⟪vB, uA⟫_ℂ‖) ≤ Real.log (1 + 27 * μ⁻¹ ^ 3) := by
    have hpos1 : 0 < ‖((B * A : SL2ℂ) : Mat2ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe (B * A))
    have hlog_le := Real.log_le_log (pow_pos hpos1 2) hratio_sq
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (mul_pos hb_pos ha_pos).ne' hα_pos.ne',
      Real.log_mul hb_pos.ne' ha_pos.ne'] at hlog_le
    push_cast at hlog_le
    linarith
  have hlog_lin : Real.log (1 + 27 * μ⁻¹ ^ 3) ≤ 27 * μ⁻¹ ^ 3 := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 27 * μ⁻¹ ^ 3)
    linarith
  have h27 : 27 * μ⁻¹ ^ 3 ≤ 2 / μ := by
    have h1 : 27 * μ⁻¹ ^ 3 = 27 / μ ^ 3 := by rw [inv_pow, div_eq_mul_inv]
    rw [h1, div_le_div_iff₀ (pow_pos hμ_pos 3) hμ_pos]
    have hμ2 : 256 ≤ μ ^ 2 := by nlinarith
    nlinarith
  have h2div : 2 / μ = 2 * (1 / μ) := by ring
  linarith

private lemma avalanche_angle_perturbation {μ : ℝ} (hμ : 16 ≤ μ) {u uP v : Vec2}
    (hu : ‖u‖ = 1) (huP : ‖uP‖ = 1) (hv : ‖v‖ = 1)
    (hα_lb : (1 / Real.sqrt 2) * μ ^ (-(1 / 2 : ℝ)) ≤ ‖⟪v, u⟫_ℂ‖)
    (hc2_le : ‖⟪WithLp.toLp 2 ![-(starRingEnd ℂ (u 1)), starRingEnd ℂ (u 0)], uP⟫_ℂ‖ ≤
      3 * μ ^ (-(3 / 2 : ℝ))) :
    (1 / 3 : ℝ) * μ ^ (-(1 / 2 : ℝ)) ≤ ‖⟪v, uP⟫_ℂ‖ ∧
      |Real.log ‖⟪v, uP⟫_ℂ‖ - Real.log ‖⟪v, u⟫_ℂ‖| ≤ 12 / μ := by
  have hμ_pos : 0 < μ := by linarith
  have hμ_sqrt_pos : 0 < μ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hμ_pos _
  let u2 : Vec2 := WithLp.toLp 2 ![-(starRingEnd ℂ (u 1)), starRingEnd ℂ (u 0)]
  set α : ℝ := ‖⟪v, u⟫_ℂ‖
  set αt : ℝ := ‖⟪v, uP⟫_ℂ‖
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lb
  have hdecomp : uP = ⟪u, uP⟫_ℂ • u + ⟪u2, uP⟫_ℂ • u2 := by
    have h1 : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := by rw [← norm_sq_vec2, hu, one_pow]
    have hc : starRingEnd ℂ (u 0) * u 0 + starRingEnd ℂ (u 1) * u 1 = 1 := by
      rw [mul_comm _ (u 0), Complex.mul_conj, mul_comm _ (u 1), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← Complex.ofReal_add, h1,
        Complex.ofReal_one]
    ext i
    fin_cases i
    · change uP 0 = (⟪u, uP⟫_ℂ • u + ⟪u2, uP⟫_ℂ • u2) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_vec2, u2,
        Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, starRingEnd_self_apply]
      linear_combination -(uP 0) * hc
    · change uP 1 = (⟪u, uP⟫_ℂ • u + ⟪u2, uP⟫_ℂ • u2) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_vec2, u2,
        Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, starRingEnd_self_apply]
      linear_combination -(uP 1) * hc
  set c₁ : ℂ := ⟪u, uP⟫_ℂ
  set c₂ : ℂ := ⟪u2, uP⟫_ℂ
  have hu2_norm : ‖u2‖ = 1 := by
    have hsq : ‖u2‖ ^ 2 = 1 := by
      rw [norm_sq_vec2]
      have h0 : ‖u2 0‖ = ‖u 1‖ := by simp [u2]
      have h1 : ‖u2 1‖ = ‖u 0‖ := by simp [u2]
      rw [h0, h1, add_comm, ← norm_sq_vec2, hu, one_pow]
    nlinarith [norm_nonneg u2]
  have hc_pyth : ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 = 1 := by
    have hdot : ⟪uP, uP⟫_ℂ = 1 := by rw [inner_self_vec2, huP, one_pow, Complex.ofReal_one]
    have hcol : ⟪u, u2⟫_ℂ = 0 := by rw [inner_vec2]; simp [u2]; ring
    have hinner : ⟪uP, uP⟫_ℂ = ((‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [hdecomp]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
        inner_smul_right, inner_smul_left, inner_smul_right, hcol,
        show ⟪u2, u⟫_ℂ = 0 by rw [← inner_conj_symm, hcol, map_zero],
        inner_self_vec2, inner_self_vec2, hu, hu2_norm]
      simp only [mul_zero, add_zero, zero_add, one_pow, Complex.ofReal_one, mul_one]
      rw [mul_comm (starRingEnd ℂ c₁) c₁, Complex.mul_conj,
        mul_comm (starRingEnd ℂ c₂) c₂, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← Complex.ofReal_add]
    rw [hinner] at hdot
    exact Complex.ofReal_injective hdot
  have hα_le1 : α ≤ 1 := by
    calc α = ‖⟪v, u⟫_ℂ‖ := rfl
      _ ≤ ‖v‖ * ‖u‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hv, hu, mul_one]
  have hdiff_α : |αt - α| ≤ 4 * μ ^ (-(3 / 2 : ℝ)) := by
    have hlin : ⟪v, uP⟫_ℂ = c₁ * ⟪v, u⟫_ℂ + c₂ * ⟪v, u2⟫_ℂ := by
      conv_lhs => rw [hdecomp]
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 : |αt - ‖c₁‖ * α| ≤ ‖c₂‖ := by
      have hle2 : ‖⟪v, u2⟫_ℂ‖ ≤ 1 := by
        calc ‖⟪v, u2⟫_ℂ‖ ≤ ‖v‖ * ‖u2‖ := norm_inner_le_norm _ _
          _ = 1 := by rw [hv, hu2_norm, mul_one]
      have htri1 : αt ≤ ‖c₁‖ * α + ‖c₂‖ := by
        dsimp only [αt]
        rw [hlin]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        nlinarith [norm_nonneg c₂]
      have htri2 : ‖c₁‖ * α ≤ αt + ‖c₂‖ := by
        have hsub : c₁ * ⟪v, u⟫_ℂ = ⟪v, uP⟫_ℂ - c₂ * ⟪v, u2⟫_ℂ := by linear_combination -hlin
        have hn : ‖c₁‖ * α = ‖c₁ * ⟪v, u⟫_ℂ‖ := (norm_mul _ _).symm
        rw [hn, hsub]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        nlinarith [norm_nonneg c₂]
      rw [abs_le]; constructor <;> linarith
    have hc1_diff : 0 ≤ 1 - ‖c₁‖ ∧ 1 - ‖c₁‖ ≤ ‖c₂‖ ^ 2 := by
      have hc1_le1 : ‖c₁‖ ≤ 1 := by nlinarith [sq_nonneg ‖c₂‖, norm_nonneg c₁]
      constructor <;> nlinarith [norm_nonneg c₁]
    have hc2_sq_le : ‖c₂‖ ^ 2 ≤ μ ^ (-(3 / 2 : ℝ)) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg c₂) hc2_le 2
      rw [mul_pow, ← Real.rpow_natCast (μ ^ (-(3 / 2 : ℝ))) 2,
        ← Real.rpow_mul hμ_pos.le,
        show -(3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -(3 : ℝ) by norm_num] at hsq
      have h9 : 9 * μ ^ (-(3 : ℝ)) ≤ μ ^ (-(3 / 2 : ℝ)) := by
        have hsplit : μ ^ (-(3 : ℝ)) = μ ^ (-(3 / 2 : ℝ)) * μ ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add hμ_pos]; congr 1; norm_num
        rw [hsplit]
        have hle : 9 * μ ^ (-(3 / 2 : ℝ)) ≤ 1 := by
          have hsq9 : (9 * μ ^ (-(3 / 2 : ℝ))) ^ 2 ≤ 1 ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast (μ ^ (-(3 / 2 : ℝ))) 2,
              ← Real.rpow_mul hμ_pos.le,
              show -(3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
              Real.rpow_neg hμ_pos.le, Real.rpow_natCast,
              mul_inv_le_iff₀ (pow_pos hμ_pos 3)]
            have hμ2 : 256 ≤ μ ^ 2 := by nlinarith
            have hμ3 : 4096 ≤ μ ^ 3 := by nlinarith
            nlinarith
          exact le_of_sq_le_sq hsq9 zero_le_one
        nlinarith [Real.rpow_pos_of_pos hμ_pos (-(3 / 2 : ℝ))]
      linarith
    have h2 : |(‖c₁‖ * α) - α| ≤ μ ^ (-(3 / 2 : ℝ)) := by
      rw [show ‖c₁‖ * α - α = -((1 - ‖c₁‖) * α) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg hc1_diff.1 hα_pos.le)]
      nlinarith
    have htri := abs_add_le (αt - ‖c₁‖ * α) (‖c₁‖ * α - α)
    rw [show (αt - ‖c₁‖ * α) + (‖c₁‖ * α - α) = αt - α by ring] at htri
    linarith
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
    have : (Real.sqrt 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    exact le_of_sq_le_sq this (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hratio_diff : |αt / α - 1| ≤ 6 / μ := by
    rw [show αt / α - 1 = (αt - α) / α by field_simp [hα_pos.ne'], abs_div,
      abs_of_pos hα_pos, div_le_iff₀ hα_pos]
    have hr : μ ^ (-(3 / 2 : ℝ)) = μ ^ (-(1 / 2 : ℝ)) / μ := by
      symm
      rw [div_eq_mul_inv, ← Real.rpow_neg_one μ, ← Real.rpow_add hμ_pos]
      congr 1; norm_num
    have h4sqrt2 : 4 ≤ 6 * (1 / Real.sqrt 2) := by
      rw [one_div, ← div_eq_mul_inv, le_div_iff₀ hsqrt2_pos]; linarith
    calc |αt - α| ≤ 4 * (μ ^ (-(1 / 2 : ℝ)) / μ) := hr ▸ hdiff_α
      _ ≤ (6 * (1 / Real.sqrt 2)) * (μ ^ (-(1 / 2 : ℝ)) / μ) :=
        mul_le_mul_of_nonneg_right h4sqrt2 (by positivity)
      _ = (6 / μ) * ((1 / Real.sqrt 2) * μ ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ (6 / μ) * α := mul_le_mul_of_nonneg_left hα_lb (by positivity)
  have h6μ : 6 / μ ≤ 1 / 2 := by rw [div_le_div_iff₀ hμ_pos two_pos]; linarith
  have hαt_lb : (1 / 3 : ℝ) * μ ^ (-(1 / 2 : ℝ)) ≤ αt := by
    have hhalf : 1 / 2 ≤ αt / α := by linarith [(abs_le.mp hratio_diff).1]
    have h1 : (1 / 2 : ℝ) * α ≤ αt := by
      have := mul_le_mul_of_nonneg_right hhalf hα_pos.le
      rwa [div_mul_cancel₀ _ hα_pos.ne'] at this
    have h2 : (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) * (1 / Real.sqrt 2) := by
      rw [one_div_mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    calc (1 / 3 : ℝ) * μ ^ (-(1 / 2 : ℝ))
        ≤ ((1 / 2 : ℝ) * (1 / Real.sqrt 2)) * μ ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 hμ_sqrt_pos.le
      _ = (1 / 2 : ℝ) * ((1 / Real.sqrt 2) * μ ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ (1 / 2 : ℝ) * α := mul_le_mul_of_nonneg_left hα_lb (by norm_num)
      _ ≤ αt := h1
  have hαt_pos : 0 < αt := lt_of_lt_of_le (by positivity) hαt_lb
  refine ⟨hαt_lb, ?_⟩
  rw [← Real.log_div hαt_pos.ne' hα_pos.ne']
  have := log_div_near_one_le (δ := 6 / μ) (by positivity) h6μ hratio_diff
  have h12 : 12 / μ = 2 * (6 / μ) := by ring
  linarith

/-- **Goldstein–Schlag Avalanche Principle**: for any sequence $A_0, \dots, A_{n-1} \in
\mathrm{SL}(2, \mathbb{C})$ ($n \ge 2$) and $\mu \ge 16$ satisfying $\|A_i\| \ge \mu$ and
$\log \|A_{i+1} A_i\| \ge \log \|A_{i+1}\| + \log \|A_i\| - \frac{1}{2} \log \mu$,
$$\left| \log \|A_{n-1} \cdots A_0\| + \sum_{k=1}^{n-2} \log \|A_k\| -
  \sum_{k=0}^{n-2} \log \|A_{k+1} A_k\| \right| \le \frac{14(n - 1)}{\mu}.$$ -/
theorem bja_avalanche_principle {A : ℕ → SL2ℂ} {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} (hμ : 16 ≤ μ)
    (hnorm : ∀ i < n, μ ≤ ‖(A i : Mat2ℂ)‖)
    (hangle : ∀ i < n - 1,
      Real.log ‖(A (i + 1) : Mat2ℂ)‖ + Real.log ‖(A i : Mat2ℂ)‖ - (1 / 2) * Real.log μ ≤
        Real.log ‖((A (i + 1) * A i : SL2ℂ) : Mat2ℂ)‖) :
    |Real.log ‖(matPrefixProd A n : Mat2ℂ)‖ +
        (∑ k ∈ Finset.Ico 1 (n - 1), Real.log ‖(A k : Mat2ℂ)‖) -
        (∑ k ∈ Finset.range (n - 1), Real.log ‖((A (k + 1) * A k : SL2ℂ) : Mat2ℂ)‖)| ≤
      14 * ((n - 1 : ℕ) : ℝ) / μ := by
  have hμ_pos : 0 < μ := by linarith
  have hμ_sqrt_pos : 0 < μ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hμ_pos _
  choose uA vA huA hvA hsvdA using fun i ↦ exists_svd_sl2 (A i)
  choose uP vP huP hvP hsvdP using fun k ↦ exists_svd_sl2 (matPrefixProd A k)
  have hα_ge : ∀ i < n - 1, (1 / Real.sqrt 2) * μ ^ (-(1 / 2 : ℝ)) ≤ ‖⟪vA (i + 1), uA i⟫_ℂ‖ := by
    intro i hi
    have ha_ge : μ ≤ ‖(A i : Mat2ℂ)‖ := hnorm i (by omega)
    have hb_ge : μ ≤ ‖(A (i + 1) : Mat2ℂ)‖ := hnorm (i + 1) (by omega)
    have ha_pos : 0 < ‖(A i : Mat2ℂ)‖ := lt_of_lt_of_le hμ_pos ha_ge
    have hb_pos : 0 < ‖(A (i + 1) : Mat2ℂ)‖ := lt_of_lt_of_le hμ_pos hb_ge
    have hmul_ge : ‖(A (i + 1) : Mat2ℂ)‖ * ‖(A i : Mat2ℂ)‖ * μ ^ (-(1 / 2 : ℝ)) ≤
        ‖((A (i + 1) * A i : SL2ℂ) : Mat2ℂ)‖ := by
      have hlog_lhs : Real.log (‖(A (i + 1) : Mat2ℂ)‖ * ‖(A i : Mat2ℂ)‖ * μ ^ (-(1 / 2 : ℝ))) =
          Real.log ‖(A (i + 1) : Mat2ℂ)‖ + Real.log ‖(A i : Mat2ℂ)‖ - (1 / 2) * Real.log μ := by
        rw [Real.log_mul (mul_pos hb_pos ha_pos).ne' hμ_sqrt_pos.ne',
          Real.log_mul hb_pos.ne' ha_pos.ne', Real.log_rpow hμ_pos]
        ring
      have hpos_r : 0 < ‖((A (i + 1) * A i : SL2ℂ) : Mat2ℂ)‖ :=
        lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
      exact (Real.log_le_log_iff (by positivity) hpos_r).mp (hlog_lhs.symm ▸ hangle i hi)
    have hbd := sl2_mul_norm_bounds (A i) (A (i + 1)) (huA i) (hvA i) (huA (i + 1)) (hvA (i + 1))
      (hsvdA i) (hsvdA (i + 1))
    have hsq_low := pow_le_pow_left₀ (by positivity) hmul_ge 2
    have hsq_all := hsq_low.trans hbd.2
    rw [mul_pow, ← Real.rpow_natCast (μ ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hμ_pos.le,
      show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one] at hsq_all
    have hba_pos : 0 < (‖(A (i + 1) : Mat2ℂ)‖ * ‖(A i : Mat2ℂ)‖) ^ 2 := by positivity
    have hμ_le : μ⁻¹ ≤ ‖⟪vA (i + 1), uA i⟫_ℂ‖ ^ 2 + ‖(A i : Mat2ℂ)‖⁻¹ ^ 4 +
        ‖(A (i + 1) : Mat2ℂ)‖⁻¹ ^ 4 + (‖(A i : Mat2ℂ)‖ * ‖(A (i + 1) : Mat2ℂ)‖)⁻¹ ^ 4 :=
      le_of_mul_le_mul_left hsq_all hba_pos
    have hinv_a : ‖(A i : Mat2ℂ)‖⁻¹ ^ 4 ≤ μ⁻¹ ^ 4 :=
      pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ((inv_le_inv₀ ha_pos hμ_pos).mpr ha_ge) 4
    have hinv_b : ‖(A (i + 1) : Mat2ℂ)‖⁻¹ ^ 4 ≤ μ⁻¹ ^ 4 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hb_pos.le) ((inv_le_inv₀ hb_pos hμ_pos).mpr hb_ge) 4
    have hinv_ab : (‖(A i : Mat2ℂ)‖ * ‖(A (i + 1) : Mat2ℂ)‖)⁻¹ ^ 4 ≤ μ⁻¹ ^ 4 := by
      have : μ ≤ ‖(A i : Mat2ℂ)‖ * ‖(A (i + 1) : Mat2ℂ)‖ := by nlinarith
      exact pow_le_pow_left₀ (by positivity)
        ((inv_le_inv₀ (mul_pos ha_pos hb_pos) hμ_pos).mpr this) 4
    have h3 : 3 * μ⁻¹ ^ 4 ≤ (1 / 2 : ℝ) * μ⁻¹ := by
      rw [inv_pow, ← div_eq_mul_inv, show (1 / 2 : ℝ) * μ⁻¹ = 1 / (2 * μ) by ring,
        div_le_div_iff₀ (pow_pos hμ_pos 4) (by positivity)]
      have hμ2 : 256 ≤ μ ^ 2 := by nlinarith
      have hμ3 : 4096 ≤ μ ^ 3 := by nlinarith
      nlinarith
    have hα_sq : (1 / 2 : ℝ) * μ⁻¹ ≤ ‖⟪vA (i + 1), uA i⟫_ℂ‖ ^ 2 := by linarith
    have hsq_eq : ((1 / Real.sqrt 2) * μ ^ (-(1 / 2 : ℝ))) ^ 2 = (1 / 2 : ℝ) * μ⁻¹ := by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast (μ ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hμ_pos.le]
      norm_num
      rw [Real.rpow_neg_one]
    exact le_of_sq_le_sq (hsq_eq.symm ▸ hα_sq) (norm_nonneg _)
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      μ ≤ ‖(matPrefixProd A k : Mat2ℂ)‖ ∧
      (∀ (hk2 : 2 ≤ k),
        (1 / 3 : ℝ) * μ ^ (-(1 / 2 : ℝ)) * ‖(A (k - 1) : Mat2ℂ)‖ *
          ‖(matPrefixProd A (k - 1) : Mat2ℂ)‖ ≤ ‖(matPrefixProd A k : Mat2ℂ)‖) ∧
      |Real.log ‖(matPrefixProd A k : Mat2ℂ)‖ +
          (∑ j ∈ Finset.Ico 1 (k - 1), Real.log ‖(A j : Mat2ℂ)‖) -
          (∑ j ∈ Finset.range (k - 1), Real.log ‖((A (j + 1) * A j : SL2ℂ) : Mat2ℂ)‖) -
          (if k = 1 then Real.log ‖(A 0 : Mat2ℂ)‖ else 0)| ≤
        14 * ((k - 1 : ℕ) : ℝ) / μ := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · refine ⟨?_, fun h ↦ by omega, ?_⟩
        · simpa [matPrefixProd_succ, matPrefixProd_zero] using hnorm 0 (by omega)
        · simp [matPrefixProd_succ, matPrefixProd_zero]
      · have hm1 : 1 ≤ m := by omega
        obtain ⟨hPm_ge, hPm_step, hPm_err⟩ := ih hm1 (by omega)
        have hAm1_ge : μ ≤ ‖(A (m - 1) : Mat2ℂ)‖ := hnorm (m - 1) (by omega)
        have hAm_ge : μ ≤ ‖(A m : Mat2ℂ)‖ := hnorm m (by omega)
        let u2 : Vec2 :=
          WithLp.toLp 2 ![-(starRingEnd ℂ (uA (m - 1) 1)), starRingEnd ℂ (uA (m - 1) 0)]
        have hc2_le : ‖⟪u2, uP m⟫_ℂ‖ ≤ 3 * μ ^ (-(3 / 2 : ℝ)) := by
          rcases eq_or_lt_of_le hm1 with rfl | hm2
          · have hP1 : matPrefixProd A 1 = A 0 := by
              simp [matPrefixProd_succ, matPrefixProd_zero]
            have halign := sl2_left_singular_align 1 (A 0) (huA 0) (hvA 0) (huP 1) (hvP 1)
              (hsvdA 0) (by simpa [hP1] using hsvdP 1)
            have h1_norm : ‖((1 : SL2ℂ) : Mat2ℂ)‖ = 1 := by
              rw [Matrix.SpecialLinearGroup.coe_one,
                ← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) 1]
              have hid : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (1 : Mat2ℂ) =
                  ContinuousLinearMap.id ℂ Vec2 := by
                ext v i; simp
              rw [hid, ContinuousLinearMap.norm_id]
            rw [h1_norm, mul_one] at halign
            refine halign.trans ?_
            have hA0_pos : 0 < ‖(A 0 : Mat2ℂ)‖ := lt_of_lt_of_le hμ_pos (hnorm 0 (by omega))
            have h1 : 1 / (‖(A 0 : Mat2ℂ)‖ * ‖(A 0 : Mat2ℂ)‖) ≤ μ⁻¹ ^ 2 := by
              rw [inv_pow, one_div]
              exact (inv_le_inv₀ (mul_pos hA0_pos hA0_pos) (pow_pos hμ_pos 2)).mpr
                (by nlinarith [hnorm 0 (by omega)])
            have h2 : μ⁻¹ ^ 2 ≤ 3 * μ ^ (-(3 / 2 : ℝ)) := by
              have hr : μ ^ (-(3 / 2 : ℝ)) = μ ^ (-(1 / 2 : ℝ)) * μ⁻¹ := by
                rw [← Real.rpow_neg_one μ, ← Real.rpow_add hμ_pos]; congr 1; norm_num
              rw [hr, sq]
              have hinv_le : μ⁻¹ ≤ 3 * μ ^ (-(1 / 2 : ℝ)) := by
                have hsq : (μ⁻¹) ^ 2 ≤ (3 * μ ^ (-(1 / 2 : ℝ))) ^ 2 := by
                  rw [mul_pow, ← Real.rpow_natCast (μ ^ (-(1 / 2 : ℝ))) 2,
                    ← Real.rpow_mul hμ_pos.le,
                    show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
                  rw [inv_pow, ← one_div, ← one_div, mul_one_div,
                    div_le_div_iff₀ (pow_pos hμ_pos 2) hμ_pos]
                  nlinarith
                exact le_of_sq_le_sq hsq (by positivity)
              have := mul_le_mul_of_nonneg_right hinv_le (inv_nonneg.mpr hμ_pos.le)
              linarith
            exact h1.trans h2
          · have hm_eq : m = (m - 1) + 1 := by omega
            have hPeq : matPrefixProd A m = A (m - 1) * matPrefixProd A (m - 1) := by
              conv_lhs => rw [hm_eq, matPrefixProd_succ]
            have halign := sl2_left_singular_align (matPrefixProd A (m - 1)) (A (m - 1))
              (huA (m - 1)) (hvA (m - 1)) (huP m) (hvP m) (hsvdA (m - 1))
              (hPeq ▸ hsvdP m)
            have hstep := hPm_step hm2
            have hPm1_pos : 0 < ‖(matPrefixProd A (m - 1) : Mat2ℂ)‖ :=
              lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
            have hAm1_pos : 0 < ‖(A (m - 1) : Mat2ℂ)‖ := lt_of_lt_of_le hμ_pos hAm1_ge
            have hPm_pos : 0 < ‖(matPrefixProd A m : Mat2ℂ)‖ := lt_of_lt_of_le hμ_pos hPm_ge
            refine halign.trans ?_
            rw [← hPeq, div_le_iff₀ (mul_pos hAm1_pos hPm_pos)]
            have hpow : 3 * μ ^ (-(3 / 2 : ℝ)) * ((1 / 3 : ℝ) * μ ^ (-(1 / 2 : ℝ))) =
                μ⁻¹ ^ 2 := by
              have : μ ^ (-(3 / 2 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) = μ ^ (-(2 : ℝ)) := by
                rw [← Real.rpow_add hμ_pos]; congr 1; norm_num
              calc _ = (μ ^ (-(3 / 2 : ℝ)) * μ ^ (-(1 / 2 : ℝ))) := by ring
                _ = μ ^ (-(2 : ℝ)) := this
                _ = μ⁻¹ ^ 2 := by
                  rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hμ_pos.le,
                    Real.rpow_natCast, inv_pow]
            have h1 : ‖(matPrefixProd A (m - 1) : Mat2ℂ)‖ ≤
                μ⁻¹ ^ 2 * (‖(A (m - 1) : Mat2ℂ)‖ ^ 2 * ‖(matPrefixProd A (m - 1) : Mat2ℂ)‖) := by
              have hμ2 : 1 ≤ μ⁻¹ ^ 2 * ‖(A (m - 1) : Mat2ℂ)‖ ^ 2 := by
                rw [inv_pow, inv_mul_eq_div, one_le_div (pow_pos hμ_pos 2)]
                exact pow_le_pow_left₀ hμ_pos.le hAm1_ge 2
              nlinarith
            have h2 : μ⁻¹ ^ 2 * (‖(A (m - 1) : Mat2ℂ)‖ ^ 2 *
                  ‖(matPrefixProd A (m - 1) : Mat2ℂ)‖) ≤
                3 * μ ^ (-(3 / 2 : ℝ)) * (‖(A (m - 1) : Mat2ℂ)‖ *
                  ‖(matPrefixProd A m : Mat2ℂ)‖) := by
              rw [← hpow]
              have hmul := mul_le_mul_of_nonneg_left hstep
                (mul_nonneg (by positivity : 0 ≤ 3 * μ ^ (-(3 / 2 : ℝ))) hAm1_pos.le)
              linarith
            exact h1.trans h2
        set α : ℝ := ‖⟪vA m, uA (m - 1)⟫_ℂ‖
        set αt : ℝ := ‖⟪vA m, uP m⟫_ℂ‖
        have hα_lb : (1 / Real.sqrt 2) * μ ^ (-(1 / 2 : ℝ)) ≤ α := by
          have := hα_ge (m - 1) (by omega)
          rwa [show m - 1 + 1 = m by omega] at this
        obtain ⟨hαt_lb, hlog_ratio⟩ := avalanche_angle_perturbation hμ (huA (m - 1)) (huP m)
          (hvA m) hα_lb hc2_le
        have hPm1_step : (1 / 3 : ℝ) * μ ^ (-(1 / 2 : ℝ)) * ‖(A m : Mat2ℂ)‖ *
            ‖(matPrefixProd A m : Mat2ℂ)‖ ≤ ‖(matPrefixProd A (m + 1) : Mat2ℂ)‖ := by
          rw [matPrefixProd_succ]
          have hbd := (sl2_mul_norm_bounds (matPrefixProd A m) (A m) (huP m) (hvP m) (huA m)
            (hvA m) (hsvdP m) (hsvdA m)).1
          calc (1 / 3 : ℝ) * μ ^ (-(1 / 2 : ℝ)) * ‖(A m : Mat2ℂ)‖ *
                ‖(matPrefixProd A m : Mat2ℂ)‖
              = ‖(A m : Mat2ℂ)‖ * ‖(matPrefixProd A m : Mat2ℂ)‖ *
                  ((1 / 3 : ℝ) * μ ^ (-(1 / 2 : ℝ))) := by ring
            _ ≤ ‖(A m : Mat2ℂ)‖ * ‖(matPrefixProd A m : Mat2ℂ)‖ * αt :=
                mul_le_mul_of_nonneg_left hαt_lb (by positivity)
            _ ≤ ‖((A m * matPrefixProd A m : SL2ℂ) : Mat2ℂ)‖ := hbd
        have hPm1_ge : μ ≤ ‖(matPrefixProd A (m + 1) : Mat2ℂ)‖ := by
          have h1 : (1 / 3 : ℝ) * μ ^ (-(1 / 2 : ℝ)) * μ * μ ≤
              ‖(matPrefixProd A (m + 1) : Mat2ℂ)‖ := by
            refine le_trans ?_ hPm1_step
            have h1' := mul_le_mul_of_nonneg_left hAm_ge (by positivity :
              0 ≤ (1 / 3 : ℝ) * μ ^ (-(1 / 2 : ℝ)))
            exact mul_le_mul h1' hPm_ge hμ_pos.le (by positivity)
          have h2 : μ ≤ (1 / 3 : ℝ) * μ ^ (-(1 / 2 : ℝ)) * μ * μ := by
            have hsq : μ ^ 2 ≤ ((1 / 3 : ℝ) * μ ^ (-(1 / 2 : ℝ)) * μ * μ) ^ 2 := by
              rw [show (1 / 3 : ℝ) * μ ^ (-(1 / 2 : ℝ)) * μ * μ =
                  (1 / 3 : ℝ) * (μ ^ (-(1 / 2 : ℝ)) * μ ^ 2) by ring, mul_pow, mul_pow,
                ← Real.rpow_natCast (μ ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hμ_pos.le,
                show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
              have : (1 / 3 : ℝ) ^ 2 * (μ⁻¹ * (μ ^ 2) ^ 2) = (1 / 9 : ℝ) * μ ^ 3 := by
                field_simp [hμ_pos.ne']; ring
              rw [this]; nlinarith
            exact le_of_sq_le_sq hsq (by positivity)
          exact h2.trans h1
        have hlog_P := log_mul_sl2_approx (matPrefixProd A m) (A m) hμ (huP m) (hvP m) (huA m)
          (hvA m) (hsvdP m) (hsvdA m) hPm_ge hAm_ge hαt_lb
        have hα_ge3 : (1 / 3 : ℝ) * μ ^ (-(1 / 2 : ℝ)) ≤ α := by
          have h13 : (1 / 3 : ℝ) ≤ 1 / Real.sqrt 2 := by
            have hsq2 : Real.sqrt 2 ≤ 3 := by
              have : (Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by
                rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
              exact le_of_sq_le_sq this (by norm_num)
            exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr two_pos) hsq2
          exact (mul_le_mul_of_nonneg_right h13 hμ_sqrt_pos.le).trans hα_lb
        have hlog_AA := log_mul_sl2_approx (A (m - 1)) (A m) hμ (huA (m - 1)) (hvA (m - 1))
          (huA m) (hvA m) (hsvdA (m - 1)) (hsvdA m) hAm1_ge hAm_ge hα_ge3
        have hstep_diff :
            |(Real.log ‖(matPrefixProd A (m + 1) : Mat2ℂ)‖ -
                Real.log ‖(matPrefixProd A m : Mat2ℂ)‖) -
              (Real.log ‖((A m * A (m - 1) : SL2ℂ) : Mat2ℂ)‖ -
                Real.log ‖(A (m - 1) : Mat2ℂ)‖)| ≤ 14 / μ := by
          rw [matPrefixProd_succ]
          set e1 : ℝ := Real.log ‖((A m * matPrefixProd A m : SL2ℂ) : Mat2ℂ)‖ -
            Real.log ‖(A m : Mat2ℂ)‖ - Real.log ‖(matPrefixProd A m : Mat2ℂ)‖ - Real.log αt
          set e2 : ℝ := Real.log ‖((A m * A (m - 1) : SL2ℂ) : Mat2ℂ)‖ -
            Real.log ‖(A m : Mat2ℂ)‖ - Real.log ‖(A (m - 1) : Mat2ℂ)‖ - Real.log α
          have hid : (Real.log ‖((A m * matPrefixProd A m : SL2ℂ) : Mat2ℂ)‖ -
                Real.log ‖(matPrefixProd A m : Mat2ℂ)‖) -
              (Real.log ‖((A m * A (m - 1) : SL2ℂ) : Mat2ℂ)‖ -
                Real.log ‖(A (m - 1) : Mat2ℂ)‖) =
              (e1 - e2) + (Real.log αt - Real.log α) := by dsimp [e1, e2]; ring
          rw [hid]
          have he12 : |e1 - e2| ≤ 1 / μ := by
            rw [abs_le]; constructor <;> linarith [hlog_P.1, hlog_P.2, hlog_AA.1, hlog_AA.2]
          have h14 : 1 / μ + 12 / μ ≤ 14 / μ := by rw [← add_div]; gcongr; norm_num
          exact (abs_add_le _ _).trans (by linarith)
        refine ⟨hPm1_ge, fun _ ↦ by simpa using hPm1_step, ?_⟩
        have hm1_ne : m + 1 ≠ 1 := by omega
        simp only [hm1_ne, ↓reduceIte, sub_zero, Nat.add_sub_cancel]
        have hsum_range : ∑ j ∈ Finset.range m, Real.log ‖((A (j + 1) * A j : SL2ℂ) : Mat2ℂ)‖ =
            (∑ j ∈ Finset.range (m - 1), Real.log ‖((A (j + 1) * A j : SL2ℂ) : Mat2ℂ)‖) +
              Real.log ‖((A m * A (m - 1) : SL2ℂ) : Mat2ℂ)‖ := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ,
            show m - 1 + 1 = m by omega]
        have hsum_ico : (∑ j ∈ Finset.Ico 1 m, Real.log ‖(A j : Mat2ℂ)‖) =
            (∑ j ∈ Finset.Ico 1 (m - 1), Real.log ‖(A j : Mat2ℂ)‖) +
              if m = 1 then 0 else Real.log ‖(A (m - 1) : Mat2ℂ)‖ := by
          by_cases hm_eq1 : m = 1
          · subst hm_eq1; simp
          · simp only [hm_eq1, ↓reduceIte]
            have hlt : 1 ≤ m - 1 := by omega
            have hdisj : Finset.Ico 1 m = insert (m - 1) (Finset.Ico 1 (m - 1)) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hdisj, Finset.sum_insert (by simp [Finset.mem_Ico]), add_comm]
        rw [hsum_range, hsum_ico]
        have htel : Real.log ‖(matPrefixProd A (m + 1) : Mat2ℂ)‖ +
              ((∑ j ∈ Finset.Ico 1 (m - 1), Real.log ‖(A j : Mat2ℂ)‖) +
                if m = 1 then 0 else Real.log ‖(A (m - 1) : Mat2ℂ)‖) -
              ((∑ j ∈ Finset.range (m - 1), Real.log ‖((A (j + 1) * A j : SL2ℂ) : Mat2ℂ)‖) +
                Real.log ‖((A m * A (m - 1) : SL2ℂ) : Mat2ℂ)‖) =
            (Real.log ‖(matPrefixProd A m : Mat2ℂ)‖ +
              (∑ j ∈ Finset.Ico 1 (m - 1), Real.log ‖(A j : Mat2ℂ)‖) -
              (∑ j ∈ Finset.range (m - 1), Real.log ‖((A (j + 1) * A j : SL2ℂ) : Mat2ℂ)‖) -
              (if m = 1 then Real.log ‖(A 0 : Mat2ℂ)‖ else 0)) +
            ((Real.log ‖(matPrefixProd A (m + 1) : Mat2ℂ)‖ -
                Real.log ‖(matPrefixProd A m : Mat2ℂ)‖) -
              (Real.log ‖((A m * A (m - 1) : SL2ℂ) : Mat2ℂ)‖ -
                Real.log ‖(A (m - 1) : Mat2ℂ)‖)) := by
          split_ifs with h
          · subst h; simp; ring
          · ring
        rw [htel]
        have hcast : 14 * ((m - 1 : ℕ) : ℝ) / μ + 14 / μ = 14 * (m : ℝ) / μ := by
          have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
            rw [Nat.cast_sub hm1, Nat.cast_one]; ring
          rw [← add_div, ← mul_add_one, this]
        exact (abs_add_le _ _).trans (by linarith [hPm_err, hstep_diff, hcast])
  have hfin := (hind n (by omega) le_rfl).2.2
  have hn1 : n ≠ 1 := by omega
  simpa [hn1] using hfin

end

end Dynamics
