module

public import PaperLib.Probability.SpikedSampleCovariance.BilinearMoments

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Bilinear Companion Resolvent Mean Bound

This module establishes the shared column-level helpers and the quantitative `O(n^{-1/2})` mean
bound (`bilinear_compRes_mean_bound`) for the `r × r` bilinear companion resolvent of spiked
sample covariance matrices.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Section 1: Shared column-level helpers for bilinear companion resolvents -/

section BilinearHelpers

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω)
    (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) P) (hg2 : Integrable (fun ω ↦ (g ω) ^ 2) P)
    (hfg : Integrable (fun ω ↦ f ω * g ω) P) :
    ∫ ω, f ω * g ω ∂P ≤
      Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂P) := by
  set a := ∫ ω, (f ω) ^ 2 ∂P
  set b := ∫ ω, (g ω) ^ 2 ∂P
  set d := ∫ ω, f ω * g ω ∂P
  have ha : 0 ≤ a := integral_nonneg fun ω ↦ sq_nonneg (f ω)
  have hb : 0 ≤ b := integral_nonneg fun ω ↦ sq_nonneg (g ω)
  have hd : 0 ≤ d := integral_nonneg fun ω ↦ mul_nonneg (hf ω) (hg ω)
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * a - 2 * t * d + b := by
    have hpt (ω : Ω) : (t * f ω - g ω) ^ 2 =
        t ^ 2 * (f ω) ^ 2 - 2 * t * (f ω * g ω) + (g ω) ^ 2 := by ring
    have hint1 : Integrable (fun ω ↦ t ^ 2 * (f ω) ^ 2 - 2 * t * (f ω * g ω)) P :=
      (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    have hnn : 0 ≤ ∫ ω, (t * f ω - g ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    simp_rw [hpt] at hnn
    rw [integral_add hint1 hg2, integral_sub (hf2.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hsq : d ^ 2 ≤ a * b := by
    by_cases ha0 : a = 0
    · have h0 : d = 0 := by
        by_contra hd0
        have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
        have hq := hquad ((b + 1) / (2 * d))
        rw [ha0, mul_zero, zero_sub] at hq
        have hcalc : -(2 * ((b + 1) / (2 * d)) * d) + b = -1 := by field_simp [hd_pos.ne']; ring
        linarith
      rw [h0, ha0]; norm_num
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hq := hquad (d / a)
      have hcalc : (d / a) ^ 2 * a - 2 * (d / a) * d + b = (a * b - d ^ 2) / a := by
        field_simp [ha_pos.ne']; ring
      rw [hcalc] at hq
      have hnum : 0 ≤ a * b - d ^ 2 := by
        have := mul_nonneg hq ha_pos.le
        rwa [div_mul_cancel₀ _ ha_pos.ne'] at this
      linarith
  calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hd).symm
    _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b

/-- Normalized spike-projection matrix `n⁻¹/² (matrixOfCols Y)ᵀ U₁`. -/
def colW {p r : ℕ} (n : ℕ) (U₁ : Matrix (Fin p) (Fin r) ℝ)
    (Y : Fin n → Fin p → ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ • ((matrixOfCols Y)ᵀ * U₁)

theorem colW_def {p r : ℕ} (n : ℕ) (U₁ : Matrix (Fin p) (Fin r) ℝ)
    (Y : Fin n → Fin p → ℝ) :
    colW n U₁ Y = (Real.sqrt (n : ℝ))⁻¹ • ((matrixOfCols Y)ᵀ * U₁) := by rfl

/-- Leave-one-out cross-projection vector `(Y_(j) W_(j))ᵀ D_(j) y_j` for column `j`. -/
def colAj {p n r : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (U₁ : Matrix (Fin p) (Fin r) ℝ) (z : ℂ) (j : Fin n)
    (Y : Fin n → Fin p → ℝ) : Fin r → ℂ :=
  ((zeroCol (scaledSqrtMul B (matrixOfCols Y)) j).map Complex.ofReal *
    (zeroRow (colW n U₁ Y) j).map Complex.ofReal)ᵀ *ᵥ
      (gramRes (zeroCol (scaledSqrtMul B (matrixOfCols Y)) j) z *ᵥ
        colVecC (scaledSqrtMul B (matrixOfCols Y)) j)

theorem colAj_def {p n r : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (U₁ : Matrix (Fin p) (Fin r) ℝ) (z : ℂ) (j : Fin n)
    (Y : Fin n → Fin p → ℝ) :
    colAj B U₁ z j Y =
      ((zeroCol (scaledSqrtMul B (matrixOfCols Y)) j).map Complex.ofReal *
        (zeroRow (colW n U₁ Y) j).map Complex.ofReal)ᵀ *ᵥ
          (gramRes (zeroCol (scaledSqrtMul B (matrixOfCols Y)) j) z *ᵥ
            colVecC (scaledSqrtMul B (matrixOfCols Y)) j) := by rfl

/-- Deterministic-in-column-`j` vector `n⁻¹/² B¹/² D_(j) (Y_(j) W_(j)) e_u` in the expansion
`colAj B U₁ z j Y u = ∑ a, v_j(u)_a * Z_{a, j}`. -/
def colVj {p n r : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (U₁ : Matrix (Fin p) (Fin r) ℝ) (z : ℂ) (j : Fin n)
    (Y : Fin n → Fin p → ℝ) (u : Fin r) : Fin p → ℂ :=
  (Real.sqrt (n : ℝ) : ℂ)⁻¹ •
    ((CFC.sqrt B).map Complex.ofReal *ᵥ
      (gramRes (zeroCol (scaledSqrtMul B (matrixOfCols Y)) j) z *ᵥ
        fun a ↦ ((zeroCol (scaledSqrtMul B (matrixOfCols Y)) j).map Complex.ofReal *
          (zeroRow (colW n U₁ Y) j).map Complex.ofReal) a u))

theorem colAj_eq_sum_colVj {p n r : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (U₁ : Matrix (Fin p) (Fin r) ℝ) (z : ℂ) (j : Fin n)
    (Y : Fin n → Fin p → ℝ) (u : Fin r) :
    colAj B U₁ z j Y u = ∑ i : Fin p, colVj B U₁ z j Y u i * (Y j i : ℂ) := by
  dsimp only [colAj, colVj]
  set Tℂ := (CFC.sqrt B).map Complex.ofReal
  set Yof := scaledSqrtMul B (matrixOfCols Y)
  set Pj := (zeroCol Yof j).map Complex.ofReal * (zeroRow (colW n U₁ Y) j).map Complex.ofReal
  set Dj := gramRes (zeroCol Yof j) z
  have hlhs : (Pjᵀ *ᵥ (Dj *ᵥ colVecC Yof j)) u =
      (fun a ↦ Pj a u) ⬝ᵥ (Dj *ᵥ colVecC Yof j) := by
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [hlhs, colVecC_scaledSqrtMul_eq B (matrixOfCols Y) j, Matrix.mulVec_smul, dotProduct_smul,
    smul_eq_mul]
  have hDjT : Djᵀ = Dj := gramRes_transpose (zeroCol Yof j) z
  have hT_T : Tℂᵀ = Tℂ := by
    have hBsym := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).1
    ext a b
    simp [Tℂ, Matrix.transpose_apply, show (CFC.sqrt B) b a = (CFC.sqrt B) a b by
      simpa using congrFun (congrFun hBsym.eq a) b]
  have hsym : (fun a ↦ Pj a u) ⬝ᵥ (Dj *ᵥ (Tℂ *ᵥ fun i ↦ (matrixOfCols Y i j : ℂ))) =
      (Tℂ *ᵥ (Dj *ᵥ fun a ↦ Pj a u)) ⬝ᵥ (fun i ↦ (Y j i : ℂ)) := by
    calc (fun a ↦ Pj a u) ⬝ᵥ (Dj *ᵥ (Tℂ *ᵥ fun i ↦ (matrixOfCols Y i j : ℂ)))
        = ((fun a ↦ Pj a u) ᵥ* Dj) ⬝ᵥ (Tℂ *ᵥ fun i ↦ (Y j i : ℂ)) := by
          rw [← Matrix.dotProduct_mulVec]; simp [matrixOfCols_apply]
      _ = (Dj *ᵥ fun a ↦ Pj a u) ⬝ᵥ (Tℂ *ᵥ fun i ↦ (Y j i : ℂ)) := by
          congr 1; ext a
          simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hab : Dj b a = Dj a b := by simpa using congrFun (congrFun hDjT a) b
          rw [mul_comm, hab]
      _ = ((Dj *ᵥ fun a ↦ Pj a u) ᵥ* Tℂ) ⬝ᵥ (fun i ↦ (Y j i : ℂ)) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = (Tℂ *ᵥ (Dj *ᵥ fun a ↦ Pj a u)) ⬝ᵥ (fun i ↦ (Y j i : ℂ)) := by
          congr 1; ext a
          simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hab : Tℂ b a = Tℂ a b := by simpa using congrFun (congrFun hT_T a) b
          rw [mul_comm, hab]
  rw [hsym, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

@[simp]
theorem colVj_update {p n r : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (U₁ : Matrix (Fin p) (Fin r) ℝ) (z : ℂ) (j : Fin n)
    (Y : Fin n → Fin p → ℝ) (u : Fin r) (x : Fin p → ℝ) :
    colVj B U₁ z j (Function.update Y j x) u = colVj B U₁ z j Y u := by
  dsimp only [colVj, colW]
  have h1 : zeroCol (scaledSqrtMul B (matrixOfCols (Function.update Y j x))) j =
      zeroCol (scaledSqrtMul B (matrixOfCols Y)) j := by
    rw [zeroCol_scaledSqrtMul_eq, zeroCol_scaledSqrtMul_eq, Function.update_idem]
  have h2 :
      zeroRow ((Real.sqrt (n : ℝ))⁻¹ •
          ((matrixOfCols (Function.update Y j x))ᵀ * U₁)) j =
        zeroRow ((Real.sqrt (n : ℝ))⁻¹ • ((matrixOfCols Y)ᵀ * U₁)) j := by
    ext l b
    by_cases hlj : l = j
    · subst hlj; simp [zeroRow_apply_same]
    · simp [zeroRow_apply_ne _ _ hlj, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, matrixOfCols_apply, Function.update_of_ne hlj]
  rw [h1, h2]

theorem sum_sq_norm_colVj_le {p n r : ℕ} [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef)
    (U₁ : Matrix (Fin p) (Fin r) ℝ) {z : ℂ} (hz : 0 < z.im) (j : Fin n)
    (Y : Fin n → Fin p → ℝ) (u : Fin r) :
    ∑ i : Fin p, ‖colVj B U₁ z j Y u i‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ‖B‖ * (2 * ‖z‖ / z.im ^ 2) *
        ∑ l : Fin n, (colW n U₁ Y l u) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set Tℂ := (CFC.sqrt B).map Complex.ofReal
  have hT_norm : ‖Tℂ‖ = Real.sqrt ‖B‖ := by
    rw [l2_opNorm_map_ofReal_eq, l2_opNorm_cfc_sqrt_eq hB]
  set Yj := zeroCol (scaledSqrtMul B (matrixOfCols Y)) j
  set Wj := zeroRow (colW n U₁ Y) j
  set M := Tℂ * (gramRes Yj z * Yj.map Complex.ofReal)
  set w : Fin n → ℂ := fun l ↦ (Wj l u : ℂ)
  have hv_eq : colVj B U₁ z j Y u = (Real.sqrt (n : ℝ) : ℂ)⁻¹ • (M *ᵥ w) := by
    dsimp only [colVj, M, w, Yj, Wj]
    congr 1
    have hmv : (fun a ↦ (Yj.map Complex.ofReal * Wj.map Complex.ofReal) a u) =
        Yj.map Complex.ofReal *ᵥ w := by
      ext a; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, w]
    rw [hmv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hM_norm : ‖M‖ ≤ Real.sqrt ‖B‖ * (Real.sqrt (2 * ‖z‖) / z.im) := by
    calc ‖Tℂ * (gramRes Yj z * Yj.map Complex.ofReal)‖
        ≤ ‖Tℂ‖ * ‖gramRes Yj z * Yj.map Complex.ofReal‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ Real.sqrt ‖B‖ * (Real.sqrt (2 * ‖z‖) / z.im) := by
          rw [hT_norm]
          exact mul_le_mul_of_nonneg_left (l2_opNorm_gramRes_mul_le Yj hz) (Real.sqrt_nonneg _)
  have hMw_sq :
      ∑ i : Fin p, ‖(M *ᵥ w) i‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ l : Fin n, ‖w l‖ ^ 2 := by
    let ew : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 w
    have hle := Matrix.l2_opNorm_mulVec M ew
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    exact hsq
  have hw_sq : ∑ l : Fin n, ‖w l‖ ^ 2 ≤ ∑ l : Fin n, (colW n U₁ Y l u) ^ 2 := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    dsimp only [w, Wj]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    by_cases hlj : l = j
    · subst hlj; simp [zeroRow_apply_same, sq_nonneg]
    · simp [zeroRow_apply_ne _ _ hlj]
  have hsum_eq :
      ∑ i : Fin p, ‖colVj B U₁ z j Y u i‖ ^ 2 =
        (n : ℝ)⁻¹ * ∑ i : Fin p, ‖(M *ᵥ w) i‖ ^ 2 := by
    rw [hv_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hsqrt_pos, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
  rw [hsum_eq]
  have hM_sq : ‖M‖ ^ 2 ≤ ‖B‖ * (2 * ‖z‖ / z.im ^ 2) := by
    calc ‖M‖ ^ 2 ≤ (Real.sqrt ‖B‖ * (Real.sqrt (2 * ‖z‖) / z.im)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hM_norm 2
      _ = ‖B‖ * (2 * ‖z‖ / z.im ^ 2) := by
          rw [mul_pow, div_pow, Real.sq_sqrt (norm_nonneg B), Real.sq_sqrt (by positivity)]
  calc (n : ℝ)⁻¹ * ∑ i : Fin p, ‖(M *ᵥ w) i‖ ^ 2
      ≤ (n : ℝ)⁻¹ * (‖M‖ ^ 2 * ∑ l : Fin n, ‖w l‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hMw_sq (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ *
          ((‖B‖ * (2 * ‖z‖ / z.im ^ 2)) * ∑ l : Fin n, (colW n U₁ Y l u) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hM_sq hw_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
          (inv_nonneg.mpr hn_pos.le)
    _ = (n : ℝ)⁻¹ * ‖B‖ * (2 * ‖z‖ / z.im ^ 2) *
          ∑ l : Fin n, (colW n U₁ Y l u) ^ 2 := by ring

theorem measurable_colW {p n r : ℕ} (U₁ : Matrix (Fin p) (Fin r) ℝ)
    (j : Fin n) (u : Fin r) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦ colW n U₁ Y j u) := by
  have hdef : (fun Y : Fin n → Fin p → ℝ ↦ colW n U₁ Y j u) =
      fun Y ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin p, Y j i * U₁ i u := by
    funext Y
    simp [colW, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, matrixOfCols_apply]
  rw [hdef]
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    ((measurable_pi_apply i).comp (measurable_pi_apply j) :
      Measurable fun Y : Fin n → Fin p → ℝ ↦ Y j i).mul_const (U₁ i u))

theorem measurable_colAj {p n r : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (U₁ : Matrix (Fin p) (Fin r) ℝ) (z : ℂ) (j : Fin n) (u : Fin r) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦ colAj B U₁ z j Y u) := by
  have hmD := measurable_gramRes_zeroCol_matrixOfCols B j z
  have hY0 : Measurable (fun Y : Fin n → Fin p → ℝ ↦
      (zeroCol (scaledSqrtMul B (matrixOfCols Y)) j).map Complex.ofReal) := by
    refine Measurable.of_eval_matrix _ fun a l ↦ ?_
    simp only [Matrix.map_apply]
    by_cases hlj : l = j
    · subst hlj; simp [zeroCol_apply_same, measurable_const]
    · simp only [zeroCol_apply_ne _ _ hlj, scaledSqrtMul_def, Matrix.smul_apply,
        Matrix.mul_apply, matrixOfCols_apply, smul_eq_mul]
      exact Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul (Finset.measurable_sum _ fun b _ ↦
          measurable_const.mul ((measurable_pi_apply b).comp (measurable_pi_apply l))))
  have hW0 : Measurable (fun Y : Fin n → Fin p → ℝ ↦
      (zeroRow (colW n U₁ Y) j).map Complex.ofReal) := by
    refine Measurable.of_eval_matrix _ fun l b ↦ ?_
    simp only [Matrix.map_apply]
    by_cases hlj : l = j
    · subst hlj; simp [zeroRow_apply_same, measurable_const]
    · simp only [zeroRow_apply_ne _ _ hlj]
      exact Complex.continuous_ofReal.measurable.comp (measurable_colW U₁ l b)
  have hcol : Measurable (fun Y : Fin n → Fin p → ℝ ↦
      colVecC (scaledSqrtMul B (matrixOfCols Y)) j) := by
    refine measurable_pi_iff.2 fun a ↦ ?_
    simp only [colVecC_apply, scaledSqrtMul_def, Matrix.smul_apply, Matrix.mul_apply,
      matrixOfCols_apply, smul_eq_mul]
    exact Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun b _ ↦
        measurable_const.mul ((measurable_pi_apply b).comp (measurable_pi_apply j))))
  dsimp only [colAj]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
  exact Finset.measurable_sum _ fun a _ ↦
    (Finset.measurable_sum _ fun l _ ↦
      (Matrix.measurable_apply.comp hY0).mul (Matrix.measurable_apply.comp hW0)).mul
      (Finset.measurable_sum _ fun b _ ↦
        (Matrix.measurable_apply.comp hmD).mul ((measurable_pi_apply b).comp hcol))

theorem abs_colW_clampCols_le {p n r : ℕ} [Nonempty (Fin n)]
    (U₁ : Matrix (Fin p) (Fin r) ℝ) {B_ent : ℝ} (hB0 : 0 ≤ B_ent)
    (l : Fin n) (u : Fin r) (Y : Fin n → Fin p → ℝ) :
    |colW n U₁ (clampCols B_ent Y) l u| ≤
      (Real.sqrt (n : ℝ))⁻¹ * (∑ i : Fin p, |U₁ i u|) * B_ent := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  dsimp only [colW]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, matrixOfCols_apply,
    clampCols_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hsqrt_pos]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_clampVec_le hB0 _ i) (abs_nonneg _)).trans_eq
    (Finset.sum_mul _ _ _).symm)

theorem norm_colAj_clampCols_le {p n r : ℕ} [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef)
    (U₁ : Matrix (Fin p) (Fin r) ℝ) {B_ent : ℝ} (hB0 : 0 ≤ B_ent)
    {z : ℂ} (hz : 0 < z.im) (j : Fin n) (u : Fin r) (Y : Fin n → Fin p → ℝ) :
    ‖colAj B U₁ z j (clampCols B_ent Y) u‖ ≤
      Real.sqrt (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) *
        ((Real.sqrt (n : ℝ))⁻¹ * (∑ i : Fin p, |U₁ i u|) * B_ent) *
        Real.sqrt (p : ℝ) * B_ent := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  set Cu : ℝ := (Real.sqrt (n : ℝ))⁻¹ * (∑ i : Fin p, |U₁ i u|) * B_ent
  have hCu_nn : 0 ≤ Cu := by positivity
  rw [colAj_eq_sum_colVj]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (s := (Finset.univ : Finset (Fin p)))
    (f := fun i ↦ ‖colVj B U₁ z j (clampCols B_ent Y) u i‖)
    (g := fun i ↦ ‖(clampCols B_ent Y j i : ℂ)‖)
  have h1 : ‖∑ i : Fin p, colVj B U₁ z j (clampCols B_ent Y) u i *
        (clampCols B_ent Y j i : ℂ)‖ ≤
      Real.sqrt (∑ i : Fin p, ‖colVj B U₁ z j (clampCols B_ent Y) u i‖ ^ 2) *
        Real.sqrt (∑ i : Fin p, ‖(clampCols B_ent Y j i : ℂ)‖ ^ 2) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ by rw [norm_mul]).trans hcs)
  have hv_sq : ∑ i : Fin p, ‖colVj B U₁ z j (clampCols B_ent Y) u i‖ ^ 2 ≤
      ‖B‖ * (2 * ‖z‖ / z.im ^ 2) * Cu ^ 2 := by
    refine (sum_sq_norm_colVj_le hB U₁ hz j (clampCols B_ent Y) u).trans ?_
    have hWsum : ∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l u) ^ 2 ≤ (n : ℝ) * Cu ^ 2 :=
      (Finset.sum_le_card_nsmul Finset.univ _ (Cu ^ 2) fun l _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_colW_clampCols_le U₁ hB0 l u Y) 2).trans_eq
        (by simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    calc (n : ℝ)⁻¹ * ‖B‖ * (2 * ‖z‖ / z.im ^ 2) *
            ∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l u) ^ 2
        ≤ (n : ℝ)⁻¹ * ‖B‖ * (2 * ‖z‖ / z.im ^ 2) * ((n : ℝ) * Cu ^ 2) :=
          mul_le_mul_of_nonneg_left hWsum (by positivity)
      _ = ‖B‖ * (2 * ‖z‖ / z.im ^ 2) * Cu ^ 2 := by field_simp [hn_pos.ne']
  have hu_sq : ∑ i : Fin p, ‖(clampCols B_ent Y j i : ℂ)‖ ^ 2 ≤ (p : ℝ) * B_ent ^ 2 :=
    (Finset.sum_le_card_nsmul Finset.univ _ (B_ent ^ 2) fun i _ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, clampCols_apply]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampVec_le hB0 _ i) 2).trans_eq
      (by simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  refine h1.trans ?_
  calc Real.sqrt (∑ i : Fin p, ‖colVj B U₁ z j (clampCols B_ent Y) u i‖ ^ 2) *
          Real.sqrt (∑ i : Fin p, ‖(clampCols B_ent Y j i : ℂ)‖ ^ 2)
      ≤ Real.sqrt (‖B‖ * (2 * ‖z‖ / z.im ^ 2) * Cu ^ 2) *
          Real.sqrt ((p : ℝ) * B_ent ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hv_sq) (Real.sqrt_le_sqrt hu_sq)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) * Cu * Real.sqrt (p : ℝ) * B_ent := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hCu_nn,
          Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_sq hB0]; ring

theorem integral_W_pow_four_eight_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n r : ℕ} [Nonempty (Fin n)] {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {U₁ : Matrix (Fin p) (Fin r) ℝ} (hU₁_ortho : U₁ᵀ * U₁ = 1) (j : Fin n) (u : Fin r) :
    let W : Ω → Matrix (Fin n) (Fin r) ℝ :=
      fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ((Z ω)ᵀ * U₁)
    (∫ ω, (W ω j u) ^ 4 ∂P ≤ 64 * burkholderEvenConst 2 * M4 / (n : ℝ) ^ 2) ∧
    (∫ ω, (W ω j u) ^ 8 ∂P ≤
      1024 * burkholderEvenConst 4 * B_ent ^ 4 * M4 / (n : ℝ) ^ 4) := by
  intro W
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hmom := integral_norm_dotProduct_col_pow_four_eight_le hZ hZ_bdd hB1 hM4 j
    (fun i ↦ (U₁ i u : ℂ))
  have hu_norm : ∑ i : Fin p, ‖(U₁ i u : ℂ)‖ ^ 2 = 1 := by
    have h1 := congrFun (congrFun hU₁_ortho u) u
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq, Complex.norm_real,
      Real.norm_eq_abs, sq_abs] using h1
  rw [hu_norm, one_pow, one_pow, mul_one, mul_one] at hmom
  have hlin_meas : Measurable (fun x : Fin p → ℝ ↦
      ‖∑ i : Fin p, (U₁ i u : ℂ) * (x i : ℂ)‖) :=
    (Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i))).norm
  have hnorm_eq (ω : Ω) :
      ‖∑ i : Fin p, (U₁ i u : ℂ) * (Z ω i j : ℂ)‖ =
        |∑ i : Fin p, U₁ i u * Z ω i j| := by
    have h1 : ∑ i : Fin p, (U₁ i u : ℂ) * (Z ω i j : ℂ) =
        ((∑ i : Fin p, U₁ i u * Z ω i j : ℝ) : ℂ) := by
      simp [Complex.ofReal_sum, Complex.ofReal_mul]
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · have hW_eq (ω : Ω) :
        (W ω j u) ^ 4 = ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin p, U₁ i u * Z ω i j) ^ 4 := by
      dsimp only [W]
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
        mul_pow, inv_pow]
      have h4 : (Real.sqrt (n : ℝ)) ^ 4 = (n : ℝ) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hn_pos.le]
      rw [h4]
      exact congrArg (fun x : ℝ ↦ ((n : ℝ) ^ 2)⁻¹ * x ^ 4)
        (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    simp_rw [hW_eq]
    rw [integral_const_mul, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmap4 :
        ∫ x, ‖∑ i : Fin p, (U₁ i u : ℂ) * (x i : ℂ)‖ ^ 4
            ∂P.map (fun ω i ↦ Z ω i j) =
          ∫ ω, (∑ i : Fin p, U₁ i u * Z ω i j) ^ 4 ∂P :=
      (integral_map (aemeasurable_cols_of_entries hZ.aemeasurable_entry j)
        (hlin_meas.pow_const 4).aestronglyMeasurable).trans
        (integral_congr_ae (ae_of_all _ fun ω ↦ by
          dsimp only
          rw [hnorm_eq ω, show (4 : ℕ) = 2 * 2 from rfl, (even_two_mul 2).pow_abs]))
    exact hmap4 ▸ hmom.1
  · have hW_eq (ω : Ω) :
        (W ω j u) ^ 8 = ((n : ℝ) ^ 4)⁻¹ * (∑ i : Fin p, U₁ i u * Z ω i j) ^ 8 := by
      dsimp only [W]
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
        mul_pow, inv_pow]
      have h8 : (Real.sqrt (n : ℝ)) ^ 8 = (n : ℝ) ^ 4 := by
        rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, Real.sq_sqrt hn_pos.le]
      rw [h8]
      exact congrArg (fun x : ℝ ↦ ((n : ℝ) ^ 4)⁻¹ * x ^ 8)
        (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    simp_rw [hW_eq]
    rw [integral_const_mul, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmap8 :
        ∫ x, ‖∑ i : Fin p, (U₁ i u : ℂ) * (x i : ℂ)‖ ^ 8
            ∂P.map (fun ω i ↦ Z ω i j) =
          ∫ ω, (∑ i : Fin p, U₁ i u * Z ω i j) ^ 8 ∂P :=
      (integral_map (aemeasurable_cols_of_entries hZ.aemeasurable_entry j)
        (hlin_meas.pow_const 8).aestronglyMeasurable).trans
        (integral_congr_ae (ae_of_all _ fun ω ↦ by
          dsimp only
          rw [hnorm_eq ω, show (8 : ℕ) = 2 * 4 from rfl, (even_two_mul 4).pow_abs]))
    exact hmap8 ▸ hmom.2

end BilinearHelpers

section BilinearMeanAndFourthMoment

theorem coordExpect_colAj_pow_four_eight_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n r : ℕ} [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    (U₁ : Matrix (Fin p) (Fin r) ℝ) {z : ℂ} (hz : 0 < z.im) (j : Fin n) (u : Fin r)
    (Y : Fin n → Fin p → ℝ) :
    let μ : Fin n → Measure (Fin p → ℝ) := fun l ↦ P.map (fun ω i ↦ Z ω i l)
    (coordExpect μ j (fun W ↦ ‖colAj B U₁ z j (clampCols B_ent W) u‖ ^ 4) Y ≤
      64 * burkholderEvenConst 2 * M4 * ((n : ℝ)⁻¹ * ‖B‖ * (2 * ‖z‖ / z.im ^ 2)) ^ 2 *
        (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l u) ^ 2) ^ 2) ∧
    (coordExpect μ j (fun W ↦ ‖colAj B U₁ z j (clampCols B_ent W) u‖ ^ 8) Y ≤
      1024 * burkholderEvenConst 4 * B_ent ^ 4 * M4 *
        ((n : ℝ)⁻¹ * ‖B‖ * (2 * ‖z‖ / z.im ^ 2)) ^ 4 *
        (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l u) ^ 2) ^ 4) := by
  intro μ
  have hae_x : ∀ᵐ x ∂μ j, clampVec B_ent x = x := by
    change ∀ᵐ x ∂P.map (fun ω i ↦ Z ω i j), clampVec B_ent x = id x
    rw [ae_map_iff (aemeasurable_cols_of_entries hZ.aemeasurable_entry j)
      (measurableSet_eq_fun (measurable_clampVec B_ent) measurable_id)]
    exact ae_of_all _ fun ω ↦ clampVec_eq_self fun i ↦ hZ_bdd ω i j
  have hupd (x : Fin p → ℝ) (hx : clampVec B_ent x = x) :
      clampCols B_ent (Function.update Y j x) = Function.update (clampCols B_ent Y) j x := by
    ext l i
    by_cases hlj : l = j
    · subst hlj
      rw [clampCols_apply, Function.update_self, Function.update_self, hx]
    · simp [clampCols_apply, Function.update_of_ne hlj]
  have hmom := integral_norm_dotProduct_col_pow_four_eight_le hZ hZ_bdd hB1 hM4 j
    (colVj B U₁ z j (clampCols B_ent Y) u)
  have hvl2 := sum_sq_norm_colVj_le hB U₁ hz j (clampCols B_ent Y) u
  have hS_nn : 0 ≤ ∑ i : Fin p, ‖colVj B U₁ z j (clampCols B_ent Y) u i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · rw [coordExpect_def]
    have hcongr :
        ∫ x, ‖colAj B U₁ z j (clampCols B_ent (Function.update Y j x)) u‖ ^ 4 ∂μ j =
          ∫ x, ‖∑ i : Fin p, colVj B U₁ z j (clampCols B_ent Y) u i * (x i : ℂ)‖ ^ 4
            ∂μ j :=
      integral_congr_ae (hae_x.mono fun x hx ↦ by
        dsimp only
        rw [hupd x hx, colAj_eq_sum_colVj, colVj_update, Function.update_self])
    rw [hcongr]
    refine hmom.1.trans ?_
    have hsq := pow_le_pow_left₀ hS_nn hvl2 2
    rw [mul_pow] at hsq
    have hconst : 0 ≤ 64 * burkholderEvenConst 2 * M4 :=
      mul_nonneg (mul_nonneg (by positivity) (burkholderEvenConst_pos 2).le) (by linarith)
    exact (mul_le_mul_of_nonneg_left hsq hconst).trans_eq (by ring)
  · rw [coordExpect_def]
    have hcongr :
        ∫ x, ‖colAj B U₁ z j (clampCols B_ent (Function.update Y j x)) u‖ ^ 8 ∂μ j =
          ∫ x, ‖∑ i : Fin p, colVj B U₁ z j (clampCols B_ent Y) u i * (x i : ℂ)‖ ^ 8
            ∂μ j :=
      integral_congr_ae (hae_x.mono fun x hx ↦ by
        dsimp only
        rw [hupd x hx, colAj_eq_sum_colVj, colVj_update, Function.update_self])
    rw [hcongr]
    refine hmom.2.trans ?_
    have hpow := pow_le_pow_left₀ hS_nn hvl2 4
    rw [mul_pow] at hpow
    have hconst : 0 ≤ 1024 * burkholderEvenConst 4 * B_ent ^ 4 * M4 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (burkholderEvenConst_pos 4).le)
        (by positivity)) (by linarith)
    exact (mul_le_mul_of_nonneg_left hpow hconst).trans_eq (by ring)

/-- **Quantitative `O(n^{-1/2})` mean bound for the bilinear companion resolvent**:
under `U₁ᵀ * U₁ = 1` and `CFC.sqrt B * U₁ = 0`,
`‖E[(Wℂᵀ * compRes (scaledSqrtMul B Z) z * Wℂ) s t] - δ_{s,t} E[m_n(z)]‖`
is `O(n^{-1/2})`. -/
theorem bilinear_compRes_mean_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n r : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {U₁ : Matrix (Fin p) (Fin r) ℝ} (hU₁_ortho : U₁ᵀ * U₁ = 1)
    (hTU₁ : CFC.sqrt B * U₁ = 0) {z : ℂ} (hz : 0 < z.im) (s t : Fin r) :
    let m : Ω → ℂ := fun ω ↦ resolventTransform
      ((Matrix.companionSampleCovariance B (Z ω)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hB (Z ω)) : Measure ℝ) z
    let mbar : ℂ := ∫ ω, m ω ∂P
    let W : Ω → Matrix (Fin n) (Fin r) ℝ :=
      fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ((Z ω)ᵀ * U₁)
    let K₀ : ℝ :=
      Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) / z.im +
        (1 + 32 * burkholderEvenConst 1) / z.im
    let Cβ : ℝ :=
      5 * (‖z‖ / z.im) ^ 2 *
        (((‖z‖ ^ 2 / z.im ^ 2) * ‖B‖ * K₀) ^ 2 +
          (‖z‖ / z.im) ^ 2 *
            (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ)) * (‖B‖ / z.im) ^ 2 +
              (‖B‖ / z.im) ^ 2 +
              16 * burkholderEvenConst 1 * ‖B‖ ^ 2 / z.im ^ 2 +
              ((‖z‖ / z.im ^ 2) * ‖B‖ ^ 2 * K₀) ^ 2))
    let CW : ℝ := 64 * burkholderEvenConst 2 * M4
    ‖(∫ ω, (((W ω).map Complex.ofReal)ᵀ *
          compRes (scaledSqrtMul B (Z ω)) z * (W ω).map Complex.ofReal) s t ∂P) -
        (if s = t then mbar else 0)‖ ≤
      ‖z‖⁻¹ * Real.sqrt Cβ * (1 + CW) *
        (1 + Real.sqrt (‖B‖ * (2 * ‖z‖ / z.im ^ 2))) / Real.sqrt (n : ℝ) := by
  intro m mbar W K₀ Cβ CW
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hz0 : z ≠ 0 := fun h ↦ hz.ne' (by simp [h])
  have hB0 : 0 ≤ B_ent := by linarith
  have hCβ_nn : 0 ≤ Cβ := by
    dsimp only [Cβ]
    have := quadMomentConst_pos 0
    have := burkholderEvenConst_pos 1
    positivity
  have hCW_nn : 0 ≤ CW :=
    mul_nonneg (mul_nonneg (by positivity) (burkholderEvenConst_pos 2).le) (by linarith)
  set β₀ : ℂ := -z * mbar
  set Tℂ := (CFC.sqrt B).map Complex.ofReal
  set Cs : ℝ := (Real.sqrt (n : ℝ))⁻¹ * (∑ i : Fin p, |U₁ i s|) * B_ent
  set Ct : ℝ := (Real.sqrt (n : ℝ))⁻¹ * (∑ i : Fin p, |U₁ i t|) * B_ent
  set Cat : ℝ := Real.sqrt (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) * Ct * Real.sqrt (p : ℝ) * B_ent
  set cZ : ℝ := ‖z‖ / z.im
  let cols : Ω → Fin n → Fin p → ℝ := fun ω l i ↦ Z ω i l
  let μ : Fin n → Measure (Fin p → ℝ) := fun l ↦ P.map (fun ω i ↦ Z ω i l)
  have _ (l : Fin n) : IsProbabilityMeasure (μ l) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable
      (aemeasurable_cols_of_entries hZ.aemeasurable_entry l) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hcols_meas : AEMeasurable cols P :=
    aemeasurable_pi_iff.2 (aemeasurable_cols_of_entries hZ.aemeasurable_entry)
  have hmap : P.map cols = Measure.pi μ :=
    (iIndepFun_cols_of_iIndepFun_entries hZ.aemeasurable_entry hZ.iIndepFun).map_fun_eq_pi_map
      (aemeasurable_cols_of_entries hZ.aemeasurable_entry)
  have hcl_eq (ω : Ω) : clampCols B_ent (cols ω) = cols ω :=
    clampCols_eq_self fun l i ↦ hZ_bdd ω i l
  have hZ_eq (ω : Ω) : matrixOfCols (cols ω) = Z ω := by
    ext i l; rfl
  have hW_eq (ω : Ω) : W ω = colW n U₁ (cols ω) := by
    dsimp only [W, colW]; rw [hZ_eq ω]
  have hW_abs_s (ω : Ω) (l : Fin n) : |W ω l s| ≤ Cs := by
    have := abs_colW_clampCols_le U₁ hB0 l s (cols ω)
    rwa [hcl_eq ω, ← hW_eq ω] at this
  have hW_abs_t (ω : Ω) (l : Fin n) : |W ω l t| ≤ Ct := by
    have := abs_colW_clampCols_le U₁ hB0 l t (cols ω)
    rwa [hcl_eq ω, ← hW_eq ω] at this
  have haj_bd (ω : Ω) (j : Fin n) : ‖colAj B U₁ z j (cols ω) t‖ ≤ Cat := by
    have := norm_colAj_clampCols_le hB U₁ hB0 hz j t (cols ω)
    rwa [hcl_eq ω] at this
  -- Orthogonality: `E_j[W_{j,s} * colAj j t] = 0` from `CFC.sqrt B * U₁ = 0`
  have horth (j : Fin n) (Y : Fin n → Fin p → ℝ) :
      ∫ x, (colW n U₁ (Function.update Y j x) j s : ℂ) *
        colAj B U₁ z j (Function.update Y j x) t ∂μ j = 0 := by
    have hrew (x : Fin p → ℝ) :
        (colW n U₁ (Function.update Y j x) j s : ℂ) *
            colAj B U₁ z j (Function.update Y j x) t =
          (Real.sqrt (n : ℝ) : ℂ)⁻¹ *
            ∑ a : Fin p, ∑ b : Fin p,
              ((U₁ a s : ℂ) * colVj B U₁ z j Y t b) * ((x a : ℂ) * (x b : ℂ)) := by
      rw [colAj_eq_sum_colVj, colVj_update]
      have hW : (colW n U₁ (Function.update Y j x) j s : ℂ) =
          (Real.sqrt (n : ℝ) : ℂ)⁻¹ * ∑ a : Fin p, (U₁ a s : ℂ) * (x a : ℂ) := by
        simp only [colW, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          matrixOfCols_apply, Function.update_self, smul_eq_mul, Complex.ofReal_mul,
          Complex.ofReal_inv, Complex.ofReal_sum]
        congr 1; exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      rw [hW, mul_assoc]
      congr 1; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [Function.update_self]; ring
    simp_rw [hrew]
    rw [integral_const_mul]
    have hint_ab (a b : Fin p) :
        Integrable (fun x : Fin p → ℝ ↦
          ((U₁ a s : ℂ) * colVj B U₁ z j Y t b) * ((x a : ℂ) * (x b : ℂ))) (μ j) := by
      refine (integrable_map_measure ?_
        (aemeasurable_cols_of_entries hZ.aemeasurable_entry j)).2 ?_
      · exact ((measurable_const (a := (U₁ a s : ℂ) * colVj B U₁ z j Y t b)).mul
          ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply a)).mul
            (Complex.continuous_ofReal.measurable.comp
              (measurable_pi_apply b)))).aestronglyMeasurable
      · exact Integrable.of_bound
          ((aemeasurable_const (b := (U₁ a s : ℂ) * colVj B U₁ z j Y t b)).mul
            ((Complex.continuous_ofReal.measurable.comp_aemeasurable
              (hZ.aemeasurable_entry a j)).mul
              (Complex.continuous_ofReal.measurable.comp_aemeasurable
                (hZ.aemeasurable_entry b j)))).aestronglyMeasurable
          (‖(U₁ a s : ℂ) * colVj B U₁ z j Y t b‖ * B_ent ^ 2) (ae_of_all _ fun ω ↦ by
            simp only [Function.comp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hZ_bdd ω a j) (hZ_bdd ω b j) (abs_nonneg _) hB0)
              (mul_nonneg (abs_nonneg _) (norm_nonneg (colVj B U₁ z j Y t b))))
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_ab a b]
    have hdiag (a : Fin p) :
        ∫ x, ∑ b : Fin p,
            ((U₁ a s : ℂ) * colVj B U₁ z j Y t b) * ((x a : ℂ) * (x b : ℂ)) ∂μ j =
          (U₁ a s : ℂ) * colVj B U₁ z j Y t a := by
      rw [integral_finsetSum _ fun b _ ↦ hint_ab a b, Finset.sum_eq_single a]
      · rw [integral_const_mul]
        have hmap2 :
            ∫ x, (x a : ℂ) * (x a : ℂ) ∂μ j =
              ∫ ω, (Z ω a j : ℂ) * (Z ω a j : ℂ) ∂P :=
          integral_map (aemeasurable_cols_of_entries hZ.aemeasurable_entry j)
            ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply a)).mul
              (Complex.continuous_ofReal.measurable.comp
                (measurable_pi_apply a))).aestronglyMeasurable
        rw [hmap2]
        have hint : Integrable (fun ω ↦ (Z ω a j) ^ 2) P :=
          Integrable.of_bound ((hZ.aemeasurable_entry a j).pow_const 2).aestronglyMeasurable
            (B_ent ^ 2) (ae_of_all _ fun ω ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hZ_bdd ω a j) 2)
        have h1 :
            ∫ ω, (Z ω a j : ℂ) * (Z ω a j : ℂ) ∂P =
              ((∫ ω, (Z ω a j) ^ 2 ∂P : ℝ) : ℂ) := by
          simpa [Complex.ofRealCLM_apply, sq] using Complex.ofRealCLM.integral_comp_comm hint
        rw [h1, hZ.integral_sq_entry a j, Complex.ofReal_one, mul_one]
      · intro b _ hba
        rw [integral_const_mul]
        have hmap2 :
            ∫ x, (x a : ℂ) * (x b : ℂ) ∂μ j =
              ∫ ω, (Z ω a j : ℂ) * (Z ω b j : ℂ) ∂P :=
          integral_map (aemeasurable_cols_of_entries hZ.aemeasurable_entry j)
            ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply a)).mul
              (Complex.continuous_ofReal.measurable.comp
                (measurable_pi_apply b))).aestronglyMeasurable
        rw [hmap2]
        have hint : Integrable (fun ω ↦ Z ω a j * Z ω b j) P :=
          Integrable.of_bound
            ((hZ.aemeasurable_entry a j).mul (hZ.aemeasurable_entry b j)).aestronglyMeasurable
            (B_ent ^ 2) (ae_of_all _ fun ω ↦ by
              rw [Real.norm_eq_abs, abs_mul, sq]
              exact mul_le_mul (hZ_bdd ω a j) (hZ_bdd ω b j) (abs_nonneg _) hB0)
        have h1 :
            ∫ ω, (Z ω a j : ℂ) * (Z ω b j : ℂ) ∂P =
              ((∫ ω, Z ω a j * Z ω b j ∂P : ℝ) : ℂ) := by
          simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint
        have hind : IndepFun (fun ω ↦ Z ω a j) (fun ω ↦ Z ω b j) P :=
          hZ.iIndepFun.indepFun (show (a, j) ≠ (b, j) from fun h ↦ hba (Prod.mk.inj h).1.symm)
        rw [h1, hind.integral_fun_mul_eq_mul_integral
            (hZ.aemeasurable_entry a j).aestronglyMeasurable
            (hZ.aemeasurable_entry b j).aestronglyMeasurable,
          hZ.integral_entry a j, zero_mul, Complex.ofReal_zero, mul_zero]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hdiag]
    have hdot0 : ∑ a : Fin p, (U₁ a s : ℂ) * colVj B U₁ z j Y t a = 0 := by
      dsimp only [colVj]
      set qv : Fin p → ℂ := gramRes (zeroCol (scaledSqrtMul B (matrixOfCols Y)) j) z *ᵥ
        fun a ↦ ((zeroCol (scaledSqrtMul B (matrixOfCols Y)) j).map Complex.ofReal *
          (zeroRow (colW n U₁ Y) j).map Complex.ofReal) a t
      have hT_T : Tℂᵀ = Tℂ := by
        have hBsym := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).1
        ext a b
        simp [Tℂ, Matrix.transpose_apply, show (CFC.sqrt B) b a = (CFC.sqrt B) a b by
          simpa using congrFun (congrFun hBsym.eq a) b]
      have hTU₁C : Tℂ * U₁.map Complex.ofReal = 0 := by
        ext a b
        have h := congrFun (congrFun hTU₁ a) b
        simpa [Tℂ, Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum,
          Complex.ofReal_mul] using congrArg Complex.ofReal h
      have h1 :
          ∑ a : Fin p,
              (U₁ a s : ℂ) * ((Real.sqrt (n : ℝ) : ℂ)⁻¹ • (Tℂ *ᵥ qv)) a =
            (Real.sqrt (n : ℝ) : ℂ)⁻¹ *
              ∑ b : Fin p, ((Tℂ * U₁.map Complex.ofReal) b s) * qv b := by
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.map_apply]
        rw [Finset.mul_sum]
        calc ∑ a : Fin p, (U₁ a s : ℂ) *
                ((Real.sqrt (n : ℝ) : ℂ)⁻¹ * ∑ b : Fin p, Tℂ a b * qv b)
            = ∑ a : Fin p, ∑ b : Fin p,
                (Real.sqrt (n : ℝ) : ℂ)⁻¹ * ((Tℂ b a * (U₁ a s : ℂ)) * qv b) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              have hab : Tℂ b a = Tℂ a b := by simpa using congrFun (congrFun hT_T a) b
              rw [hab]; ring
          _ = ∑ b : Fin p, ∑ a : Fin p,
                (Real.sqrt (n : ℝ) : ℂ)⁻¹ * ((Tℂ b a * (U₁ a s : ℂ)) * qv b) :=
              Finset.sum_comm
          _ = ∑ b : Fin p, (Real.sqrt (n : ℝ) : ℂ)⁻¹ *
                ((∑ a : Fin p, Tℂ b a * (U₁ a s : ℂ)) * qv b) := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
      rw [h1, hTU₁C]; simp
    rw [hdot0, mul_zero]
  have hcross_zero (j : Fin n) :
      ∫ ω, (W ω j s : ℂ) * colAj B U₁ z j (cols ω) t ∂P = 0 := by
    let f : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦
      (colW n U₁ (clampCols B_ent Y) j s : ℂ) * colAj B U₁ z j (clampCols B_ent Y) t
    have hf_meas : Measurable f :=
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_colW U₁ j s).comp (measurable_clampCols B_ent))).mul
        ((measurable_colAj B U₁ z j t).comp (measurable_clampCols B_ent))
    have hf_bdd (Y : Fin n → Fin p → ℝ) : ‖f Y‖ ≤ Cs * Cat := by
      dsimp only [f]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (abs_colW_clampCols_le U₁ hB0 j s Y)
        (norm_colAj_clampCols_le hB U₁ hB0 hz j t Y) (norm_nonneg _) (by positivity)
    have hpush :
        ∫ ω, (W ω j s : ℂ) * colAj B U₁ z j (cols ω) t ∂P =
          ∫ Y, f Y ∂Measure.pi μ := by
      have hcongr (ω : Ω) : (W ω j s : ℂ) * colAj B U₁ z j (cols ω) t = f (cols ω) := by
        dsimp only [f]; rw [hcl_eq ω, ← hW_eq ω]
      simp_rw [hcongr]
      exact (integral_map hcols_meas hf_meas.aestronglyMeasurable).symm.trans (by rw [hmap])
    rw [hpush, ← integral_coordExpect_complex μ j hf_meas hf_bdd]
    have hinner (Y : Fin n → Fin p → ℝ) : ∫ x, f (Function.update Y j x) ∂μ j = 0 := by
      have hae_x : ∀ᵐ x ∂μ j, clampVec B_ent x = x := by
        change ∀ᵐ x ∂P.map (fun ω i ↦ Z ω i j), clampVec B_ent x = id x
        rw [ae_map_iff (aemeasurable_cols_of_entries hZ.aemeasurable_entry j)
          (measurableSet_eq_fun (measurable_clampVec B_ent) measurable_id)]
        exact ae_of_all _ fun ω ↦ clampVec_eq_self fun i ↦ hZ_bdd ω i j
      have hcongr : ∫ x, f (Function.update Y j x) ∂μ j =
          ∫ x, (colW n U₁ (Function.update (clampCols B_ent Y) j x) j s : ℂ) *
            colAj B U₁ z j (Function.update (clampCols B_ent Y) j x) t ∂μ j := by
        refine integral_congr_ae (hae_x.mono fun x hx ↦ ?_)
        have hupd : clampCols B_ent (Function.update Y j x) =
            Function.update (clampCols B_ent Y) j x := by
          ext l i
          by_cases hlj : l = j
          · subst hlj
            rw [clampCols_apply, Function.update_self, Function.update_self, hx]
          · simp [clampCols_apply, Function.update_of_ne hlj]
        simp [f, hupd]
      rw [hcongr, horth j (clampCols B_ent Y)]
    simp_rw [hinner, integral_zero]
  -- Mean of `W_{j,s} * W_{j,t}`
  have hWW_mean (j : Fin n) :
      ∫ ω, (W ω j s : ℂ) * (W ω j t : ℂ) ∂P = if s = t then ((n : ℂ)⁻¹) else 0 := by
    have hre : ∫ ω, W ω j s * W ω j t ∂P = if s = t then (n : ℝ)⁻¹ else 0 := by
      have hexp (ω : Ω) : W ω j s * W ω j t =
          (n : ℝ)⁻¹ * ∑ a : Fin p, ∑ b : Fin p,
            (U₁ a s * U₁ b t) * (Z ω a j * Z ω b j) := by
        dsimp only [W]
        simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
        have hsqrt : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
        calc (Real.sqrt (n : ℝ))⁻¹ * (∑ a : Fin p, Z ω a j * U₁ a s) *
              ((Real.sqrt (n : ℝ))⁻¹ * ∑ b : Fin p, Z ω b j * U₁ b t)
            = (n : ℝ)⁻¹ *
                ((∑ a : Fin p, Z ω a j * U₁ a s) * ∑ b : Fin p, Z ω b j * U₁ b t) := by
              rw [← hsqrt]; ring
          _ = (n : ℝ)⁻¹ *
                ∑ a : Fin p, ∑ b : Fin p, (U₁ a s * U₁ b t) * (Z ω a j * Z ω b j) := by
              congr 1; rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      simp_rw [hexp]
      rw [integral_const_mul]
      have hint (a b : Fin p) :
          Integrable (fun ω ↦ (U₁ a s * U₁ b t) * (Z ω a j * Z ω b j)) P :=
        Integrable.of_bound
          (aemeasurable_const.mul
            ((hZ.aemeasurable_entry a j).mul (hZ.aemeasurable_entry b j))).aestronglyMeasurable
          (|U₁ a s * U₁ b t| * B_ent ^ 2) (ae_of_all _ fun ω ↦ by
            simp only [Real.norm_eq_abs, abs_mul, sq]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hZ_bdd ω a j) (hZ_bdd ω b j) (abs_nonneg _) hB0)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
      rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
      have hdiag (a : Fin p) :
          ∫ ω, ∑ b : Fin p, (U₁ a s * U₁ b t) * (Z ω a j * Z ω b j) ∂P =
            U₁ a s * U₁ a t := by
        rw [integral_finsetSum _ fun b _ ↦ hint a b, Finset.sum_eq_single a]
        · rw [integral_const_mul]; simp_rw [← sq]; rw [hZ.integral_sq_entry a j, mul_one]
        · intro b _ hba
          rw [integral_const_mul]
          have hind : IndepFun (fun ω ↦ Z ω a j) (fun ω ↦ Z ω b j) P :=
            hZ.iIndepFun.indepFun (show (a, j) ≠ (b, j) from fun h ↦ hba (Prod.mk.inj h).1.symm)
          rw [hind.integral_fun_mul_eq_mul_integral
              (hZ.aemeasurable_entry a j).aestronglyMeasurable
              (hZ.aemeasurable_entry b j).aestronglyMeasurable,
            hZ.integral_entry a j, zero_mul, mul_zero]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      simp_rw [hdiag]
      have hor : ∑ a : Fin p, U₁ a s * U₁ a t = if s = t then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
          congrFun (congrFun hU₁_ortho s) t
      rw [hor]; split_ifs <;> simp
    have hint_R : Integrable (fun ω ↦ W ω j s * W ω j t) P :=
      Integrable.of_bound
        ((((measurable_colW U₁ j s).mul (measurable_colW U₁ j t)).comp_aemeasurable
          hcols_meas).congr (ae_of_all _ fun ω ↦ by simp [hW_eq ω])).aestronglyMeasurable
        (Cs * Ct) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hW_abs_s ω j) (hW_abs_t ω j) (abs_nonneg _) (by positivity))
    have hcast :
        ∫ ω, (W ω j s : ℂ) * (W ω j t : ℂ) ∂P =
          ((∫ ω, W ω j s * W ω j t ∂P : ℝ) : ℂ) := by
      simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_R
    rw [hcast, hre]; split_ifs <;> simp
  -- Fourth moments of `W` and `colAj`
  have hW4 (j : Fin n) (u : Fin r) : ∫ ω, (W ω j u) ^ 4 ∂P ≤ CW / (n : ℝ) ^ 2 :=
    (integral_W_pow_four_eight_le hZ hZ_bdd hB1 hM4 hU₁_ortho j u).1
  have haj4 (j : Fin n) :
      ∫ ω, ‖colAj B U₁ z j (cols ω) t‖ ^ 4 ∂P ≤
        CW ^ 2 * (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) ^ 2 / (n : ℝ) ^ 2 := by
    let g4 : (Fin n → Fin p → ℝ) → ℝ :=
      fun Y ↦ ‖colAj B U₁ z j (clampCols B_ent Y) t‖ ^ 4
    have hg4_meas : Measurable g4 :=
      ((measurable_colAj B U₁ z j t).comp (measurable_clampCols B_ent)).norm.pow_const 4
    have hg4_bdd (Y : Fin n → Fin p → ℝ) : |g4 Y| ≤ Cat ^ 4 := by
      dsimp only [g4]; rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_colAj_clampCols_le hB U₁ hB0 hz j t Y) 4
    have hpush :
        ∫ ω, ‖colAj B U₁ z j (cols ω) t‖ ^ 4 ∂P = ∫ Y, g4 Y ∂Measure.pi μ := by
      have hcongr (ω : Ω) : ‖colAj B U₁ z j (cols ω) t‖ ^ 4 = g4 (cols ω) := by
        dsimp only [g4]; rw [hcl_eq ω]
      simp_rw [hcongr]
      exact (integral_map hcols_meas hg4_meas.aestronglyMeasurable).symm.trans (by rw [hmap])
    rw [hpush, ← integral_coordExpect μ j hg4_meas hg4_bdd]
    have hce (Y : Fin n → Fin p → ℝ) :
        coordExpect μ j g4 Y ≤
          CW * ((n : ℝ)⁻¹ * ‖B‖ * (2 * ‖z‖ / z.im ^ 2)) ^ 2 *
            (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l t) ^ 2) ^ 2 :=
      (coordExpect_colAj_pow_four_eight_le hB hZ hZ_bdd hB1 hM4 U₁ hz j t Y).1
    have hsum_sq_int :
        ∫ Y, (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l t) ^ 2) ^ 2
            ∂Measure.pi μ ≤ CW := by
      have hmS : Measurable (fun Y : Fin n → Fin p → ℝ ↦
          (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l t) ^ 2) ^ 2) :=
        (Finset.measurable_sum _ fun l _ ↦
          ((measurable_colW U₁ l t).comp (measurable_clampCols B_ent)).pow_const 2).pow_const 2
      have hback :
          ∫ Y, (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l t) ^ 2) ^ 2 ∂Measure.pi μ =
            ∫ ω, (∑ l : Fin n, (W ω l t) ^ 2) ^ 2 ∂P := by
        have hpi := integral_map hcols_meas hmS.aestronglyMeasurable
        rw [hmap] at hpi
        exact hpi.trans (integral_congr_ae (ae_of_all _ fun ω ↦ by
          dsimp only; rw [hcl_eq ω, ← hW_eq ω]))
      rw [hback]
      have hpt (ω : Ω) :
          (∑ l : Fin n, (W ω l t) ^ 2) ^ 2 ≤ (n : ℝ) * ∑ l : Fin n, (W ω l t) ^ 4 := by
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
          (fun _ ↦ (1 : ℝ)) (fun l ↦ (W ω l t) ^ 2)
        have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hcs 2
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, mul_pow, ← pow_mul] at hsq
        rwa [Real.sq_sqrt (Nat.cast_nonneg n),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ (even_two_mul 2).pow_nonneg _)] at hsq
      have hint_W4 (l : Fin n) : Integrable (fun ω ↦ (W ω l t) ^ 4) P :=
        Integrable.of_bound
          ((((measurable_colW U₁ l t).pow_const 4).comp_aemeasurable hcols_meas).congr
            (ae_of_all _ fun ω ↦ by simp [hW_eq ω])).aestronglyMeasurable
          (Ct ^ 4) (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hW_abs_t ω l) 4)
      have hint_L : Integrable (fun ω ↦ (∑ l : Fin n, (W ω l t) ^ 2) ^ 2) P :=
        Integrable.of_bound
          ((hmS.comp_aemeasurable hcols_meas).congr
            (ae_of_all _ fun ω ↦ by simp [hcl_eq ω, ← hW_eq ω])).aestronglyMeasurable
          (((n : ℝ) * Ct ^ 2) ^ 2) (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ 2
            exact (Finset.sum_le_card_nsmul Finset.univ _ (Ct ^ 2) fun l _ ↦ by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hW_abs_t ω l) 2).trans_eq
              (by simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      calc ∫ ω, (∑ l : Fin n, (W ω l t) ^ 2) ^ 2 ∂P
          ≤ ∫ ω, (n : ℝ) * ∑ l : Fin n, (W ω l t) ^ 4 ∂P :=
            integral_mono hint_L ((integrable_finsetSum _ fun l _ ↦ hint_W4 l).const_mul _) hpt
        _ = (n : ℝ) * ∑ l : Fin n, ∫ ω, (W ω l t) ^ 4 ∂P := by
            rw [integral_const_mul, integral_finsetSum _ fun l _ ↦ hint_W4 l]
        _ ≤ (n : ℝ) * ∑ _ : Fin n, (CW / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hW4 l t) hn_pos.le
        _ = CW := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
    have hint_ce : Integrable (coordExpect μ j g4) (Measure.pi μ) :=
      Integrable.of_bound (measurable_coordExpect μ j hg4_meas).aestronglyMeasurable (Cat ^ 4)
        (ae_of_all _ fun Y ↦ by
          rw [Real.norm_of_nonneg (by
            rw [coordExpect_def]; exact integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4),
            coordExpect_def]
          have hm_u : Measurable (fun x : Fin p → ℝ ↦ g4 (Function.update Y j x)) :=
            hg4_meas.comp ((measurePreserving_update μ j).measurable.comp
              (measurable_const.prodMk measurable_id))
          exact (integral_mono
            (Integrable.of_bound hm_u.aestronglyMeasurable (Cat ^ 4)
              (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hg4_bdd _)))
            (integrable_const _) fun _ ↦ (le_abs_self _).trans (hg4_bdd _)).trans_eq (by simp))
    have hint_rhs : Integrable (fun Y : Fin n → Fin p → ℝ ↦
        CW * ((n : ℝ)⁻¹ * ‖B‖ * (2 * ‖z‖ / z.im ^ 2)) ^ 2 *
          (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l t) ^ 2) ^ 2) (Measure.pi μ) :=
      (Integrable.of_bound
        ((Finset.measurable_sum _ fun l _ ↦
          ((measurable_colW U₁ l t).comp (measurable_clampCols B_ent)).pow_const 2).pow_const
          2).aestronglyMeasurable (((n : ℝ) * Ct ^ 2) ^ 2)
        (ae_of_all _ fun Y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ 2
          exact (Finset.sum_le_card_nsmul Finset.univ _ (Ct ^ 2) fun l _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_colW_clampCols_le U₁ hB0 l t Y) 2).trans_eq
            (by simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))).const_mul _
    calc ∫ Y, coordExpect μ j g4 Y ∂Measure.pi μ
        ≤ ∫ Y, CW * ((n : ℝ)⁻¹ * ‖B‖ * (2 * ‖z‖ / z.im ^ 2)) ^ 2 *
            (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l t) ^ 2) ^ 2 ∂Measure.pi μ :=
          integral_mono hint_ce hint_rhs hce
      _ = CW * ((n : ℝ)⁻¹ * ‖B‖ * (2 * ‖z‖ / z.im ^ 2)) ^ 2 *
            ∫ Y, (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l t) ^ 2) ^ 2
              ∂Measure.pi μ :=
          integral_const_mul _ _
      _ ≤ CW * ((n : ℝ)⁻¹ * ‖B‖ * (2 * ‖z‖ / z.im ^ 2)) ^ 2 * CW :=
          mul_le_mul_of_nonneg_left hsum_sq_int (by positivity)
      _ = CW ^ 2 * (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) ^ 2 / (n : ℝ) ^ 2 := by ring
  -- Expand `Wℂᵀ * compRes Y z * Wℂ` via `bilinear_compRes_eq_sum_loo` and split `β_j`
  let dβ : Fin n → Ω → ℂ := fun j ω ↦ looBeta (scaledSqrtMul B (Z ω)) j z - β₀
  have hdβ_am (j : Fin n) : AEMeasurable (dβ j) P :=
    (((measurable_looBeta_matrixOfCols hB j hz.ne').sub
      (measurable_const (a := β₀))).comp_aemeasurable hcols_meas).congr
      (ae_of_all _ fun ω ↦ by simp [dβ, hZ_eq ω])
  have hdβ_bd (j : Fin n) (ω : Ω) : ‖dβ j ω‖ ≤ 2 * cZ := by
    have hβj : ‖looBeta (scaledSqrtMul B (Z ω)) j z‖ ≤ cZ :=
      norm_looBeta_le (scaledSqrtMul B (Z ω)) j hz
    have hβ0 : ‖β₀‖ ≤ cZ := by
      dsimp only [β₀, cZ]; rw [norm_mul, norm_neg, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (mean_companionStieltjes_props hB hZ.aemeasurable_entry hz).2.2 (norm_nonneg z)
    exact (norm_sub_le _ _).trans (by linarith)
  have hdβ2 (j : Fin n) : ∫ ω, ‖dβ j ω‖ ^ 2 ∂P ≤ Cβ / (n : ℝ) :=
    integral_norm_looBeta_sub_mean_sq_le hB hZ hZ_bdd hB1 hM4 hz j
  have hWs_am (j : Fin n) : AEMeasurable (fun ω ↦ (W ω j s : ℂ)) P :=
    ((Complex.continuous_ofReal.measurable.comp (measurable_colW U₁ j s)).comp_aemeasurable
      hcols_meas).congr (ae_of_all _ fun ω ↦ by simp [hW_eq ω])
  have hWt_am (j : Fin n) : AEMeasurable (fun ω ↦ (W ω j t : ℂ)) P :=
    ((Complex.continuous_ofReal.measurable.comp (measurable_colW U₁ j t)).comp_aemeasurable
      hcols_meas).congr (ae_of_all _ fun ω ↦ by simp [hW_eq ω])
  have haj_am (j : Fin n) : AEMeasurable (fun ω ↦ colAj B U₁ z j (cols ω) t) P :=
    (measurable_colAj B U₁ z j t).comp_aemeasurable hcols_meas
  let tA (j : Fin n) (ω : Ω) : ℂ := mbar * ((W ω j s : ℂ) * (W ω j t : ℂ))
  let tB (j : Fin n) (ω : Ω) : ℂ := -(dβ j ω / z) * (W ω j s : ℂ) * (W ω j t : ℂ)
  let tC (j : Fin n) (ω : Ω) : ℂ :=
    z⁻¹ * β₀ * ((W ω j s : ℂ) * colAj B U₁ z j (cols ω) t)
  let tD (j : Fin n) (ω : Ω) : ℂ :=
    z⁻¹ * (dβ j ω * (W ω j s : ℂ) * colAj B U₁ z j (cols ω) t)
  have hint_A (j : Fin n) : Integrable (tA j) P :=
    Integrable.of_bound
      (aemeasurable_const.mul ((hWs_am j).mul (hWt_am j))).aestronglyMeasurable
      (‖mbar‖ * (Cs * Ct)) (ae_of_all _ fun ω ↦ by
        dsimp only [tA]; rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hW_abs_s ω j) (hW_abs_t ω j) (abs_nonneg _) (by positivity))
          (norm_nonneg _))
  have hint_B (j : Fin n) : Integrable (tB j) P :=
    Integrable.of_bound
      ((((hdβ_am j).div_const z).neg.mul (hWs_am j)).mul (hWt_am j)).aestronglyMeasurable
      (2 * cZ / ‖z‖ * Cs * Ct) (ae_of_all _ fun ω ↦ by
        dsimp only [tB]; rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul
          (mul_le_mul (div_le_div_of_nonneg_right (hdβ_bd j ω) (norm_nonneg z))
            (hW_abs_s ω j) (abs_nonneg _) (by positivity))
          (hW_abs_t ω j) (abs_nonneg _) (by positivity))
  have hint_C (j : Fin n) : Integrable (tC j) P :=
    Integrable.of_bound
      (aemeasurable_const.mul ((hWs_am j).mul (haj_am j))).aestronglyMeasurable
      (‖z⁻¹ * β₀‖ * (Cs * Cat)) (ae_of_all _ fun ω ↦ by
        dsimp only [tC]
        rw [norm_mul (z⁻¹ * β₀), norm_mul (W ω j s : ℂ), Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hW_abs_s ω j) (haj_bd ω j) (norm_nonneg _) (by positivity))
          (norm_nonneg _))
  have hint_D (j : Fin n) : Integrable (tD j) P :=
    Integrable.of_bound
      (aemeasurable_const.mul
        (((hdβ_am j).mul (hWs_am j)).mul (haj_am j))).aestronglyMeasurable
      (‖z‖⁻¹ * (2 * cZ * Cs * Cat)) (ae_of_all _ fun ω ↦ by
        dsimp only [tD]; rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul (hdβ_bd j ω) (hW_abs_s ω j) (abs_nonneg _) (by positivity))
            (haj_bd ω j) (norm_nonneg _) (by positivity)) (inv_nonneg.mpr (norm_nonneg z)))
  have hsplit (ω : Ω) :
      (((W ω).map Complex.ofReal)ᵀ * compRes (scaledSqrtMul B (Z ω)) z *
          (W ω).map Complex.ofReal) s t =
        (∑ j : Fin n, tA j ω) + (∑ j : Fin n, tB j ω) +
          (∑ j : Fin n, tC j ω) + (∑ j : Fin n, tD j ω) := by
    have hloo := bilinear_compRes_eq_sum_loo (scaledSqrtMul B (Z ω)) (W ω) hz.ne' s t
    dsimp only at hloo
    rw [hloo]
    have haj_same (j : Fin n) :
        ((zeroCol (scaledSqrtMul B (Z ω)) j).map Complex.ofReal *
          (zeroRow (W ω) j).map Complex.ofReal)ᵀ *ᵥ
            (gramRes (zeroCol (scaledSqrtMul B (Z ω)) j) z *ᵥ
              colVecC (scaledSqrtMul B (Z ω)) j) = colAj B U₁ z j (cols ω) := by
      dsimp only [colAj]; rw [hZ_eq ω, ← hW_eq ω]
    simp_rw [haj_same, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [tA, tB, tC, tD, dβ, β₀]
    field_simp [hz0]; ring
  have hsum_int :
      (∫ ω, (((W ω).map Complex.ofReal)ᵀ * compRes (scaledSqrtMul B (Z ω)) z *
          (W ω).map Complex.ofReal) s t ∂P) - (if s = t then mbar else 0) =
        (∑ j : Fin n, ∫ ω, tB j ω ∂P) + ∑ j : Fin n, ∫ ω, tD j ω ∂P := by
    simp_rw [hsplit]
    have hIA := integrable_finsetSum (Finset.univ : Finset (Fin n)) fun j _ ↦ hint_A j
    have hIB := integrable_finsetSum (Finset.univ : Finset (Fin n)) fun j _ ↦ hint_B j
    have hIC := integrable_finsetSum (Finset.univ : Finset (Fin n)) fun j _ ↦ hint_C j
    have hID := integrable_finsetSum (Finset.univ : Finset (Fin n)) fun j _ ↦ hint_D j
    have hIAB : Integrable (fun ω ↦
        (∑ j : Fin n, tA j ω) + ∑ j : Fin n, tB j ω) P := hIA.add hIB
    have hIABC : Integrable (fun ω ↦
        (∑ j : Fin n, tA j ω) + (∑ j : Fin n, tB j ω) +
          ∑ j : Fin n, tC j ω) P := hIAB.add hIC
    rw [integral_add hIABC hID, integral_add hIAB hIC, integral_add hIA hIB,
      integral_finsetSum _ fun j _ ↦ hint_A j, integral_finsetSum _ fun j _ ↦ hint_B j,
      integral_finsetSum _ fun j _ ↦ hint_C j, integral_finsetSum _ fun j _ ↦ hint_D j]
    have hA_val : ∑ j : Fin n, ∫ ω, tA j ω ∂P = if s = t then mbar else 0 := by
      have hterm (j : Fin n) :
          ∫ ω, tA j ω ∂P = mbar * (if s = t then ((n : ℂ)⁻¹) else 0) := by
        dsimp only [tA]; rw [integral_const_mul, hWW_mean j]
      simp_rw [hterm]
      split_ifs with hst
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.cast_pos.mp hn_pos).ne'
        field_simp [hnC]
      · simp
    have hC_val : ∑ j : Fin n, ∫ ω, tC j ω ∂P = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only [tC]; rw [integral_const_mul, hcross_zero j, mul_zero]
    rw [hA_val, hC_val]; ring
  rw [hsum_int]
  -- Bound `‖∑ j, ∫ tB j‖` and `‖∑ j, ∫ tD j‖` via Cauchy–Schwarz
  have hsqrt_CW_le : Real.sqrt CW ≤ 1 + CW := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩; nlinarith
  have hsqrt_CW3_le : Real.sqrt (Real.sqrt CW * CW) ≤ 1 + CW := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    have h1 : Real.sqrt CW * CW ≤ (1 + CW) * CW :=
      mul_le_mul_of_nonneg_right hsqrt_CW_le hCW_nn
    nlinarith
  have hB_term (j : Fin n) :
      ‖∫ ω, tB j ω ∂P‖ ≤
        ‖z‖⁻¹ * Real.sqrt Cβ * (1 + CW) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have h1 :
        ‖∫ ω, tB j ω ∂P‖ ≤
          ‖z‖⁻¹ * ∫ ω, ‖dβ j ω‖ * (|W ω j s| * |W ω j t|) ∂P := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [tB]
      rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, div_eq_mul_inv]; ring
    have hf2 : Integrable (fun ω ↦ ‖dβ j ω‖ ^ 2) P :=
      Integrable.of_bound ((hdβ_am j).norm.pow_const 2).aestronglyMeasurable ((2 * cZ) ^ 2)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hdβ_bd j ω) 2)
    have hWs_abs_m : Measurable (fun Y : Fin n → Fin p → ℝ ↦ |colW n U₁ Y j s|) :=
      continuous_abs.measurable.comp (measurable_colW U₁ j s)
    have hWt_abs_m : Measurable (fun Y : Fin n → Fin p → ℝ ↦ |colW n U₁ Y j t|) :=
      continuous_abs.measurable.comp (measurable_colW U₁ j t)
    have hg2 : Integrable (fun ω ↦ (|W ω j s| * |W ω j t|) ^ 2) P :=
      Integrable.of_bound
        ((((hWs_abs_m.mul hWt_abs_m).pow_const 2).comp_aemeasurable hcols_meas).congr
          (ae_of_all _ fun ω ↦ by simp [hW_eq ω])).aestronglyMeasurable
        ((Cs * Ct) ^ 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul (hW_abs_s ω j) (hW_abs_t ω j) (abs_nonneg _) (by positivity)) 2)
    have hfg : Integrable (fun ω ↦ ‖dβ j ω‖ * (|W ω j s| * |W ω j t|)) P :=
      Integrable.of_bound
        (((hdβ_am j).norm).mul
          (((hWs_abs_m.mul hWt_abs_m).comp_aemeasurable hcols_meas).congr
            (ae_of_all _ fun ω ↦ by simp [hW_eq ω]))).aestronglyMeasurable
        (2 * cZ * (Cs * Ct)) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul (hdβ_bd j ω)
            (mul_le_mul (hW_abs_s ω j) (hW_abs_t ω j) (abs_nonneg _) (by positivity))
            (by positivity) (by positivity))
    have hcs := integral_mul_le_sqrt_mul_sqrt (fun ω ↦ norm_nonneg (dβ j ω))
      (fun ω ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) hf2 hg2 hfg
    have hWst : ∫ ω, (|W ω j s| * |W ω j t|) ^ 2 ∂P ≤ CW / (n : ℝ) ^ 2 := by
      have hpt (ω : Ω) :
          (|W ω j s| * |W ω j t|) ^ 2 ≤ ((W ω j s) ^ 4 + (W ω j t) ^ 4) / 2 := by
        have hs2 : |W ω j s| ^ 2 = (W ω j s) ^ 2 := sq_abs _
        have ht2 : |W ω j t| ^ 2 = (W ω j t) ^ 2 := sq_abs _
        rw [mul_pow, hs2, ht2]
        nlinarith [sq_nonneg ((W ω j s) ^ 2 - (W ω j t) ^ 2)]
      have hint_s4 : Integrable (fun ω ↦ (W ω j s) ^ 4) P :=
        Integrable.of_bound
          ((((measurable_colW U₁ j s).pow_const 4).comp_aemeasurable hcols_meas).congr
            (ae_of_all _ fun ω ↦ by simp [hW_eq ω])).aestronglyMeasurable
          (Cs ^ 4) (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hW_abs_s ω j) 4)
      have hint_t4 : Integrable (fun ω ↦ (W ω j t) ^ 4) P :=
        Integrable.of_bound
          ((((measurable_colW U₁ j t).pow_const 4).comp_aemeasurable hcols_meas).congr
            (ae_of_all _ fun ω ↦ by simp [hW_eq ω])).aestronglyMeasurable
          (Ct ^ 4) (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hW_abs_t ω j) 4)
      calc ∫ ω, (|W ω j s| * |W ω j t|) ^ 2 ∂P
          ≤ ∫ ω, ((W ω j s) ^ 4 + (W ω j t) ^ 4) / 2 ∂P :=
            integral_mono hg2 ((hint_s4.add hint_t4).div_const 2) hpt
        _ = ((∫ ω, (W ω j s) ^ 4 ∂P) + (∫ ω, (W ω j t) ^ 4 ∂P)) / 2 := by
            rw [integral_div, integral_add hint_s4 hint_t4]
        _ ≤ (CW / (n : ℝ) ^ 2 + CW / (n : ℝ) ^ 2) / 2 :=
            div_le_div_of_nonneg_right (add_le_add (hW4 j s) (hW4 j t)) zero_le_two
        _ = CW / (n : ℝ) ^ 2 := by ring
    refine h1.trans ((mul_le_mul_of_nonneg_left hcs (by positivity)).trans ?_)
    have hsq1 :
        Real.sqrt (∫ ω, ‖dβ j ω‖ ^ 2 ∂P) ≤ Real.sqrt Cβ / Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_div hCβ_nn]; exact Real.sqrt_le_sqrt (hdβ2 j)
    have hsq2 :
        Real.sqrt (∫ ω, (|W ω j s| * |W ω j t|) ^ 2 ∂P) ≤ Real.sqrt CW / (n : ℝ) := by
      calc Real.sqrt (∫ ω, (|W ω j s| * |W ω j t|) ^ 2 ∂P)
          ≤ Real.sqrt (CW / (n : ℝ) ^ 2) := Real.sqrt_le_sqrt hWst
        _ = Real.sqrt CW / (n : ℝ) := by
            rw [Real.sqrt_div hCW_nn, Real.sqrt_sq hn_pos.le]
    calc ‖z‖⁻¹ * (Real.sqrt (∫ ω, ‖dβ j ω‖ ^ 2 ∂P) *
            Real.sqrt (∫ ω, (|W ω j s| * |W ω j t|) ^ 2 ∂P))
        ≤ ‖z‖⁻¹ * ((Real.sqrt Cβ / Real.sqrt (n : ℝ)) * (Real.sqrt CW / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)) (by positivity)
      _ ≤ ‖z‖⁻¹ * ((Real.sqrt Cβ / Real.sqrt (n : ℝ)) * ((1 + CW) / (n : ℝ))) := by
          gcongr
      _ = ‖z‖⁻¹ * Real.sqrt Cβ * (1 + CW) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
  have hD_term (j : Fin n) :
      ‖∫ ω, tD j ω ∂P‖ ≤
        ‖z‖⁻¹ * Real.sqrt Cβ * (1 + CW) * Real.sqrt (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) /
          ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have h1 :
        ‖∫ ω, tD j ω ∂P‖ ≤
          ‖z‖⁻¹ *
            ∫ ω, ‖dβ j ω‖ * (|W ω j s| * ‖colAj B U₁ z j (cols ω) t‖) ∂P := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [tD]
      rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
    have hf2 : Integrable (fun ω ↦ ‖dβ j ω‖ ^ 2) P :=
      Integrable.of_bound ((hdβ_am j).norm.pow_const 2).aestronglyMeasurable ((2 * cZ) ^ 2)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hdβ_bd j ω) 2)
    have hWs_abs_am : AEMeasurable (fun ω ↦ |W ω j s|) P :=
      ((continuous_abs.measurable.comp (measurable_colW U₁ j s)).comp_aemeasurable
        hcols_meas).congr (ae_of_all _ fun ω ↦ by simp [hW_eq ω])
    have hg2 : Integrable (fun ω ↦ (|W ω j s| * ‖colAj B U₁ z j (cols ω) t‖) ^ 2) P :=
      Integrable.of_bound
        ((hWs_abs_am.mul (haj_am j).norm).pow_const 2).aestronglyMeasurable
        ((Cs * Cat) ^ 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul (hW_abs_s ω j) (haj_bd ω j) (norm_nonneg _) (by positivity)) 2)
    have hfg :
        Integrable
          (fun ω ↦ ‖dβ j ω‖ * (|W ω j s| * ‖colAj B U₁ z j (cols ω) t‖)) P :=
      Integrable.of_bound
        (((hdβ_am j).norm).mul (hWs_abs_am.mul (haj_am j).norm)).aestronglyMeasurable
        (2 * cZ * (Cs * Cat)) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul (hdβ_bd j ω)
            (mul_le_mul (hW_abs_s ω j) (haj_bd ω j) (norm_nonneg _) (by positivity))
            (by positivity) (by positivity))
    have hcs1 := integral_mul_le_sqrt_mul_sqrt (fun ω ↦ norm_nonneg (dβ j ω))
      (fun ω ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)) hf2 hg2 hfg
    -- Second Cauchy–Schwarz for `∫ W_{j,s}^2 * ‖a_{j,t}‖^2`
    have hint_s4 : Integrable (fun ω ↦ ((W ω j s) ^ 2) ^ 2) P :=
      Integrable.of_bound
        ((hWs_abs_am.pow_const 4).congr (ae_of_all _ fun ω ↦ by
          dsimp only
          rw [show (4 : ℕ) = 2 * 2 from rfl, (even_two_mul 2).pow_abs]
          ring)).aestronglyMeasurable
        (Cs ^ 4) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← pow_mul,
            ← (even_two_mul 2).pow_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hW_abs_s ω j) 4)
    have hint_a4 : Integrable (fun ω ↦ (‖colAj B U₁ z j (cols ω) t‖ ^ 2) ^ 2) P :=
      Integrable.of_bound (((haj_am j).norm.pow_const 2).pow_const 2).aestronglyMeasurable
        (Cat ^ 4) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← pow_mul]
          exact pow_le_pow_left₀ (norm_nonneg _) (haj_bd ω j) 4)
    have hprod_eq (ω : Ω) :
        (|W ω j s| * ‖colAj B U₁ z j (cols ω) t‖) ^ 2 =
          (W ω j s) ^ 2 * ‖colAj B U₁ z j (cols ω) t‖ ^ 2 := by
      rw [mul_pow, sq_abs]
    have hcs2 :
        ∫ ω, (|W ω j s| * ‖colAj B U₁ z j (cols ω) t‖) ^ 2 ∂P ≤
          Real.sqrt CW * CW * (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) / (n : ℝ) ^ 2 := by
      simp_rw [hprod_eq]
      have h2 := integral_mul_le_sqrt_mul_sqrt (fun ω ↦ sq_nonneg (W ω j s))
        (fun ω ↦ sq_nonneg ‖colAj B U₁ z j (cols ω) t‖) hint_s4 hint_a4
        (by simpa only [hprod_eq] using hg2)
      refine h2.trans ?_
      have hs4 : ∫ ω, ((W ω j s) ^ 2) ^ 2 ∂P ≤ CW / (n : ℝ) ^ 2 := by
        simpa [← pow_mul] using hW4 j s
      have ha4 : ∫ ω, (‖colAj B U₁ z j (cols ω) t‖ ^ 2) ^ 2 ∂P ≤
          CW ^ 2 * (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) ^ 2 / (n : ℝ) ^ 2 := by
        simpa [← pow_mul] using haj4 j
      calc Real.sqrt (∫ ω, ((W ω j s) ^ 2) ^ 2 ∂P) *
              Real.sqrt (∫ ω, (‖colAj B U₁ z j (cols ω) t‖ ^ 2) ^ 2 ∂P)
          ≤ Real.sqrt (CW / (n : ℝ) ^ 2) *
              Real.sqrt (CW ^ 2 * (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) ^ 2 / (n : ℝ) ^ 2) :=
            mul_le_mul (Real.sqrt_le_sqrt hs4) (Real.sqrt_le_sqrt ha4)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = (Real.sqrt CW / (n : ℝ)) *
              (CW * (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) / (n : ℝ)) := by
            rw [Real.sqrt_div hCW_nn, Real.sqrt_sq hn_pos.le,
              Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _),
              Real.sqrt_sq hCW_nn, Real.sqrt_sq (by positivity), Real.sqrt_sq hn_pos.le]
        _ = Real.sqrt CW * CW * (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) / (n : ℝ) ^ 2 := by ring
    refine h1.trans ((mul_le_mul_of_nonneg_left hcs1 (by positivity)).trans ?_)
    have hsq1 :
        Real.sqrt (∫ ω, ‖dβ j ω‖ ^ 2 ∂P) ≤ Real.sqrt Cβ / Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_div hCβ_nn]; exact Real.sqrt_le_sqrt (hdβ2 j)
    have hsq2 :
        Real.sqrt (∫ ω, (|W ω j s| * ‖colAj B U₁ z j (cols ω) t‖) ^ 2 ∂P) ≤
          (1 + CW) * Real.sqrt (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) / (n : ℝ) := by
      calc Real.sqrt (∫ ω, (|W ω j s| * ‖colAj B U₁ z j (cols ω) t‖) ^ 2 ∂P)
          ≤ Real.sqrt
              (Real.sqrt CW * CW * (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) / (n : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt hcs2
        _ = Real.sqrt (Real.sqrt CW * CW) *
              Real.sqrt (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) / (n : ℝ) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_sq hn_pos.le]
        _ ≤ (1 + CW) * Real.sqrt (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) / (n : ℝ) := by gcongr
    calc ‖z‖⁻¹ * (Real.sqrt (∫ ω, ‖dβ j ω‖ ^ 2 ∂P) *
            Real.sqrt (∫ ω, (|W ω j s| * ‖colAj B U₁ z j (cols ω) t‖) ^ 2 ∂P))
        ≤ ‖z‖⁻¹ * ((Real.sqrt Cβ / Real.sqrt (n : ℝ)) *
            ((1 + CW) * Real.sqrt (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)) (by positivity)
      _ = ‖z‖⁻¹ * Real.sqrt Cβ * (1 + CW) * Real.sqrt (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) /
            ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
  calc ‖(∑ j : Fin n, ∫ ω, tB j ω ∂P) + ∑ j : Fin n, ∫ ω, tD j ω ∂P‖
      ≤ ‖∑ j : Fin n, ∫ ω, tB j ω ∂P‖ + ‖∑ j : Fin n, ∫ ω, tD j ω ∂P‖ :=
        norm_add_le _ _
    _ ≤ (∑ j : Fin n, ‖∫ ω, tB j ω ∂P‖) + ∑ j : Fin n, ‖∫ ω, tD j ω ∂P‖ :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ (∑ _ : Fin n,
            ‖z‖⁻¹ * Real.sqrt Cβ * (1 + CW) / ((n : ℝ) * Real.sqrt (n : ℝ))) +
        ∑ _ : Fin n, ‖z‖⁻¹ * Real.sqrt Cβ * (1 + CW) *
          Real.sqrt (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) / ((n : ℝ) * Real.sqrt (n : ℝ)) :=
        add_le_add (Finset.sum_le_sum fun j _ ↦ hB_term j)
          (Finset.sum_le_sum fun j _ ↦ hD_term j)
    _ = ‖z‖⁻¹ * Real.sqrt Cβ * (1 + CW) *
          (1 + Real.sqrt (‖B‖ * (2 * ‖z‖ / z.im ^ 2))) / Real.sqrt (n : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne', hsqrt_pos.ne']

end BilinearMeanAndFourthMoment

end ProbabilityTheory
