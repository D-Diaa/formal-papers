module

public import PaperLib.Probability.SpikedSampleCovariance.BilinearResolvent

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

/-!
# Fourth-Moment Concentration and Almost-Sure Convergence of Bilinear Companion Resolvents

This module establishes the fourth-moment leave-one-out concentration bound
`bilinear_compRes_fourth_moment_le` (`O(n^{-2} + B_ent^4 / n^3)`) and combines it with
`bilinear_compRes_mean_bound` and Borel–Cantelli to prove almost-sure convergence of the `r × r`
bilinear companion resolvent on `ℂ⁺` (`ae_tendsto_bilinear_compRes_stdTrunc`).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

section BilinearConcentration

private lemma integrable_sum_sq_colW_pow_four {p n r : ℕ} [Nonempty (Fin n)]
    {μ : Fin n → Measure (Fin p → ℝ)} [∀ l, IsProbabilityMeasure (μ l)]
    (U₁ : Matrix (Fin p) (Fin r) ℝ) {B_ent : ℝ} (hB0 : 0 ≤ B_ent) (u : Fin r) :
    Integrable (fun Y : Fin n → Fin p → ℝ ↦
      (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l u) ^ 2) ^ 4) (Measure.pi μ) := by
  set Cu : ℝ := (Real.sqrt (n : ℝ))⁻¹ * (∑ i : Fin p, |U₁ i u|) * B_ent
  exact Integrable.of_bound
    ((Finset.measurable_sum _ fun l _ ↦
      ((measurable_colW U₁ l u).comp (measurable_clampCols B_ent)).pow_const 2).pow_const
      4).aestronglyMeasurable (((n : ℝ) * Cu ^ 2) ^ 4) (ae_of_all _ fun Y ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) 4)]
      refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ 4
      exact (Finset.sum_le_card_nsmul Finset.univ _ (Cu ^ 2) fun l _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_colW_clampCols_le U₁ hB0 l u Y) 2).trans_eq
        (by simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))

private def bilinearF {p n r : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (U₁ : Matrix (Fin p) (Fin r) ℝ) (B_ent : ℝ) (z : ℂ) (s t : Fin r)
    (Y : Fin n → Fin p → ℝ) : ℂ :=
  let Yc := clampCols B_ent Y
  (((colW n U₁ Yc).map Complex.ofReal)ᵀ *
    compRes (scaledSqrtMul B (matrixOfCols Yc)) z *
    (colW n U₁ Yc).map Complex.ofReal) s t

private def bilinearG {p n r : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (U₁ : Matrix (Fin p) (Fin r) ℝ) (B_ent : ℝ) (z : ℂ) (s t : Fin r) (j : Fin n)
    (Y : Fin n → Fin p → ℝ) : ℂ :=
  let Yc := clampCols B_ent Y
  (((zeroRow (colW n U₁ Yc) j).map Complex.ofReal)ᵀ *
    compRes (zeroCol (scaledSqrtMul B (matrixOfCols Yc)) j) z *
    (zeroRow (colW n U₁ Yc) j).map Complex.ofReal) s t

private lemma bilinearFG_props {p n r : ℕ} [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef)
    (U₁ : Matrix (Fin p) (Fin r) ℝ) {B_ent : ℝ} (hB0 : 0 ≤ B_ent)
    {z : ℂ} (hz : 0 < z.im) (s t : Fin r) :
    let F := bilinearF (n := n) B U₁ B_ent z s t
    let G := bilinearG (n := n) B U₁ B_ent z s t
    let Cs : ℝ := (Real.sqrt (n : ℝ))⁻¹ * (∑ i : Fin p, |U₁ i s|) * B_ent
    let Ct : ℝ := (Real.sqrt (n : ℝ))⁻¹ * (∑ i : Fin p, |U₁ i t|) * B_ent
    let CF : ℝ := (n : ℝ) * (n : ℝ) * Cs * z.im⁻¹ * Ct
    Measurable F ∧ (∀ j, Measurable (G j)) ∧ (∀ Y, ‖F Y‖ ≤ CF) ∧
    (∀ j Y, ‖G j Y‖ ≤ CF) ∧
    (∀ j Y x, G j (Function.update Y j x) = G j Y) ∧
    (∀ j Y, ‖F Y - G j Y‖ ^ 2 ≤ 4 * (z.im⁻¹) ^ 2 *
      ((colW n U₁ (clampCols B_ent Y) j s) ^ 4 +
        ‖colAj B U₁ z j (clampCols B_ent Y) s‖ ^ 4 +
        (colW n U₁ (clampCols B_ent Y) j t) ^ 4 +
        ‖colAj B U₁ z j (clampCols B_ent Y) t‖ ^ 4)) ∧
    (∀ j Y, ‖F Y - G j Y‖ ^ 4 ≤ 64 * (z.im⁻¹) ^ 4 *
      ((colW n U₁ (clampCols B_ent Y) j s) ^ 8 +
        ‖colAj B U₁ z j (clampCols B_ent Y) s‖ ^ 8 +
        (colW n U₁ (clampCols B_ent Y) j t) ^ 8 +
        ‖colAj B U₁ z j (clampCols B_ent Y) t‖ ^ 8)) := by
  intro F G Cs Ct CF
  have hz0 : z ≠ 0 := fun h ↦ hz.ne' (by simp [h])
  have hmW (l : Fin n) (u : Fin r) :
      Measurable
        (fun Y : Fin n → Fin p → ℝ ↦ (colW n U₁ (clampCols B_ent Y) l u : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_colW U₁ l u).comp (measurable_clampCols B_ent))
  have hF_meas : Measurable F := by
    have hmC :=
      (measurable_compRes_matrixOfCols (n := n) hB z).comp
        (measurable_clampCols (p := p) (n := n) B_ent)
    have hdef : F = fun Y ↦
        ∑ a : Fin n, ∑ b : Fin n,
          (colW n U₁ (clampCols B_ent Y) a s : ℂ) *
            compRes (scaledSqrtMul B (matrixOfCols (clampCols B_ent Y))) z a b *
            (colW n U₁ (clampCols B_ent Y) b t : ℂ) := by
      funext Y
      simp only [F, bilinearF, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hdef]
    exact Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
      ((hmW a s).mul (Matrix.measurable_apply.comp hmC)).mul (hmW b t)
  have hG_meas (j : Fin n) : Measurable (G j) := by
    have hupd_m : Measurable (fun Y : Fin n → Fin p → ℝ ↦
        Function.update (clampCols B_ent Y) j 0) :=
      measurable_pi_iff.2 fun l ↦ by
        by_cases hlj : l = j
        · subst hlj; simp [measurable_const]
        · have hrew : (fun Y : Fin n → Fin p → ℝ ↦
              Function.update (clampCols B_ent Y) j 0 l) =
              fun Y ↦ clampCols B_ent Y l :=
            funext fun Y ↦ Function.update_of_ne hlj _ _
          rw [hrew]; exact (measurable_pi_apply l).comp (measurable_clampCols B_ent)
    have hmC : Measurable (fun Y : Fin n → Fin p → ℝ ↦
        compRes (zeroCol (scaledSqrtMul B (matrixOfCols (clampCols B_ent Y))) j) z) := by
      have hrew : (fun Y : Fin n → Fin p → ℝ ↦
            compRes (zeroCol (scaledSqrtMul B (matrixOfCols (clampCols B_ent Y))) j) z) =
          fun Y ↦ compRes (scaledSqrtMul B
            (matrixOfCols (Function.update (clampCols B_ent Y) j 0))) z := by
        funext Y; rw [zeroCol_scaledSqrtMul_eq]
      rw [hrew]; exact (measurable_compRes_matrixOfCols (n := n) hB z).comp hupd_m
    have hmW0 (l : Fin n) (u : Fin r) : Measurable (fun Y : Fin n → Fin p → ℝ ↦
        (zeroRow (colW n U₁ (clampCols B_ent Y)) j l u : ℂ)) := by
      by_cases hlj : l = j
      · subst hlj; simp [zeroRow_apply_same, measurable_const]
      · simp_rw [zeroRow_apply_ne _ u hlj]; exact hmW l u
    have hdef : G j = fun Y ↦
        ∑ a : Fin n, ∑ b : Fin n,
          (zeroRow (colW n U₁ (clampCols B_ent Y)) j a s : ℂ) *
            compRes (zeroCol (scaledSqrtMul B (matrixOfCols (clampCols B_ent Y))) j) z a b *
            (zeroRow (colW n U₁ (clampCols B_ent Y)) j b t : ℂ) := by
      funext Y
      simp only [G, bilinearG, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hdef]
    exact Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
      ((hmW0 a s).mul (Matrix.measurable_apply.comp hmC)).mul (hmW0 b t)
  have hF_bdd (Y : Fin n → Fin p → ℝ) : ‖F Y‖ ≤ CF := by
    have hsum : F Y = ∑ a : Fin n, ∑ b : Fin n,
        (colW n U₁ (clampCols B_ent Y) a s : ℂ) *
          compRes (scaledSqrtMul B (matrixOfCols (clampCols B_ent Y))) z a b *
          (colW n U₁ (clampCols B_ent Y) b t : ℂ) := by
      simp only [F, bilinearF, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hsum]
    have hC_ent (a b : Fin n) :
        ‖compRes (scaledSqrtMul B (matrixOfCols (clampCols B_ent Y))) z a b‖ ≤ z.im⁻¹ :=
      (Matrix.norm_apply_le_l2_opNorm _ a b).trans
        (by simpa [abs_of_pos hz] using l2_opNorm_compRes_le _ hz.ne')
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _
      ((n : ℝ) * (Cs * z.im⁻¹ * Ct)) fun a _ ↦ (norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul Finset.univ _ (Cs * z.im⁻¹ * Ct) fun b _ ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (mul_le_mul (abs_colW_clampCols_le U₁ hB0 a s Y) (hC_ent a b)
          (norm_nonneg _) (by positivity)) (abs_colW_clampCols_le U₁ hB0 b t Y)
          (abs_nonneg _) (by positivity)).trans_eq
        (by simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))).trans_eq ?_)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, CF]; ring
  have hG_bdd (j : Fin n) (Y : Fin n → Fin p → ℝ) : ‖G j Y‖ ≤ CF := by
    have hsum : G j Y = ∑ a : Fin n, ∑ b : Fin n,
        (zeroRow (colW n U₁ (clampCols B_ent Y)) j a s : ℂ) *
          compRes (zeroCol (scaledSqrtMul B (matrixOfCols (clampCols B_ent Y))) j) z a b *
          (zeroRow (colW n U₁ (clampCols B_ent Y)) j b t : ℂ) := by
      simp only [G, bilinearG, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hsum]
    have hC_ent (a b : Fin n) :
        ‖compRes (zeroCol (scaledSqrtMul B (matrixOfCols (clampCols B_ent Y))) j) z a b‖ ≤
          z.im⁻¹ :=
      (Matrix.norm_apply_le_l2_opNorm _ a b).trans
        (by simpa [abs_of_pos hz] using l2_opNorm_compRes_le _ hz.ne')
    have hW0_bd (a : Fin n) (u : Fin r) :
        |zeroRow (colW n U₁ (clampCols B_ent Y)) j a u| ≤
          (Real.sqrt (n : ℝ))⁻¹ * (∑ i : Fin p, |U₁ i u|) * B_ent := by
      by_cases haj : a = j
      · subst haj; simp only [zeroRow_apply_same, abs_zero]; positivity
      · rw [zeroRow_apply_ne _ _ haj]; exact abs_colW_clampCols_le U₁ hB0 a u Y
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _
      ((n : ℝ) * (Cs * z.im⁻¹ * Ct)) fun a _ ↦ (norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul Finset.univ _ (Cs * z.im⁻¹ * Ct) fun b _ ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (mul_le_mul (hW0_bd a s) (hC_ent a b)
          (norm_nonneg _) (by positivity)) (hW0_bd b t) (abs_nonneg _)
          (by positivity)).trans_eq
        (by simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))).trans_eq ?_)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, CF]; ring
  have hG_indep (j : Fin n) (Y : Fin n → Fin p → ℝ) (x : Fin p → ℝ) :
      G j (Function.update Y j x) = G j Y := by
    dsimp only [G, bilinearG]
    have h1 :
        zeroCol (scaledSqrtMul B (matrixOfCols (clampCols B_ent (Function.update Y j x)))) j =
          zeroCol (scaledSqrtMul B (matrixOfCols (clampCols B_ent Y))) j := by
      rw [zeroCol_scaledSqrtMul_eq, zeroCol_scaledSqrtMul_eq]
      congr 2; ext l i
      by_cases hlj : l = j
      · subst hlj; simp
      · simp [Function.update_of_ne hlj, clampCols_apply]
    have h2 : zeroRow (colW n U₁ (clampCols B_ent (Function.update Y j x))) j =
        zeroRow (colW n U₁ (clampCols B_ent Y)) j := by
      ext l b
      by_cases hlj : l = j
      · subst hlj; simp [zeroRow_apply_same]
      · simp [zeroRow_apply_ne _ _ hlj, colW_def, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.transpose_apply, matrixOfCols_apply, clampCols_apply, Function.update_of_ne hlj]
    rw [h1, h2]
  have hΔ_sq (j : Fin n) (Y : Fin n → Fin p → ℝ) :
      ‖F Y - G j Y‖ ^ 2 ≤ 4 * (z.im⁻¹) ^ 2 *
        ((colW n U₁ (clampCols B_ent Y) j s) ^ 4 +
          ‖colAj B U₁ z j (clampCols B_ent Y) s‖ ^ 4 +
          (colW n U₁ (clampCols B_ent Y) j t) ^ 4 +
          ‖colAj B U₁ z j (clampCols B_ent Y) t‖ ^ 4) := by
    have hsub := bilinear_compRes_sub_loo
      (scaledSqrtMul B (matrixOfCols (clampCols B_ent Y)))
      (colW n U₁ (clampCols B_ent Y)) j hz.ne' s t
    dsimp only at hsub
    have hΔ_eq : F Y - G j Y =
        -(looBeta (scaledSqrtMul B (matrixOfCols (clampCols B_ent Y))) j z / z) *
          ((colW n U₁ (clampCols B_ent Y) j s : ℂ) - colAj B U₁ z j (clampCols B_ent Y) s) *
          ((colW n U₁ (clampCols B_ent Y) j t : ℂ) -
            colAj B U₁ z j (clampCols B_ent Y) t) := by
      simpa [F, G, bilinearF, bilinearG, colAj_def] using hsub
    have hβ_div : ‖looBeta (scaledSqrtMul B (matrixOfCols (clampCols B_ent Y))) j z / z‖ ≤
        z.im⁻¹ := by
      rw [norm_div]
      have hβ := norm_looBeta_le (scaledSqrtMul B (matrixOfCols (clampCols B_ent Y))) j hz
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      calc ‖looBeta (scaledSqrtMul B (matrixOfCols (clampCols B_ent Y))) j z‖ / ‖z‖
          ≤ (‖z‖ / z.im) / ‖z‖ := div_le_div_of_nonneg_right hβ hzn.le
        _ = z.im⁻¹ := by field_simp [hzn.ne', hz.ne']
    set xs := |colW n U₁ (clampCols B_ent Y) j s|
    set ys := ‖colAj B U₁ z j (clampCols B_ent Y) s‖
    set xt := |colW n U₁ (clampCols B_ent Y) j t|
    set yt := ‖colAj B U₁ z j (clampCols B_ent Y) t‖
    have h1 : ‖F Y - G j Y‖ ≤ z.im⁻¹ * ((xs + ys) * (xt + yt)) := by
      rw [hΔ_eq, norm_mul, norm_mul, norm_neg, mul_assoc]
      refine mul_le_mul hβ_div ?_ (by positivity) (by positivity)
      exact mul_le_mul
        ((norm_sub_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs]))
        ((norm_sub_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs]))
        (norm_nonneg _) (by positivity)
    have h2 : ‖F Y - G j Y‖ ^ 2 ≤ (z.im⁻¹) ^ 2 * ((xs + ys) ^ 2 * (xt + yt) ^ 2) := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rwa [mul_pow, mul_pow] at this
    have h3 : (xs + ys) ^ 2 * (xt + yt) ^ 2 ≤ 4 * (xs ^ 4 + ys ^ 4 + xt ^ 4 + yt ^ 4) := by
      have ha : (xs + ys) ^ 4 ≤ 8 * (xs ^ 4 + ys ^ 4) := by
        have hsq : (xs + ys) ^ 2 ≤ 2 * (xs ^ 2 + ys ^ 2) := by nlinarith [sq_nonneg (xs - ys)]
        have h4 : (xs + ys) ^ 4 ≤ (2 * (xs ^ 2 + ys ^ 2)) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
          exact pow_le_pow_left₀ (sq_nonneg _) hsq 2
        nlinarith [sq_nonneg (xs ^ 2 - ys ^ 2)]
      have hb : (xt + yt) ^ 4 ≤ 8 * (xt ^ 4 + yt ^ 4) := by
        have hsq : (xt + yt) ^ 2 ≤ 2 * (xt ^ 2 + yt ^ 2) := by nlinarith [sq_nonneg (xt - yt)]
        have h4 : (xt + yt) ^ 4 ≤ (2 * (xt ^ 2 + yt ^ 2)) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
          exact pow_le_pow_left₀ (sq_nonneg _) hsq 2
        nlinarith [sq_nonneg (xt ^ 2 - yt ^ 2)]
      have hab : (xs + ys) ^ 2 * (xt + yt) ^ 2 ≤ ((xs + ys) ^ 4 + (xt + yt) ^ 4) / 2 := by
        nlinarith [sq_nonneg ((xs + ys) ^ 2 - (xt + yt) ^ 2)]
      linarith
    have hxs4 : xs ^ 4 = (colW n U₁ (clampCols B_ent Y) j s) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, (even_two_mul 2).pow_abs]
    have hxt4 : xt ^ 4 = (colW n U₁ (clampCols B_ent Y) j t) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, (even_two_mul 2).pow_abs]
    rw [hxs4, hxt4] at h3
    calc ‖F Y - G j Y‖ ^ 2 ≤ (z.im⁻¹) ^ 2 * ((xs + ys) ^ 2 * (xt + yt) ^ 2) := h2
      _ ≤ (z.im⁻¹) ^ 2 * (4 * ((colW n U₁ (clampCols B_ent Y) j s) ^ 4 + ys ^ 4 +
            (colW n U₁ (clampCols B_ent Y) j t) ^ 4 + yt ^ 4)) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = 4 * (z.im⁻¹) ^ 2 * ((colW n U₁ (clampCols B_ent Y) j s) ^ 4 + ys ^ 4 +
            (colW n U₁ (clampCols B_ent Y) j t) ^ 4 + yt ^ 4) := by ring
  have hΔ_pow4 (j : Fin n) (Y : Fin n → Fin p → ℝ) :
      ‖F Y - G j Y‖ ^ 4 ≤ 64 * (z.im⁻¹) ^ 4 *
        ((colW n U₁ (clampCols B_ent Y) j s) ^ 8 +
          ‖colAj B U₁ z j (clampCols B_ent Y) s‖ ^ 8 +
          (colW n U₁ (clampCols B_ent Y) j t) ^ 8 +
          ‖colAj B U₁ z j (clampCols B_ent Y) t‖ ^ 8) := by
    have hsq4 (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
        sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
    have h1 := pow_le_pow_left₀ (sq_nonneg ‖F Y - G j Y‖) (hΔ_sq j Y) 2
    rw [← pow_mul, mul_pow, mul_pow, ← pow_mul] at h1
    refine h1.trans ?_
    have h2 := hsq4 ((colW n U₁ (clampCols B_ent Y) j s) ^ 4)
      (‖colAj B U₁ z j (clampCols B_ent Y) s‖ ^ 4)
      ((colW n U₁ (clampCols B_ent Y) j t) ^ 4)
      (‖colAj B U₁ z j (clampCols B_ent Y) t‖ ^ 4)
    have h3 : 4 ^ 2 * (z.im⁻¹) ^ 4 *
        ((colW n U₁ (clampCols B_ent Y) j s) ^ 4 +
          ‖colAj B U₁ z j (clampCols B_ent Y) s‖ ^ 4 +
          (colW n U₁ (clampCols B_ent Y) j t) ^ 4 +
          ‖colAj B U₁ z j (clampCols B_ent Y) t‖ ^ 4) ^ 2 ≤
        64 * (z.im⁻¹) ^ 4 *
          (((colW n U₁ (clampCols B_ent Y) j s) ^ 4) ^ 2 +
            (‖colAj B U₁ z j (clampCols B_ent Y) s‖ ^ 4) ^ 2 +
            ((colW n U₁ (clampCols B_ent Y) j t) ^ 4) ^ 2 +
            (‖colAj B U₁ z j (clampCols B_ent Y) t‖ ^ 4) ^ 2) := by
      have := mul_le_mul_of_nonneg_left h2
        (show (0 : ℝ) ≤ 4 ^ 2 * (z.im⁻¹) ^ 4 by positivity)
      linarith
    simpa [← pow_mul] using h3
  exact ⟨hF_meas, hG_meas, hF_bdd, hG_bdd, hG_indep, hΔ_sq, hΔ_pow4⟩

/-- **Fourth-moment concentration of the bilinear companion resolvent** via leave-one-out
Burkholder–Rosenthal (`m = 2`) and `bilinear_compRes_sub_loo`: yields
`O(n^{-2} + B_ent^4 / n^3)`. -/
theorem bilinear_compRes_fourth_moment_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n r : ℕ} [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {U₁ : Matrix (Fin p) (Fin r) ℝ} (hU₁_ortho : U₁ᵀ * U₁ = 1)
    {z : ℂ} (hz : 0 < z.im) (s t : Fin r) :
    let W : Ω → Matrix (Fin n) (Fin r) ℝ :=
      fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ((Z ω)ᵀ * U₁)
    let f : Ω → ℂ := fun ω ↦
      (((W ω).map Complex.ofReal)ᵀ * compRes (scaledSqrtMul B (Z ω)) z *
        (W ω).map Complex.ofReal) s t
    let CW : ℝ := 64 * burkholderEvenConst 2 * M4
    let CW8 : ℝ := 1024 * burkholderEvenConst 4 * M4
    let CS : ℝ :=
      8 + 8 * burkholderEvenConst 2 *
        ((64 * burkholderEvenConst 2 * M4) ^ 2 +
          16 * 1024 * burkholderEvenConst 4 * (B_ent ^ 4 / (n : ℝ) ^ 3) * M4 + 16)
    ∫ ω, ‖f ω - ∫ ω', f ω' ∂P‖ ^ 4 ∂P ≤
      8192 * burkholderEvenConst 2 * (z.im⁻¹) ^ 4 *
        (1 + (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) ^ 4 * CS) *
        (CW ^ 2 / (n : ℝ) ^ 2 + CW8 * B_ent ^ 4 / (n : ℝ) ^ 3) := by
  intro W f CW CW8 CS
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hz0 : z ≠ 0 := fun h ↦ hz.ne' (by simp [h])
  have hB0 : 0 ≤ B_ent := by linarith
  have hCW_nn : 0 ≤ CW :=
    mul_nonneg (mul_nonneg (by positivity) (burkholderEvenConst_pos 2).le) (by linarith)
  have hCW8_nn : 0 ≤ CW8 :=
    mul_nonneg (mul_nonneg (by positivity) (burkholderEvenConst_pos 4).le) (by linarith)
  have hCS_nn : 0 ≤ CS := by
    dsimp only [CS]
    have := burkholderEvenConst_pos 2
    have := burkholderEvenConst_pos 4
    positivity
  set Cs : ℝ := (Real.sqrt (n : ℝ))⁻¹ * (∑ i : Fin p, |U₁ i s|) * B_ent
  set Ct : ℝ := (Real.sqrt (n : ℝ))⁻¹ * (∑ i : Fin p, |U₁ i t|) * B_ent
  set Cas : ℝ := Real.sqrt (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) * Cs * Real.sqrt (p : ℝ) * B_ent
  set Cat : ℝ := Real.sqrt (‖B‖ * (2 * ‖z‖ / z.im ^ 2)) * Ct * Real.sqrt (p : ℝ) * B_ent
  set αB : ℝ := ‖B‖ * (2 * ‖z‖ / z.im ^ 2)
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
    dsimp only [W]; rw [colW_def, hZ_eq ω]
  let F := bilinearF (n := n) B U₁ B_ent z s t
  let G := bilinearG (n := n) B U₁ B_ent z s t
  set CF : ℝ := (n : ℝ) * (n : ℝ) * Cs * z.im⁻¹ * Ct
  obtain ⟨hF_meas, hG_meas, hF_bdd, hG_bdd, hG_indep, hΔ_sq, hΔ_pow4⟩ :=
    bilinearFG_props (n := n) hB U₁ hB0 hz s t
  have hf_eq (ω : Ω) : f ω = F (cols ω) := by
    dsimp only [f, F, bilinearF]; rw [hcl_eq ω, hZ_eq ω, ← hW_eq ω]
  have hloo_main := integral_norm_sub_mean_pow_two_mul_le_of_leaveOneOut
    (aemeasurable_cols_of_entries hZ.aemeasurable_entry)
    (iIndepFun_cols_of_iIndepFun_entries hZ.aemeasurable_entry hZ.iIndepFun)
    hF_meas hF_bdd G hG_meas hG_bdd hG_indep (m := 2) (by omega)
  dsimp only at hloo_main
  have hLHS_eq : ∫ ω, ‖f ω - ∫ ω', f ω' ∂P‖ ^ 4 ∂P =
      ∫ ω, ‖F (cols ω) - ∫ ω', F (cols ω') ∂P‖ ^ 4 ∂P := by
    simp_rw [hf_eq]
  rw [hLHS_eq]
  let Δ (j : Fin n) (Y : Fin n → Fin p → ℝ) : ℂ := F Y - G j Y
  have hsq4 (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
      sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
  -- Helper: integral of `(∑_l W_{l,u}^2)^4` on `Measure.pi μ`
  have hsum4_pi (u : Fin r) :
      ∫ Y, (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l u) ^ 2) ^ 4
          ∂Measure.pi μ ≤ CS := by
    have hmS : Measurable (fun Y : Fin n → Fin p → ℝ ↦
        (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l u) ^ 2) ^ 4) :=
      (Finset.measurable_sum _ fun l _ ↦
        ((measurable_colW U₁ l u).comp (measurable_clampCols B_ent)).pow_const 2).pow_const 4
    have hback :
        ∫ Y, (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l u) ^ 2) ^ 4 ∂Measure.pi μ =
          ∫ ω, (∑ l : Fin n, (W ω l u) ^ 2) ^ 4 ∂P := by
      have hpi := integral_map hcols_meas hmS.aestronglyMeasurable
      rw [hmap] at hpi
      exact hpi.trans (integral_congr_ae (ae_of_all _ fun ω ↦ by
        dsimp only; rw [hcl_eq ω, ← hW_eq ω]))
    rw [hback]
    exact integral_sum_sq_colProj_pow_four_le hZ hZ_bdd hB1 hM4 hU₁_ortho u
  -- Helper: `coordExpect` of `(colW_cl j u) ^ 4` and `^ 8`
  have hce_W (j : Fin n) (u : Fin r) (Y : Fin n → Fin p → ℝ) :
      (coordExpect μ j (fun W' ↦ (colW n U₁ (clampCols B_ent W') j u) ^ 4) Y ≤
        CW / (n : ℝ) ^ 2) ∧
      (coordExpect μ j (fun W' ↦ (colW n U₁ (clampCols B_ent W') j u) ^ 8) Y ≤
        CW8 * B_ent ^ 4 / (n : ℝ) ^ 4) := by
    have hae_x : ∀ᵐ x ∂μ j, clampVec B_ent x = x := by
      change ∀ᵐ x ∂P.map (fun ω i ↦ Z ω i j), clampVec B_ent x = id x
      rw [ae_map_iff (aemeasurable_cols_of_entries hZ.aemeasurable_entry j)
        (measurableSet_eq_fun (measurable_clampVec B_ent) measurable_id)]
      exact ae_of_all _ fun ω ↦ clampVec_eq_self fun i ↦ hZ_bdd ω i j
    have hval (x : Fin p → ℝ) (hx : clampVec B_ent x = x) :
        colW n U₁ (clampCols B_ent (Function.update Y j x)) j u =
          (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin p, x i * U₁ i u := by
      have hclx : clampCols B_ent (Function.update Y j x) j = x := by
        ext i; rw [clampCols_apply, Function.update_self, hx]
      simp only [colW_def, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        matrixOfCols_apply, smul_eq_mul, hclx]
    have hm1 : Measurable (fun x : Fin p → ℝ ↦
        (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin p, x i * U₁ i u) :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_pi_apply i : Measurable fun x : Fin p → ℝ ↦ x i).mul_const (U₁ i u))
    have hW_mom := integral_W_pow_four_eight_le hZ hZ_bdd hB1 hM4 hU₁_ortho j u
    constructor
    · rw [coordExpect_def]
      have hc : ∫ x, (colW n U₁ (clampCols B_ent (Function.update Y j x)) j u) ^ 4 ∂μ j =
          ∫ ω, (W ω j u) ^ 4 ∂P :=
        (integral_congr_ae (hae_x.mono fun x hx ↦ by rw [hval x hx])).trans
          ((integral_map (aemeasurable_cols_of_entries hZ.aemeasurable_entry j)
            (hm1.pow_const 4).aestronglyMeasurable).trans
            (integral_congr_ae (ae_of_all _ fun ω ↦ by
              simp [W, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply])))
      rw [hc]; exact hW_mom.1
    · rw [coordExpect_def]
      have hc : ∫ x, (colW n U₁ (clampCols B_ent (Function.update Y j x)) j u) ^ 8 ∂μ j =
          ∫ ω, (W ω j u) ^ 8 ∂P :=
        (integral_congr_ae (hae_x.mono fun x hx ↦ by rw [hval x hx])).trans
          ((integral_map (aemeasurable_cols_of_entries hZ.aemeasurable_entry j)
            (hm1.pow_const 8).aestronglyMeasurable).trans
            (integral_congr_ae (ae_of_all _ fun ω ↦ by
              simp [W, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply])))
      rw [hc]; dsimp only [CW8]; exact hW_mom.2.trans_eq (by ring)
  -- Bound Term 1: `∫ (coordExpect μ j (‖Δ j‖^2))^2`
  have hterm1 (j : Fin n) :
      ∫ Y, (coordExpect μ j (fun W' ↦ ‖Δ j W'‖ ^ 2) Y) ^ 2 ∂Measure.pi μ ≤
        128 * (z.im⁻¹) ^ 4 * CW ^ 2 * (1 + αB ^ 4 * CS) / (n : ℝ) ^ 4 := by
    have hce_le (Y : Fin n → Fin p → ℝ) :
        coordExpect μ j (fun W' ↦ ‖Δ j W'‖ ^ 2) Y ≤
          4 * (z.im⁻¹) ^ 2 *
            (CW / (n : ℝ) ^ 2 +
              CW * ((n : ℝ)⁻¹ * αB) ^ 2 *
                (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l s) ^ 2) ^ 2 +
              CW / (n : ℝ) ^ 2 +
              CW * ((n : ℝ)⁻¹ * αB) ^ 2 *
                (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l t) ^ 2) ^ 2) := by
      have hm_upd : Measurable (fun x : Fin p → ℝ ↦ Function.update Y j x) :=
        (measurePreserving_update μ j).measurable.comp (measurable_const.prodMk measurable_id)
      have hint_L : Integrable (fun x ↦ ‖Δ j (Function.update Y j x)‖ ^ 2) (μ j) :=
        Integrable.of_bound
          ((((hF_meas.sub (hG_meas j)).norm.pow_const 2).comp hm_upd)).aestronglyMeasurable
          ((2 * CF) ^ 2) (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
            have h1 := hF_bdd (Function.update Y j x)
            have h2 := hG_bdd j (Function.update Y j x)
            linarith)
      have hint_Ws : Integrable (fun x ↦
          (colW n U₁ (clampCols B_ent (Function.update Y j x)) j s) ^ 4) (μ j) :=
        Integrable.of_bound
          (((((measurable_colW U₁ j s).comp (measurable_clampCols B_ent)).pow_const 4).comp
            hm_upd)).aestronglyMeasurable (Cs ^ 4) (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_colW_clampCols_le U₁ hB0 j s _) 4)
      have hint_Wt : Integrable (fun x ↦
          (colW n U₁ (clampCols B_ent (Function.update Y j x)) j t) ^ 4) (μ j) :=
        Integrable.of_bound
          (((((measurable_colW U₁ j t).comp (measurable_clampCols B_ent)).pow_const 4).comp
            hm_upd)).aestronglyMeasurable (Ct ^ 4) (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_colW_clampCols_le U₁ hB0 j t _) 4)
      have hint_as : Integrable (fun x ↦
          ‖colAj B U₁ z j (clampCols B_ent (Function.update Y j x)) s‖ ^ 4) (μ j) :=
        Integrable.of_bound
          (((((measurable_colAj B U₁ z j s).comp (measurable_clampCols B_ent)).norm.pow_const
            4).comp hm_upd)).aestronglyMeasurable (Cas ^ 4) (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
            exact pow_le_pow_left₀ (norm_nonneg _)
              (norm_colAj_clampCols_le hB U₁ hB0 hz j s _) 4)
      have hint_at : Integrable (fun x ↦
          ‖colAj B U₁ z j (clampCols B_ent (Function.update Y j x)) t‖ ^ 4) (μ j) :=
        Integrable.of_bound
          (((((measurable_colAj B U₁ z j t).comp (measurable_clampCols B_ent)).norm.pow_const
            4).comp hm_upd)).aestronglyMeasurable (Cat ^ 4) (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
            exact pow_le_pow_left₀ (norm_nonneg _)
              (norm_colAj_clampCols_le hB U₁ hB0 hz j t _) 4)
      rw [coordExpect_def]
      calc ∫ x, ‖Δ j (Function.update Y j x)‖ ^ 2 ∂μ j
          ≤ ∫ x, 4 * (z.im⁻¹) ^ 2 *
              ((colW n U₁ (clampCols B_ent (Function.update Y j x)) j s) ^ 4 +
                ‖colAj B U₁ z j (clampCols B_ent (Function.update Y j x)) s‖ ^ 4 +
                (colW n U₁ (clampCols B_ent (Function.update Y j x)) j t) ^ 4 +
                ‖colAj B U₁ z j (clampCols B_ent (Function.update Y j x)) t‖ ^ 4) ∂μ j :=
            integral_mono hint_L ((((hint_Ws.add hint_as).add hint_Wt).add hint_at).const_mul _)
              fun x ↦ hΔ_sq j (Function.update Y j x)
        _ = 4 * (z.im⁻¹) ^ 2 *
              (coordExpect μ j (fun W' ↦ (colW n U₁ (clampCols B_ent W') j s) ^ 4) Y +
                coordExpect μ j (fun W' ↦ ‖colAj B U₁ z j (clampCols B_ent W') s‖ ^ 4) Y +
                coordExpect μ j (fun W' ↦ (colW n U₁ (clampCols B_ent W') j t) ^ 4) Y +
                coordExpect μ j
                  (fun W' ↦ ‖colAj B U₁ z j (clampCols B_ent W') t‖ ^ 4) Y) := by
            have hI12 : Integrable (fun x ↦
                (colW n U₁ (clampCols B_ent (Function.update Y j x)) j s) ^ 4 +
                  ‖colAj B U₁ z j (clampCols B_ent (Function.update Y j x)) s‖ ^ 4) (μ j) :=
              hint_Ws.add hint_as
            have hI123 : Integrable (fun x ↦
                (colW n U₁ (clampCols B_ent (Function.update Y j x)) j s) ^ 4 +
                  ‖colAj B U₁ z j (clampCols B_ent (Function.update Y j x)) s‖ ^ 4 +
                  (colW n U₁ (clampCols B_ent (Function.update Y j x)) j t) ^ 4) (μ j) :=
              hI12.add hint_Wt
            rw [integral_const_mul, integral_add hI123 hint_at, integral_add hI12 hint_Wt,
              integral_add hint_Ws hint_as]
            simp only [coordExpect_def]
        _ ≤ 4 * (z.im⁻¹) ^ 2 *
              (CW / (n : ℝ) ^ 2 +
                CW * ((n : ℝ)⁻¹ * αB) ^ 2 *
                  (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l s) ^ 2) ^ 2 +
                CW / (n : ℝ) ^ 2 +
                CW * ((n : ℝ)⁻¹ * αB) ^ 2 *
                  (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l t) ^ 2) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have has :
                coordExpect μ j
                    (fun W' ↦ ‖colAj B U₁ z j (clampCols B_ent W') s‖ ^ 4) Y ≤
                  CW * ((n : ℝ)⁻¹ * αB) ^ 2 *
                    (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l s) ^ 2) ^ 2 :=
              (coordExpect_colAj_pow_four_eight_le hB hZ hZ_bdd hB1 hM4 U₁ hz j s Y).1.trans_eq
                (by dsimp only [CW, αB]; ring)
            have hat :
                coordExpect μ j
                    (fun W' ↦ ‖colAj B U₁ z j (clampCols B_ent W') t‖ ^ 4) Y ≤
                  CW * ((n : ℝ)⁻¹ * αB) ^ 2 *
                    (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l t) ^ 2) ^ 2 :=
              (coordExpect_colAj_pow_four_eight_le hB hZ hZ_bdd hB1 hM4 U₁ hz j t Y).1.trans_eq
                (by dsimp only [CW, αB]; ring)
            exact add_le_add (add_le_add (add_le_add (hce_W j s Y).1 has) (hce_W j t Y).1) hat
    have hpt (Y : Fin n → Fin p → ℝ) :
        (coordExpect μ j (fun W' ↦ ‖Δ j W'‖ ^ 2) Y) ^ 2 ≤
          64 * (z.im⁻¹) ^ 4 * CW ^ 2 / (n : ℝ) ^ 4 *
            (2 + αB ^ 4 * (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l s) ^ 2) ^ 4 +
              αB ^ 4 * (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l t) ^ 2) ^ 4) := by
      have hnn : 0 ≤ coordExpect μ j (fun W' ↦ ‖Δ j W'‖ ^ 2) Y := by
        rw [coordExpect_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
      have hsq := pow_le_pow_left₀ hnn (hce_le Y) 2
      rw [mul_pow, mul_pow, ← pow_mul] at hsq
      refine hsq.trans ?_
      set Ss := ∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l s) ^ 2
      set St := ∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l t) ^ 2
      have hq := hsq4 (CW / (n : ℝ) ^ 2) (CW * ((n : ℝ)⁻¹ * αB) ^ 2 * Ss ^ 2)
        (CW / (n : ℝ) ^ 2) (CW * ((n : ℝ)⁻¹ * αB) ^ 2 * St ^ 2)
      have hcalc : 4 ^ 2 * (z.im⁻¹) ^ 4 *
          (4 * ((CW / (n : ℝ) ^ 2) ^ 2 + (CW * ((n : ℝ)⁻¹ * αB) ^ 2 * Ss ^ 2) ^ 2 +
            (CW / (n : ℝ) ^ 2) ^ 2 + (CW * ((n : ℝ)⁻¹ * αB) ^ 2 * St ^ 2) ^ 2)) =
          64 * (z.im⁻¹) ^ 4 * CW ^ 2 / (n : ℝ) ^ 4 *
            (2 + αB ^ 4 * Ss ^ 4 + αB ^ 4 * St ^ 4) := by
        ring
      rw [← hcalc]
      exact mul_le_mul_of_nonneg_left hq (by positivity)
    have hint_L : Integrable (fun Y ↦ (coordExpect μ j (fun W' ↦ ‖Δ j W'‖ ^ 2) Y) ^ 2)
        (Measure.pi μ) :=
      Integrable.of_bound
        ((measurable_coordExpect μ j ((hF_meas.sub (hG_meas j)).norm.pow_const 2)).pow_const
          2).aestronglyMeasurable (((2 * CF) ^ 2) ^ 2) (ae_of_all _ fun Y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hnn : 0 ≤ coordExpect μ j (fun W' ↦ ‖Δ j W'‖ ^ 2) Y := by
            rw [coordExpect_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
          refine pow_le_pow_left₀ hnn ?_ 2
          rw [coordExpect_def]
          have hm_u :
              Measurable (fun x : Fin p → ℝ ↦ ‖Δ j (Function.update Y j x)‖ ^ 2) :=
            ((hF_meas.sub (hG_meas j)).norm.pow_const 2).comp
              ((measurePreserving_update μ j).measurable.comp
                (measurable_const.prodMk measurable_id))
          have hΔ_bd (x : Fin p → ℝ) :
              ‖Δ j (Function.update Y j x)‖ ^ 2 ≤ (2 * CF) ^ 2 := by
            refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
            have h1 := hF_bdd (Function.update Y j x)
            have h2 := hG_bdd j (Function.update Y j x)
            linarith
          have hint_u : Integrable
              (fun x : Fin p → ℝ ↦ ‖Δ j (Function.update Y j x)‖ ^ 2) (μ j) :=
            Integrable.of_bound hm_u.aestronglyMeasurable ((2 * CF) ^ 2)
              (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hΔ_bd x)
          exact (integral_mono hint_u (integrable_const ((2 * CF) ^ 2)) hΔ_bd).trans_eq
            (by simp))
    have hint_S4 (u : Fin r) := integrable_sum_sq_colW_pow_four (μ := μ) U₁ hB0 u
    have hint_S4s : Integrable (fun Y : Fin n → Fin p → ℝ ↦
        αB ^ 4 * (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l s) ^ 2) ^ 4) (Measure.pi μ) :=
      (hint_S4 s).const_mul (αB ^ 4)
    have hint_S4t : Integrable (fun Y : Fin n → Fin p → ℝ ↦
        αB ^ 4 * (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l t) ^ 2) ^ 4) (Measure.pi μ) :=
      (hint_S4 t).const_mul (αB ^ 4)
    have hint_2s : Integrable (fun Y : Fin n → Fin p → ℝ ↦
        2 + αB ^ 4 * (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l s) ^ 2) ^ 4)
        (Measure.pi μ) :=
      (integrable_const (2 : ℝ)).add hint_S4s
    have hint_R := (hint_2s.add hint_S4t).const_mul (64 * (z.im⁻¹) ^ 4 * CW ^ 2 / (n : ℝ) ^ 4)
    calc ∫ Y, (coordExpect μ j (fun W' ↦ ‖Δ j W'‖ ^ 2) Y) ^ 2 ∂Measure.pi μ
        ≤ ∫ Y, 64 * (z.im⁻¹) ^ 4 * CW ^ 2 / (n : ℝ) ^ 4 *
            (2 + αB ^ 4 * (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l s) ^ 2) ^ 4 +
              αB ^ 4 * (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l t) ^ 2) ^ 4)
            ∂Measure.pi μ := integral_mono hint_L hint_R hpt
      _ = 64 * (z.im⁻¹) ^ 4 * CW ^ 2 / (n : ℝ) ^ 4 *
            (2 + αB ^ 4 *
                ∫ Y, (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l s) ^ 2) ^ 4
                  ∂Measure.pi μ +
              αB ^ 4 *
                ∫ Y, (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l t) ^ 2) ^ 4
                  ∂Measure.pi μ) := by
          rw [integral_const_mul, integral_add hint_2s hint_S4t,
            integral_add (integrable_const (2 : ℝ)) hint_S4s, integral_const,
            probReal_univ, one_smul, integral_const_mul, integral_const_mul]
      _ ≤ 64 * (z.im⁻¹) ^ 4 * CW ^ 2 / (n : ℝ) ^ 4 * (2 + αB ^ 4 * CS + αB ^ 4 * CS) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsum4_pi s)
            (by positivity))) (mul_le_mul_of_nonneg_left (hsum4_pi t) (by positivity))
      _ = 128 * (z.im⁻¹) ^ 4 * CW ^ 2 * (1 + αB ^ 4 * CS) / (n : ℝ) ^ 4 := by ring
  -- Bound Term 2: `∫ ‖Δ j‖^4`
  have hterm2 (j : Fin n) :
      ∫ Y, ‖Δ j Y‖ ^ 4 ∂Measure.pi μ ≤
        128 * (z.im⁻¹) ^ 4 * CW8 * (1 + αB ^ 4 * CS) * (B_ent ^ 4 / (n : ℝ) ^ 4) := by
    have hint_W8 (u : Fin r) : Integrable (fun Y : Fin n → Fin p → ℝ ↦
        (colW n U₁ (clampCols B_ent Y) j u) ^ 8) (Measure.pi μ) := by
      set Cu : ℝ := (Real.sqrt (n : ℝ))⁻¹ * (∑ i : Fin p, |U₁ i u|) * B_ent
      exact Integrable.of_bound
        (((measurable_colW U₁ j u).comp (measurable_clampCols B_ent)).pow_const
          8).aestronglyMeasurable (Cu ^ 8) (ae_of_all _ fun Y ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_colW_clampCols_le U₁ hB0 j u Y) 8)
    have hint_a8 (u : Fin r) : Integrable (fun Y : Fin n → Fin p → ℝ ↦
        ‖colAj B U₁ z j (clampCols B_ent Y) u‖ ^ 8) (Measure.pi μ) := by
      set Cu : ℝ := (Real.sqrt (n : ℝ))⁻¹ * (∑ i : Fin p, |U₁ i u|) * B_ent
      set Cau : ℝ := Real.sqrt αB * Cu * Real.sqrt (p : ℝ) * B_ent
      exact Integrable.of_bound
        (((measurable_colAj B U₁ z j u).comp (measurable_clampCols B_ent)).norm.pow_const
          8).aestronglyMeasurable (Cau ^ 8) (ae_of_all _ fun Y ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 8)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (norm_colAj_clampCols_le hB U₁ hB0 hz j u Y) 8)
    have hint_L : Integrable (fun Y ↦ ‖Δ j Y‖ ^ 4) (Measure.pi μ) :=
      Integrable.of_bound ((hF_meas.sub (hG_meas j)).norm.pow_const 4).aestronglyMeasurable
        ((2 * CF) ^ 4) (ae_of_all _ fun Y ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (by linarith [hF_bdd Y, hG_bdd j Y])) 4)
    have hW8_int (u : Fin r) :
        ∫ Y, (colW n U₁ (clampCols B_ent Y) j u) ^ 8 ∂Measure.pi μ ≤
          CW8 * B_ent ^ 4 / (n : ℝ) ^ 4 := by
      have hm : Measurable (fun Y : Fin n → Fin p → ℝ ↦
          (colW n U₁ (clampCols B_ent Y) j u) ^ 8) :=
        ((measurable_colW U₁ j u).comp (measurable_clampCols B_ent)).pow_const 8
      have hback : ∫ Y, (colW n U₁ (clampCols B_ent Y) j u) ^ 8 ∂Measure.pi μ =
          ∫ ω, (W ω j u) ^ 8 ∂P := by
        have hpi := integral_map hcols_meas hm.aestronglyMeasurable
        rw [hmap] at hpi
        exact hpi.trans (integral_congr_ae (ae_of_all _ fun ω ↦ by
          change (colW n U₁ (clampCols B_ent (cols ω)) j u) ^ 8 = (W ω j u) ^ 8
          rw [hcl_eq ω, ← hW_eq ω]))
      rw [hback]; dsimp only [CW8]
      exact (integral_W_pow_four_eight_le hZ hZ_bdd hB1 hM4 hU₁_ortho j u).2.trans_eq (by ring)
    have ha8_int (u : Fin r) :
        ∫ Y, ‖colAj B U₁ z j (clampCols B_ent Y) u‖ ^ 8 ∂Measure.pi μ ≤
          CW8 * B_ent ^ 4 * αB ^ 4 * CS / (n : ℝ) ^ 4 := by
      set Cu : ℝ := (Real.sqrt (n : ℝ))⁻¹ * (∑ i : Fin p, |U₁ i u|) * B_ent
      set Cau : ℝ := Real.sqrt αB * Cu * Real.sqrt (p : ℝ) * B_ent
      let g8 : (Fin n → Fin p → ℝ) → ℝ :=
        fun Y ↦ ‖colAj B U₁ z j (clampCols B_ent Y) u‖ ^ 8
      have hg8_m : Measurable g8 :=
        ((measurable_colAj B U₁ z j u).comp (measurable_clampCols B_ent)).norm.pow_const 8
      have hg8_b (Y : Fin n → Fin p → ℝ) : |g8 Y| ≤ Cau ^ 8 := by
        dsimp only [g8]; rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) 8)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_colAj_clampCols_le hB U₁ hB0 hz j u Y) 8
      rw [← integral_coordExpect μ j hg8_m hg8_b]
      have hint_ce : Integrable (coordExpect μ j g8) (Measure.pi μ) :=
        Integrable.of_bound (measurable_coordExpect μ j hg8_m).aestronglyMeasurable (Cau ^ 8)
          (ae_of_all _ fun Y ↦ by
            rw [Real.norm_of_nonneg (by
              rw [coordExpect_def]; exact integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 8),
              coordExpect_def]
            have hm_u : Measurable (fun x : Fin p → ℝ ↦ g8 (Function.update Y j x)) :=
              hg8_m.comp ((measurePreserving_update μ j).measurable.comp
                (measurable_const.prodMk measurable_id))
            exact (integral_mono
              (Integrable.of_bound hm_u.aestronglyMeasurable (Cau ^ 8)
                (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hg8_b _)))
              (integrable_const _) fun _ ↦ (le_abs_self _).trans (hg8_b _)).trans_eq (by simp))
      have hint_S4 := integrable_sum_sq_colW_pow_four (μ := μ) U₁ hB0 u
      calc ∫ Y, coordExpect μ j g8 Y ∂Measure.pi μ
          ≤ ∫ Y, CW8 * B_ent ^ 4 * ((n : ℝ)⁻¹ * αB) ^ 4 *
              (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l u) ^ 2) ^ 4 ∂Measure.pi μ :=
            integral_mono hint_ce (hint_S4.const_mul _) fun Y ↦ by
              have h := (coordExpect_colAj_pow_four_eight_le hB hZ hZ_bdd hB1 hM4 U₁ hz j u Y).2
              exact h.trans_eq (by dsimp only [CW8, αB]; ring)
        _ = CW8 * B_ent ^ 4 * ((n : ℝ)⁻¹ * αB) ^ 4 *
              ∫ Y, (∑ l : Fin n, (colW n U₁ (clampCols B_ent Y) l u) ^ 2) ^ 4
                ∂Measure.pi μ :=
            integral_const_mul _ _
        _ ≤ CW8 * B_ent ^ 4 * ((n : ℝ)⁻¹ * αB) ^ 4 * CS :=
            mul_le_mul_of_nonneg_left (hsum4_pi u) (by positivity)
        _ = CW8 * B_ent ^ 4 * αB ^ 4 * CS / (n : ℝ) ^ 4 := by ring
    have hI8_12 : Integrable (fun Y : Fin n → Fin p → ℝ ↦
        (colW n U₁ (clampCols B_ent Y) j s) ^ 8 +
          ‖colAj B U₁ z j (clampCols B_ent Y) s‖ ^ 8) (Measure.pi μ) :=
      (hint_W8 s).add (hint_a8 s)
    have hI8_123 : Integrable (fun Y : Fin n → Fin p → ℝ ↦
        (colW n U₁ (clampCols B_ent Y) j s) ^ 8 +
          ‖colAj B U₁ z j (clampCols B_ent Y) s‖ ^ 8 +
          (colW n U₁ (clampCols B_ent Y) j t) ^ 8) (Measure.pi μ) :=
      hI8_12.add (hint_W8 t)
    calc ∫ Y, ‖Δ j Y‖ ^ 4 ∂Measure.pi μ
        ≤ ∫ Y, 64 * (z.im⁻¹) ^ 4 *
            ((colW n U₁ (clampCols B_ent Y) j s) ^ 8 +
              ‖colAj B U₁ z j (clampCols B_ent Y) s‖ ^ 8 +
              (colW n U₁ (clampCols B_ent Y) j t) ^ 8 +
              ‖colAj B U₁ z j (clampCols B_ent Y) t‖ ^ 8) ∂Measure.pi μ :=
          integral_mono hint_L ((hI8_123.add (hint_a8 t)).const_mul _) (hΔ_pow4 j)
      _ = 64 * (z.im⁻¹) ^ 4 *
            ((∫ Y, (colW n U₁ (clampCols B_ent Y) j s) ^ 8 ∂Measure.pi μ) +
              (∫ Y, ‖colAj B U₁ z j (clampCols B_ent Y) s‖ ^ 8 ∂Measure.pi μ) +
              (∫ Y, (colW n U₁ (clampCols B_ent Y) j t) ^ 8 ∂Measure.pi μ) +
              (∫ Y, ‖colAj B U₁ z j (clampCols B_ent Y) t‖ ^ 8 ∂Measure.pi μ)) := by
          rw [integral_const_mul, integral_add hI8_123 (hint_a8 t),
            integral_add hI8_12 (hint_W8 t), integral_add (hint_W8 s) (hint_a8 s)]
      _ ≤ 64 * (z.im⁻¹) ^ 4 *
            (CW8 * B_ent ^ 4 / (n : ℝ) ^ 4 +
              CW8 * B_ent ^ 4 * αB ^ 4 * CS / (n : ℝ) ^ 4 +
              CW8 * B_ent ^ 4 / (n : ℝ) ^ 4 +
              CW8 * B_ent ^ 4 * αB ^ 4 * CS / (n : ℝ) ^ 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact add_le_add (add_le_add (add_le_add (hW8_int s) (ha8_int s)) (hW8_int t)) (ha8_int t)
      _ = 128 * (z.im⁻¹) ^ 4 * CW8 * (1 + αB ^ 4 * CS) * (B_ent ^ 4 / (n : ℝ) ^ 4) := by ring
  refine hloo_main.trans ?_
  have hS1 : (n : ℝ) ^ (2 - 1) *
      ∑ j : Fin n,
        ∫ Y, (coordExpect μ j (fun W' ↦ ‖Δ j W'‖ ^ 2) Y) ^ 2 ∂Measure.pi μ ≤
      128 * (z.im⁻¹) ^ 4 * CW ^ 2 * (1 + αB ^ 4 * CS) / (n : ℝ) ^ 2 := by
    calc (n : ℝ) ^ (2 - 1) *
            ∑ j : Fin n,
              ∫ Y, (coordExpect μ j (fun W' ↦ ‖Δ j W'‖ ^ 2) Y) ^ 2 ∂Measure.pi μ
        ≤ (n : ℝ) ^ 1 *
            ∑ _ : Fin n, (128 * (z.im⁻¹) ^ 4 * CW ^ 2 * (1 + αB ^ 4 * CS) / (n : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm1 j) (by positivity)
      _ = 128 * (z.im⁻¹) ^ 4 * CW ^ 2 * (1 + αB ^ 4 * CS) / (n : ℝ) ^ 2 := by
          simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  have hS2 : ∑ j : Fin n, ∫ Y, ‖Δ j Y‖ ^ 4 ∂Measure.pi μ ≤
      128 * (z.im⁻¹) ^ 4 * CW8 * (1 + αB ^ 4 * CS) * (B_ent ^ 4 / (n : ℝ) ^ 3) := by
    calc ∑ j : Fin n, ∫ Y, ‖Δ j Y‖ ^ 4 ∂Measure.pi μ
        ≤ ∑ _ : Fin n, (128 * (z.im⁻¹) ^ 4 * CW8 * (1 + αB ^ 4 * CS) *
            (B_ent ^ 4 / (n : ℝ) ^ 4)) := Finset.sum_le_sum fun j _ ↦ hterm2 j
      _ = 128 * (z.im⁻¹) ^ 4 * CW8 * (1 + αB ^ 4 * CS) * (B_ent ^ 4 / (n : ℝ) ^ 3) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  have hconst_nn : 0 ≤ (2 : ℝ) ^ (3 * 2) * burkholderEvenConst 2 :=
    mul_nonneg (by positivity) (burkholderEvenConst_pos 2).le
  calc (2 : ℝ) ^ (3 * 2) * burkholderEvenConst 2 *
          ((n : ℝ) ^ (2 - 1) *
              ∑ j : Fin n,
                ∫ Y, (coordExpect μ j (fun W' ↦ ‖Δ j W'‖ ^ 2) Y) ^ 2 ∂Measure.pi μ +
            ∑ j : Fin n, ∫ Y, ‖Δ j Y‖ ^ 4 ∂Measure.pi μ)
      ≤ (2 : ℝ) ^ (3 * 2) * burkholderEvenConst 2 *
          (128 * (z.im⁻¹) ^ 4 * CW ^ 2 * (1 + αB ^ 4 * CS) / (n : ℝ) ^ 2 +
            128 * (z.im⁻¹) ^ 4 * CW8 * (1 + αB ^ 4 * CS) * (B_ent ^ 4 / (n : ℝ) ^ 3)) :=
        mul_le_mul_of_nonneg_left (add_le_add hS1 hS2) hconst_nn
    _ = 8192 * burkholderEvenConst 2 * (z.im⁻¹) ^ 4 *
          (1 + αB ^ 4 * CS) * (CW ^ 2 / (n : ℝ) ^ 2 + CW8 * B_ent ^ 4 / (n : ℝ) ^ 3) := by
        norm_num; ring

end BilinearConcentration

/-! ### Section 2: Almost-sure convergence at `z ∈ ℂ⁺` -/

section AsymptoticBilinearAndSecular

private lemma summable_truncLevel_pow_four_div_cube {n : ℕ → ℕ} (hn_pos : ∀ k, 0 < n k)
    (hn_mono : StrictMono n) :
    Summable (fun k ↦ (truncLevel (n k)) ^ 4 / (n k : ℝ) ^ 3) := by
  have hbase : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(19 / 10 : ℝ))) := by
    have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (19 / 10 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have h2 : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (19 / 10 : ℝ))⁻¹) :=
      (summable_nat_add_iff 1).mpr h1
    refine h2.congr fun k ↦ ?_
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
  refine Summable.of_nonneg_of_le (fun k ↦ by
    have := truncLevel_pos (hn_pos k); positivity) (fun k ↦ ?_) hbase
  have hk_le : k + 1 ≤ n k := by
    induction k with
    | zero => exact hn_pos 0
    | succ m ih =>
      have hlt : n m < n (m + 1) := hn_mono (Nat.lt_succ_self m)
      omega
  have hn_rpos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hn_pos k)
  have hpow : (truncLevel (n k)) ^ 4 / (n k : ℝ) ^ 3 = (n k : ℝ) ^ (-(19 / 10 : ℝ)) := by
    rw [truncLevel_def, ← Real.rpow_natCast ((n k : ℝ) ^ ((11 : ℝ) / 40)) 4,
      ← Real.rpow_mul hn_rpos.le, ← Real.rpow_natCast (n k : ℝ) 3, ← Real.rpow_sub hn_rpos]
    congr 1; norm_num
  rw [hpow, Real.rpow_neg hn_rpos.le, Real.rpow_neg (Nat.cast_nonneg _)]
  refine inv_anti₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) _) ?_
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hk_le) (by norm_num)

/-- **Almost-sure convergence of the `r × r` bilinear companion resolvent on `ℂ⁺`**:
under `U₁ kᵀ * U₁ k = 1` and `CFC.sqrt (B k) * U₁ k = 0` eventually, each entry `(s, t)` of
`W kℂᵀ * compRes (scaledSqrtMul (B k) Z_tr k) z * W kℂ` converges almost surely to
`δ_{s,t} * generalizedCompanionMPStieltjes c H z`. -/
theorem ae_tendsto_bilinear_compRes_stdTrunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    [∀ k, Nonempty (Fin (n k))] {c M₄ : ℝ} (hS : IsMarchenkoPasturSchedule p n c)
    (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {B : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hB_psd : ∀ k, (B k).PosSemidef)
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {U : ℝ} (hU : 0 ≤ U) (hB_norm : ∀ᶠ k in atTop, ‖B k‖ ≤ U)
    (hB_spec : Tendsto (fun k ↦ (B k).spectralMeasure (hB_psd k).isHermitian)
      atTop (𝓝 (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)))
    {r : ℕ} {U₁ : ∀ k, Matrix (Fin (p k)) (Fin r) ℝ}
    (hU₁_ortho : ∀ᶠ k in atTop, (U₁ k)ᵀ * U₁ k = 1)
    (hTU₁ : ∀ᶠ k in atTop, CFC.sqrt (B k) * U₁ k = 0)
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄)
    {z : ℂ} (hz : 0 < z.im) (s t : Fin r) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦
      let Zk := stdTruncMatrix X P (p k) (n k) ω
      let Wk : Matrix (Fin (n k)) (Fin r) ℝ := (Real.sqrt (n k : ℝ))⁻¹ • (Zkᵀ * U₁ k)
      ((Wk.map Complex.ofReal)ᵀ * compRes (scaledSqrtMul (B k) Zk) z *
        Wk.map Complex.ofReal) s t)
      atTop (𝓝 (if s = t then generalizedCompanionMPStieltjes c H z else 0)) := by
  have hz0 : z ≠ 0 := fun h ↦ hz.ne' (by simp [h])
  set M4' : ℝ := 32 * M₄ + 32
  have hM4'_ge1 : 1 ≤ M4' := by dsimp [M4']; linarith
  set K_c : ℝ := c + 1
  have hKc_pos : 0 < K_c := by dsimp [K_c]; linarith [hS.aspectRatio_pos]
  let Zk (k : ℕ) (ω : Ω) := stdTruncMatrix X P (p k) (n k) ω
  let Wk (k : ℕ) (ω : Ω) : Matrix (Fin (n k)) (Fin r) ℝ :=
    (Real.sqrt (n k : ℝ))⁻¹ • ((Zk k ω)ᵀ * U₁ k)
  let F_seq (k : ℕ) (ω : Ω) : ℂ :=
    (((Wk k ω).map Complex.ofReal)ᵀ * compRes (scaledSqrtMul (B k) (Zk k ω)) z *
      (Wk k ω).map Complex.ofReal) s t
  let m_seq (k : ℕ) (ω : Ω) : ℂ := resolventTransform
    ((Matrix.companionSampleCovariance (B k) (Zk k ω)).spectralMeasure
      (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Zk k ω)) : Measure ℝ) z
  let mbar (k : ℕ) : ℂ := ∫ ω, m_seq k ω ∂P
  have hev_var : ∀ᶠ k in atTop, 1 / 2 ≤ truncVar X P (n k) :=
    (tendsto_truncVar_one hX hS.sampleSize_pos hS.tendsto_sampleSize_atTop).eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hev_mean : ∀ᶠ k in atTop, |truncMean X P (n k)| ≤ 1 := by
    filter_upwards [(tendsto_truncMean_zero hX hS.sampleSize_pos
      hS.tendsto_sampleSize_atTop).eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with k hk
    simpa [Real.dist_eq] using hk.le
  have hev_p : ∀ᶠ k in atTop, (p k : ℝ) / (n k : ℝ) ≤ K_c :=
    hS.tendsto_aspectRatio.eventually (Iic_mem_nhds (by dsimp [K_c]; linarith))
  -- Step 1: `mbar k → generalizedCompanionMPStieltjes c H z` via DCT
  have hmbar_lim : Tendsto mbar atTop (𝓝 (generalizedCompanionMPStieltjes c H z)) := by
    have hae_m := ae_tendsto_resolventTransform_companionSampleCovariance_stdTrunc
      hS hn_mono hM₄ hB_psd hH hU hB_norm hB_spec hX hz
    have hm_meas (k : ℕ) : AEStronglyMeasurable (m_seq k) P := by
      have hcols : AEMeasurable (fun ω l i ↦ Zk k ω i l) P := by
        refine aemeasurable_pi_iff.2 fun l ↦ aemeasurable_pi_iff.2 fun i ↦ ?_
        have hrew : (fun ω ↦ Zk k ω i l) =
            fun ω ↦ stdTruncEntry X P (n k) (X ω (i.val, l.val)) :=
          funext fun ω ↦ stdTruncMatrix_apply X P (p k) (n k) ω i l
        rw [hrew]
        exact (measurable_stdTruncEntry X P (n k)).comp_aemeasurable
          (((isStandardizedFourthMomentIIDArray_iff _ _ _).mp hX).2.1
            (i.val, l.val)).aemeasurable_fst
      have hm_fn : Measurable (fun Y : Fin (n k) → Fin (p k) → ℝ ↦
          ((n k : ℂ)⁻¹) * (compRes (scaledSqrtMul (B k) (matrixOfCols Y)) z).trace) := by
        refine measurable_const.mul ?_
        simp only [Matrix.trace, Matrix.diag_apply]
        exact Finset.measurable_sum _ fun a _ ↦
          Matrix.measurable_apply.comp (measurable_compRes_matrixOfCols (n := n k) (hB_psd k) z)
      refine ((hm_fn.comp_aemeasurable hcols).congr
        (ae_of_all _ fun ω ↦ ?_)).aestronglyMeasurable
      dsimp only [Function.comp_apply]
      have hZ_eq : matrixOfCols (fun l i ↦ Zk k ω i l) = Zk k ω := by
        ext i l; rfl
      rw [hZ_eq]
      exact (resolventTransform_companionSampleCovariance_eq_trace_compRes
        (hB_psd k) (Zk k ω) hz.ne').symm
    have hm_bound (k : ℕ) : ∀ᵐ ω ∂P, ‖m_seq k ω‖ ≤ z.im⁻¹ :=
      ae_of_all _ fun ω ↦ by
        simpa [abs_of_pos hz] using Matrix.norm_resolventTransform_spectralMeasure_real_le
          (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Zk k ω)) hz.ne'
    have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ z.im⁻¹) hm_meas
      (integrable_const _) hm_bound hae_m
    simpa [mbar] using hlim
  -- Step 2: `∫ ω, F_seq k ω ∂P → if s = t then m_∞(z) else 0`
  have hmean_lim : Tendsto (fun k ↦ ∫ ω, F_seq k ω ∂P) atTop
      (𝓝 (if s = t then generalizedCompanionMPStieltjes c H z else 0)) := by
    set K₀_hi : ℝ :=
      Real.sqrt (4 * quadMomentConst 0 * M4' * K_c) / z.im +
        (1 + 32 * burkholderEvenConst 1) / z.im
    set Cβ_hi : ℝ :=
      5 * (‖z‖ / z.im) ^ 2 *
        (((‖z‖ ^ 2 / z.im ^ 2) * U * K₀_hi) ^ 2 +
          (‖z‖ / z.im) ^ 2 *
            (4 * quadMomentConst 0 * M4' * K_c * (U / z.im) ^ 2 +
              (U / z.im) ^ 2 +
              16 * burkholderEvenConst 1 * U ^ 2 / z.im ^ 2 +
              ((‖z‖ / z.im ^ 2) * U ^ 2 * K₀_hi) ^ 2))
    set CW : ℝ := 64 * burkholderEvenConst 2 * M4'
    set C_mean : ℝ :=
      ‖z‖⁻¹ * Real.sqrt Cβ_hi * (1 + CW) * (1 + Real.sqrt (U * (2 * ‖z‖ / z.im ^ 2)))
    have hdiff_zero : Tendsto (fun k ↦ (∫ ω, F_seq k ω ∂P) - (if s = t then mbar k else 0))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have htop : Tendsto (fun k ↦ C_mean / Real.sqrt (n k : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := C_mean)).div_atTop
          (Real.tendsto_sqrt_atTop.comp
            (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htop
      filter_upwards [hev_var, hev_mean, hev_p, hB_norm, hU₁_ortho, hTU₁]
        with k hvar hmean hpK hBk hU₁k hTU₁k
      have hstd := isStandardizedFourthMomentMatrix_stdTruncMatrix hX (p := p k)
        (hS.sampleSize_pos k) hvar hmean
      have hL1 : 1 ≤ truncLevel (n k) := truncLevel_ge_one (hS.sampleSize_pos k)
      have hB_ent_ge1 : 1 ≤ 4 * truncLevel (n k) := by linarith
      have hZ_bdd (ω : Ω) (i : Fin (p k)) (j : Fin (n k)) :
          |Zk k ω i j| ≤ 4 * truncLevel (n k) := by
        dsimp only [Zk]; rw [stdTruncMatrix_apply]
        exact abs_stdTruncEntry_le (hS.sampleSize_pos k) hvar (hmean.trans hL1) _
      have hmb := bilinear_compRes_mean_bound (hB_psd k) hstd hZ_bdd hB_ent_ge1 hM4'_ge1
        hU₁k hTU₁k hz s t
      dsimp only at hmb
      refine hmb.trans ?_
      have hq0 := (quadMomentConst_pos 0).le
      have hb1 := (burkholderEvenConst_pos 1).le
      have hb2 := (burkholderEvenConst_pos 2).le
      have hK₀_le :
          Real.sqrt (4 * quadMomentConst 0 * M4' * ((p k : ℝ) / (n k : ℝ))) / z.im +
              (1 + 32 * burkholderEvenConst 1) / z.im ≤ K₀_hi := by
        dsimp only [K₀_hi]; gcongr
      have hCβ_le :
          5 * (‖z‖ / z.im) ^ 2 *
            (((‖z‖ ^ 2 / z.im ^ 2) * ‖B k‖ *
                (Real.sqrt (4 * quadMomentConst 0 * M4' * ((p k : ℝ) / (n k : ℝ))) / z.im +
                  (1 + 32 * burkholderEvenConst 1) / z.im)) ^ 2 +
              (‖z‖ / z.im) ^ 2 *
                (4 * quadMomentConst 0 * M4' * ((p k : ℝ) / (n k : ℝ)) *
                    (‖B k‖ / z.im) ^ 2 +
                  (‖B k‖ / z.im) ^ 2 +
                  16 * burkholderEvenConst 1 * ‖B k‖ ^ 2 / z.im ^ 2 +
                  ((‖z‖ / z.im ^ 2) * ‖B k‖ ^ 2 *
                    (Real.sqrt (4 * quadMomentConst 0 * M4' * ((p k : ℝ) / (n k : ℝ))) / z.im +
                      (1 + 32 * burkholderEvenConst 1) / z.im)) ^ 2)) ≤ Cβ_hi := by
        dsimp only [Cβ_hi]; gcongr
      dsimp only [C_mean]; gcongr
    have htarget : Tendsto (fun k ↦ if s = t then mbar k else 0) atTop
        (𝓝 (if s = t then generalizedCompanionMPStieltjes c H z else 0)) := by
      split_ifs
      · exact hmbar_lim
      · exact tendsto_const_nhds
    simpa using hdiff_zero.add htarget
  -- Step 3: Borel–Cantelli on 4th-moment concentration `F_seq k ω - E[F_seq k] → 0`
  have hae_conc :
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ F_seq k ω - ∫ ω', F_seq k ω' ∂P)
        atTop (𝓝 0) := by
    have hball : ∀ q : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
        ‖F_seq k ω - ∫ ω', F_seq k ω' ∂P‖ < ((q + 1 : ℕ) : ℝ)⁻¹ := fun q ↦ by
      set ε : ℝ := ((q + 1 : ℕ) : ℝ)⁻¹
      have hε : 0 < ε := by positivity
      let E (k : ℕ) : Set Ω := {ω | ε ≤ ‖F_seq k ω - ∫ ω', F_seq k ω' ∂P‖}
      set CW : ℝ := 64 * burkholderEvenConst 2 * M4'
      set CW8 : ℝ := 1024 * burkholderEvenConst 4 * M4'
      set CS_hi : ℝ :=
        8 + 8 * burkholderEvenConst 2 *
          ((64 * burkholderEvenConst 2 * M4') ^ 2 +
            16 * 1024 * burkholderEvenConst 4 * 256 * M4' + 16)
      set C4 : ℝ :=
        ε⁻¹ ^ 4 * (8192 * burkholderEvenConst 2 * (z.im⁻¹) ^ 4 *
          (1 + (U * (2 * ‖z‖ / z.im ^ 2)) ^ 4 * CS_hi) * max (CW ^ 2) (256 * CW8))
      have htail_ev : ∀ᶠ k in atTop,
          P (E k) ≤ ENNReal.ofReal (C4 * (((n k : ℝ) ^ 2)⁻¹ +
            (truncLevel (n k)) ^ 4 / (n k : ℝ) ^ 3)) := by
        filter_upwards [hev_var, hev_mean, hB_norm, hU₁_ortho] with k hvar hmean hBk hU₁k
        have hstd := isStandardizedFourthMomentMatrix_stdTruncMatrix hX (p := p k)
          (hS.sampleSize_pos k) hvar hmean
        have hL1 : 1 ≤ truncLevel (n k) := truncLevel_ge_one (hS.sampleSize_pos k)
        set Bk_ent : ℝ := 4 * truncLevel (n k)
        have hB_ent_ge1 : 1 ≤ Bk_ent := by dsimp only [Bk_ent]; linarith
        have hZ_bdd (ω : Ω) (i : Fin (p k)) (j : Fin (n k)) : |Zk k ω i j| ≤ Bk_ent := by
          dsimp only [Zk, Bk_ent]; rw [stdTruncMatrix_apply]
          exact abs_stdTruncEntry_le (hS.sampleSize_pos k) hvar (hmean.trans hL1) _
        have hmom4 := bilinear_compRes_fourth_moment_le (hB_psd k) hstd hZ_bdd hB_ent_ge1
          hM4'_ge1 hU₁k hz s t
        dsimp only at hmom4
        have hn_rpos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
        have hBk4_le : Bk_ent ^ 4 / (n k : ℝ) ^ 3 ≤ 256 := by
          have h1 :
              (truncLevel (n k)) ^ 4 / (n k : ℝ) ^ 3 = (n k : ℝ) ^ (-(19 / 10 : ℝ)) := by
            rw [truncLevel_def, ← Real.rpow_natCast ((n k : ℝ) ^ ((11 : ℝ) / 40)) 4,
              ← Real.rpow_mul hn_rpos.le, ← Real.rpow_natCast (n k : ℝ) 3,
              ← Real.rpow_sub hn_rpos]
            congr 1; norm_num
          have h2 : (n k : ℝ) ^ (-(19 / 10 : ℝ)) ≤ 1 := by
            have hn1 : (1 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast hS.sampleSize_pos k
            exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
          dsimp only [Bk_ent]; rw [mul_pow, mul_div_assoc, h1]; norm_num; linarith
        -- Markov inequality on `‖F_seq k ω - ∫ F_seq k‖ ^ 4`
        have hcols : AEMeasurable (fun ω l i ↦ Zk k ω i l) P :=
          aemeasurable_pi_iff.2 (aemeasurable_cols_of_entries hstd.aemeasurable_entry)
        have hmF : Measurable (fun Y : Fin (n k) → Fin (p k) → ℝ ↦
            (((colW (n k) (U₁ k) (clampCols Bk_ent Y)).map Complex.ofReal)ᵀ *
              compRes (scaledSqrtMul (B k) (matrixOfCols (clampCols Bk_ent Y))) z *
              (colW (n k) (U₁ k) (clampCols Bk_ent Y)).map Complex.ofReal) s t) := by
          have hmC :=
            (measurable_compRes_matrixOfCols (n := n k) (hB_psd k) z).comp
              (measurable_clampCols (p := p k) (n := n k) Bk_ent)
          have hmW (l : Fin (n k)) (u : Fin r) :
              Measurable (fun Y : Fin (n k) → Fin (p k) → ℝ ↦
                (colW (n k) (U₁ k) (clampCols Bk_ent Y) l u : ℂ)) :=
            Complex.continuous_ofReal.measurable.comp
              ((measurable_colW (U₁ k) l u).comp (measurable_clampCols Bk_ent))
          have hdef : (fun Y : Fin (n k) → Fin (p k) → ℝ ↦
              (((colW (n k) (U₁ k) (clampCols Bk_ent Y)).map Complex.ofReal)ᵀ *
                compRes (scaledSqrtMul (B k) (matrixOfCols (clampCols Bk_ent Y))) z *
                (colW (n k) (U₁ k) (clampCols Bk_ent Y)).map Complex.ofReal) s t) =
              fun Y ↦ ∑ a : Fin (n k), ∑ b : Fin (n k),
                (colW (n k) (U₁ k) (clampCols Bk_ent Y) a s : ℂ) *
                  compRes (scaledSqrtMul (B k) (matrixOfCols (clampCols Bk_ent Y))) z a b *
                  (colW (n k) (U₁ k) (clampCols Bk_ent Y) b t : ℂ) := by
            funext Y
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
          rw [hdef]
          exact Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
            ((hmW a s).mul (Matrix.measurable_apply.comp hmC)).mul (hmW b t)
        have hF_am : AEMeasurable (F_seq k) P :=
          (hmF.comp_aemeasurable hcols).congr (ae_of_all _ fun ω ↦ by
            dsimp only [Function.comp_apply, F_seq]
            have hcl : clampCols Bk_ent (fun l i ↦ Zk k ω i l) = fun l i ↦ Zk k ω i l :=
              clampCols_eq_self fun l i ↦ hZ_bdd ω i l
            have hZ : matrixOfCols (fun l i ↦ Zk k ω i l) = Zk k ω := by ext i l; rfl
            have hW : colW (n k) (U₁ k) (fun l i ↦ Zk k ω i l) = Wk k ω := by
              dsimp only [Wk]; rw [colW_def, hZ]
            rw [hcl, hZ, hW])
        have hnorm4_int :
            Integrable (fun ω ↦ ‖F_seq k ω - ∫ ω', F_seq k ω' ∂P‖ ^ 4) P := by
          set Cs := (Real.sqrt (n k : ℝ))⁻¹ * (∑ i : Fin (p k), |U₁ k i s|) * Bk_ent
          set Ct := (Real.sqrt (n k : ℝ))⁻¹ * (∑ i : Fin (p k), |U₁ k i t|) * Bk_ent
          set CF := (n k : ℝ) * (n k : ℝ) * Cs * z.im⁻¹ * Ct
          refine Integrable.of_bound ((hF_am.sub aemeasurable_const).norm.pow_const
            4).aestronglyMeasurable ((CF + ‖∫ ω', F_seq k ω' ∂P‖) ^ 4)
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
              refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
                (add_le_add ?_ le_rfl)) 4
              have hcl : clampCols Bk_ent (fun l i ↦ Zk k ω i l) = fun l i ↦ Zk k ω i l :=
                clampCols_eq_self fun l i ↦ hZ_bdd ω i l
              have hW_bd (a : Fin (n k)) (u : Fin r) :
                  |Wk k ω a u| ≤
                    (Real.sqrt (n k : ℝ))⁻¹ * (∑ i : Fin (p k), |U₁ k i u|) * Bk_ent := by
                have h := abs_colW_clampCols_le (B_ent := Bk_ent) (U₁ k)
                  (by linarith : 0 ≤ Bk_ent) a u (fun l i ↦ Zk k ω i l)
                rw [hcl] at h
                have hZ : matrixOfCols (fun l i ↦ Zk k ω i l) = Zk k ω := by ext i l; rfl
                have hW : colW (n k) (U₁ k) (fun l i ↦ Zk k ω i l) = Wk k ω := by
                  dsimp only [Wk]; rw [colW_def, hZ]
                rwa [hW] at h
              have hC_ent (a b : Fin (n k)) :
                  ‖compRes (scaledSqrtMul (B k) (Zk k ω)) z a b‖ ≤ z.im⁻¹ :=
                (Matrix.norm_apply_le_l2_opNorm _ a b).trans
                  (by simpa [abs_of_pos hz] using l2_opNorm_compRes_le _ hz.ne')
              have hsum : F_seq k ω = ∑ a : Fin (n k), ∑ b : Fin (n k),
                  (Wk k ω a s : ℂ) * compRes (scaledSqrtMul (B k) (Zk k ω)) z a b *
                    (Wk k ω b t : ℂ) := by
                simp only [F_seq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
                  Finset.sum_mul]
                rw [Finset.sum_comm]
              rw [hsum]
              refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _
                ((n k : ℝ) * (Cs * z.im⁻¹ * Ct)) fun a _ ↦
                (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _
                  (Cs * z.im⁻¹ * Ct) fun b _ ↦ by
                  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_eq_abs, Real.norm_eq_abs]
                  exact mul_le_mul (mul_le_mul (hW_bd a s) (hC_ent a b) (norm_nonneg _)
                    (by positivity)) (hW_bd b t) (abs_nonneg _) (by positivity)).trans_eq
                  (by simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))).trans_eq ?_)
              simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, CF]; ring)
        have hmarkov : P (E k) ≤ ENNReal.ofReal
            (ε⁻¹ ^ 4 * ∫ ω, ‖F_seq k ω - ∫ ω', F_seq k ω' ∂P‖ ^ 4 ∂P) := by
          have hg_am : AEMeasurable
              (fun ω ↦ ENNReal.ofReal (‖F_seq k ω - ∫ ω', F_seq k ω' ∂P‖ ^ 4)) P :=
            ENNReal.measurable_ofReal.comp_aemeasurable
              ((hF_am.sub aemeasurable_const).norm.pow_const 4)
          have hsub : E k ⊆ {ω | ENNReal.ofReal (ε ^ 4) ≤
              ENNReal.ofReal (‖F_seq k ω - ∫ ω', F_seq k ω' ∂P‖ ^ 4)} := fun ω hω ↦
            ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hω 4)
          have h1 : ENNReal.ofReal (ε ^ 4) * P (E k) ≤
              ∫⁻ ω, ENNReal.ofReal (‖F_seq k ω - ∫ ω', F_seq k ω' ∂P‖ ^ 4) ∂P :=
            (mul_le_mul' le_rfl (measure_mono hsub)).trans
              (mul_meas_ge_le_lintegral₀ hg_am (ENNReal.ofReal (ε ^ 4)))
          rw [← ofReal_integral_eq_lintegral_ofReal hnorm4_int
            (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) 4)] at h1
          have hε4_pos : (0 : ℝ) < ε ^ 4 := by positivity
          have h2 : P (E k) ≤ (ENNReal.ofReal (ε ^ 4))⁻¹ *
              ENNReal.ofReal (∫ ω, ‖F_seq k ω - ∫ ω', F_seq k ω' ∂P‖ ^ 4 ∂P) := by
            calc P (E k) =
                  (ENNReal.ofReal (ε ^ 4))⁻¹ * (ENNReal.ofReal (ε ^ 4) * P (E k)) := by
                  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hε4_pos).ne'
                    ENNReal.ofReal_ne_top, one_mul]
              _ ≤ (ENNReal.ofReal (ε ^ 4))⁻¹ *
                    ENNReal.ofReal
                      (∫ ω, ‖F_seq k ω - ∫ ω', F_seq k ω' ∂P‖ ^ 4 ∂P) := by
                  gcongr
          refine h2.trans_eq ?_
          rw [← ENNReal.ofReal_inv_of_pos hε4_pos,
            ← ENNReal.ofReal_mul (by positivity), ← inv_pow]
        refine hmarkov.trans (ENNReal.ofReal_le_ofReal ?_)
        have hb2 := (burkholderEvenConst_pos 2).le
        have hb4 := (burkholderEvenConst_pos 4).le
        have hCS_le : 8 + 8 * burkholderEvenConst 2 *
            ((64 * burkholderEvenConst 2 * M4') ^ 2 +
              16 * 1024 * burkholderEvenConst 4 * (Bk_ent ^ 4 / (n k : ℝ) ^ 3) * M4' + 16) ≤
            CS_hi := by
          dsimp only [CS_hi]; gcongr
        have hsum_le : CW ^ 2 / (n k : ℝ) ^ 2 + CW8 * Bk_ent ^ 4 / (n k : ℝ) ^ 3 ≤
            max (CW ^ 2) (256 * CW8) *
              (((n k : ℝ) ^ 2)⁻¹ + (truncLevel (n k)) ^ 4 / (n k : ℝ) ^ 3) := by
          have h1 :
              CW ^ 2 / (n k : ℝ) ^ 2 ≤ max (CW ^ 2) (256 * CW8) * ((n k : ℝ) ^ 2)⁻¹ := by
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          have h2 : CW8 * Bk_ent ^ 4 / (n k : ℝ) ^ 3 ≤
              max (CW ^ 2) (256 * CW8) * ((truncLevel (n k)) ^ 4 / (n k : ℝ) ^ 3) := by
            have heq : CW8 * Bk_ent ^ 4 / (n k : ℝ) ^ 3 =
                (256 * CW8) * ((truncLevel (n k)) ^ 4 / (n k : ℝ) ^ 3) := by
              dsimp only [Bk_ent]; rw [mul_pow]; norm_num; ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _)
              (div_nonneg (pow_nonneg (truncLevel_pos (hS.sampleSize_pos k)).le 4) (by positivity))
          linarith
        refine (mul_le_mul_of_nonneg_left hmom4 (by positivity)).trans ?_
        have hstep :
            8192 * burkholderEvenConst 2 * (z.im⁻¹) ^ 4 *
                (1 + (‖B k‖ * (2 * ‖z‖ / z.im ^ 2)) ^ 4 *
                  (8 + 8 * burkholderEvenConst 2 *
                    ((64 * burkholderEvenConst 2 * M4') ^ 2 +
                      16 * 1024 * burkholderEvenConst 4 * (Bk_ent ^ 4 / (n k : ℝ) ^ 3) * M4' +
                      16))) *
                (CW ^ 2 / (n k : ℝ) ^ 2 + CW8 * Bk_ent ^ 4 / (n k : ℝ) ^ 3) ≤
              8192 * burkholderEvenConst 2 * (z.im⁻¹) ^ 4 *
                (1 + (U * (2 * ‖z‖ / z.im ^ 2)) ^ 4 * CS_hi) *
                (max (CW ^ 2) (256 * CW8) *
                  (((n k : ℝ) ^ 2)⁻¹ + (truncLevel (n k)) ^ 4 / (n k : ℝ) ^ 3)) := by
          gcongr
        exact (mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq (by dsimp [C4]; ring)
      have hsum_real : Summable (fun k ↦ C4 * (((n k : ℝ) ^ 2)⁻¹ +
          (truncLevel (n k)) ^ 4 / (n k : ℝ) ^ 3)) :=
        ((summable_inv_sq_of_strictMono hS.sampleSize_pos hn_mono).add
          (summable_truncLevel_pow_four_div_cube hS.sampleSize_pos hn_mono)).mul_left C4
      have hC4_nn : 0 ≤ C4 := by
        dsimp only [C4, CS_hi, CW, CW8]
        have := burkholderEvenConst_pos 2
        have := burkholderEvenConst_pos 4
        positivity
      have hsum_ne_top : ∑' k, P (E k) ≠ ∞ :=
        tsum_ennreal_ne_top_of_eventually_le_ofReal (fun k ↦ measure_ne_top P (E k))
          (fun k ↦ mul_nonneg hC4_nn (add_nonneg (by positivity)
            (div_nonneg (pow_nonneg (truncLevel_pos (hS.sampleSize_pos k)).le 4) (by positivity))))
          hsum_real htail_ev
      filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
      filter_upwards [hω] with k hk
      exact not_le.mp hk
    filter_upwards [ae_all_iff.mpr hball] with ω hω
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hδ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω q)
    exact ⟨N, fun k hk ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      exact (hN k hk).trans (by simpa [one_div] using hq)⟩
  filter_upwards [hae_conc] with ω hω
  simpa using hω.add hmean_lim

end AsymptoticBilinearAndSecular

end ProbabilityTheory
