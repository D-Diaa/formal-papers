module

public import PaperLib.Probability.SpikedSampleCovariance.BulkConvergence

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Integration

/-!
# Bilinear Resolvent Moment and Rosenthal Bounds

This module provides the deterministic resolvent-product bounds, independent-sum Rosenthal
inequalities, column-projection fourth-moment bounds, and leave-one-out `L²` concentration of
`looBeta` needed by `BilinearResolvent`:

1. `l2_opNorm_gramRes_mul_le` and `trace_silversteinApproxInv_mul_eq`.
2. `integral_sum_pow_two_mul_le_pi` and `integral_norm_sum_pow_two_mul_le_pi`.
3. `integral_norm_dotProduct_col_pow_four_eight_le` and `integral_sum_sq_colProj_pow_four_le`.
4. `integral_norm_looBeta_sub_mean_sq_le`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Section 1: Deterministic resolvent-product, trace, and Rosenthal bounds -/

section DeterministicAndRosenthal

/-- Operator-norm bound `‖gramRes Y z * Yℂ‖ ≤ √(2 ‖z‖) / Im z` for `z ∈ ℂ⁺`. -/
theorem l2_opNorm_gramRes_mul_le {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) {z : ℂ}
    (hz : 0 < z.im) :
    ‖gramRes Y z * Y.map Complex.ofReal‖ ≤ Real.sqrt (2 * ‖z‖) / z.im := by
  set D := gramRes Y z
  set Yℂ := Y.map Complex.ofReal
  set M := D * Yℂ
  have hD_norm : ‖D‖ ≤ z.im⁻¹ := by
    simpa [abs_of_pos hz] using l2_opNorm_gramRes_le Y hz.ne'
  have hD_conj : ‖Dᴴ‖ = ‖D‖ := Matrix.l2_opNorm_conjTranspose D
  have hDS : D * (Yℂ * Yℂᴴ) = 1 + z • D := by
    have h1 := gramRes_mul_sub_smul_one Y hz.ne'
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] at h1
    exact eq_add_of_sub_eq h1
  have hMM : M * Mᴴ = Dᴴ + z • (D * Dᴴ) := by
    calc M * Mᴴ = (D * (Yℂ * Yℂᴴ)) * Dᴴ := by
          simp only [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (1 + z • D) * Dᴴ := by rw [hDS]
      _ = Dᴴ + z • (D * Dᴴ) := by rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  have hsq_eq : ‖M‖ ^ 2 = ‖M * Mᴴ‖ := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self Mᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, ← sq] at h1
    exact h1.symm
  have hz_im_le : z.im ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z)
  have hsq_le : ‖M‖ ^ 2 ≤ (Real.sqrt (2 * ‖z‖) / z.im) ^ 2 := by
    rw [hsq_eq, hMM, div_pow, Real.sq_sqrt (by positivity)]
    calc ‖Dᴴ + z • (D * Dᴴ)‖
        ≤ ‖Dᴴ‖ + ‖z • (D * Dᴴ)‖ := norm_add_le _ _
      _ = ‖D‖ + ‖z‖ * ‖D * Dᴴ‖ := by rw [hD_conj, norm_smul]
      _ ≤ ‖D‖ + ‖z‖ * (‖D‖ * ‖D‖) := by
          gcongr
          simpa [hD_conj] using Matrix.l2_opNorm_mul D Dᴴ
      _ ≤ z.im⁻¹ + ‖z‖ * (z.im⁻¹ * z.im⁻¹) := by gcongr
      _ = (z.im + ‖z‖) / z.im ^ 2 := by field_simp [hz.ne']
      _ ≤ (2 * ‖z‖) / z.im ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- Exact trace of `silversteinApproxInv B z m * Bℂ` in terms of the spectral measure of `B`. -/
theorem trace_silversteinApproxInv_mul_eq {p : ℕ} [Nonempty (Fin p)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {z m : ℂ} (hz : z.im ≠ 0)
    (hinv : IsUnit (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • B.map Complex.ofReal))) :
    (silversteinApproxInv B z m * B.map Complex.ofReal).trace =
      -z⁻¹ * (p : ℂ) *
        ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m)
          ∂(B.spectralMeasure hB.isHermitian : Measure ℝ) := by
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  set Bℂ := B.map Complex.ofReal
  set R₀ := silversteinApproxInv B z m
  have hR₀_mul : R₀ * (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m • Bℂ)) = 1 := by
    dsimp only [R₀]
    rw [silversteinApproxInv_def]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hinv)
  have hR₀_eq : R₀ + m • (R₀ * Bℂ) = (-z⁻¹) • (1 : Matrix (Fin p) (Fin p) ℂ) := by
    have h1 : (-z) • (R₀ + m • (R₀ * Bℂ)) = 1 := by
      simpa [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one] using hR₀_mul
    have h2 := congrArg ((-z)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hz0), one_smul, inv_neg] at h2
    exact h2
  by_cases hm : m = 0
  · subst hm
    simp only [zero_smul, add_zero, mul_zero, div_one] at hR₀_eq ⊢
    rw [hR₀_eq, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.integral_spectralMeasure B hB.isHermitian, Fintype.card_fin]
    have htr_B : Bℂ.trace = ∑ i : Fin p, (hB.isHermitian.eigenvalues i : ℂ) := by
      calc Bℂ.trace = (B.trace : ℂ) := by simp [Bℂ, Matrix.trace]
        _ = ∑ i : Fin p, (hB.isHermitian.eigenvalues i : ℂ) := by
            simp [hB.isHermitian.trace_eq_sum_eigenvalues]
    have hp0 : (p : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by simpa using (Fintype.card_pos (α := Fin p)).ne')
    rw [htr_B]
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    field_simp [hp0, hz0]
  · have hmaster := (silverstein_master_identity hB (0 : Matrix (Fin p) (Fin 1) ℝ) hz hinv).1
    have hinv_negz {k : ℕ} :
        ((-z • (1 : Matrix (Fin k) (Fin k) ℂ)))⁻¹ = (-z⁻¹) • 1 := by
      refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      simp [inv_mul_cancel₀ hz0]
    have hcomp0 : compRes (0 : Matrix (Fin p) (Fin 1) ℝ) z = (-z⁻¹) • 1 := by
      rw [compRes_def]; simpa [← neg_smul] using (hinv_negz (k := 1))
    have hgram0 : gramRes (0 : Matrix (Fin p) (Fin 1) ℝ) z = (-z⁻¹) • 1 := by
      rw [gramRes_def]; simpa [← neg_smul] using (hinv_negz (k := p))
    rw [hcomp0, hgram0] at hmaster
    simp only [Nat.cast_one, inv_one, one_mul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, div_one] at hmaster
    rw [mul_one, mul_neg, mul_inv_cancel₀ hz0, add_neg_cancel, zero_sub] at hmaster
    have htr_sub :
        (R₀ - (-z⁻¹) • (1 : Matrix (Fin p) (Fin p) ℂ)).trace =
          -m * (R₀ * Bℂ).trace := by
      have h1 : R₀ - (-z⁻¹) • (1 : Matrix (Fin p) (Fin p) ℂ) = (-m) • (R₀ * Bℂ) := by
        rw [← hR₀_eq]; abel_nf; simp [neg_smul]
      rw [h1, Matrix.trace_smul, smul_eq_mul]
    rw [htr_sub] at hmaster
    have hkey : -(↑p * m * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m)
        ∂(B.spectralMeasure hB.isHermitian : Measure ℝ)) = z * m * (R₀ * Bℂ).trace := by
      simpa [mul_assoc] using hmaster
    have hzm : z * m ≠ 0 := mul_ne_zero hz0 hm
    apply mul_left_cancel₀ hzm
    calc z * m * (R₀ * Bℂ).trace
        = -(↑p * m * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m)
            ∂(B.spectralMeasure hB.isHermitian : Measure ℝ)) := hkey.symm
      _ = z * m * (-z⁻¹ * (p : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m)
            ∂(B.spectralMeasure hB.isHermitian : Measure ℝ)) := by field_simp [hz0]

/-- Even-order Rosenthal inequality for a sum of independent bounded mean-zero real functions on a
product probability space. -/
theorem integral_sum_pow_two_mul_le_pi {k : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin k → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    {g : Fin k → E → ℝ} (hg_meas : ∀ i, Measurable (g i))
    {Cg : ℝ} (hg_bdd : ∀ i x, |g i x| ≤ Cg) (hg_mean : ∀ i, ∫ x, g i x ∂μ i = 0)
    {m : ℕ} (hm : 1 ≤ m) :
    ∫ y, (∑ i : Fin k, g i (y i)) ^ (2 * m) ∂Measure.pi μ ≤
      burkholderEvenConst m *
        ((∑ i : Fin k, ∫ x, (g i x) ^ 2 ∂μ i) ^ m +
          ∑ i : Fin k, ∫ x, (g i x) ^ (2 * m) ∂μ i) := by
  by_cases hk : k = 0
  · subst hk
    simp [zero_pow (by omega : 2 * m ≠ 0), zero_pow (by omega : m ≠ 0)]
  have hCg : 0 ≤ Cg := by
    let i₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    have _ := nonempty_of_isProbabilityMeasure (μ i₀)
    exact (abs_nonneg (g i₀ (Classical.arbitrary E))).trans (hg_bdd i₀ _)
  let f : (Fin k → E) → ℝ := fun y ↦ ∑ i : Fin k, g i (y i)
  have hf_meas : Measurable f :=
    Finset.measurable_sum _ fun i _ ↦ (hg_meas i).comp (measurable_pi_apply i)
  have hf_bdd : ∀ y, |f y| ≤ (k : ℝ) * Cg := fun y ↦ by
    calc |∑ i : Fin k, g i (y i)|
        ≤ ∑ i : Fin k, |g i (y i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin k, Cg := Finset.sum_le_sum fun i _ ↦ hg_bdd i (y i)
      _ = (k : ℝ) * Cg := by simp
  have hf_mean : ∫ z, f z ∂Measure.pi μ = 0 := by
    have hint (i : Fin k) : Integrable (fun z : Fin k → E ↦ g i (z i)) (Measure.pi μ) :=
      Integrable.of_bound ((hg_meas i).comp (measurable_pi_apply i)).aestronglyMeasurable Cg
        (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (hg_bdd i _))
    dsimp only [f]
    rw [integral_finsetSum _ fun i _ ↦ hint i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmp := (MeasureTheory.measurePreserving_eval μ i).map_eq
    rw [← hg_mean i, ← hmp,
      integral_map (measurable_pi_apply i).aemeasurable (hg_meas i).aestronglyMeasurable]
  have hce (t : ℕ) (y : Fin k → E) :
      piCondExp μ t f y = ∑ i : Fin k, if i.val < t then g i (y i) else 0 := by
    rw [piCondExp_def]
    have hint (i : Fin k) :
        Integrable (fun w : Fin k → E ↦ g i (splice t y w i)) (Measure.pi μ) := by
      refine Integrable.of_bound ?_ Cg (ae_of_all _ fun w ↦ by
        simpa [Real.norm_eq_abs] using hg_bdd i _)
      by_cases hi : i.val < t
      · simp only [splice_apply, hi, ↓reduceIte]; exact aestronglyMeasurable_const
      · simp only [splice_apply, hi, ↓reduceIte]
        exact ((hg_meas i).comp (measurable_pi_apply i)).aestronglyMeasurable
    rw [show (fun w ↦ f (splice t y w)) =
        fun w ↦ ∑ i : Fin k, g i (splice t y w i) from rfl,
      integral_finsetSum _ fun i _ ↦ hint i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.val < t
    · simp only [splice_apply, hi, ↓reduceIte, integral_const, probReal_univ, one_smul]
    · simp only [splice_apply, hi, ↓reduceIte]
      have hmp := (MeasureTheory.measurePreserving_eval μ i).map_eq
      rw [← hg_mean i, ← hmp,
        integral_map (measurable_pi_apply i).aemeasurable (hg_meas i).aestronglyMeasurable]
  have hD (j : Fin k) (y : Fin k → E) :
      piCondExp μ (j.val + 1) f y - piCondExp μ j.val f y = g j (y j) := by
    rw [hce (j.val + 1) y, hce j.val y, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      by_cases hlt : i.val < j.val
      · simp [hlt, Nat.lt_succ_of_lt hlt]
      · have hge : ¬(i.val < j.val + 1) := by omega
        simp [hlt, hge]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hV (j : Fin k) (y : Fin k → E) :
      piCondExp μ j.val
          (fun z ↦ (piCondExp μ (j.val + 1) f z - piCondExp μ j.val f z) ^ 2) y =
        ∫ x, (g j x) ^ 2 ∂μ j := by
    simp_rw [hD j]
    rw [piCondExp_def]
    simp only [splice_apply, lt_self_iff_false, ↓reduceIte]
    have hmp := (MeasureTheory.measurePreserving_eval μ j).map_eq
    rw [← hmp, integral_map (measurable_pi_apply j).aemeasurable
      ((hg_meas j).pow_const 2).aestronglyMeasurable]
  have hbr := integral_sub_mean_pow_two_mul_le_pi μ hf_meas hf_bdd hm
  dsimp only at hbr
  simp_rw [hf_mean, sub_zero, hV, hD] at hbr
  have hconst :
      ∫ _ : Fin k → E, (∑ j : Fin k, ∫ x, (g j x) ^ 2 ∂μ j) ^ m ∂Measure.pi μ =
        (∑ j : Fin k, ∫ x, (g j x) ^ 2 ∂μ j) ^ m := by
    simp [integral_const, probReal_univ]
  have hD2m (j : Fin k) :
      ∫ y, (g j (y j)) ^ (2 * m) ∂Measure.pi μ = ∫ x, (g j x) ^ (2 * m) ∂μ j := by
    have hmp := (MeasureTheory.measurePreserving_eval μ j).map_eq
    rw [← hmp, integral_map (measurable_pi_apply j).aemeasurable
      ((hg_meas j).pow_const (2 * m)).aestronglyMeasurable]
  rw [hconst] at hbr; simp_rw [hD2m] at hbr; exact hbr

/-- Even-order Rosenthal inequality for a sum of independent bounded mean-zero complex functions
on a product probability space. -/
theorem integral_norm_sum_pow_two_mul_le_pi {k : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin k → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    {g : Fin k → E → ℂ} (hg_meas : ∀ i, Measurable (g i))
    {Cg : ℝ} (hg_bdd : ∀ i x, ‖g i x‖ ≤ Cg) (hg_mean : ∀ i, ∫ x, g i x ∂μ i = 0)
    {m : ℕ} (hm : 1 ≤ m) :
    ∫ y, ‖∑ i : Fin k, g i (y i)‖ ^ (2 * m) ∂Measure.pi μ ≤
      (2 : ℝ) ^ (2 * m + 1) * burkholderEvenConst m *
        ((∑ i : Fin k, ∫ x, ‖g i x‖ ^ 2 ∂μ i) ^ m +
          ∑ i : Fin k, ∫ x, ‖g i x‖ ^ (2 * m) ∂μ i) := by
  by_cases hk : k = 0
  · subst hk
    simp [zero_pow (by omega : 2 * m ≠ 0), zero_pow (by omega : m ≠ 0)]
  have hCg : 0 ≤ Cg := by
    let i₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    have _ := nonempty_of_isProbabilityMeasure (μ i₀)
    exact (norm_nonneg (g i₀ (Classical.arbitrary E))).trans (hg_bdd i₀ _)
  have hint_g (i : Fin k) : Integrable (g i) (μ i) :=
    Integrable.of_bound (hg_meas i).aestronglyMeasurable Cg (ae_of_all _ (hg_bdd i))
  have hre_mean (i : Fin k) : ∫ x, (g i x).re ∂μ i = 0 := by
    rw [show ∫ x, (g i x).re ∂μ i = (∫ x, g i x ∂μ i).re by
      simpa using Complex.reCLM.integral_comp_comm (hint_g i), hg_mean i, Complex.zero_re]
  have him_mean (i : Fin k) : ∫ x, (g i x).im ∂μ i = 0 := by
    rw [show ∫ x, (g i x).im ∂μ i = (∫ x, g i x ∂μ i).im by
      simpa using Complex.imCLM.integral_comp_comm (hint_g i), hg_mean i, Complex.zero_im]
  have hre := integral_sum_pow_two_mul_le_pi μ
    (fun i ↦ Complex.continuous_re.measurable.comp (hg_meas i))
    (fun i x ↦ (Complex.abs_re_le_norm (g i x)).trans (hg_bdd i x)) hre_mean hm
  have him := integral_sum_pow_two_mul_le_pi μ
    (fun i ↦ Complex.continuous_im.measurable.comp (hg_meas i))
    (fun i x ↦ (Complex.abs_im_le_norm (g i x)).trans (hg_bdd i x)) him_mean hm
  have hsum_meas : Measurable (fun y : Fin k → E ↦ ∑ i : Fin k, g i (y i)) :=
    Finset.measurable_sum _ fun i _ ↦ (hg_meas i).comp (measurable_pi_apply i)
  have hsum_bdd (y : Fin k → E) : ‖∑ i : Fin k, g i (y i)‖ ≤ (k : ℝ) * Cg :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hg_bdd i (y i)).trans_eq (by simp))
  have hint_L : Integrable (fun y ↦ ‖∑ i : Fin k, g i (y i)‖ ^ (2 * m)) (Measure.pi μ) :=
    Integrable.of_bound (hsum_meas.norm.pow_const _).aestronglyMeasurable
      (((k : ℝ) * Cg) ^ (2 * m)) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hsum_bdd y) _)
  have hint_re :
      Integrable (fun y ↦ (∑ i : Fin k, (g i (y i)).re) ^ (2 * m)) (Measure.pi μ) := by
    refine Integrable.of_bound
      ((Finset.measurable_sum _ fun i _ ↦
        Complex.continuous_re.measurable.comp ((hg_meas i).comp (measurable_pi_apply i))).pow_const
          (2 * m)).aestronglyMeasurable
      (((k : ℝ) * Cg) ^ (2 * m)) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, ← Complex.re_sum]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (hsum_bdd y)) _
  have hint_im :
      Integrable (fun y ↦ (∑ i : Fin k, (g i (y i)).im) ^ (2 * m)) (Measure.pi μ) := by
    refine Integrable.of_bound
      ((Finset.measurable_sum _ fun i _ ↦
        Complex.continuous_im.measurable.comp ((hg_meas i).comp (measurable_pi_apply i))).pow_const
          (2 * m)).aestronglyMeasurable
      (((k : ℝ) * Cg) ^ (2 * m)) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, ← Complex.im_sum]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans (hsum_bdd y)) _
  have hpt (y : Fin k → E) :
      ‖∑ i : Fin k, g i (y i)‖ ^ (2 * m) ≤
        (2 : ℝ) ^ (2 * m) * ((∑ i : Fin k, (g i (y i)).re) ^ (2 * m) +
          (∑ i : Fin k, (g i (y i)).im) ^ (2 * m)) := by
    set w := ∑ i : Fin k, g i (y i)
    have hw_le : ‖w‖ ≤ |w.re| + |w.im| := by
      have hsq : ‖w‖ ^ 2 ≤ (|w.re| + |w.im|) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
        nlinarith [sq_abs w.re, sq_abs w.im, abs_nonneg w.re, abs_nonneg w.im]
      exact le_of_sq_le_sq hsq (by positivity)
    have hpow : (|w.re| + |w.im|) ^ (2 * m) ≤
        (2 : ℝ) ^ (2 * m) * (|w.re| ^ (2 * m) + |w.im| ^ (2 * m)) := by
      have hmax : |w.re| + |w.im| ≤ 2 * max |w.re| |w.im| := by
        linarith [le_max_left |w.re| |w.im|, le_max_right |w.re| |w.im|]
      calc (|w.re| + |w.im|) ^ (2 * m)
          ≤ (2 * max |w.re| |w.im|) ^ (2 * m) := pow_le_pow_left₀ (by positivity) hmax _
        _ = (2 : ℝ) ^ (2 * m) * (max |w.re| |w.im|) ^ (2 * m) := mul_pow ..
        _ ≤ (2 : ℝ) ^ (2 * m) * (|w.re| ^ (2 * m) + |w.im| ^ (2 * m)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total |w.re| |w.im| with h | h
            · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg w.re) (2 * m)]
            · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg w.im) (2 * m)]
    have hev : Even (2 * m) := even_two_mul m
    rw [hev.pow_abs, hev.pow_abs] at hpow
    have hre_s : w.re = ∑ i : Fin k, (g i (y i)).re := by simp [w, Complex.re_sum]
    have him_s : w.im = ∑ i : Fin k, (g i (y i)).im := by simp [w, Complex.im_sum]
    calc ‖w‖ ^ (2 * m)
        ≤ (|w.re| + |w.im|) ^ (2 * m) := pow_le_pow_left₀ (norm_nonneg w) hw_le _
      _ ≤ (2 : ℝ) ^ (2 * m) * (w.re ^ (2 * m) + w.im ^ (2 * m)) := hpow
      _ = (2 : ℝ) ^ (2 * m) * ((∑ i : Fin k, (g i (y i)).re) ^ (2 * m) +
            (∑ i : Fin k, (g i (y i)).im) ^ (2 * m)) := by rw [hre_s, him_s]
  have hcomp_sq (i : Fin k) :
      ∫ x, (g i x).re ^ 2 ∂μ i ≤ ∫ x, ‖g i x‖ ^ 2 ∂μ i ∧
      ∫ x, (g i x).im ^ 2 ∂μ i ≤ ∫ x, ‖g i x‖ ^ 2 ∂μ i := by
    have h1 : Integrable (fun x ↦ ‖g i x‖ ^ 2) (μ i) :=
      Integrable.of_bound ((hg_meas i).norm.pow_const 2).aestronglyMeasurable (Cg ^ 2)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hg_bdd i x) 2)
    refine ⟨integral_mono
      (Integrable.of_bound
        ((Complex.continuous_re.measurable.comp (hg_meas i)).pow_const 2).aestronglyMeasurable
        (Cg ^ 2) (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((Complex.abs_re_le_norm _).trans (hg_bdd i x)) 2))
      h1 (fun x ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2),
      integral_mono
      (Integrable.of_bound
        ((Complex.continuous_im.measurable.comp (hg_meas i)).pow_const 2).aestronglyMeasurable
        (Cg ^ 2) (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((Complex.abs_im_le_norm _).trans (hg_bdd i x)) 2))
      h1 (fun x ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2)⟩
  have hcomp_2m (i : Fin k) :
      ∫ x, (g i x).re ^ (2 * m) ∂μ i ≤ ∫ x, ‖g i x‖ ^ (2 * m) ∂μ i ∧
      ∫ x, (g i x).im ^ (2 * m) ∂μ i ≤ ∫ x, ‖g i x‖ ^ (2 * m) ∂μ i := by
    have hev : Even (2 * m) := even_two_mul m
    have h1 : Integrable (fun x ↦ ‖g i x‖ ^ (2 * m)) (μ i) :=
      Integrable.of_bound ((hg_meas i).norm.pow_const _).aestronglyMeasurable (Cg ^ (2 * m))
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hg_bdd i x) _)
    refine ⟨integral_mono
      (Integrable.of_bound
        ((Complex.continuous_re.measurable.comp (hg_meas i)).pow_const _).aestronglyMeasurable
        (Cg ^ (2 * m)) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((Complex.abs_re_le_norm _).trans (hg_bdd i x)) _))
      h1 (fun x ↦ by
        rw [← hev.pow_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _),
      integral_mono
      (Integrable.of_bound
        ((Complex.continuous_im.measurable.comp (hg_meas i)).pow_const _).aestronglyMeasurable
        (Cg ^ (2 * m)) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((Complex.abs_im_le_norm _).trans (hg_bdd i x)) _))
      h1 (fun x ↦ by
        rw [← hev.pow_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) _)⟩
  have hsum_le_re :
      (∑ i : Fin k, ∫ x, (g i x).re ^ 2 ∂μ i) ^ m +
          ∑ i : Fin k, ∫ x, (g i x).re ^ (2 * m) ∂μ i ≤
        (∑ i : Fin k, ∫ x, ‖g i x‖ ^ 2 ∂μ i) ^ m +
          ∑ i : Fin k, ∫ x, ‖g i x‖ ^ (2 * m) ∂μ i :=
    add_le_add (pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (Finset.sum_le_sum fun i _ ↦ (hcomp_sq i).1) m)
      (Finset.sum_le_sum fun i _ ↦ (hcomp_2m i).1)
  have hsum_le_im :
      (∑ i : Fin k, ∫ x, (g i x).im ^ 2 ∂μ i) ^ m +
          ∑ i : Fin k, ∫ x, (g i x).im ^ (2 * m) ∂μ i ≤
        (∑ i : Fin k, ∫ x, ‖g i x‖ ^ 2 ∂μ i) ^ m +
          ∑ i : Fin k, ∫ x, ‖g i x‖ ^ (2 * m) ∂μ i :=
    add_le_add (pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (Finset.sum_le_sum fun i _ ↦ (hcomp_sq i).2) m)
      (Finset.sum_le_sum fun i _ ↦ (hcomp_2m i).2)
  calc ∫ y, ‖∑ i : Fin k, g i (y i)‖ ^ (2 * m) ∂Measure.pi μ
      ≤ ∫ y, (2 : ℝ) ^ (2 * m) * ((∑ i : Fin k, (g i (y i)).re) ^ (2 * m) +
          (∑ i : Fin k, (g i (y i)).im) ^ (2 * m)) ∂Measure.pi μ :=
        integral_mono hint_L ((hint_re.add hint_im).const_mul _) hpt
    _ = (2 : ℝ) ^ (2 * m) * ((∫ y, (∑ i : Fin k, (g i (y i)).re) ^ (2 * m) ∂Measure.pi μ) +
          ∫ y, (∑ i : Fin k, (g i (y i)).im) ^ (2 * m) ∂Measure.pi μ) := by
        rw [integral_const_mul, integral_add hint_re hint_im]
    _ ≤ (2 : ℝ) ^ (2 * m) *
          (burkholderEvenConst m *
            ((∑ i : Fin k, ∫ x, ‖g i x‖ ^ 2 ∂μ i) ^ m +
              ∑ i : Fin k, ∫ x, ‖g i x‖ ^ (2 * m) ∂μ i) +
           burkholderEvenConst m *
            ((∑ i : Fin k, ∫ x, ‖g i x‖ ^ 2 ∂μ i) ^ m +
              ∑ i : Fin k, ∫ x, ‖g i x‖ ^ (2 * m) ∂μ i)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact hre.trans (mul_le_mul_of_nonneg_left hsum_le_re (burkholderEvenConst_pos m).le)
        · exact him.trans (mul_le_mul_of_nonneg_left hsum_le_im (burkholderEvenConst_pos m).le)
    _ = (2 : ℝ) ^ (2 * m + 1) * burkholderEvenConst m *
          ((∑ i : Fin k, ∫ x, ‖g i x‖ ^ 2 ∂μ i) ^ m +
            ∑ i : Fin k, ∫ x, ‖g i x‖ ^ (2 * m) ∂μ i) := by
        rw [pow_succ]; ring

/-- Single-column complex linear-form 4th and 8th moment bounds for a standardized bounded random
matrix `Z`. -/
theorem integral_norm_dotProduct_col_pow_four_eight_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ} {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    (j : Fin n) (v : Fin p → ℂ) :
    let μj : Measure (Fin p → ℝ) := P.map (fun ω i ↦ Z ω i j)
    (∫ u, ‖∑ i : Fin p, v i * (u i : ℂ)‖ ^ 4 ∂μj ≤
      64 * burkholderEvenConst 2 * M4 * (∑ i : Fin p, ‖v i‖ ^ 2) ^ 2) ∧
    (∫ u, ‖∑ i : Fin p, v i * (u i : ℂ)‖ ^ 8 ∂μj ≤
      1024 * burkholderEvenConst 4 * B_ent ^ 4 * M4 * (∑ i : Fin p, ‖v i‖ ^ 2) ^ 4) := by
  intro μj
  let ν : Fin p → Measure ℝ := fun i ↦ P.map (fun ω ↦ Z ω i j)
  have _ (i : Fin p) : IsProbabilityMeasure (ν i) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hZ.aemeasurable_entry i j) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hcol_indep : iIndepFun (fun i : Fin p ↦ fun ω ↦ Z ω i j) P :=
    hZ.iIndepFun.precomp (g := fun i : Fin p ↦ (i, j)) fun _ _ h ↦ (Prod.mk.inj h).1
  have hμj_eq : μj = Measure.pi ν :=
    hcol_indep.map_fun_eq_pi_map (fun i ↦ hZ.aemeasurable_entry i j)
  rw [hμj_eq]
  set Vmax : ℝ := ∑ i : Fin p, ‖v i‖
  let cl1 : ℝ → ℝ := fun x ↦ clampVec B_ent (fun _ : Fin 1 ↦ x) 0
  have hcl1_meas : Measurable cl1 :=
    (measurable_pi_apply 0).comp ((measurable_clampVec B_ent).comp
      (measurable_pi_iff.2 fun _ ↦ measurable_id))
  let g : Fin p → ℝ → ℂ := fun i x ↦ v i * (cl1 x : ℂ)
  have hg_meas (i : Fin p) : Measurable (g i) :=
    measurable_const.mul (Complex.continuous_ofReal.measurable.comp hcl1_meas)
  have hg_bdd (i : Fin p) (x : ℝ) : ‖g i x‖ ≤ Vmax * B_ent := by
    dsimp only [g, cl1]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hvi : ‖v i‖ ≤ Vmax := Finset.single_le_sum (f := fun a : Fin p ↦ ‖v a‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    exact mul_le_mul hvi (abs_clampVec_le (by linarith) _ 0) (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hae_cl (i : Fin p) : ∀ᵐ x ∂ν i, cl1 x = x := by
    change ∀ᵐ x ∂P.map (fun ω ↦ Z ω i j), cl1 x = id x
    rw [ae_map_iff (hZ.aemeasurable_entry i j) (measurableSet_eq_fun hcl1_meas measurable_id)]
    exact ae_of_all _ fun ω ↦ congrFun
      (clampVec_eq_self (B := B_ent) (u := fun _ : Fin 1 ↦ Z ω i j) fun _ ↦ hZ_bdd ω i j) 0
  have hae_pi : ∀ᵐ u ∂Measure.pi ν, ∀ i : Fin p, cl1 (u i) = u i :=
    ae_all_iff.mpr fun i ↦
      (MeasureTheory.measurePreserving_eval ν i).quasiMeasurePreserving.ae (hae_cl i)
  have hg_mean (i : Fin p) : ∫ x, g i x ∂ν i = 0 := by
    have hcongr : ∫ x, g i x ∂ν i = ∫ x, v i * (x : ℂ) ∂ν i :=
      integral_congr_ae ((hae_cl i).mono fun x hx ↦ by dsimp only [g]; rw [hx])
    rw [hcongr, integral_const_mul]
    have h1 : ∫ x, (x : ℂ) ∂ν i = ((∫ x, x ∂ν i : ℝ) : ℂ) := by
      have hint : Integrable (fun x : ℝ ↦ x) (ν i) :=
        (integrable_map_measure aestronglyMeasurable_id (hZ.aemeasurable_entry i j)).2
          (hZ.integrable_entry i j)
      simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hint)
    have h0 : ∫ x, x ∂ν i = 0 := by
      dsimp only [ν]
      exact (integral_map (hZ.aemeasurable_entry i j) aestronglyMeasurable_id).trans
        (hZ.integral_entry i j)
    rw [h1, h0, Complex.ofReal_zero, mul_zero]
  have hpow4_abs (x : ℝ) : |x| ^ 4 = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, (even_two_mul 2).pow_abs]
  have hpow8_abs (x : ℝ) : |x| ^ 8 = x ^ 8 := by
    rw [show (8 : ℕ) = 2 * 4 from rfl, (even_two_mul 4).pow_abs]
  have hsq_eq (i : Fin p) : ∫ x, ‖g i x‖ ^ 2 ∂ν i = ‖v i‖ ^ 2 := by
    have hcongr : ∫ x, ‖g i x‖ ^ 2 ∂ν i = ∫ x, ‖v i‖ ^ 2 * x ^ 2 ∂ν i :=
      integral_congr_ae ((hae_cl i).mono fun x hx ↦ by
        dsimp only [g]; rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs])
    rw [hcongr, integral_const_mul]
    have hmp : ∫ x, x ^ 2 ∂ν i = ∫ ω, (Z ω i j) ^ 2 ∂P :=
      integral_map (hZ.aemeasurable_entry i j) (continuous_id.pow 2).aestronglyMeasurable
    rw [hmp, hZ.integral_sq_entry i j, mul_one]
  have h4_le (i : Fin p) : ∫ x, ‖g i x‖ ^ 4 ∂ν i ≤ ‖v i‖ ^ 4 * M4 := by
    have hcongr : ∫ x, ‖g i x‖ ^ 4 ∂ν i = ∫ x, ‖v i‖ ^ 4 * x ^ 4 ∂ν i :=
      integral_congr_ae ((hae_cl i).mono fun x hx ↦ by
        dsimp only [g]; rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, hpow4_abs])
    rw [hcongr, integral_const_mul]
    have hmp : ∫ x, x ^ 4 ∂ν i = ∫ ω, (Z ω i j) ^ 4 ∂P :=
      integral_map (hZ.aemeasurable_entry i j) (continuous_id.pow 4).aestronglyMeasurable
    rw [hmp]
    exact mul_le_mul_of_nonneg_left (hZ.integral_pow_four_entry_le i j) (by positivity)
  have h8_le (i : Fin p) : ∫ x, ‖g i x‖ ^ 8 ∂ν i ≤ ‖v i‖ ^ 8 * B_ent ^ 4 * M4 := by
    have hcongr : ∫ x, ‖g i x‖ ^ 8 ∂ν i = ∫ x, ‖v i‖ ^ 8 * x ^ 8 ∂ν i :=
      integral_congr_ae ((hae_cl i).mono fun x hx ↦ by
        dsimp only [g]; rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, hpow8_abs])
    rw [hcongr, integral_const_mul]
    have hmp : ∫ x, x ^ 8 ∂ν i = ∫ ω, (Z ω i j) ^ 8 ∂P :=
      integral_map (hZ.aemeasurable_entry i j) (continuous_id.pow 8).aestronglyMeasurable
    rw [hmp]
    have hx8 : ∫ ω, (Z ω i j) ^ 8 ∂P ≤ B_ent ^ 4 * M4 := by
      have hint8 : Integrable (fun ω ↦ (Z ω i j) ^ 8) P :=
        Integrable.of_bound ((hZ.aemeasurable_entry i j).pow_const 8).aestronglyMeasurable
          (B_ent ^ 8) (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hZ_bdd ω i j) 8)
      have hpt : ∀ ω, (Z ω i j) ^ 8 ≤ B_ent ^ 4 * (Z ω i j) ^ 4 := fun ω ↦ by
        have h4 : (Z ω i j) ^ 4 ≤ B_ent ^ 4 := by
          rw [← hpow4_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_bdd ω i j) 4
        nlinarith [pow_nonneg (sq_nonneg (Z ω i j)) 2]
      calc ∫ ω, (Z ω i j) ^ 8 ∂P
          ≤ ∫ ω, B_ent ^ 4 * (Z ω i j) ^ 4 ∂P :=
            integral_mono hint8 ((hZ.integrable_pow_four_entry i j).const_mul _) hpt
        _ = B_ent ^ 4 * ∫ ω, (Z ω i j) ^ 4 ∂P := integral_const_mul _ _
        _ ≤ B_ent ^ 4 * M4 :=
            mul_le_mul_of_nonneg_left (hZ.integral_pow_four_entry_le i j) (by positivity)
    calc ‖v i‖ ^ 8 * ∫ ω, (Z ω i j) ^ 8 ∂P
        ≤ ‖v i‖ ^ 8 * (B_ent ^ 4 * M4) := mul_le_mul_of_nonneg_left hx8 (by positivity)
      _ = ‖v i‖ ^ 8 * B_ent ^ 4 * M4 := by ring
  set S2 : ℝ := ∑ i : Fin p, ‖v i‖ ^ 2
  have hS2_le (i : Fin p) : ‖v i‖ ^ 2 ≤ S2 :=
    Finset.single_le_sum (f := fun a : Fin p ↦ ‖v a‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  have hsum4_le : ∑ i : Fin p, ‖v i‖ ^ 4 ≤ S2 ^ 2 := by
    calc ∑ i : Fin p, ‖v i‖ ^ 4
        ≤ ∑ i : Fin p, S2 * ‖v i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          nlinarith [hS2_le i, sq_nonneg ‖v i‖]
      _ = S2 ^ 2 := by rw [← Finset.mul_sum, sq]
  have hsum8_le : ∑ i : Fin p, ‖v i‖ ^ 8 ≤ S2 ^ 4 := by
    calc ∑ i : Fin p, ‖v i‖ ^ 8
        ≤ ∑ i : Fin p, S2 ^ 3 * ‖v i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have h3 : (‖v i‖ ^ 2) ^ 3 ≤ S2 ^ 3 := pow_le_pow_left₀ (sq_nonneg _) (hS2_le i) 3
          calc ‖v i‖ ^ 8 = (‖v i‖ ^ 2) ^ 3 * ‖v i‖ ^ 2 := by ring
            _ ≤ S2 ^ 3 * ‖v i‖ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = S2 ^ 4 := by rw [← Finset.mul_sum]; ring
  constructor
  · have hcongr : ∫ u, ‖∑ i : Fin p, v i * (u i : ℂ)‖ ^ 4 ∂Measure.pi ν =
        ∫ u, ‖∑ i : Fin p, g i (u i)‖ ^ 4 ∂Measure.pi ν :=
      integral_congr_ae (hae_pi.mono fun u hu ↦
        congrArg (fun x : ℂ ↦ ‖x‖ ^ 4) (Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [g]; rw [hu i]))
    rw [hcongr]
    have hr := integral_norm_sum_pow_two_mul_le_pi ν hg_meas hg_bdd hg_mean (m := 2) (by omega)
    simp_rw [hsq_eq] at hr
    refine hr.trans ?_
    have hsum_4 : ∑ i : Fin p, ∫ x, ‖g i x‖ ^ 4 ∂ν i ≤ M4 * S2 ^ 2 := by
      calc ∑ i : Fin p, ∫ x, ‖g i x‖ ^ 4 ∂ν i
          ≤ ∑ i : Fin p, ‖v i‖ ^ 4 * M4 := Finset.sum_le_sum fun i _ ↦ h4_le i
        _ = M4 * ∑ i : Fin p, ‖v i‖ ^ 4 := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ M4 * S2 ^ 2 := mul_le_mul_of_nonneg_left hsum4_le (by linarith)
    have h1_le : S2 ^ 2 ≤ M4 * S2 ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hM4
    calc (2 : ℝ) ^ (2 * 2 + 1) * burkholderEvenConst 2 *
            (S2 ^ 2 + ∑ i : Fin p, ∫ x, ‖g i x‖ ^ 4 ∂ν i)
        ≤ (2 : ℝ) ^ (2 * 2 + 1) * burkholderEvenConst 2 * (M4 * S2 ^ 2 + M4 * S2 ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add h1_le hsum_4)
            (mul_nonneg (by positivity) (burkholderEvenConst_pos 2).le)
      _ = 64 * burkholderEvenConst 2 * M4 * S2 ^ 2 := by norm_num; ring
  · have hcongr : ∫ u, ‖∑ i : Fin p, v i * (u i : ℂ)‖ ^ 8 ∂Measure.pi ν =
        ∫ u, ‖∑ i : Fin p, g i (u i)‖ ^ 8 ∂Measure.pi ν :=
      integral_congr_ae (hae_pi.mono fun u hu ↦
        congrArg (fun x : ℂ ↦ ‖x‖ ^ 8) (Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [g]; rw [hu i]))
    rw [hcongr]
    have hr := integral_norm_sum_pow_two_mul_le_pi ν hg_meas hg_bdd hg_mean (m := 4) (by omega)
    simp_rw [hsq_eq] at hr
    refine hr.trans ?_
    have hsum_8 : ∑ i : Fin p, ∫ x, ‖g i x‖ ^ 8 ∂ν i ≤ B_ent ^ 4 * M4 * S2 ^ 4 := by
      calc ∑ i : Fin p, ∫ x, ‖g i x‖ ^ 8 ∂ν i
          ≤ ∑ i : Fin p, ‖v i‖ ^ 8 * B_ent ^ 4 * M4 := Finset.sum_le_sum fun i _ ↦ h8_le i
        _ = B_ent ^ 4 * M4 * ∑ i : Fin p, ‖v i‖ ^ 8 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ B_ent ^ 4 * M4 * S2 ^ 4 := mul_le_mul_of_nonneg_left hsum8_le (by positivity)
    have hBM1 : 1 ≤ B_ent ^ 4 * M4 := by have := one_le_pow₀ hB1 (n := 4); nlinarith
    have h1_le : S2 ^ 4 ≤ B_ent ^ 4 * M4 * S2 ^ 4 := le_mul_of_one_le_left (by positivity) hBM1
    calc (2 : ℝ) ^ (2 * 4 + 1) * burkholderEvenConst 4 *
            (S2 ^ 4 + ∑ i : Fin p, ∫ x, ‖g i x‖ ^ 8 ∂ν i)
        ≤ (2 : ℝ) ^ (2 * 4 + 1) * burkholderEvenConst 4 *
            (B_ent ^ 4 * M4 * S2 ^ 4 + B_ent ^ 4 * M4 * S2 ^ 4) :=
          mul_le_mul_of_nonneg_left (add_le_add h1_le hsum_8)
            (mul_nonneg (by positivity) (burkholderEvenConst_pos 4).le)
      _ = 1024 * burkholderEvenConst 4 * B_ent ^ 4 * M4 * S2 ^ 4 := by norm_num; ring

/-- Fourth moment of the column-projection norm `∑ l, (W l t)^2` for
`W = (√n)⁻¹ • (Zᵀ * U₁)` with orthonormal columns `U₁ᵀ * U₁ = 1`. -/
theorem integral_sum_sq_colProj_pow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n r : ℕ} [Nonempty (Fin n)] {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {U₁ : Matrix (Fin p) (Fin r) ℝ} (hU₁_ortho : U₁ᵀ * U₁ = 1) (t : Fin r) :
    let W : Ω → Matrix (Fin n) (Fin r) ℝ := fun ω ↦
      (Real.sqrt (n : ℝ))⁻¹ • ((Z ω)ᵀ * U₁)
    ∫ ω, (∑ l : Fin n, (W ω l t) ^ 2) ^ 4 ∂P ≤
      8 + 8 * burkholderEvenConst 2 *
        ((64 * burkholderEvenConst 2 * M4) ^ 2 +
          16 * 1024 * burkholderEvenConst 4 * (B_ent ^ 4 / (n : ℝ) ^ 3) * M4 + 16) := by
  intro W
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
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
  have hu_norm : ∑ i : Fin p, (U₁ i t) ^ 2 = 1 := by
    have h1 := congrFun (congrFun hU₁_ortho t) t
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq] using h1
  have hu_normC : ∑ i : Fin p, ‖(U₁ i t : ℂ)‖ ^ 2 = 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hu_norm
  let g : Fin n → (Fin p → ℝ) → ℝ := fun _ u ↦
    ((n : ℝ)⁻¹) * ((∑ i : Fin p, U₁ i t * clampVec B_ent u i) ^ 2 - 1)
  have hg_meas (l : Fin n) : Measurable (g l) :=
    measurable_const.mul
      (((Finset.measurable_sum _ fun i _ ↦
        measurable_const.mul
          ((measurable_pi_apply i).comp (measurable_clampVec B_ent))).pow_const 2).sub
        measurable_const)
  set Cg : ℝ := ((n : ℝ)⁻¹) * (((∑ i : Fin p, |U₁ i t|) * B_ent) ^ 2 + 1)
  have hcl_lin_bd (u : Fin p → ℝ) :
      |∑ i : Fin p, U₁ i t * clampVec B_ent u i| ≤ (∑ i : Fin p, |U₁ i t|) * B_ent :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_clampVec_le (by linarith) u i)
        (abs_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm)
  have hg_bdd (l : Fin n) (u : Fin p → ℝ) : |g l u| ≤ Cg := by
    dsimp only [g, Cg]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ (by simp)))
      (inv_nonneg.mpr hn_pos.le)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcl_lin_bd u) 2
  have hae_u (l : Fin n) : ∀ᵐ u ∂μ l, clampVec B_ent u = u := by
    change ∀ᵐ u ∂P.map (fun ω i ↦ Z ω i l), clampVec B_ent u = id u
    rw [ae_map_iff (aemeasurable_cols_of_entries hZ.aemeasurable_entry l)
      (measurableSet_eq_fun (measurable_clampVec B_ent) measurable_id)]
    exact ae_of_all _ fun ω ↦ clampVec_eq_self fun i ↦ hZ_bdd ω i l
  have hmeas_lin : Measurable (fun u : Fin p → ℝ ↦ ∑ i : Fin p, U₁ i t * u i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  have hmean_sq (l : Fin n) : ∫ u, (∑ i : Fin p, U₁ i t * u i) ^ 2 ∂μ l = 1 := by
    rw [integral_map (aemeasurable_cols_of_entries hZ.aemeasurable_entry l)
      (hmeas_lin.pow_const 2).aestronglyMeasurable]
    have hexp (ω : Ω) : (∑ i : Fin p, U₁ i t * Z ω i l) ^ 2 =
        ∑ i : Fin p, ∑ k : Fin p, (U₁ i t * U₁ k t) * (Z ω i l * Z ω k l) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hexp]
    have hint2 (i k : Fin p) :
        Integrable (fun ω ↦ (U₁ i t * U₁ k t) * (Z ω i l * Z ω k l)) P :=
      Integrable.of_bound
        (aemeasurable_const.mul
          ((hZ.aemeasurable_entry i l).mul (hZ.aemeasurable_entry k l))).aestronglyMeasurable
        (|U₁ i t * U₁ k t| * B_ent ^ 2) (ae_of_all _ fun ω ↦ by
          simp only [Real.norm_eq_abs, abs_mul, sq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hZ_bdd ω i l) (hZ_bdd ω k l) (abs_nonneg _) (by linarith))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hint2 i k]
    have hdiag (i : Fin p) :
        ∫ ω, ∑ k : Fin p, (U₁ i t * U₁ k t) * (Z ω i l * Z ω k l) ∂P =
          (U₁ i t) ^ 2 := by
      rw [integral_finsetSum _ fun k _ ↦ hint2 i k, Finset.sum_eq_single i]
      · rw [integral_const_mul]
        simp_rw [← sq]
        rw [hZ.integral_sq_entry i l, mul_one]
      · intro k _ hki
        rw [integral_const_mul]
        have hind : IndepFun (fun ω ↦ Z ω i l) (fun ω ↦ Z ω k l) P :=
          hZ.iIndepFun.indepFun (show (i, l) ≠ (k, l) from fun h ↦ hki (Prod.mk.inj h).1.symm)
        rw [hind.integral_fun_mul_eq_mul_integral
            (hZ.aemeasurable_entry i l).aestronglyMeasurable
            (hZ.aemeasurable_entry k l).aestronglyMeasurable,
          hZ.integral_entry i l, zero_mul, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hdiag]; exact hu_norm
  have hint_pow (l : Fin n) (k : ℕ) :
      Integrable (fun u : Fin p → ℝ ↦ (∑ i : Fin p, U₁ i t * u i) ^ k) (μ l) :=
    Integrable.of_bound (hmeas_lin.pow_const k).aestronglyMeasurable
      (((∑ i : Fin p, |U₁ i t|) * B_ent) ^ k) ((hae_u l).mono fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
        have h := hcl_lin_bd u; rw [hu] at h; exact h)
  have hg_mean (l : Fin n) : ∫ u, g l u ∂μ l = 0 := by
    have hcongr : ∫ u, g l u ∂μ l =
        ∫ u, ((n : ℝ)⁻¹) * ((∑ i : Fin p, U₁ i t * u i) ^ 2 - 1) ∂μ l :=
      integral_congr_ae ((hae_u l).mono fun u hu ↦ by dsimp only [g]; rw [hu])
    rw [hcongr, integral_const_mul, integral_sub (hint_pow l 2) (integrable_const _),
      hmean_sq l, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hmom (l : Fin n) :=
    integral_norm_dotProduct_col_pow_four_eight_le hZ hZ_bdd hB1 hM4 l (fun i ↦ (U₁ i t : ℂ))
  have hnorm_real (u : Fin p → ℝ) :
      ‖∑ i : Fin p, (U₁ i t : ℂ) * (u i : ℂ)‖ = |∑ i : Fin p, U₁ i t * u i| := by
    have h1 : ∑ i : Fin p, (U₁ i t : ℂ) * (u i : ℂ) =
        ((∑ i : Fin p, U₁ i t * u i : ℝ) : ℂ) := by
      simp [Complex.ofReal_sum, Complex.ofReal_mul]
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
  have hpow4_abs (x : ℝ) : |x| ^ 4 = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, (even_two_mul 2).pow_abs]
  have hpow8_abs (x : ℝ) : |x| ^ 8 = x ^ 8 := by
    rw [show (8 : ℕ) = 2 * 4 from rfl, (even_two_mul 4).pow_abs]
  have h4_col (l : Fin n) :
      ∫ u, (∑ i : Fin p, U₁ i t * u i) ^ 4 ∂μ l ≤ 64 * burkholderEvenConst 2 * M4 := by
    have h1 := (hmom l).1
    simp only [hnorm_real, hpow4_abs, hu_normC, one_pow, mul_one] at h1
    exact h1
  have h8_col (l : Fin n) :
      ∫ u, (∑ i : Fin p, U₁ i t * u i) ^ 8 ∂μ l ≤
        1024 * burkholderEvenConst 4 * B_ent ^ 4 * M4 := by
    have h1 := (hmom l).2
    simp only [hnorm_real, hpow8_abs, hu_normC, one_pow, mul_one] at h1
    exact h1
  have hg2_le (l : Fin n) :
      ∫ u, (g l u) ^ 2 ∂μ l ≤ ((n : ℝ) ^ 2)⁻¹ * (64 * burkholderEvenConst 2 * M4) := by
    have hcongr : ∫ u, (g l u) ^ 2 ∂μ l =
        ((n : ℝ) ^ 2)⁻¹ * ∫ u, ((∑ i : Fin p, U₁ i t * u i) ^ 2 - 1) ^ 2 ∂μ l := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((hae_u l).mono fun u hu ↦ ?_)
      simp only [g, hu, mul_pow, inv_pow]
    rw [hcongr]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpt (u : Fin p → ℝ) : ((∑ i : Fin p, U₁ i t * u i) ^ 2 - 1) ^ 2 =
        (∑ i : Fin p, U₁ i t * u i) ^ 4 - 2 * (∑ i : Fin p, U₁ i t * u i) ^ 2 + 1 := by ring
    simp_rw [hpt]
    have hint_sub : Integrable (fun u : Fin p → ℝ ↦
        (∑ i : Fin p, U₁ i t * u i) ^ 4 - 2 * (∑ i : Fin p, U₁ i t * u i) ^ 2) (μ l) :=
      (hint_pow l 4).sub ((hint_pow l 2).const_mul 2)
    rw [integral_add hint_sub (integrable_const _),
      integral_sub (hint_pow l 4) ((hint_pow l 2).const_mul 2), integral_const_mul, hmean_sq l,
      integral_const, probReal_univ, one_smul]
    linarith [h4_col l]
  have hg4_le (l : Fin n) :
      ∫ u, (g l u) ^ 4 ∂μ l ≤
        ((n : ℝ) ^ 4)⁻¹ * (16 * 1024 * burkholderEvenConst 4 * B_ent ^ 4 * M4 + 16) := by
    have hcongr : ∫ u, (g l u) ^ 4 ∂μ l =
        ((n : ℝ) ^ 4)⁻¹ * ∫ u, ((∑ i : Fin p, U₁ i t * u i) ^ 2 - 1) ^ 4 ∂μ l := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((hae_u l).mono fun u hu ↦ ?_)
      simp only [g, hu, mul_pow, inv_pow]
    rw [hcongr]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpt (u : Fin p → ℝ) :
        ((∑ i : Fin p, U₁ i t * u i) ^ 2 - 1) ^ 4 ≤
          16 * (∑ i : Fin p, U₁ i t * u i) ^ 8 + 16 := by
      set s := (∑ i : Fin p, U₁ i t * u i) ^ 2
      have hs : 0 ≤ s := sq_nonneg _
      have h1 : |s - 1| ≤ s + 1 := (abs_sub s 1).trans (by rw [abs_of_nonneg hs, abs_one])
      have h2 : (s - 1) ^ 4 ≤ (s + 1) ^ 4 := by
        rw [← hpow4_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 4
      have h3 : (s + 1) ^ 4 ≤ 16 * s ^ 4 + 16 := by
        have h4 : s + 1 ≤ 2 * max s 1 := by linarith [le_max_left s 1, le_max_right s 1]
        calc (s + 1) ^ 4 ≤ (2 * max s 1) ^ 4 := pow_le_pow_left₀ (by linarith) h4 4
          _ = 16 * (max s 1) ^ 4 := by rw [mul_pow]; norm_num
          _ ≤ 16 * (s ^ 4 + 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              rcases le_total s 1 with h | h
              · rw [max_eq_right h]; nlinarith [pow_nonneg hs 4]
              · rw [max_eq_left h]; linarith
          _ = 16 * s ^ 4 + 16 := by ring
      calc (s - 1) ^ 4 ≤ 16 * s ^ 4 + 16 := h2.trans h3
        _ = 16 * (∑ i : Fin p, U₁ i t * u i) ^ 8 + 16 := by simp [s]; ring
    have hintL : Integrable
        (fun u : Fin p → ℝ ↦ ((∑ i : Fin p, U₁ i t * u i) ^ 2 - 1) ^ 4) (μ l) :=
      Integrable.of_bound
        ((((hmeas_lin.pow_const 2).sub measurable_const).pow_const 4)).aestronglyMeasurable
        ((((∑ i : Fin p, |U₁ i t|) * B_ent) ^ 2 + 1) ^ 4) ((hae_u l).mono fun u hu ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ?_ (by simp))) 4
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have h := hcl_lin_bd u; rw [hu] at h
          exact pow_le_pow_left₀ (abs_nonneg _) h 2)
    calc ∫ u, ((∑ i : Fin p, U₁ i t * u i) ^ 2 - 1) ^ 4 ∂μ l
        ≤ ∫ u, (16 * (∑ i : Fin p, U₁ i t * u i) ^ 8 + 16) ∂μ l :=
          integral_mono hintL (((hint_pow l 8).const_mul 16).add (integrable_const 16)) hpt
      _ = 16 * ∫ u, (∑ i : Fin p, U₁ i t * u i) ^ 8 ∂μ l + 16 := by
          rw [integral_add ((hint_pow l 8).const_mul 16) (integrable_const 16), integral_const_mul,
            integral_const, probReal_univ, one_smul]
      _ ≤ 16 * (1024 * burkholderEvenConst 4 * B_ent ^ 4 * M4) + 16 := by linarith [h8_col l]
      _ = 16 * 1024 * burkholderEvenConst 4 * B_ent ^ 4 * M4 + 16 := by ring
  have hros := integral_sum_pow_two_mul_le_pi μ hg_meas hg_bdd hg_mean (m := 2) (by omega)
  have hros_bd :
      ∫ Y, (∑ l : Fin n, g l (Y l)) ^ 4 ∂Measure.pi μ ≤
        burkholderEvenConst 2 *
          ((64 * burkholderEvenConst 2 * M4) ^ 2 +
            16 * 1024 * burkholderEvenConst 4 * (B_ent ^ 4 / (n : ℝ) ^ 3) * M4 + 16) := by
    refine hros.trans (mul_le_mul_of_nonneg_left ?_ (burkholderEvenConst_pos 2).le)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Fin.pos_iff_nonempty.mpr ‹_›)
    have hsum2 : (∑ l : Fin n, ∫ u, (g l u) ^ 2 ∂μ l) ^ 2 ≤
        (64 * burkholderEvenConst 2 * M4) ^ 2 := by
      have h1 : ∑ l : Fin n, ∫ u, (g l u) ^ 2 ∂μ l ≤ 64 * burkholderEvenConst 2 * M4 := by
        calc ∑ l : Fin n, ∫ u, (g l u) ^ 2 ∂μ l
            ≤ ∑ _ : Fin n, ((n : ℝ) ^ 2)⁻¹ * (64 * burkholderEvenConst 2 * M4) :=
              Finset.sum_le_sum fun l _ ↦ hg2_le l
          _ = ((n : ℝ)⁻¹) * (64 * burkholderEvenConst 2 * M4) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hn_pos.ne']
          _ ≤ 1 * (64 * burkholderEvenConst 2 * M4) :=
              mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hn1)
                (mul_nonneg (mul_nonneg (by positivity)
                  (burkholderEvenConst_pos 2).le) (by linarith))
          _ = 64 * burkholderEvenConst 2 * M4 := one_mul _
      exact pow_le_pow_left₀
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) h1 2
    have hsum4 : ∑ l : Fin n, ∫ u, (g l u) ^ 4 ∂μ l ≤
        16 * 1024 * burkholderEvenConst 4 * (B_ent ^ 4 / (n : ℝ) ^ 3) * M4 + 16 := by
      calc ∑ l : Fin n, ∫ u, (g l u) ^ 4 ∂μ l
          ≤ ∑ _ : Fin n, ((n : ℝ) ^ 4)⁻¹ *
              (16 * 1024 * burkholderEvenConst 4 * B_ent ^ 4 * M4 + 16) :=
            Finset.sum_le_sum fun l _ ↦ hg4_le l
        _ = 16 * 1024 * burkholderEvenConst 4 * (B_ent ^ 4 / (n : ℝ) ^ 3) * M4 +
              16 * ((n : ℝ) ^ 3)⁻¹ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
        _ ≤ 16 * 1024 * burkholderEvenConst 4 * (B_ent ^ 4 / (n : ℝ) ^ 3) * M4 + 16 := by
            have h3 : ((n : ℝ) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hn1)
            linarith
    linarith
  have hW_eq (ω : Ω) : ∑ l : Fin n, (W ω l t) ^ 2 = 1 + ∑ l : Fin n, g l (cols ω l) := by
    have hcl (l : Fin n) : clampVec B_ent (cols ω l) = cols ω l :=
      clampVec_eq_self fun i ↦ hZ_bdd ω i l
    have hterm (l : Fin n) : (W ω l t) ^ 2 = (n : ℝ)⁻¹ + g l (cols ω l) := by
      dsimp only [W, g, cols]; rw [hcl l]
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, mul_pow,
        inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hcomm : ∑ i : Fin p, Z ω i l * U₁ i t = ∑ i : Fin p, U₁ i t * Z ω i l :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hcomm]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  have hpow4_pt (ω : Ω) :
      (∑ l : Fin n, (W ω l t) ^ 2) ^ 4 ≤ 8 + 8 * (∑ l : Fin n, g l (cols ω l)) ^ 4 := by
    rw [hW_eq ω]
    set s := ∑ l : Fin n, g l (cols ω l)
    nlinarith [sq_nonneg (s ^ 2 - 1), sq_nonneg (s - 1), sq_nonneg (s + 1),
      sq_nonneg (s ^ 2 + 2 * s - 1), sq_nonneg (s ^ 2 - 2 * s - 1)]
  have hmg_sum : Measurable (fun Y : Fin n → Fin p → ℝ ↦ ∑ l : Fin n, g l (Y l)) :=
    Finset.measurable_sum _ fun l _ ↦ (hg_meas l).comp (measurable_pi_apply l)
  have hint_g4 : Integrable (fun Y : Fin n → Fin p → ℝ ↦ (∑ l : Fin n, g l (Y l)) ^ 4)
      (Measure.pi μ) :=
    Integrable.of_bound (hmg_sum.pow_const 4).aestronglyMeasurable
      (((n : ℝ) * Cg) ^ 4) (ae_of_all _ fun Y ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun l _ ↦ hg_bdd l (Y l)).trans_eq (by simp))) 4)
  have hint_g4_P : Integrable (fun ω ↦ (∑ l : Fin n, g l (cols ω l)) ^ 4) P := by
    rw [← hmap] at hint_g4
    exact (integrable_map_measure hint_g4.aestronglyMeasurable hcols_meas).1 hint_g4
  have hint_W4 : Integrable (fun ω ↦ (∑ l : Fin n, (W ω l t) ^ 2) ^ 4) P := by
    have hmW : AEMeasurable (fun ω ↦ (∑ l : Fin n, (W ω l t) ^ 2) ^ 4) P :=
      (((hmg_sum.const_add 1).pow_const 4).comp_aemeasurable hcols_meas).congr
        (ae_of_all _ fun ω ↦ by simp [hW_eq ω])
    refine Integrable.of_bound hmW.aestronglyMeasurable ((1 + (n : ℝ) * Cg) ^ 4)
      (ae_of_all _ fun ω ↦ ?_)
    rw [hW_eq ω, Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_add_le _ _).trans (add_le_add (by simp)
        ((Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun l _ ↦ hg_bdd l (cols ω l)).trans_eq (by simp))))) 4
  have hpush : ∫ ω, (∑ l : Fin n, g l (cols ω l)) ^ 4 ∂P =
      ∫ Y, (∑ l : Fin n, g l (Y l)) ^ 4 ∂Measure.pi μ := by
    rw [← hmap, integral_map hcols_meas (hmg_sum.pow_const 4).aestronglyMeasurable]
  calc ∫ ω, (∑ l : Fin n, (W ω l t) ^ 2) ^ 4 ∂P
      ≤ ∫ ω, (8 + 8 * (∑ l : Fin n, g l (cols ω l)) ^ 4) ∂P :=
        integral_mono hint_W4 ((integrable_const 8).add (hint_g4_P.const_mul 8)) hpow4_pt
    _ = 8 + 8 * ∫ Y, (∑ l : Fin n, g l (Y l)) ^ 4 ∂Measure.pi μ := by
        rw [integral_add (integrable_const 8) (hint_g4_P.const_mul 8), integral_const,
          probReal_univ, one_smul, integral_const_mul, hpush]
    _ ≤ 8 + 8 * (burkholderEvenConst 2 *
          ((64 * burkholderEvenConst 2 * M4) ^ 2 +
            16 * 1024 * burkholderEvenConst 4 * (B_ent ^ 4 / (n : ℝ) ^ 3) * M4 + 16)) := by
        linarith
    _ = 8 + 8 * burkholderEvenConst 2 *
          ((64 * burkholderEvenConst 2 * M4) ^ 2 +
            16 * 1024 * burkholderEvenConst 4 * (B_ent ^ 4 / (n : ℝ) ^ 3) * M4 + 16) := by ring

end DeterministicAndRosenthal

/-! ### Section 2: `L²` concentration of `looBeta` around `-z * E[m_n(z)]` -/

section LooBetaConcentration

/-- Quantitative `L²` concentration of `looBeta (scaledSqrtMul B (Z ω)) j z` around
`-z * E[m_n(z)]` at Stage 0 (`O(n⁻¹)`). -/
theorem integral_norm_looBeta_sub_mean_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) (j : Fin n) :
    let m : Ω → ℂ := fun ω ↦ resolventTransform
      ((Matrix.companionSampleCovariance B (Z ω)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hB (Z ω)) : Measure ℝ) z
    let mbar : ℂ := ∫ ω, m ω ∂P
    let K₀ : ℝ :=
      Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) / z.im +
        (1 + 32 * burkholderEvenConst 1) / z.im
    ∫ ω, ‖looBeta (scaledSqrtMul B (Z ω)) j z - (-z * mbar)‖ ^ 2 ∂P ≤
      5 * (‖z‖ / z.im) ^ 2 *
        (((‖z‖ ^ 2 / z.im ^ 2) * ‖B‖ * K₀) ^ 2 +
          (‖z‖ / z.im) ^ 2 *
            (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ)) * (‖B‖ / z.im) ^ 2 +
              (‖B‖ / z.im) ^ 2 +
              16 * burkholderEvenConst 1 * ‖B‖ ^ 2 / z.im ^ 2 +
              ((‖z‖ / z.im ^ 2) * ‖B‖ ^ 2 * K₀) ^ 2)) / (n : ℝ) := by
  intro m mbar K₀
  have ⟨hzm_nn, _, hmbar_norm⟩ := mean_companionStieltjes_props hB hZ.aemeasurable_entry hz
  have ⟨hinv, _⟩ := isUnit_and_l2_opNorm_silversteinApproxInv_of_im_nonneg hB hz hzm_nn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Fin.pos_iff_nonempty.mpr ‹_›)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  have hz0 : z ≠ 0 := fun h ↦ hz.ne' (by simp [h])
  set Bℂ := B.map Complex.ofReal
  set Tℂ := (CFC.sqrt B).map Complex.ofReal
  set R₀ := silversteinApproxInv B z mbar
  set β₀ : ℂ := -z * mbar
  set tR₀ : ℂ := ((n : ℂ)⁻¹) * (R₀ * Bℂ).trace
  set res₀ : ℂ := 1 + z * mbar - (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) * mbar *
      ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * mbar)
        ∂(B.spectralMeasure hB.isHermitian : Measure ℝ)
  have h1_sub : 1 - β₀ * (1 + tR₀) = res₀ := by
    have hinv' :
        IsUnit (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + mbar • B.map Complex.ofReal)) := hinv
    have htr := trace_silversteinApproxInv_mul_eq hB hz.ne' hinv'
    dsimp only [β₀, tR₀, res₀, R₀, Bℂ]
    rw [htr, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
    field_simp [hn_ne, hz0]; ring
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
  let Yof : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin n) ℝ := fun Y ↦
    scaledSqrtMul B (matrixOfCols Y)
  let qj : Ω → ℂ := fun ω ↦ looQuad (scaledSqrtMul B (Z ω)) j z
  let tDj : Ω → ℂ := fun ω ↦
    ((n : ℂ)⁻¹) * (gramRes (zeroCol (scaledSqrtMul B (Z ω)) j) z * Bℂ).trace
  let tD : Ω → ℂ := fun ω ↦
    ((n : ℂ)⁻¹) * (gramRes (scaledSqrtMul B (Z ω)) z * Bℂ).trace
  set EtD : ℂ := ∫ ω, tD ω ∂P
  set cZ : ℝ := ‖z‖ / z.im
  let S : Ω → ℝ := fun ω ↦
    ‖qj ω - tDj ω‖ ^ 2 + ‖tDj ω - tD ω‖ ^ 2 +
      ‖tD ω - EtD‖ ^ 2 + ‖EtD - tR₀‖ ^ 2
  have hbeta_id (ω : Ω) :
      looBeta (scaledSqrtMul B (Z ω)) j z - β₀ =
        looBeta (scaledSqrtMul B (Z ω)) j z * (res₀ - β₀ * (qj ω - tR₀)) := by
    have hne := one_add_looQuad_ne_zero (scaledSqrtMul B (Z ω)) j hz.ne'
    have hmul : looBeta (scaledSqrtMul B (Z ω)) j z * (1 + qj ω) = 1 := by
      dsimp only [qj]; rw [looBeta_def]; exact inv_mul_cancel₀ hne
    calc looBeta (scaledSqrtMul B (Z ω)) j z - β₀
        = looBeta (scaledSqrtMul B (Z ω)) j z * (1 - β₀ * (1 + qj ω)) := by
          linear_combination -β₀ * hmul.symm
      _ = looBeta (scaledSqrtMul B (Z ω)) j z * (res₀ - β₀ * (qj ω - tR₀)) := by
          rw [← h1_sub]; ring
  have hβ₀_norm : ‖β₀‖ ≤ cZ := by
    dsimp only [β₀, cZ]; rw [norm_mul, norm_neg, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hmbar_norm (norm_nonneg z)
  have hpt (ω : Ω) :
      ‖looBeta (scaledSqrtMul B (Z ω)) j z - β₀‖ ^ 2 ≤
        5 * cZ ^ 2 * (‖res₀‖ ^ 2 + cZ ^ 2 * S ω) := by
    rw [hbeta_id ω, norm_mul, mul_pow]
    have hβj : ‖looBeta (scaledSqrtMul B (Z ω)) j z‖ ≤ cZ :=
      norm_looBeta_le (scaledSqrtMul B (Z ω)) j hz
    have hsplit : res₀ - β₀ * (qj ω - tR₀) =
        res₀ + (-β₀) * (qj ω - tDj ω) + (-β₀) * (tDj ω - tD ω) +
          (-β₀) * (tD ω - EtD) + (-β₀) * (EtD - tR₀) := by ring
    have h5 (a b c d e : ℝ) :
        (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
        sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (c - d),
        sq_nonneg (c - e), sq_nonneg (d - e)]
    have hnorm_sum :
        ‖res₀ - β₀ * (qj ω - tR₀)‖ ≤
          ‖res₀‖ + cZ * ‖qj ω - tDj ω‖ + cZ * ‖tDj ω - tD ω‖ +
            cZ * ‖tD ω - EtD‖ + cZ * ‖EtD - tR₀‖ := by
      have h5norm (a b c d e : ℂ) :
          ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
        calc ‖a + b + c + d + e‖ ≤ ‖a + b + c + d‖ + ‖e‖ := norm_add_le _ _
          _ ≤ ‖a + b + c‖ + ‖d‖ + ‖e‖ := by linarith [norm_add_le (a + b + c) d]
          _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by linarith [norm_add_le (a + b) c]
          _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by linarith [norm_add_le a b]
      rw [hsplit]
      refine (h5norm _ _ _ _ _).trans ?_
      simp only [norm_mul, norm_neg]; gcongr
    have hsq : ‖res₀ - β₀ * (qj ω - tR₀)‖ ^ 2 ≤
        5 * (‖res₀‖ ^ 2 + cZ ^ 2 * S ω) := by
      calc ‖res₀ - β₀ * (qj ω - tR₀)‖ ^ 2
          ≤ (‖res₀‖ + cZ * ‖qj ω - tDj ω‖ + cZ * ‖tDj ω - tD ω‖ +
              cZ * ‖tD ω - EtD‖ + cZ * ‖EtD - tR₀‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
        _ ≤ 5 * (‖res₀‖ ^ 2 + (cZ * ‖qj ω - tDj ω‖) ^ 2 +
              (cZ * ‖tDj ω - tD ω‖) ^ 2 + (cZ * ‖tD ω - EtD‖) ^ 2 +
              (cZ * ‖EtD - tR₀‖) ^ 2) := h5 _ _ _ _ _
        _ = 5 * (‖res₀‖ ^ 2 + cZ ^ 2 * S ω) := by dsimp only [S]; simp only [mul_pow]; ring
    calc ‖looBeta (scaledSqrtMul B (Z ω)) j z‖ ^ 2 * ‖res₀ - β₀ * (qj ω - tR₀)‖ ^ 2
        ≤ cZ ^ 2 * (5 * (‖res₀‖ ^ 2 + cZ ^ 2 * S ω)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hβj 2) hsq (sq_nonneg _) (by positivity)
      _ = 5 * cZ ^ 2 * (‖res₀‖ ^ 2 + cZ ^ 2 * S ω) := by ring
  have hK₀_rel :
      Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
          (Real.sqrt (n : ℝ) * z.im) +
        (1 + 32 * burkholderEvenConst 1) / ((n : ℝ) * z.im) ≤ K₀ / Real.sqrt (n : ℝ) := by
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have : Real.sqrt (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
        rw [Real.sq_sqrt hn_pos.le]; nlinarith
      exact le_of_sq_le_sq this hn_pos.le
    have hinv_le : ((n : ℝ) * z.im)⁻¹ ≤ (Real.sqrt (n : ℝ) * z.im)⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hsqrt_le hz.le)
    have h2 : (1 + 32 * burkholderEvenConst 1) / ((n : ℝ) * z.im) ≤
        (1 + 32 * burkholderEvenConst 1) / (Real.sqrt (n : ℝ) * z.im) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv_le
        (add_nonneg zero_le_one (mul_nonneg (by positivity) (burkholderEvenConst_pos 1).le))
    dsimp only [K₀]
    calc Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
            (Real.sqrt (n : ℝ) * z.im) +
          (1 + 32 * burkholderEvenConst 1) / ((n : ℝ) * z.im)
        ≤ Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
            (Real.sqrt (n : ℝ) * z.im) +
          (1 + 32 * burkholderEvenConst 1) / (Real.sqrt (n : ℝ) * z.im) := add_le_add le_rfl h2
      _ = (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) / z.im +
            (1 + 32 * burkholderEvenConst 1) / z.im) / Real.sqrt (n : ℝ) := by
          field_simp [hn_pos.ne', hz.ne', (Real.sqrt_pos.mpr hn_pos).ne']
  have hres_sq :
      ‖res₀‖ ^ 2 ≤ ((‖z‖ ^ 2 / z.im ^ 2) * ‖B‖ * K₀) ^ 2 / (n : ℝ) := by
    have h1 := silverstein_stage0_residual_bound hB hZ hZ_bdd hB1 hM4 hz
    have h2 : ‖res₀‖ ≤ (‖z‖ ^ 2 / z.im ^ 2) * ‖B‖ * (K₀ / Real.sqrt (n : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_left hK₀_rel (by positivity))
    calc ‖res₀‖ ^ 2
        ≤ ((‖z‖ ^ 2 / z.im ^ 2) * ‖B‖ * (K₀ / Real.sqrt (n : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = ((‖z‖ ^ 2 / z.im ^ 2) * ‖B‖ * K₀) ^ 2 / (n : ℝ) := by
          rw [mul_pow, div_pow, Real.sq_sqrt hn_pos.le]; ring
  have hEtD_sq :
      ‖EtD - tR₀‖ ^ 2 ≤ ((‖z‖ / z.im ^ 2) * ‖B‖ ^ 2 * K₀) ^ 2 / (n : ℝ) := by
    have h1 := silverstein_stage0_B_trace_bound hB hZ hZ_bdd hB1 hM4 hz
    have hrew : EtD - tR₀ = -(((n : ℂ)⁻¹) * (R₀ * Bℂ).trace -
        ((n : ℂ)⁻¹) * ∫ ω, (gramRes (scaledSqrtMul B (Z ω)) z * Bℂ).trace ∂P) := by
      dsimp only [EtD, tD, tR₀]; rw [integral_const_mul]; ring
    rw [hrew, norm_neg]
    have h2 : ‖((n : ℂ)⁻¹) * (R₀ * Bℂ).trace -
          ((n : ℂ)⁻¹) * ∫ ω, (gramRes (scaledSqrtMul B (Z ω)) z * Bℂ).trace ∂P‖ ≤
        (‖z‖ / z.im ^ 2) * ‖B‖ ^ 2 * (K₀ / Real.sqrt (n : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_left hK₀_rel (by positivity))
    calc ‖((n : ℂ)⁻¹) * (R₀ * Bℂ).trace -
            ((n : ℂ)⁻¹) * ∫ ω, (gramRes (scaledSqrtMul B (Z ω)) z * Bℂ).trace ∂P‖ ^ 2
        ≤ ((‖z‖ / z.im ^ 2) * ‖B‖ ^ 2 * (K₀ / Real.sqrt (n : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = ((‖z‖ / z.im ^ 2) * ‖B‖ ^ 2 * K₀) ^ 2 / (n : ℝ) := by
          rw [mul_pow, div_pow, Real.sq_sqrt hn_pos.le]; ring
  have hvar_tD : ∫ ω, ‖tD ω - EtD‖ ^ 2 ∂P ≤
      16 * burkholderEvenConst 1 * ‖B‖ ^ 2 / z.im ^ 2 / (n : ℝ) := by
    have h1 := variance_trace_gramRes_mul_le B Bℂ hZ.aemeasurable_entry hZ.iIndepFun hz
    rw [l2_opNorm_map_ofReal_eq B] at h1
    simpa [tD, EtD, div_div, mul_comm (n : ℝ)] using h1
  have hloo_pt (ω : Ω) : ‖tDj ω - tD ω‖ ^ 2 ≤ (‖B‖ / z.im) ^ 2 / (n : ℝ) := by
    have h1 : ‖tDj ω - tD ω‖ ≤ ‖B‖ / ((n : ℝ) * z.im) := by
      dsimp only [tDj, tD]
      rw [← mul_sub, ← Matrix.trace_sub, ← Matrix.sub_mul, norm_mul, norm_inv,
        Complex.norm_natCast, ← neg_sub (gramRes (scaledSqrtMul B (Z ω)) z),
        Matrix.neg_mul, Matrix.trace_neg, norm_neg]
      have htr := norm_trace_gramRes_sub_loo_mul_le (scaledSqrtMul B (Z ω)) j hz Bℂ
      rw [l2_opNorm_map_ofReal_eq B] at htr
      calc (n : ℝ)⁻¹ * ‖((gramRes (scaledSqrtMul B (Z ω)) z -
              gramRes (zeroCol (scaledSqrtMul B (Z ω)) j) z) * Bℂ).trace‖
          ≤ (n : ℝ)⁻¹ * (‖B‖ / z.im) :=
            mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr hn_pos.le)
        _ = ‖B‖ / ((n : ℝ) * z.im) := by field_simp [hn_pos.ne', hz.ne']
    calc ‖tDj ω - tD ω‖ ^ 2
        ≤ (‖B‖ / ((n : ℝ) * z.im)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (‖B‖ / z.im) ^ 2 / ((n : ℝ) ^ 2) := by ring
      _ ≤ (‖B‖ / z.im) ^ 2 / (n : ℝ) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hn_pos (by nlinarith)
  have hT_herm : Tℂ.IsHermitian :=
    Matrix.bbpHerm_map_ofReal (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).1
  have hT_sq : Tℂ * Tℂ = Bℂ := by
    have h1 := CFC.sqrt_mul_sqrt_self B hB.nonneg
    ext a b
    have := congrFun (congrFun h1 a) b
    simpa [Tℂ, Bℂ, Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum,
      Complex.ofReal_mul] using congrArg Complex.ofReal this
  have hT_norm : ‖Tℂ‖ = Real.sqrt ‖B‖ := by
    rw [l2_opNorm_map_ofReal_eq, l2_opNorm_cfc_sqrt_eq hB]
  let Aj : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℂ := fun Y ↦
    Tℂ * gramRes (zeroCol (Yof Y) j) z * Tℂ
  let q_col : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦
    ((n : ℂ)⁻¹) * (star (fun i ↦ (clampCols B_ent Y j i : ℂ)) ⬝ᵥ
      (Aj (clampCols B_ent Y) *ᵥ fun i ↦ (clampCols B_ent Y j i : ℂ)) -
      (Aj (clampCols B_ent Y)).trace)
  have hq_eq (ω : Ω) : qj ω - tDj ω = q_col (cols ω) := by
    have hcl : clampCols B_ent (cols ω) = cols ω :=
      clampCols_eq_self fun l i ↦ hZ_bdd ω i l
    dsimp only [q_col, qj, tDj, Aj, Yof]
    rw [hcl, matrixOfCols_cols]
    have hcol := colVecC_scaledSqrtMul_eq B (Z ω) j
    have hq1 : looQuad (scaledSqrtMul B (Z ω)) j z = ((n : ℂ)⁻¹) *
        (star (fun i ↦ (cols ω j i : ℂ)) ⬝ᵥ
          ((Tℂ * gramRes (zeroCol (scaledSqrtMul B (Z ω)) j) z * Tℂ) *ᵥ
            fun i ↦ (cols ω j i : ℂ))) := by
      rw [looQuad_def, hcol]
      simp only [cols, star_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
        Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hsqrt_inv :
          ((Real.sqrt (n : ℝ) : ℂ)⁻¹) * ((Real.sqrt (n : ℝ) : ℂ)⁻¹) =
            (n : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n),
          Complex.ofReal_natCast]
      have hT_dot : star (Tℂ *ᵥ fun i ↦ (Z ω i j : ℂ)) ⬝ᵥ
          (gramRes (zeroCol (scaledSqrtMul B (Z ω)) j) z *ᵥ
            (Tℂ *ᵥ fun i ↦ (Z ω i j : ℂ))) =
          star (fun i ↦ (Z ω i j : ℂ)) ⬝ᵥ
            ((Tℂ * gramRes (zeroCol (scaledSqrtMul B (Z ω)) j) z * Tℂ) *ᵥ
              fun i ↦ (Z ω i j : ℂ)) := by
        rw [Matrix.star_mulVec, hT_herm.eq, ← Matrix.dotProduct_mulVec]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [← mul_assoc, hsqrt_inv, hT_dot]
    have ht1 : (gramRes (zeroCol (scaledSqrtMul B (Z ω)) j) z * Bℂ).trace =
        (Tℂ * gramRes (zeroCol (scaledSqrtMul B (Z ω)) j) z * Tℂ).trace := by
      rw [← hT_sq, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hq1, ht1, ← mul_sub]
  have hAj_meas : Measurable Aj := by
    have hmD := measurable_gramRes_zeroCol_matrixOfCols B j z
    refine Measurable.of_eval_matrix _ fun a b ↦ ?_
    dsimp only [Aj, Yof]
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun c _ ↦ (Finset.measurable_sum _ fun d _ ↦
      measurable_const.mul (Matrix.measurable_apply.comp hmD)).mul measurable_const
  have hqcol_meas : Measurable q_col := by
    have hAj_cl : Measurable (fun Y ↦ Aj (clampCols B_ent Y)) :=
      hAj_meas.comp (measurable_clampCols B_ent)
    have hqf : Measurable (fun Y : Fin n → Fin p → ℝ ↦
        star (fun i ↦ (clampCols B_ent Y j i : ℂ)) ⬝ᵥ
          (Aj (clampCols B_ent Y) *ᵥ fun i ↦ (clampCols B_ent Y j i : ℂ))) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
      exact Finset.measurable_sum _ fun a _ ↦
        (Complex.measurable_ofReal.comp ((measurable_pi_apply a).comp
          ((measurable_pi_apply j).comp (measurable_clampCols B_ent)))).mul
          (Finset.measurable_sum _ fun b _ ↦
            (Matrix.measurable_apply.comp hAj_cl).mul
              (Complex.measurable_ofReal.comp ((measurable_pi_apply b).comp
                ((measurable_pi_apply j).comp (measurable_clampCols B_ent)))))
    have htr : Measurable (fun Y ↦ (Aj (clampCols B_ent Y)).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply]
      exact Finset.measurable_sum _ fun a _ ↦ Matrix.measurable_apply.comp hAj_cl
    exact measurable_const.mul (hqf.sub htr)
  have hAj_norm (Y : Fin n → Fin p → ℝ) : ‖Aj Y‖ ≤ ‖B‖ / z.im := by
    have hD := l2_opNorm_gramRes_le (zeroCol (Yof Y) j) hz.ne'
    rw [abs_of_pos hz] at hD
    calc ‖Tℂ * gramRes (zeroCol (Yof Y) j) z * Tℂ‖
        ≤ ‖Tℂ * gramRes (zeroCol (Yof Y) j) z‖ * ‖Tℂ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Tℂ‖ * ‖gramRes (zeroCol (Yof Y) j) z‖) * ‖Tℂ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (‖Tℂ‖ * z.im⁻¹) * ‖Tℂ‖ := by gcongr
      _ = ‖B‖ / z.im := by
          rw [mul_comm _ z.im⁻¹, mul_assoc, ← sq, hT_norm, Real.sq_sqrt (norm_nonneg B)]; ring
  have hAj_frob (Y : Fin n → Fin p → ℝ) :
      Matrix.frobeniusSqC (Aj Y) ≤ (p : ℝ) * (‖B‖ / z.im) ^ 2 := by
    have hD_frob :
        Matrix.frobeniusSqC (gramRes (zeroCol (Yof Y) j) z) ≤ (p : ℝ) / z.im ^ 2 := by
      rw [frobeniusSqC_gramRes_eq _ hz.ne']
      have him_tr : (gramRes (zeroCol (Yof Y) j) z).trace.im ≤ (p : ℝ) / z.im :=
        ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
          (by simpa [Matrix.mul_one, norm_one, div_eq_mul_inv] using
            norm_trace_gramRes_mul_le (zeroCol (Yof Y) j) hz 1)
      calc (gramRes (zeroCol (Yof Y) j) z).trace.im / z.im
          ≤ ((p : ℝ) / z.im) / z.im := div_le_div_of_nonneg_right him_tr hz.le
        _ = (p : ℝ) / z.im ^ 2 := by ring
    calc Matrix.frobeniusSqC (Tℂ * gramRes (zeroCol (Yof Y) j) z * Tℂ)
        ≤ ‖Tℂ‖ ^ 2 * Matrix.frobeniusSqC (Tℂ * gramRes (zeroCol (Yof Y) j) z) :=
          frobeniusSqC_mul_le_right _ Tℂ
      _ ≤ ‖Tℂ‖ ^ 2 *
            (‖Tℂ‖ ^ 2 * Matrix.frobeniusSqC (gramRes (zeroCol (Yof Y) j) z)) :=
          mul_le_mul_of_nonneg_left (frobeniusSqC_mul_le_left Tℂ _) (sq_nonneg _)
      _ ≤ ‖Tℂ‖ ^ 2 * (‖Tℂ‖ ^ 2 * ((p : ℝ) / z.im ^ 2)) := by gcongr
      _ = (p : ℝ) * (‖B‖ / z.im) ^ 2 := by
          rw [hT_norm, Real.sq_sqrt (norm_nonneg B)]; ring
  set Cq : ℝ :=
    (n : ℝ)⁻¹ * ((p : ℝ) * B_ent ^ 2 * (‖B‖ / z.im) + (p : ℝ) * (‖B‖ / z.im))
  have hqcol_bdd (Y : Fin n → Fin p → ℝ) : ‖q_col Y‖ ≤ Cq := by
    dsimp only [q_col, Cq]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
      (inv_nonneg.mpr hn_pos.le)
    · set u : Fin p → ℂ := fun i ↦ (clampCols B_ent Y j i : ℂ)
      have hu : ∑ i : Fin p, ‖u i‖ ^ 2 ≤ (p : ℝ) * B_ent ^ 2 :=
        (Finset.sum_le_sum fun i _ ↦ by
          simp only [u, clampCols_apply, Complex.norm_real, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_clampVec_le (by linarith) _ i) 2).trans_eq (by simp)
      exact (norm_quadForm_le_l2_opNorm_mul_sum_sq _ u).trans
        ((mul_le_mul (hAj_norm _) hu (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by positivity)).trans_eq (by ring))
    · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
      have h1 := Matrix.norm_normalized_trace_le_l2_opNorm (Aj (clampCols B_ent Y))
      rw [Fintype.card_fin, norm_mul, norm_inv, Complex.norm_natCast] at h1
      exact ((inv_mul_le_iff₀ hp_pos).mp h1).trans
        (mul_le_mul_of_nonneg_left (hAj_norm _) hp_pos.le)
  have hqj_sq :
      ∫ ω, ‖qj ω - tDj ω‖ ^ 2 ∂P ≤
        4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ)) *
          (‖B‖ / z.im) ^ 2 / (n : ℝ) := by
    have hpush :
        ∫ ω, ‖qj ω - tDj ω‖ ^ 2 ∂P = ∫ Y, ‖q_col Y‖ ^ 2 ∂Measure.pi μ := by
      simp_rw [hq_eq]
      rw [← hmap, integral_map hcols_meas (hqcol_meas.norm.pow_const 2).aestronglyMeasurable]
    rw [hpush, ← integral_coordExpect μ j (hqcol_meas.norm.pow_const 2) (Cf := Cq ^ 2)
      (fun Y ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hqcol_bdd Y) 2)]
    have hce (Y : Fin n → Fin p → ℝ) :
        coordExpect μ j (fun W ↦ ‖q_col W‖ ^ 2) Y ≤
          4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ)) *
            (‖B‖ / z.im) ^ 2 / (n : ℝ) := by
      rw [coordExpect_def]
      have hae_u : ∀ᵐ u ∂μ j, clampVec B_ent u = u := by
        change ∀ᵐ u ∂P.map (fun ω i ↦ Z ω i j), clampVec B_ent u = id u
        rw [ae_map_iff (aemeasurable_cols_of_entries hZ.aemeasurable_entry j)
          (measurableSet_eq_fun (measurable_clampVec B_ent) measurable_id)]
        exact ae_of_all _ fun ω ↦ clampVec_eq_self fun i ↦ hZ_bdd ω i j
      have hAj_upd (u : Fin p → ℝ) :
          Aj (clampCols B_ent (Function.update Y j u)) = Aj (clampCols B_ent Y) := by
        dsimp only [Aj, Yof]
        have hzero :
            zeroCol (scaledSqrtMul B
                (matrixOfCols (clampCols B_ent (Function.update Y j u)))) j =
              zeroCol (scaledSqrtMul B (matrixOfCols (clampCols B_ent Y))) j := by
          rw [zeroCol_scaledSqrtMul_eq, zeroCol_scaledSqrtMul_eq]
          congr 1; ext a l
          by_cases hlj : l = j
          · subst hlj; simp
          · simp [matrixOfCols_apply, clampCols_apply, Function.update_of_ne hlj]
        rw [hzero]
      have hcongr : ∫ u, ‖q_col (Function.update Y j u)‖ ^ 2 ∂μ j =
          ((n : ℝ)⁻¹) ^ 2 * ∫ u, ‖star (fun i ↦ (u i : ℂ)) ⬝ᵥ
            (Aj (clampCols B_ent Y) *ᵥ fun i ↦ (u i : ℂ)) -
            (Aj (clampCols B_ent Y)).trace‖ ^ 2 ∂μ j := by
        rw [← integral_const_mul]
        refine integral_congr_ae (hae_u.mono fun u hu ↦ ?_)
        dsimp only [q_col]
        rw [hAj_upd u, clampCols_apply, Function.update_self, hu, norm_mul, norm_inv,
          Complex.norm_natCast, mul_pow]
      rw [hcongr]
      have hq0 := integral_norm_quadForm_col_sub_trace_pow_two_pow_le hZ hZ_bdd hB1 hM4 j 0
        (Aj (clampCols B_ent Y))
      simp only [zero_add, pow_one, pow_zero, Nat.reduceMul, Nat.reduceSub, one_mul] at hq0
      calc ((n : ℝ)⁻¹) ^ 2 * ∫ u, ‖star (fun i ↦ (u i : ℂ)) ⬝ᵥ
              (Aj (clampCols B_ent Y) *ᵥ fun i ↦ (u i : ℂ)) -
              (Aj (clampCols B_ent Y)).trace‖ ^ 2 ∂μ j
          ≤ ((n : ℝ)⁻¹) ^ 2 * (4 * quadMomentConst 0 * M4 *
              Matrix.frobeniusSqC (Aj (clampCols B_ent Y))) := by
            refine mul_le_mul_of_nonneg_left (hq0.trans_eq (by ring)) (sq_nonneg _)
        _ ≤ ((n : ℝ)⁻¹) ^ 2 * (4 * quadMomentConst 0 * M4 *
              ((p : ℝ) * (‖B‖ / z.im) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hAj_frob _)
                (mul_nonneg (mul_nonneg (by positivity)
                  (quadMomentConst_pos 0).le) (by linarith)))
              (sq_nonneg _)
        _ = 4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ)) *
              (‖B‖ / z.im) ^ 2 / (n : ℝ) := by
            field_simp [hn_pos.ne']
    have hint_ce : Integrable (coordExpect μ j (fun W ↦ ‖q_col W‖ ^ 2)) (Measure.pi μ) :=
      Integrable.of_bound
        (measurable_coordExpect μ j (hqcol_meas.norm.pow_const 2)).aestronglyMeasurable (Cq ^ 2)
        (ae_of_all _ fun Y ↦ by
          rw [Real.norm_of_nonneg (by
            rw [coordExpect_def]; exact integral_nonneg fun _ ↦ sq_nonneg _), coordExpect_def]
          have hm_u : Measurable (fun u ↦ ‖q_col (Function.update Y j u)‖ ^ 2) :=
            (hqcol_meas.norm.pow_const 2).comp ((measurePreserving_update μ j).measurable.comp
              (measurable_const.prodMk measurable_id))
          exact (integral_mono
            (Integrable.of_bound hm_u.aestronglyMeasurable (Cq ^ 2) (ae_of_all _ fun _ ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (norm_nonneg _) (hqcol_bdd _) 2))
            (integrable_const _) fun _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (hqcol_bdd _) 2).trans_eq (by simp))
    exact (integral_mono hint_ce (integrable_const _) hce).trans_eq (by simp)
  have hint_L :
      Integrable (fun ω ↦ ‖looBeta (scaledSqrtMul B (Z ω)) j z - β₀‖ ^ 2) P := by
    have hmL : Measurable (fun Y : Fin n → Fin p → ℝ ↦
        ‖looBeta (scaledSqrtMul B (matrixOfCols Y)) j z - β₀‖ ^ 2) :=
      ((measurable_looBeta_matrixOfCols hB j hz.ne').sub
        (measurable_const (a := β₀))).norm.pow_const 2
    exact Integrable.of_bound
      ((hmL.comp_aemeasurable hcols_meas).congr
        (ae_of_all _ fun ω ↦ by simp [cols])).aestronglyMeasurable
      ((2 * cZ) ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hβj : ‖looBeta (scaledSqrtMul B (Z ω)) j z‖ ≤ cZ :=
          norm_looBeta_le (scaledSqrtMul B (Z ω)) j hz
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2)
  have hint_q : Integrable (fun ω ↦ ‖qj ω - tDj ω‖ ^ 2) P :=
    Integrable.of_bound
      ((hqcol_meas.norm.pow_const 2).comp_aemeasurable hcols_meas |>.congr
        (ae_of_all _ fun ω ↦ by simp [hq_eq ω])).aestronglyMeasurable
      (Cq ^ 2) (ae_of_all _ fun ω ↦ by
        rw [hq_eq ω, Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hqcol_bdd _) 2)
  have hint_tD_m : AEMeasurable tD P :=
    ((measurable_const (a := ((n : ℂ)⁻¹))).mul
      (measurable_trace_gramRes_mul B Bℂ z)).comp_aemeasurable hcols_meas |>.congr
      (ae_of_all _ fun ω ↦ by simp [tD, cols])
  have hint_tDj_m : AEMeasurable tDj P := by
    have hm : Measurable (fun Y : Fin n → Fin p → ℝ ↦
        ((n : ℂ)⁻¹) *
          (gramRes (zeroCol (scaledSqrtMul B (matrixOfCols Y)) j) z * Bℂ).trace) := by
      have hmD := measurable_gramRes_zeroCol_matrixOfCols B j z
      refine measurable_const.mul ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
        (Matrix.measurable_apply.comp hmD).mul measurable_const
    exact (hm.comp_aemeasurable hcols_meas).congr (ae_of_all _ fun ω ↦ by simp [tDj, cols])
  have hint_loo : Integrable (fun ω ↦ ‖tDj ω - tD ω‖ ^ 2) P :=
    Integrable.of_bound ((hint_tDj_m.sub hint_tD_m).norm.pow_const 2).aestronglyMeasurable
      ((‖B‖ / z.im) ^ 2 / (n : ℝ)) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hloo_pt ω)
  have hint_var : Integrable (fun ω ↦ ‖tD ω - EtD‖ ^ 2) P :=
    Integrable.of_bound ((hint_tD_m.sub aemeasurable_const).norm.pow_const 2).aestronglyMeasurable
      ((((p : ℝ) / (n : ℝ)) * (‖B‖ / z.im) + ‖EtD‖) ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htD_bd : ‖tD ω‖ ≤ ((p : ℝ) / (n : ℝ)) * (‖B‖ / z.im) := by
          dsimp only [tD]; rw [norm_mul, norm_inv, Complex.norm_natCast]
          have h1 := norm_trace_gramRes_mul_le (scaledSqrtMul B (Z ω)) hz Bℂ
          rw [l2_opNorm_map_ofReal_eq B] at h1
          exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn_pos.le)).trans_eq (by ring)
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2)
  have hloo_int : ∫ ω, ‖tDj ω - tD ω‖ ^ 2 ∂P ≤ (‖B‖ / z.im) ^ 2 / (n : ℝ) :=
    (integral_mono hint_loo (integrable_const _) hloo_pt).trans_eq (by simp)
  have hint_S1 : Integrable (fun ω ↦ ‖qj ω - tDj ω‖ ^ 2 + ‖tDj ω - tD ω‖ ^ 2) P :=
    hint_q.add hint_loo
  have hint_S2 : Integrable
      (fun ω ↦ ‖qj ω - tDj ω‖ ^ 2 + ‖tDj ω - tD ω‖ ^ 2 + ‖tD ω - EtD‖ ^ 2) P :=
    hint_S1.add hint_var
  have hint_S : Integrable S P := hint_S2.add (integrable_const _)
  have hint_R : Integrable (fun ω ↦ 5 * cZ ^ 2 * (‖res₀‖ ^ 2 + cZ ^ 2 * S ω)) P :=
    ((integrable_const _).add (hint_S.const_mul _)).const_mul _
  have hS_int : ∫ ω, S ω ∂P =
      (∫ ω, ‖qj ω - tDj ω‖ ^ 2 ∂P) + (∫ ω, ‖tDj ω - tD ω‖ ^ 2 ∂P) +
        (∫ ω, ‖tD ω - EtD‖ ^ 2 ∂P) + ‖EtD - tR₀‖ ^ 2 := by
    dsimp only [S]
    rw [integral_add hint_S2 (integrable_const _), integral_add hint_S1 hint_var,
      integral_add hint_q hint_loo, integral_const, probReal_univ, one_smul]
  calc ∫ ω, ‖looBeta (scaledSqrtMul B (Z ω)) j z - β₀‖ ^ 2 ∂P
      ≤ ∫ ω, 5 * cZ ^ 2 * (‖res₀‖ ^ 2 + cZ ^ 2 * S ω) ∂P :=
        integral_mono hint_L hint_R hpt
    _ = 5 * cZ ^ 2 * (‖res₀‖ ^ 2 + cZ ^ 2 * ∫ ω, S ω ∂P) := by
        rw [integral_const_mul, integral_add (integrable_const _) (hint_S.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul]
    _ = 5 * cZ ^ 2 * (‖res₀‖ ^ 2 + cZ ^ 2 *
          ((∫ ω, ‖qj ω - tDj ω‖ ^ 2 ∂P) + (∫ ω, ‖tDj ω - tD ω‖ ^ 2 ∂P) +
            (∫ ω, ‖tD ω - EtD‖ ^ 2 ∂P) + ‖EtD - tR₀‖ ^ 2)) := by rw [hS_int]
    _ ≤ 5 * cZ ^ 2 *
          (((‖z‖ ^ 2 / z.im ^ 2) * ‖B‖ * K₀) ^ 2 / (n : ℝ) +
            cZ ^ 2 *
              (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ)) *
                  (‖B‖ / z.im) ^ 2 / (n : ℝ) +
                (‖B‖ / z.im) ^ 2 / (n : ℝ) +
                16 * burkholderEvenConst 1 * ‖B‖ ^ 2 / z.im ^ 2 / (n : ℝ) +
                ((‖z‖ / z.im ^ 2) * ‖B‖ ^ 2 * K₀) ^ 2 / (n : ℝ))) := by gcongr
    _ = 5 * (‖z‖ / z.im) ^ 2 *
          (((‖z‖ ^ 2 / z.im ^ 2) * ‖B‖ * K₀) ^ 2 +
            (‖z‖ / z.im) ^ 2 *
              (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ)) * (‖B‖ / z.im) ^ 2 +
                (‖B‖ / z.im) ^ 2 +
                16 * burkholderEvenConst 1 * ‖B‖ ^ 2 / z.im ^ 2 +
                ((‖z‖ / z.im ^ 2) * ‖B‖ ^ 2 * K₀) ^ 2)) / (n : ℝ) := by
        dsimp only [cZ]; ring

end LooBetaConcentration

end ProbabilityTheory
