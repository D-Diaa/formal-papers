module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceDomainClosure

/-!
# Phase 1: Weak Entrywise Local Marchenko--Pastur Law on Vertical Lattices

Under standard Lean axioms, vertical continuity descent establishing the weak entrywise local
Marchenko--Pastur law
`‖G_{ij}(w_k) - δ_{ij} m(w_k)‖ ≤ n ^ (-τ / 8)` simultaneously over the entire vertical lattice
`w_k = mpVerticalGrid w.re w.im γMax τ n k` (`k ≤ mpVerticalSteps γMax τ n`) with failure
probability `≤ n ^ (-D)` for arbitrary `D > 0` on product-entry spaces
`Measure.pi (entryRowMeasure ν)`, using only Fubini-conditioned large deviations and deterministic
two-branch quadratic stability (no fluctuation averaging required).
-/

public section
noncomputable section

open Complex Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### Phase 1: Deterministic step and probabilistic union bounds -/

section WeakLocalLaw

private lemma vertical_step_weighted_trace_jump {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {γ W C_m : ℝ} (hW : 1 ≤ W)
    {w₁ w₂ : ℂ} (hη1 : (n : ℝ)⁻¹ ≤ w₁.im) (hη2 : (n : ℝ)⁻¹ ≤ w₂.im)
    (hw₁_hi : ‖w₁‖ ≤ W) (hw₂_hi : ‖w₂‖ ≤ W) (hdw : ‖w₁ - w₂‖ ≤ ((n : ℝ) ^ 4)⁻¹)
    (X : Fin p → Fin n → ℂ)
    (hprev : ∀ i : Fin p,
      ‖linearizedResolvent (Matrix.of X) w₁ (Sum.inl i) (Sum.inl i) -
        mpStieltjesScaled 1 γ w₁‖ ≤ 2 * C_m) :
    ‖w₂ * (((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w₂).trace -
        mpStieltjesScaled 1 γ w₂)‖ ≤
      ‖w₁ * (((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w₁).trace -
        mpStieltjesScaled 1 γ w₁)‖ + (W * (W ^ 2 + 1) + 2 * C_m) * ((n : ℝ) ^ 2)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hw₁_im : 0 < w₁.im := lt_of_lt_of_le (inv_pos.mpr hn_pos) hη1
  have hw₂_im : 0 < w₂.im := lt_of_lt_of_le (inv_pos.mpr hn_pos) hη2
  have hW_pos : 0 < W := by linarith
  set Δ₂ := ((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w₂).trace - mpStieltjesScaled 1 γ w₂
  set Δ₁ := ((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w₁).trace - mpStieltjesScaled 1 γ w₁
  have hΔ_lip : ‖Δ₂ - Δ₁‖ ≤ (W ^ 2 + 1) * ((n : ℝ) ^ 2)⁻¹ := by
    have hrew : Δ₂ - Δ₁ = ((p : ℂ)⁻¹) * ∑ i : Fin p,
        ((linearizedResolvent (Matrix.of X) w₂ (Sum.inl i) (Sum.inl i) -
          mpStieltjesScaled 1 γ w₂) -
         (linearizedResolvent (Matrix.of X) w₁ (Sum.inl i) (Sum.inl i) -
          mpStieltjesScaled 1 γ w₁)) := by
      dsimp only [Δ₂, Δ₁, Matrix.trace]
      simp_rw [Matrix.diag_apply, ← linearizedResolvent_inl_inl (Matrix.of X) hw₂_im.ne',
        ← linearizedResolvent_inl_inl (Matrix.of X) hw₁_im.ne', Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
      field_simp [Nat.cast_ne_zero.mpr (by omega : p ≠ 0)]
    rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
    calc (p : ℝ)⁻¹ * ‖∑ i : Fin p, _‖
        ≤ (p : ℝ)⁻¹ * ∑ i : Fin p, ‖_‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (p : ℝ)⁻¹ * ∑ _i : Fin p, ((W ^ 2 + 1) * ((n : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
            simpa only [↓reduceIte] using
              vertical_step_entry_diff_le hn hW hη1 hη2 hw₁_hi hw₂_hi hdw X i i)
            (by positivity)
      _ = (W ^ 2 + 1) * ((n : ℝ) ^ 2)⁻¹ := by simp [hp_pos.ne']
  have hΔ₁_le : ‖Δ₁‖ ≤ 2 * C_m := by
    have hrew : Δ₁ = ((p : ℂ)⁻¹) * ∑ i : Fin p,
        (linearizedResolvent (Matrix.of X) w₁ (Sum.inl i) (Sum.inl i) -
          mpStieltjesScaled 1 γ w₁) := by
      dsimp only [Δ₁, Matrix.trace]
      simp_rw [Matrix.diag_apply, ← linearizedResolvent_inl_inl (Matrix.of X) hw₁_im.ne',
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub]
      field_simp [Nat.cast_ne_zero.mpr (by omega : p ≠ 0)]
    rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
    calc (p : ℝ)⁻¹ * ‖∑ i : Fin p, _‖
        ≤ (p : ℝ)⁻¹ * ∑ i : Fin p, ‖_‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (p : ℝ)⁻¹ * ∑ _i : Fin p, (2 * C_m) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hprev i) (by positivity)
      _ = 2 * C_m := by simp [hp_pos.ne']
  have hid : w₂ * Δ₂ - w₁ * Δ₁ = w₂ * (Δ₂ - Δ₁) + (w₂ - w₁) * Δ₁ := by ring
  have hdiff_bd : ‖w₂ * Δ₂ - w₁ * Δ₁‖ ≤ (W * (W ^ 2 + 1) + 2 * C_m) * ((n : ℝ) ^ 2)⁻¹ := by
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_sub_rev w₂ w₁]
    have hinv42 : ((n : ℝ) ^ 4)⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hn_pos) (pow_le_pow_right₀ hn_ge1 (by norm_num))
    have h1 := mul_le_mul hw₂_hi hΔ_lip (norm_nonneg _) hW_pos.le
    have h2 := mul_le_mul (hdw.trans hinv42) hΔ₁_le (norm_nonneg _) (by positivity)
    linarith
  have htri := norm_sub_norm_le (w₂ * Δ₂) (w₁ * Δ₁)
  linarith

private lemma weak_vertical_det_step {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {γMin γMax τ : ℝ} (hγMin : 0 < γMin) (hγ_lo : γMin ≤ (p : ℝ) / n)
    (hγ_hi : (p : ℝ) / n ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {w₁ w₂ : ℂ} (hre : w₁.re = w₂.re) (hstep_nn : 0 ≤ w₁.im - w₂.im)
    (hstep_le : w₁.im - w₂.im ≤ ((n : ℝ) ^ 4)⁻¹)
    (hη_lo : (n : ℝ) ^ (-(1 : ℝ) + τ) ≤ w₂.im)
    (hw₁_lo : τ ≤ ‖w₁‖) (hw₁_hi : ‖w₁‖ ≤ mpMaxNorm γMax τ)
    (hw₂_lo : τ ≤ ‖w₂‖) (hw₂_hi : ‖w₂‖ ≤ mpMaxNorm γMax τ)
    (hN₁ : (2 / mpCoarseThresh γMin γMax τ) * (n : ℝ) ^ (-(τ / 8)) ≤ 1)
    (hN₂ : (mpMaxNorm γMax τ ^ 2 + 1) * (n : ℝ) ^ (-(2 - τ / 8)) ≤ 1)
    (hN₃ : (10 * γMax * (mpMaxNorm γMax τ * (mpMaxNorm γMax τ ^ 2 + 1) +
      2 * mpMaxStieltjes γMin τ)) * (n : ℝ) ^ (-(1 : ℝ)) ≤ 1)
    (hN₄ : (2 * mpMaxStieltjes γMin τ ^ 2 *
      (γMax * (6 * Real.sqrt ((mpMaxNorm γMax τ * (2 * mpMaxStieltjes γMin τ *
        (mpMaxNorm γMax τ + 1) + 4 * mpMaxStieltjes γMin τ ^ 2 *
        (mpMaxNorm γMax τ + 1) ^ 2)) / γMin)) + mpMaxNorm γMax τ + 1)) *
      (n : ℝ) ^ (-(τ / 16)) ≤ 1)
    (X : Fin p → Fin n → ℂ)
    (hprev1 : ∀ i j : Fin p,
      ‖linearizedResolvent (Matrix.of X) w₁ (Sum.inl i) (Sum.inl j) -
        (if i = j then mpStieltjesScaled 1 ((p : ℝ) / n) w₁ else 0)‖ ≤ (n : ℝ) ^ (-τ / 8))
    (hprev2 : 25 * ((p : ℝ) / n) *
        ((mpMaxNorm γMax τ * (2 * mpMaxStieltjes γMin τ * (mpMaxNorm γMax τ + 1) +
          4 * mpMaxStieltjes γMin τ ^ 2 * (mpMaxNorm γMax τ + 1) ^ 2)) *
          (n : ℝ) ^ (-3 * τ / 8)) ≤ ‖mpStabilityDenom 1 ((p : ℝ) / n) w₁‖ ^ 2 →
      ((p : ℝ) / n) * ‖w₁ * (((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w₁).trace -
        mpStieltjesScaled 1 ((p : ℝ) / n) w₁)‖ ≤
        (2 / 25) * ‖mpStabilityDenom 1 ((p : ℝ) / n) w₁‖)
    (hZ2 : ∀ i : Fin p, ‖centeredRowQuadForm ∅ w₂ i X‖ ≤ (n : ℝ) ^ (-3 * τ / 8))
    (hoff2 : ∀ i j : Fin p, i ≠ j →
      ‖linearizedResolvent (Matrix.of X) w₂ (Sum.inl i) (Sum.inl j)‖ ≤ (n : ℝ) ^ (-3 * τ / 8)) :
    let γ : ℝ := (p : ℝ) / n
    let C_res := mpMaxNorm γMax τ * (2 * mpMaxStieltjes γMin τ * (mpMaxNorm γMax τ + 1) +
      4 * mpMaxStieltjes γMin τ ^ 2 * (mpMaxNorm γMax τ + 1) ^ 2)
    (∀ i j : Fin p,
      ‖linearizedResolvent (Matrix.of X) w₂ (Sum.inl i) (Sum.inl j) -
        (if i = j then mpStieltjesScaled 1 γ w₂ else 0)‖ ≤ (n : ℝ) ^ (-τ / 8)) ∧
    (25 * γ * (C_res * (n : ℝ) ^ (-3 * τ / 8)) ≤ ‖mpStabilityDenom 1 γ w₂‖ ^ 2 →
      γ * ‖w₂ * (((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w₂).trace -
        mpStieltjesScaled 1 γ w₂)‖ ≤ (2 / 25) * ‖mpStabilityDenom 1 γ w₂‖) := by
  intro γ C_res
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hγ : 0 < γ := hγMin.trans_le hγ_lo
  have hγMax : 0 < γMax := hγ.trans_le hγ_hi
  set W := mpMaxNorm γMax τ
  set C_m := mpMaxStieltjes γMin τ
  set c_m := mpMinStieltjes γMax τ
  set c_coarse := mpCoarseThresh γMin γMax τ
  set e_w := C_res * (n : ℝ) ^ (-3 * τ / 8)
  have hW_ge1 : 1 ≤ W := one_le_mpMaxNorm hγMax hτ.1
  have hW_pos : 0 < W := mpMaxNorm_pos hγMax hτ.1
  have hCm_pos : 0 < C_m := mpMaxStieltjes_pos hγMin hτ.1
  have hcm_pos : 0 < c_m := mpMinStieltjes_pos hγMax hτ.1
  have hc_coarse_pos : 0 < c_coarse := mpCoarseThresh_pos hγMin hγMax hτ.1
  have hη2_inv : (n : ℝ)⁻¹ ≤ w₂.im := by
    calc (n : ℝ)⁻¹ = (n : ℝ) ^ (-(1 : ℝ)) := (Real.rpow_neg_one n).symm
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) + τ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [hτ.1])
      _ ≤ w₂.im := hη_lo
  have hη1_inv : (n : ℝ)⁻¹ ≤ w₁.im := hη2_inv.trans (by linarith)
  have hw₂_im : 0 < w₂.im := lt_of_lt_of_le (inv_pos.mpr hn_pos) hη2_inv
  have hw₁_im : 0 < w₁.im := lt_of_lt_of_le (inv_pos.mpr hn_pos) hη1_inv
  have hdw : ‖w₁ - w₂‖ ≤ ((n : ℝ) ^ 4)⁻¹ := by
    have hre0 : (w₁ - w₂).re = 0 := by simp [hre]
    have hnorm : ‖w₁ - w₂‖ = |w₁.im - w₂.im| := by
      rw [← Real.sqrt_sq_eq_abs, Complex.norm_def, Complex.normSq_apply, hre0]; simp [sq]
    rw [hnorm, abs_of_nonneg hstep_nn]; exact hstep_le
  have hlip_small : (W ^ 2 + 1) * ((n : ℝ) ^ 2)⁻¹ ≤ (n : ℝ) ^ (-τ / 8) := by
    have hrew : ((n : ℝ) ^ 2)⁻¹ = (n : ℝ) ^ (-(2 - τ / 8)) * (n : ℝ) ^ (-τ / 8) := by
      rw [← Real.rpow_add hn_pos, show -(2 - τ / 8) + -τ / 8 = -(2 : ℝ) by ring,
        Real.rpow_neg hn_pos.le, Real.rpow_two]
    rw [hrew, ← mul_assoc]; nlinarith [Real.rpow_nonneg hn_pos.le (-τ / 8)]
  have h2le : 2 * (n : ℝ) ^ (-τ / 8) ≤ c_coarse := by
    rw [← neg_div] at hN₁
    rw [div_mul_eq_mul_div, div_le_one hc_coarse_pos] at hN₁; exact hN₁
  have hcoarse2 (i : Fin p) :
      ‖linearizedResolvent (Matrix.of X) w₂ (Sum.inl i) (Sum.inl i) -
        mpStieltjesScaled 1 γ w₂‖ ≤ c_coarse := by
    have hlip := vertical_step_entry_diff_le hn hW_ge1 hη1_inv hη2_inv hw₁_hi hw₂_hi hdw X i i
      (γ := γ)
    simp only [↓reduceIte] at hlip
    have hprev_i := hprev1 i i; simp only [↓reduceIte] at hprev_i
    have htri := norm_add_le
      ((linearizedResolvent (Matrix.of X) w₂ (Sum.inl i) (Sum.inl i) - mpStieltjesScaled 1 γ w₂) -
       (linearizedResolvent (Matrix.of X) w₁ (Sum.inl i) (Sum.inl i) - mpStieltjesScaled 1 γ w₁))
      (linearizedResolvent (Matrix.of X) w₁ (Sum.inl i) (Sum.inl i) - mpStieltjesScaled 1 γ w₁)
    rw [sub_add_cancel] at htri
    linarith
  have hZ_avg : ‖((p : ℂ)⁻¹) * ∑ i : Fin p, centeredRowQuadForm ∅ w₂ i X‖ ≤
      (n : ℝ) ^ (-3 * τ / 8) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (p : ℝ)⁻¹ * ‖∑ i : Fin p, centeredRowQuadForm ∅ w₂ i X‖
        ≤ (p : ℝ)⁻¹ * ∑ i : Fin p, ‖centeredRowQuadForm ∅ w₂ i X‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (p : ℝ)⁻¹ * ∑ _i : Fin p, (n : ℝ) ^ (-3 * τ / 8) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hZ2 i) (by positivity)
      _ = (n : ℝ) ^ (-3 * τ / 8) := by simp [hp_pos.ne']
  have hT_max (i : Fin p) : ‖((n : ℂ)⁻¹) * ∑ μ : Fin n,
      (linearizedResolvent (Matrix.of X) w₂ (Sum.inr μ) (Sum.inr μ) -
        linearizedResolvent (zeroRows (Matrix.of X) {i}) w₂ (Sum.inr μ) (Sum.inr μ))‖ ≤
      W * (n : ℝ) ^ (-3 * τ / 8) := by
    have h1 := norm_avg_trace_inr_sub_zeroRows_le hn (Matrix.of X) hw₂_im i
    have hnη_ge : (n : ℝ) ^ τ ≤ (n : ℝ) * w₂.im := by
      calc (n : ℝ) ^ τ = (n : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) + τ)) := by congr 1; ring
        _ = (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) + τ) := by rw [Real.rpow_add hn_pos, Real.rpow_one]
        _ ≤ (n : ℝ) * w₂.im := mul_le_mul_of_nonneg_left hη_lo hn_pos.le
    have hinv_le : ((n : ℝ) * w₂.im)⁻¹ ≤ (n : ℝ) ^ (-3 * τ / 8) := by
      calc ((n : ℝ) * w₂.im)⁻¹ ≤ ((n : ℝ) ^ τ)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hn_pos τ) hnη_ge
        _ = (n : ℝ) ^ (-τ) := (Real.rpow_neg hn_pos.le τ).symm
        _ ≤ (n : ℝ) ^ (-3 * τ / 8) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [hτ.1])
    calc _ ≤ ‖w₂‖ / ((n : ℝ) * w₂.im) := h1
      _ = ‖w₂‖ * ((n : ℝ) * w₂.im)⁻¹ := div_eq_mul_inv _ _
      _ ≤ W * (n : ℝ) ^ (-3 * τ / 8) := mul_le_mul hw₂_hi hinv_le (by positivity) hW_pos.le
  have hcl := mp_selfConsistent_closure_coarse hp hn hγMin hγ_lo hγ_hi hτ
    hw₂_im hw₂_lo hw₂_hi X hcoarse2 hZ_avg hZ2 hT_max
  have hres_le : W * (2 * C_m * (W * (n : ℝ) ^ (-3 * τ / 8) + (n : ℝ) ^ (-3 * τ / 8)) +
      4 * C_m ^ 2 * (W * (n : ℝ) ^ (-3 * τ / 8) + (n : ℝ) ^ (-3 * τ / 8)) ^ 2) ≤ e_w := by
    have hpow_le1 : (n : ℝ) ^ (-3 * τ / 8) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith [hτ.1])
    have hsq_le : ((n : ℝ) ^ (-3 * τ / 8)) ^ 2 ≤ (n : ℝ) ^ (-3 * τ / 8) := by
      nlinarith [Real.rpow_nonneg hn_pos.le (-3 * τ / 8)]
    have hsum_eq : W * (n : ℝ) ^ (-3 * τ / 8) + (n : ℝ) ^ (-3 * τ / 8) =
        (W + 1) * (n : ℝ) ^ (-3 * τ / 8) := by ring
    rw [hsum_eq, mul_pow]
    have hterm2 : 4 * C_m ^ 2 * ((W + 1) ^ 2 * ((n : ℝ) ^ (-3 * τ / 8)) ^ 2) ≤
        4 * C_m ^ 2 * (W + 1) ^ 2 * (n : ℝ) ^ (-3 * τ / 8) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
    have hmid : 2 * C_m * ((W + 1) * (n : ℝ) ^ (-3 * τ / 8)) +
        4 * C_m ^ 2 * ((W + 1) ^ 2 * ((n : ℝ) ^ (-3 * τ / 8)) ^ 2) ≤
        (2 * C_m * (W + 1) + 4 * C_m ^ 2 * (W + 1) ^ 2) * (n : ℝ) ^ (-3 * τ / 8) :=
      (add_le_add le_rfl hterm2).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hmid hW_pos.le).trans_eq (by dsimp only [e_w, C_res]; ring)
  set x₂ := ‖w₂ * (((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w₂).trace -
    mpStieltjesScaled 1 γ w₂)‖
  set d₂ := ‖mpStabilityDenom 1 γ w₂‖
  have hd₂_ge : w₂.im ≤ d₂ := by
    dsimp only [d₂]; rw [norm_mpStabilityDenom one_pos hγ.le hw₂_im]
    have h1 (a : ℝ) : w₂.im ≤ ‖w₂ - (a : ℂ)‖ := by
      have h := Complex.im_le_norm (w₂ - (a : ℂ)); simpa using h
    have hsq := mul_le_mul (h1 (1 ^ 2 * marchenkoPasturLowerEdge γ))
      (h1 (1 ^ 2 * marchenkoPasturUpperEdge γ)) hw₂_im.le (hw₂_im.le.trans (h1 _))
    exact (Real.sqrt_sq hw₂_im.le).symm.le.trans (Real.sqrt_le_sqrt (by linarith))
  have hd₂_pos : 0 < d₂ := hw₂_im.trans_le hd₂_ge
  have hq1 : x₂ * (d₂ - γ * x₂) ≤ e_w := hcl.1.trans hres_le
  have hq2 : x₂ * (γ * x₂ - d₂) ≤ e_w := hcl.2.1.trans hres_le
  have ⟨hx₂_bd, hbranch₂⟩ :
      x₂ ≤ 6 * Real.sqrt (e_w / γ) ∧ (25 * γ * e_w ≤ d₂ ^ 2 → γ * x₂ ≤ (2 / 25) * d₂) := by
    by_cases hsep : 25 * γ * e_w ≤ d₂ ^ 2
    · have hw1_eq : w₁ = (w₂.re : ℂ) + (w₁.im : ℂ) * I := by
        apply Complex.ext <;> simp [hre]
      have hw2_eq : w₂ = (w₂.re : ℂ) + (w₂.im : ℂ) * I := (Complex.re_add_im w₂).symm
      have him_le : w₂.im ≤ w₁.im := by linarith
      have hd_mono : d₂ ≤ ‖mpStabilityDenom 1 γ w₁‖ := by
        have h := norm_mpStabilityDenom_monotone_im one_pos hγ.le w₂.re hw₂_im him_le
        rwa [← hw1_eq, ← hw2_eq] at h
      have hprev_br := hprev2 (hsep.trans (pow_le_pow_left₀ hd₂_pos.le hd_mono 2))
      have hd_step : ‖mpStabilityDenom 1 γ w₁‖ ≤ 2 * d₂ := by
        have hs := norm_mpStabilityDenom_step_le hγ.le w₂.re hw₂_im him_le
        rw [← hw1_eq, ← hw2_eq] at hs
        have hrat : (w₁.im - w₂.im) / w₂.im ≤ 1 := by
          rw [div_le_one hw₂_im]
          have hinv41 : ((n : ℝ) ^ 4)⁻¹ ≤ (n : ℝ)⁻¹ :=
            inv_anti₀ hn_pos (by simpa using pow_le_pow_right₀ hn_ge1 (by norm_num : 1 ≤ 4))
          linarith
        exact hs.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      have hdom1 := mpDomainBounds hγMin hγ_lo hγ_hi hτ hn hw₁_im hw₁_lo hw₁_hi
      have hprev_2Cm (i : Fin p) :
          ‖linearizedResolvent (Matrix.of X) w₁ (Sum.inl i) (Sum.inl i) -
            mpStieltjesScaled 1 γ w₁‖ ≤ 2 * C_m := by
        have hcc : c_coarse ≤ c_m / 2 := by
          dsimp only [c_coarse]; rw [mpCoarseThresh_def]
          linarith [min_le_left (c_m / 2) ((2 * C_m * γMax * W)⁻¹), hcm_pos]
        have hcm_le_Cm : c_m ≤ C_m := hdom1.2.1.trans hdom1.1
        have h1 := hprev1 i i; simp only [↓reduceIte] at h1
        linarith [Real.rpow_nonneg hn_pos.le (-τ / 8)]
      set C_x := W * (W ^ 2 + 1) + 2 * C_m
      have hx_jump := vertical_step_weighted_trace_jump hp hn hW_ge1 hη1_inv hη2_inv
        hw₁_hi hw₂_hi hdw X hprev_2Cm
      have hsmall₂ : γ * x₂ ≤ d₂ / 2 := by
        rw [Real.rpow_neg_one] at hN₃
        have hCx_nn : 0 ≤ C_x := by dsimp only [C_x]; positivity
        have hjump_le : γ * (C_x * ((n : ℝ) ^ 2)⁻¹) ≤ (1 / 10) * d₂ := by
          have h1 : γ * C_x * (n : ℝ)⁻¹ ≤ 1 / 10 := by
            have hle : γ * C_x * (n : ℝ)⁻¹ ≤ γMax * C_x * (n : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ_hi hCx_nn)
                (inv_nonneg.mpr hn_pos.le)
            have hN3' : γMax * C_x * (n : ℝ)⁻¹ ≤ 1 / 10 := by
              have : 10 * (γMax * C_x * (n : ℝ)⁻¹) ≤ 1 := by
                simpa only [C_x, mul_assoc] using hN₃
              linarith
            exact hle.trans hN3'
          have hmul := mul_le_mul h1 (hη2_inv.trans hd₂_ge) (inv_nonneg.mpr hn_pos.le) (by norm_num)
          exact hmul.trans_eq' (by rw [sq, mul_inv]; ring)
        have hmulx : γ * x₂ ≤ γ * ‖w₁ * (((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w₁).trace -
            mpStieltjesScaled 1 γ w₁)‖ + γ * (C_x * ((n : ℝ) ^ 2)⁻¹) :=
          (mul_le_mul_of_nonneg_left hx_jump hγ.le).trans_eq (mul_add _ _ _)
        have hbr2 : (2 / 25) * ‖mpStabilityDenom 1 γ w₁‖ ≤ (2 / 25) * (2 * d₂) :=
          mul_le_mul_of_nonneg_left hd_step (by norm_num)
        linarith [hprev_br, hbr2, hjump_le, hd₂_pos]
      have hdich := quadratic_stability_dichotomy hγ.le hd₂_pos (norm_nonneg _) hq1 hsep
      have ⟨hx_2ed, hax⟩ : x₂ ≤ 2 * e_w / d₂ ∧ γ * x₂ ≤ (2 / 25) * d₂ := by
        rcases hdich with h | h
        · exact h
        · linarith
      refine ⟨?_, fun _ ↦ hax⟩
      have he_w_pos : 0 < e_w := by dsimp only [e_w, C_res]; positivity
      have hd_ge5 : 5 * Real.sqrt (γ * e_w) ≤ d₂ :=
        le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith) hd₂_pos.le
      have hsq_eq : Real.sqrt (γ * e_w) = γ * Real.sqrt (e_w / γ) := by
        have h1 : (γ * Real.sqrt (e_w / γ)) ^ 2 = γ * e_w := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg he_w_pos.le hγ.le)]; field_simp [hγ.ne']
        exact (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr h1.symm
      calc x₂ ≤ 2 * e_w / d₂ := hx_2ed
        _ ≤ 2 * e_w / (5 * Real.sqrt (γ * e_w)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hd_ge5
        _ = (2 / 5) * Real.sqrt (e_w / γ) := by
            rw [hsq_eq]
            have hsq : Real.sqrt (e_w / γ) ^ 2 = e_w / γ :=
              Real.sq_sqrt (div_nonneg he_w_pos.le hγ.le)
            have hrt : 0 < Real.sqrt (e_w / γ) := Real.sqrt_pos.mpr (div_pos he_w_pos hγ)
            rw [div_eq_iff (by positivity : 5 * (γ * Real.sqrt (e_w / γ)) ≠ 0)]
            have hmul : (2 / 5) * Real.sqrt (e_w / γ) * (5 * (γ * Real.sqrt (e_w / γ))) =
                2 * γ * Real.sqrt (e_w / γ) ^ 2 := by ring
            rw [hmul, hsq]; field_simp [hγ.ne']
        _ ≤ 6 * Real.sqrt (e_w / γ) := by linarith [Real.sqrt_nonneg (e_w / γ)]
    · push Not at hsep
      exact ⟨quadratic_stability_large_e hγ hd₂_pos.le (by dsimp only [e_w, C_res]; positivity)
        hq2 hsep, fun h ↦ absurd h (not_le.mpr hsep)⟩
  refine ⟨fun i j ↦ ?_, hbranch₂⟩
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hx₂_rpow : x₂ ≤ 6 * Real.sqrt (C_res / γMin) * (n : ℝ) ^ (-3 * τ / 16) := by
      refine hx₂_bd.trans ?_
      have h1 : e_w / γ ≤ (C_res / γMin) * (n : ℝ) ^ (-3 * τ / 8) := by
        dsimp only [e_w]; rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by dsimp only [C_res]; positivity) hγMin hγ_lo)
          (Real.rpow_nonneg hn_pos.le _)
      calc 6 * Real.sqrt (e_w / γ)
          ≤ 6 * Real.sqrt ((C_res / γMin) * (n : ℝ) ^ (-3 * τ / 8)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (by norm_num)
        _ = 6 * Real.sqrt (C_res / γMin) * Real.sqrt ((n : ℝ) ^ (-3 * τ / 8)) := by
            rw [Real.sqrt_mul (by dsimp only [C_res]; positivity), mul_assoc]
        _ = 6 * Real.sqrt (C_res / γMin) * (n : ℝ) ^ (-3 * τ / 16) := by
            congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    have hpow_cmp : (n : ℝ) ^ (-3 * τ / 8) ≤ (n : ℝ) ^ (-3 * τ / 16) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [hτ.1])
    set C_diag := 2 * C_m ^ 2 * (γMax * (6 * Real.sqrt (C_res / γMin)) + W + 1)
    calc ‖linearizedResolvent (Matrix.of X) w₂ (Sum.inl i) (Sum.inl i) -
            mpStieltjesScaled 1 γ w₂‖
        ≤ 2 * C_m ^ 2 * (γMax * x₂ + W * (n : ℝ) ^ (-3 * τ / 8) + (n : ℝ) ^ (-3 * τ / 8)) :=
          hcl.2.2 i
      _ ≤ C_diag * (n : ℝ) ^ (-3 * τ / 16) := by
          have hinner : γMax * x₂ + W * (n : ℝ) ^ (-3 * τ / 8) + (n : ℝ) ^ (-3 * τ / 8) ≤
              (γMax * (6 * Real.sqrt (C_res / γMin)) + W + 1) * (n : ℝ) ^ (-3 * τ / 16) := by
            have h1 := mul_le_mul_of_nonneg_left hx₂_rpow hγMax.le
            have h2 := mul_le_mul_of_nonneg_left hpow_cmp hW_pos.le
            linarith
          exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq
            (by dsimp only [C_diag]; ring)
      _ = (C_diag * (n : ℝ) ^ (-(τ / 16))) * (n : ℝ) ^ (-τ / 8) := by
          rw [mul_assoc C_diag, ← Real.rpow_add hn_pos,
            show -(τ / 16) + -τ / 8 = -3 * τ / 16 by ring]
      _ ≤ 1 * (n : ℝ) ^ (-τ / 8) :=
          mul_le_mul_of_nonneg_right hN₄ (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-τ / 8) := one_mul _
  · simp only [hij, ↓reduceIte, sub_zero]
    exact (hoff2 i j hij).trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [hτ.1]))

private lemma weak_anchor_prob_bounds {p n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    {γMax τ M : ℝ} (hγMax : 0 < γMax) (hγ_hi : (p : ℝ) / n ≤ γMax)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hM : 1 ≤ M)
    (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')]
    (hmean : ∀ i μ', ∫ z, z ∂(ν i μ') = 0)
    (hvar : ∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹)
    (hmomM : ∀ i μ' r, 1 ≤ r → r ≤ 4 * q →
      Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
      ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ M)
    {w₀ : ℂ} (hw₀_im : w₀.im = mpTopIm γMax τ) (hw₀_hi : ‖w₀‖ ≤ mpMaxNorm γMax τ) :
    let P := Measure.pi (entryRowMeasure ν)
    let η_top := mpTopIm γMax τ
    let C_q : ℝ := (2 : ℝ) ^ (2 * q) *
      ((q : ℝ) ^ (2 * q) * ((2 : ℝ) ^ (2 * q) * (M + 2)) ^ q +
        (4 : ℝ) ^ (2 * q) * ((q : ℝ) ^ (2 * q) * M ^ q) ^ 2)
    let C_lin : ℝ := (q : ℝ) ^ (2 * q) * M ^ q
    (∀ i : Fin p,
      P.real {X | (n : ℝ) ^ (-(1 : ℝ) / 4) < ‖centeredRowQuadForm ∅ w₀ i X‖} ≤
        C_q * (4 * γMax + 1) ^ q / (n : ℝ) ^ ((q : ℝ) / 2)) ∧
    (∀ ij : Fin p × Fin p,
      P.real {X | ij.1 ≠ ij.2 ∧ (n : ℝ) ^ (-(1 : ℝ) / 4) <
        ‖linearizedResolvent (Matrix.of X) w₀ (Sum.inl ij.1) (Sum.inl ij.2)‖} ≤
        C_lin * ((η_top⁻¹) ^ 2 * (2 / η_top)) ^ q / (n : ℝ) ^ ((q : ℝ) / 2)) := by
  intro P η_top C_q C_lin
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htop_pos : 0 < η_top := mpTopIm_pos hγMax hτ.1
  have hw₀_pos : 0 < w₀.im := hw₀_im.symm ▸ htop_pos
  have hp_le : (p : ℝ) ≤ γMax * n := (div_le_iff₀ hn_pos).mp hγ_hi
  have hW_eq : mpMaxNorm γMax τ = 2 * η_top := mpMaxNorm_def γMax τ
  refine ⟨fun i ↦ ?_, fun ij ↦ ?_⟩
  · have hsub : {X : Fin p → Fin n → ℂ |
        (n : ℝ) ^ (-(1 : ℝ) / 4) < ‖centeredRowQuadForm ∅ w₀ i X‖} ⊆
        {X | ((n : ℝ) ^ 2)⁻¹ * ∑ μ : Fin n, ∑ ν' : Fin n,
          ‖linearizedResolvent (zeroRows (Matrix.of X) (insert i ∅)) w₀
            (Sum.inr μ) (Sum.inr ν')‖ ^ 2 ≤ (4 * γMax + 1) / (n : ℝ) ∧
          (n : ℝ) ^ (-(1 : ℝ) / 4) < ‖centeredRowQuadForm ∅ w₀ i X‖} := by
      intro X hX; refine ⟨?_, hX⟩
      rw [sum_norm_linearizedResolvent_inr_inr_sq_eq _ hw₀_pos.ne']
      have hsum_le : ∑ a : Fin p,
          (linearizedResolvent (zeroRows (Matrix.of X) (insert i ∅)) w₀
            (Sum.inl a) (Sum.inl a)).im ≤ (p : ℝ) * η_top⁻¹ := by
        calc _ ≤ ∑ a : Fin p, ‖linearizedResolvent _ w₀ (Sum.inl a) (Sum.inl a)‖ :=
              Finset.sum_le_sum fun a _ ↦ Complex.im_le_norm _
          _ ≤ ∑ _a : Fin p, η_top⁻¹ := Finset.sum_le_sum fun a _ ↦ by
              rw [linearizedResolvent_inl_inl _ hw₀_pos.ne']
              simpa [hw₀_im] using norm_sampleCovResolvent_apply_le _ hw₀_pos a a
          _ = (p : ℝ) * η_top⁻¹ := by simp
      have h1 : (‖w₀‖ ^ 2 / w₀.im) * ∑ a : Fin p,
          (linearizedResolvent (zeroRows (Matrix.of X) (insert i ∅)) w₀
            (Sum.inl a) (Sum.inl a)).im ≤ 4 * (p : ℝ) := by
        calc _ ≤ ((2 * η_top) ^ 2 / η_top) * ((p : ℝ) * η_top⁻¹) := by
              rw [hw₀_im]
              exact mul_le_mul (div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg _) (hw₀_hi.trans_eq hW_eq) 2) htop_pos.le)
                hsum_le (Finset.sum_nonneg fun a _ ↦
                  (im_linearizedResolvent_inl_pos _ hw₀_pos a).le) (by positivity)
          _ = 4 * (p : ℝ) := by field_simp [htop_pos.ne']; ring
      calc ((n : ℝ) ^ 2)⁻¹ * ((‖w₀‖ ^ 2 / w₀.im) * _ + ((n : ℝ) - p))
          ≤ ((n : ℝ) ^ 2)⁻¹ * (4 * (γMax * n) + (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith [hp_le]) (by positivity)
        _ = (4 * γMax + 1) / (n : ℝ) := by field_simp [hn_pos.ne']
    have hld := measureReal_centeredRowQuadForm_gt_of_var_le hn hq ν hM hmean hvar hmomM
      hw₀_pos ∅ i (by positivity : 0 ≤ (4 * γMax + 1) / (n : ℝ))
      (Real.rpow_pos_of_pos hn_pos (-(1 : ℝ) / 4))
    refine (measureReal_mono hsub (measure_ne_top P _)).trans (hld.trans_eq ?_)
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ) / 4)), ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_natCast (n : ℝ) q]
    have hrew : ((4 * γMax + 1) ^ q / (n : ℝ) ^ (q : ℝ)) /
        (n : ℝ) ^ (-(1 : ℝ) / 4 * ((2 * q : ℕ) : ℝ)) =
        (4 * γMax + 1) ^ q / (n : ℝ) ^ ((q : ℝ) / 2) := by
      rw [div_div, ← Real.rpow_add hn_pos]; congr 2; push_cast; ring
    rw [mul_div_assoc, hrew, ← mul_div_assoc]
  · by_cases hij : ij.1 = ij.2
    · have hemp : {X : Fin p → Fin n → ℂ | ij.1 ≠ ij.2 ∧ (n : ℝ) ^ (-(1 : ℝ) / 4) <
          ‖linearizedResolvent (Matrix.of X) w₀ (Sum.inl ij.1) (Sum.inl ij.2)‖} = ∅ := by
        ext X; simp [hij]
      rw [hemp, measureReal_empty]
      have hM_nn : 0 ≤ M := by linarith
      dsimp only [C_lin]; positivity
    · have hsub : {X : Fin p → Fin n → ℂ | ij.1 ≠ ij.2 ∧ (n : ℝ) ^ (-(1 : ℝ) / 4) <
          ‖linearizedResolvent (Matrix.of X) w₀ (Sum.inl ij.1) (Sum.inl ij.2)‖} ⊆ {X |
          ‖linearizedResolvent (Matrix.of X) w₀ (Sum.inl ij.1) (Sum.inl ij.1)‖ ≤ η_top⁻¹ ∧
          ((n : ℝ) * w₀.im)⁻¹ *
            (w₀ * linearizedResolvent (zeroRows (Matrix.of X) {ij.1}) w₀
              (Sum.inl ij.2) (Sum.inl ij.2)).im ≤ (2 / η_top) / (n : ℝ) ∧
          (n : ℝ) ^ (-(1 : ℝ) / 4) <
            ‖linearizedResolvent (Matrix.of X) w₀ (Sum.inl ij.1) (Sum.inl ij.2)‖} := by
        intro X ⟨_, hlt⟩; refine ⟨?_, ?_, hlt⟩
        · rw [linearizedResolvent_inl_inl _ hw₀_pos.ne']
          simpa [hw₀_im] using norm_sampleCovResolvent_apply_le _ hw₀_pos ij.1 ij.1
        · have him_le : (w₀ * linearizedResolvent (zeroRows (Matrix.of X) {ij.1}) w₀
              (Sum.inl ij.2) (Sum.inl ij.2)).im ≤ 2 := by
            have h1 := Complex.im_le_norm (w₀ * linearizedResolvent
              (zeroRows (Matrix.of X) {ij.1}) w₀ (Sum.inl ij.2) (Sum.inl ij.2))
            rw [norm_mul] at h1
            have h2 : ‖linearizedResolvent (zeroRows (Matrix.of X) {ij.1}) w₀
                (Sum.inl ij.2) (Sum.inl ij.2)‖ ≤ η_top⁻¹ := by
              rw [linearizedResolvent_inl_inl _ hw₀_pos.ne']
              simpa [hw₀_im] using norm_sampleCovResolvent_apply_le
                (zeroRows (Matrix.of X) {ij.1}) hw₀_pos ij.2 ij.2
            calc _ ≤ (2 * η_top) * η_top⁻¹ :=
                  h1.trans (mul_le_mul (hw₀_hi.trans_eq hW_eq) h2 (norm_nonneg _) (by positivity))
              _ = 2 := by field_simp [htop_pos.ne']
          rw [hw₀_im]
          calc ((n : ℝ) * η_top)⁻¹ * _ ≤ ((n : ℝ) * η_top)⁻¹ * 2 :=
                mul_le_mul_of_nonneg_left him_le (by positivity)
            _ = (2 / η_top) / (n : ℝ) := by ring
      have hld := measureReal_offDiag_gt_of_var_le hn hq ν hM hmean
        (fun i μ' r hr1 hr2 ↦ hmomM i μ' r hr1 (by omega))
        hw₀_pos hij (inv_pos.mpr htop_pos) (by positivity : 0 ≤ (2 / η_top) / (n : ℝ))
        (Real.rpow_pos_of_pos hn_pos (-(1 : ℝ) / 4))
      refine (measureReal_mono hsub (measure_ne_top P _)).trans (hld.trans_eq ?_)
      have hmul : (η_top⁻¹) ^ 2 * ((2 / η_top) / (n : ℝ)) =
          ((η_top⁻¹) ^ 2 * (2 / η_top)) / (n : ℝ) := by ring
      rw [hmul, div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ) / 4)),
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast (n : ℝ) q]
      have hrew : (((η_top⁻¹) ^ 2 * (2 / η_top)) ^ q / (n : ℝ) ^ (q : ℝ)) /
          (n : ℝ) ^ (-(1 : ℝ) / 4 * ((2 * q : ℕ) : ℝ)) =
          ((η_top⁻¹) ^ 2 * (2 / η_top)) ^ q / (n : ℝ) ^ ((q : ℝ) / 2) := by
        rw [div_div, ← Real.rpow_add hn_pos]; congr 2; push_cast; ring
      rw [mul_div_assoc, hrew, ← mul_div_assoc]

private lemma weak_step_prob_bounds {p n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    {γMin γMax τ M : ℝ} (hγMin : 0 < γMin) (hγ_lo : γMin ≤ (p : ℝ) / n)
    (hγ_hi : (p : ℝ) / n ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hM : 1 ≤ M)
    (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')]
    (hmean : ∀ i μ', ∫ z, z ∂(ν i μ') = 0)
    (hvar : ∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹)
    (hmomM : ∀ i μ' r, 1 ≤ r → r ≤ 4 * q →
      Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
      ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ M)
    {w : ℂ} (hη_lo : (n : ℝ) ^ (-(1 : ℝ) + τ) ≤ w.im)
    (hw_lo : τ ≤ ‖w‖) (hw_hi : ‖w‖ ≤ mpMaxNorm γMax τ)
    {E : Set (Fin p → Fin n → ℂ)}
    (hE_cm : ∀ X ∈ E, ∀ a b : Fin p,
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl b) -
        (if a = b then mpStieltjesScaled 1 ((p : ℝ) / n) w else 0)‖ ≤
        mpMinStieltjes γMax τ / 2) :
    let P := Measure.pi (entryRowMeasure ν)
    let W := mpMaxNorm γMax τ
    let C_m := mpMaxStieltjes γMin τ
    let C_V : ℝ := γMax * W ^ 2 * (2 * C_m) + 2
    let C_W : ℝ := 2 * W * C_m
    let C_q : ℝ := (2 : ℝ) ^ (2 * q) *
      ((q : ℝ) ^ (2 * q) * ((2 : ℝ) ^ (2 * q) * (M + 2)) ^ q +
        (4 : ℝ) ^ (2 * q) * ((q : ℝ) ^ (2 * q) * M ^ q) ^ 2)
    let C_lin : ℝ := (q : ℝ) ^ (2 * q) * M ^ q
    (∀ i : Fin p,
      P.real {X | X ∈ E ∧ (n : ℝ) ^ (-3 * τ / 8) < ‖centeredRowQuadForm ∅ w i X‖} ≤
        C_q * C_V ^ q / (n : ℝ) ^ ((q : ℝ) * (τ / 4))) ∧
    (∀ ij : Fin p × Fin p,
      P.real {X | X ∈ E ∧ ij.1 ≠ ij.2 ∧ (n : ℝ) ^ (-3 * τ / 8) <
        ‖linearizedResolvent (Matrix.of X) w (Sum.inl ij.1) (Sum.inl ij.2)‖} ≤
        C_lin * ((2 * C_m) ^ 2 * C_W) ^ q / (n : ℝ) ^ ((q : ℝ) * (τ / 4))) := by
  intro P W C_m C_V C_W C_q C_lin
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hγMax : 0 < γMax := (hγMin.trans_le hγ_lo).trans_le hγ_hi
  have hW_pos : 0 < W := mpMaxNorm_pos hγMax hτ.1
  have hCm_pos : 0 < C_m := mpMaxStieltjes_pos hγMin hτ.1
  have hCV_nn : 0 ≤ C_V := by dsimp only [C_V]; positivity
  have hCW_nn : 0 ≤ C_W := by dsimp only [C_W]; positivity
  have hw_im : 0 < w.im := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hη_lo
  have hp_le : (p : ℝ) ≤ γMax * n := (div_le_iff₀ hn_pos).mp hγ_hi
  have hnη_ge : (n : ℝ) ^ τ ≤ (n : ℝ) * w.im := by
    calc (n : ℝ) ^ τ = (n : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) + τ)) := by congr 1; ring
      _ = (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) + τ) := by rw [Real.rpow_add hn_pos, Real.rpow_one]
      _ ≤ (n : ℝ) * w.im := mul_le_mul_of_nonneg_left hη_lo hn_pos.le
  have hinv_le : ((n : ℝ) * w.im)⁻¹ ≤ (n : ℝ) ^ (-τ) := by
    rw [Real.rpow_neg hn_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos τ) hnη_ge
  have hinvn_le : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-τ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [hτ.2])
  refine ⟨fun i ↦ ?_, fun ij ↦ ?_⟩
  · have hsub : {X : Fin p → Fin n → ℂ | X ∈ E ∧
        (n : ℝ) ^ (-3 * τ / 8) < ‖centeredRowQuadForm ∅ w i X‖} ⊆ {X |
        ((n : ℝ) ^ 2)⁻¹ * ∑ μ : Fin n, ∑ ν' : Fin n,
          ‖linearizedResolvent (zeroRows (Matrix.of X) (insert i ∅)) w
            (Sum.inr μ) (Sum.inr ν')‖ ^ 2 ≤ C_V * (n : ℝ) ^ (-τ) ∧
        (n : ℝ) ^ (-3 * τ / 8) < ‖centeredRowQuadForm ∅ w i X‖} := by
      intro X ⟨hX, hlt⟩; refine ⟨?_, hlt⟩
      have hG1 := (one_row_removed_diag_le_of_coarse hγMin hγ_lo hγ_hi hτ hn hw_im
        hw_lo hw_hi X (hE_cm X hX) i).2
      rw [show insert i (∅ : Finset (Fin p)) = {i} from rfl,
        sum_norm_linearizedResolvent_inr_inr_sq_eq _ hw_im.ne']
      have hsplit : (‖w‖ ^ 2 / w.im) *
          ∑ a : Fin p, (linearizedResolvent (zeroRows (Matrix.of X) {i}) w
            (Sum.inl a) (Sum.inl a)).im =
          1 + (‖w‖ ^ 2 / w.im) *
            ∑ a ∈ Finset.univ.erase i, (linearizedResolvent (zeroRows (Matrix.of X) {i}) w
              (Sum.inl a) (Sum.inl a)).im := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_add,
          im_linearizedResolvent_zeroRows_inl_of_mem _ hw_im.ne' (Finset.mem_singleton_self i)]
      rw [hsplit]
      have hsum_er : ∑ a ∈ Finset.univ.erase i,
          (linearizedResolvent (zeroRows (Matrix.of X) {i}) w
            (Sum.inl a) (Sum.inl a)).im ≤ (p : ℝ) * (2 * C_m) := by
        calc _ ≤ ∑ a ∈ Finset.univ.erase i,
                ‖linearizedResolvent (zeroRows (Matrix.of X) {i}) w
                  (Sum.inl a) (Sum.inl a)‖ := Finset.sum_le_sum fun a _ ↦ Complex.im_le_norm _
          _ ≤ ∑ _a ∈ Finset.univ.erase i, (2 * C_m) :=
              Finset.sum_le_sum fun a ha ↦ hG1 a (Finset.mem_erase.mp ha).1
          _ ≤ (p : ℝ) * (2 * C_m) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Finset.card_erase_le.trans (by simp))) (by positivity)
      have hsum_nn : 0 ≤ ∑ a ∈ Finset.univ.erase i,
          (linearizedResolvent (zeroRows (Matrix.of X) {i}) w
            (Sum.inl a) (Sum.inl a)).im :=
        Finset.sum_nonneg fun a _ ↦ (im_linearizedResolvent_inl_pos _ hw_im a).le
      calc ((n : ℝ) ^ 2)⁻¹ * (1 + (‖w‖ ^ 2 / w.im) * _ + ((n : ℝ) - p))
          ≤ ((n : ℝ) ^ 2)⁻¹ * ((W ^ 2 / w.im) * ((γMax * n) * (2 * C_m)) + 2 * (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hterm : (‖w‖ ^ 2 / w.im) * _ ≤ (W ^ 2 / w.im) * ((γMax * n) * (2 * C_m)) :=
              mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw_hi 2)
                hw_im.le) (hsum_er.trans (mul_le_mul_of_nonneg_right hp_le (by positivity)))
                hsum_nn (by positivity)
            linarith
        _ = γMax * W ^ 2 * (2 * C_m) * ((n : ℝ) * w.im)⁻¹ + 2 * (n : ℝ)⁻¹ := by
            field_simp [hn_pos.ne', hw_im.ne']
        _ ≤ C_V * (n : ℝ) ^ (-τ) :=
            (add_le_add (mul_le_mul_of_nonneg_left hinv_le (by positivity))
              (mul_le_mul_of_nonneg_left hinvn_le (by positivity))).trans_eq
              (by dsimp only [C_V]; ring)
    have hld := measureReal_centeredRowQuadForm_gt_of_var_le hn hq ν hM hmean hvar hmomM
      hw_im ∅ i (mul_nonneg hCV_nn (Real.rpow_nonneg hn_pos.le (-τ)))
      (Real.rpow_pos_of_pos hn_pos (-3 * τ / 8))
    refine (measureReal_mono hsub (measure_ne_top P _)).trans (hld.trans_eq ?_)
    have hrat : ((n : ℝ) ^ (-τ)) ^ q / ((n : ℝ) ^ (-3 * τ / 8)) ^ (2 * q) =
        ((n : ℝ) ^ ((q : ℝ) * (τ / 4)))⁻¹ := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-τ)), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast ((n : ℝ) ^ (-3 * τ / 8)), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_sub hn_pos, ← Real.rpow_neg hn_pos.le]
      congr 1; push_cast; ring
    change C_q * (C_V * (n : ℝ) ^ (-τ)) ^ q / _ = _
    rw [mul_pow C_V, ← mul_assoc, mul_div_assoc (C_q * C_V ^ q), hrat, ← div_eq_mul_inv]
  · by_cases hij : ij.1 = ij.2
    · have hemp : {X : Fin p → Fin n → ℂ | X ∈ E ∧ ij.1 ≠ ij.2 ∧
          (n : ℝ) ^ (-3 * τ / 8) <
            ‖linearizedResolvent (Matrix.of X) w (Sum.inl ij.1) (Sum.inl ij.2)‖} = ∅ := by
        ext X; simp [hij]
      rw [hemp, measureReal_empty]
      have hM_nn : 0 ≤ M := by linarith
      dsimp only [C_lin]; positivity
    · have hsub : {X : Fin p → Fin n → ℂ | X ∈ E ∧ ij.1 ≠ ij.2 ∧
          (n : ℝ) ^ (-3 * τ / 8) <
            ‖linearizedResolvent (Matrix.of X) w (Sum.inl ij.1) (Sum.inl ij.2)‖} ⊆ {X |
          ‖linearizedResolvent (Matrix.of X) w (Sum.inl ij.1) (Sum.inl ij.1)‖ ≤ 2 * C_m ∧
          ((n : ℝ) * w.im)⁻¹ *
            (w * linearizedResolvent (zeroRows (Matrix.of X) {ij.1}) w
              (Sum.inl ij.2) (Sum.inl ij.2)).im ≤ C_W * (n : ℝ) ^ (-τ) ∧
          (n : ℝ) ^ (-3 * τ / 8) <
            ‖linearizedResolvent (Matrix.of X) w (Sum.inl ij.1) (Sum.inl ij.2)‖} := by
        intro X ⟨hX, _, hlt⟩
        have h1row := one_row_removed_diag_le_of_coarse hγMin hγ_lo hγ_hi hτ hn hw_im
          hw_lo hw_hi X (hE_cm X hX) ij.1
        refine ⟨h1row.1 ij.1, ?_, hlt⟩
        have him_le : (w * linearizedResolvent (zeroRows (Matrix.of X) {ij.1}) w
            (Sum.inl ij.2) (Sum.inl ij.2)).im ≤ C_W := by
          have h1 := Complex.im_le_norm (w * linearizedResolvent
            (zeroRows (Matrix.of X) {ij.1}) w (Sum.inl ij.2) (Sum.inl ij.2))
          rw [norm_mul] at h1
          calc _ ≤ W * (2 * C_m) :=
                h1.trans (mul_le_mul hw_hi (h1row.2 ij.2 (Ne.symm hij)) (norm_nonneg _) hW_pos.le)
            _ = C_W := by dsimp only [C_W]; ring
        calc ((n : ℝ) * w.im)⁻¹ * _
            ≤ (n : ℝ) ^ (-τ) * C_W :=
              mul_le_mul hinv_le him_le (by
                rw [linearizedResolvent_inl_inl _ hw_im.ne']
                exact im_mul_sampleCovResolvent_self_nonneg _ hw_im ij.2)
                (Real.rpow_nonneg hn_pos.le _)
          _ = C_W * (n : ℝ) ^ (-τ) := mul_comm _ _
      have hld := measureReal_offDiag_gt_of_var_le hn hq ν hM hmean
        (fun i μ' r hr1 hr2 ↦ hmomM i μ' r hr1 (by omega))
        hw_im hij (by positivity : 0 < 2 * C_m)
        (mul_nonneg hCW_nn (Real.rpow_nonneg hn_pos.le (-τ)))
        (Real.rpow_pos_of_pos hn_pos (-3 * τ / 8))
      refine (measureReal_mono hsub (measure_ne_top P _)).trans (hld.trans_eq ?_)
      have hrat : ((n : ℝ) ^ (-τ)) ^ q / ((n : ℝ) ^ (-3 * τ / 8)) ^ (2 * q) =
          ((n : ℝ) ^ ((q : ℝ) * (τ / 4)))⁻¹ := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-τ)), ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_natCast ((n : ℝ) ^ (-3 * τ / 8)), ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_sub hn_pos, ← Real.rpow_neg hn_pos.le]
        congr 1; push_cast; ring
      change C_lin * ((2 * C_m) ^ 2 * (C_W * (n : ℝ) ^ (-τ))) ^ q / _ = _
      rw [← mul_assoc ((2 * C_m) ^ 2), mul_pow ((2 * C_m) ^ 2 * C_W), ← mul_assoc,
        mul_div_assoc (C_lin * ((2 * C_m) ^ 2 * C_W) ^ q), hrat, ← div_eq_mul_inv]

private lemma weak_union_bound_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p n K q : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {γMax τ D η_top A₀ B₀ A₁ B₁ : ℝ} (hγMax : 0 < γMax) (hγ_hi : (p : ℝ) / n ≤ γMax)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (htop : 0 < η_top)
    (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀) (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁)
    (hK_le : (K : ℝ) ≤ (η_top + 2) * (n : ℝ) ^ 4)
    (hq_exp : D + 10 ≤ (q : ℝ) * (τ / 4))
    (hN₆ : ((η_top + 2) * (γMax * A₁ + γMax ^ 2 * B₁) + γMax * A₀ + γMax ^ 2 * B₀) *
      (n : ℝ) ^ (-(1 : ℝ)) ≤ 1)
    {E : Set Ω} {Bad0Z : Fin p → Set Ω} {Bad0O : Fin p × Fin p → Set Ω}
    {BadSZ : ℕ → Fin p → Set Ω} {BadSO : ℕ → Fin p × Fin p → Set Ω}
    (hsub : E ⊆ ((⋃ i ∈ (Finset.univ : Finset (Fin p)), Bad0Z i) ∪
        (⋃ ij ∈ (Finset.univ : Finset (Fin p × Fin p)), Bad0O ij)) ∪
      ((⋃ k ∈ Finset.range K, ⋃ i ∈ (Finset.univ : Finset (Fin p)), BadSZ k i) ∪
        (⋃ k ∈ Finset.range K, ⋃ ij ∈ (Finset.univ : Finset (Fin p × Fin p)), BadSO k ij)))
    (h0Z : ∀ i : Fin p, P.real (Bad0Z i) ≤ A₀ / (n : ℝ) ^ ((q : ℝ) / 2))
    (h0O : ∀ ij : Fin p × Fin p, P.real (Bad0O ij) ≤ B₀ / (n : ℝ) ^ ((q : ℝ) / 2))
    (hSZ : ∀ k < K, ∀ i : Fin p, P.real (BadSZ k i) ≤ A₁ / (n : ℝ) ^ ((q : ℝ) * (τ / 4)))
    (hSO : ∀ k < K, ∀ ij : Fin p × Fin p,
      P.real (BadSO k ij) ≤ B₁ / (n : ℝ) ^ ((q : ℝ) * (τ / 4))) :
    P.real E ≤ (n : ℝ) ^ (-D) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hp_le : (p : ℝ) ≤ γMax * n := (div_le_iff₀ hn_pos).mp hγ_hi
  have hrpow_cmp : (n : ℝ) ^ (-((q : ℝ) / 2)) ≤ (n : ℝ) ^ (-((q : ℝ) * (τ / 4))) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by nlinarith [hτ.2])
  have hP0Z : P.real (⋃ i ∈ (Finset.univ : Finset (Fin p)), Bad0Z i) ≤
      γMax * A₀ * (n : ℝ) ^ (1 - (q : ℝ) * (τ / 4)) := by
    refine (measureReal_le_sum_of_subset_biUnion subset_rfl).trans ?_
    calc ∑ i : Fin p, P.real (Bad0Z i)
        ≤ ∑ _i : Fin p, (A₀ / (n : ℝ) ^ ((q : ℝ) / 2)) := Finset.sum_le_sum fun i _ ↦ h0Z i
      _ = (p : ℝ) * (A₀ * (n : ℝ) ^ (-((q : ℝ) / 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      _ ≤ (γMax * n) * (A₀ * (n : ℝ) ^ (-((q : ℝ) * (τ / 4)))) :=
          mul_le_mul hp_le (mul_le_mul_of_nonneg_left hrpow_cmp hA₀) (by positivity) (by positivity)
      _ = γMax * A₀ * (n : ℝ) ^ (1 - (q : ℝ) * (τ / 4)) := by
          rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one]; ring
  have hP0O : P.real (⋃ ij ∈ (Finset.univ : Finset (Fin p × Fin p)), Bad0O ij) ≤
      γMax ^ 2 * B₀ * (n : ℝ) ^ (2 - (q : ℝ) * (τ / 4)) := by
    refine (measureReal_le_sum_of_subset_biUnion subset_rfl).trans ?_
    calc ∑ ij : Fin p × Fin p, P.real (Bad0O ij)
        ≤ ∑ _ij : Fin p × Fin p, (B₀ / (n : ℝ) ^ ((q : ℝ) / 2)) :=
          Finset.sum_le_sum fun ij _ ↦ h0O ij
      _ = ((p : ℝ) ^ 2) * (B₀ * (n : ℝ) ^ (-((q : ℝ) / 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, ← sq, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      _ ≤ ((γMax * n) ^ 2) * (B₀ * (n : ℝ) ^ (-((q : ℝ) * (τ / 4)))) :=
          mul_le_mul (pow_le_pow_left₀ hp_pos.le hp_le 2)
            (mul_le_mul_of_nonneg_left hrpow_cmp hB₀) (by positivity) (by positivity)
      _ = γMax ^ 2 * B₀ * (n : ℝ) ^ (2 - (q : ℝ) * (τ / 4)) := by
          rw [mul_pow, sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_two]; ring
  have hPSZ : P.real (⋃ k ∈ Finset.range K, ⋃ i ∈ (Finset.univ : Finset (Fin p)), BadSZ k i) ≤
      (η_top + 2) * γMax * A₁ * (n : ℝ) ^ (5 - (q : ℝ) * (τ / 4)) := by
    refine (measureReal_le_sum_of_subset_biUnion subset_rfl).trans ?_
    calc ∑ k ∈ Finset.range K, P.real (⋃ i ∈ (Finset.univ : Finset (Fin p)), BadSZ k i)
        ≤ ∑ k ∈ Finset.range K, ∑ i : Fin p, P.real (BadSZ k i) :=
          Finset.sum_le_sum fun k _ ↦ measureReal_le_sum_of_subset_biUnion subset_rfl
      _ ≤ ∑ _k ∈ Finset.range K, ∑ _i : Fin p, (A₁ / (n : ℝ) ^ ((q : ℝ) * (τ / 4))) :=
          Finset.sum_le_sum fun k hk ↦
            Finset.sum_le_sum fun i _ ↦ hSZ k (Finset.mem_range.mp hk) i
      _ = (K : ℝ) * ((p : ℝ) * (A₁ * (n : ℝ) ^ (-((q : ℝ) * (τ / 4))))) := by
          simp [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      _ ≤ ((η_top + 2) * (n : ℝ) ^ 4) * ((γMax * n) * (A₁ * (n : ℝ) ^ (-((q : ℝ) * (τ / 4))))) :=
          mul_le_mul hK_le (mul_le_mul_of_nonneg_right hp_le (by positivity))
            (by positivity) (by positivity)
      _ = (η_top + 2) * γMax * A₁ * (n : ℝ) ^ (5 - (q : ℝ) * (τ / 4)) := by
          rw [sub_eq_add_neg, Real.rpow_add hn_pos, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]; ring
  have hPSO : P.real (⋃ k ∈ Finset.range K,
        ⋃ ij ∈ (Finset.univ : Finset (Fin p × Fin p)), BadSO k ij) ≤
      (η_top + 2) * γMax ^ 2 * B₁ * (n : ℝ) ^ (6 - (q : ℝ) * (τ / 4)) := by
    refine (measureReal_le_sum_of_subset_biUnion subset_rfl).trans ?_
    calc ∑ k ∈ Finset.range K, P.real (⋃ ij ∈ (Finset.univ : Finset (Fin p × Fin p)), BadSO k ij)
        ≤ ∑ k ∈ Finset.range K, ∑ ij : Fin p × Fin p, P.real (BadSO k ij) :=
          Finset.sum_le_sum fun k _ ↦ measureReal_le_sum_of_subset_biUnion subset_rfl
      _ ≤ ∑ _k ∈ Finset.range K, ∑ _ij : Fin p × Fin p, (B₁ / (n : ℝ) ^ ((q : ℝ) * (τ / 4))) :=
          Finset.sum_le_sum fun k hk ↦
            Finset.sum_le_sum fun ij _ ↦ hSO k (Finset.mem_range.mp hk) ij
      _ = (K : ℝ) * (((p : ℝ) ^ 2) * (B₁ * (n : ℝ) ^ (-((q : ℝ) * (τ / 4))))) := by
          simp [Finset.sum_const, Fintype.card_prod, ← sq, div_eq_mul_inv,
            ← Real.rpow_neg hn_pos.le]
      _ ≤ ((η_top + 2) * (n : ℝ) ^ 4) *
            (((γMax * n) ^ 2) * (B₁ * (n : ℝ) ^ (-((q : ℝ) * (τ / 4))))) :=
          mul_le_mul hK_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp_pos.le hp_le 2)
            (by positivity)) (by positivity) (by positivity)
      _ = (η_top + 2) * γMax ^ 2 * B₁ * (n : ℝ) ^ (6 - (q : ℝ) * (τ / 4)) := by
          rw [mul_pow, sub_eq_add_neg, Real.rpow_add hn_pos,
            show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hexp_le (m : ℝ) (hm : m ≤ 6) :
      (n : ℝ) ^ (m - (q : ℝ) * (τ / 4)) ≤ (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-D) := by
    rw [← Real.rpow_add hn_pos]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have htot := (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
      (measureReal_union_le _ _)))
  set C_prob := (η_top + 2) * (γMax * A₁ + γMax ^ 2 * B₁) + γMax * A₀ + γMax ^ 2 * B₀
  calc P.real E
      ≤ C_prob * ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-D)) := by
        refine htot.trans ?_
        have h1 := hP0Z.trans (mul_le_mul_of_nonneg_left (hexp_le 1 (by norm_num)) (by positivity))
        have h2 := hP0O.trans (mul_le_mul_of_nonneg_left (hexp_le 2 (by norm_num)) (by positivity))
        have h3 := hPSZ.trans (mul_le_mul_of_nonneg_left (hexp_le 5 (by norm_num)) (by positivity))
        have h4 := hPSO.trans (mul_le_mul_of_nonneg_left (hexp_le 6 le_rfl) (by positivity))
        dsimp only [C_prob]; linarith
    _ = (C_prob * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ (-D) := by ring
    _ ≤ 1 * (n : ℝ) ^ (-D) := mul_le_mul_of_nonneg_right hN₆ (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (-D) := one_mul _

/-- Phase 1 (Weak Entrywise Local Marchenko--Pastur Law on Product-Entry Space):
for any `0 < γMin ≤ γMax`, `τ ∈ (0, 1)`, arbitrary `D > 0`, and uniform moment bounds `μ`,
there exists `N₀` such that for all `n ≥ N₀`, all `p` with `γMin ≤ p / n ≤ γMax`, all
product-entry laws `ν` with mean `0`, variance `n⁻¹`, and `r`-th scaled moment `≤ μ r`, and all
`w` with `τ ≤ ‖w‖ ≤ τ⁻¹` and `n ^ (-1 + τ) ≤ w.im ≤ τ⁻¹`, the entrywise error satisfies
`‖G_{ij}(w_k) - δ_{ij} m(w_k)‖ ≤ n ^ (-τ / 8)` simultaneously along the entire vertical lattice
`w_k = mpVerticalGrid w.re w.im γMax τ n k` (`k ≤ K`) with failure probability `≤ n ^ (-D)`. -/
theorem weak_local_law_vertical_grid
    {γMin γMax τ D : ℝ} (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n p : ℕ), N₀ ≤ n → 1 ≤ p →
      γMin ≤ (p : ℝ) / n → (p : ℝ) / n ≤ γMax →
      ∀ (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
      (∀ i μ', ∫ z, z ∂(ν i μ') = 0) →
      (∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹) →
      (∀ i μ' (r : ℕ), 1 ≤ r →
        Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
        ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r) →
      ∀ {w : ℂ}, 0 < w.im → τ ≤ ‖w‖ → ‖w‖ ≤ τ⁻¹ →
        (n : ℝ) ^ (-(1 : ℝ) + τ) ≤ w.im → w.im ≤ τ⁻¹ →
      let P := Measure.pi (entryRowMeasure ν)
      let K := mpVerticalSteps γMax τ n
      let w_g := mpVerticalGrid w.re w.im γMax τ n
      P.real {X : Fin p → Fin n → ℂ |
        ∀ k ≤ K, ∀ i j : Fin p,
          ‖linearizedResolvent (Matrix.of X) (w_g k) (Sum.inl i) (Sum.inl j) -
            (if i = j then mpStieltjesScaled 1 ((p : ℝ) / n) (w_g k) else 0)‖ ≤
            (n : ℝ) ^ (-τ / 8)}ᶜ ≤ (n : ℝ) ^ (-D) := by
  have hγMax : 0 < γMax := hγMin.trans_le hγ_le
  set η_top := mpTopIm γMax τ
  set W := mpMaxNorm γMax τ
  set C_m := mpMaxStieltjes γMin τ
  set c_m := mpMinStieltjes γMax τ
  set c_coarse := mpCoarseThresh γMin γMax τ
  have htop_pos : 0 < η_top := mpTopIm_pos hγMax hτ.1
  have hW_ge1 : 1 ≤ W := one_le_mpMaxNorm hγMax hτ.1
  have hW_pos : 0 < W := mpMaxNorm_pos hγMax hτ.1
  have hCm_pos : 0 < C_m := mpMaxStieltjes_pos hγMin hτ.1
  have hcm_pos : 0 < c_m := mpMinStieltjes_pos hγMax hτ.1
  have hc_coarse_pos : 0 < c_coarse := mpCoarseThresh_pos hγMin hγMax hτ.1
  set q : ℕ := Nat.ceil ((D + 10) / (τ / 4)) + 1
  have hq : 1 ≤ q := by omega
  have hq_exp : D + 10 ≤ (q : ℝ) * (τ / 4) := by
    have h1 : (D + 10) / (τ / 4) ≤ (q : ℝ) := by
      dsimp only [q]; push_cast; linarith [Nat.le_ceil ((D + 10) / (τ / 4))]
    exact (div_le_iff₀ (by linarith [hτ.1])).mp h1
  set M : ℝ := max 1 (Finset.sup' (Finset.Icc 1 (4 * q)) ⟨1, by simp; omega⟩ μ)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_nn : 0 ≤ M := by linarith
  have hM_ge (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ 4 * q) : μ r ≤ M :=
    (Finset.le_sup' μ (Finset.mem_Icc.mpr ⟨hr1, hr2⟩)).trans (le_max_right _ _)
  set C_V : ℝ := γMax * W ^ 2 * (2 * C_m) + 2
  set C_W : ℝ := 2 * W * C_m
  set C_res : ℝ := W * (2 * C_m * (W + 1) + 4 * C_m ^ 2 * (W + 1) ^ 2)
  set C_diag : ℝ := 2 * C_m ^ 2 * (γMax * (6 * Real.sqrt (C_res / γMin)) + W + 1)
  set C_q : ℝ := (2 : ℝ) ^ (2 * q) *
    ((q : ℝ) ^ (2 * q) * ((2 : ℝ) ^ (2 * q) * (M + 2)) ^ q +
      (4 : ℝ) ^ (2 * q) * ((q : ℝ) ^ (2 * q) * M ^ q) ^ 2)
  set C_lin : ℝ := (q : ℝ) ^ (2 * q) * M ^ q
  set A₀ : ℝ := C_q * (4 * γMax + 1) ^ q
  set B₀ : ℝ := C_lin * ((η_top⁻¹) ^ 2 * (2 / η_top)) ^ q
  set A₁ : ℝ := C_q * C_V ^ q
  set B₁ : ℝ := C_lin * ((2 * C_m) ^ 2 * C_W) ^ q
  set C_prob : ℝ := (η_top + 2) * (γMax * A₁ + γMax ^ 2 * B₁) + γMax * A₀ + γMax ^ 2 * B₀
  obtain ⟨N₁, _, hN₁⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 2 / c_coarse) (α := τ / 8) (by linarith [hτ.1])
  obtain ⟨N₂, _, hN₂⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := W ^ 2 + 1) (α := 2 - τ / 8) (by linarith [hτ.2])
  obtain ⟨N₃, _, hN₃⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 10 * γMax * (W * (W ^ 2 + 1) + 2 * C_m)) (α := 1) one_pos
  obtain ⟨N₄, _, hN₄⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := C_diag) (α := τ / 16) (by linarith [hτ.1])
  obtain ⟨N₅, _, hN₅⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := (4 * γMax + 1) * (1 + W / η_top) / η_top) (α := 1 / 4 - τ / 8) (by linarith [hτ.2])
  obtain ⟨N₆, _, hN₆⟩ := exists_nat_const_mul_rpow_neg_le_one (C := C_prob) (α := 1) one_pos
  set N₀ : ℕ := max 2 (max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ N₆))
  refine ⟨N₀, by omega, fun n p hn hp hγ_lo hγ_hi ν _ hmean hvar hmom w hw_im hw_lo hw_hi
    hη_lo hη_hi ↦ ?_⟩
  intro P K w_g
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set γ : ℝ := (p : ℝ) / n
  have hE : |w.re| ≤ τ⁻¹ := (Complex.abs_re_le_norm w).trans hw_hi
  have hw_eq : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
  have hgrid := mpVerticalGrid_props hγMax hτ hn1 hE hη_lo hη_hi (by rwa [hw_eq])
  dsimp only at hgrid
  have hmomM (i : Fin p) (μ' : Fin n) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ 4 * q) :
      Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
      ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ M :=
    ⟨(hmom i μ' r hr1).1, (hmom i μ' r hr1).2.trans (hM_ge r hr1 hr2)⟩
  set e_w : ℝ := C_res * (n : ℝ) ^ (-3 * τ / 8)
  let Good (k : ℕ) (X : Fin p → Fin n → ℂ) : Prop :=
    (∀ i j : Fin p,
      ‖linearizedResolvent (Matrix.of X) (w_g k) (Sum.inl i) (Sum.inl j) -
        (if i = j then mpStieltjesScaled 1 γ (w_g k) else 0)‖ ≤ (n : ℝ) ^ (-τ / 8)) ∧
    (25 * γ * e_w ≤ ‖mpStabilityDenom 1 γ (w_g k)‖ ^ 2 →
      γ * ‖w_g k * (((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) (w_g k)).trace -
        mpStieltjesScaled 1 γ (w_g k))‖ ≤ (2 / 25) * ‖mpStabilityDenom 1 γ (w_g k)‖)
  let Bad0_Z (i : Fin p) : Set (Fin p → Fin n → ℂ) :=
    {X | (n : ℝ) ^ (-(1 : ℝ) / 4) < ‖centeredRowQuadForm ∅ (w_g 0) i X‖}
  let Bad0_off (ij : Fin p × Fin p) : Set (Fin p → Fin n → ℂ) :=
    {X | ij.1 ≠ ij.2 ∧ (n : ℝ) ^ (-(1 : ℝ) / 4) <
      ‖linearizedResolvent (Matrix.of X) (w_g 0) (Sum.inl ij.1) (Sum.inl ij.2)‖}
  let BadStep_Z (k : ℕ) (i : Fin p) : Set (Fin p → Fin n → ℂ) :=
    {X | X ∈ {Y | Good k Y} ∧ (n : ℝ) ^ (-3 * τ / 8) < ‖centeredRowQuadForm ∅ (w_g (k + 1)) i X‖}
  let BadStep_off (k : ℕ) (ij : Fin p × Fin p) : Set (Fin p → Fin n → ℂ) :=
    {X | X ∈ {Y | Good k Y} ∧ ij.1 ≠ ij.2 ∧ (n : ℝ) ^ (-3 * τ / 8) <
      ‖linearizedResolvent (Matrix.of X) (w_g (k + 1)) (Sum.inl ij.1) (Sum.inl ij.2)‖}
  have hN1_n : (2 / c_coarse) * (n : ℝ) ^ (-(τ / 8)) ≤ 1 := hN₁ n (by omega)
  have hN2_n : (W ^ 2 + 1) * (n : ℝ) ^ (-(2 - τ / 8)) ≤ 1 := hN₂ n (by omega)
  have hN3_n : (10 * γMax * (W * (W ^ 2 + 1) + 2 * C_m)) * (n : ℝ) ^ (-(1 : ℝ)) ≤ 1 :=
    hN₃ n (by omega)
  have hN4_n : C_diag * (n : ℝ) ^ (-(τ / 16)) ≤ 1 := hN₄ n (by omega)
  have hN5_n : ((4 * γMax + 1) * (1 + W / η_top) / η_top) * (n : ℝ) ^ (-(1 / 4 - τ / 8)) ≤ 1 :=
    hN₅ n (by omega)
  have hN6_n : C_prob * (n : ℝ) ^ (-(1 : ℝ)) ≤ 1 := hN₆ n (by omega)
  have hw0_im : (w_g 0).im = η_top := by
    dsimp only [w_g]; rw [mpVerticalGrid_zero]; simp [η_top]
  have hw0_hi : ‖w_g 0‖ ≤ W := (hgrid.2.2.1 0 (Nat.zero_le K)).2.2.2
  have hdet_ind (X : Fin p → Fin n → ℂ)
      (h0Z : ∀ i : Fin p, X ∉ Bad0_Z i) (h0off : ∀ ij : Fin p × Fin p, X ∉ Bad0_off ij)
      (hstepZ : ∀ k < K, ∀ i : Fin p, X ∉ BadStep_Z k i)
      (hstepOff : ∀ k < K, ∀ ij : Fin p × Fin p, X ∉ BadStep_off k ij) :
      ∀ k ≤ K, Good k X := by
    intro k hk
    induction k with
    | zero =>
      have hZ0 (i : Fin p) : ‖centeredRowQuadForm ∅ (w_g 0) i X‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) :=
        not_lt.mp (h0Z i)
      have hcl := mp_selfConsistent_closure_large_im hp hn1 hγMin hγ_lo hγ_hi hτ hw0_im hw0_hi X
        (Real.rpow_nonneg hn_pos.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by norm_num)) hZ0
      have hbound0 : (4 * γMax + 1) * ((n : ℝ) ^ (-(1 : ℝ) / 4) + W / ((n : ℝ) * η_top)) / η_top ≤
          (n : ℝ) ^ (-τ / 8) := by
        have hn14_le : ((n : ℝ) * η_top)⁻¹ ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) * η_top⁻¹ := by
          rw [mul_inv]; refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr htop_pos.le)
          rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
        have he0_le : (n : ℝ) ^ (-(1 : ℝ) / 4) + W / ((n : ℝ) * η_top) ≤
            (1 + W / η_top) * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
          rw [div_eq_mul_inv W]
          have h1 := mul_le_mul_of_nonneg_left hn14_le hW_pos.le
          have h2 : W * ((n : ℝ) ^ (-(1 : ℝ) / 4) * η_top⁻¹) =
              (W / η_top) * (n : ℝ) ^ (-(1 : ℝ) / 4) := by ring
          linarith
        have hrew : (n : ℝ) ^ (-(1 : ℝ) / 4) =
            (n : ℝ) ^ (-(1 / 4 - τ / 8)) * (n : ℝ) ^ (-τ / 8) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        calc _ ≤ (4 * γMax + 1) * ((1 + W / η_top) * (n : ℝ) ^ (-(1 : ℝ) / 4)) / η_top :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left he0_le (by positivity)) htop_pos.le
          _ = ((4 * γMax + 1) * (1 + W / η_top) / η_top * (n : ℝ) ^ (-(1 / 4 - τ / 8))) *
                (n : ℝ) ^ (-τ / 8) := by rw [hrew]; ring
          _ ≤ 1 * (n : ℝ) ^ (-τ / 8) :=
              mul_le_mul_of_nonneg_right hN5_n (Real.rpow_nonneg hn_pos.le _)
          _ = (n : ℝ) ^ (-τ / 8) := one_mul _
      refine ⟨fun i j ↦ ?_, fun _ ↦ hcl.2.1⟩
      by_cases hij : i = j
      · subst hij; simpa only [↓reduceIte] using (hcl.2.2 i).trans hbound0
      · simp only [hij, ↓reduceIte, sub_zero]
        have h := h0off (i, j); simp only [Bad0_off, Set.mem_ofPred_eq, not_and, not_lt] at h
        exact (h hij).trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [hτ.2]))
    | succ k ih =>
      have hk_lt : k < K := Nat.lt_of_succ_le hk
      have hprev := ih hk_lt.le
      have hgk := hgrid.2.2.1 k hk_lt.le
      have hgk1 := hgrid.2.2.1 (k + 1) hk
      have hstep := hgrid.2.2.2 k hk_lt
      have hre : (w_g k).re = (w_g (k + 1)).re := by
        dsimp only [w_g]; rw [mpVerticalGrid_re, mpVerticalGrid_re]
      exact weak_vertical_det_step hp hn1 hγMin hγ_lo hγ_hi hτ hre hstep.1 hstep.2
        (hη_lo.trans hgk1.1) hgk.2.2.1 hgk.2.2.2 hgk1.2.2.1 hgk1.2.2.2
        hN1_n hN2_n hN3_n hN4_n X hprev.1 hprev.2
        (fun i ↦ by
          have h := hstepZ k hk_lt i
          simp only [BadStep_Z, Set.mem_ofPred_eq, not_and, not_lt] at h; exact h hprev)
        (fun i j hij ↦ by
          have h := hstepOff k hk_lt (i, j)
          simp only [BadStep_off, Set.mem_ofPred_eq, not_and, not_lt] at h; exact h hprev hij)
  have hA0 := weak_anchor_prob_bounds hn1 hq hγMax hγ_hi hτ hM_ge1 ν hmean hvar hmomM hw0_im hw0_hi
  have hGood_cm (k : ℕ) (hk : k < K) (X : Fin p → Fin n → ℂ) (hX : Good k X) :
      ∀ a b : Fin p,
        ‖linearizedResolvent (Matrix.of X) (w_g (k + 1)) (Sum.inl a) (Sum.inl b) -
          (if a = b then mpStieltjesScaled 1 γ (w_g (k + 1)) else 0)‖ ≤ c_m / 2 := by
    intro a b
    have hgk := hgrid.2.2.1 k hk.le
    have hgk1 := hgrid.2.2.1 (k + 1) hk
    have hstep := hgrid.2.2.2 k hk
    have hη1_inv : (n : ℝ)⁻¹ ≤ (w_g k).im := by
      calc (n : ℝ)⁻¹ = (n : ℝ) ^ (-(1 : ℝ)) := (Real.rpow_neg_one n).symm
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) + τ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [hτ.1])
        _ ≤ (w_g k).im := hη_lo.trans hgk.1
    have hη2_inv : (n : ℝ)⁻¹ ≤ (w_g (k + 1)).im := by
      calc (n : ℝ)⁻¹ = (n : ℝ) ^ (-(1 : ℝ)) := (Real.rpow_neg_one n).symm
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) + τ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [hτ.1])
        _ ≤ (w_g (k + 1)).im := hη_lo.trans hgk1.1
    have hdw : ‖w_g k - w_g (k + 1)‖ ≤ ((n : ℝ) ^ 4)⁻¹ := by
      have hre0 : (w_g k - w_g (k + 1)).re = 0 := by
        simp only [Complex.sub_re, w_g, mpVerticalGrid_re, sub_self]
      have hnorm : ‖w_g k - w_g (k + 1)‖ = |(w_g k).im - (w_g (k + 1)).im| := by
        rw [← Real.sqrt_sq_eq_abs, Complex.norm_def, Complex.normSq_apply, hre0]; simp [sq]
      rw [hnorm, abs_of_nonneg hstep.1]; exact hstep.2
    have hlip := vertical_step_entry_diff_le hn1 hW_ge1 hη1_inv hη2_inv hgk.2.2.2 hgk1.2.2.2
      hdw X a b (γ := γ)
    have hlip_small : (W ^ 2 + 1) * ((n : ℝ) ^ 2)⁻¹ ≤ (n : ℝ) ^ (-τ / 8) := by
      have hrew : ((n : ℝ) ^ 2)⁻¹ = (n : ℝ) ^ (-(2 - τ / 8)) * (n : ℝ) ^ (-τ / 8) := by
        rw [← Real.rpow_add hn_pos, show -(2 - τ / 8) + -τ / 8 = -(2 : ℝ) by ring,
          Real.rpow_neg hn_pos.le, Real.rpow_two]
      rw [hrew, ← mul_assoc]; nlinarith [Real.rpow_nonneg hn_pos.le (-τ / 8)]
    have htri := norm_add_le
      ((linearizedResolvent (Matrix.of X) (w_g (k + 1)) (Sum.inl a) (Sum.inl b) -
        (if a = b then mpStieltjesScaled 1 γ (w_g (k + 1)) else 0)) -
       (linearizedResolvent (Matrix.of X) (w_g k) (Sum.inl a) (Sum.inl b) -
        (if a = b then mpStieltjesScaled 1 γ (w_g k) else 0)))
      (linearizedResolvent (Matrix.of X) (w_g k) (Sum.inl a) (Sum.inl b) -
        (if a = b then mpStieltjesScaled 1 γ (w_g k) else 0))
    rw [sub_add_cancel] at htri
    have h2le : 2 * (n : ℝ) ^ (-τ / 8) ≤ c_coarse := by
      have h := hN1_n; rw [← neg_div, div_mul_eq_mul_div, div_le_one hc_coarse_pos] at h; exact h
    have hcc : c_coarse ≤ c_m / 2 := by
      dsimp only [c_coarse]; rw [mpCoarseThresh_def]
      linarith [min_le_left (c_m / 2) ((2 * C_m * γMax * W)⁻¹), hcm_pos]
    linarith [hX.1 a b]
  have hStep_prob (k : ℕ) (hk : k < K) :=
    weak_step_prob_bounds hn1 hq hγMin hγ_lo hγ_hi hτ hM_ge1 ν hmean hvar hmomM
      (hη_lo.trans (hgrid.2.2.1 (k + 1) hk).1) (hgrid.2.2.1 (k + 1) hk).2.2.1
      (hgrid.2.2.1 (k + 1) hk).2.2.2 (E := {Y | Good k Y}) (hGood_cm k hk)
  have hsub_all : {X : Fin p → Fin n → ℂ |
      ∀ k ≤ K, ∀ i j : Fin p,
        ‖linearizedResolvent (Matrix.of X) (w_g k) (Sum.inl i) (Sum.inl j) -
          (if i = j then mpStieltjesScaled 1 γ (w_g k) else 0)‖ ≤ (n : ℝ) ^ (-τ / 8)}ᶜ ⊆
      ((⋃ i ∈ (Finset.univ : Finset (Fin p)), Bad0_Z i) ∪
       (⋃ ij ∈ (Finset.univ : Finset (Fin p × Fin p)), Bad0_off ij)) ∪
      ((⋃ k ∈ Finset.range K, ⋃ i ∈ (Finset.univ : Finset (Fin p)), BadStep_Z k i) ∪
       (⋃ k ∈ Finset.range K,
         ⋃ ij ∈ (Finset.univ : Finset (Fin p × Fin p)), BadStep_off k ij)) := by
    intro X hX; by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, Finset.mem_range, true_and,
      exists_prop, not_or, not_exists, not_and] at hnot
    obtain ⟨⟨h0Z, h0off⟩, ⟨hstepZ, hstepOff⟩⟩ := hnot
    exact hX fun k hk ↦ (hdet_ind X h0Z h0off hstepZ hstepOff k hk).1
  have hK_le : (K : ℝ) ≤ (η_top + 2) * (n : ℝ) ^ 4 := by
    dsimp only [K]; rw [mpVerticalSteps_def]; push_cast
    have h1 : (Nat.ceil (η_top * (n : ℝ) ^ 4) : ℝ) ≤ η_top * (n : ℝ) ^ 4 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn_ge1
    linarith [show (η_top + 2) * (n : ℝ) ^ 4 = η_top * (n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 4 by ring]
  exact weak_union_bound_sum hp hn1 hγMax hγ_hi hτ htop_pos
    (by dsimp only [A₀, C_q]; positivity) (by dsimp only [B₀, C_lin]; positivity)
    (by dsimp only [A₁, C_q, C_V]; positivity) (by dsimp only [B₁, C_lin, C_W]; positivity)
    hK_le hq_exp hN6_n hsub_all hA0.1 hA0.2
    (fun k hk ↦ (hStep_prob k hk).1) (fun k hk ↦ (hStep_prob k hk).2)

end WeakLocalLaw

end ProbabilityTheory
