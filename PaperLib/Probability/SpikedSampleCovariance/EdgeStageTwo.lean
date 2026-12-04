module

public import PaperLib.Probability.SpikedSampleCovariance.EdgePowerBounds

/-!
# Stage 2 Uniform Edge Stieltjes Concentration and Bias Reduction

This module completes Stage 2 of the two-stage spectral-edge bootstrap:
`ProbabilityTheory.stage2_uniform_stieltjes_tail_bound` proves that for every `ε > 0`, there exists
`C_tail > 0` such that eventually for all `k`, the finite-`k` companion MP measure is supported in
`[0, b + ε / 4]` and uniformly on the edge strip `u ∈ [b + ε / 2, K + 1]`,
`v ∈ [(n k)^(-1/12), √7 * (n k)^(-1/12)]`,
`P {ω | (10000 * n * v)⁻¹ < ‖m_n(z) - m_k(z)‖} ≤ ENNReal.ofReal (C_tail * n^(-8/3))`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Stage 2 uniform edge Stieltjes tail bound -/

/-- **Stage 2 uniform edge Stieltjes tail bound**: for any `ε > 0`, with
`b := generalizedMPBulkEdge c H` and
`K := max (b + ε + 1) (32 * ((Nat.ceil c + 1 : ℕ) : ℝ) * (upperSupportEdge H + 1) + 1)`,
there exists `C_tail > 0` such that eventually for all `k`:
1. the finite-`k` companion MP measure is supported in `[0, b + ε / 4]`;
2. uniformly for all `u ∈ [b + ε / 2, K + 1]` and
   `v ∈ [(n k)^(-1/12), √7 * (n k)^(-1/12)]`,
   `P {ω | (10000 * (n k) * v)⁻¹ < ‖m_n(u + i v) - m_k(u + i v)‖} ≤`
   `ENNReal.ofReal (C_tail * (n k)^(-8/3))`. -/
theorem stage2_uniform_stieltjes_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    [∀ k, Nonempty (Fin (n k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hM₄ : 0 < M₄)
    {B : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hB_psd : ∀ k, (B k).PosSemidef)
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    (hB_norm_lim : Tendsto (fun k ↦ ‖B k‖) atTop (𝓝 (upperSupportEdge H)))
    (hB_spec : Tendsto (fun k ↦ (B k).spectralMeasure (hB_psd k).isHermitian)
      atTop (𝓝 (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)))
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄)
    {ε : ℝ} (hε : 0 < ε) :
    let b : ℝ := generalizedMPBulkEdge c H
    let K : ℝ := max (b + ε + 1)
      (32 * ((Nat.ceil c + 1 : ℕ) : ℝ) * (upperSupportEdge H + 1) + 1)
    ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ᶠ k in atTop,
        let c_k : ℝ := (p k : ℝ) / (n k : ℝ)
        let H_k : Measure ℝ := ((B k).spectralMeasure (hB_psd k).isHermitian : Measure ℝ)
        (generalizedCompanionMPMeasure c_k H_k).support ⊆ Icc 0 (b + ε / 4) ∧
        ∀ u ∈ Icc (b + ε / 2) (K + 1),
          ∀ v ∈ Icc ((n k : ℝ) ^ (-(1 : ℝ) / 12))
              (Real.sqrt 7 * (n k : ℝ) ^ (-(1 : ℝ) / 12)),
            let z : ℂ := (u : ℂ) + (v : ℂ) * I
            P {ω | (10000 * (n k : ℝ) * v)⁻¹ <
                ‖resolventTransform
                    ((Matrix.companionSampleCovariance (B k)
                      (stdTruncMatrix X P (p k) (n k) ω)).spectralMeasure
                      (Matrix.isHermitian_companionSampleCovariance (hB_psd k)
                        (stdTruncMatrix X P (p k) (n k) ω)) : Measure ℝ) z -
                  generalizedCompanionMPStieltjes c_k H_k z‖} ≤
              ENNReal.ofReal (C_tail * (n k : ℝ) ^ (-(8 : ℝ) / 3)) := by
  intro b K
  have hc : 0 < c := hS.aspectRatio_pos
  have hn_top : Tendsto n atTop atTop := hS.tendsto_sampleSize_atTop
  have hb_nn : 0 ≤ b := generalizedMPBulkEdge_nonneg hH hc.le
  set U : ℝ := upperSupportEdge H + 1
  have hU_pos : 0 < U := by linarith [hH.upperSupportEdge_nonneg]
  have hK_ge_b : b + ε + 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  set a₁ : ℝ := b + 3 * ε / 8
  set δ_gap : ℝ := ε / 8
  set a₂ : ℝ := b + ε / 2
  have ha₁_pos : 0 < a₁ := by dsimp only [a₁]; linarith
  have hδ_pos : 0 < δ_gap := by dsimp only [δ_gap]; positivity
  have ha₂_pos : 0 < a₂ := by dsimp only [a₂]; linarith
  have ha₁δ : a₁ + δ_gap = a₂ := by dsimp only [a₁, δ_gap, a₂]; ring
  -- Silverstein stability on `[b + ε/2, K + 1]`
  let c_seq : ℕ → ℝ := fun k ↦ (p k : ℝ) / (n k : ℝ)
  let H_seq : ℕ → Measure ℝ :=
    fun k ↦ ((B k).spectralMeasure (hB_psd k).isHermitian : Measure ℝ)
  have hc_pos : ∀ k, 0 < c_seq k := fun k ↦
    div_pos (Nat.cast_pos.mpr (hS.featureDim_pos k)) (Nat.cast_pos.mpr (hS.sampleSize_pos k))
  have hH_seq : ∀ k, IsCompactNonnegProbMeasure (H_seq k) := fun k ↦
    isCompactNonnegProbMeasure_spectralMeasure_posSemidef (hB_psd k)
  have hu_lim :
      Tendsto (fun k ↦ upperSupportEdge (H_seq k)) atTop (𝓝 (upperSupportEdge H)) := by
    simpa only [H_seq, upperSupportEdge_spectralMeasure_posSemidef (hB_psd _)] using hB_norm_lim
  obtain ⟨η, c_low, C_hi, v_max, gap, hη, hc_low, hC_hi, hv_max, hgap_silv, hev_silv⟩ :=
    eventually_outside_support_silverstein_bounds hc_pos hc hS.tendsto_aspectRatio
      hH_seq hH hB_spec hu_lim (ε := ε) (K := K + 1) hε (by linarith)
  -- Stage 1 eigenvalue count bound above `a₁ = b + 3ε/8`
  obtain ⟨C_N1, C_p, hC_N1, hC_p, hev_stage1⟩ :=
    stage1_eigCount_highProb_bound hS hM₄ hB_psd hH hB_norm_lim hB_spec hX hε
  -- Fixed `k`-independent constants
  set M4' : ℝ := 32 * M₄ + 32
  have hM4'_ge1 : 1 ≤ M4' := by dsimp only [M4']; linarith
  set Z_max : ℝ := K + 2
  have hZ_max_pos : 0 < Z_max := by dsimp only [Z_max]; linarith
  set c_hi : ℝ := c + 1
  have hc_hi_pos : 0 < c_hi := by dsimp only [c_hi]; linarith
  set C_res_num : ℝ :=
    Real.sqrt (4 * quadMomentConst 0 * M4' * c_hi) + (1 + 32 * burkholderEvenConst 1)
  have hC_res_num_pos : 0 < C_res_num := by
    have := burkholderEvenConst_pos 1; dsimp only [C_res_num]; positivity
  set C_res0 : ℝ := Z_max ^ 2 * U * C_res_num
  set C_Btr0 : ℝ := Z_max * U ^ 2 * C_res_num
  set C_bias0 : ℝ := (2 * C_hi / η) * C_res0
  set c_m : ℝ := min (1 / (2 * (U + 1))) (1 / (2 * (Z_max + 2 * c_hi * U)))
  have hc_m_pos : 0 < c_m := lt_min (by positivity) (by positivity)
  set gap_β : ℝ := (4 * (Z_max * (2 * C_hi)))⁻¹
  have hgap_β : 0 < gap_β := by dsimp only [gap_β]; positivity
  set M_R0 : ℝ := (a₂ * (gap / 2))⁻¹
  have hM_R0 : 0 < M_R0 := by dsimp only [M_R0]; positivity
  set C_F1 : ℝ := c_hi / δ_gap ^ 2 + C_N1
  set C_F2 : ℝ := c_hi / δ_gap ^ 4 + C_N1
  have hCF1_nn : 0 ≤ C_F1 := by dsimp only [C_F1]; positivity
  have hCF2_nn : 0 ≤ C_F2 := by dsimp only [C_F2]; positivity
  -- Stretched-exponential tail constant for `p_bad_y`
  set c_exp2 : ℝ := (gap_β / 2) ^ 2 / (4 * (U + 1) ^ 2)
  have hc_exp2 : 0 < c_exp2 := by dsimp only [c_exp2]; positivity
  obtain ⟨C_exp2, hC_exp2_pos, hC_exp2⟩ :=
    exists_exp_neg_rpow_le (α := (5 : ℝ) / 6) (β := 50) (c₀ := c_exp2) (by norm_num) hc_exp2
  set C_pby : ℝ := C_p + 4 * C_exp2
  have hCpby_nn : 0 ≤ C_pby := by dsimp only [C_pby]; positivity
  set C_32 : ℝ := stage2Mom32Const M4' U gap_β C_F1 C_F2 C_pby
  have hC_32_pos : 0 < C_32 :=
    stage2Mom32Const_pos (by linarith) hU_pos.le hgap_β hCF1_nn hCF2_nn hCpby_nn
  set C_V2 : ℝ := 2 * C_32 ^ ((1 : ℝ) / 16)
  have hCV2_nn : 0 ≤ C_V2 := by dsimp only [C_V2]; positivity
  set C_res2 : ℝ := stage2ResConst M4' U c_hi Z_max gap_β M_R0 C_F1 C_pby C_V2
  have hCres2_nn : 0 ≤ C_res2 :=
    stage2ResConst_nonneg (by linarith) hU_pos.le hc_hi_pos.le hZ_max_pos.le hgap_β hM_R0.le
      hCF1_nn hCpby_nn
  set C_bias2 : ℝ := (2 * C_hi / η) * C_res2
  have hCbias2_nn : 0 ≤ C_bias2 := by dsimp only [C_bias2]; positivity
  set C_tail : ℝ := (20000 * Real.sqrt 7) ^ 32 * C_32
  have hC_tail_pos : 0 < C_tail := by dsimp only [C_tail]; positivity
  refine ⟨C_tail, hC_tail_pos, ?_⟩
  -- Gather all `∀ᶠ k` conditions
  have hev_B : ∀ᶠ k in atTop, ‖B k‖ ≤ U :=
    (hB_norm_lim.eventually (Iio_mem_nhds (by dsimp only [U]; linarith))).mono fun _ h ↦ h.le
  have hev_c : ∀ᶠ k in atTop, c_seq k ≤ c_hi :=
    (hS.tendsto_aspectRatio.eventually (Iio_mem_nhds (by dsimp only [c_hi]; linarith))).mono
      fun _ h ↦ h.le
  have hev_var : ∀ᶠ k in atTop, 1 / 2 ≤ truncVar X P (n k) :=
    (tendsto_truncVar_one hX hS.sampleSize_pos hn_top).eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hev_mean : ∀ᶠ k in atTop, |truncMean X P (n k)| ≤ 1 := by
    filter_upwards [(tendsto_truncMean_zero hX hS.sampleSize_pos hn_top).eventually
      (Metric.ball_mem_nhds 0 zero_lt_one)] with k hk
    simpa [Real.dist_eq] using hk.le
  have hev_v_small : ∀ᶠ k in atTop,
      Real.sqrt 7 * (n k : ℝ) ^ (-(1 : ℝ) / 12) ≤ min 1 v_max := by
    have hpos : Real.sqrt 7 * 0 < min 1 v_max := by
      rw [mul_zero]; exact lt_min zero_lt_one hv_max
    have h := ((tendsto_rpow_neg_zero hn_top (show (0 : ℝ) < 1 / 12 by norm_num)).const_mul
      (Real.sqrt 7)).eventually (Iio_mem_nhds hpos)
    exact h.mono fun k hk ↦ by rw [show -(1 : ℝ) / 12 = -((1 : ℝ) / 12) by ring]; exact hk.le
  have hev_res0_half : ∀ᶠ k in atTop, C_res0 * (n k : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 / 2 := by
    have hpos : C_res0 * 0 < (1 / 2 : ℝ) := by rw [mul_zero]; norm_num
    have h := ((tendsto_rpow_neg_zero hn_top (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul
      C_res0).eventually (Iio_mem_nhds hpos)
    exact h.mono fun k hk ↦ by rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring]; exact hk.le
  have hev_res0_cm : ∀ᶠ k in atTop, C_res0 * (n k : ℝ) ^ (-(1 : ℝ) / 6) ≤ c_m / 2 := by
    have hpos : C_res0 * 0 < c_m / 2 := by rw [mul_zero]; exact half_pos hc_m_pos
    have h := ((tendsto_rpow_neg_zero hn_top (show (0 : ℝ) < 1 / 6 by norm_num)).const_mul
      C_res0).eventually (Iio_mem_nhds hpos)
    exact h.mono fun k hk ↦ by rw [show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring]; exact hk.le
  set δ_m0 : ℝ := min (c_low / 2) (min C_hi (gap / (2 * (U + 1))))
  have hδ_m0 : 0 < δ_m0 := lt_min (half_pos hc_low) (lt_min hC_hi (by positivity))
  have hev_bias0 : ∀ᶠ k in atTop, C_bias0 * (n k : ℝ) ^ (-(1 : ℝ) / 4) ≤ δ_m0 := by
    have hpos : C_bias0 * 0 < δ_m0 := by rw [mul_zero]; exact hδ_m0
    have h := ((tendsto_rpow_neg_zero hn_top (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul
      C_bias0).eventually (Iio_mem_nhds hpos)
    exact h.mono fun k hk ↦ by rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring]; exact hk.le
  have hev_gap1 : ∀ᶠ k in atTop,
      (C_res0 / (a₂ * (c_low / 2))) * (n k : ℝ) ^ (-(1 : ℝ) / 4) ≤ gap_β := by
    set C1 := C_res0 / (a₂ * (c_low / 2))
    have hpos : C1 * 0 < gap_β := by rw [mul_zero]; exact hgap_β
    have h := ((tendsto_rpow_neg_zero hn_top (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul
      C1).eventually (Iio_mem_nhds hpos)
    exact h.mono fun k hk ↦ by rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring]; exact hk.le
  have hev_gap2 : ∀ᶠ k in atTop, C_Btr0 * (n k : ℝ) ^ (-(1 : ℝ) / 4) ≤ gap_β := by
    have hpos : C_Btr0 * 0 < gap_β := by rw [mul_zero]; exact hgap_β
    have h := ((tendsto_rpow_neg_zero hn_top (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul
      C_Btr0).eventually (Iio_mem_nhds hpos)
    exact h.mono fun k hk ↦ by rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring]; exact hk.le
  have hev_step : ∀ᶠ k in atTop, U * (n k : ℝ) ^ (-(11 : ℝ) / 12) ≤ gap_β / 2 := by
    have hpos : U * 0 < gap_β / 2 := by rw [mul_zero]; exact half_pos hgap_β
    have h := ((tendsto_rpow_neg_zero hn_top (show (0 : ℝ) < 11 / 12 by norm_num)).const_mul
      U).eventually (Iio_mem_nhds hpos)
    exact h.mono fun k hk ↦ by rw [show -(11 : ℝ) / 12 = -((11 : ℝ) / 12) by ring]; exact hk.le
  have hev_res2_stab : ∀ᶠ k in atTop,
      C_res2 * (n k : ℝ) ^ (-(11 : ℝ) / 12) ≤ c_low / 4 := by
    have hpos : C_res2 * 0 < c_low / 4 := by rw [mul_zero]; positivity
    have h := ((tendsto_rpow_neg_zero hn_top (show (0 : ℝ) < 11 / 12 by norm_num)).const_mul
      C_res2).eventually (Iio_mem_nhds hpos)
    exact h.mono fun k hk ↦ by rw [show -(11 : ℝ) / 12 = -((11 : ℝ) / 12) by ring]; exact hk.le
  have hev_bias2_err : ∀ᶠ k in atTop,
      (20000 * Real.sqrt 7 * C_bias2) * (n k : ℝ) ^ (-(1 : ℝ) / 12) ≤ 1 := by
    set C2 := 20000 * Real.sqrt 7 * C_bias2
    have hpos : C2 * 0 < (1 : ℝ) := by rw [mul_zero]; norm_num
    have h := ((tendsto_rpow_neg_zero hn_top (show (0 : ℝ) < 1 / 12 by norm_num)).const_mul
      C2).eventually (Iio_mem_nhds hpos)
    exact h.mono fun k hk ↦ by rw [show -(1 : ℝ) / 12 = -((1 : ℝ) / 12) by ring]; exact hk.le
  filter_upwards [hev_silv, hev_stage1, hev_B, hev_c, hev_var, hev_mean, hev_v_small,
    hev_res0_half, hev_res0_cm, hev_bias0, hev_gap1, hev_gap2, hev_step, hev_res2_stab,
    hev_bias2_err] with k hsilv_k hst1_k hBk_U hck_le hvar_k hmean_k hv_small hres0_half hres0_cm
    hbias0_k hgap1_k hgap2_k hstep_k hres2_stab hbias2_err
  rcases hsilv_k with ⟨hsupp_k, hsilv_pts⟩
  refine ⟨hsupp_k, fun u hu v hv ↦ ?_⟩
  have hn_posN : 0 < n k := hS.sampleSize_pos k
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hn_posN
  have hn1 : (1 : ℝ) ≤ n k := by exact_mod_cast hn_posN
  set z : ℂ := (u : ℂ) + (v : ℂ) * I
  have hz_re : z.re = u := by simp [z]
  have hz_im : z.im = v := by simp [z]
  have hv_lb : (n k : ℝ) ^ (-(1 : ℝ) / 12) ≤ z.im := by rw [hz_im]; exact hv.1
  have hv_ub : v ≤ Real.sqrt 7 * (n k : ℝ) ^ (-(1 : ℝ) / 12) := hv.2
  have hv_pos : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hv.1
  have hz_im_pos : 0 < z.im := by rwa [hz_im]
  have hv_le1 : z.im ≤ 1 := by rw [hz_im]; exact hv_ub.trans (hv_small.trans (min_le_left _ _))
  have hv_vmax : v ≤ v_max := hv_ub.trans (hv_small.trans (min_le_right _ _))
  have hz_norm_le : ‖z‖ ≤ Z_max := by
    calc ‖z‖ ≤ ‖(u : ℂ)‖ + ‖(v : ℂ) * I‖ := norm_add_le _ _
      _ = |u| + |v| := by simp [Complex.norm_real]
      _ = u + v := by rw [abs_of_nonneg (by linarith [hu.1]), abs_of_pos hv_pos]
      _ ≤ (K + 1) + 1 := add_le_add hu.2 (by linarith [hv_le1, hz_im])
      _ = Z_max := by dsimp only [Z_max]; ring
  have hz_norm_ge : a₂ ≤ ‖z‖ := by
    calc a₂ ≤ z.re := by rw [hz_re]; exact hu.1
      _ ≤ ‖z‖ := Complex.re_le_norm z
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le ha₂_pos hz_norm_ge)
  -- Standardized truncated matrix properties
  set Zk : Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ := stdTruncMatrix X P (p k) (n k)
  have hZk : IsStandardizedFourthMomentMatrix Zk P M4' :=
    isStandardizedFourthMomentMatrix_stdTruncMatrix hX hn_posN hvar_k hmean_k
  have hL1 : 1 ≤ truncLevel (n k) := truncLevel_ge_one hn_posN
  have hBent_ge1 : 1 ≤ 4 * truncLevel (n k) := by linarith
  have hZk_bdd : ∀ ω i j, |Zk ω i j| ≤ 4 * (n k : ℝ) ^ ((11 : ℝ) / 40) := fun ω i j ↦ by
    simpa [Zk, stdTruncMatrix_apply, truncLevel_def] using
      abs_stdTruncEntry_le hn_posN hvar_k (hmean_k.trans hL1) (X ω (i.val, j.val))
  set m : Ω → ℂ := fun ω ↦ resolventTransform
    ((Matrix.companionSampleCovariance (B k) (Zk ω)).spectralMeasure
      (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Zk ω)) : Measure ℝ) z
  set mbar : ℂ := ∫ ω, m ω ∂P
  set mk : ℂ := generalizedCompanionMPStieltjes (c_seq k) (H_seq k) z
  have hsilv_z := hsilv_pts u hu v ⟨hv_pos, hv_vmax⟩
  rcases hsilv_z with ⟨hstab_k, hmk_lo, hmk_hi, hmk_gap, _⟩
  -- Stage-0 residual and bias bounds at height `v ≥ n^(-1/12)`
  have hR_factor_le :
      Real.sqrt (4 * quadMomentConst 0 * M4' * c_seq k) / (Real.sqrt (n k : ℝ) * z.im) +
        (1 + 32 * burkholderEvenConst 1) / ((n k : ℝ) * z.im) ≤
      C_res_num / (Real.sqrt (n k : ℝ) * z.im) := by
    have hsq_le : Real.sqrt (4 * quadMomentConst 0 * M4' * c_seq k) ≤
        Real.sqrt (4 * quadMomentConst 0 * M4' * c_hi) := by
      have := (quadMomentConst_pos 0).le; gcongr
    have hsq_n : Real.sqrt (n k : ℝ) ≤ (n k : ℝ) := by
      calc Real.sqrt (n k : ℝ) = (n k : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
        _ ≤ (n k : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = (n k : ℝ) := Real.rpow_one _
    have h2 : (1 + 32 * burkholderEvenConst 1) / ((n k : ℝ) * z.im) ≤
        (1 + 32 * burkholderEvenConst 1) / (Real.sqrt (n k : ℝ) * z.im) := by
      have := burkholderEvenConst_pos 1; gcongr
    have h1 : Real.sqrt (4 * quadMomentConst 0 * M4' * c_seq k) /
        (Real.sqrt (n k : ℝ) * z.im) ≤
        Real.sqrt (4 * quadMomentConst 0 * M4' * c_hi) / (Real.sqrt (n k : ℝ) * z.im) := by
      gcongr
    dsimp only [C_res_num]; rw [add_div (Real.sqrt _)]; exact add_le_add h1 h2
  have hinv_sv3 : (Real.sqrt (n k : ℝ) * z.im ^ 3)⁻¹ ≤ (n k : ℝ) ^ (-(1 : ℝ) / 4) := by
    have hv3 : (n k : ℝ) ^ (-(1 : ℝ) / 4) ≤ z.im ^ 3 := by
      have h := pow_le_pow_left₀ (Real.rpow_pos_of_pos hn_pos _).le hv_lb 3
      rw [← Real.rpow_natCast ((n k : ℝ) ^ (-(1 : ℝ) / 12)) 3, ← Real.rpow_mul hn_pos.le] at h
      exact (by congr 1; norm_num :
        (n k : ℝ) ^ (-(1 : ℝ) / 4) = (n k : ℝ) ^ (-(1 : ℝ) / 12 * (3 : ℕ))).trans_le h
    have hprod : (n k : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (n k : ℝ) * z.im ^ 3 := by
      calc (n k : ℝ) ^ ((1 : ℝ) / 4)
          = (n k : ℝ) ^ ((1 : ℝ) / 2) * (n k : ℝ) ^ (-(1 : ℝ) / 4) := by
              rw [← Real.rpow_add hn_pos]; congr 1; norm_num
        _ = Real.sqrt (n k : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 4) := by rw [← Real.sqrt_eq_rpow]
        _ ≤ Real.sqrt (n k : ℝ) * z.im ^ 3 := mul_le_mul_of_nonneg_left hv3 (Real.sqrt_nonneg _)
    calc (Real.sqrt (n k : ℝ) * z.im ^ 3)⁻¹
        ≤ ((n k : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hprod
      _ = (n k : ℝ) ^ (-(1 : ℝ) / 4) := by rw [← Real.rpow_neg hn_pos.le]; congr 1; norm_num
  set R_bd0 : ℝ := (‖z‖ ^ 2 / z.im ^ 2) * ‖B k‖ *
    (Real.sqrt (4 * quadMomentConst 0 * M4' * c_seq k) / (Real.sqrt (n k : ℝ) * z.im) +
      (1 + 32 * burkholderEvenConst 1) / ((n k : ℝ) * z.im))
  have hR_bd0_le : R_bd0 ≤ C_res0 * (n k : ℝ) ^ (-(1 : ℝ) / 4) := by
    have hb1 := (burkholderEvenConst_pos 1).le
    calc R_bd0
        ≤ (Z_max ^ 2 / z.im ^ 2) * U * (C_res_num / (Real.sqrt (n k : ℝ) * z.im)) := by
          refine mul_le_mul (mul_le_mul (by gcongr) hBk_U (norm_nonneg _) (by positivity))
            hR_factor_le (by positivity) (by positivity)
      _ = C_res0 * (Real.sqrt (n k : ℝ) * z.im ^ 3)⁻¹ := by
          dsimp only [C_res0]; field_simp [hz_im_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
      _ ≤ C_res0 * (n k : ℝ) ^ (-(1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hinv_sv3 (by positivity)
  have hR_bd0_cm : R_bd0 ≤ (z.im / 2) * c_m := by
    have h1 : R_bd0 / z.im ≤ c_m / 2 := by
      have hvinv : z.im⁻¹ ≤ (n k : ℝ) ^ ((1 : ℝ) / 12) := by
        calc z.im⁻¹ ≤ ((n k : ℝ) ^ (-(1 : ℝ) / 12))⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hv_lb
          _ = (n k : ℝ) ^ ((1 : ℝ) / 12) := by rw [← Real.rpow_neg hn_pos.le]; congr 1; norm_num
      calc R_bd0 / z.im = R_bd0 * z.im⁻¹ := div_eq_mul_inv _ _
        _ ≤ (C_res0 * (n k : ℝ) ^ (-(1 : ℝ) / 4)) * (n k : ℝ) ^ ((1 : ℝ) / 12) :=
            mul_le_mul hR_bd0_le hvinv (by positivity) (by positivity)
        _ = C_res0 * ((n k : ℝ) ^ (-(1 : ℝ) / 4) * (n k : ℝ) ^ ((1 : ℝ) / 12)) := by ring
        _ = C_res0 * (n k : ℝ) ^ (-(1 : ℝ) / 6) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
        _ ≤ c_m / 2 := hres0_cm
    have h2 := (div_le_iff₀ hz_im_pos).mp h1
    linarith only [h2]
  have hmbar_sub_mk0 : ‖mbar - mk‖ ≤ δ_m0 := by
    have h0 := stage0_mean_bias_le_of_residual_le (hB_psd k) hZk hZk_bdd hBent_ge1 hM4'_ge1
      hz_im_pos hU_pos.le hBk_U hck_le hz_norm_le hη hC_hi hstab_k hmk_hi
      (le_min (hR_bd0_le.trans hres0_half) hR_bd0_cm)
    refine h0.trans ?_
    calc (2 * C_hi / η) * R_bd0
        ≤ (2 * C_hi / η) * (C_res0 * (n k : ℝ) ^ (-(1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hR_bd0_le (by positivity)
      _ = C_bias0 * (n k : ℝ) ^ (-(1 : ℝ) / 4) := by dsimp only [C_bias0]; ring
      _ ≤ δ_m0 := hbias0_k
  -- Deduce `‖mbar‖ ∈ [c_low / 2, 2 * C_hi]`, `‖1 + t * mbar‖ ≥ gap / 2`, `‖R₀‖ ≤ M_R0`, `hmean_tD`
  have hmbar_lo : c_low / 2 ≤ ‖mbar‖ := by
    have htri := norm_sub_norm_le mk (-(mbar - mk))
    have heq : mk - -(mbar - mk) = mbar := by ring
    rw [heq, norm_neg] at htri
    linarith only [hmk_lo, hmbar_sub_mk0.trans (min_le_left _ _), htri]
  have hmbar_hi : ‖mbar‖ ≤ 2 * C_hi := by
    have htri := norm_add_le mk (mbar - mk)
    rw [add_sub_cancel] at htri
    linarith only [hmk_hi, hmbar_sub_mk0.trans ((min_le_right _ _).trans (min_le_left _ _)), htri]
  have hmbar_ne : mbar ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hc_low) hmbar_lo)
  have hmbar_gap : ∀ t ∈ Icc (0 : ℝ) ‖B k‖, gap / 2 ≤ ‖1 + (t : ℂ) * mbar‖ := by
    intro t ht
    have ht_supp : t ∈ Icc (0 : ℝ) (upperSupportEdge (H_seq k)) := by
      rwa [upperSupportEdge_spectralMeasure_posSemidef (hB_psd k)]
    have hmk_g := hmk_gap t ht_supp
    have hdiff : ‖(t : ℂ) * (mbar - mk)‖ ≤ gap / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have h1 : t ≤ U + 1 := ht.2.trans (by linarith only [hBk_U])
      have h2 := hmbar_sub_mk0.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc t * ‖mbar - mk‖ ≤ (U + 1) * (gap / (2 * (U + 1))) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = gap / 2 := by field_simp [(show (0 : ℝ) < U + 1 by linarith only [hU_pos]).ne']
    have htri := norm_sub_norm_le (1 + (t : ℂ) * mk) (-((t : ℂ) * (mbar - mk)))
    have heq : 1 + (t : ℂ) * mk - -((t : ℂ) * (mbar - mk)) = 1 + (t : ℂ) * mbar := by ring
    rw [heq, norm_neg] at htri; linarith only [hmk_g, hdiff, htri]
  have ⟨hinv_R0, hR0_le⟩ :=
    isUnit_and_l2_opNorm_silversteinApproxInv_of_gap (hB_psd k) hz_ne (half_pos hgap_silv) hmbar_gap
  have hR0_norm : ‖silversteinApproxInv (B k) z mbar‖ ≤ M_R0 :=
    hR0_le.trans (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hz_norm_ge (by positivity)))
  have hmean_tD : 2 * gap_β ≤
      ‖1 + ((n k : ℂ)⁻¹) *
        ∫ ω, (gramRes (scaledSqrtMul (B k) (Zk ω)) z * (B k).map Complex.ofReal).trace ∂P‖ := by
    have hid :=
      one_add_trace_silversteinApproxInv_mul_B_eq (n := n k) (hB_psd k) hz_im_pos.ne' hmbar_ne
        hinv_R0
    have hΔ0 := silverstein_stage0_residual_bound (hB_psd k) hZk hZk_bdd hBent_ge1 hM4'_ge1
      hz_im_pos
    have hBtr := silverstein_stage0_B_trace_bound (hB_psd k) hZk hZk_bdd hBent_ge1 hM4'_ge1
      hz_im_pos
    dsimp only at hΔ0 hBtr
    have hmain : 4 * gap_β ≤ ‖-(z * mbar)⁻¹‖ := by
      rw [norm_neg, norm_inv, norm_mul]
      calc 4 * gap_β = (Z_max * (2 * C_hi))⁻¹ := by
            dsimp only [gap_β]; field_simp [(by positivity : 0 < Z_max * (2 * C_hi)).ne']
        _ ≤ (‖z‖ * ‖mbar‖)⁻¹ := inv_anti₀ (mul_pos (norm_pos_iff.mpr hz_ne)
            (norm_pos_iff.mpr hmbar_ne)) (mul_le_mul hz_norm_le hmbar_hi (norm_nonneg _)
            hZ_max_pos.le)
    have herr1 : ‖(1 + z * mbar - (((p k : ℝ) / (n k : ℝ) : ℝ) : ℂ) * mbar *
          ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * mbar) ∂H_seq k) / (z * mbar)‖ ≤ gap_β := by
      rw [norm_div, norm_mul]
      calc ‖1 + z * mbar - (((p k : ℝ) / (n k : ℝ) : ℝ) : ℂ) * mbar *
              ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * mbar) ∂H_seq k‖ / (‖z‖ * ‖mbar‖)
          ≤ (C_res0 * (n k : ℝ) ^ (-(1 : ℝ) / 4)) / (a₂ * (c_low / 2)) :=
            div_le_div₀ (by positivity) (hΔ0.trans hR_bd0_le) (by positivity)
              (mul_le_mul hz_norm_ge hmbar_lo (by positivity) (norm_nonneg z))
        _ = (C_res0 / (a₂ * (c_low / 2))) * (n k : ℝ) ^ (-(1 : ℝ) / 4) := by ring
        _ ≤ gap_β := hgap1_k
    have herr2 : ‖((n k : ℂ)⁻¹) * (silversteinApproxInv (B k) z mbar *
            (B k).map Complex.ofReal).trace -
          ((n k : ℂ)⁻¹) * ∫ ω, (gramRes (scaledSqrtMul (B k) (Zk ω)) z *
            (B k).map Complex.ofReal).trace ∂P‖ ≤ gap_β := by
      have hb1 := (burkholderEvenConst_pos 1).le
      refine hBtr.trans ?_
      calc (‖z‖ / z.im ^ 2) * ‖B k‖ ^ 2 *
              (Real.sqrt (4 * quadMomentConst 0 * M4' * c_seq k) /
                  (Real.sqrt (n k : ℝ) * z.im) +
                (1 + 32 * burkholderEvenConst 1) / ((n k : ℝ) * z.im))
          ≤ (Z_max / z.im ^ 2) * U ^ 2 * (C_res_num / (Real.sqrt (n k : ℝ) * z.im)) := by
            refine mul_le_mul (mul_le_mul (by gcongr) (pow_le_pow_left₀ (norm_nonneg _) hBk_U 2)
              (sq_nonneg _) (by positivity)) hR_factor_le (by positivity) (by positivity)
        _ = C_Btr0 * (Real.sqrt (n k : ℝ) * z.im ^ 3)⁻¹ := by
            dsimp only [C_Btr0]; field_simp [hz_im_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
        _ ≤ C_Btr0 * (n k : ℝ) ^ (-(1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hinv_sv3 (by positivity)
        _ ≤ gap_β := hgap2_k
    set A1 := -(z * mbar)⁻¹
    set E1 := (1 + z * mbar - (((p k : ℝ) / (n k : ℝ) : ℝ) : ℂ) * mbar *
      ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * mbar) ∂H_seq k) / (z * mbar)
    set E2 := ((n k : ℂ)⁻¹) * (silversteinApproxInv (B k) z mbar *
        (B k).map Complex.ofReal).trace -
      ((n k : ℂ)⁻¹) * ∫ ω, (gramRes (scaledSqrtMul (B k) (Zk ω)) z *
        (B k).map Complex.ofReal).trace ∂P
    have hsub_tr : 1 + ((n k : ℂ)⁻¹) * ∫ ω, (gramRes (scaledSqrtMul (B k) (Zk ω)) z *
        (B k).map Complex.ofReal).trace ∂P =
        (1 + ((n k : ℂ)⁻¹) * (silversteinApproxInv (B k) z mbar *
          (B k).map Complex.ofReal).trace) - E2 := by
      dsimp only [E2]; ring
    have hid' : 1 + ((n k : ℂ)⁻¹) * (silversteinApproxInv (B k) z mbar *
        (B k).map Complex.ofReal).trace = A1 + E1 := hid
    rw [hsub_tr, hid', add_sub_assoc]
    have htri1 := norm_sub_norm_le A1 (-(E1 - E2))
    rw [sub_neg_eq_add, norm_neg (E1 - E2)] at htri1
    have htri2 := norm_sub_le E1 E2
    linarith only [hmain, herr1, herr2, htri1, htri2]
  -- Verify remaining Stage-2 inputs (`hstep_tD`, `hF1_le`, `hF2_le`, `hpby_le`)
  have hstep_tD : U / ((n k : ℝ) * z.im) ≤ gap_β / 2 := by
    have hinv : ((n k : ℝ) * z.im)⁻¹ ≤ (n k : ℝ) ^ (-(11 : ℝ) / 12) := by
      have hvinv : z.im⁻¹ ≤ (n k : ℝ) ^ ((1 : ℝ) / 12) := by
        calc z.im⁻¹ ≤ ((n k : ℝ) ^ (-(1 : ℝ) / 12))⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hv_lb
          _ = (n k : ℝ) ^ ((1 : ℝ) / 12) := by rw [← Real.rpow_neg hn_pos.le]; congr 1; norm_num
      rw [mul_inv]
      calc (n k : ℝ)⁻¹ * z.im⁻¹ ≤ (n k : ℝ)⁻¹ * (n k : ℝ) ^ ((1 : ℝ) / 12) :=
            mul_le_mul_of_nonneg_left hvinv (by positivity)
        _ = (n k : ℝ) ^ (-(11 : ℝ) / 12) := by
            rw [← Real.rpow_neg_one (n k : ℝ), ← Real.rpow_add hn_pos]; congr 1; norm_num
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hinv hU_pos.le).trans hstep_k
  have hp_le : (p k : ℝ) ≤ c_hi * (n k : ℝ) := (div_le_iff₀ hn_pos).mp hck_le
  set N₁ : ℝ := C_N1 * (n k : ℝ) ^ ((13 : ℝ) / 20)
  set p₁ : ℝ := C_p * ((n k : ℝ) ^ 50)⁻¹
  have hF1_le : (p k : ℝ) / δ_gap ^ 2 + N₁ / z.im ^ 2 ≤ C_F1 * (n k : ℝ) := by
    have h1 : (p k : ℝ) / δ_gap ^ 2 ≤ (c_hi / δ_gap ^ 2) * (n k : ℝ) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hp_le (sq_nonneg _)
    have h2 : N₁ / z.im ^ 2 ≤ C_N1 * (n k : ℝ) := by
      have hv2 : (z.im ^ 2)⁻¹ ≤ (n k : ℝ) ^ ((1 : ℝ) / 6) := by
        have h := pow_le_pow_left₀ (Real.rpow_pos_of_pos hn_pos _).le hv_lb 2
        rw [← Real.rpow_natCast ((n k : ℝ) ^ (-(1 : ℝ) / 12)) 2,
          ← Real.rpow_mul hn_pos.le] at h
        calc (z.im ^ 2)⁻¹ ≤ ((n k : ℝ) ^ (-(1 : ℝ) / 12 * (2 : ℕ)))⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) h
          _ = (n k : ℝ) ^ ((1 : ℝ) / 6) := by rw [← Real.rpow_neg hn_pos.le]; congr 1; norm_num
      rw [div_eq_mul_inv]
      calc C_N1 * (n k : ℝ) ^ ((13 : ℝ) / 20) * (z.im ^ 2)⁻¹
          ≤ C_N1 * (n k : ℝ) ^ ((13 : ℝ) / 20) * (n k : ℝ) ^ ((1 : ℝ) / 6) :=
            mul_le_mul_of_nonneg_left hv2 (by positivity)
        _ = C_N1 * ((n k : ℝ) ^ ((13 : ℝ) / 20) * (n k : ℝ) ^ ((1 : ℝ) / 6)) := by ring
        _ = C_N1 * (n k : ℝ) ^ ((49 : ℝ) / 60) := by rw [← Real.rpow_add hn_pos]; congr 2; norm_num
        _ ≤ C_N1 * (n k : ℝ) ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
              hC_N1.le
        _ = C_N1 * (n k : ℝ) := by rw [Real.rpow_one]
    exact (add_le_add h1 h2).trans_eq (add_mul _ _ _).symm
  have hF2_le : (p k : ℝ) / δ_gap ^ 4 + N₁ / z.im ^ 4 ≤ C_F2 * (n k : ℝ) := by
    have h1 : (p k : ℝ) / δ_gap ^ 4 ≤ (c_hi / δ_gap ^ 4) * (n k : ℝ) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hp_le (by positivity)
    have h2 : N₁ / z.im ^ 4 ≤ C_N1 * (n k : ℝ) := by
      have hv4 : (z.im ^ 4)⁻¹ ≤ (n k : ℝ) ^ ((1 : ℝ) / 3) := by
        have h := pow_le_pow_left₀ (Real.rpow_pos_of_pos hn_pos _).le hv_lb 4
        rw [← Real.rpow_natCast ((n k : ℝ) ^ (-(1 : ℝ) / 12)) 4,
          ← Real.rpow_mul hn_pos.le] at h
        calc (z.im ^ 4)⁻¹ ≤ ((n k : ℝ) ^ (-(1 : ℝ) / 12 * (4 : ℕ)))⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) h
          _ = (n k : ℝ) ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_neg hn_pos.le]; congr 1; norm_num
      rw [div_eq_mul_inv]
      calc C_N1 * (n k : ℝ) ^ ((13 : ℝ) / 20) * (z.im ^ 4)⁻¹
          ≤ C_N1 * (n k : ℝ) ^ ((13 : ℝ) / 20) * (n k : ℝ) ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left hv4 (by positivity)
        _ = C_N1 * ((n k : ℝ) ^ ((13 : ℝ) / 20) * (n k : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ = C_N1 * (n k : ℝ) ^ ((59 : ℝ) / 60) := by rw [← Real.rpow_add hn_pos]; congr 2; norm_num
        _ ≤ C_N1 * (n k : ℝ) ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
              hC_N1.le
        _ = C_N1 * (n k : ℝ) := by rw [Real.rpow_one]
    exact (add_le_add h1 h2).trans_eq (add_mul _ _ _).symm
  have hpby_le : p₁ + 4 * Real.exp (-(n k : ℝ) * z.im ^ 2 * (gap_β / 2) ^ 2 / (4 * (U + 1) ^ 2)) ≤
      C_pby * (n k : ℝ) ^ (-(50 : ℝ)) := by
    have hp1_eq : p₁ = C_p * (n k : ℝ) ^ (-(50 : ℝ)) := by
      dsimp only [p₁]; rw [Real.rpow_neg hn_pos.le, ← Real.rpow_natCast (n k : ℝ) 50]; norm_num
    have hexp : Real.exp (-(n k : ℝ) * z.im ^ 2 * (gap_β / 2) ^ 2 / (4 * (U + 1) ^ 2)) ≤
        C_exp2 * (n k : ℝ) ^ (-(50 : ℝ)) := by
      have hnv2 : (n k : ℝ) ^ ((5 : ℝ) / 6) ≤ (n k : ℝ) * z.im ^ 2 := by
        have h := pow_le_pow_left₀ (Real.rpow_pos_of_pos hn_pos _).le hv_lb 2
        rw [← Real.rpow_natCast ((n k : ℝ) ^ (-(1 : ℝ) / 12)) 2,
          ← Real.rpow_mul hn_pos.le] at h
        calc (n k : ℝ) ^ ((5 : ℝ) / 6)
            = (n k : ℝ) ^ (1 : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 12 * (2 : ℕ)) := by
                rw [← Real.rpow_add hn_pos]; congr 1; norm_num
          _ = (n k : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 12 * (2 : ℕ)) := by rw [Real.rpow_one]
          _ ≤ (n k : ℝ) * z.im ^ 2 := mul_le_mul_of_nonneg_left h hn_pos.le
      have harg : c_exp2 * (n k : ℝ) ^ ((5 : ℝ) / 6) ≤
          (n k : ℝ) * z.im ^ 2 * (gap_β / 2) ^ 2 / (4 * (U + 1) ^ 2) := by
        calc c_exp2 * (n k : ℝ) ^ ((5 : ℝ) / 6)
            ≤ c_exp2 * ((n k : ℝ) * z.im ^ 2) := mul_le_mul_of_nonneg_left hnv2 hc_exp2.le
          _ = (n k : ℝ) * z.im ^ 2 * (gap_β / 2) ^ 2 / (4 * (U + 1) ^ 2) := by
              dsimp only [c_exp2]; ring
      calc Real.exp (-(n k : ℝ) * z.im ^ 2 * (gap_β / 2) ^ 2 / (4 * (U + 1) ^ 2))
          = Real.exp (-((n k : ℝ) * z.im ^ 2 * (gap_β / 2) ^ 2 / (4 * (U + 1) ^ 2))) := by
              ring_nf
        _ ≤ Real.exp (-(c_exp2 * (n k : ℝ) ^ ((5 : ℝ) / 6))) :=
            Real.exp_le_exp.mpr (neg_le_neg harg)
        _ ≤ C_exp2 * (n k : ℝ) ^ (-(50 : ℝ)) := hC_exp2 (n k : ℝ) hn1
    rw [hp1_eq]
    have h4 : 4 * Real.exp (-(n k : ℝ) * z.im ^ 2 * (gap_β / 2) ^ 2 / (4 * (U + 1) ^ 2)) ≤
        4 * C_exp2 * (n k : ℝ) ^ (-(50 : ℝ)) :=
      (mul_le_mul_of_nonneg_left hexp (by norm_num)).trans_eq (mul_assoc _ _ _).symm
    exact (add_le_add le_rfl h4).trans_eq (add_mul _ _ _).symm
  -- Stage 2: 32nd central moment bound -> 2nd moment bound -> Silverstein bias bound -> Markov
  have hre_ge : a₁ + δ_gap ≤ z.re := by rw [ha₁δ, hz_re]; exact hu.1
  have hm32 : ∫ ω, ‖m ω - mbar‖ ^ 32 ∂P ≤ C_32 * (n k : ℝ) ^ (-(32 : ℝ)) :=
    stage2_pointwise_moment32_le (hB_psd k) hZk hZk_bdd hM4'_ge1 hz_im_pos hv_lb hBk_U ha₁_pos
      hδ_pos hre_ge (by positivity) (by positivity) hgap_β hCF1_nn hCpby_nn hF1_le hF2_le
      hpby_le hst1_k hmean_tD hstep_tD
  have hm_int := integrable_resolventTransform_companionSampleCovariance (hB_psd k)
    hZk.aemeasurable_entry hz_im_pos.ne'
  have hm_bdd (ω : Ω) : ‖m ω - mbar‖ ≤ z.im⁻¹ + ‖mbar‖ :=
    (norm_sub_le _ _).trans (add_le_add (by
      simpa [m, abs_of_pos hz_im_pos] using Matrix.norm_resolventTransform_spectralMeasure_real_le
        (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Zk ω)) hz_im_pos.ne') le_rfl)
  have hm_L2 : ∫ ω, ‖m ω - mbar‖ ^ 2 ∂P ≤ C_V2 * (n k : ℝ) ^ (-(2 : ℝ)) := by
    have h2 := integral_sq_le_of_integral_pow32_le
      (hm_int.aestronglyMeasurable.aemeasurable.sub aemeasurable_const) hm_bdd
      (mul_pos hC_32_pos (Real.rpow_pos_of_pos hn_pos _)) hm32
    refine h2.trans_eq ?_
    rw [Real.mul_rpow hC_32_pos.le (Real.rpow_pos_of_pos hn_pos _).le,
      ← Real.rpow_mul hn_pos.le]
    dsimp only [C_V2]; rw [← mul_assoc]; congr 2; norm_num
  have hΔ2_le := stage2_pointwise_residual_le (hB_psd k) hZk hZk_bdd hM4'_ge1 hz_im_pos hv_lb
    hBk_U hck_le hz_norm_le ha₁_pos hδ_pos hre_ge (by positivity) (by positivity) hgap_β
    hM_R0.le hCF1_nn hCpby_nn hCV2_nn hF1_le hpby_le hst1_k hmean_tD hstep_tD hR0_norm hm_L2
  have hΔ2_stab : ‖1 + z * mbar - (((p k : ℝ) / (n k : ℝ) : ℝ) : ℂ) * mbar *
        ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * mbar) ∂H_seq k‖ ≤ (z.im / 2) * ‖mbar‖ := by
    have h1 : C_res2 * (n k : ℝ)⁻¹ / z.im ≤ c_low / 4 := by
      have hvinv : z.im⁻¹ ≤ (n k : ℝ) ^ ((1 : ℝ) / 12) := by
        calc z.im⁻¹ ≤ ((n k : ℝ) ^ (-(1 : ℝ) / 12))⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hv_lb
          _ = (n k : ℝ) ^ ((1 : ℝ) / 12) := by rw [← Real.rpow_neg hn_pos.le]; congr 1; norm_num
      rw [div_eq_mul_inv]
      calc C_res2 * (n k : ℝ)⁻¹ * z.im⁻¹
          ≤ C_res2 * (n k : ℝ)⁻¹ * (n k : ℝ) ^ ((1 : ℝ) / 12) :=
            mul_le_mul_of_nonneg_left hvinv (by positivity)
        _ = C_res2 * ((n k : ℝ) ^ (-(1 : ℝ)) * (n k : ℝ) ^ ((1 : ℝ) / 12)) := by
            rw [Real.rpow_neg_one, mul_assoc]
        _ = C_res2 * (n k : ℝ) ^ (-(11 : ℝ) / 12) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
        _ ≤ c_low / 4 := hres2_stab
    have h2 : C_res2 * (n k : ℝ)⁻¹ ≤ (z.im / 2) * (c_low / 2) := by
      have h' := (div_le_iff₀ hz_im_pos).mp h1
      linarith only [h']
    exact (hΔ2_le.trans h2).trans (mul_le_mul_of_nonneg_left hmbar_lo (by positivity))
  have hmbar_im : 0 < mbar.im :=
    (mean_companionStieltjes_props (hB_psd k) hZk.aemeasurable_entry hz_im_pos).2.1
  have hmbar_sub_mk2 : ‖mbar - mk‖ ≤ (20000 * (n k : ℝ) * v)⁻¹ := by
    have hdiff := norm_sub_generalizedCompanionMPStieltjes_le_of_mul_eq (hc_pos k).le (hH_seq k)
      hz_im_pos hmbar_im rfl hΔ2_stab
    have hcoef : 2 * ‖mk‖ / (1 - silversteinStabFactor (c_seq k) (H_seq k) (-mk⁻¹)) ≤
        2 * C_hi / η :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hmk_hi (by norm_num)) hη hstab_k
    have hbd : ‖mbar - mk‖ ≤ C_bias2 * (n k : ℝ)⁻¹ :=
      hdiff.trans ((mul_le_mul hcoef hΔ2_le (norm_nonneg _) (by positivity)).trans_eq
        (by dsimp only [C_bias2]; rw [mul_assoc]))
    refine hbd.trans ?_
    rw [← one_div (20000 * (n k : ℝ) * v), le_div_iff₀ (by positivity)]
    have hcancel : C_bias2 * (n k : ℝ)⁻¹ * (20000 * (n k : ℝ) * v) = 20000 * C_bias2 * v := by
      have h (a x y : ℝ) (hx : x ≠ 0) : a * x⁻¹ * (20000 * x * y) = 20000 * a * y := by
        field_simp [hx]
      exact h C_bias2 (n k : ℝ) v hn_pos.ne'
    calc C_bias2 * (n k : ℝ)⁻¹ * (20000 * (n k : ℝ) * v)
        = 20000 * C_bias2 * v := hcancel
      _ ≤ 20000 * C_bias2 * (Real.sqrt 7 * (n k : ℝ) ^ (-(1 : ℝ) / 12)) :=
          mul_le_mul_of_nonneg_left hv_ub (by positivity)
      _ = (20000 * Real.sqrt 7 * C_bias2) * (n k : ℝ) ^ (-(1 : ℝ) / 12) := by
          rw [← mul_assoc, mul_right_comm 20000 C_bias2 (Real.sqrt 7)]
      _ ≤ 1 := hbias2_err
  -- Markov on the 32nd central moment
  set thr : ℝ := (20000 * (n k : ℝ) * v)⁻¹
  have hthr_pos : 0 < thr := by dsimp only [thr]; positivity
  let S : Set Ω := {ω | thr ^ 32 ≤ ‖m ω - mbar‖ ^ 32}
  have hsub : {ω | (10000 * (n k : ℝ) * v)⁻¹ < ‖m ω - mk‖} ⊆ S := by
    intro ω hω
    have hω' : (10000 * (n k : ℝ) * v)⁻¹ < ‖m ω - mk‖ := hω
    change thr ^ 32 ≤ ‖m ω - mbar‖ ^ 32
    have htri : ‖m ω - mk‖ ≤ ‖m ω - mbar‖ + ‖mbar - mk‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub (m ω) mbar mk
    have h2thr : (10000 * (n k : ℝ) * v)⁻¹ = 2 * thr := by
      dsimp only [thr]; field_simp [hn_pos.ne', hv_pos.ne']; ring
    exact pow_le_pow_left₀ hthr_pos.le (by linarith only [hω', htri, hmbar_sub_mk2, h2thr]) 32
  have hint32 : Integrable (fun ω ↦ ‖m ω - mbar‖ ^ 32) P :=
    Integrable.of_bound
      ((hm_int.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).norm.pow_const
        32).aestronglyMeasurable ((z.im⁻¹ + ‖mbar‖) ^ 32)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hm_bdd ω) 32)
  have hmarkov : P.real S ≤ C_tail * (n k : ℝ) ^ (-(8 : ℝ) / 3) := by
    have h1 : thr ^ 32 * P.real S ≤ ∫ ω, ‖m ω - mbar‖ ^ 32 ∂P :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ by positivity) hint32 (thr ^ 32)
    have h2 : P.real S ≤ (20000 * (n k : ℝ) * v) ^ 32 * (C_32 * (n k : ℝ) ^ (-(32 : ℝ))) := by
      have hmul : P.real S ≤ (C_32 * (n k : ℝ) ^ (-(32 : ℝ))) / thr ^ 32 :=
        (le_div_iff₀ (pow_pos hthr_pos 32)).mpr
          ((mul_comm (P.real S) (thr ^ 32)).le.trans (h1.trans hm32))
      refine hmul.trans_eq ?_
      dsimp only [thr]; rw [inv_pow, div_inv_eq_mul, mul_comm]
    refine h2.trans ?_
    have hv32 : v ^ 32 ≤ (Real.sqrt 7) ^ 32 * (n k : ℝ) ^ (-(8 : ℝ) / 3) := by
      have h := pow_le_pow_left₀ hv_pos.le hv_ub 32
      rw [mul_pow, ← Real.rpow_natCast ((n k : ℝ) ^ (-(1 : ℝ) / 12)) 32,
        ← Real.rpow_mul hn_pos.le] at h
      exact h.trans_eq (by congr 2; norm_num)
    have hre1 (a b c d e : ℝ) : a * b * c * (d * e) = a * d * c * (b * e) := by ring
    have hre2 (a b c d : ℝ) : a * b * (c * d) = a * c * b * d := by ring
    calc (20000 * (n k : ℝ) * v) ^ 32 * (C_32 * (n k : ℝ) ^ (-(32 : ℝ)))
        = (20000 : ℝ) ^ 32 * C_32 * v ^ 32 * ((n k : ℝ) ^ 32 * (n k : ℝ) ^ (-(32 : ℝ))) := by
            rw [mul_pow, mul_pow]; exact hre1 _ _ _ _ _
      _ = (20000 : ℝ) ^ 32 * C_32 * v ^ 32 := by
            rw [← Real.rpow_natCast (n k : ℝ) 32, ← Real.rpow_add hn_pos]
            norm_num
      _ ≤ (20000 : ℝ) ^ 32 * C_32 * ((Real.sqrt 7) ^ 32 * (n k : ℝ) ^ (-(8 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left hv32 (by positivity)
      _ = C_tail * (n k : ℝ) ^ (-(8 : ℝ) / 3) := by
            dsimp only [C_tail]; rw [mul_pow]; exact hre2 _ _ _ _
  calc P {ω | (10000 * (n k : ℝ) * v)⁻¹ < ‖m ω - mk‖}
      ≤ P S := measure_mono hsub
    _ = ENNReal.ofReal (P.real S) := (ENNReal.ofReal_toReal (measure_ne_top P S)).symm
    _ ≤ ENNReal.ofReal (C_tail * (n k : ℝ) ^ (-(8 : ℝ) / 3)) := ENNReal.ofReal_le_ofReal hmarkov

end ProbabilityTheory
