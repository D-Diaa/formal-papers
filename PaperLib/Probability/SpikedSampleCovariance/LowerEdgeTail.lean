module

public import PaperLib.Probability.SpikedSampleCovariance.LowerEdgeBias
public import PaperLib.Probability.SpikedSampleCovariance.BulkConvergence

/-!
# Stage-2 Lower-Edge Uniform Stieltjes Tail and Almost-Sure Lower Bulk Edge

This module completes the proof of the almost-sure lower bulk-edge convergence for isotropic sample
covariance matrices (`0 < c < 1`) and transfers it to generalized spiked sample covariance matrices:

1. `ProbabilityTheory.lowerStage2_uniform_stieltjes_tail_bound`: combines the Stage-2 `O(n⁻¹)`
   quadratic residual bound (`lowerStage2_quad_residual_le`), Marchenko–Pastur quadratic stability
   (`norm_sub_marchenkoPastur_of_quad_residual`), and 32nd-moment Markov inequality
   (`mul_meas_ge_le_integral_of_nonneg`) to obtain the uniform `O(n ^ (-8 / 3))` Stieltjes tail
   bound on `u ∈ [-1 / 2, (1 - √c)² - ε / 2]`, `v ∈ [n ^ (-1 / 12), √7 * n ^ (-1 / 12)]`.
2. `ProbabilityTheory.ae_lower_stdTrunc`: combines `lowerStage2_uniform_stieltjes_tail_bound` with
   the sixth-order difference-kernel zero-eigenvalue elimination lemma
   (`le_eigenvalues₀_last_of_grid_stieltjes_err_lower`) and Borel–Cantelli to prove almost-sure
   absence of eigenvalues of `sampleCovariance (stdTruncMatrix X P (p k) (n k) ω)` below any
   rational `q < (1 - √c)²`.
3. `ProbabilityTheory.ae_tendsto_nthEigenvalue_pred_sampleCovariance`: transfers `ae_lower_stdTrunc`
   from `stdTruncMatrix` to `nestedMatrixSlice` via
   `ae_tendsto_l2_opNorm_nestedMatrixSlice_sub_stdTruncMatrix`, establishing the Bai–Yin
   almost-sure lower edge `λ_{p_k - 1}(S_k) → (1 - √c)²` when `0 < c ≤ 1` and `0` when `c > 1`.

## Main declarations

- `ProbabilityTheory.lowerStage2_uniform_stieltjes_tail_bound`,
  `ProbabilityTheory.ae_lower_stdTrunc`,
  `ProbabilityTheory.ae_tendsto_nthEigenvalue_pred_sampleCovariance_of_le_one`,
  `ProbabilityTheory.ae_tendsto_nthEigenvalue_pred_sampleCovariance`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix MatrixOrder NNReal
open scoped Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Section 1: Stage-2 Uniform Lower-Edge Stieltjes Tail Bound -/

/-- **Stage-2 uniform lower-edge Stieltjes tail bound**: for `0 < c < 1` and
`0 < ε < (1 - √c)²`, there exists `C_tail > 0` such that eventually for all `k`:
1. `marchenkoPastur (p k / n k)` is supported in `[(1 - √c)² - ε / 4, ∞)`, and
2. uniformly for all `u ∈ [-1 / 2, (1 - √c)² - ε / 2]` and
   `v ∈ [(n k)^(-1/12), √7 * (n k)^(-1/12)]`,
   `P {ω | (10000 * (n k) * v)⁻¹ < ‖s_n(u + i v) - m_{p_k/n_k}(u + i v)‖} ≤`
   `ENNReal.ofReal (C_tail * (n k)^(-8/3))`. -/
theorem lowerStage2_uniform_stieltjes_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    [∀ k, Nonempty (Fin (n k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hc_lt1 : c < 1) (hM₄ : 0 < M₄)
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < marchenkoPasturLowerEdge c) :
    ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ᶠ k in atTop,
        let y_k : ℝ≥0 := ⟨(p k : ℝ) / (n k : ℝ), by positivity⟩
        (∀ᵐ s ∂TauCeti.Probability.marchenkoPastur y_k,
          marchenkoPasturLowerEdge c - ε / 4 ≤ s) ∧
        ∀ u ∈ Icc (-(1 / 2 : ℝ)) (marchenkoPasturLowerEdge c - ε / 2),
          ∀ v ∈ Icc ((n k : ℝ) ^ (-(1 : ℝ) / 12))
              (Real.sqrt 7 * (n k : ℝ) ^ (-(1 : ℝ) / 12)),
            let z : ℂ := (u : ℂ) + (v : ℂ) * I
            P {ω | (10000 * (n k : ℝ) * v)⁻¹ <
                ‖resolventTransform
                    ((Matrix.sampleCovariance (stdTruncMatrix X P (p k) (n k) ω)).spectralMeasure
                      (Matrix.isHermitian_sampleCovariance
                        (stdTruncMatrix X P (p k) (n k) ω)) : Measure ℝ) z -
                  resolventTransform (TauCeti.Probability.marchenkoPastur y_k) z‖} ≤
              ENNReal.ofReal (C_tail * (n k : ℝ) ^ (-(8 : ℝ) / 3)) := by
  have hc_pos : 0 < c := hS.aspectRatio_pos
  have hn_top : Tendsto n atTop atTop := hS.tendsto_sampleSize_atTop
  set a_lim : ℝ := marchenkoPasturLowerEdge c
  have halim_le1 : a_lim ≤ 1 := by
    dsimp only [a_lim]; rw [marchenkoPasturLowerEdge_def]
    nlinarith [Real.sqrt_nonneg c, Real.sqrt_le_one.mpr hc_lt1.le]
  set a₁ : ℝ := a_lim - 3 * ε / 8
  set δ_gap : ℝ := ε / 8
  set a₂ : ℝ := a_lim - ε / 2
  have hδ_pos : 0 < δ_gap := by dsimp only [δ_gap]; positivity
  have ha₂_eq : a₂ = a₁ - δ_gap := by dsimp only [a₁, δ_gap, a₂]; ring
  obtain ⟨C_N1, hC_N1, hev_stage1⟩ :=
    lowerStage1_eigCountLt_highProb_bound hS hc_lt1 hM₄ hX hε hε_lt
  set M4' : ℝ := 32 * M₄ + 32
  have hM4'_ge1 : 1 ≤ M4' := by dsimp only [M4']; linarith
  set c_lo : ℝ := c / 2
  have hc_lo_pos : 0 < c_lo := half_pos hc_pos
  set c_hi : ℝ := (c + 1) / 2
  have hc_lt_hi : c < c_hi := by dsimp only [c_hi]; linarith
  have hc_hi_lt1 : c_hi < 1 := by dsimp only [c_hi]; linarith
  set Z_max : ℝ := 5
  set C_F1 : ℝ := c_hi / δ_gap ^ 2 + (C_N1 + 1)
  set C_F2 : ℝ := c_hi / δ_gap ^ 4 + (C_N1 + 1)
  have hCF1_nn : 0 ≤ C_F1 := by
    have : 0 < c_hi := hc_pos.trans hc_lt_hi; dsimp only [C_F1]; positivity
  have hCF2_nn : 0 ≤ C_F2 := by
    have : 0 < c_hi := hc_pos.trans hc_lt_hi; dsimp only [C_F2]; positivity
  set C_32 : ℝ := lowerStage2Mom32Const M4' C_F1 C_F2 1
  have hC_32_pos : 0 < C_32 :=
    lowerStage2Mom32Const_pos (by linarith) hCF1_nn hCF2_nn zero_le_one
  set C_V2 : ℝ := 2 * C_32 ^ ((1 : ℝ) / 16)
  have hCV2_nn : 0 ≤ C_V2 := by dsimp only [C_V2]; positivity
  set C_res2 : ℝ := lowerStage2ResConst M4' c_lo c_hi Z_max C_F1 1 C_V2
  have hCres2_nn : 0 ≤ C_res2 :=
    lowerStage2ResConst_nonneg (by linarith) hc_lo_pos (hc_pos.trans hc_lt_hi).le (by norm_num)
      hCF1_nn zero_le_one hCV2_nn
  set δ₀ : ℝ := ε / 4
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  set C_bias2 : ℝ := (2 / δ₀) * C_res2
  have hCbias2_nn : 0 ≤ C_bias2 := by dsimp only [C_bias2]; positivity
  set C_tail : ℝ := (20000 * Real.sqrt 7) ^ 32 * (c_lo⁻¹) ^ 32 * C_32
  have hC_tail_pos : 0 < C_tail := by dsimp only [C_tail]; positivity
  refine ⟨C_tail, hC_tail_pos, ?_⟩
  let c_seq : ℕ → ℝ := fun k ↦ (p k : ℝ) / (n k : ℝ)
  have hcont_edge : Continuous (fun x : ℝ ↦ (1 - Real.sqrt x) ^ 2) := by fun_prop
  have hev_edge : ∀ᶠ k in atTop, a_lim - ε / 8 ≤ (1 - Real.sqrt (c_seq k)) ^ 2 := by
    have hlt : a_lim - ε / 8 < (1 - Real.sqrt c) ^ 2 := by
      dsimp only [a_lim]; rw [marchenkoPasturLowerEdge_def]; linarith
    exact ((hcont_edge.tendsto c).comp hS.tendsto_aspectRatio).eventually (Ici_mem_nhds hlt)
  have hev_clo : ∀ᶠ k in atTop, c_lo ≤ c_seq k :=
    hS.tendsto_aspectRatio.eventually (Ici_mem_nhds (by dsimp only [c_lo]; linarith))
  have hev_chi : ∀ᶠ k in atTop, c_seq k ≤ c_hi :=
    hS.tendsto_aspectRatio.eventually (Iic_mem_nhds hc_lt_hi)
  have hev_var : ∀ᶠ k in atTop, 1 / 2 ≤ truncVar X P (n k) :=
    (tendsto_truncVar_one hX hS.sampleSize_pos hn_top).eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hev_mean : ∀ᶠ k in atTop, |truncMean X P (n k)| ≤ 1 := by
    filter_upwards [(tendsto_truncMean_zero hX hS.sampleSize_pos hn_top).eventually
      (Metric.ball_mem_nhds 0 zero_lt_one)] with k hk
    simpa [Real.dist_eq] using hk.le
  have hev_v_hi : ∀ᶠ k in atTop, Real.sqrt 7 * (n k : ℝ) ^ (-(1 : ℝ) / 12) ≤ 3 := by
    have hpos : Real.sqrt 7 * 0 < (3 : ℝ) := by rw [mul_zero]; norm_num
    have h := ((tendsto_rpow_neg_zero hn_top (by norm_num : (0 : ℝ) < 1 / 12)).const_mul
      (Real.sqrt 7)).eventually (Iio_mem_nhds hpos)
    exact h.mono fun _ hk ↦ by rw [show -(1 : ℝ) / 12 = -((1 : ℝ) / 12) by ring]; exact hk.le
  have hev_Nsmall : ∀ᶠ k in atTop,
      (C_N1 + 1) * (n k : ℝ) ^ (-(4 : ℝ) / 15) ≤ 1 / 2 := by
    have hpos : (C_N1 + 1) * 0 < (1 / 2 : ℝ) := by rw [mul_zero]; norm_num
    have h := ((tendsto_rpow_neg_zero hn_top (by norm_num : (0 : ℝ) < 4 / 15)).const_mul
      (C_N1 + 1)).eventually (Iio_mem_nhds hpos)
    exact h.mono fun _ hk ↦ by rw [show -(4 : ℝ) / 15 = -((4 : ℝ) / 15) by ring]; exact hk.le
  have hev_stab2 : ∀ᶠ k in atTop,
      c_hi * Z_max * (64 * C_res2 / δ₀ ^ 2) * (n k : ℝ) ^ (-(11 : ℝ) / 12) ≤ δ₀ / 2 := by
    set C_s2 : ℝ := c_hi * Z_max * (64 * C_res2 / δ₀ ^ 2)
    have hpos : C_s2 * 0 < δ₀ / 2 := by rw [mul_zero]; positivity
    have h := ((tendsto_rpow_neg_zero hn_top (by norm_num : (0 : ℝ) < 11 / 12)).const_mul
      C_s2).eventually (Iio_mem_nhds hpos)
    exact h.mono fun _ hk ↦ by rw [show -(11 : ℝ) / 12 = -((11 : ℝ) / 12) by ring]; exact hk.le
  have hev_bias_small : ∀ᶠ k in atTop,
      20000 * Real.sqrt 7 * C_bias2 * (n k : ℝ) ^ (-(1 : ℝ) / 12) ≤ 1 := by
    set C_bs : ℝ := 20000 * Real.sqrt 7 * C_bias2
    have hpos : C_bs * 0 < (1 : ℝ) := by rw [mul_zero]; norm_num
    have h := ((tendsto_rpow_neg_zero hn_top (by norm_num : (0 : ℝ) < 1 / 12)).const_mul
      C_bs).eventually (Iio_mem_nhds hpos)
    exact h.mono fun _ hk ↦ by rw [show -(1 : ℝ) / 12 = -((1 : ℝ) / 12) by ring]; exact hk.le
  filter_upwards [hev_edge, hev_clo, hev_chi, hev_var, hev_mean, hev_stage1,
    hev_v_hi, hev_Nsmall, hev_stab2, hev_bias_small]
    with k hedge_k hclo_k hchi_k hvar_k hmean_k hst1_k hv_hi_k hNsm_k hstab2_k hbias_sm_k
  have hn_posN : 0 < n k := hS.sampleSize_pos k
  have hp_posN : 0 < p k := hS.featureDim_pos k
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hn_posN
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr hp_posN
  have hn1 : (1 : ℝ) ≤ n k := by exact_mod_cast hn_posN
  set y_k : ℝ≥0 := ⟨c_seq k, by positivity⟩
  have hyk_lt1 : y_k < 1 := by exact_mod_cast hchi_k.trans_lt hc_hi_lt1
  have hsupp_ae : ∀ᵐ s ∂TauCeti.Probability.marchenkoPastur y_k, a_lim - ε / 4 ≤ s := by
    have hsupp := TauCeti.Probability.support_marchenkoPastur_of_le_one hyk_lt1.le
    have hae : ∀ᵐ s ∂TauCeti.Probability.marchenkoPastur y_k,
        s ∈ Icc ((1 - Real.sqrt y_k) ^ 2) ((1 + Real.sqrt y_k) ^ 2) := by
      rw [← hsupp]; exact Measure.support_mem_ae
    exact hae.mono fun s hs ↦ by
      have hs1 : (1 - Real.sqrt (c_seq k)) ^ 2 ≤ s := hs.1
      linarith [hedge_k]
  refine ⟨hsupp_ae, fun u hu v hv ↦ ?_⟩
  set z : ℂ := (u : ℂ) + (v : ℂ) * I
  have hv_lb : (n k : ℝ) ^ (-(1 : ℝ) / 12) ≤ v := hv.1
  have hv_ub : v ≤ Real.sqrt 7 * (n k : ℝ) ^ (-(1 : ℝ) / 12) := hv.2
  have hv_pos : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hv_lb
  have hz_im : z.im = v := by simp [z]
  have hz_re : z.re = u := by simp [z]
  have hz_pos : 0 < z.im := by rw [hz_im]; exact hv_pos
  have hv_le3 : v ≤ 3 := hv_ub.trans hv_hi_k
  have hz_im_le4 : z.im ≤ 4 := by rw [hz_im]; linarith
  have hz_norm : ‖z‖ ≤ Z_max := by
    have hu1 : -(1 / 2 : ℝ) ≤ u := hu.1
    have hu2 : u ≤ a_lim - ε / 2 := hu.2
    have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith [halim_le1]⟩
    calc ‖z‖ ≤ ‖(u : ℂ)‖ + ‖(v : ℂ) * I‖ := norm_add_le _ _
      _ = |u| + v := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Complex.norm_I,
            mul_one, Real.norm_of_nonneg hv_pos.le]
      _ ≤ 1 + 3 := add_le_add hu_abs hv_le3
      _ ≤ Z_max := by dsimp only [Z_max]; norm_num
  set Zk : Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ := stdTruncMatrix X P (p k) (n k)
  have hZk : IsStandardizedFourthMomentMatrix Zk P M4' :=
    isStandardizedFourthMomentMatrix_stdTruncMatrix hX hn_posN hvar_k hmean_k
  have hL1 : 1 ≤ truncLevel (n k) := truncLevel_ge_one hn_posN
  have hZk_bdd : ∀ ω i j, |Zk ω i j| ≤ 4 * (n k : ℝ) ^ ((11 : ℝ) / 40) := fun ω i j ↦ by
    rw [← truncLevel_def]
    simpa [Zk, stdTruncMatrix_apply] using
      abs_stdTruncEntry_le hn_posN hvar_k (hmean_k.trans hL1) (X ω (i.val, j.val))
  set N₁ : ℝ := C_N1 * (n k : ℝ) ^ ((13 : ℝ) / 20)
  set p₁ : ℝ := ((n k : ℝ) ^ 50)⁻¹
  have hN₁_nn : 0 ≤ N₁ := by dsimp only [N₁]; positivity
  have hp₁_nn : 0 ≤ p₁ := by dsimp only [p₁]; positivity
  have hpby_le : p₁ ≤ 1 * (n k : ℝ) ^ (-(50 : ℝ)) := by
    dsimp only [p₁]
    rw [one_mul, Real.rpow_neg hn_pos.le, ← Real.rpow_natCast (n k : ℝ) 50, Nat.cast_ofNat]
  have hN1_bound : N₁ + 1 ≤ (C_N1 + 1) * (n k : ℝ) ^ ((13 : ℝ) / 20) := by
    have hge1 : (1 : ℝ) ≤ (n k : ℝ) ^ ((13 : ℝ) / 20) := Real.one_le_rpow hn1 (by norm_num)
    dsimp only [N₁]; linarith
  have hvinv : z.im⁻¹ ≤ (n k : ℝ) ^ ((1 : ℝ) / 12) := by
    rw [hz_im]
    calc v⁻¹ ≤ ((n k : ℝ) ^ (-(1 : ℝ) / 12))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hv_lb
      _ = (n k : ℝ) ^ ((1 : ℝ) / 12) := by rw [← Real.rpow_neg hn_pos.le]; congr 1; norm_num
  have hN_small : (N₁ + 1) / ((n k : ℝ) * z.im) ≤ 1 / 2 := by
    rw [div_eq_mul_inv, mul_inv]
    calc (N₁ + 1) * ((n k : ℝ)⁻¹ * z.im⁻¹)
        ≤ ((C_N1 + 1) * (n k : ℝ) ^ ((13 : ℝ) / 20)) *
            ((n k : ℝ)⁻¹ * (n k : ℝ) ^ ((1 : ℝ) / 12)) :=
          mul_le_mul hN1_bound (mul_le_mul_of_nonneg_left hvinv (by positivity))
            (by positivity) (by positivity)
      _ = (C_N1 + 1) * ((n k : ℝ) ^ ((13 : ℝ) / 20) *
            ((n k : ℝ) ^ (-(1 : ℝ)) * (n k : ℝ) ^ ((1 : ℝ) / 12))) := by
          rw [Real.rpow_neg_one]; ring
      _ = (C_N1 + 1) * (n k : ℝ) ^ (-(4 : ℝ) / 15) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 2; norm_num
      _ ≤ 1 / 2 := hNsm_k
  have hp_le_chi : (p k : ℝ) ≤ c_hi * (n k : ℝ) := (div_le_iff₀ hn_pos).mp hchi_k
  have hF1_le : (p k : ℝ) / δ_gap ^ 2 + (N₁ + 1) / z.im ^ 2 ≤ C_F1 * (n k : ℝ) := by
    have hv2inv : (z.im ^ 2)⁻¹ ≤ (n k : ℝ) ^ ((1 : ℝ) / 6) := by
      have h := pow_le_pow_left₀ (by positivity) hvinv 2
      rw [inv_pow, ← Real.rpow_natCast ((n k : ℝ) ^ ((1 : ℝ) / 12)) 2,
        ← Real.rpow_mul hn_pos.le] at h
      exact h.trans_eq (by congr 1; norm_num)
    have ht2 : (N₁ + 1) / z.im ^ 2 ≤ (C_N1 + 1) * (n k : ℝ) := by
      rw [div_eq_mul_inv]
      calc (N₁ + 1) * (z.im ^ 2)⁻¹
          ≤ ((C_N1 + 1) * (n k : ℝ) ^ ((13 : ℝ) / 20)) * (n k : ℝ) ^ ((1 : ℝ) / 6) :=
            mul_le_mul hN1_bound hv2inv (by positivity) (by positivity)
        _ = (C_N1 + 1) * ((n k : ℝ) ^ ((13 : ℝ) / 20) * (n k : ℝ) ^ ((1 : ℝ) / 6)) := by ring
        _ = (C_N1 + 1) * (n k : ℝ) ^ ((49 : ℝ) / 60) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
        _ ≤ (C_N1 + 1) * (n k : ℝ) ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
              (by positivity)
        _ = (C_N1 + 1) * (n k : ℝ) := by rw [Real.rpow_one]
    have ht1 : (p k : ℝ) / δ_gap ^ 2 ≤ (c_hi / δ_gap ^ 2) * (n k : ℝ) := by
      calc (p k : ℝ) / δ_gap ^ 2 ≤ (c_hi * (n k : ℝ)) / δ_gap ^ 2 := by gcongr
        _ = (c_hi / δ_gap ^ 2) * (n k : ℝ) := by ring
    exact (add_le_add ht1 ht2).trans_eq (by dsimp only [C_F1]; ring)
  have hF2_le : (p k : ℝ) / δ_gap ^ 4 + (N₁ + 1) / z.im ^ 4 ≤ C_F2 * (n k : ℝ) := by
    have hv4inv : (z.im ^ 4)⁻¹ ≤ (n k : ℝ) ^ ((1 : ℝ) / 3) := by
      have h := pow_le_pow_left₀ (by positivity) hvinv 4
      rw [inv_pow, ← Real.rpow_natCast ((n k : ℝ) ^ ((1 : ℝ) / 12)) 4,
        ← Real.rpow_mul hn_pos.le] at h
      exact h.trans_eq (by congr 1; norm_num)
    have ht2 : (N₁ + 1) / z.im ^ 4 ≤ (C_N1 + 1) * (n k : ℝ) := by
      rw [div_eq_mul_inv]
      calc (N₁ + 1) * (z.im ^ 4)⁻¹
          ≤ ((C_N1 + 1) * (n k : ℝ) ^ ((13 : ℝ) / 20)) * (n k : ℝ) ^ ((1 : ℝ) / 3) :=
            mul_le_mul hN1_bound hv4inv (by positivity) (by positivity)
        _ = (C_N1 + 1) * ((n k : ℝ) ^ ((13 : ℝ) / 20) * (n k : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ = (C_N1 + 1) * (n k : ℝ) ^ ((59 : ℝ) / 60) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
        _ ≤ (C_N1 + 1) * (n k : ℝ) ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
              (by positivity)
        _ = (C_N1 + 1) * (n k : ℝ) := by rw [Real.rpow_one]
    have ht1 : (p k : ℝ) / δ_gap ^ 4 ≤ (c_hi / δ_gap ^ 4) * (n k : ℝ) := by
      calc (p k : ℝ) / δ_gap ^ 4 ≤ (c_hi * (n k : ℝ)) / δ_gap ^ 4 := by gcongr
        _ = (c_hi / δ_gap ^ 4) * (n k : ℝ) := by ring
    exact (add_le_add ht1 ht2).trans_eq (by dsimp only [C_F2]; ring)
  have hre_a1 : z.re ≤ a₁ - δ_gap := by rw [hz_re, ← ha₂_eq]; exact hu.2
  let tD_ω : Ω → ℂ := fun ω ↦ ((n k : ℂ)⁻¹) * (gramRes (scaledSqrtMul 1 (Zk ω)) z).trace
  have hmom32 : ∫ ω, ‖tD_ω ω - ∫ ω', tD_ω ω' ∂P‖ ^ 32 ∂P ≤ C_32 * (n k : ℝ) ^ (-(32 : ℝ)) :=
    lowerStage2_pointwise_moment32_tD_le hZk hZk_bdd hM4'_ge1 hz_pos (by rwa [hz_im]) hδ_pos
      hre_a1 hN₁_nn hp₁_nn hCF1_nn zero_le_one hN_small hF1_le hF2_le hpby_le hst1_k
  have htD_meas : AEMeasurable tD_ω P := by
    have hm : Measurable (fun Y : Fin (n k) → Fin (p k) → ℝ ↦
        ((n k : ℂ)⁻¹) * (gramRes (scaledSqrtMul 1 (matrixOfCols Y)) z * 1).trace) :=
      measurable_const.mul (measurable_trace_gramRes_mul 1 1 z)
    have hcols := aemeasurable_pi_iff.2 (aemeasurable_cols_of_entries hZk.aemeasurable_entry)
    simpa [tD_ω, Matrix.mul_one, Function.comp_def, matrixOfCols_cols] using
      hm.comp_aemeasurable hcols
  have htD_bdd (ω : Ω) : ‖tD_ω ω‖ ≤ (p k : ℝ) / ((n k : ℝ) * z.im) := by
    dsimp only [tD_ω]; rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 := norm_trace_gramRes_mul_le (scaledSqrtMul 1 (Zk ω)) hz_pos
      (1 : Matrix (Fin (p k)) (Fin (p k)) ℂ)
    rw [Matrix.mul_one, norm_one] at h1
    calc (n k : ℝ)⁻¹ * ‖(gramRes (scaledSqrtMul 1 (Zk ω)) z).trace‖
        ≤ (n k : ℝ)⁻¹ * ((p k : ℝ) * (1 / z.im)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (p k : ℝ) / ((n k : ℝ) * z.im) := by ring
  have htD_int : Integrable tD_ω P :=
    Integrable.of_bound htD_meas.aestronglyMeasurable ((p k : ℝ) / ((n k : ℝ) * z.im))
      (ae_of_all _ htD_bdd)
  have htD_sub_bdd (ω : Ω) :
      ‖tD_ω ω - ∫ ω', tD_ω ω' ∂P‖ ≤ 2 * ((p k : ℝ) / ((n k : ℝ) * z.im)) := by
    have hm_bd : ‖∫ ω', tD_ω ω' ∂P‖ ≤ (p k : ℝ) / ((n k : ℝ) * z.im) :=
      (norm_integral_le_integral_norm _).trans
        ((integral_mono htD_int.norm (integrable_const _) htD_bdd).trans_eq (by simp))
    exact (norm_sub_le _ _).trans (by linarith [htD_bdd ω])
  have htD_L2 : ∫ ω, ‖tD_ω ω - ∫ ω', tD_ω ω' ∂P‖ ^ 2 ∂P ≤ C_V2 * (n k : ℝ) ^ (-(2 : ℝ)) := by
    have hR_pos : 0 < C_32 * (n k : ℝ) ^ (-(32 : ℝ)) :=
      mul_pos hC_32_pos (Real.rpow_pos_of_pos hn_pos _)
    have h2 := integral_sq_le_of_integral_pow32_le (htD_meas.sub aemeasurable_const) htD_sub_bdd
      hR_pos hmom32
    refine h2.trans_eq ?_
    rw [Real.mul_rpow hC_32_pos.le (Real.rpow_pos_of_pos hn_pos _).le, ← Real.rpow_mul hn_pos.le,
      ← mul_assoc]
    congr 2; norm_num
  let s_ω : Ω → ℂ := fun ω ↦ resolventTransform
    ((Matrix.sampleCovariance (Zk ω)).spectralMeasure
      (Matrix.isHermitian_sampleCovariance (Zk ω)) : Measure ℝ) z
  have hquad_res := lowerStage2_quad_residual_le hZk hZk_bdd hM4'_ge1 hz_pos (by rwa [hz_im])
    hc_lo_pos hclo_k hchi_k hz_norm hδ_pos hre_a1 hN₁_nn hp₁_nn hCF1_nn zero_le_one hCV2_nn
    hN_small hF1_le hpby_le hst1_k htD_L2
  obtain ⟨hs_eq_ω, hzs_im, _⟩ := isotropic_stieltjes_quad_master hZk hZk_bdd hz_pos
  have hre_yk : z.re ≤ (1 - Real.sqrt y_k) ^ 2 - δ₀ := by
    rw [hz_re]; change u ≤ (1 - Real.sqrt (c_seq k)) ^ 2 - δ₀
    have hu2 : u ≤ a_lim - ε / 2 := hu.2
    dsimp only [δ₀]; linarith [hu2, hedge_k]
  set res2 : ℂ :=
    ((∫ ω, s_ω ω ∂P) - resolventTransform (TauCeti.Probability.marchenkoPastur y_k) z) *
      ((y_k : ℂ) * z * ((∫ ω, s_ω ω ∂P) +
          resolventTransform (TauCeti.Probability.marchenkoPastur y_k) z) +
        (z + (y_k : ℂ) - 1))
  have hsmall2 : ‖(y_k : ℂ) * z‖ * (‖res2‖ / ((z.im / 64) * δ₀ ^ 2)) ≤ δ₀ / 2 := by
    have hyz : ‖(y_k : ℂ) * z‖ ≤ c_hi * Z_max := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg y_k.coe_nonneg]
      exact mul_le_mul hchi_k hz_norm (norm_nonneg z) (hc_pos.trans hc_lt_hi).le
    have hdiv : ‖res2‖ / ((z.im / 64) * δ₀ ^ 2) ≤
        (64 * C_res2 / δ₀ ^ 2) * (n k : ℝ) ^ (-(11 : ℝ) / 12) := by
      have hz_ge : ((n k : ℝ) ^ (-(1 : ℝ) / 12) / 64) * δ₀ ^ 2 ≤ (z.im / 64) * δ₀ ^ 2 := by
        rw [hz_im]; gcongr
      calc ‖res2‖ / ((z.im / 64) * δ₀ ^ 2)
          ≤ (C_res2 * (n k : ℝ)⁻¹) / (((n k : ℝ) ^ (-(1 : ℝ) / 12) / 64) * δ₀ ^ 2) :=
            div_le_div₀ (by positivity) hquad_res (by positivity) hz_ge
        _ = (64 * C_res2 / δ₀ ^ 2) * ((n k : ℝ)⁻¹ * ((n k : ℝ) ^ (-(1 : ℝ) / 12))⁻¹) := by
            field_simp [hn_pos.ne', hδ₀_pos.ne',
              (Real.rpow_pos_of_pos hn_pos (-(1 : ℝ) / 12)).ne']
        _ = (64 * C_res2 / δ₀ ^ 2) * (n k : ℝ) ^ (-(11 : ℝ) / 12) := by
            congr 1
            rw [← Real.rpow_neg_one (n k : ℝ), ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
            congr 1; norm_num
    calc ‖(y_k : ℂ) * z‖ * (‖res2‖ / ((z.im / 64) * δ₀ ^ 2))
        ≤ (c_hi * Z_max) * ((64 * C_res2 / δ₀ ^ 2) * (n k : ℝ) ^ (-(11 : ℝ) / 12)) :=
          mul_le_mul hyz hdiv (by positivity) (by have := hc_pos.trans hc_lt_hi; positivity)
      _ = c_hi * Z_max * (64 * C_res2 / δ₀ ^ 2) * (n k : ℝ) ^ (-(11 : ℝ) / 12) := by ring
      _ ≤ δ₀ / 2 := hstab2_k
  have hbias2 : ‖(∫ ω, s_ω ω ∂P) - resolventTransform (TauCeti.Probability.marchenkoPastur y_k) z‖ ≤
      C_bias2 * (n k : ℝ)⁻¹ := by
    have hstab := norm_sub_marchenkoPastur_of_quad_residual hyk_lt1 hδ₀_pos
      (by rw [hz_re]; linarith [hu.1]) hre_yk hz_pos hz_im_le4 hzs_im rfl hsmall2
    exact (hstab.trans (mul_le_mul_of_nonneg_left hquad_res (by positivity))).trans_eq
      (by dsimp only [C_bias2]; ring)
  have hbias_half : C_bias2 * (n k : ℝ)⁻¹ ≤ (20000 * (n k : ℝ) * v)⁻¹ := by
    rw [← one_div (20000 * (n k : ℝ) * v), le_div_iff₀ (by positivity)]
    calc C_bias2 * (n k : ℝ)⁻¹ * (20000 * (n k : ℝ) * v)
        = (20000 * C_bias2) * v := by field_simp [hn_pos.ne']
      _ ≤ (20000 * C_bias2) * (Real.sqrt 7 * (n k : ℝ) ^ (-(1 : ℝ) / 12)) :=
          mul_le_mul_of_nonneg_left hv_ub (by positivity)
      _ = 20000 * Real.sqrt 7 * C_bias2 * (n k : ℝ) ^ (-(1 : ℝ) / 12) := by ring
      _ ≤ 1 := hbias_sm_k
  set η_fluc : ℝ := c_lo * (20000 * (n k : ℝ) * v)⁻¹
  have hη_pos : 0 < η_fluc := by dsimp only [η_fluc]; positivity
  let S : Set Ω := {ω | η_fluc ^ 32 ≤ ‖tD_ω ω - ∫ ω', tD_ω ω' ∂P‖ ^ 32}
  have hsub_ev : {ω | (10000 * (n k : ℝ) * v)⁻¹ <
      ‖s_ω ω - resolventTransform (TauCeti.Probability.marchenkoPastur y_k) z‖} ⊆ S := by
    intro ω hω
    have hω' : (10000 * (n k : ℝ) * v)⁻¹ <
        ‖s_ω ω - resolventTransform (TauCeti.Probability.marchenkoPastur y_k) z‖ := hω
    change η_fluc ^ 32 ≤ ‖tD_ω ω - ∫ ω', tD_ω ω' ∂P‖ ^ 32
    suffices hge : η_fluc ≤ ‖tD_ω ω - ∫ ω', tD_ω ω' ∂P‖ from
      pow_le_pow_left₀ hη_pos.le hge 32
    by_contra hlt
    push Not at hlt
    have hs_tD (ω' : Ω) : s_ω ω' = ((n k : ℂ) / (p k : ℂ)) * tD_ω ω' := by
      have h1 : s_ω ω' = ((p k : ℂ)⁻¹) *
          (gramRes (scaledSqrtMul 1 (matrixOfCols fun j i ↦ Zk ω' i j)) z).trace := hs_eq_ω ω'
      rw [matrixOfCols_cols] at h1
      rw [h1]; dsimp only [tD_ω]
      have hp_ne : (p k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_posN.ne'
      have hn_ne : (n k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_posN.ne'
      field_simp [hp_ne, hn_ne]
    have hs_mean : ∫ ω', s_ω ω' ∂P = ((n k : ℂ) / (p k : ℂ)) * ∫ ω', tD_ω ω' ∂P := by
      simp_rw [hs_tD]; exact integral_const_mul _ _
    have hs_fluc : ‖s_ω ω - ∫ ω', s_ω ω' ∂P‖ ≤ (20000 * (n k : ℝ) * v)⁻¹ := by
      rw [hs_tD ω, hs_mean, ← mul_sub, norm_mul, norm_div, Complex.norm_natCast,
        Complex.norm_natCast]
      have hnp : (n k : ℝ) / (p k : ℝ) ≤ c_lo⁻¹ := by
        have h1 : (n k : ℝ) / (p k : ℝ) = (c_seq k)⁻¹ := (inv_div _ _).symm
        rw [h1]; exact inv_anti₀ hc_lo_pos hclo_k
      calc (n k : ℝ) / (p k : ℝ) * ‖tD_ω ω - ∫ ω', tD_ω ω' ∂P‖
          ≤ c_lo⁻¹ * η_fluc := mul_le_mul hnp hlt.le (norm_nonneg _) (by positivity)
        _ = (20000 * (n k : ℝ) * v)⁻¹ := by dsimp only [η_fluc]; field_simp [hc_lo_pos.ne']
    have htri := norm_sub_le_norm_sub_add_norm_sub (s_ω ω) (∫ ω', s_ω ω' ∂P)
      (resolventTransform (TauCeti.Probability.marchenkoPastur y_k) z)
    have hsum_half : (20000 * (n k : ℝ) * v)⁻¹ + (20000 * (n k : ℝ) * v)⁻¹ =
        (10000 * (n k : ℝ) * v)⁻¹ := by field_simp [hn_pos.ne', hv_pos.ne']; ring
    linarith [hbias2, hbias_half]
  -- 32nd-moment Markov inequality via `mul_meas_ge_le_integral_of_nonneg`
  have hint32 : Integrable (fun ω ↦ ‖tD_ω ω - ∫ ω', tD_ω ω' ∂P‖ ^ 32) P :=
    Integrable.of_bound
      ((htD_meas.sub aemeasurable_const).norm.pow_const 32).aestronglyMeasurable
      ((2 * ((p k : ℝ) / ((n k : ℝ) * z.im))) ^ 32)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (htD_sub_bdd ω) 32)
  have hmarkov : P.real S ≤ C_tail * (n k : ℝ) ^ (-(8 : ℝ) / 3) := by
    have h1 : η_fluc ^ 32 * P.real S ≤ ∫ ω, ‖tD_ω ω - ∫ ω', tD_ω ω' ∂P‖ ^ 32 ∂P :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ by positivity) hint32 (η_fluc ^ 32)
    have hdiv : P.real S ≤ (C_32 * (n k : ℝ) ^ (-(32 : ℝ))) / η_fluc ^ 32 :=
      (le_div_iff₀ (pow_pos hη_pos 32)).mpr
        ((mul_comm (P.real S) (η_fluc ^ 32)).le.trans (h1.trans hmom32))
    have hinv_η : (η_fluc ^ 32)⁻¹ ≤
        (20000 * Real.sqrt 7) ^ 32 * (c_lo⁻¹) ^ 32 * (n k : ℝ) ^ ((88 : ℝ) / 3) := by
      have hη_inv : η_fluc⁻¹ ≤
          (20000 * Real.sqrt 7) * c_lo⁻¹ * (n k : ℝ) ^ ((11 : ℝ) / 12) := by
        dsimp only [η_fluc]
        rw [mul_inv, inv_inv]
        calc c_lo⁻¹ * (20000 * (n k : ℝ) * v)
            ≤ c_lo⁻¹ * (20000 * (n k : ℝ) * (Real.sqrt 7 * (n k : ℝ) ^ (-(1 : ℝ) / 12))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_ub (by positivity))
                (by positivity)
          _ = (20000 * Real.sqrt 7) * c_lo⁻¹ *
                ((n k : ℝ) ^ (1 : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 12)) := by
              rw [Real.rpow_one]; ring
          _ = (20000 * Real.sqrt 7) * c_lo⁻¹ * (n k : ℝ) ^ ((11 : ℝ) / 12) := by
              rw [← Real.rpow_add hn_pos]; congr 2; norm_num
      rw [← inv_pow]
      have hp32 := pow_le_pow_left₀ (by positivity) hη_inv 32
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n k : ℝ) ^ ((11 : ℝ) / 12)) 32,
        ← Real.rpow_mul hn_pos.le] at hp32
      exact hp32.trans_eq (by congr 2; norm_num)
    refine hdiv.trans ?_
    rw [div_eq_mul_inv]
    calc (C_32 * (n k : ℝ) ^ (-(32 : ℝ))) * (η_fluc ^ 32)⁻¹
        ≤ (C_32 * (n k : ℝ) ^ (-(32 : ℝ))) *
            ((20000 * Real.sqrt 7) ^ 32 * (c_lo⁻¹) ^ 32 * (n k : ℝ) ^ ((88 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hinv_η (by positivity)
      _ = C_tail * ((n k : ℝ) ^ (-(32 : ℝ)) * (n k : ℝ) ^ ((88 : ℝ) / 3)) := by
          dsimp only [C_tail]; ring
      _ = C_tail * (n k : ℝ) ^ (-(8 : ℝ) / 3) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num
  calc P {ω | (10000 * (n k : ℝ) * v)⁻¹ <
          ‖s_ω ω - resolventTransform (TauCeti.Probability.marchenkoPastur y_k) z‖}
      ≤ P S := measure_mono hsub_ev
    _ = ENNReal.ofReal (P.real S) := (ENNReal.ofReal_toReal (measure_ne_top P S)).symm
    _ ≤ ENNReal.ofReal (C_tail * (n k : ℝ) ^ (-(8 : ℝ) / 3)) := ENNReal.ofReal_le_ofReal hmarkov

/-! ### Section 2: Almost-Sure Lower Bulk-Edge Bound (`ae_lower_stdTrunc` and Raw Transfer) -/

/-- **Almost-sure lower bulk-edge bound for the standardized truncated isotropic ensemble**:
when `0 < c < 1`, for every rational `q < (1 - √c)²`, almost surely the smallest eigenvalue
`λ_{p_k - 1}` of `sampleCovariance (stdTruncMatrix X P (p k) (n k) ω)` is eventually strictly
above `q`. -/
theorem ae_lower_stdTrunc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] [∀ k, Nonempty (Fin (n k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hc_lt1 : c < 1) (hn_mono : StrictMono n)
    (hM₄ : 0 < M₄) {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    ∀ q : ℚ, (q : ℝ) < marchenkoPasturLowerEdge c →
      ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
        (q : ℝ) < (Matrix.isHermitian_sampleCovariance
          (stdTruncMatrix X P (p k) (n k) ω)).nthEigenvalue (p k - 1) := by
  intro q hq
  by_cases hq_neg : (q : ℝ) < 0
  · refine ae_of_all _ fun ω ↦ Eventually.of_forall fun k ↦ ?_
    exact hq_neg.trans_le
      ((Matrix.posSemidef_sampleCovariance _).nthEigenvalue_nonneg (p k - 1))
  push Not at hq_neg
  set a_lim : ℝ := marchenkoPasturLowerEdge c
  have halim_le1 : a_lim ≤ 1 := by
    dsimp only [a_lim]; rw [marchenkoPasturLowerEdge_def]
    nlinarith [Real.sqrt_nonneg c, Real.sqrt_le_one.mpr hc_lt1.le]
  set ε : ℝ := a_lim - (q : ℝ)
  have hε : 0 < ε := sub_pos.mpr hq
  set ε' : ℝ := ε / 2
  have hε' : 0 < ε' := half_pos hε
  have hε'_lt : ε' < a_lim := by dsimp only [ε', ε]; linarith
  set a₀ : ℝ := a_lim - ε' / 4
  set a : ℝ := a_lim - ε' / 2
  set δ : ℝ := ε' / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have ha_eq : a = a₀ - δ := by dsimp only [a, a₀, δ]; ring
  have hq_lt_a : (q : ℝ) < a := by dsimp only [a, ε', ε]; linarith
  have ha_pos : 0 < a := by linarith
  obtain ⟨C_tail, hC_tail, hev_stage2⟩ :=
    lowerStage2_uniform_stieltjes_tail_bound hS hc_lt1 hM₄ hX hε' hε'_lt
  set c_hi : ℝ := c + 1
  have hev_chi : ∀ᶠ k in atTop, (p k : ℝ) / (n k : ℝ) ≤ c_hi :=
    hS.tendsto_aspectRatio.eventually (Iic_mem_nhds (by dsimp only [c_hi]; linarith))
  have hev_v_small : ∀ᶠ k in atTop, (n k : ℝ) ^ (-(1 : ℝ) / 12) ≤ 1 / 6 := by
    have h := (tendsto_rpow_neg_zero hS.tendsto_sampleSize_atTop
      (by norm_num : (0 : ℝ) < 1 / 12)).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))
    exact h.mono fun _ hk ↦ by rw [show -(1 : ℝ) / 12 = -((1 : ℝ) / 12) by ring]; exact hk.le
  have hev_small : ∀ᶠ k in atTop,
      c_hi * (3584 / 10000) +
        (56 * c_hi * (Nat.factorial 6 : ℝ) / δ ^ 14) * (n k : ℝ) ^ (-(1 : ℝ) / 6) < 1 := by
    set C_s : ℝ := 56 * c_hi * (Nat.factorial 6 : ℝ) / δ ^ 14
    have h0 : c_hi * (3584 / 10000) + C_s * 0 < 1 := by
      rw [mul_zero, add_zero]; dsimp only [c_hi]; linarith
    have h := (((tendsto_rpow_neg_zero hS.tendsto_sampleSize_atTop
      (by norm_num : (0 : ℝ) < 1 / 6)).const_mul C_s).const_add
      (c_hi * (3584 / 10000))).eventually (Iio_mem_nhds h0)
    exact h.mono fun _ hk ↦ by rw [show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring]; exact hk
  let E : ℕ → Set Ω := fun k ↦
    {ω | (Matrix.isHermitian_sampleCovariance
      (stdTruncMatrix X P (p k) (n k) ω)).nthEigenvalue (p k - 1) ≤ (q : ℝ)}
  set C_tot : ℝ := 7 * (a + 1) * C_tail
  have hev_P : ∀ᶠ k in atTop, P (E k) ≤ ENNReal.ofReal (C_tot * ((n k : ℝ) ^ 2)⁻¹) := by
    filter_upwards [hev_stage2, hev_chi, hev_v_small, hev_small] with k hst2_k hchi_k hv_sm_k hsm_k
    rcases hst2_k with ⟨hsupp_k, htail_k⟩
    have hn_posN : 0 < n k := hS.sampleSize_pos k
    have hp_posN : 0 < p k := hS.featureDim_pos k
    have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hn_posN
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr hp_posN
    have hn1 : (1 : ℝ) ≤ n k := by exact_mod_cast hn_posN
    have hp_le_chi : (p k : ℝ) ≤ c_hi * (n k : ℝ) := (div_le_iff₀ hn_pos).mp hchi_k
    set v : ℝ := (n k : ℝ) ^ (-(1 : ℝ) / 12)
    have hv_pos : 0 < v := Real.rpow_pos_of_pos hn_pos _
    set M_k : ℕ := Nat.ceil (a / (2 * v))
    have hcover : a ≤ 2 * (M_k : ℝ) * v := by
      have hceil : a / (2 * v) ≤ (M_k : ℝ) := Nat.le_ceil _
      have hmul := (div_le_iff₀ (by positivity : 0 < 2 * v)).mp hceil
      linarith
    have hMk_le : (M_k : ℝ) ≤ (a + 1) * (n k : ℝ) ^ ((1 : ℝ) / 12) := by
      have hlt : (M_k : ℝ) < a / (2 * v) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hv_inv : v⁻¹ = (n k : ℝ) ^ ((1 : ℝ) / 12) := by
        dsimp only [v]; rw [← Real.rpow_neg hn_pos.le]; congr 1; norm_num
      have hn12 : (1 : ℝ) ≤ (n k : ℝ) ^ ((1 : ℝ) / 12) := Real.one_le_rpow hn1 (by norm_num)
      have ha2 : a / 2 ≤ a := by linarith
      calc (M_k : ℝ) ≤ a / (2 * v) + 1 := hlt.le
        _ = (a / 2) * v⁻¹ + 1 := by rw [div_mul_eq_div_div, div_eq_mul_inv]
        _ = (a / 2) * (n k : ℝ) ^ ((1 : ℝ) / 12) + 1 := by rw [hv_inv]
        _ ≤ a * (n k : ℝ) ^ ((1 : ℝ) / 12) + 1 * (n k : ℝ) ^ ((1 : ℝ) / 12) :=
            add_le_add (mul_le_mul_of_nonneg_right ha2 (by positivity)) (by linarith)
        _ = (a + 1) * (n k : ℝ) ^ ((1 : ℝ) / 12) := by ring
    let Zk := stdTruncMatrix X P (p k) (n k)
    let y_k : ℝ≥0 := ⟨(p k : ℝ) / (n k : ℝ), by positivity⟩
    have _ : IsProbabilityMeasure (TauCeti.Probability.marchenkoPastur y_k) :=
      TauCeti.Probability.isProbabilityMeasure_marchenkoPastur y_k
    let u_grid : ℕ → ℝ := fun l ↦ a - (2 * (l : ℝ) + 1) * v
    let v_grid : ℕ → ℝ := fun j ↦ Real.sqrt ((j : ℝ) + 1) * v
    let z_grid : ℕ → ℕ → ℂ := fun l j ↦ (u_grid l : ℂ) + (v_grid j : ℂ) * I
    let E_st : ℕ → ℕ → Set Ω := fun l j ↦
      {ω | (10000 * (n k : ℝ) * v_grid j)⁻¹ <
        ‖resolventTransform
            ((Matrix.sampleCovariance (Zk ω)).spectralMeasure
              (Matrix.isHermitian_sampleCovariance (Zk ω)) : Measure ℝ) (z_grid l j) -
          resolventTransform (TauCeti.Probability.marchenkoPastur y_k) (z_grid l j)‖}
    have hsub_bad : E k ⊆ ⋃ l ∈ Finset.range M_k, ⋃ j ∈ Finset.range 7, E_st l j := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_iUnion, not_exists] at hnot
      have herr_all : ∀ l ∈ Finset.range M_k, ∀ j ∈ Finset.range (6 + 1),
          let u := a - (2 * (l : ℝ) + 1) * v
          ‖resolventTransform
              ((Matrix.sampleCovariance (Zk ω)).spectralMeasure
                (Matrix.isHermitian_sampleCovariance (Zk ω)) : Measure ℝ)
              ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I) -
            resolventTransform (TauCeti.Probability.marchenkoPastur y_k)
              ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I)‖ ≤
            (10000 * (n k : ℝ) * v)⁻¹ := by
        intro l hl j hj u
        have hnot' : ¬ (10000 * (n k : ℝ) * v_grid j)⁻¹ <
            ‖resolventTransform
                ((Matrix.sampleCovariance (Zk ω)).spectralMeasure
                  (Matrix.isHermitian_sampleCovariance (Zk ω)) : Measure ℝ) (z_grid l j) -
              resolventTransform (TauCeti.Probability.marchenkoPastur y_k) (z_grid l j)‖ :=
          hnot l hl j hj
        have hst_le := not_lt.mp hnot'
        have hsq1 : 1 ≤ Real.sqrt ((j : ℝ) + 1) :=
          Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
        have hvj_ge : v ≤ v_grid j := by
          dsimp only [v_grid]; simpa using mul_le_mul_of_nonneg_right hsq1 hv_pos.le
        exact hst_le.trans (inv_anti₀ (by positivity)
          (mul_le_mul_of_nonneg_left hvj_ge (by positivity)))
      have hsmall_k : ((6 + 1 : ℝ) * (6 + 2 : ℝ)) * (p k : ℝ) * v *
          ((2 : ℝ) ^ 6 * (10000 * (n k : ℝ) * v)⁻¹ +
            (Nat.factorial 6 : ℝ) * v ^ (2 * 6 + 1) / δ ^ (2 * 6 + 2)) < 1 := by
        have hv14 : (n k : ℝ) * v ^ 14 = (n k : ℝ) ^ (-(1 : ℝ) / 6) := by
          dsimp only [v]
          rw [← Real.rpow_natCast ((n k : ℝ) ^ (-(1 : ℝ) / 12)) 14, ← Real.rpow_mul hn_pos.le]
          calc (n k : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 12 * (14 : ℕ))
              = (n k : ℝ) ^ (1 : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 12 * (14 : ℕ)) := by
                  rw [Real.rpow_one]
            _ = (n k : ℝ) ^ (-(1 : ℝ) / 6) := by
                rw [← Real.rpow_add hn_pos]; congr 1; norm_num
        calc ((6 + 1 : ℝ) * (6 + 2 : ℝ)) * (p k : ℝ) * v *
                ((2 : ℝ) ^ 6 * (10000 * (n k : ℝ) * v)⁻¹ +
                  (Nat.factorial 6 : ℝ) * v ^ (2 * 6 + 1) / δ ^ (2 * 6 + 2))
            ≤ ((6 + 1 : ℝ) * (6 + 2 : ℝ)) * (c_hi * (n k : ℝ)) * v *
                ((2 : ℝ) ^ 6 * (10000 * (n k : ℝ) * v)⁻¹ +
                  (Nat.factorial 6 : ℝ) * v ^ (2 * 6 + 1) / δ ^ (2 * 6 + 2)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hp_le_chi (by positivity)) hv_pos.le)
                (by positivity)
          _ = c_hi * (3584 / 10000) +
                (56 * c_hi * (Nat.factorial 6 : ℝ) / δ ^ 14) * ((n k : ℝ) * v ^ 14) := by
              rw [show (2 * 6 + 1 : ℕ) = 13 by norm_num, show (2 * 6 + 2 : ℕ) = 14 by norm_num]
              field_simp [hn_pos.ne', hv_pos.ne', hδ.ne']; ring
          _ = c_hi * (3584 / 10000) +
                (56 * c_hi * (Nat.factorial 6 : ℝ) / δ ^ 14) * (n k : ℝ) ^ (-(1 : ℝ) / 6) := by
              rw [hv14]
          _ < 1 := hsm_k
      have hge_a := le_eigenvalues₀_last_of_grid_stieltjes_err_lower
        (Matrix.posSemidef_sampleCovariance (Zk ω)) 6 M_k hsupp_k hδ hv_pos ha_pos ha_eq.le
        hcover herr_all hsmall_k
      have hle_q : (Matrix.isHermitian_sampleCovariance (Zk ω)).nthEigenvalue (p k - 1) ≤ (q : ℝ) :=
        hω
      linarith
    have hP_st (l : ℕ) (hl : l ∈ Finset.range M_k) (j : ℕ) (hj : j ∈ Finset.range 7) :
        P (E_st l j) ≤ ENNReal.ofReal (C_tail * (n k : ℝ) ^ (-(8 : ℝ) / 3)) := by
      have hu_mem : u_grid l ∈ Icc (-(1 / 2 : ℝ)) a := by
        refine ⟨?_, ?_⟩
        · have hl_lt : (l : ℝ) < a / (2 * v) := Nat.lt_ceil.mp (Finset.mem_range.mp hl)
          have h2lv : 2 * (l : ℝ) * v < a := by
            have := (lt_div_iff₀ (by positivity : 0 < 2 * v)).mp hl_lt
            linarith
          dsimp only [u_grid]; linarith [hv_sm_k]
        · dsimp only [u_grid]
          have : 0 ≤ (2 * (l : ℝ) + 1) * v := by positivity
          linarith
      have hv_mem : v_grid j ∈ Icc ((n k : ℝ) ^ (-(1 : ℝ) / 12))
          (Real.sqrt 7 * (n k : ℝ) ^ (-(1 : ℝ) / 12)) := by
        refine ⟨?_, ?_⟩
        · have hsq1 : 1 ≤ Real.sqrt ((j : ℝ) + 1) :=
            Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
          dsimp only [v_grid, v]; simpa using mul_le_mul_of_nonneg_right hsq1 hv_pos.le
        · have hj7 : (j : ℝ) + 1 ≤ 7 := by
            have : j + 1 ≤ 7 := Finset.mem_range.mp hj
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hj7) hv_pos.le
      exact htail_k (u_grid l) hu_mem (v_grid j) hv_mem
    set p_one : ℝ := C_tail * (n k : ℝ) ^ (-(8 : ℝ) / 3)
    calc P (E k)
        ≤ P (⋃ l ∈ Finset.range M_k, ⋃ j ∈ Finset.range 7, E_st l j) := measure_mono hsub_bad
      _ ≤ ∑ l ∈ Finset.range M_k, P (⋃ j ∈ Finset.range 7, E_st l j) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ l ∈ Finset.range M_k, ∑ j ∈ Finset.range 7, P (E_st l j) :=
          Finset.sum_le_sum fun l _ ↦ measure_biUnion_finset_le _ _
      _ ≤ ∑ _l ∈ Finset.range M_k, ∑ _j ∈ Finset.range 7, ENNReal.ofReal p_one :=
          Finset.sum_le_sum fun l hl ↦ Finset.sum_le_sum fun j hj ↦ hP_st l hl j hj
      _ = ENNReal.ofReal ((M_k : ℝ) * (7 * p_one)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
          rw [← ENNReal.ofReal_natCast M_k, ← ENNReal.ofReal_ofNat 7,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 7),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg M_k)]
      _ ≤ ENNReal.ofReal (C_tot * ((n k : ℝ) ^ 2)⁻¹) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc (M_k : ℝ) * (7 * p_one)
              ≤ ((a + 1) * (n k : ℝ) ^ ((1 : ℝ) / 12)) * (7 * p_one) :=
                mul_le_mul_of_nonneg_right hMk_le (by positivity)
            _ = C_tot * ((n k : ℝ) ^ ((1 : ℝ) / 12) * (n k : ℝ) ^ (-(8 : ℝ) / 3)) := by
                dsimp only [C_tot, p_one]; ring
            _ = C_tot * (n k : ℝ) ^ (-(31 : ℝ) / 12) := by
                rw [← Real.rpow_add hn_pos]; congr 2; norm_num
            _ ≤ C_tot * (n k : ℝ) ^ (-(2 : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by positivity)
            _ = C_tot * ((n k : ℝ) ^ 2)⁻¹ := by rw [Real.rpow_neg hn_pos.le, Real.rpow_two]
  have htsum : (∑' k, P (E k)) ≠ ⊤ :=
    tsum_ennreal_ne_top_of_eventually_le_ofReal (fun k ↦ measure_ne_top P (E k))
      (fun _ ↦ by positivity)
      ((summable_inv_sq_of_strictMono hS.sampleSize_pos hn_mono).mul_left C_tot) hev_P
  filter_upwards [ae_eventually_notMem htsum] with ω hω
  exact hω.mono fun _ hk ↦ not_le.mp hk

/-- Weyl perturbation bound for `nthEigenvalue j` (`j < p`) of a `p × p` Hermitian matrix:
`|hA.nthEigenvalue j - hB.nthEigenvalue j| ≤ ‖A - B‖`. -/
theorem abs_nthEigenvalue_sub_le_norm {p j : ℕ} (hj : j < p)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |hA.nthEigenvalue j - hB.nthEigenvalue j| ≤ ‖A - B‖ := by
  have hj_card : j < Fintype.card (Fin p) := by simpa using hj
  rw [hA.nthEigenvalue_of_lt hj_card, hB.nthEigenvalue_of_lt hj_card]
  exact hA.abs_eigenvalues₀_sub_le_norm hB ⟨j, hj_card⟩

/-- Identity `anisotropicSampleCovariance 1 Z = sampleCovariance Z`. -/
private theorem anisotropicSampleCovariance_one {p n : ℕ} (Z : Matrix (Fin p) (Fin n) ℝ) :
    Matrix.anisotropicSampleCovariance (1 : Matrix (Fin p) (Fin p) ℝ) Z =
      Matrix.sampleCovariance Z := by
  rw [Matrix.anisotropicSampleCovariance_eq_sampleCovariance_mul, CFC.sqrt_one, Matrix.one_mul]

/-- Norm perturbation bound for `sampleCovariance`:
`‖sampleCovariance Z₁ - sampleCovariance Z₂‖ ≤`
`‖n^(-1/2) (Z₁ - Z₂)‖ * (‖n^(-1/2) Z₁‖ + ‖n^(-1/2) Z₂‖)`. -/
private theorem l2_opNorm_sampleCovariance_sub_le {p n : ℕ}
    (Z₁ Z₂ : Matrix (Fin p) (Fin n) ℝ) :
    ‖Matrix.sampleCovariance Z₁ - Matrix.sampleCovariance Z₂‖ ≤
      ‖(Real.sqrt (n : ℝ))⁻¹ • (Z₁ - Z₂)‖ *
        (‖(Real.sqrt (n : ℝ))⁻¹ • Z₁‖ + ‖(Real.sqrt (n : ℝ))⁻¹ • Z₂‖) := by
  have hB1 : ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ ≤ 1 := l2_opNorm_one_le_lower p
  have h := Matrix.l2_opNorm_anisotropicSampleCovariance_sub_le
    (Matrix.PosSemidef.one (n := Fin p) (R := ℝ)) Z₁ Z₂
  rw [anisotropicSampleCovariance_one, anisotropicSampleCovariance_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hB1 (norm_nonneg _)).trans_eq (one_mul _)) (by positivity))

private theorem spectralMeasure_one {m : ℕ} [Nonempty (Fin m)] :
    (1 : Matrix (Fin m) (Fin m) ℝ).spectralMeasure Matrix.PosSemidef.one.isHermitian =
      ⟨Measure.dirac 1, inferInstance⟩ := by
  set hH : (1 : Matrix (Fin m) (Fin m) ℝ).IsHermitian := Matrix.PosSemidef.one.isHermitian
  have heig : ∀ i : Fin m, hH.eigenvalues i = 1 := fun i ↦ by
    set v : Fin m → ℝ := (hH.eigenvectorBasis i).ofLp
    have hmul := hH.mulVec_eigenvectorBasis i
    rw [Matrix.one_mulVec] at hmul
    have hnorm : v ≠ 0 := by
      intro hv0
      have h1 := hH.eigenvectorBasis.orthonormal.1 i
      have h0 : ‖hH.eigenvectorBasis i‖ = 0 := by
        rw [EuclideanSpace.norm_eq]; simp [v, hv0]
      linarith
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hnorm
    have hpt := congrFun hmul l
    simp only [Pi.smul_apply, smul_eq_mul] at hpt
    exact mul_right_cancel₀ hl (by linarith)
  ext s hs
  simp only [ProbabilityMeasure.coe_mk]
  rw [Matrix.spectralMeasure_apply _ _ hs, Measure.dirac_apply' _ hs]
  simp only [heig, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : ((m : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_fin m ▸ (Fintype.card_pos (α := Fin m)).ne')
  rw [← mul_assoc, ENNReal.inv_mul_cancel hm_ne (ENNReal.natCast_ne_top m), one_mul]

/-- **Bai–Yin Almost-Sure Lower Spectral Edge for Isotropic Sample Covariance Matrices**
(Bai–Yin, 1993, Theorem 2): under a Marchenko–Pastur schedule `p k / n k → c > 0` with strictly
increasing sample sizes `StrictMono n` and a standardized fourth-moment i.i.d. array `X` with bound
`M₄ > 0`, the smallest eigenvalue `λ_{p_k - 1}(S_k)` of `sampleCovariance (nestedMatrixSlice X ...)`
converges almost surely to `(1 - √c)²` (`marchenkoPasturLowerEdge c`) when `c ≤ 1` and to `0` when
`1 < c`. -/
theorem ae_tendsto_nthEigenvalue_pred_sampleCovariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (Matrix.isHermitian_sampleCovariance
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue (p k - 1))
      atTop (𝓝 (if c ≤ 1 then marchenkoPasturLowerEdge c else 0)) := by
  have : ∀ k, Nonempty (Fin (n k)) := fun k ↦ Fin.pos_iff_nonempty.mp (hS.sampleSize_pos k)
  split_ifs with hc1
  swap
  · push Not at hc1
    have hev_gt : ∀ᶠ k in atTop, 1 < (p k : ℝ) / (n k : ℝ) :=
      hS.tendsto_aspectRatio.eventually (Ioi_mem_nhds hc1)
    refine ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [hev_gt] with k hk
    have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (hS.sampleSize_pos k)
    have hlt_real : (n k : ℝ) < (p k : ℝ) := by
      have := (lt_div_iff₀ hn_pos).mp hk; linarith
    have hlt_nat : n k < p k := by exact_mod_cast hlt_real
    have hp_pos : 0 < p k := hS.featureDim_pos k
    have hpred_lt : p k - 1 < Fintype.card (Fin (p k)) := by simp; omega
    set Zk := nestedMatrixSlice X (p k) (n k) ω
    set S := Matrix.sampleCovariance Zk
    have hSH := Matrix.isHermitian_sampleCovariance Zk
    have hge : 0 ≤ hSH.nthEigenvalue (p k - 1) :=
      (Matrix.posSemidef_sampleCovariance _).nthEigenvalue_nonneg _
    have hrank : S.rank ≤ n k := by
      have hfac : S = ((n k : ℝ)⁻¹ • Zk) * Zkᴴ := by
        dsimp only [S]
        rw [Matrix.sampleCovariance_def, Fintype.card_fin, one_div, Matrix.smul_mul]
      rw [hfac]
      exact (Matrix.rank_mul_le_left _ _).trans
        (by simpa [Fintype.card_fin] using Matrix.rank_le_width ((n k : ℝ)⁻¹ • Zk))
    have hle : hSH.nthEigenvalue (p k - 1) ≤ 0 := by
      rw [hSH.nthEigenvalue_of_lt hpred_lt]
      exact hSH.eigenvalues₀_nonpos_of_rank_le hrank ⟨p k - 1, hpred_lt⟩ (by simp; omega)
    exact (le_antisymm hle hge).symm
  set a_lim : ℝ := marchenkoPasturLowerEdge c
  set B1 : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ := fun _ ↦ 1
  have hB1_psd : ∀ k, (B1 k).PosSemidef := fun _ ↦ Matrix.PosSemidef.one
  have hB1_norm : ∀ᶠ k in atTop, ‖B1 k‖ ≤ 1 :=
    Eventually.of_forall fun _ ↦ l2_opNorm_one_le_lower _
  have hB1_spec : Tendsto (fun k ↦ (B1 k).spectralMeasure (hB1_psd k).isHermitian)
      atTop (𝓝 (⟨Measure.dirac 1, isCompactNonnegProbMeasure_dirac_one.isProbabilityMeasure⟩ :
        ProbabilityMeasure ℝ)) := by
    have h1 : ∀ k, (B1 k).spectralMeasure (hB1_psd k).isHermitian =
        ⟨Measure.dirac 1, inferInstance⟩ := fun _ ↦ spectralMeasure_one
    simp_rw [h1]; exact tendsto_const_nhds
  have hweak := ae_tendsto_spectralMeasure_anisotropicSampleCovariance_stdTrunc
    hS hn_mono hM₄ hB1_psd isCompactNonnegProbMeasure_dirac_one zero_le_one hB1_norm hB1_spec hX
  have htrunc := ae_tendsto_l2_opNorm_nestedMatrixSlice_sub_stdTruncMatrix hS hn_mono hM₄ hX
  have hop := ae_eventually_l2_opNorm_stdTruncMatrix_le hS hn_mono hX
  have hae_lo_tr : ∀ᵐ ω ∂P, ∀ q : ℚ, (q : ℝ) < a_lim → ∀ᶠ k in atTop,
      (q : ℝ) < (Matrix.isHermitian_sampleCovariance
        (stdTruncMatrix X P (p k) (n k) ω)).nthEigenvalue (p k - 1) := by
    by_cases hclt : c < 1
    · exact ae_all_iff.mpr fun q ↦ by
        by_cases hq : (q : ℝ) < a_lim
        · filter_upwards [ae_lower_stdTrunc hS hclt hn_mono hM₄ hX q hq] with ω hω _; exact hω
        · exact ae_of_all _ fun _ h ↦ absurd h hq
    · have hceq1 : c = 1 := le_antisymm hc1 (not_lt.mp hclt)
      have ha0 : a_lim = 0 := by
        dsimp only [a_lim]; rw [hceq1, marchenkoPasturLowerEdge_def, Real.sqrt_one, sub_self, sq,
          mul_zero]
      exact ae_of_all _ fun ω q hq ↦ Eventually.of_forall fun k ↦ by
        rw [ha0] at hq
        exact hq.trans_le ((Matrix.posSemidef_sampleCovariance _).nthEigenvalue_nonneg _)
  set yc : ℝ≥0 := ⟨c, hS.aspectRatio_pos.le⟩
  have _ : IsProbabilityMeasure (TauCeti.Probability.marchenkoPastur yc) :=
    TauCeti.Probability.isProbabilityMeasure_marchenkoPastur yc
  have hyc_le1 : yc ≤ 1 := by exact_mod_cast hc1
  have hmp_eq : generalizedMarchenkoPasturMeasure c (Measure.dirac 1) =
      TauCeti.Probability.marchenkoPastur yc := by
    rw [generalizedMarchenkoPasturMeasure_dirac hS.aspectRatio_pos zero_le_one]
    have hid : (fun x : ℝ ↦ 1 * x) = id := funext one_mul
    rw [hid, Measure.map_id]
    exact (marchenkoPasturMeasure_coe_nnreal yc).symm ▸ rfl
  have ha_supp : a_lim ∈ (TauCeti.Probability.marchenkoPastur yc).support := by
    rw [TauCeti.Probability.support_marchenkoPastur_of_le_one hyc_le1]
    refine ⟨?_, ?_⟩
    · dsimp only [a_lim, yc]; rw [marchenkoPasturLowerEdge_def]; exact le_rfl
    · dsimp only [a_lim]; rw [marchenkoPasturLowerEdge_def]
      change (1 - Real.sqrt c) ^ 2 ≤ (1 + Real.sqrt c) ^ 2
      nlinarith [Real.sqrt_nonneg c]
  filter_upwards [hweak, htrunc, hop, hae_lo_tr] with ω hω_weak hω_trunc hω_op hω_lo
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev_pert : ∀ᶠ k in atTop,
      ‖Matrix.sampleCovariance (nestedMatrixSlice X (p k) (n k) ω) -
        Matrix.sampleCovariance (stdTruncMatrix X P (p k) (n k) ω)‖ < ε / 2 := by
    have hnorm_diff : Tendsto (fun k ↦
        ‖(Real.sqrt (n k : ℝ))⁻¹ • (nestedMatrixSlice X (p k) (n k) ω -
            stdTruncMatrix X P (p k) (n k) ω)‖ *
          (2 * Real.sqrt (32 * ((Nat.ceil c + 1 : ℕ) : ℝ)) + 1)) atTop (𝓝 0) := by
      simpa using hω_trunc.mul_const (2 * Real.sqrt (32 * ((Nat.ceil c + 1 : ℕ) : ℝ)) + 1)
    filter_upwards [hω_op, hω_trunc.eventually (Iio_mem_nhds zero_lt_one),
      hnorm_diff.eventually (Iio_mem_nhds (half_pos hε))] with k hop_k htr1 hnd
    have hraw_le : ‖(Real.sqrt (n k : ℝ))⁻¹ • nestedMatrixSlice X (p k) (n k) ω‖ ≤
        Real.sqrt (32 * ((Nat.ceil c + 1 : ℕ) : ℝ)) + 1 := by
      have hsplit : (Real.sqrt (n k : ℝ))⁻¹ • nestedMatrixSlice X (p k) (n k) ω =
          (Real.sqrt (n k : ℝ))⁻¹ • (nestedMatrixSlice X (p k) (n k) ω -
            stdTruncMatrix X P (p k) (n k) ω) +
          (Real.sqrt (n k : ℝ))⁻¹ • stdTruncMatrix X P (p k) (n k) ω := by
        rw [smul_sub, sub_add_cancel]
      rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)
    exact (l2_opNorm_sampleCovariance_sub_le _ _).trans_lt
      ((mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)).trans_lt hnd)
  obtain ⟨q_lo, hq_lo1, hq_lo2⟩ := exists_rat_btwn (show a_lim - ε / 2 < a_lim by linarith)
  have hev_lo_raw : ∀ᶠ k in atTop,
      a_lim - ε < (Matrix.isHermitian_sampleCovariance
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue (p k - 1) := by
    filter_upwards [hω_lo q_lo hq_lo2, hev_pert] with k hk_lo hk_pert
    have hp_pos : 0 < p k := hS.featureDim_pos k
    have hweyl := abs_nthEigenvalue_sub_le_norm (show p k - 1 < p k by omega)
      (Matrix.isHermitian_sampleCovariance (nestedMatrixSlice X (p k) (n k) ω))
      (Matrix.isHermitian_sampleCovariance (stdTruncMatrix X P (p k) (n k) ω))
    linarith [(abs_le.mp (hweyl.trans hk_pert.le)).1]
  let φ : ℝ → ℝ := fun x ↦ max 0 (min 1 (((a_lim + ε / 2) - x) / (ε / 4)))
  have hφ_cont : Continuous φ :=
    continuous_const.max (continuous_const.min
      ((continuous_const.sub continuous_id).div_const (ε / 4)))
  have hφ_nn (x : ℝ) : 0 ≤ φ x := le_max_left 0 _
  have hφ_le1 (x : ℝ) : φ x ≤ 1 := max_le zero_le_one (min_le_left 1 _)
  have hφ_bdd (x : ℝ) : ‖φ x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn x)]; exact hφ_le1 x
  let bcf := BoundedContinuousFunction.ofNormedAddCommGroup φ hφ_cont 1 hφ_bdd
  have hint_pos : 0 < ∫ x, bcf x ∂TauCeti.Probability.marchenkoPastur yc := by
    have hpos_open : 0 < TauCeti.Probability.marchenkoPastur yc (Iio (a_lim + ε / 4)) :=
      (Measure.mem_support_iff_forall a_lim).mp ha_supp (Iio (a_lim + ε / 4))
        (isOpen_Iio.mem_nhds (show a_lim < a_lim + ε / 4 by linarith))
    have hreal_pos : 0 < (TauCeti.Probability.marchenkoPastur yc).real (Iio (a_lim + ε / 4)) :=
      ENNReal.toReal_pos hpos_open.ne' (measure_ne_top _ _)
    have hle : ∫ x, (Iio (a_lim + ε / 4)).indicator (fun _ ↦ (1 : ℝ)) x
        ∂TauCeti.Probability.marchenkoPastur yc ≤
        ∫ x, bcf x ∂TauCeti.Probability.marchenkoPastur yc := by
      refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Iio)
        (bcf.integrable (μ := TauCeti.Probability.marchenkoPastur yc)) fun x ↦ ?_
      by_cases hx : x ∈ Iio (a_lim + ε / 4)
      · rw [Set.indicator_of_mem hx]
        have hge : 1 ≤ ((a_lim + ε / 2) - x) / (ε / 4) := by
          rw [one_le_div (by positivity)]; linarith [Set.mem_Iio.mp hx]
        simp [bcf, φ, min_eq_left hge]
      · rw [Set.indicator_of_notMem hx]; exact hφ_nn x
    rw [integral_indicator_const _ measurableSet_Iio, smul_eq_mul, mul_one] at hle
    exact hreal_pos.trans_le hle
  have hint_lim : Tendsto (fun k ↦ ∫ x, bcf x ∂((Matrix.sampleCovariance
        (stdTruncMatrix X P (p k) (n k) ω)).spectralMeasure
      (Matrix.isHermitian_sampleCovariance
        (stdTruncMatrix X P (p k) (n k) ω)) : Measure ℝ)) atTop
      (𝓝 (∫ x, bcf x ∂TauCeti.Probability.marchenkoPastur yc)) := by
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hω_weak) bcf
    simp only [ProbabilityMeasure.coe_mk, hmp_eq] at h
    refine h.congr fun k ↦ ?_
    have heq : (Matrix.anisotropicSampleCovariance (B1 k)
          (stdTruncMatrix X P (p k) (n k) ω)).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance _ _) =
        (Matrix.sampleCovariance (stdTruncMatrix X P (p k) (n k) ω)).spectralMeasure
          (Matrix.isHermitian_sampleCovariance _) :=
      Matrix.spectralMeasure_eq_of_charpoly_eq _ _
        (congrArg Matrix.charpoly (anisotropicSampleCovariance_one _))
    exact congrArg (fun ν : ProbabilityMeasure ℝ ↦ ∫ x, bcf x ∂(ν : Measure ℝ)) heq
  have hev_up_raw : ∀ᶠ k in atTop,
      (Matrix.isHermitian_sampleCovariance
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue (p k - 1) < a_lim + ε := by
    filter_upwards [hint_lim.eventually (Ioi_mem_nhds hint_pos), hev_pert] with k hpos_k hk_pert
    set St := Matrix.sampleCovariance (stdTruncMatrix X P (p k) (n k) ω)
    have hSt_H := Matrix.isHermitian_sampleCovariance (stdTruncMatrix X P (p k) (n k) ω)
    rw [Matrix.integral_spectralMeasure St hSt_H, Fintype.card_fin, smul_eq_mul] at hpos_k
    have hp_pos : 0 < p k := hS.featureDim_pos k
    have hex_i : ∃ i : Fin (p k), hSt_H.eigenvalues i < a_lim + ε / 2 := by
      by_contra hall
      push Not at hall
      have hsum0 : ∑ i : Fin (p k), bcf (hSt_H.eigenvalues i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hle : ((a_lim + ε / 2) - hSt_H.eigenvalues i) / (ε / 4) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith [hall i]) (by positivity)
          simp [bcf, φ, max_eq_left ((min_le_right _ _).trans hle)]
      rw [hsum0, mul_zero] at hpos_k
      exact lt_irrefl 0 hpos_k
    obtain ⟨i, hi⟩ := hex_i
    have hlt_tr : hSt_H.nthEigenvalue (p k - 1) < a_lim + ε / 2 := by
      have hpred_lt : p k - 1 < Fintype.card (Fin (p k)) := by simp; omega
      rw [hSt_H.nthEigenvalue_of_lt hpred_lt]
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (p k))))
      have heq : hSt_H.eigenvalues i = hSt_H.eigenvalues₀ (e.symm i) := by
        simpa [e] using hSt_H.eigenvalues_apply_equivOfCardEq (e.symm i)
      have hle : hSt_H.eigenvalues₀ ⟨p k - 1, hpred_lt⟩ ≤ hSt_H.eigenvalues₀ (e.symm i) :=
        hSt_H.eigenvalues₀_antitone (by
          change (e.symm i).val ≤ p k - 1
          have := (e.symm i).isLt; simp at this; omega)
      linarith
    have hweyl := abs_nthEigenvalue_sub_le_norm (show p k - 1 < p k by omega)
      (Matrix.isHermitian_sampleCovariance (nestedMatrixSlice X (p k) (n k) ω)) hSt_H
    linarith [(abs_le.mp (hweyl.trans hk_pert.le)).2]
  filter_upwards [hev_lo_raw, hev_up_raw] with k hlo hup
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Specialization of `ae_tendsto_nthEigenvalue_pred_sampleCovariance` to the non-singular
Marchenko–Pastur regime `0 < c ≤ 1`, where the almost-sure limit of `λ_{p_k - 1}(S_k)` is
`marchenkoPasturLowerEdge c = (1 - √c)²`. -/
theorem ae_tendsto_nthEigenvalue_pred_sampleCovariance_of_le_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hc_le1 : c ≤ 1) (hn_mono : StrictMono n)
    (hM₄ : 0 < M₄) {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (Matrix.isHermitian_sampleCovariance
        (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue (p k - 1))
      atTop (𝓝 (marchenkoPasturLowerEdge c)) := by
  have h := ae_tendsto_nthEigenvalue_pred_sampleCovariance hS hn_mono hM₄ hX
  rwa [ite_eq_left hc_le1] at h

end ProbabilityTheory

