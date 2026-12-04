module

public import PaperLib.Probability.SpikedSampleCovariance.ScaledResolvent

/-!
# Quantitative Stage-0 Silverstein Bias Bounds

This module proves the unified Stage-0 Silverstein mean estimate
`ProbabilityTheory.silverstein_weighted_mean_bound` and its two primary consequences:

1. `ProbabilityTheory.silverstein_stage0_residual_bound` (`M = 1`), giving an explicit
   `O(n^{-1/2} v^{-3} + n^{-1} v^{-4})` bound on the Silverstein equation residual for
   `m̄ = E[m_n(z)]`.
2. `ProbabilityTheory.silverstein_stage0_B_trace_bound` (`M = Bℂ`), giving the matching
   quantitative bound on `‖n⁻¹ tr(R₀ * Bℂ) - n⁻¹ E[tr(D * Bℂ)]‖`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-- **Unified quantitative Stage-0 Silverstein weighted mean bound**: for a standardized bounded
matrix `Z`, PSD `B`, `z ∈ ℂ⁺`, `m̄ = E[m_n(z)]`, `R₀ = silversteinApproxInv B z m̄`, and any
right-multiplier `M : Matrix (Fin p) (Fin p) ℂ`, `‖n⁻¹ E[tr((R₀ - D) * M)]‖` is bounded explicitly
in terms of `‖M‖`, `‖R₀‖`, `‖B‖`, `‖z‖/v`, `M4`, `p/n`, and `n`. -/
theorem silverstein_weighted_mean_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) (M : Matrix (Fin p) (Fin p) ℂ) :
    let m : Ω → ℂ := fun ω ↦ resolventTransform
      ((Matrix.companionSampleCovariance B (Z ω)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hB (Z ω)) : Measure ℝ) z
    let mbar : ℂ := ∫ ω, m ω ∂P
    let R₀ := silversteinApproxInv B z mbar
    ‖((n : ℂ)⁻¹) * ∫ ω, ((R₀ - gramRes (scaledSqrtMul B (Z ω)) z) * M).trace ∂P‖ ≤
      ‖M‖ * ‖R₀‖ * ‖B‖ * (‖z‖ / z.im) *
        (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
            (Real.sqrt (n : ℝ) * z.im) +
          (1 + 32 * burkholderEvenConst 1) / ((n : ℝ) * z.im)) := by
  intro m mbar R₀
  have ⟨hzm_nn, _, hmbar_norm⟩ := mean_companionStieltjes_props hB hZ.aemeasurable_entry hz
  have ⟨hinv, _⟩ := isUnit_and_l2_opNorm_silversteinApproxInv_of_im_nonneg hB hz hzm_nn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  set Bℂ : Matrix (Fin p) (Fin p) ℂ := B.map Complex.ofReal
  set Tℂ : Matrix (Fin p) (Fin p) ℂ := (CFC.sqrt B).map Complex.ofReal
  have hT_herm : Tℂ.IsHermitian :=
    Matrix.bbpHerm_map_ofReal (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).1
  have hT_sq : Tℂ * Tℂ = Bℂ := by
    have h1 := CFC.sqrt_mul_sqrt_self B hB.nonneg
    have hB_eq : Bℂ = (CFC.sqrt B * CFC.sqrt B).map Complex.ofReal := by
      dsimp only [Bℂ]; rw [h1]
    rw [hB_eq]
    ext i j
    simp only [Tℂ, Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have hT_norm : ‖Tℂ‖ = Real.sqrt ‖B‖ := by
    rw [l2_opNorm_map_ofReal_eq, l2_opNorm_cfc_sqrt_eq hB]
  have hBℂ_norm : ‖Bℂ‖ = ‖B‖ := l2_opNorm_map_ofReal_eq B
  let cols : Ω → Fin n → Fin p → ℝ := fun ω j i ↦ Z ω i j
  let μ : Fin n → Measure (Fin p → ℝ) := fun j ↦ P.map (fun ω i ↦ Z ω i j)
  have hcols_meas : AEMeasurable cols P :=
    aemeasurable_pi_iff.2 (aemeasurable_cols_of_entries hZ.aemeasurable_entry)
  have hmap : P.map cols = Measure.pi μ :=
    (iIndepFun_cols_of_iIndepFun_entries hZ.aemeasurable_entry hZ.iIndepFun).map_fun_eq_pi_map
      (aemeasurable_cols_of_entries hZ.aemeasurable_entry)
  let Yof : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin n) ℝ :=
    fun Y ↦ scaledSqrtMul B (matrixOfCols Y)
  let tD : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦
    ((n : ℂ)⁻¹) * (gramRes (Yof Y) z * (Bℂ * R₀ * M)).trace
  let tDj : Fin n → (Fin n → Fin p → ℝ) → ℂ := fun j Y ↦
    ((n : ℂ)⁻¹) * (gramRes (zeroCol (Yof Y) j) z * (Bℂ * R₀ * M)).trace
  let qj : Fin n → (Fin n → Fin p → ℝ) → ℂ := fun j Y ↦
    star (colVecC (Yof Y) j) ⬝ᵥ
      ((R₀ * M * gramRes (zeroCol (Yof Y) j) z) *ᵥ colVecC (Yof Y) j)
  let Aj : Fin n → (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℂ := fun j Y ↦
    Tℂ * R₀ * M * gramRes (zeroCol (Yof Y) j) z * Tℂ
  have hmn_eq (ω : Ω) : ((n : ℂ)⁻¹) * (compRes (Yof (cols ω)) z).trace = m ω := by
    dsimp only [Yof, cols, m]
    rw [matrixOfCols_cols,
      resolventTransform_companionSampleCovariance_eq_trace_compRes hB (Z ω) hz.ne']
  have hterm_decomp (ω : Ω) :
      ((n : ℂ)⁻¹) * ((R₀ - gramRes (scaledSqrtMul B (Z ω)) z) * M).trace =
        ((n : ℂ)⁻¹) * ∑ j : Fin n, looBeta (Yof (cols ω)) j z *
            (qj j (cols ω) - tDj j (cols ω)) +
        ((n : ℂ)⁻¹) * ∑ j : Fin n, looBeta (Yof (cols ω)) j z *
            (tDj j (cols ω) - tD (cols ω)) +
        (-z * (m ω - mbar)) * tD (cols ω) := by
    have hYeq : Yof (cols ω) = scaledSqrtMul B (Z ω) := by simp [Yof, cols]
    rw [← hYeq, silverstein_weighted_trace_identity (Yof (cols ω)) hz.ne' hinv M]
    have hsum_beta : ((n : ℂ)⁻¹) * ∑ j : Fin n, looBeta (Yof (cols ω)) j z = -z * m ω := by
      have htr := trace_compRes_eq_neg_inv_sum_looBeta (Yof (cols ω)) hz.ne'
      rw [← hmn_eq ω, htr]
      have hz0 : z ≠ 0 := fun h ↦ hz.ne' (by simp [h])
      field_simp [hn_ne, hz0]
    have htD_eq : (gramRes (Yof (cols ω)) z * Bℂ * R₀ * M).trace =
        (n : ℂ) * tD (cols ω) := by
      dsimp only [tD]; simp only [Matrix.mul_assoc]; field_simp [hn_ne]
    rw [htD_eq]
    have h1 :
        ((n : ℂ)⁻¹) * ∑ j : Fin n,
            looBeta (Yof (cols ω)) j z * (qj j (cols ω) - tDj j (cols ω)) +
        ((n : ℂ)⁻¹) * ∑ j : Fin n,
            looBeta (Yof (cols ω)) j z * (tDj j (cols ω) - tD (cols ω)) =
        ((n : ℂ)⁻¹) * ∑ j : Fin n, looBeta (Yof (cols ω)) j z * qj j (cols ω) -
        (((n : ℂ)⁻¹) * ∑ j : Fin n, looBeta (Yof (cols ω)) j z) * tD (cols ω) := by
      rw [← mul_add, ← Finset.sum_add_distrib, mul_assoc ((n : ℂ)⁻¹), Finset.sum_mul, ← mul_sub,
        ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, hsum_beta]
    field_simp [hn_ne]; ring
  have hBRM_norm : ‖Bℂ * R₀ * M‖ ≤ ‖B‖ * ‖R₀‖ * ‖M‖ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans
        (by rw [hBℂ_norm])) (norm_nonneg M))
  have htD_int : Integrable (fun ω ↦ tD (cols ω)) P := by
    have hm : AEMeasurable (fun ω ↦ tD (cols ω)) P :=
      (measurable_const.mul (measurable_trace_gramRes_mul B (Bℂ * R₀ * M) z)).comp_aemeasurable
        hcols_meas
    refine Integrable.of_bound hm.aestronglyMeasurable
      ((n : ℝ)⁻¹ * ((p : ℝ) * (‖Bℂ * R₀ * M‖ / z.im))) (ae_of_all _ fun ω ↦ ?_)
    dsimp only [tD]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_trace_gramRes_mul_le _ hz _) (inv_nonneg.mpr hn_pos.le)
  have hm_int := integrable_resolventTransform_companionSampleCovariance hB hZ.aemeasurable_entry
    hz.ne'
  -- Common properties of `Aj`, `qj`, and `tDj`
  have hq_sub (j : Fin n) (Y : Fin n → Fin p → ℝ) :
      qj j Y - tDj j Y =
        ((n : ℂ)⁻¹) *
          (star (fun i ↦ (Y j i : ℂ)) ⬝ᵥ (Aj j Y *ᵥ fun i ↦ (Y j i : ℂ)) -
            (Aj j Y).trace) := by
    have hcol := colVecC_scaledSqrtMul_eq B (matrixOfCols Y) j
    have hq_eq : qj j Y = ((n : ℂ)⁻¹) *
        (star (fun i ↦ (Y j i : ℂ)) ⬝ᵥ (Aj j Y *ᵥ fun i ↦ (Y j i : ℂ))) := by
      dsimp only [qj, Yof, Aj]
      rw [hcol]
      simp only [matrixOfCols_apply, star_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
        Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hsqrt_inv :
          ((Real.sqrt (n : ℝ) : ℂ)⁻¹) * ((Real.sqrt (n : ℝ) : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n),
          Complex.ofReal_natCast]
      have hT_dot : star (Tℂ *ᵥ fun i ↦ (Y j i : ℂ)) ⬝ᵥ
          ((R₀ * M * gramRes (zeroCol (scaledSqrtMul B (matrixOfCols Y)) j) z) *ᵥ
            (Tℂ *ᵥ fun i ↦ (Y j i : ℂ))) =
          star (fun i ↦ (Y j i : ℂ)) ⬝ᵥ
            ((Tℂ * R₀ * M * gramRes (zeroCol (scaledSqrtMul B (matrixOfCols Y)) j) z * Tℂ) *ᵥ
              fun i ↦ (Y j i : ℂ)) := by
        rw [Matrix.star_mulVec, hT_herm.eq, ← Matrix.dotProduct_mulVec]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [← mul_assoc, hsqrt_inv]
      exact congrArg ((n : ℂ)⁻¹ * ·) hT_dot
    have ht_eq : tDj j Y = ((n : ℂ)⁻¹) * (Aj j Y).trace := by
      dsimp only [tDj, Aj]
      congr 1
      rw [← hT_sq]
      calc (gramRes (zeroCol (Yof Y) j) z * (Tℂ * Tℂ * R₀ * M)).trace
          = ((gramRes (zeroCol (Yof Y) j) z * Tℂ) * (Tℂ * R₀ * M)).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((Tℂ * R₀ * M) * (gramRes (zeroCol (Yof Y) j) z * Tℂ)).trace :=
            Matrix.trace_mul_comm _ _
        _ = (Tℂ * R₀ * M * gramRes (zeroCol (Yof Y) j) z * Tℂ).trace := by
            simp only [Matrix.mul_assoc]
    rw [hq_eq, ht_eq, ← mul_sub]
  have hAj_indep (j : Fin n) (Y : Fin n → Fin p → ℝ) (u : Fin p → ℝ) :
      Aj j (Function.update Y j u) = Aj j Y := by
    dsimp only [Aj, Yof]
    rw [zeroCol_scaledSqrtMul_eq, zeroCol_scaledSqrtMul_eq, Function.update_idem]
  have hAj_norm (j : Fin n) (Y : Fin n → Fin p → ℝ) :
      ‖Aj j Y‖ ≤ ‖B‖ * ‖R₀‖ * ‖M‖ / z.im := by
    dsimp only [Aj]
    have hD := l2_opNorm_gramRes_le (zeroCol (Yof Y) j) hz.ne'
    rw [abs_of_pos hz] at hD
    calc ‖Tℂ * R₀ * M * gramRes (zeroCol (Yof Y) j) z * Tℂ‖
        ≤ ‖Tℂ * R₀ * M * gramRes (zeroCol (Yof Y) j) z‖ * ‖Tℂ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Tℂ * R₀ * M‖ * ‖gramRes (zeroCol (Yof Y) j) z‖) * ‖Tℂ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖Tℂ‖ * ‖R₀‖ * ‖M‖) * z.im⁻¹) * ‖Tℂ‖ := by
          gcongr
          exact (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ = (‖Tℂ‖ * ‖Tℂ‖) * ‖R₀‖ * ‖M‖ / z.im := by ring
      _ = ‖B‖ * ‖R₀‖ * ‖M‖ / z.im := by rw [hT_norm, Real.mul_self_sqrt (norm_nonneg B)]
  have hAj_frob (j : Fin n) (Y : Fin n → Fin p → ℝ) :
      Matrix.frobeniusSqC (Aj j Y) ≤ (p : ℝ) * (‖B‖ * ‖R₀‖ * ‖M‖ / z.im) ^ 2 := by
    dsimp only [Aj]
    have hD_frob : Matrix.frobeniusSqC (gramRes (zeroCol (Yof Y) j) z) ≤ (p : ℝ) / z.im ^ 2 := by
      rw [frobeniusSqC_gramRes_eq _ hz.ne']
      have him_tr : (gramRes (zeroCol (Yof Y) j) z).trace.im ≤ (p : ℝ) / z.im := by
        refine (Complex.abs_im_le_norm _).trans' (le_abs_self _) |>.trans ?_
        simpa [Matrix.mul_one, norm_one, div_eq_mul_inv] using
          norm_trace_gramRes_mul_le (zeroCol (Yof Y) j) hz 1
      calc (gramRes (zeroCol (Yof Y) j) z).trace.im / z.im
          ≤ ((p : ℝ) / z.im) / z.im := div_le_div_of_nonneg_right him_tr hz.le
        _ = (p : ℝ) / z.im ^ 2 := by ring
    have h1 := frobeniusSqC_mul_le_right
      (Tℂ * R₀ * M * gramRes (zeroCol (Yof Y) j) z) Tℂ
    have h2 := frobeniusSqC_mul_le_left (Tℂ * R₀ * M) (gramRes (zeroCol (Yof Y) j) z)
    have hTRM : ‖Tℂ * R₀ * M‖ ≤ ‖Tℂ‖ * ‖R₀‖ * ‖M‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    calc Matrix.frobeniusSqC (Tℂ * R₀ * M * gramRes (zeroCol (Yof Y) j) z * Tℂ)
        ≤ ‖Tℂ‖ ^ 2 * Matrix.frobeniusSqC (Tℂ * R₀ * M * gramRes (zeroCol (Yof Y) j) z) := h1
      _ ≤ ‖Tℂ‖ ^ 2 * (‖Tℂ * R₀ * M‖ ^ 2 *
            Matrix.frobeniusSqC (gramRes (zeroCol (Yof Y) j) z)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ ≤ ‖Tℂ‖ ^ 2 * ((‖Tℂ‖ * ‖R₀‖ * ‖M‖) ^ 2 * ((p : ℝ) / z.im ^ 2)) := by
          gcongr
          exact Matrix.frobeniusSqC_nonneg _
      _ = (p : ℝ) * ((‖Tℂ‖ ^ 2) * ‖R₀‖ * ‖M‖ / z.im) ^ 2 := by ring
      _ = (p : ℝ) * (‖B‖ * ‖R₀‖ * ‖M‖ / z.im) ^ 2 := by
          rw [hT_norm, Real.sq_sqrt (norm_nonneg B)]
  have hAj_meas (j : Fin n) : Measurable (fun Y : Fin n → Fin p → ℝ ↦ Aj j Y) := by
    have hmD := measurable_gramRes_zeroCol_matrixOfCols B j z
    refine Measurable.of_eval_matrix _ fun a b ↦ ?_
    dsimp only [Aj, Yof]
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun c _ ↦ (Finset.measurable_sum _ fun d _ ↦
      measurable_const.mul (Matrix.measurable_apply.comp hmD)).mul measurable_const
  have hqt_meas (j : Fin n) : Measurable (fun Y : Fin n → Fin p → ℝ ↦ qj j Y - tDj j Y) := by
    have hrew : (fun Y : Fin n → Fin p → ℝ ↦ qj j Y - tDj j Y) =
        fun Y ↦ ((n : ℂ)⁻¹) * (star (fun i ↦ (Y j i : ℂ)) ⬝ᵥ
          (Aj j Y *ᵥ fun i ↦ (Y j i : ℂ)) - (Aj j Y).trace) :=
      funext (hq_sub j)
    rw [hrew]
    have hm_qf : Measurable (fun Y : Fin n → Fin p → ℝ ↦
        star (fun i ↦ (Y j i : ℂ)) ⬝ᵥ (Aj j Y *ᵥ fun i ↦ (Y j i : ℂ))) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def,
        Complex.conj_ofReal]
      exact Finset.measurable_sum _ fun a _ ↦
        (Complex.measurable_ofReal.comp ((measurable_pi_apply a).comp (measurable_pi_apply j))).mul
          (Finset.measurable_sum _ fun b _ ↦
            (Matrix.measurable_apply.comp (hAj_meas j)).mul
              (Complex.measurable_ofReal.comp
                ((measurable_pi_apply b).comp (measurable_pi_apply j))))
    have hm_tr : Measurable (fun Y : Fin n → Fin p → ℝ ↦ (Aj j Y).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply]
      exact Finset.measurable_sum _ fun a _ ↦ Matrix.measurable_apply.comp (hAj_meas j)
    exact measurable_const.mul (hm_qf.sub hm_tr)
  set C_qt : ℝ := ((n : ℝ)⁻¹) *
    ((p : ℝ) * B_ent ^ 2 * (‖B‖ * ‖R₀‖ * ‖M‖ / z.im) + (p : ℝ) * (‖B‖ * ‖R₀‖ * ‖M‖ / z.im))
  have hqt_bdd (j : Fin n) (Y : Fin n → Fin p → ℝ) :
      ‖qj j (clampCols B_ent Y) - tDj j (clampCols B_ent Y)‖ ≤ C_qt := by
    rw [hq_sub j (clampCols B_ent Y), norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
      (inv_nonneg.mpr hn_pos.le)
    · set u : Fin p → ℂ := fun i ↦ (clampCols B_ent Y j i : ℂ)
      have hu_l2 : ∑ i : Fin p, ‖u i‖ ^ 2 ≤ (p : ℝ) * B_ent ^ 2 := by
        calc ∑ i : Fin p, ‖u i‖ ^ 2
            ≤ ∑ _ : Fin p, B_ent ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              simp only [u, clampCols_apply, Complex.norm_real, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampVec_le (by linarith) _ i) 2
          _ = (p : ℝ) * B_ent ^ 2 := by simp
      calc ‖star u ⬝ᵥ (Aj j (clampCols B_ent Y) *ᵥ u)‖
          ≤ ‖Aj j (clampCols B_ent Y)‖ * ∑ i : Fin p, ‖u i‖ ^ 2 :=
            norm_quadForm_le_l2_opNorm_mul_sum_sq _ u
        _ ≤ (‖B‖ * ‖R₀‖ * ‖M‖ / z.im) * ((p : ℝ) * B_ent ^ 2) :=
            mul_le_mul (hAj_norm j _) hu_l2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (by positivity)
        _ = (p : ℝ) * B_ent ^ 2 * (‖B‖ * ‖R₀‖ * ‖M‖ / z.im) := by ring
    · have h1 := Matrix.norm_normalized_trace_le_l2_opNorm (Aj j (clampCols B_ent Y))
      rw [Fintype.card_fin, norm_mul, norm_inv, Complex.norm_natCast] at h1
      exact ((inv_mul_le_iff₀ hp_pos).mp h1).trans
        (mul_le_mul_of_nonneg_left (hAj_norm j _) hp_pos.le)
  -- Piece 1: `Term 1` (quad form concentration, `k = 0`)
  have hpiece1 (j : Fin n) :
      ∫ ω, ‖looBeta (Yof (cols ω)) j z * (qj j (cols ω) - tDj j (cols ω))‖ ∂P ≤
        (‖z‖ / z.im) * ‖M‖ * ‖R₀‖ * ‖B‖ *
          (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
            (Real.sqrt (n : ℝ) * z.im)) := by
    let g_cl : (Fin n → Fin p → ℝ) → ℝ := fun Y ↦
      ‖qj j (clampCols B_ent Y) - tDj j (clampCols B_ent Y)‖ ^ 2
    have hg_meas : Measurable g_cl :=
      ((hqt_meas j).comp (measurable_clampCols B_ent)).norm.pow_const 2
    have hg_bdd (Y : Fin n → Fin p → ℝ) : |g_cl Y| ≤ C_qt ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hqt_bdd j Y) 2
    have hce_bound (Y : Fin n → Fin p → ℝ) :
        coordExpect μ j g_cl Y ≤
          4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ) ^ 2) *
            (‖B‖ * ‖R₀‖ * ‖M‖ / z.im) ^ 2 := by
      rw [coordExpect_def]
      have hae_u : ∀ᵐ u ∂(μ j), clampVec B_ent u = u := by
        change ∀ᵐ u ∂P.map (fun ω i ↦ Z ω i j), clampVec B_ent u = id u
        rw [ae_map_iff (aemeasurable_cols_of_entries hZ.aemeasurable_entry j)
          (measurableSet_eq_fun (measurable_clampVec B_ent) measurable_id)]
        exact ae_of_all _ fun ω ↦ clampVec_eq_self fun i ↦ hZ_bdd ω i j
      have hcongr : ∫ u, g_cl (Function.update Y j u) ∂(μ j) =
          ((n : ℝ)⁻¹) ^ 2 *
            ∫ u, ‖star (fun i ↦ (u i : ℂ)) ⬝ᵥ
              (Aj j (clampCols B_ent Y) *ᵥ fun i ↦ (u i : ℂ)) -
              (Aj j (clampCols B_ent Y)).trace‖ ^ 2 ∂(μ j) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (hae_u.mono fun u hu ↦ ?_)
        dsimp only [g_cl]
        have hupd_clamp : clampCols B_ent (Function.update Y j u) =
            Function.update (clampCols B_ent Y) j u := by
          funext l
          by_cases hlj : l = j
          · subst hlj; simp [hu]
          · simp [Function.update_of_ne hlj]
        rw [hq_sub j (clampCols B_ent (Function.update Y j u)), hupd_clamp, hAj_indep,
          Function.update_self, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
      rw [hcongr]
      have hqm := integral_norm_quadForm_col_sub_trace_pow_two_pow_le hZ hZ_bdd hB1 hM4 j 0
        (Aj j (clampCols B_ent Y))
      dsimp only at hqm
      norm_num only [pow_zero, pow_one, Nat.mul_sub_left_distrib, Nat.sub_self, mul_one] at hqm
      calc ((n : ℝ)⁻¹) ^ 2 *
              ∫ u, ‖star (fun i ↦ (u i : ℂ)) ⬝ᵥ
                (Aj j (clampCols B_ent Y) *ᵥ fun i ↦ (u i : ℂ)) -
                (Aj j (clampCols B_ent Y)).trace‖ ^ 2 ∂(μ j)
          ≤ ((n : ℝ)⁻¹) ^ 2 *
              (2 * quadMomentConst 0 * M4 *
                (Matrix.frobeniusSqC (Aj j (clampCols B_ent Y)) +
                  Matrix.frobeniusSqC (Aj j (clampCols B_ent Y)))) :=
            mul_le_mul_of_nonneg_left (by simpa [one_mul] using hqm) (sq_nonneg _)
        _ = 4 * quadMomentConst 0 * M4 * ((n : ℝ)⁻¹) ^ 2 *
              Matrix.frobeniusSqC (Aj j (clampCols B_ent Y)) := by ring
        _ ≤ 4 * quadMomentConst 0 * M4 * ((n : ℝ)⁻¹) ^ 2 *
              ((p : ℝ) * (‖B‖ * ‖R₀‖ * ‖M‖ / z.im) ^ 2) :=
            mul_le_mul_of_nonneg_left (hAj_frob j _)
              (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (quadMomentConst_pos 0).le)
                (by linarith)) (sq_nonneg _))
        _ = 4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ) ^ 2) *
              (‖B‖ * ‖R₀‖ * ‖M‖ / z.im) ^ 2 := by ring
    have hL2 : ∫ ω, ‖qj j (cols ω) - tDj j (cols ω)‖ ^ 2 ∂P ≤
        4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ) ^ 2) *
          (‖B‖ * ‖R₀‖ * ‖M‖ / z.im) ^ 2 := by
      have heq_P : ∫ ω, ‖qj j (cols ω) - tDj j (cols ω)‖ ^ 2 ∂P =
          ∫ Y, g_cl Y ∂Measure.pi μ := by
        rw [← hmap, integral_map hcols_meas hg_meas.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only [g_cl]
        rw [clampCols_eq_self fun l i ↦ hZ_bdd ω i l]
      rw [heq_P, ← integral_coordExpect μ j hg_meas hg_bdd]
      have hce_int : Integrable (coordExpect μ j g_cl) (Measure.pi μ) :=
        Integrable.of_bound (measurable_coordExpect μ j hg_meas).aestronglyMeasurable
          (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ) ^ 2) *
            (‖B‖ * ‖R₀‖ * ‖M‖ / z.im) ^ 2)
          (ae_of_all _ fun Y ↦ by
            rw [Real.norm_of_nonneg (by
              rw [coordExpect_def]; exact integral_nonneg fun _ ↦ sq_nonneg _)]
            exact hce_bound Y)
      exact (integral_mono hce_int (integrable_const _) hce_bound).trans_eq (by simp)
    have hqt_col_bdd (ω : Ω) : ‖qj j (cols ω) - tDj j (cols ω)‖ ≤ C_qt := by
      have h := hqt_bdd j (cols ω)
      rwa [clampCols_eq_self fun l i ↦ hZ_bdd ω i l] at h
    have hq1_int : Integrable (fun ω ↦ ‖qj j (cols ω) - tDj j (cols ω)‖) P :=
      Integrable.of_bound ((hqt_meas j).comp_aemeasurable hcols_meas).norm.aestronglyMeasurable
        C_qt (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hqt_col_bdd ω)
    have hsq_int : Integrable (fun ω ↦ ‖qj j (cols ω) - tDj j (cols ω)‖ ^ 2) P :=
      Integrable.of_bound
        (((hqt_meas j).comp_aemeasurable hcols_meas).norm.pow_const 2).aestronglyMeasurable
        (C_qt ^ 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hqt_col_bdd ω) 2)
    have hL1_le : ∫ ω, ‖qj j (cols ω) - tDj j (cols ω)‖ ∂P ≤
        Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ) ^ 2) *
          (‖B‖ * ‖R₀‖ * ‖M‖ / z.im) ^ 2) := by
      have hcs := sq_integral_mul_le_mul_integral_sq (g := fun _ ↦ (1 : ℝ)) hsq_int
        (by simp) (by simpa using hq1_int)
      simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
      exact Real.le_sqrt_of_sq_le (hcs.trans hL2)
    have hbeta_int : Integrable (fun ω ↦ ‖looBeta (Yof (cols ω)) j z *
        (qj j (cols ω) - tDj j (cols ω))‖) P :=
      Integrable.of_bound
        (((measurable_looBeta_matrixOfCols hB j hz.ne').comp_aemeasurable hcols_meas).mul
          ((hqt_meas j).comp_aemeasurable hcols_meas)).norm.aestronglyMeasurable
        ((‖z‖ / z.im) * C_qt) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
          exact mul_le_mul (norm_looBeta_le (Yof (cols ω)) j hz) (hqt_col_bdd ω)
            (norm_nonneg _) (by positivity))
    calc ∫ ω, ‖looBeta (Yof (cols ω)) j z * (qj j (cols ω) - tDj j (cols ω))‖ ∂P
        ≤ ∫ ω, (‖z‖ / z.im) * ‖qj j (cols ω) - tDj j (cols ω)‖ ∂P := by
          refine integral_mono hbeta_int (hq1_int.const_mul _) fun ω ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_looBeta_le (Yof (cols ω)) j hz) (norm_nonneg _)
      _ = (‖z‖ / z.im) * ∫ ω, ‖qj j (cols ω) - tDj j (cols ω)‖ ∂P := integral_const_mul _ _
      _ ≤ (‖z‖ / z.im) * Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ) ^ 2) *
            (‖B‖ * ‖R₀‖ * ‖M‖ / z.im) ^ 2) :=
          mul_le_mul_of_nonneg_left hL1_le (by positivity)
      _ = (‖z‖ / z.im) * ‖M‖ * ‖R₀‖ * ‖B‖ *
            (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
              (Real.sqrt (n : ℝ) * z.im)) := by
          have hrew_sq :
              4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ) ^ 2) *
                  (‖B‖ * ‖R₀‖ * ‖M‖ / z.im) ^ 2 =
                (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) *
                  ((‖B‖ * ‖R₀‖ * ‖M‖ / (Real.sqrt (n : ℝ) * z.im)) ^ 2) := by
            simp only [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
          have hnn1 : 0 ≤ 4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ)) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (quadMomentConst_pos 0).le)
              (by linarith)) (by positivity)
          rw [hrew_sq, Real.sqrt_mul hnn1, Real.sqrt_sq (by positivity)]
          ring
  -- Piece 2: `Term 2` (rank-1 leave-one-out difference)
  have hpiece2 (j : Fin n) (ω : Ω) :
      ‖looBeta (Yof (cols ω)) j z * (tDj j (cols ω) - tD (cols ω))‖ ≤
        (‖z‖ / z.im) * (‖B‖ * ‖R₀‖ * ‖M‖ / ((n : ℝ) * z.im)) := by
    rw [norm_mul]
    have hdiff : ‖tDj j (cols ω) - tD (cols ω)‖ ≤ ‖B‖ * ‖R₀‖ * ‖M‖ / ((n : ℝ) * z.im) := by
      dsimp only [tDj, tD]
      rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, ← Matrix.trace_sub,
        ← Matrix.sub_mul,
        show (gramRes (zeroCol (Yof (cols ω)) j) z - gramRes (Yof (cols ω)) z) * (Bℂ * R₀ * M) =
            -((gramRes (Yof (cols ω)) z - gramRes (zeroCol (Yof (cols ω)) j) z) * (Bℂ * R₀ * M))
          by rw [← Matrix.neg_mul, neg_sub],
        Matrix.trace_neg, norm_neg]
      have htr := norm_trace_gramRes_sub_loo_mul_le (Yof (cols ω)) j hz (Bℂ * R₀ * M)
      calc (n : ℝ)⁻¹ * ‖((gramRes (Yof (cols ω)) z -
              gramRes (zeroCol (Yof (cols ω)) j) z) * (Bℂ * R₀ * M)).trace‖
          ≤ (n : ℝ)⁻¹ * (‖Bℂ * R₀ * M‖ / z.im) :=
            mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * (‖B‖ * ‖R₀‖ * ‖M‖ / z.im) := by gcongr
        _ = ‖B‖ * ‖R₀‖ * ‖M‖ / ((n : ℝ) * z.im) := by field_simp [hn_pos.ne', hz.ne']
    exact mul_le_mul (norm_looBeta_le (Yof (cols ω)) j hz) hdiff (norm_nonneg _) (by positivity)
  -- Piece 3: `Term 3` (`-z * E[(m - mbar) * (tD - E[tD])]`)
  have hpiece3 :
      ‖∫ ω, (-z * (m ω - mbar)) * tD (cols ω) ∂P‖ ≤
        ‖z‖ * (32 * burkholderEvenConst 1 * (‖B‖ * ‖R₀‖ * ‖M‖) / ((n : ℝ) * z.im ^ 2)) := by
    set tbar : ℂ := ∫ ω, tD (cols ω) ∂P
    have hm_sub_bd (ω : Ω) : ‖m ω - mbar‖ ≤ 2 * z.im⁻¹ := by
      have h1 : ‖m ω‖ ≤ z.im⁻¹ := by
        simpa [abs_of_pos hz] using Matrix.norm_resolventTransform_spectralMeasure_real_le
          (Matrix.isHermitian_companionSampleCovariance hB (Z ω)) hz.ne'
      exact (norm_sub_le _ _).trans (by linarith)
    have hshift : ∫ ω, (-z * (m ω - mbar)) * tD (cols ω) ∂P =
        ∫ ω, (-z * (m ω - mbar)) * (tD (cols ω) - tbar) ∂P := by
      have hsub_int : Integrable (fun ω ↦ (-z * (m ω - mbar)) * tbar) P :=
        ((hm_int.sub (integrable_const mbar)).const_mul (-z)).mul_const tbar
      have hfull_int : Integrable (fun ω ↦ (-z * (m ω - mbar)) * tD (cols ω)) P := by
        refine (htD_int.norm.const_mul (‖z‖ * (2 * z.im⁻¹))).mono'
          (((hm_int.aestronglyMeasurable.sub aestronglyMeasurable_const).const_mul (-z)).mul
            htD_int.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
        rw [norm_mul, norm_mul, norm_neg]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hm_sub_bd ω) (norm_nonneg z))
          (norm_nonneg _)).trans_eq (by ring)
      have hzero : ∫ ω, (-z * (m ω - mbar)) * tbar ∂P = 0 := by
        rw [integral_mul_const, integral_const_mul, integral_sub hm_int (integrable_const mbar),
          integral_const, probReal_univ, one_smul]
        simp only [mbar, m, sub_self, mul_zero, zero_mul]
      rw [show (fun ω ↦ (-z * (m ω - mbar)) * (tD (cols ω) - tbar)) =
          fun ω ↦ (-z * (m ω - mbar)) * tD (cols ω) - (-z * (m ω - mbar)) * tbar by
          funext ω; ring, integral_sub hfull_int hsub_int, hzero, sub_zero]
    rw [hshift]
    have hvar_m := variance_resolventTransform_companionSampleCovariance_le hB
      hZ.aemeasurable_entry hZ.iIndepFun hz
    have hvar_t := variance_trace_gramRes_mul_le B (Bℂ * R₀ * M)
      hZ.aemeasurable_entry hZ.iIndepFun hz
    have hvar_t' : ∫ ω, ‖tD (cols ω) - tbar‖ ^ 2 ∂P ≤
        16 * burkholderEvenConst 1 * (‖B‖ * ‖R₀‖ * ‖M‖) ^ 2 / ((n : ℝ) * z.im ^ 2) := by
      have h1 : ∫ ω, ‖tD (cols ω) - tbar‖ ^ 2 ∂P ≤
          16 * burkholderEvenConst 1 * ‖Bℂ * R₀ * M‖ ^ 2 / ((n : ℝ) * z.im ^ 2) := by
        simpa [tD, tbar, Yof, cols, matrixOfCols_cols] using hvar_t
      refine h1.trans ?_
      gcongr
      exact mul_nonneg (by positivity) (burkholderEvenConst_pos 1).le
    have hcs_m : Integrable (fun ω ↦ ‖m ω - mbar‖ ^ 2) P :=
      Integrable.of_bound
        ((hm_int.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)
        ((2 * z.im⁻¹) ^ 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hm_sub_bd ω) 2)
    have hcs_t : Integrable (fun ω ↦ ‖tD (cols ω) - tbar‖ ^ 2) P :=
      Integrable.of_bound
        ((htD_int.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)
        ((2 * ((n : ℝ)⁻¹ * ((p : ℝ) * (‖Bℂ * R₀ * M‖ / z.im)))) ^ 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hb1 (ω' : Ω) :
              ‖tD (cols ω')‖ ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (‖Bℂ * R₀ * M‖ / z.im)) := by
            dsimp only [tD]; rw [norm_mul, norm_inv, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (norm_trace_gramRes_mul_le _ hz _)
              (inv_nonneg.mpr hn_pos.le)
          have hb2 : ‖tbar‖ ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (‖Bℂ * R₀ * M‖ / z.im)) :=
            (norm_integral_le_integral_norm _).trans
              ((integral_mono htD_int.norm (integrable_const _) hb1).trans_eq (by simp))
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (by linarith [hb1 ω])) 2)
    have hcs_prod : Integrable (fun ω ↦ ‖m ω - mbar‖ * ‖tD (cols ω) - tbar‖) P := by
      refine ((hcs_m.add hcs_t).const_mul (1 / 2 : ℝ)).mono'
        ((hm_int.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.mul
          (htD_int.aestronglyMeasurable.sub aestronglyMeasurable_const).norm)
        (ae_of_all _ fun ω ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      nlinarith [sq_nonneg (‖m ω - mbar‖ - ‖tD (cols ω) - tbar‖)]
    have hcs := sq_integral_mul_le_mul_integral_sq hcs_m hcs_t hcs_prod
    have hprod_le : ∫ ω, ‖m ω - mbar‖ * ‖tD (cols ω) - tbar‖ ∂P ≤
        32 * burkholderEvenConst 1 * (‖B‖ * ‖R₀‖ * ‖M‖) / ((n : ℝ) * z.im ^ 2) := by
      have hsq : (∫ ω, ‖m ω - mbar‖ * ‖tD (cols ω) - tbar‖ ∂P) ^ 2 ≤
          (64 * burkholderEvenConst 1 / ((n : ℝ) * z.im ^ 2)) *
            (16 * burkholderEvenConst 1 * (‖B‖ * ‖R₀‖ * ‖M‖) ^ 2 / ((n : ℝ) * z.im ^ 2)) :=
        hcs.trans (mul_le_mul hvar_m hvar_t' (integral_nonneg fun _ ↦ sq_nonneg _)
          (div_nonneg (mul_nonneg (by positivity) (burkholderEvenConst_pos 1).le) (by positivity)))
      refine (Real.le_sqrt_of_sq_le hsq).trans_eq ?_
      have hsq_eq :
          (64 * burkholderEvenConst 1 / ((n : ℝ) * z.im ^ 2)) *
              (16 * burkholderEvenConst 1 * (‖B‖ * ‖R₀‖ * ‖M‖) ^ 2 / ((n : ℝ) * z.im ^ 2)) =
            (32 * burkholderEvenConst 1 * (‖B‖ * ‖R₀‖ * ‖M‖) /
              ((n : ℝ) * z.im ^ 2)) ^ 2 := by ring
      rw [hsq_eq, Real.sqrt_sq (div_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (burkholderEvenConst_pos 1).le) (by positivity))
        (by positivity))]
    calc ‖∫ ω, (-z * (m ω - mbar)) * (tD (cols ω) - tbar) ∂P‖
        ≤ ∫ ω, ‖(-z * (m ω - mbar)) * (tD (cols ω) - tbar)‖ ∂P :=
          norm_integral_le_integral_norm _
      _ = ‖z‖ * ∫ ω, ‖m ω - mbar‖ * ‖tD (cols ω) - tbar‖ ∂P := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only
          rw [norm_mul, norm_mul, norm_neg, mul_assoc]
      _ ≤ ‖z‖ * (32 * burkholderEvenConst 1 * (‖B‖ * ‖R₀‖ * ‖M‖) / ((n : ℝ) * z.im ^ 2)) :=
          mul_le_mul_of_nonneg_left hprod_le (norm_nonneg z)
  -- Combine all 3 pieces
  have hint_t1 (j : Fin n) :
      Integrable (fun ω ↦ looBeta (Yof (cols ω)) j z * (qj j (cols ω) - tDj j (cols ω))) P :=
    Integrable.of_bound
      (((measurable_looBeta_matrixOfCols hB j hz.ne').comp_aemeasurable hcols_meas).mul
        ((hqt_meas j).comp_aemeasurable hcols_meas)).aestronglyMeasurable
      ((‖z‖ / z.im) * C_qt) (ae_of_all _ fun ω ↦ by
        rw [norm_mul]
        have hqt_bd := hqt_bdd j (cols ω)
        rw [clampCols_eq_self fun l i ↦ hZ_bdd ω i l] at hqt_bd
        exact mul_le_mul (norm_looBeta_le (Yof (cols ω)) j hz) hqt_bd
          (norm_nonneg _) (by positivity))
  have hint_t2 (j : Fin n) :
      Integrable (fun ω ↦ looBeta (Yof (cols ω)) j z * (tDj j (cols ω) - tD (cols ω))) P := by
    have hmt : Measurable (fun Y : Fin n → Fin p → ℝ ↦ tDj j Y) := by
      dsimp only [tDj, Yof]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      have hmd := measurable_gramRes_zeroCol_matrixOfCols B j z
      exact measurable_const.mul (Finset.measurable_sum _ fun a _ ↦
        Finset.measurable_sum _ fun b _ ↦ (Matrix.measurable_apply.comp hmd).mul measurable_const)
    have hm_tD : AEMeasurable (fun ω ↦ tD (cols ω)) P :=
      (measurable_const.mul (measurable_trace_gramRes_mul B (Bℂ * R₀ * M) z)).comp_aemeasurable
        hcols_meas
    exact Integrable.of_bound
      (((measurable_looBeta_matrixOfCols hB j hz.ne').comp_aemeasurable hcols_meas).mul
        ((hmt.comp_aemeasurable hcols_meas).sub hm_tD)).aestronglyMeasurable
      ((‖z‖ / z.im) * (‖B‖ * ‖R₀‖ * ‖M‖ / ((n : ℝ) * z.im))) (ae_of_all _ fun ω ↦ hpiece2 j ω)
  have hint_t3 : Integrable (fun ω ↦ (-z * (m ω - mbar)) * tD (cols ω)) P := by
    refine (htD_int.norm.const_mul (‖z‖ * (2 * z.im⁻¹))).mono'
      (((hm_int.aestronglyMeasurable.sub aestronglyMeasurable_const).const_mul (-z)).mul
        htD_int.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [norm_mul, norm_mul, norm_neg]
    have h1 : ‖m ω‖ ≤ z.im⁻¹ := by
      simpa [abs_of_pos hz] using Matrix.norm_resolventTransform_spectralMeasure_real_le
        (Matrix.isHermitian_companionSampleCovariance hB (Z ω)) hz.ne'
    have hm_sub : ‖m ω - mbar‖ ≤ 2 * z.im⁻¹ := (norm_sub_le _ _).trans (by linarith [hmbar_norm])
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm_sub (norm_nonneg z))
      (norm_nonneg _)).trans_eq (by ring)
  rw [← integral_const_mul]
  have hrew_int :
      ∫ ω, ((n : ℂ)⁻¹) * ((R₀ - gramRes (scaledSqrtMul B (Z ω)) z) * M).trace ∂P =
        ((n : ℂ)⁻¹) * ∑ j : Fin n, ∫ ω, looBeta (Yof (cols ω)) j z *
            (qj j (cols ω) - tDj j (cols ω)) ∂P +
        ((n : ℂ)⁻¹) * ∑ j : Fin n, ∫ ω, looBeta (Yof (cols ω)) j z *
            (tDj j (cols ω) - tD (cols ω)) ∂P +
        ∫ ω, (-z * (m ω - mbar)) * tD (cols ω) ∂P := by
    simp_rw [hterm_decomp]
    have hi1 : Integrable (fun ω ↦ ((n : ℂ)⁻¹) * ∑ j : Fin n,
        looBeta (Yof (cols ω)) j z * (qj j (cols ω) - tDj j (cols ω))) P :=
      (integrable_finsetSum _ fun j _ ↦ hint_t1 j).const_mul _
    have hi2 : Integrable (fun ω ↦ ((n : ℂ)⁻¹) * ∑ j : Fin n,
        looBeta (Yof (cols ω)) j z * (tDj j (cols ω) - tD (cols ω))) P :=
      (integrable_finsetSum _ fun j _ ↦ hint_t2 j).const_mul _
    have hi12 : Integrable (fun ω ↦
        ((n : ℂ)⁻¹) * ∑ j : Fin n,
            looBeta (Yof (cols ω)) j z * (qj j (cols ω) - tDj j (cols ω)) +
        ((n : ℂ)⁻¹) * ∑ j : Fin n,
            looBeta (Yof (cols ω)) j z * (tDj j (cols ω) - tD (cols ω))) P := hi1.add hi2
    rw [integral_add hi12 hint_t3, integral_add hi1 hi2, integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun j _ ↦ hint_t1 j,
      integral_finsetSum _ fun j _ ↦ hint_t2 j]
  rw [hrew_int]
  have h1_sum :
      ‖((n : ℂ)⁻¹) * ∑ j : Fin n, ∫ ω, looBeta (Yof (cols ω)) j z *
          (qj j (cols ω) - tDj j (cols ω)) ∂P‖ ≤
        (‖z‖ / z.im) * ‖M‖ * ‖R₀‖ * ‖B‖ *
          (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
            (Real.sqrt (n : ℝ) * z.im)) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, ∫ ω, looBeta (Yof (cols ω)) j z *
            (qj j (cols ω) - tDj j (cols ω)) ∂P‖
        ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖∫ ω, looBeta (Yof (cols ω)) j z *
            (qj j (cols ω) - tDj j (cols ω)) ∂P‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ∫ ω, ‖looBeta (Yof (cols ω)) j z *
            (qj j (cols ω) - tDj j (cols ω))‖ ∂P :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ norm_integral_le_integral_norm _)
            (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, ((‖z‖ / z.im) * ‖M‖ * ‖R₀‖ * ‖B‖ *
            (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
              (Real.sqrt (n : ℝ) * z.im))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpiece1 j)
            (inv_nonneg.mpr hn_pos.le)
      _ = (‖z‖ / z.im) * ‖M‖ * ‖R₀‖ * ‖B‖ *
            (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
              (Real.sqrt (n : ℝ) * z.im)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  have h2_sum :
      ‖((n : ℂ)⁻¹) * ∑ j : Fin n, ∫ ω, looBeta (Yof (cols ω)) j z *
          (tDj j (cols ω) - tD (cols ω)) ∂P‖ ≤
        (‖z‖ / z.im) * (‖B‖ * ‖R₀‖ * ‖M‖ / ((n : ℝ) * z.im)) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, ∫ ω, looBeta (Yof (cols ω)) j z *
            (tDj j (cols ω) - tD (cols ω)) ∂P‖
        ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ∫ ω, ‖looBeta (Yof (cols ω)) j z *
            (tDj j (cols ω) - tD (cols ω))‖ ∂P :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦ norm_integral_le_integral_norm _))
            (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, ((‖z‖ / z.im) * (‖B‖ * ‖R₀‖ * ‖M‖ / ((n : ℝ) * z.im))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            (integral_mono (hint_t2 j).norm (integrable_const _) (hpiece2 j)).trans_eq (by simp))
            (inv_nonneg.mpr hn_pos.le)
      _ = (‖z‖ / z.im) * (‖B‖ * ‖R₀‖ * ‖M‖ / ((n : ℝ) * z.im)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  calc ‖((n : ℂ)⁻¹) * ∑ j : Fin n, ∫ ω, looBeta (Yof (cols ω)) j z *
            (qj j (cols ω) - tDj j (cols ω)) ∂P +
          ((n : ℂ)⁻¹) * ∑ j : Fin n, ∫ ω, looBeta (Yof (cols ω)) j z *
            (tDj j (cols ω) - tD (cols ω)) ∂P +
          ∫ ω, (-z * (m ω - mbar)) * tD (cols ω) ∂P‖
      ≤ ‖((n : ℂ)⁻¹) * ∑ j : Fin n, ∫ ω, looBeta (Yof (cols ω)) j z *
            (qj j (cols ω) - tDj j (cols ω)) ∂P‖ +
        ‖((n : ℂ)⁻¹) * ∑ j : Fin n, ∫ ω, looBeta (Yof (cols ω)) j z *
            (tDj j (cols ω) - tD (cols ω)) ∂P‖ +
        ‖∫ ω, (-z * (m ω - mbar)) * tD (cols ω) ∂P‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖z‖ / z.im) * ‖M‖ * ‖R₀‖ * ‖B‖ *
          (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
            (Real.sqrt (n : ℝ) * z.im)) +
        (‖z‖ / z.im) * (‖B‖ * ‖R₀‖ * ‖M‖ / ((n : ℝ) * z.im)) +
        ‖z‖ * (32 * burkholderEvenConst 1 * (‖B‖ * ‖R₀‖ * ‖M‖) / ((n : ℝ) * z.im ^ 2)) :=
        add_le_add (add_le_add h1_sum h2_sum) hpiece3
    _ = ‖M‖ * ‖R₀‖ * ‖B‖ * (‖z‖ / z.im) *
          (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
              (Real.sqrt (n : ℝ) * z.im) +
            (1 + 32 * burkholderEvenConst 1) / ((n : ℝ) * z.im)) := by
        field_simp [hn_pos.ne', hz.ne']; ring

/-- **Quantitative Stage-0 Silverstein residual bound** for `m̄ = E[m_n(z)]`:
`‖1 + z m̄ - (p/n) m̄ ∫ t / (1 + t m̄) dH_B‖ = O(n^{-1/2} v^{-3} + n^{-1} v^{-3})`. -/
theorem silverstein_stage0_residual_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) :
    let m : Ω → ℂ := fun ω ↦ resolventTransform
      ((Matrix.companionSampleCovariance B (Z ω)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hB (Z ω)) : Measure ℝ) z
    let mbar : ℂ := ∫ ω, m ω ∂P
    ‖1 + z * mbar - (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) * mbar *
        ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * mbar)
          ∂(B.spectralMeasure hB.isHermitian : Measure ℝ)‖ ≤
      (‖z‖ ^ 2 / z.im ^ 2) * ‖B‖ *
        (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
            (Real.sqrt (n : ℝ) * z.im) +
          (1 + 32 * burkholderEvenConst 1) / ((n : ℝ) * z.im)) := by
  intro m mbar
  have ⟨hzm_nn, _, _⟩ := mean_companionStieltjes_props hB hZ.aemeasurable_entry hz
  have ⟨hinv, hR₀_norm⟩ := isUnit_and_l2_opNorm_silversteinApproxInv_of_im_nonneg hB hz hzm_nn
  set R₀ := silversteinApproxInv B z mbar
  have hm_int := integrable_resolventTransform_companionSampleCovariance hB hZ.aemeasurable_entry
    hz.ne'
  have hid (ω : Ω) :
      1 + z * m ω - (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) * mbar *
          ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * mbar)
            ∂(B.spectralMeasure hB.isHermitian : Measure ℝ) =
        -z * (((n : ℂ)⁻¹) * ((R₀ - gramRes (scaledSqrtMul B (Z ω)) z) * 1).trace) := by
    have h1 := (silverstein_master_identity hB (scaledSqrtMul B (Z ω)) hz.ne' hinv).1
    have hmeq := resolventTransform_companionSampleCovariance_eq_trace_compRes hB (Z ω) hz.ne'
    dsimp only [m]
    rw [hmeq, Matrix.mul_one]
    convert h1 using 1
    ring
  have hmean_eq :
      1 + z * mbar - (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) * mbar *
          ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * mbar)
            ∂(B.spectralMeasure hB.isHermitian : Measure ℝ) =
        -z * (((n : ℂ)⁻¹) * ∫ ω, ((R₀ - gramRes (scaledSqrtMul B (Z ω)) z) * 1).trace ∂P) := by
    have hL : ∫ ω, (1 + z * m ω - (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) * mbar *
          ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * mbar)
            ∂(B.spectralMeasure hB.isHermitian : Measure ℝ)) ∂P =
        1 + z * mbar - (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) * mbar *
          ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * mbar)
            ∂(B.spectralMeasure hB.isHermitian : Measure ℝ) := by
      have h1z : Integrable (fun ω ↦ 1 + z * m ω) P :=
        (integrable_const (1 : ℂ)).add (hm_int.const_mul z)
      rw [integral_sub h1z (integrable_const _),
        integral_add (integrable_const (1 : ℂ)) (hm_int.const_mul z),
        integral_const, integral_const, integral_const_mul, probReal_univ, one_smul, one_smul]
    rw [← hL]
    simp_rw [hid]
    rw [integral_const_mul, integral_const_mul]
  rw [hmean_eq, norm_mul, norm_neg]
  have hbd := silverstein_weighted_mean_bound hB hZ hZ_bdd hB1 hM4 hz
    (1 : Matrix (Fin p) (Fin p) ℂ)
  dsimp only at hbd
  rw [norm_one, one_mul] at hbd
  calc ‖z‖ * ‖((n : ℂ)⁻¹) * ∫ ω, ((R₀ - gramRes (scaledSqrtMul B (Z ω)) z) * 1).trace ∂P‖
      ≤ ‖z‖ * (‖R₀‖ * ‖B‖ * (‖z‖ / z.im) *
          (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
              (Real.sqrt (n : ℝ) * z.im) +
            (1 + 32 * burkholderEvenConst 1) / ((n : ℝ) * z.im))) :=
        mul_le_mul_of_nonneg_left hbd (norm_nonneg z)
    _ ≤ ‖z‖ * (z.im⁻¹ * ‖B‖ * (‖z‖ / z.im) *
          (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
              (Real.sqrt (n : ℝ) * z.im) +
            (1 + 32 * burkholderEvenConst 1) / ((n : ℝ) * z.im))) := by
        gcongr
        exact add_nonneg (by positivity)
          (div_nonneg (add_nonneg zero_le_one
            (mul_nonneg (by positivity) (burkholderEvenConst_pos 1).le)) (by positivity))
    _ = (‖z‖ ^ 2 / z.im ^ 2) * ‖B‖ *
          (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
              (Real.sqrt (n : ℝ) * z.im) +
            (1 + 32 * burkholderEvenConst 1) / ((n : ℝ) * z.im)) := by ring

/-- **Quantitative Stage-0 weighted trace bound** for `M = B.map Complex.ofReal`:
controls `‖n⁻¹ tr(R₀ * Bℂ) - n⁻¹ E[tr(D * Bℂ)]‖` explicitly at Stage 0. -/
theorem silverstein_stage0_B_trace_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) :
    let m : Ω → ℂ := fun ω ↦ resolventTransform
      ((Matrix.companionSampleCovariance B (Z ω)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hB (Z ω)) : Measure ℝ) z
    let mbar : ℂ := ∫ ω, m ω ∂P
    let R₀ := silversteinApproxInv B z mbar
    let Bℂ := B.map Complex.ofReal
    ‖((n : ℂ)⁻¹) * (R₀ * Bℂ).trace -
        ((n : ℂ)⁻¹) * ∫ ω, (gramRes (scaledSqrtMul B (Z ω)) z * Bℂ).trace ∂P‖ ≤
      (‖z‖ / z.im ^ 2) * ‖B‖ ^ 2 *
        (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
            (Real.sqrt (n : ℝ) * z.im) +
          (1 + 32 * burkholderEvenConst 1) / ((n : ℝ) * z.im)) := by
  intro m mbar R₀ Bℂ
  have ⟨hzm_nn, _, _⟩ := mean_companionStieltjes_props hB hZ.aemeasurable_entry hz
  have ⟨_, hR₀_norm⟩ := isUnit_and_l2_opNorm_silversteinApproxInv_of_im_nonneg hB hz hzm_nn
  have htr_int : Integrable (fun ω ↦ (gramRes (scaledSqrtMul B (Z ω)) z * Bℂ).trace) P := by
    have hm : AEMeasurable (fun ω ↦ (gramRes (scaledSqrtMul B (Z ω)) z * Bℂ).trace) P := by
      have hcols := aemeasurable_pi_iff.2 (aemeasurable_cols_of_entries hZ.aemeasurable_entry)
      simpa [Function.comp_def, matrixOfCols_cols] using
        (measurable_trace_gramRes_mul B Bℂ z).comp_aemeasurable hcols
    exact Integrable.of_bound hm.aestronglyMeasurable ((p : ℝ) * (‖Bℂ‖ / z.im))
      (ae_of_all _ fun ω ↦ norm_trace_gramRes_mul_le _ hz Bℂ)
  have hrew :
      ((n : ℂ)⁻¹) * (R₀ * Bℂ).trace -
          ((n : ℂ)⁻¹) * ∫ ω, (gramRes (scaledSqrtMul B (Z ω)) z * Bℂ).trace ∂P =
        ((n : ℂ)⁻¹) * ∫ ω, ((R₀ - gramRes (scaledSqrtMul B (Z ω)) z) * Bℂ).trace ∂P := by
    rw [← mul_sub]
    congr 1
    simp_rw [Matrix.sub_mul, Matrix.trace_sub]
    rw [integral_sub (integrable_const _) htr_int, integral_const, probReal_univ, one_smul]
  rw [hrew]
  have hbd := silverstein_weighted_mean_bound hB hZ hZ_bdd hB1 hM4 hz Bℂ
  rw [l2_opNorm_map_ofReal_eq B] at hbd
  refine hbd.trans ?_
  calc ‖B‖ * ‖R₀‖ * ‖B‖ * (‖z‖ / z.im) *
          (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
              (Real.sqrt (n : ℝ) * z.im) +
            (1 + 32 * burkholderEvenConst 1) / ((n : ℝ) * z.im))
      ≤ ‖B‖ * z.im⁻¹ * ‖B‖ * (‖z‖ / z.im) *
          (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
              (Real.sqrt (n : ℝ) * z.im) +
            (1 + 32 * burkholderEvenConst 1) / ((n : ℝ) * z.im)) := by
        gcongr
        exact add_nonneg (by positivity)
          (div_nonneg (add_nonneg zero_le_one
            (mul_nonneg (by positivity) (burkholderEvenConst_pos 1).le)) (by positivity))
    _ = (‖z‖ / z.im ^ 2) * ‖B‖ ^ 2 *
          (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
              (Real.sqrt (n : ℝ) * z.im) +
            (1 + 32 * burkholderEvenConst 1) / ((n : ℝ) * z.im)) := by ring

end ProbabilityTheory
