module

public import PaperLib.Probability.SpikedSampleCovariance.EdgeBetaBounds

/-!
# Stage-2 Silverstein Bias Bounds at the Spectral Edge

This module proves the non-asymptotic Stage-2 Silverstein residual bound
`ProbabilityTheory.stage2_silverstein_residual_le`, sharpening the Stage-0 `O(n^{-1/2} v^{-3})`
bias bound to `O(n^{-1})` on the edge strip by splitting `looBeta_j = β̃_j + (looBeta_j - β̃_j)`
and using the Stage-1 eigenvalue-count bound together with the Stage-2 second-moment fluctuation
bound `V_m`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-- Measurability of `Y ↦ colVecC (scaledSqrtMul B (matrixOfCols Y)) j`. -/
private theorem measurable_colVecC_scaled {p n : ℕ}
    (B : Matrix (Fin p) (Fin p) ℝ) (j : Fin n) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦
      colVecC (scaledSqrtMul B (matrixOfCols Y)) j) := by
  set Tℂ := (CFC.sqrt B).map Complex.ofReal
  have hrew : (fun Y : Fin n → Fin p → ℝ ↦ colVecC (scaledSqrtMul B (matrixOfCols Y)) j) =
      fun Y ↦ ((Real.sqrt (n : ℝ) : ℂ)⁻¹) • (Tℂ *ᵥ fun i ↦ (Y j i : ℂ)) := by
    ext Y i; exact congrFun (colVecC_scaledSqrtMul_eq B (matrixOfCols Y) j) i
  rw [hrew, measurable_pi_iff]
  intro i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  exact measurable_const.mul (Finset.measurable_sum _ fun l _ ↦
    measurable_const.mul (Complex.measurable_ofReal.comp
      ((measurable_pi_apply l).comp (measurable_pi_apply j))))

/-- Measurability of `Y ↦ looBeta (scaledSqrtMul B (matrixOfCols Y)) j z`. -/
private theorem measurable_looBeta_scaled {p n : ℕ}
    (B : Matrix (Fin p) (Fin p) ℝ) (j : Fin n) (z : ℂ) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦
      looBeta (scaledSqrtMul B (matrixOfCols Y)) j z) := by
  have hrew : (fun Y : Fin n → Fin p → ℝ ↦ looBeta (scaledSqrtMul B (matrixOfCols Y)) j z) =
      fun Y ↦ (1 + star (colVecC (scaledSqrtMul B (matrixOfCols Y)) j) ⬝ᵥ
        (gramRes (zeroCol (scaledSqrtMul B (matrixOfCols Y)) j) z *ᵥ
          colVecC (scaledSqrtMul B (matrixOfCols Y)) j))⁻¹ := by
    ext Y; simp only [looBeta_def, looQuad_def]
  rw [hrew]
  have hcol := measurable_colVecC_scaled B j
  have hD := measurable_gramRes_zeroCol_matrixOfCols B j z
  have hq : Measurable (fun Y : Fin n → Fin p → ℝ ↦
      star (colVecC (scaledSqrtMul B (matrixOfCols Y)) j) ⬝ᵥ
        (gramRes (zeroCol (scaledSqrtMul B (matrixOfCols Y)) j) z *ᵥ
          colVecC (scaledSqrtMul B (matrixOfCols Y)) j)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def]
    exact Finset.measurable_sum _ fun a _ ↦
      (Complex.continuous_conj.measurable.comp ((measurable_pi_apply a).comp hcol)).mul
        (Finset.measurable_sum _ fun b _ ↦
          ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hD)).mul
            ((measurable_pi_apply b).comp hcol))
  exact (measurable_const.add hq).inv

/-- Stage-2 Frobenius bound `F1_bd = p / δ_gap² + N₁ / vim²`. -/
private def stage2F1 (p : ℕ) (δ_gap N₁ vim : ℝ) : ℝ :=
  (p : ℝ) / δ_gap ^ 2 + N₁ / vim ^ 2

/-- Stage-2 single-column bad-event probability upper bound `q1_mom6 / (gap_β / 2)^128`. -/
private def stage2BadU (p n : ℕ) (M4 B_ent U δ_gap N₁ vim gap_β : ℝ) : ℝ :=
  let F1_bd := stage2F1 p δ_gap N₁ vim
  let q := 2 ^ (6 + 1)
  ((2 : ℝ) ^ (2 ^ 6) * quadMomentConst 6 * M4 ^ (2 ^ 6) *
    ((U ^ 2 * F1_bd / (n : ℝ) ^ 2) ^ (2 ^ 6) +
      B_ent ^ (2 * q - 4) * (U / ((n : ℝ) * vim)) ^ (q - 2) *
        (U ^ 2 * F1_bd / (n : ℝ) ^ 2))) / (gap_β / 2) ^ 128

/-- Stage-2 bad-column-environment probability upper bound. -/
private def stage2BadY (n : ℕ) (U p₁ vim gap_β : ℝ) : ℝ :=
  p₁ + 4 * Real.exp (-(n : ℝ) * vim ^ 2 * (gap_β / 2) ^ 2 / (4 * (U + 1) ^ 2))

/-- Stage-2 Term-1 bound: `‖∫ ω, looBeta_j * (qR_j - tDR_j) ∂P‖ ≤ B1`. -/
private theorem stage2_bias_term1_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) {U a₁ δ_gap N₁ p₁ gap_β M_R0 : ℝ}
    (hB_U : ‖B‖ ≤ U) (ha₁ : 0 < a₁) (hδ : 0 < δ_gap) (hre : a₁ + δ_gap ≤ z.re)
    (hN₁ : 0 ≤ N₁) (hp₁_nn : 0 ≤ p₁) (hgap : 0 < gap_β) (hM_R0 : 0 ≤ M_R0)
    (hStage1 : P {ω | N₁ < (eigCountGt
        (Matrix.isHermitian_anisotropicSampleCovariance B (Z ω)) a₁ : ℝ)} ≤
      ENNReal.ofReal p₁)
    (hmean_tD : 2 * gap_β ≤
      ‖1 + ((n : ℂ)⁻¹) *
        ∫ ω, (gramRes (scaledSqrtMul B (Z ω)) z * B.map Complex.ofReal).trace ∂P‖)
    (hstep_tD : U / ((n : ℝ) * z.im) ≤ gap_β / 2)
    (R₀ : Matrix (Fin p) (Fin p) ℂ) (hR0_norm : ‖R₀‖ ≤ M_R0) (j : Fin n) :
    let cols : Ω → Fin n → Fin p → ℝ := fun ω l i ↦ Z ω i l
    let Yof : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin n) ℝ :=
      fun Y ↦ scaledSqrtMul B (matrixOfCols Y)
    let Dj : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℂ :=
      fun Y ↦ gramRes (zeroCol (Yof Y) j) z
    let qR : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦
      star (colVecC (Yof Y) j) ⬝ᵥ ((R₀ * Dj Y) *ᵥ colVecC (Yof Y) j)
    let tDR : (Fin n → Fin p → ℝ) → ℂ :=
      fun Y ↦ ((n : ℂ)⁻¹) * (Dj Y * (B.map Complex.ofReal * R₀)).trace
    let C_qR : ℝ := ((p : ℝ) * B_ent ^ 2 + (p : ℝ)) * (U * M_R0 / ((n : ℝ) * z.im))
    let D1_univ : ℝ := (‖z‖ / z.im + gap_β⁻¹) * C_qR
    ‖∫ ω, looBeta (Yof (cols ω)) j z * (qR (cols ω) - tDR (cols ω)) ∂P‖ ≤
      ((1 + M_R0 ^ 2) / gap_β ^ 2) *
          (4 * quadMomentConst 0 * M4 * (U ^ 2 * stage2F1 p δ_gap N₁ z.im / (n : ℝ) ^ 2)) +
        D1_univ * (stage2BadU p n M4 B_ent U δ_gap N₁ z.im gap_β +
          stage2BadY n U p₁ z.im gap_β) := by
  intro cols Yof Dj qR tDR C_qR D1_univ
  set F1_bd : ℝ := stage2F1 p δ_gap N₁ z.im
  set p_bad_u : ℝ := stage2BadU p n M4 B_ent U δ_gap N₁ z.im gap_β
  set p_bad_y : ℝ := stage2BadY n U p₁ z.im gap_β
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hU_nn : 0 ≤ U := (norm_nonneg B).trans hB_U
  have hF1_nn : 0 ≤ F1_bd := by dsimp only [F1_bd, stage2F1]; positivity
  have hCqR_nn : 0 ≤ C_qR := by positivity
  have hD1_nn : 0 ≤ D1_univ := by positivity
  set Bℂ : Matrix (Fin p) (Fin p) ℂ := B.map Complex.ofReal
  set Tℂ : Matrix (Fin p) (Fin p) ℂ := (CFC.sqrt B).map Complex.ofReal
  let Ycols : Fin n → Ω → Fin p → ℝ := fun l ω i ↦ Z ω i l
  have hY_meas : ∀ l, AEMeasurable (Ycols l) P :=
    aemeasurable_cols_of_entries hZ.aemeasurable_entry
  have hcols_meas : AEMeasurable cols P := aemeasurable_pi_iff.2 hY_meas
  let μ : Fin n → Measure (Fin p → ℝ) := fun l ↦ P.map (Ycols l)
  have hμ_prob : ∀ l, IsProbabilityMeasure (μ l) := fun l ↦
    ⟨by rw [Measure.map_apply_of_aemeasurable (hY_meas l) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hmap : P.map cols = Measure.pi μ :=
    (iIndepFun_cols_of_iIndepFun_entries hZ.aemeasurable_entry hZ.iIndepFun).map_fun_eq_pi_map
      hY_meas
  let tDj : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦ ((n : ℂ)⁻¹) * (Dj Y * Bℂ).trace
  let good : Set (Fin n → Fin p → ℝ) :=
    {Y | (eigCountGt (Matrix.isHermitian_anisotropicSampleCovariance B
      (matrixOfCols (Function.update Y j 0))) a₁ : ℝ) ≤ N₁} ∩ {Y | gap_β ≤ ‖1 + tDj Y‖}
  have htDj_meas : Measurable tDj := by
    have hmat : Measurable (fun Y ↦ Dj Y * Bℂ) :=
      (measurable_gramRes_zeroCol_matrixOfCols B j z).mul measurable_const
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hmat))
  have hgood_meas : MeasurableSet good :=
    (measurableSet_le (measurable_eigCountGt_zeroCol_anisotropic hB j ha₁) measurable_const).inter
      (measurableSet_le measurable_const (measurable_const.add htDj_meas).norm)
  let β0 : (Fin n → Fin p → ℝ) → ℂ := good.indicator (fun Y ↦ (1 + tDj Y)⁻¹)
  have hβ0_meas : Measurable β0 := (measurable_const.add htDj_meas).inv.indicator hgood_meas
  have hβ0_bdd (Y : Fin n → Fin p → ℝ) : ‖β0 Y‖ ≤ gap_β⁻¹ := by
    dsimp only [β0]
    by_cases hY : Y ∈ good
    · rw [Set.indicator_of_mem hY, norm_inv]; exact inv_anti₀ hgap hY.2
    · rw [Set.indicator_of_notMem hY, norm_zero]; positivity
  have hDj_upd (Y : Fin n → Fin p → ℝ) (u : Fin p → ℝ) : Dj (Function.update Y j u) = Dj Y := by
    dsimp only [Dj, Yof]
    rw [zeroCol_scaledSqrtMul_eq, zeroCol_scaledSqrtMul_eq, Function.update_idem]
  have hβ0_upd (Y : Fin n → Fin p → ℝ) (u : Fin p → ℝ) : β0 (Function.update Y j u) = β0 Y := by
    have ht : tDj (Function.update Y j u) = tDj Y := by dsimp only [tDj]; rw [hDj_upd]
    have hmem : Function.update Y j u ∈ good ↔ Y ∈ good := by
      simp only [good, Set.mem_inter_iff, Set.mem_ofPred_eq, Function.update_idem, ht]
    dsimp only [β0]
    by_cases hY : Y ∈ good
    · rw [Set.indicator_of_mem (hmem.mpr hY), Set.indicator_of_mem hY, ht]
    · rw [Set.indicator_of_notMem (mt hmem.mp hY), Set.indicator_of_notMem hY]
  have htDR_eq_cycle (Y : Fin n → Fin p → ℝ) :
      tDR Y = ((n : ℂ)⁻¹) * ((R₀ * Dj Y) * Bℂ).trace := by
    dsimp only [tDR]; congr 1
    calc (Dj Y * (Bℂ * R₀)).trace = ((Dj Y * Bℂ) * R₀).trace := by rw [Matrix.mul_assoc]
      _ = (R₀ * (Dj Y * Bℂ)).trace := Matrix.trace_mul_comm _ _
      _ = ((R₀ * Dj Y) * Bℂ).trace := by rw [Matrix.mul_assoc]
  have hqR_meas : Measurable qR := by
    have hcol := measurable_colVecC_scaled B j
    have hRD : Measurable (fun Y ↦ R₀ * Dj Y) :=
      measurable_const.mul (measurable_gramRes_zeroCol_matrixOfCols B j z)
    dsimp only [qR]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def]
    exact Finset.measurable_sum _ fun a _ ↦
      (Complex.continuous_conj.measurable.comp ((measurable_pi_apply a).comp hcol)).mul
        (Finset.measurable_sum _ fun b _ ↦
          ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hRD)).mul
            ((measurable_pi_apply b).comp hcol))
  have htDR_meas : Measurable tDR := by
    have hmat : Measurable (fun Y ↦ Dj Y * (Bℂ * R₀)) :=
      (measurable_gramRes_zeroCol_matrixOfCols B j z).mul measurable_const
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hmat))
  let f1 : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦
    β0 (clampCols B_ent Y) * (qR (clampCols B_ent Y) - tDR (clampCols B_ent Y))
  let f2 : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦
    (looBeta (Yof (clampCols B_ent Y)) j z - β0 (clampCols B_ent Y)) *
      (qR (clampCols B_ent Y) - tDR (clampCols B_ent Y))
  have hcl := measurable_clampCols B_ent (n := n) (p := p)
  have hf1_meas : Measurable f1 := (hβ0_meas.comp hcl).mul ((hqR_meas.sub htDR_meas).comp hcl)
  have hf2_meas : Measurable f2 :=
    (((measurable_looBeta_scaled B j z).sub hβ0_meas).comp hcl).mul
      ((hqR_meas.sub htDR_meas).comp hcl)
  have hqR_cl_bdd (Y : Fin n → Fin p → ℝ) :
      ‖qR (clampCols B_ent Y) - tDR (clampCols B_ent Y)‖ ≤ C_qR := by
    set Y' := clampCols B_ent Y
    refine (norm_sub_le _ _).trans ?_
    have hq_le : ‖qR Y'‖ ≤ (p : ℝ) * B_ent ^ 2 * (U * M_R0 / ((n : ℝ) * z.im)) := by
      have hupd_self : Function.update Y' j (Y' j) = Y' := Function.update_eq_self j Y'
      have hqf := quadForm_colVecC_scaledSqrtMul_eq B Y' j (Y' j) (R₀ * Dj Y')
      rw [hupd_self] at hqf
      set A_R := ((n : ℂ)⁻¹) • (Tℂ * (R₀ * Dj Y') * Tℂ)
      have hAR_norm : ‖A_R‖ ≤ U * M_R0 / ((n : ℝ) * z.im) := by
        have h1 := (norm_and_frobeniusSqC_scaled_conj_le (n := n) hB hB_U (R₀ * Dj Y')).1
        have hD : ‖Dj Y'‖ ≤ z.im⁻¹ := by
          simpa [abs_of_pos hz] using l2_opNorm_gramRes_le (zeroCol (Yof Y') j) hz.ne'
        have hRD : ‖R₀ * Dj Y'‖ ≤ M_R0 * z.im⁻¹ := (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul hR0_norm hD (norm_nonneg _) hM_R0)
        calc ‖A_R‖ ≤ U * ‖R₀ * Dj Y'‖ / (n : ℝ) := h1
          _ ≤ U * (M_R0 * z.im⁻¹) / (n : ℝ) := by gcongr
          _ = U * M_R0 / ((n : ℝ) * z.im) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      have hu_sq : ∑ i : Fin p, ‖(Y' j i : ℂ)‖ ^ 2 ≤ (p : ℝ) * B_ent ^ 2 := by
        calc ∑ i : Fin p, ‖(Y' j i : ℂ)‖ ^ 2
            ≤ ∑ _i : Fin p, B_ent ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              simp only [Y', clampCols_apply, Complex.norm_real, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampVec_le (by linarith) _ i) 2
          _ = (p : ℝ) * B_ent ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      calc ‖qR Y'‖ = ‖star (fun i ↦ (Y' j i : ℂ)) ⬝ᵥ (A_R *ᵥ fun i ↦ (Y' j i : ℂ))‖ := by
            dsimp only [qR, Yof]; rw [hqf]
        _ ≤ ‖A_R‖ * ∑ i : Fin p, ‖(Y' j i : ℂ)‖ ^ 2 := norm_quadForm_le_l2_opNorm_mul_sum_sq _ _
        _ ≤ (U * M_R0 / ((n : ℝ) * z.im)) * ((p : ℝ) * B_ent ^ 2) :=
            mul_le_mul hAR_norm hu_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = (p : ℝ) * B_ent ^ 2 * (U * M_R0 / ((n : ℝ) * z.im)) := by ring
    have ht_le : ‖tDR Y'‖ ≤ (p : ℝ) * (U * M_R0 / ((n : ℝ) * z.im)) := by
      dsimp only [tDR]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have h1 := norm_trace_gramRes_mul_le (zeroCol (Yof Y') j) hz (Bℂ * R₀)
      have hBR : ‖Bℂ * R₀‖ ≤ U * M_R0 := (Matrix.l2_opNorm_mul Bℂ R₀).trans (by
        rw [l2_opNorm_map_ofReal_eq B]; exact mul_le_mul hB_U hR0_norm (norm_nonneg _) hU_nn)
      calc (n : ℝ)⁻¹ * ‖(Dj Y' * (Bℂ * R₀)).trace‖
          ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (‖Bℂ * R₀‖ / z.im)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (U * M_R0 / z.im)) := by gcongr
        _ = (p : ℝ) * (U * M_R0 / ((n : ℝ) * z.im)) := by ring
    calc ‖qR Y'‖ + ‖tDR Y'‖
        ≤ (p : ℝ) * B_ent ^ 2 * (U * M_R0 / ((n : ℝ) * z.im)) +
            (p : ℝ) * (U * M_R0 / ((n : ℝ) * z.im)) := add_le_add hq_le ht_le
      _ = C_qR := by dsimp only [C_qR]; ring
  have hf1_bdd (Y : Fin n → Fin p → ℝ) : ‖f1 Y‖ ≤ gap_β⁻¹ * C_qR := by
    dsimp only [f1]; rw [norm_mul]
    exact mul_le_mul (hβ0_bdd _) (hqR_cl_bdd Y) (norm_nonneg _) (by positivity)
  have hf2_bdd (Y : Fin n → Fin p → ℝ) : ‖f2 Y‖ ≤ D1_univ := by
    dsimp only [f2]; rw [norm_mul]
    have hdiff : ‖looBeta (Yof (clampCols B_ent Y)) j z - β0 (clampCols B_ent Y)‖ ≤
        ‖z‖ / z.im + gap_β⁻¹ :=
      (norm_sub_le _ _).trans (add_le_add (norm_looBeta_le _ j hz) (hβ0_bdd _))
    exact mul_le_mul hdiff (hqR_cl_bdd Y) (norm_nonneg _) (by positivity)
  -- Push the `P`-integral to `Measure.pi μ` and split `f1 + f2`
  have hae_u : ∀ᵐ u ∂(μ j), clampVec B_ent u = u :=
    (ae_forall_abs_le_map_col hZ hZ_bdd j).mono fun u hu ↦ clampVec_eq_self hu
  have hcl_upd (y : Fin n → Fin p → ℝ) (u : Fin p → ℝ) (hu : clampVec B_ent u = u) :
      clampCols B_ent (Function.update y j u) = Function.update (clampCols B_ent y) j u := by
    funext l
    by_cases hlj : l = j
    · subst hlj; simp [hu]
    · simp [Function.update_of_ne hlj]
  have hf1_zero : ∫ Y, f1 Y ∂Measure.pi μ = 0 := by
    rw [← integral_coordExpect_complex μ j hf1_meas hf1_bdd]
    have hinner (y : Fin n → Fin p → ℝ) : ∫ u, f1 (Function.update y j u) ∂(μ j) = 0 := by
      set y' := clampCols B_ent y
      have hcongr : ∫ u, f1 (Function.update y j u) ∂(μ j) =
          β0 y' * ∫ u, (qR (Function.update y' j u) - tDR y') ∂(μ j) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (hae_u.mono fun u hu ↦ ?_)
        dsimp only [f1]
        rw [hcl_upd y u hu, hβ0_upd y' u]
        have ht_upd : tDR (Function.update y' j u) = tDR y' := by dsimp only [tDR]; rw [hDj_upd]
        rw [ht_upd]
      rw [hcongr]
      have hq_int : Integrable (fun u ↦ qR (Function.update y' j u)) (μ j) := by
        have hm : Measurable (fun u ↦ qR (Function.update y' j u)) := by
          have hrew : (fun u ↦ qR (Function.update y' j u)) = fun u ↦
              star (colVecC (Yof (Function.update y' j u)) j) ⬝ᵥ
                ((R₀ * Dj y') *ᵥ colVecC (Yof (Function.update y' j u)) j) := by
            ext u; dsimp only [qR]; rw [hDj_upd]
          rw [hrew]; exact measurable_quadForm_scaled B y' j (R₀ * Dj y')
        refine Integrable.of_bound hm.aestronglyMeasurable (C_qR + ‖tDR y'‖)
          (hae_u.mono fun u hu ↦ ?_)
        have hq_le := hqR_cl_bdd (Function.update y j u)
        rw [hcl_upd y u hu] at hq_le
        have ht_upd : tDR (Function.update y' j u) = tDR y' := by dsimp only [tDR]; rw [hDj_upd]
        rw [ht_upd] at hq_le
        have htri := norm_le_norm_sub_add (qR (Function.update y' j u)) (tDR y')
        linarith
      have hq_mean : ∫ u, qR (Function.update y' j u) ∂(μ j) = tDR y' := by
        have hrew : (fun u ↦ qR (Function.update y' j u)) = fun u ↦
            star (colVecC (Yof (Function.update y' j u)) j) ⬝ᵥ
              ((R₀ * Dj y') *ᵥ colVecC (Yof (Function.update y' j u)) j) := by
          ext u; dsimp only [qR]; rw [hDj_upd]
        rw [hrew, htDR_eq_cycle y']
        exact integral_quadForm_scaled_eq_trace hB hZ hZ_bdd y' j (R₀ * Dj y')
      rw [integral_sub hq_int (integrable_const _), hq_mean, integral_const, probReal_univ,
        one_smul, sub_self, mul_zero]
    simp_rw [hinner, integral_zero]
  have hP_eq_f2 :
      ∫ ω, looBeta (Yof (cols ω)) j z * (qR (cols ω) - tDR (cols ω)) ∂P =
        ∫ Y, f2 Y ∂Measure.pi μ := by
    have h1 : ∫ ω, looBeta (Yof (cols ω)) j z * (qR (cols ω) - tDR (cols ω)) ∂P =
        ∫ Y, (f1 Y + f2 Y) ∂Measure.pi μ := by
      have hf12_meas : Measurable (fun Y ↦ f1 Y + f2 Y) := hf1_meas.add hf2_meas
      rw [← hmap, integral_map hcols_meas hf12_meas.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [f1, f2]
      rw [clampCols_eq_self fun l i ↦ hZ_bdd ω i l]; ring
    have hf1_int : Integrable f1 (Measure.pi μ) :=
      Integrable.of_bound hf1_meas.aestronglyMeasurable (gap_β⁻¹ * C_qR) (ae_of_all _ hf1_bdd)
    have hf2_int : Integrable f2 (Measure.pi μ) :=
      Integrable.of_bound hf2_meas.aestronglyMeasurable D1_univ (ae_of_all _ hf2_bdd)
    rw [h1, integral_add hf1_int hf2_int, hf1_zero, zero_add]
  rw [hP_eq_f2]
  -- Bound `‖∫ Y, f2 Y‖ ≤ ∫ Y, coordExpect μ j (‖f2 ·‖) Y`
  have hf2_ce_eq : ∫ Y, ‖f2 Y‖ ∂Measure.pi μ =
      ∫ Y, coordExpect μ j (fun W ↦ ‖f2 W‖) Y ∂Measure.pi μ :=
    (integral_coordExpect μ j hf2_meas.norm (Cf := D1_univ) fun Y ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]; exact hf2_bdd Y).symm
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [hf2_ce_eq]
  let Bbox : Set (Fin n → Fin p → ℝ) := {Y | ∀ l i, |Y l i| ≤ B_ent}
  have hBbox_meas : MeasurableSet Bbox := by
    have : Bbox = ⋂ l : Fin n, ⋂ i : Fin p, {Y : Fin n → Fin p → ℝ | |Y l i| ≤ B_ent} := by
      ext Y; simp [Bbox]
    rw [this]
    exact MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun i ↦
      measurableSet_le (continuous_abs.measurable.comp
        ((measurable_pi_apply i).comp (measurable_pi_apply l))) measurable_const
  have hBbox_compl : (Measure.pi μ) Bboxᶜ = 0 := by
    rw [← hmap, Measure.map_apply_of_aemeasurable hcols_meas hBbox_meas.compl]
    have hemp : cols ⁻¹' Bboxᶜ = ∅ := by ext ω; simp [Bbox, cols, hZ_bdd]
    rw [hemp, measure_empty]
  have hgood_box_compl : (Measure.pi μ).real (Bbox ∩ good)ᶜ ≤ p_bad_y := by
    rw [Set.compl_inter]
    refine (measureReal_union_le _ _).trans ?_
    have h0 : (Measure.pi μ).real Bboxᶜ = 0 := by simp [Measure.real, hBbox_compl]
    rw [h0, zero_add]
    exact stage2_bad_col_prob_le hB hZ hz hB_U ha₁ hp₁_nn hgap hStage1 hmean_tD hstep_tD j
  have hce_on_good (y : Fin n → Fin p → ℝ) (hy : y ∈ Bbox ∩ good) :
      coordExpect μ j (fun W ↦ ‖f2 W‖) y ≤
        ((1 + M_R0 ^ 2) / gap_β ^ 2) *
          (4 * quadMomentConst 0 * M4 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2)) + D1_univ * p_bad_u := by
    obtain ⟨hy_box, hy1, hy2⟩ := hy
    have hcl_y : clampCols B_ent y = y := clampCols_eq_self hy_box
    have hf1_le := (stage2_frobenius_on_good1 hz hB_U hδ hre j y hy1).1
    set D0 := Dj y
    set t1 := tDj y
    let q1u : (Fin p → ℝ) → ℂ := fun u ↦ looQuad (Yof (Function.update y j u)) j z
    let Sbad : Set (Fin p → ℝ) := {u | gap_β / 2 < ‖q1u u - t1‖}
    have hq1_eq (u : Fin p → ℝ) : q1u u = star (colVecC (Yof (Function.update y j u)) j) ⬝ᵥ
        (D0 *ᵥ colVecC (Yof (Function.update y j u)) j) := by
      have h0 : zeroCol (Yof (Function.update y j u)) j = zeroCol (Yof y) j := by
        dsimp only [Yof]
        rw [zeroCol_scaledSqrtMul_eq, zeroCol_scaledSqrtMul_eq, Function.update_idem]
      simp only [q1u, looQuad_def, D0, Dj, h0]
    have hq1_fun : q1u = fun u ↦ star (colVecC (Yof (Function.update y j u)) j) ⬝ᵥ
        (D0 *ᵥ colVecC (Yof (Function.update y j u)) j) := funext hq1_eq
    have hSbad_meas : MeasurableSet Sbad := by
      have hm : Measurable q1u := by rw [hq1_fun]; exact measurable_quadForm_scaled B y j D0
      exact measurableSet_lt measurable_const (hm.sub measurable_const).norm
    have hSbad_prob : (μ j).real Sbad ≤ p_bad_u :=
      stage2_bad_u_prob_le hB hZ hZ_bdd hB1 hM4 hz hB_U hgap y j hf1_le
    have hf2u_int : Integrable (fun u ↦ ‖f2 (Function.update y j u)‖) (μ j) :=
      Integrable.of_bound (hf2_meas.comp (measurable_update_col y j)).norm.aestronglyMeasurable
        D1_univ (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hf2_bdd _)
    have hq1_int : Integrable (fun u ↦ ‖q1u u - t1‖ ^ 2) (μ j) := by
      rw [hq1_fun]; exact integrable_norm_quadForm_scaled_sub_trace_pow B hZ hZ_bdd y j D0 2
    have hqR_int : Integrable (fun u ↦ ‖qR (Function.update y j u) - tDR y‖ ^ 2) (μ j) := by
      have hrew : (fun u ↦ ‖qR (Function.update y j u) - tDR y‖ ^ 2) = fun u ↦
          ‖star (colVecC (Yof (Function.update y j u)) j) ⬝ᵥ
              ((R₀ * D0) *ᵥ colVecC (Yof (Function.update y j u)) j) -
            ((n : ℂ)⁻¹) * ((R₀ * D0) * Bℂ).trace‖ ^ 2 := by
        ext u; dsimp only [qR]; rw [hDj_upd, htDR_eq_cycle y]
      rw [hrew]; exact integrable_norm_quadForm_scaled_sub_trace_pow B hZ hZ_bdd y j (R₀ * D0) 2
    have hq1_L2 : ∫ u, ‖q1u u - t1‖ ^ 2 ∂(μ j) ≤
        4 * quadMomentConst 0 * M4 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2) := by
      have h := stage2_looQuad_moment_le hB hZ hZ_bdd hB1 hM4 hz hB_U y j hf1_le 0
      dsimp only [F1_bd, stage2F1] at h ⊢; convert h using 1; ring
    have hqR_L2 : ∫ u, ‖qR (Function.update y j u) - tDR y‖ ^ 2 ∂(μ j) ≤
        M_R0 ^ 2 * (4 * quadMomentConst 0 * M4 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2)) := by
      have hrew : (fun u ↦ ‖qR (Function.update y j u) - tDR y‖ ^ 2) = fun u ↦
          ‖star (colVecC (Yof (Function.update y j u)) j) ⬝ᵥ
              ((R₀ * D0) *ᵥ colVecC (Yof (Function.update y j u)) j) -
            ((n : ℂ)⁻¹) * ((R₀ * D0) * Bℂ).trace‖ ^ 2 := by
        ext u; dsimp only [qR]; rw [hDj_upd, htDR_eq_cycle y]
      rw [hrew]
      have hqm := integral_norm_quadForm_scaled_sub_trace_pow_le hB hZ hZ_bdd hB1 hM4 y j 0
        (R₀ * D0)
      dsimp only at hqm
      set A_R := ((n : ℂ)⁻¹) • (Tℂ * (R₀ * D0) * Tℂ)
      have hAR_frob : Matrix.frobeniusSqC A_R ≤ M_R0 ^ 2 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2) := by
        have h1 := (norm_and_frobeniusSqC_scaled_conj_le (n := n) hB hB_U (R₀ * D0)).2
        have hRD_f : Matrix.frobeniusSqC (R₀ * D0) ≤ M_R0 ^ 2 * F1_bd :=
          (frobeniusSqC_mul_le_left R₀ D0).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
            hR0_norm 2) hf1_le (Matrix.frobeniusSqC_nonneg _) (sq_nonneg M_R0))
        calc Matrix.frobeniusSqC A_R ≤ U ^ 2 * Matrix.frobeniusSqC (R₀ * D0) / (n : ℝ) ^ 2 := h1
          _ ≤ U ^ 2 * (M_R0 ^ 2 * F1_bd) / (n : ℝ) ^ 2 := by gcongr
          _ = M_R0 ^ 2 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2) := by ring
      have hqm' : ∫ u, ‖star (colVecC (Yof (Function.update y j u)) j) ⬝ᵥ
            ((R₀ * D0) *ᵥ colVecC (Yof (Function.update y j u)) j) -
            ((n : ℂ)⁻¹) * ((R₀ * D0) * Bℂ).trace‖ ^ 2 ∂(μ j) ≤
          4 * quadMomentConst 0 * M4 * Matrix.frobeniusSqC A_R := by
        refine hqm.trans_eq ?_; norm_num; ring
      refine hqm'.trans ?_
      have hc_nn : 0 ≤ 4 * quadMomentConst 0 * M4 := by
        have := (quadMomentConst_pos 0).le; positivity
      calc 4 * quadMomentConst 0 * M4 * Matrix.frobeniusSqC A_R
          ≤ 4 * quadMomentConst 0 * M4 * (M_R0 ^ 2 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hAR_frob hc_nn
        _ = M_R0 ^ 2 * (4 * quadMomentConst 0 * M4 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2)) := by ring
    rw [coordExpect_def, ← integral_add_compl hSbad_meas hf2u_int, add_comm]
    refine add_le_add ?_ ?_
    · have hdom_int : Integrable (fun u ↦ (1 / gap_β ^ 2) *
          (‖q1u u - t1‖ ^ 2 + ‖qR (Function.update y j u) - tDR y‖ ^ 2)) (μ j) :=
        (hq1_int.add hqR_int).const_mul _
      have hae_pt : ∀ᵐ u ∂((μ j).restrict Sbadᶜ),
          ‖f2 (Function.update y j u)‖ ≤ (1 / gap_β ^ 2) *
            (‖q1u u - t1‖ ^ 2 + ‖qR (Function.update y j u) - tDR y‖ ^ 2) := by
        filter_upwards [ae_restrict_of_ae hae_u, ae_restrict_mem hSbad_meas.compl] with u hu hu_not
        have hq1_le : ‖q1u u - t1‖ ≤ gap_β / 2 := not_lt.mp hu_not
        have h1q_ge : gap_β / 2 ≤ ‖1 + q1u u‖ := by
          have htri := norm_sub_norm_le (1 + t1) (-(q1u u - t1))
          have heq : 1 + t1 - -(q1u u - t1) = 1 + q1u u := by ring
          have hy2' : gap_β ≤ ‖1 + t1‖ := hy2
          rw [heq, norm_neg] at htri; linarith [hy2', hq1_le, htri]
        have h1q_ne : 1 + q1u u ≠ 0 := norm_pos_iff.mp (by linarith)
        have h1t_ne : 1 + t1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hgap hy2)
        have hβ_sub : looBeta (Yof (Function.update y j u)) j z - (1 + t1)⁻¹ =
            -looBeta (Yof (Function.update y j u)) j z * (1 + t1)⁻¹ * (q1u u - t1) := by
          rw [looBeta_def]
          change (1 + q1u u)⁻¹ - (1 + t1)⁻¹ = -(1 + q1u u)⁻¹ * (1 + t1)⁻¹ * (q1u u - t1)
          field_simp [h1q_ne, h1t_ne]; ring
        have hβ_norm : ‖looBeta (Yof (Function.update y j u)) j z - (1 + t1)⁻¹‖ ≤
            (2 / gap_β ^ 2) * ‖q1u u - t1‖ := by
          rw [hβ_sub, norm_mul, norm_mul, norm_neg, looBeta_def, norm_inv, norm_inv]
          have h1 : ‖1 + q1u u‖⁻¹ ≤ 2 / gap_β := by
            calc ‖1 + q1u u‖⁻¹ ≤ (gap_β / 2)⁻¹ := inv_anti₀ (by positivity) h1q_ge
              _ = 2 / gap_β := by rw [inv_div]
          have h2 : ‖1 + t1‖⁻¹ ≤ gap_β⁻¹ := inv_anti₀ hgap hy2
          calc ‖1 + q1u u‖⁻¹ * ‖1 + t1‖⁻¹ * ‖q1u u - t1‖
              ≤ (2 / gap_β) * gap_β⁻¹ * ‖q1u u - t1‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity))
                  (norm_nonneg _)
            _ = (2 / gap_β ^ 2) * ‖q1u u - t1‖ := by rw [sq]; field_simp [hgap.ne']
        have hf2_eq : f2 (Function.update y j u) =
            (looBeta (Yof (Function.update y j u)) j z - (1 + t1)⁻¹) *
              (qR (Function.update y j u) - tDR y) := by
          dsimp only [f2]
          rw [hcl_upd y u hu, hcl_y, hβ0_upd y u]
          have ht_upd : tDR (Function.update y j u) = tDR y := by dsimp only [tDR]; rw [hDj_upd]
          have hβ_y : β0 y = (1 + t1)⁻¹ := Set.indicator_of_mem (show y ∈ good from ⟨hy1, hy2⟩) _
          rw [ht_upd, hβ_y]
        rw [hf2_eq, norm_mul]
        have hamgm : 2 * (‖q1u u - t1‖ * ‖qR (Function.update y j u) - tDR y‖) ≤
            ‖q1u u - t1‖ ^ 2 + ‖qR (Function.update y j u) - tDR y‖ ^ 2 := by
          nlinarith [sq_nonneg (‖q1u u - t1‖ - ‖qR (Function.update y j u) - tDR y‖)]
        calc ‖looBeta (Yof (Function.update y j u)) j z - (1 + t1)⁻¹‖ *
                ‖qR (Function.update y j u) - tDR y‖
            ≤ ((2 / gap_β ^ 2) * ‖q1u u - t1‖) * ‖qR (Function.update y j u) - tDR y‖ :=
              mul_le_mul_of_nonneg_right hβ_norm (norm_nonneg _)
          _ = (1 / gap_β ^ 2) * (2 * (‖q1u u - t1‖ * ‖qR (Function.update y j u) - tDR y‖)) := by
              ring
          _ ≤ (1 / gap_β ^ 2) *
                (‖q1u u - t1‖ ^ 2 + ‖qR (Function.update y j u) - tDR y‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hamgm (by positivity)
      calc ∫ u in Sbadᶜ, ‖f2 (Function.update y j u)‖ ∂(μ j)
          ≤ ∫ u in Sbadᶜ, (1 / gap_β ^ 2) *
              (‖q1u u - t1‖ ^ 2 + ‖qR (Function.update y j u) - tDR y‖ ^ 2) ∂(μ j) :=
            integral_mono_ae hf2u_int.integrableOn hdom_int.integrableOn hae_pt
        _ ≤ ∫ u, (1 / gap_β ^ 2) *
              (‖q1u u - t1‖ ^ 2 + ‖qR (Function.update y j u) - tDR y‖ ^ 2) ∂(μ j) :=
            setIntegral_le_integral hdom_int (ae_of_all _ fun _ ↦ by positivity)
        _ = (1 / gap_β ^ 2) * ((∫ u, ‖q1u u - t1‖ ^ 2 ∂(μ j)) +
              (∫ u, ‖qR (Function.update y j u) - tDR y‖ ^ 2 ∂(μ j))) := by
            rw [integral_const_mul, integral_add hq1_int hqR_int]
        _ ≤ (1 / gap_β ^ 2) * (4 * quadMomentConst 0 * M4 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2) +
              M_R0 ^ 2 * (4 * quadMomentConst 0 * M4 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_left (add_le_add hq1_L2 hqR_L2) (by positivity)
        _ = ((1 + M_R0 ^ 2) / gap_β ^ 2) *
              (4 * quadMomentConst 0 * M4 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2)) := by ring
    · calc ∫ u in Sbad, ‖f2 (Function.update y j u)‖ ∂(μ j)
          ≤ ∫ _u in Sbad, D1_univ ∂(μ j) :=
            setIntegral_mono_on hf2u_int.integrableOn (integrableOn_const (measure_ne_top _ _))
              hSbad_meas fun u _ ↦ hf2_bdd _
        _ = D1_univ * (μ j).real Sbad := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ D1_univ * p_bad_u := mul_le_mul_of_nonneg_left hSbad_prob hD1_nn
  have hce_bd (y : Fin n → Fin p → ℝ) : coordExpect μ j (fun W ↦ ‖f2 W‖) y ≤ D1_univ := by
    rw [coordExpect_def]
    have hint : Integrable (fun u ↦ ‖f2 (Function.update y j u)‖) (μ j) :=
      Integrable.of_bound (hf2_meas.comp (measurable_update_col y j)).norm.aestronglyMeasurable
        D1_univ (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hf2_bdd _)
    exact (integral_mono hint (integrable_const D1_univ) fun u ↦ hf2_bdd _).trans_eq (by simp)
  have hce_int : Integrable (coordExpect μ j (fun W ↦ ‖f2 W‖)) (Measure.pi μ) :=
    Integrable.of_bound (measurable_coordExpect μ j hf2_meas.norm).aestronglyMeasurable D1_univ
      (ae_of_all _ fun y ↦ by
        have hnn : 0 ≤ coordExpect μ j (fun W ↦ ‖f2 W‖) y := integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_of_nonneg hnn]; exact hce_bd y)
  have hgood_box_meas : MeasurableSet (Bbox ∩ good) := hBbox_meas.inter hgood_meas
  rw [← integral_add_compl hgood_box_meas hce_int]
  set G1 := ((1 + M_R0 ^ 2) / gap_β ^ 2) *
    (4 * quadMomentConst 0 * M4 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2)) + D1_univ * p_bad_u
  have hG1_nn : 0 ≤ G1 := by
    have hq0 := (quadMomentConst_pos 0).le
    have hq6 := (quadMomentConst_pos 6).le
    dsimp only [G1, p_bad_u, stage2BadU, stage2F1]; positivity
  have hpi_le_one : (Measure.pi μ).real (Bbox ∩ good) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  calc (∫ y in Bbox ∩ good, coordExpect μ j (fun W ↦ ‖f2 W‖) y ∂Measure.pi μ) +
        (∫ y in (Bbox ∩ good)ᶜ, coordExpect μ j (fun W ↦ ‖f2 W‖) y ∂Measure.pi μ)
      ≤ (∫ _y in Bbox ∩ good, G1 ∂Measure.pi μ) +
          (∫ _y in (Bbox ∩ good)ᶜ, D1_univ ∂Measure.pi μ) :=
        add_le_add
          (setIntegral_mono_on hce_int.integrableOn (integrableOn_const (measure_ne_top _ _))
            hgood_box_meas hce_on_good)
          (setIntegral_mono_on hce_int.integrableOn (integrableOn_const (measure_ne_top _ _))
            hgood_box_meas.compl fun y _ ↦ hce_bd y)
    _ = G1 * (Measure.pi μ).real (Bbox ∩ good) + D1_univ * (Measure.pi μ).real (Bbox ∩ good)ᶜ := by
        rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_comm _ G1,
          mul_comm _ D1_univ]
    _ ≤ G1 * 1 + D1_univ * p_bad_y :=
        add_le_add (mul_le_mul_of_nonneg_left hpi_le_one hG1_nn)
          (mul_le_mul_of_nonneg_left hgood_box_compl hD1_nn)
    _ = ((1 + M_R0 ^ 2) / gap_β ^ 2) *
          (4 * quadMomentConst 0 * M4 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2)) +
          D1_univ * (p_bad_u + p_bad_y) := by dsimp only [G1]; ring

/-- Stage-2 Term-2 bound: `‖∫ ω, looBeta_j * (tDR_j - tDR) ∂P‖ ≤ B2`. -/
private theorem stage2_bias_term2_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) {U a₁ δ_gap N₁ p₁ gap_β M_R0 : ℝ}
    (hB_U : ‖B‖ ≤ U) (ha₁ : 0 < a₁) (hδ : 0 < δ_gap) (hre : a₁ + δ_gap ≤ z.re)
    (hN₁ : 0 ≤ N₁) (hp₁_nn : 0 ≤ p₁) (hgap : 0 < gap_β) (hM_R0 : 0 ≤ M_R0)
    (hStage1 : P {ω | N₁ < (eigCountGt
        (Matrix.isHermitian_anisotropicSampleCovariance B (Z ω)) a₁ : ℝ)} ≤
      ENNReal.ofReal p₁)
    (hmean_tD : 2 * gap_β ≤
      ‖1 + ((n : ℂ)⁻¹) *
        ∫ ω, (gramRes (scaledSqrtMul B (Z ω)) z * B.map Complex.ofReal).trace ∂P‖)
    (hstep_tD : U / ((n : ℝ) * z.im) ≤ gap_β / 2)
    (R₀ : Matrix (Fin p) (Fin p) ℂ) (hR0_norm : ‖R₀‖ ≤ M_R0) (j : Fin n) :
    let cols : Ω → Fin n → Fin p → ℝ := fun ω l i ↦ Z ω i l
    let Yof : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin n) ℝ :=
      fun Y ↦ scaledSqrtMul B (matrixOfCols Y)
    let tDR : (Fin n → Fin p → ℝ) → ℂ :=
      fun Y ↦ ((n : ℂ)⁻¹) * (gramRes (Yof Y) z * (B.map Complex.ofReal * R₀)).trace
    let tDRj : (Fin n → Fin p → ℝ) → ℂ :=
      fun Y ↦ ((n : ℂ)⁻¹) * (gramRes (zeroCol (Yof Y) j) z * (B.map Complex.ofReal * R₀)).trace
    let D2_univ : ℝ := (‖z‖ / z.im) * (U * M_R0 / ((n : ℝ) * z.im))
    ‖∫ ω, looBeta (Yof (cols ω)) j z * (tDRj (cols ω) - tDR (cols ω)) ∂P‖ ≤
      (2 / gap_β) ^ 2 * M_R0 * (U ^ 2 * stage2F1 p δ_gap N₁ z.im / (n : ℝ) ^ 2) +
        D2_univ * (stage2BadU p n M4 B_ent U δ_gap N₁ z.im gap_β +
          stage2BadY n U p₁ z.im gap_β) := by
  intro cols Yof tDR tDRj D2_univ
  set F1_bd : ℝ := stage2F1 p δ_gap N₁ z.im
  set p_bad_u : ℝ := stage2BadU p n M4 B_ent U δ_gap N₁ z.im gap_β
  set p_bad_y : ℝ := stage2BadY n U p₁ z.im gap_β
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hU_nn : 0 ≤ U := (norm_nonneg B).trans hB_U
  have hF1_nn : 0 ≤ F1_bd := by dsimp only [F1_bd, stage2F1]; positivity
  have hD2_nn : 0 ≤ D2_univ := by positivity
  set Bℂ : Matrix (Fin p) (Fin p) ℂ := B.map Complex.ofReal
  let Ycols : Fin n → Ω → Fin p → ℝ := fun l ω i ↦ Z ω i l
  have hY_meas : ∀ l, AEMeasurable (Ycols l) P :=
    aemeasurable_cols_of_entries hZ.aemeasurable_entry
  have hcols_meas : AEMeasurable cols P := aemeasurable_pi_iff.2 hY_meas
  let μ : Fin n → Measure (Fin p → ℝ) := fun l ↦ P.map (Ycols l)
  have hμ_prob : ∀ l, IsProbabilityMeasure (μ l) := fun l ↦
    ⟨by rw [Measure.map_apply_of_aemeasurable (hY_meas l) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hmap : P.map cols = Measure.pi μ :=
    (iIndepFun_cols_of_iIndepFun_entries hZ.aemeasurable_entry hZ.iIndepFun).map_fun_eq_pi_map
      hY_meas
  let Dj : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℂ :=
    fun Y ↦ gramRes (zeroCol (Yof Y) j) z
  let tDj : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦ ((n : ℂ)⁻¹) * (Dj Y * Bℂ).trace
  let good : Set (Fin n → Fin p → ℝ) :=
    {Y | (eigCountGt (Matrix.isHermitian_anisotropicSampleCovariance B
      (matrixOfCols (Function.update Y j 0))) a₁ : ℝ) ≤ N₁} ∩ {Y | gap_β ≤ ‖1 + tDj Y‖}
  have hgood_meas : MeasurableSet good := by
    have ht : Measurable tDj := by
      have hmat : Measurable (fun Y ↦ Dj Y * Bℂ) :=
        (measurable_gramRes_zeroCol_matrixOfCols B j z).mul measurable_const
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hmat))
    exact (measurableSet_le (measurable_eigCountGt_zeroCol_anisotropic hB j ha₁)
      measurable_const).inter (measurableSet_le measurable_const (measurable_const.add ht).norm)
  let g2 : (Fin n → Fin p → ℝ) → ℝ := fun Y ↦ ‖looBeta (Yof Y) j z * (tDRj Y - tDR Y)‖
  have hg2_meas : Measurable g2 := by
    have ht1 : Measurable tDR :=
      measurable_const.mul (measurable_trace_gramRes_mul B (Bℂ * R₀) z)
    have ht2 : Measurable tDRj := by
      have hmat : Measurable (fun Y ↦ Dj Y * (Bℂ * R₀)) :=
        (measurable_gramRes_zeroCol_matrixOfCols B j z).mul measurable_const
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hmat))
    exact ((measurable_looBeta_scaled B j z).mul (ht2.sub ht1)).norm
  have hBR_norm : ‖Bℂ * R₀‖ ≤ U * M_R0 := (Matrix.l2_opNorm_mul Bℂ R₀).trans (by
    rw [l2_opNorm_map_ofReal_eq B]; exact mul_le_mul hB_U hR0_norm (norm_nonneg _) hU_nn)
  have hg2_bdd (Y : Fin n → Fin p → ℝ) : g2 Y ≤ D2_univ := by
    dsimp only [g2, tDRj, tDR]
    rw [norm_mul, ← mul_sub, ← Matrix.trace_sub, ← Matrix.sub_mul, norm_mul, norm_inv,
      Complex.norm_natCast]
    have hdiff_sub : ((Dj Y - gramRes (Yof Y) z) * (Bℂ * R₀)).trace =
        -((gramRes (Yof Y) z - Dj Y) * (Bℂ * R₀)).trace := by
      rw [← Matrix.trace_neg, ← Matrix.neg_mul, neg_sub]
    have htr : ‖((Dj Y - gramRes (Yof Y) z) * (Bℂ * R₀)).trace‖ ≤ U * M_R0 / z.im := by
      rw [hdiff_sub, norm_neg]
      exact (norm_trace_gramRes_sub_loo_mul_le (Yof Y) j hz (Bℂ * R₀)).trans
        (div_le_div_of_nonneg_right hBR_norm hz.le)
    calc ‖looBeta (Yof Y) j z‖ * ((n : ℝ)⁻¹ * ‖((Dj Y - gramRes (Yof Y) z) * (Bℂ * R₀)).trace‖)
        ≤ (‖z‖ / z.im) * ((n : ℝ)⁻¹ * (U * M_R0 / z.im)) :=
          mul_le_mul (norm_looBeta_le _ j hz) (mul_le_mul_of_nonneg_left htr (by positivity))
            (by positivity) (by positivity)
      _ = D2_univ := by dsimp only [D2_univ]; ring
  have hP_le : ‖∫ ω, looBeta (Yof (cols ω)) j z * (tDRj (cols ω) - tDR (cols ω)) ∂P‖ ≤
      ∫ Y, coordExpect μ j g2 Y ∂Measure.pi μ := by
    calc ‖∫ ω, looBeta (Yof (cols ω)) j z * (tDRj (cols ω) - tDR (cols ω)) ∂P‖
        ≤ ∫ ω, g2 (cols ω) ∂P := norm_integral_le_integral_norm _
      _ = ∫ Y, g2 Y ∂Measure.pi μ := by
          rw [← hmap, integral_map hcols_meas hg2_meas.aestronglyMeasurable]
      _ = ∫ Y, coordExpect μ j g2 Y ∂Measure.pi μ :=
          (integral_coordExpect μ j hg2_meas (Cf := D2_univ) fun Y ↦ by
            rw [abs_of_nonneg (norm_nonneg _)]; exact hg2_bdd Y).symm
  refine hP_le.trans ?_
  have hce_on_good (y : Fin n → Fin p → ℝ) (hy : y ∈ good) :
      coordExpect μ j g2 y ≤
        (2 / gap_β) ^ 2 * M_R0 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2) + D2_univ * p_bad_u := by
    obtain ⟨hy1, hy2⟩ := hy
    have hf1_le := (stage2_frobenius_on_good1 hz hB_U hδ hre j y hy1).1
    set D0 := Dj y
    set t1 := tDj y
    have hzero_upd (u : Fin p → ℝ) :
        zeroCol (Yof (Function.update y j u)) j = zeroCol (Yof y) j := by
      dsimp only [Yof]
      rw [zeroCol_scaledSqrtMul_eq, zeroCol_scaledSqrtMul_eq, Function.update_idem]
    let q1u : (Fin p → ℝ) → ℂ := fun u ↦ looQuad (Yof (Function.update y j u)) j z
    have hq1_eq (u : Fin p → ℝ) : q1u u = star (colVecC (Yof (Function.update y j u)) j) ⬝ᵥ
        (D0 *ᵥ colVecC (Yof (Function.update y j u)) j) := by
      simp only [q1u, looQuad_def, D0, Dj, hzero_upd]
    have hq1_fun : q1u = fun u ↦ star (colVecC (Yof (Function.update y j u)) j) ⬝ᵥ
        (D0 *ᵥ colVecC (Yof (Function.update y j u)) j) := funext hq1_eq
    let Sbad : Set (Fin p → ℝ) := {u | gap_β / 2 < ‖q1u u - t1‖}
    have hSbad_meas : MeasurableSet Sbad := by
      have hm : Measurable q1u := by rw [hq1_fun]; exact measurable_quadForm_scaled B y j D0
      exact measurableSet_lt measurable_const (hm.sub measurable_const).norm
    have hSbad_prob : (μ j).real Sbad ≤ p_bad_u :=
      stage2_bad_u_prob_le hB hZ hZ_bdd hB1 hM4 hz hB_U hgap y j hf1_le
    have hg2u_int : Integrable (fun u ↦ g2 (Function.update y j u)) (μ j) :=
      Integrable.of_bound (hg2_meas.comp (measurable_update_col y j)).aestronglyMeasurable D2_univ
        (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hg2_bdd _)
    let qH : (Fin p → ℝ) → ℂ := fun u ↦
      star (colVecC (Yof (Function.update y j u)) j) ⬝ᵥ
        ((D0ᴴ * D0) *ᵥ colVecC (Yof (Function.update y j u)) j)
    have hqH_int : Integrable qH (μ j) := by
      set Tℂ := (CFC.sqrt B).map Complex.ofReal
      set AH := ((n : ℂ)⁻¹) • (Tℂ * (D0ᴴ * D0) * Tℂ)
      have hcol_bdd := ae_forall_abs_le_map_col hZ hZ_bdd j
      refine Integrable.of_bound (measurable_quadForm_scaled B y j (D0ᴴ * D0)).aestronglyMeasurable
        (‖AH‖ * ((p : ℝ) * B_ent ^ 2)) (hcol_bdd.mono fun u hu ↦ ?_)
      dsimp only [qH]; rw [quadForm_colVecC_scaledSqrtMul_eq B y j u (D0ᴴ * D0)]
      refine (norm_quadForm_le_l2_opNorm_mul_sum_sq AH _).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg AH))
      calc ∑ i : Fin p, ‖(u i : ℂ)‖ ^ 2
          ≤ ∑ _i : Fin p, B_ent ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hu i) 2
        _ = (p : ℝ) * B_ent ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hqH_re_nn (u : Fin p → ℝ) : 0 ≤ (qH u).re := by
      have hv : star (colVecC (Yof (Function.update y j u)) j) =
          colVecC (Yof (Function.update y j u)) j := by
        ext i; simp [colVecC_def]
      exact (norm_quadForm_gramRes_mul_le (zeroCol (Yof y) j) z (Bℂ * R₀) hv).2
    have hqH_re_int : ∫ u, (qH u).re ∂(μ j) ≤ U * F1_bd / (n : ℝ) := by
      have hre_eq : ∫ u, (qH u).re ∂(μ j) = (∫ u, qH u ∂(μ j)).re :=
        Complex.reCLM.integral_comp_comm hqH_int
      rw [hre_eq, integral_quadForm_scaled_eq_trace hB hZ hZ_bdd y j (D0ᴴ * D0)]
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_inv, Complex.norm_natCast, Matrix.mul_assoc]
      have htr_le : ‖(D0ᴴ * (D0 * Bℂ)).trace‖ ≤ U * F1_bd := by
        calc ‖(D0ᴴ * (D0 * Bℂ)).trace‖
            ≤ Real.sqrt (Matrix.frobeniusSqC D0ᴴ) * Real.sqrt (Matrix.frobeniusSqC (D0 * Bℂ)) :=
              norm_trace_mul_le_sqrt_frobeniusSqC _ _
          _ ≤ Real.sqrt (Matrix.frobeniusSqC D0) *
                Real.sqrt (‖Bℂ‖ ^ 2 * Matrix.frobeniusSqC D0) := by
              rw [frobeniusSqC_conjTranspose]; gcongr; exact frobeniusSqC_mul_le_right _ _
          _ = ‖Bℂ‖ * Matrix.frobeniusSqC D0 := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
              calc Real.sqrt (Matrix.frobeniusSqC D0) *
                      (‖Bℂ‖ * Real.sqrt (Matrix.frobeniusSqC D0))
                  = ‖Bℂ‖ * (Real.sqrt (Matrix.frobeniusSqC D0) *
                      Real.sqrt (Matrix.frobeniusSqC D0)) := by ring
                _ = ‖Bℂ‖ * Matrix.frobeniusSqC D0 := by
                    rw [Real.mul_self_sqrt (Matrix.frobeniusSqC_nonneg _)]
          _ ≤ U * F1_bd := by
              rw [l2_opNorm_map_ofReal_eq B]
              exact mul_le_mul hB_U hf1_le (Matrix.frobeniusSqC_nonneg _) hU_nn
      calc (n : ℝ)⁻¹ * ‖(D0ᴴ * (D0 * Bℂ)).trace‖
          ≤ (n : ℝ)⁻¹ * (U * F1_bd) := mul_le_mul_of_nonneg_left htr_le (by positivity)
        _ = U * F1_bd / (n : ℝ) := by ring
    rw [coordExpect_def, ← integral_add_compl hSbad_meas hg2u_int, add_comm]
    refine add_le_add ?_ ?_
    · set c_t2 : ℝ := (n : ℝ)⁻¹ * (2 / gap_β) ^ 2 * (U * M_R0)
      have hpt (u : Fin p → ℝ) (hu : u ∈ Sbadᶜ) :
          g2 (Function.update y j u) ≤ c_t2 * (qH u).re := by
        have hq1_le : ‖q1u u - t1‖ ≤ gap_β / 2 := not_lt.mp hu
        have h1q_ge : gap_β / 2 ≤ ‖1 + q1u u‖ := by
          have htri := norm_sub_norm_le (1 + t1) (-(q1u u - t1))
          have heq : 1 + t1 - -(q1u u - t1) = 1 + q1u u := by ring
          have hy2' : gap_β ≤ ‖1 + t1‖ := hy2
          rw [heq, norm_neg] at htri; linarith [hy2', hq1_le, htri]
        have hβ_bd : ‖looBeta (Yof (Function.update y j u)) j z‖ ≤ 2 / gap_β := by
          rw [looBeta_def, norm_inv]
          calc ‖1 + q1u u‖⁻¹ ≤ (gap_β / 2)⁻¹ := inv_anti₀ (by positivity) h1q_ge
            _ = 2 / gap_β := by rw [inv_div]
        have htr := trace_gramRes_sub_loo_mul (Yof (Function.update y j u)) j hz.ne' (Bℂ * R₀)
        rw [hzero_upd] at htr
        have hid : looBeta (Yof (Function.update y j u)) j z *
            (tDRj (Function.update y j u) - tDR (Function.update y j u)) =
            ((n : ℂ)⁻¹) * (looBeta (Yof (Function.update y j u)) j z) ^ 2 *
              (star (colVecC (Yof (Function.update y j u)) j) ⬝ᵥ
                ((D0 * (Bℂ * R₀) * D0) *ᵥ colVecC (Yof (Function.update y j u)) j)) := by
          dsimp only [tDRj, tDR]
          rw [hzero_upd, ← mul_sub, ← Matrix.trace_sub, ← Matrix.sub_mul]
          have hneg : ((D0 - gramRes (Yof (Function.update y j u)) z) * (Bℂ * R₀)).trace =
              -((gramRes (Yof (Function.update y j u)) z - D0) * (Bℂ * R₀)).trace := by
            rw [← Matrix.trace_neg, ← Matrix.neg_mul, neg_sub]
          rw [hneg, htr]; ring
        have hv : star (colVecC (Yof (Function.update y j u)) j) =
            colVecC (Yof (Function.update y j u)) j := by
          ext i; simp [colVecC_def]
        have hsand := (norm_quadForm_gramRes_mul_le (zeroCol (Yof y) j) z (Bℂ * R₀) hv).1
        dsimp only [g2]
        rw [hid, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
        calc (n : ℝ)⁻¹ * ‖looBeta (Yof (Function.update y j u)) j z‖ ^ 2 *
                ‖star (colVecC (Yof (Function.update y j u)) j) ⬝ᵥ
                  ((D0 * (Bℂ * R₀) * D0) *ᵥ colVecC (Yof (Function.update y j u)) j)‖
            ≤ (n : ℝ)⁻¹ * (2 / gap_β) ^ 2 * (‖Bℂ * R₀‖ * (qH u).re) :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) hβ_bd 2) (by positivity))
                hsand (norm_nonneg _) (by positivity)
          _ ≤ (n : ℝ)⁻¹ * (2 / gap_β) ^ 2 * ((U * M_R0) * (qH u).re) := by
              gcongr; exact hqH_re_nn u
          _ = c_t2 * (qH u).re := by dsimp only [c_t2]; ring
      have hdom_int : Integrable (fun u ↦ c_t2 * (qH u).re) (μ j) := hqH_int.re.const_mul c_t2
      calc ∫ u in Sbadᶜ, g2 (Function.update y j u) ∂(μ j)
          ≤ ∫ u in Sbadᶜ, c_t2 * (qH u).re ∂(μ j) :=
            setIntegral_mono_on hg2u_int.integrableOn hdom_int.integrableOn hSbad_meas.compl hpt
        _ ≤ ∫ u, c_t2 * (qH u).re ∂(μ j) :=
            setIntegral_le_integral hdom_int (ae_of_all _ fun u ↦ mul_nonneg (by positivity)
              (hqH_re_nn u))
        _ = c_t2 * ∫ u, (qH u).re ∂(μ j) := integral_const_mul _ _
        _ ≤ c_t2 * (U * F1_bd / (n : ℝ)) := mul_le_mul_of_nonneg_left hqH_re_int (by positivity)
        _ = (2 / gap_β) ^ 2 * M_R0 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2) := by dsimp only [c_t2]; ring
    · calc ∫ u in Sbad, g2 (Function.update y j u) ∂(μ j)
          ≤ ∫ _u in Sbad, D2_univ ∂(μ j) :=
            setIntegral_mono_on hg2u_int.integrableOn (integrableOn_const (measure_ne_top _ _))
              hSbad_meas fun u _ ↦ hg2_bdd _
        _ = D2_univ * (μ j).real Sbad := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ D2_univ * p_bad_u := mul_le_mul_of_nonneg_left hSbad_prob hD2_nn
  have hce_bd (y : Fin n → Fin p → ℝ) : coordExpect μ j g2 y ≤ D2_univ := by
    rw [coordExpect_def]
    have hint : Integrable (fun u ↦ g2 (Function.update y j u)) (μ j) :=
      Integrable.of_bound (hg2_meas.comp (measurable_update_col y j)).aestronglyMeasurable D2_univ
        (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hg2_bdd _)
    exact (integral_mono hint (integrable_const D2_univ) fun u ↦ hg2_bdd _).trans_eq (by simp)
  have hce_int : Integrable (coordExpect μ j g2) (Measure.pi μ) :=
    Integrable.of_bound (measurable_coordExpect μ j hg2_meas).aestronglyMeasurable D2_univ
      (ae_of_all _ fun y ↦ by
        have hnn : 0 ≤ coordExpect μ j g2 y := integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_of_nonneg hnn]; exact hce_bd y)
  have hbad_y_prob : (Measure.pi μ).real goodᶜ ≤ p_bad_y :=
    stage2_bad_col_prob_le hB hZ hz hB_U ha₁ hp₁_nn hgap hStage1 hmean_tD hstep_tD j
  rw [← integral_add_compl hgood_meas hce_int]
  set G2 := (2 / gap_β) ^ 2 * M_R0 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2) + D2_univ * p_bad_u
  have hG2_nn : 0 ≤ G2 := by
    have hq6 := (quadMomentConst_pos 6).le
    dsimp only [G2, p_bad_u, stage2BadU, stage2F1]; positivity
  have hpi_le_one : (Measure.pi μ).real good ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  calc (∫ y in good, coordExpect μ j g2 y ∂Measure.pi μ) +
        (∫ y in goodᶜ, coordExpect μ j g2 y ∂Measure.pi μ)
      ≤ (∫ _y in good, G2 ∂Measure.pi μ) + (∫ _y in goodᶜ, D2_univ ∂Measure.pi μ) :=
        add_le_add
          (setIntegral_mono_on hce_int.integrableOn (integrableOn_const (measure_ne_top _ _))
            hgood_meas hce_on_good)
          (setIntegral_mono_on hce_int.integrableOn (integrableOn_const (measure_ne_top _ _))
            hgood_meas.compl fun y _ ↦ hce_bd y)
    _ = G2 * (Measure.pi μ).real good + D2_univ * (Measure.pi μ).real goodᶜ := by
        rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_comm _ G2,
          mul_comm _ D2_univ]
    _ ≤ G2 * 1 + D2_univ * p_bad_y :=
        add_le_add (mul_le_mul_of_nonneg_left hpi_le_one hG2_nn)
          (mul_le_mul_of_nonneg_left hbad_y_prob hD2_nn)
    _ = (2 / gap_β) ^ 2 * M_R0 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2) + D2_univ * (p_bad_u + p_bad_y) := by
        dsimp only [G2]; ring

/-- **Non-asymptotic Stage-2 Silverstein residual bound**: combines the Stage-2 Term-1
(centered leave-one-out quadratic form), Term-2 (rank-one trace difference), and Term-3
(Cauchy–Schwarz against the Stage-2 variance `V_m`) estimates to bound
`‖1 + z m̄ - (p/n) m̄ ∫ t/(1 + t m̄) dH_B‖`. -/
theorem stage2_silverstein_residual_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) {U a₁ δ_gap N₁ p₁ gap_β M_R0 V_m : ℝ}
    (hB_U : ‖B‖ ≤ U) (ha₁ : 0 < a₁) (hδ : 0 < δ_gap) (hre : a₁ + δ_gap ≤ z.re)
    (hN₁ : 0 ≤ N₁) (hp₁_nn : 0 ≤ p₁) (hgap : 0 < gap_β) (hM_R0 : 0 ≤ M_R0) (hV_m : 0 ≤ V_m)
    (hStage1 : P {ω | N₁ < (eigCountGt
        (Matrix.isHermitian_anisotropicSampleCovariance B (Z ω)) a₁ : ℝ)} ≤
      ENNReal.ofReal p₁)
    (hmean_tD : 2 * gap_β ≤
      ‖1 + ((n : ℂ)⁻¹) *
        ∫ ω, (gramRes (scaledSqrtMul B (Z ω)) z * B.map Complex.ofReal).trace ∂P‖)
    (hstep_tD : U / ((n : ℝ) * z.im) ≤ gap_β / 2)
    (hR0_norm : ‖silversteinApproxInv B z (∫ ω, resolventTransform
      ((Matrix.companionSampleCovariance B (Z ω)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hB (Z ω)) : Measure ℝ) z ∂P)‖ ≤ M_R0)
    (hm_L2 : ∫ ω, ‖resolventTransform
      ((Matrix.companionSampleCovariance B (Z ω)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hB (Z ω)) : Measure ℝ) z -
      ∫ ω', resolventTransform
        ((Matrix.companionSampleCovariance B (Z ω')).spectralMeasure
          (Matrix.isHermitian_companionSampleCovariance hB (Z ω')) : Measure ℝ) z ∂P‖ ^ 2 ∂P ≤
      V_m) :
    let m : Ω → ℂ := fun ω ↦ resolventTransform
      ((Matrix.companionSampleCovariance B (Z ω)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hB (Z ω)) : Measure ℝ) z
    let mbar : ℂ := ∫ ω, m ω ∂P
    let F1_bd : ℝ := (p : ℝ) / δ_gap ^ 2 + N₁ / z.im ^ 2
    let q1_mom6 : ℝ :=
      let q := 2 ^ (6 + 1)
      (2 : ℝ) ^ (2 ^ 6) * quadMomentConst 6 * M4 ^ (2 ^ 6) *
        ((U ^ 2 * F1_bd / (n : ℝ) ^ 2) ^ (2 ^ 6) +
          B_ent ^ (2 * q - 4) * (U / ((n : ℝ) * z.im)) ^ (q - 2) *
            (U ^ 2 * F1_bd / (n : ℝ) ^ 2))
    let p_bad_u : ℝ := q1_mom6 / (gap_β / 2) ^ 128
    let p_bad_y : ℝ :=
      p₁ + 4 * Real.exp (-(n : ℝ) * z.im ^ 2 * (gap_β / 2) ^ 2 / (4 * (U + 1) ^ 2))
    let C_qR : ℝ := ((p : ℝ) * B_ent ^ 2 + (p : ℝ)) * (U * M_R0 / ((n : ℝ) * z.im))
    let D1_univ : ℝ := (‖z‖ / z.im + gap_β⁻¹) * C_qR
    let D2_univ : ℝ := (‖z‖ / z.im) * (U * M_R0 / ((n : ℝ) * z.im))
    ‖1 + z * mbar - (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) * mbar *
        ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * mbar)
          ∂(B.spectralMeasure hB.isHermitian : Measure ℝ)‖ ≤
      ‖z‖ *
        (((1 + M_R0 ^ 2) / gap_β ^ 2) *
            (4 * quadMomentConst 0 * M4 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2)) +
          D1_univ * (p_bad_u + p_bad_y) +
          ((2 / gap_β) ^ 2 * M_R0 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2) +
            D2_univ * (p_bad_u + p_bad_y)) +
          ‖z‖ * Real.sqrt V_m *
            Real.sqrt (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2 / ((n : ℝ) * z.im ^ 2))) := by
  intro m mbar F1_bd q1_mom6 p_bad_u p_bad_y C_qR D1_univ D2_univ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  have hU_nn : 0 ≤ U := (norm_nonneg B).trans hB_U
  have ⟨hzm_nn, _, _⟩ := mean_companionStieltjes_props hB hZ.aemeasurable_entry hz
  have ⟨hinv, _⟩ := isUnit_and_l2_opNorm_silversteinApproxInv_of_im_nonneg hB hz hzm_nn
  set R₀ := silversteinApproxInv B z mbar
  set Bℂ : Matrix (Fin p) (Fin p) ℂ := B.map Complex.ofReal
  have hm_int := integrable_resolventTransform_companionSampleCovariance hB hZ.aemeasurable_entry
    hz.ne'
  have hid (ω : Ω) :
      1 + z * m ω - (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) * mbar *
          ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * mbar)
            ∂(B.spectralMeasure hB.isHermitian : Measure ℝ) =
        -z * (((n : ℂ)⁻¹) * ((R₀ - gramRes (scaledSqrtMul B (Z ω)) z) * 1).trace) := by
    have h1 := (silverstein_master_identity hB (scaledSqrtMul B (Z ω)) hz.ne' hinv).1
    have hmeq := resolventTransform_companionSampleCovariance_eq_trace_compRes hB (Z ω) hz.ne'
    dsimp only [m]; rw [hmeq, Matrix.mul_one]; convert h1 using 1; ring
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
    rw [← hL]; simp_rw [hid]; rw [integral_const_mul, integral_const_mul]
  rw [hmean_eq, norm_mul, norm_neg]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
  -- Pointwise decomposition of `n⁻¹ * ((R₀ - D) * 1).trace` into T1 + T2 + T3
  let cols : Ω → Fin n → Fin p → ℝ := fun ω l i ↦ Z ω i l
  have hcols_meas : AEMeasurable cols P :=
    aemeasurable_pi_iff.2 (aemeasurable_cols_of_entries hZ.aemeasurable_entry)
  let Yof : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin n) ℝ :=
    fun Y ↦ scaledSqrtMul B (matrixOfCols Y)
  let tDR : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦ ((n : ℂ)⁻¹) * (gramRes (Yof Y) z * (Bℂ * R₀)).trace
  let tDRj : Fin n → (Fin n → Fin p → ℝ) → ℂ :=
    fun j Y ↦ ((n : ℂ)⁻¹) * (gramRes (zeroCol (Yof Y) j) z * (Bℂ * R₀)).trace
  let qRj : Fin n → (Fin n → Fin p → ℝ) → ℂ := fun j Y ↦
    star (colVecC (Yof Y) j) ⬝ᵥ ((R₀ * gramRes (zeroCol (Yof Y) j) z) *ᵥ colVecC (Yof Y) j)
  have hterm_decomp (ω : Ω) :
      ((n : ℂ)⁻¹) * ((R₀ - gramRes (scaledSqrtMul B (Z ω)) z) * 1).trace =
        ((n : ℂ)⁻¹) * ∑ j : Fin n, looBeta (Yof (cols ω)) j z *
            (qRj j (cols ω) - tDRj j (cols ω)) +
        ((n : ℂ)⁻¹) * ∑ j : Fin n, looBeta (Yof (cols ω)) j z *
            (tDRj j (cols ω) - tDR (cols ω)) +
        (-z * (m ω - mbar)) * tDR (cols ω) := by
    have hYeq : Yof (cols ω) = scaledSqrtMul B (Z ω) := by simp [Yof, cols]
    rw [← hYeq, silverstein_weighted_trace_identity (Yof (cols ω)) hz.ne' hinv 1]
    have hsum_beta : ((n : ℂ)⁻¹) * ∑ j : Fin n, looBeta (Yof (cols ω)) j z = -z * m ω := by
      have htr := trace_compRes_eq_neg_inv_sum_looBeta (Yof (cols ω)) hz.ne'
      have hmn : ((n : ℂ)⁻¹) * (compRes (Yof (cols ω)) z).trace = m ω := by
        dsimp only [Yof, cols, m]
        rw [matrixOfCols_cols,
          resolventTransform_companionSampleCovariance_eq_trace_compRes hB (Z ω) hz.ne']
      rw [← hmn, htr]
      have hz0 : z ≠ 0 := fun h ↦ hz.ne' (by simp [h])
      field_simp [hn_ne, hz0]
    have htD_eq : (gramRes (Yof (cols ω)) z * Bℂ * R₀ * 1).trace = (n : ℂ) * tDR (cols ω) := by
      dsimp only [tDR]; simp only [Matrix.mul_one, Matrix.mul_assoc]; field_simp [hn_ne]
    rw [htD_eq]
    have h1 :
        ((n : ℂ)⁻¹) * ∑ j : Fin n, looBeta (Yof (cols ω)) j z *
            (qRj j (cols ω) - tDRj j (cols ω)) +
        ((n : ℂ)⁻¹) * ∑ j : Fin n, looBeta (Yof (cols ω)) j z *
            (tDRj j (cols ω) - tDR (cols ω)) =
        ((n : ℂ)⁻¹) * ∑ j : Fin n, looBeta (Yof (cols ω)) j z * qRj j (cols ω) -
        (((n : ℂ)⁻¹) * ∑ j : Fin n, looBeta (Yof (cols ω)) j z) * tDR (cols ω) := by
      rw [← mul_add, ← Finset.sum_add_distrib, mul_assoc ((n : ℂ)⁻¹), Finset.sum_mul, ← mul_sub,
        ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [Matrix.mul_one] at h1 ⊢
    rw [h1, hsum_beta]; field_simp [hn_ne]; ring
  have hBR_norm : ‖Bℂ * R₀‖ ≤ U * M_R0 := (Matrix.l2_opNorm_mul Bℂ R₀).trans (by
    rw [l2_opNorm_map_ofReal_eq B]; exact mul_le_mul hB_U hR0_norm (norm_nonneg _) hU_nn)
  have htDR_meas : AEMeasurable (fun ω ↦ tDR (cols ω)) P :=
    (measurable_const.mul (measurable_trace_gramRes_mul B (Bℂ * R₀) z)).comp_aemeasurable
      hcols_meas
  have htDR_bdd (ω : Ω) : ‖tDR (cols ω)‖ ≤ (p : ℝ) * (U * M_R0 / ((n : ℝ) * z.im)) := by
    dsimp only [tDR]; rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (n : ℝ)⁻¹ * ‖(gramRes (Yof (cols ω)) z * (Bℂ * R₀)).trace‖
        ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (‖Bℂ * R₀‖ / z.im)) :=
          mul_le_mul_of_nonneg_left (norm_trace_gramRes_mul_le _ hz _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (U * M_R0 / z.im)) := by gcongr
      _ = (p : ℝ) * (U * M_R0 / ((n : ℝ) * z.im)) := by ring
  have htDR_int : Integrable (fun ω ↦ tDR (cols ω)) P :=
    Integrable.of_bound htDR_meas.aestronglyMeasurable _ (ae_of_all _ htDR_bdd)
  have hint_t1 (j : Fin n) :
      Integrable (fun ω ↦ looBeta (Yof (cols ω)) j z * (qRj j (cols ω) - tDRj j (cols ω))) P := by
    have hq_m : Measurable (qRj j) := by
      have hcol := measurable_colVecC_scaled B j
      have hRD := (measurable_const (a := R₀)).mul (measurable_gramRes_zeroCol_matrixOfCols B j z)
      dsimp only [qRj]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def]
      exact Finset.measurable_sum _ fun a _ ↦
        (Complex.continuous_conj.measurable.comp ((measurable_pi_apply a).comp hcol)).mul
          (Finset.measurable_sum _ fun b _ ↦
            ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hRD)).mul
              ((measurable_pi_apply b).comp hcol))
    have ht_m : Measurable (tDRj j) := by
      have hmat := (measurable_gramRes_zeroCol_matrixOfCols B j z).mul
        (measurable_const (a := Bℂ * R₀))
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hmat))
    have hm := ((measurable_looBeta_scaled B j z).mul (hq_m.sub ht_m)).comp_aemeasurable hcols_meas
    refine Integrable.of_bound hm.aestronglyMeasurable ((‖z‖ / z.im) * C_qR)
      (ae_of_all _ fun ω ↦ ?_)
    rw [norm_mul]
    refine mul_le_mul (norm_looBeta_le _ j hz) ?_ (norm_nonneg _) (by positivity)
    set Y' := cols ω
    have hupd_self : Function.update Y' j (Y' j) = Y' := Function.update_eq_self j Y'
    have hqf := quadForm_colVecC_scaledSqrtMul_eq B Y' j (Y' j)
      (R₀ * gramRes (zeroCol (Yof Y') j) z)
    rw [hupd_self] at hqf
    set Tℂ := (CFC.sqrt B).map Complex.ofReal
    set A_R := ((n : ℂ)⁻¹) • (Tℂ * (R₀ * gramRes (zeroCol (Yof Y') j) z) * Tℂ)
    have hAR_norm : ‖A_R‖ ≤ U * M_R0 / ((n : ℝ) * z.im) := by
      have h1 := (norm_and_frobeniusSqC_scaled_conj_le (n := n) hB hB_U
        (R₀ * gramRes (zeroCol (Yof Y') j) z)).1
      have hD : ‖gramRes (zeroCol (Yof Y') j) z‖ ≤ z.im⁻¹ := by
        simpa [abs_of_pos hz] using l2_opNorm_gramRes_le (zeroCol (Yof Y') j) hz.ne'
      have hRD : ‖R₀ * gramRes (zeroCol (Yof Y') j) z‖ ≤ M_R0 * z.im⁻¹ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hR0_norm hD (norm_nonneg _) hM_R0)
      calc ‖A_R‖ ≤ U * ‖R₀ * gramRes (zeroCol (Yof Y') j) z‖ / (n : ℝ) := h1
        _ ≤ U * (M_R0 * z.im⁻¹) / (n : ℝ) := by gcongr
        _ = U * M_R0 / ((n : ℝ) * z.im) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    have hu_sq : ∑ i : Fin p, ‖(Y' j i : ℂ)‖ ^ 2 ≤ (p : ℝ) * B_ent ^ 2 := by
      calc ∑ i : Fin p, ‖(Y' j i : ℂ)‖ ^ 2
          ≤ ∑ _i : Fin p, B_ent ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            simp only [Y', cols, Complex.norm_real, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hZ_bdd ω i j) 2
        _ = (p : ℝ) * B_ent ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hq_le : ‖qRj j Y'‖ ≤ (p : ℝ) * B_ent ^ 2 * (U * M_R0 / ((n : ℝ) * z.im)) := by
      calc ‖qRj j Y'‖ = ‖star (fun i ↦ (Y' j i : ℂ)) ⬝ᵥ (A_R *ᵥ fun i ↦ (Y' j i : ℂ))‖ := by
            dsimp only [qRj, Yof]; rw [hqf]
        _ ≤ ‖A_R‖ * ∑ i : Fin p, ‖(Y' j i : ℂ)‖ ^ 2 := norm_quadForm_le_l2_opNorm_mul_sum_sq _ _
        _ ≤ (U * M_R0 / ((n : ℝ) * z.im)) * ((p : ℝ) * B_ent ^ 2) :=
            mul_le_mul hAR_norm hu_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = (p : ℝ) * B_ent ^ 2 * (U * M_R0 / ((n : ℝ) * z.im)) := by ring
    have ht_le : ‖tDRj j Y'‖ ≤ (p : ℝ) * (U * M_R0 / ((n : ℝ) * z.im)) := by
      dsimp only [tDRj]; rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (n : ℝ)⁻¹ * ‖(gramRes (zeroCol (Yof Y') j) z * (Bℂ * R₀)).trace‖
          ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (‖Bℂ * R₀‖ / z.im)) :=
            mul_le_mul_of_nonneg_left (norm_trace_gramRes_mul_le _ hz _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (U * M_R0 / z.im)) := by gcongr
        _ = (p : ℝ) * (U * M_R0 / ((n : ℝ) * z.im)) := by ring
    exact (norm_sub_le _ _).trans ((add_le_add hq_le ht_le).trans_eq (by dsimp only [C_qR]; ring))
  have hint_t2 (j : Fin n) :
      Integrable (fun ω ↦ looBeta (Yof (cols ω)) j z * (tDRj j (cols ω) - tDR (cols ω))) P := by
    have ht1 : Measurable tDR := measurable_const.mul (measurable_trace_gramRes_mul B (Bℂ * R₀) z)
    have ht2 : Measurable (tDRj j) := by
      have hmat := (measurable_gramRes_zeroCol_matrixOfCols B j z).mul
        (measurable_const (a := Bℂ * R₀))
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hmat))
    have hm := ((measurable_looBeta_scaled B j z).mul (ht2.sub ht1)).comp_aemeasurable hcols_meas
    refine Integrable.of_bound hm.aestronglyMeasurable D2_univ (ae_of_all _ fun ω ↦ ?_)
    dsimp only [tDRj, tDR]
    rw [norm_mul, ← mul_sub, ← Matrix.trace_sub, ← Matrix.sub_mul, norm_mul, norm_inv,
      Complex.norm_natCast]
    have hdiff_sub : ((gramRes (zeroCol (Yof (cols ω)) j) z - gramRes (Yof (cols ω)) z) *
        (Bℂ * R₀)).trace =
        -((gramRes (Yof (cols ω)) z - gramRes (zeroCol (Yof (cols ω)) j) z) * (Bℂ * R₀)).trace := by
      rw [← Matrix.trace_neg, ← Matrix.neg_mul, neg_sub]
    have htr : ‖((gramRes (zeroCol (Yof (cols ω)) j) z - gramRes (Yof (cols ω)) z) *
        (Bℂ * R₀)).trace‖ ≤ U * M_R0 / z.im := by
      rw [hdiff_sub, norm_neg]
      exact (norm_trace_gramRes_sub_loo_mul_le (Yof (cols ω)) j hz (Bℂ * R₀)).trans
        (div_le_div_of_nonneg_right hBR_norm hz.le)
    calc ‖looBeta (Yof (cols ω)) j z‖ *
            ((n : ℝ)⁻¹ * ‖((gramRes (zeroCol (Yof (cols ω)) j) z - gramRes (Yof (cols ω)) z) *
              (Bℂ * R₀)).trace‖)
        ≤ (‖z‖ / z.im) * ((n : ℝ)⁻¹ * (U * M_R0 / z.im)) :=
          mul_le_mul (norm_looBeta_le _ j hz) (mul_le_mul_of_nonneg_left htr (by positivity))
            (by positivity) (by positivity)
      _ = D2_univ := by dsimp only [D2_univ]; ring
  have hm_bdd (ω : Ω) : ‖m ω‖ ≤ z.im⁻¹ := by
    simpa [m, abs_of_pos hz] using
      Matrix.norm_resolventTransform_spectralMeasure_real_le
        (Matrix.isHermitian_companionSampleCovariance hB (Z ω)) hz.ne'
  have hint_t3 : Integrable (fun ω ↦ (-z * (m ω - mbar)) * tDR (cols ω)) P :=
    Integrable.of_bound
      ((aemeasurable_const.mul (hm_int.aestronglyMeasurable.aemeasurable.sub
        aemeasurable_const)).mul htDR_meas).aestronglyMeasurable
      ((‖z‖ * (z.im⁻¹ + ‖mbar‖)) * ((p : ℝ) * (U * M_R0 / ((n : ℝ) * z.im))))
      (ae_of_all _ fun ω ↦ by
        rw [norm_mul, norm_mul, norm_neg]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add (hm_bdd ω) le_rfl)) (norm_nonneg z))
          (htDR_bdd ω) (norm_nonneg _) (by positivity))
  have hsplit_int :
      ((n : ℂ)⁻¹) * ∫ ω, ((R₀ - gramRes (scaledSqrtMul B (Z ω)) z) * 1).trace ∂P =
        ((n : ℂ)⁻¹) * ∑ j : Fin n,
          ∫ ω, looBeta (Yof (cols ω)) j z * (qRj j (cols ω) - tDRj j (cols ω)) ∂P +
        ((n : ℂ)⁻¹) * ∑ j : Fin n,
          ∫ ω, looBeta (Yof (cols ω)) j z * (tDRj j (cols ω) - tDR (cols ω)) ∂P +
        ∫ ω, (-z * (m ω - mbar)) * tDR (cols ω) ∂P := by
    rw [← integral_const_mul]
    simp_rw [hterm_decomp]
    have h1_int : Integrable (fun ω ↦ ((n : ℂ)⁻¹) * ∑ j : Fin n,
        looBeta (Yof (cols ω)) j z * (qRj j (cols ω) - tDRj j (cols ω))) P :=
      (integrable_finsetSum _ fun j _ ↦ hint_t1 j).const_mul _
    have h2_int : Integrable (fun ω ↦ ((n : ℂ)⁻¹) * ∑ j : Fin n,
        looBeta (Yof (cols ω)) j z * (tDRj j (cols ω) - tDR (cols ω))) P :=
      (integrable_finsetSum _ fun j _ ↦ hint_t2 j).const_mul _
    have h12_int : Integrable (fun ω ↦
        ((n : ℂ)⁻¹) * ∑ j : Fin n,
          looBeta (Yof (cols ω)) j z * (qRj j (cols ω) - tDRj j (cols ω)) +
        ((n : ℂ)⁻¹) * ∑ j : Fin n,
          looBeta (Yof (cols ω)) j z * (tDRj j (cols ω) - tDR (cols ω))) P := h1_int.add h2_int
    rw [integral_add h12_int hint_t3, integral_add h1_int h2_int,
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ hint_t1 j, integral_finsetSum _ fun j _ ↦ hint_t2 j]
  rw [hsplit_int]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add ?_ ?_) ?_)
  · -- Term 1 average over `j : Fin n`
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    set B1 := ((1 + M_R0 ^ 2) / gap_β ^ 2) *
      (4 * quadMomentConst 0 * M4 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2)) + D1_univ * (p_bad_u + p_bad_y)
    calc (n : ℝ)⁻¹ * ‖∑ j : Fin n,
            ∫ ω, looBeta (Yof (cols ω)) j z * (qRj j (cols ω) - tDRj j (cols ω)) ∂P‖
        ≤ (n : ℝ)⁻¹ * ∑ j : Fin n,
            ‖∫ ω, looBeta (Yof (cols ω)) j z * (qRj j (cols ω) - tDRj j (cols ω)) ∂P‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, B1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
          stage2_bias_term1_le hB hZ hZ_bdd hB1 hM4 hz hB_U ha₁ hδ hre hN₁ hp₁_nn hgap hM_R0
            hStage1 hmean_tD hstep_tD R₀ hR0_norm j) (by positivity)
      _ = B1 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
  · -- Term 2 average over `j : Fin n`
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    set B2 := (2 / gap_β) ^ 2 * M_R0 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2) +
      D2_univ * (p_bad_u + p_bad_y)
    calc (n : ℝ)⁻¹ * ‖∑ j : Fin n,
            ∫ ω, looBeta (Yof (cols ω)) j z * (tDRj j (cols ω) - tDR (cols ω)) ∂P‖
        ≤ (n : ℝ)⁻¹ * ∑ j : Fin n,
            ‖∫ ω, looBeta (Yof (cols ω)) j z * (tDRj j (cols ω) - tDR (cols ω)) ∂P‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, B2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
          stage2_bias_term2_le hB hZ hZ_bdd hB1 hM4 hz hB_U ha₁ hδ hre hN₁ hp₁_nn hgap hM_R0
            hStage1 hmean_tD hstep_tD R₀ hR0_norm j) (by positivity)
      _ = B2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
  · -- Term 3: Cauchy–Schwarz against Stage-2 variance `V_m` and `variance_trace_gramRes_mul_le`
    set tmean := ∫ ω', tDR (cols ω') ∂P
    have hcenter : ∫ ω, (-z * (m ω - mbar)) * tDR (cols ω) ∂P =
        (-z) * ∫ ω, (m ω - mbar) * (tDR (cols ω) - tmean) ∂P := by
      have h1 : ∀ ω, (-z * (m ω - mbar)) * tDR (cols ω) =
          (-z) * ((m ω - mbar) * (tDR (cols ω) - tmean)) + (-z * tmean) * (m ω - mbar) :=
        fun ω ↦ by ring
      simp_rw [h1]
      have ha : Integrable (fun ω ↦ (-z) * ((m ω - mbar) * (tDR (cols ω) - tmean))) P := by
        have hrew : (fun ω ↦ (-z) * ((m ω - mbar) * (tDR (cols ω) - tmean))) =
            fun ω ↦ (-z * (m ω - mbar)) * tDR (cols ω) - (-z * tmean) * (m ω - mbar) := by
          ext ω; ring
        rw [hrew]; exact hint_t3.sub ((hm_int.sub (integrable_const _)).const_mul _)
      have hb : Integrable (fun ω ↦ (-z * tmean) * (m ω - mbar)) P :=
        (hm_int.sub (integrable_const _)).const_mul _
      rw [integral_add ha hb, integral_const_mul, integral_const_mul,
        integral_sub hm_int (integrable_const _), integral_const, probReal_univ, one_smul,
        sub_self, mul_zero, add_zero]
    rw [hcenter, norm_mul, norm_neg]
    have hcs := sq_integral_mul_le_mul_integral_sq
      (f := fun ω ↦ ‖m ω - mbar‖) (g := fun ω ↦ ‖tDR (cols ω) - tmean‖) (P := P)
      (Integrable.of_bound
        ((hm_int.aestronglyMeasurable.aemeasurable.sub
          aemeasurable_const).norm.pow_const 2).aestronglyMeasurable
        ((z.im⁻¹ + ‖mbar‖) ^ 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (add_le_add (hm_bdd ω) le_rfl)) 2))
      (Integrable.of_bound
        ((htDR_meas.sub aemeasurable_const).norm.pow_const 2).aestronglyMeasurable
        (((p : ℝ) * (U * M_R0 / ((n : ℝ) * z.im)) + ‖tmean‖) ^ 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (add_le_add (htDR_bdd ω) le_rfl)) 2))
      (Integrable.of_bound
        (((hm_int.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).norm).mul
          ((htDR_meas.sub aemeasurable_const).norm)).aestronglyMeasurable
        ((z.im⁻¹ + ‖mbar‖) * ((p : ℝ) * (U * M_R0 / ((n : ℝ) * z.im)) + ‖tmean‖))
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hm_bdd ω) le_rfl))
            ((norm_sub_le _ _).trans (add_le_add (htDR_bdd ω) le_rfl))
            (norm_nonneg _) (by positivity)))
    have hvar_tDR : ∫ ω, ‖tDR (cols ω) - tmean‖ ^ 2 ∂P ≤
        16 * burkholderEvenConst 1 * (U * M_R0) ^ 2 / ((n : ℝ) * z.im ^ 2) := by
      have hvar := variance_trace_gramRes_mul_le B (Bℂ * R₀) hZ.aemeasurable_entry hZ.iIndepFun hz
      have hrew : ∀ ω, tDR (cols ω) =
          ((n : ℂ)⁻¹) * (gramRes (scaledSqrtMul B (Z ω)) z * (Bℂ * R₀)).trace := fun ω ↦ by
        simp [tDR, Yof, cols]
      dsimp only [tmean]
      simp_rw [hrew]
      refine hvar.trans ?_
      have hb1 := (burkholderEvenConst_pos 1).le
      gcongr
    have hprod_le : ‖∫ ω, (m ω - mbar) * (tDR (cols ω) - tmean) ∂P‖ ≤
        Real.sqrt V_m *
          Real.sqrt (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2 / ((n : ℝ) * z.im ^ 2)) := by
      have hnorm : ‖∫ ω, (m ω - mbar) * (tDR (cols ω) - tmean) ∂P‖ ≤
          ∫ ω, ‖m ω - mbar‖ * ‖tDR (cols ω) - tmean‖ ∂P := by
        simpa only [norm_mul] using norm_integral_le_integral_norm
          (fun ω ↦ (m ω - mbar) * (tDR (cols ω) - tmean))
      have hsq : (∫ ω, ‖m ω - mbar‖ * ‖tDR (cols ω) - tmean‖ ∂P) ^ 2 ≤
          V_m * (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2 / ((n : ℝ) * z.im ^ 2)) :=
        hcs.trans (mul_le_mul hm_L2 hvar_tDR (integral_nonneg fun _ ↦ sq_nonneg _) hV_m)
      calc ‖∫ ω, (m ω - mbar) * (tDR (cols ω) - tmean) ∂P‖
          ≤ ∫ ω, ‖m ω - mbar‖ * ‖tDR (cols ω) - tmean‖ ∂P := hnorm
        _ ≤ Real.sqrt (V_m * (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2 /
              ((n : ℝ) * z.im ^ 2))) := Real.le_sqrt_of_sq_le hsq
        _ = Real.sqrt V_m *
              Real.sqrt (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2 / ((n : ℝ) * z.im ^ 2)) :=
            Real.sqrt_mul hV_m _
    calc ‖z‖ * ‖∫ ω, (m ω - mbar) * (tDR (cols ω) - tmean) ∂P‖
        ≤ ‖z‖ * (Real.sqrt V_m *
            Real.sqrt (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2 / ((n : ℝ) * z.im ^ 2))) :=
          mul_le_mul_of_nonneg_left hprod_le (norm_nonneg z)
      _ = ‖z‖ * Real.sqrt V_m *
            Real.sqrt (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2 / ((n : ℝ) * z.im ^ 2)) := by
          ring

end ProbabilityTheory
