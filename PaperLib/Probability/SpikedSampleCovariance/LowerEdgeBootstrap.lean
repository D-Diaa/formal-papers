module

public import PaperLib.Probability.SpikedSampleCovariance.LowerEdgeKernel

/-!
# Stage-1 Lower-Edge Eigenvalue Count and Stage-2 Good-Event Helpers

This module establishes Stage 1 of the lower-edge resolvent bootstrap for `0 < c < 1` together with
the deterministic and column-level leave-one-out helpers used in Stage 2:

1. **Stage-0 quadratic residual and Stage-1 lower-eigenvalue count**:
   `ProbabilityTheory.isotropic_stage0_quad_residual_le` and
   `ProbabilityTheory.lowerStage1_eigCountLt_highProb_bound`, proving that eventually with
   probability `≥ 1 - ((n k) ^ 50)⁻¹`, `eigCountLt ≤ C_N1 * (n k) ^ (13 / 20)` below
   `(1 - √c)² - 3 * ε / 8`.
2. **Stage-2 lower-edge leave-one-out Frobenius, `1 + tDj` gap, and bad-column probability**:
   `ProbabilityTheory.lowerStage2_frobenius_on_good1` and
   `ProbabilityTheory.lowerStage2_bad_col_prob_le`.

## Main declarations

- `ProbabilityTheory.isotropic_stage0_quad_residual_le`,
  `ProbabilityTheory.lowerStage1_eigCountLt_highProb_bound`,
  `ProbabilityTheory.lowerStage2_frobenius_on_good1`,
  `ProbabilityTheory.lowerStage2_bad_col_prob_le`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix MatrixOrder NNReal
open scoped Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Section 1: Stage-0 Quadratic Residual and Stage-1 Lower-Eigenvalue Count Bound -/

/-- Unit-norm helper `‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ ≤ 1`. -/
theorem l2_opNorm_one_le_lower (p : ℕ) : ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ ≤ 1 := by
  refine Matrix.l2_opNorm_le_of_row_col_sum 1 zero_le_one (fun i ↦ ?_) (fun j ↦ ?_)
  · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp
  · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp

/-- `CFC.sqrt (1 : Matrix (Fin p) (Fin p) ℝ) = 1`. -/
theorem cfc_sqrt_one_eq_lower (p : ℕ) : CFC.sqrt (1 : Matrix (Fin p) (Fin p) ℝ) = 1 := by
  rw [CFC.sqrt_eq_iff (1 : Matrix (Fin p) (Fin p) ℝ) 1 Matrix.PosSemidef.one.nonneg
    Matrix.PosSemidef.one.nonneg, Matrix.mul_one]

/-- Identification `gramRes (scaledSqrtMul 1 M) z = ((sampleCovariance M).map ofReal - z • 1)⁻¹`. -/
theorem gramRes_scaledSqrtMul_one_eq {p n : ℕ} [Nonempty (Fin n)]
    (M : Matrix (Fin p) (Fin n) ℝ) (z : ℂ) :
    gramRes (scaledSqrtMul (1 : Matrix (Fin p) (Fin p) ℝ) M) z =
      ((Matrix.sampleCovariance M).map Complex.ofReal - z • 1)⁻¹ := by
  rw [gramRes_def]; congr 2
  have hprod : scaledSqrtMul (1 : Matrix (Fin p) (Fin p) ℝ) M *
      (scaledSqrtMul (1 : Matrix (Fin p) (Fin p) ℝ) M)ᵀ = Matrix.sampleCovariance M := by
    rw [scaledSqrtMul_mul_transpose_eq 1 M, Matrix.anisotropicSampleCovariance_def,
      cfc_sqrt_one_eq_lower p, Matrix.one_mul, Matrix.mul_one]
  rw [← hprod]
  ext i k; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]

/-- Stage-0 bound on the isotropic Marchenko–Pastur quadratic residual. -/
theorem isotropic_stage0_quad_residual_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)] {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) :
    let s : Ω → ℂ := fun ω ↦
      resolventTransform ((Matrix.sampleCovariance (Z ω)).spectralMeasure
        (Matrix.isHermitian_sampleCovariance (Z ω)) : Measure ℝ) z
    let sbar : ℂ := ∫ ω, s ω ∂P
    let y : ℝ≥0 := ⟨(p : ℝ) / (n : ℝ), by positivity⟩
    let m₀ : ℂ := resolventTransform (TauCeti.Probability.marchenkoPastur y) z
    ‖(sbar - m₀) * ((y : ℂ) * z * (sbar + m₀) + (z + (y : ℂ) - 1))‖ ≤
      ((n : ℝ) / (p : ℝ)) * (‖z‖ / z.im) *
        (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
            (Real.sqrt (n : ℝ) * z.im) +
          (1 + 16 * burkholderEvenConst 1) / ((n : ℝ) * z.im)) := by
  intro s sbar y m₀
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  set B1 : Matrix (Fin p) (Fin p) ℝ := 1
  have hB1_norm : ‖B1‖ ≤ 1 := l2_opNorm_one_le_lower p
  let Yof : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin n) ℝ :=
    fun Y ↦ scaledSqrtMul B1 (matrixOfCols Y)
  let cols : Ω → Fin n → Fin p → ℝ := fun ω j i ↦ Z ω i j
  let tD : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦ ((n : ℂ)⁻¹) * (gramRes (Yof Y) z).trace
  let tDj : Fin n → (Fin n → Fin p → ℝ) → ℂ :=
    fun j Y ↦ ((n : ℂ)⁻¹) * (gramRes (zeroCol (Yof Y) j) z).trace
  let qj : Fin n → (Fin n → Fin p → ℝ) → ℂ := fun j Y ↦ looQuad (Yof Y) j z
  obtain ⟨hs_eq, _, hmaster⟩ := isotropic_stieltjes_quad_master hZ hZ_bdd hz
  rw [hmaster]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  let μ : Fin n → Measure (Fin p → ℝ) := fun l ↦ P.map (fun ω i ↦ Z ω i l)
  have hY_meas : ∀ l, AEMeasurable (fun ω i ↦ Z ω i l) P :=
    aemeasurable_cols_of_entries hZ.aemeasurable_entry
  have hY_indep : iIndepFun (fun l ω i ↦ Z ω i l) P :=
    iIndepFun_cols_of_iIndepFun_entries hZ.aemeasurable_entry hZ.iIndepFun
  have hmap : P.map cols = Measure.pi μ := hY_indep.map_fun_eq_pi_map hY_meas
  have hμ_prob : ∀ l, IsProbabilityMeasure (μ l) := fun l ↦
    ⟨by rw [Measure.map_apply_of_aemeasurable (hY_meas l) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  -- Piece 1: `‖p⁻¹ ∑ j ∫ looBeta * (qj - tDj)‖`
  have hp1_j (j : Fin n) :
      ‖∫ ω, looBeta (Yof (cols ω)) j z * (qj j (cols ω) - tDj j (cols ω)) ∂P‖ ≤
        (‖z‖ / z.im) *
          (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
            (Real.sqrt (n : ℝ) * z.im)) := by
    let g : (Fin n → Fin p → ℝ) → ℝ := fun Y ↦ ‖looBeta (Yof Y) j z * (qj j Y - tDj j Y)‖
    have hcol_m : Measurable (fun Y : Fin n → Fin p → ℝ ↦ colVecC (Yof Y) j) := by
      have hrew : (fun Y : Fin n → Fin p → ℝ ↦ colVecC (Yof Y) j) =
          fun Y ↦ ((Real.sqrt (n : ℝ) : ℂ)⁻¹) •
            ((CFC.sqrt B1).map Complex.ofReal *ᵥ fun i ↦ (Y j i : ℂ)) := by
        ext Y i; exact congrFun (colVecC_scaledSqrtMul_eq B1 (matrixOfCols Y) j) i
      rw [hrew, measurable_pi_iff]; intro i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      exact measurable_const.mul (Finset.measurable_sum _ fun l _ ↦
        measurable_const.mul (Complex.measurable_ofReal.comp
          ((measurable_pi_apply l).comp (measurable_pi_apply j))))
    have hD_m := measurable_gramRes_zeroCol_matrixOfCols B1 j z
    have hq_m : Measurable (qj j) := by
      have hrew : qj j = fun Y ↦ star (colVecC (Yof Y) j) ⬝ᵥ (gramRes (zeroCol (Yof Y) j) z *ᵥ
          colVecC (Yof Y) j) := by ext Y; exact looQuad_def (Yof Y) j z
      rw [hrew]; simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def]
      exact Finset.measurable_sum _ fun a _ ↦
        (Complex.continuous_conj.measurable.comp ((measurable_pi_apply a).comp hcol_m)).mul
          (Finset.measurable_sum _ fun b _ ↦
            ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hD_m)).mul
              ((measurable_pi_apply b).comp hcol_m))
    have ht_m : Measurable (tDj j) :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hD_m))
    have hβ_m : Measurable (fun Y ↦ looBeta (Yof Y) j z) := by
      have hrew : (fun Y ↦ looBeta (Yof Y) j z) = fun Y ↦ (1 + qj j Y)⁻¹ := by
        ext Y; exact looBeta_def (Yof Y) j z
      rw [hrew]; exact (measurable_const.add hq_m).inv
    let g_clamp : (Fin n → Fin p → ℝ) → ℝ := fun Y ↦ g (clampCols B_ent Y)
    have hg_meas : Measurable g_clamp :=
      ((hβ_m.mul (hq_m.sub ht_m)).norm).comp (measurable_clampCols B_ent)
    set C_g : ℝ := (‖z‖ / z.im) * (((p : ℝ) * B_ent ^ 2 + (p : ℝ)) / ((n : ℝ) * z.im))
    have hg_bdd (Y : Fin n → Fin p → ℝ) : |g_clamp Y| ≤ C_g := by
      dsimp only [g_clamp, g]
      rw [abs_of_nonneg (norm_nonneg _), norm_mul]
      set Yc := clampCols B_ent Y
      refine mul_le_mul (norm_looBeta_le _ j hz) ?_ (norm_nonneg _) (by positivity)
      have hupd : Function.update Yc j (Yc j) = Yc := Function.update_eq_self j Yc
      have hqf := quadForm_colVecC_scaledSqrtMul_eq B1 Yc j (Yc j)
        (gramRes (zeroCol (Yof Yc) j) z)
      rw [hupd] at hqf
      set A_D := ((n : ℂ)⁻¹) • ((CFC.sqrt B1).map Complex.ofReal *
        gramRes (zeroCol (Yof Yc) j) z * (CFC.sqrt B1).map Complex.ofReal)
      have hAD : ‖A_D‖ ≤ 1 / ((n : ℝ) * z.im) := by
        have h1 := (norm_and_frobeniusSqC_scaled_conj_le (n := n) Matrix.PosSemidef.one hB1_norm
          (gramRes (zeroCol (Yof Yc) j) z)).1
        have hD : ‖gramRes (zeroCol (Yof Yc) j) z‖ ≤ z.im⁻¹ := by
          simpa [abs_of_pos hz] using l2_opNorm_gramRes_le (zeroCol (Yof Yc) j) hz.ne'
        calc ‖A_D‖ ≤ 1 * ‖gramRes (zeroCol (Yof Yc) j) z‖ / (n : ℝ) := h1
          _ ≤ 1 * z.im⁻¹ / (n : ℝ) := by gcongr
          _ = 1 / ((n : ℝ) * z.im) := by rw [div_eq_mul_inv, one_div, mul_inv]; ring
      have hu_sq : ∑ i : Fin p, ‖(Yc j i : ℂ)‖ ^ 2 ≤ (p : ℝ) * B_ent ^ 2 := by
        have hB0 : 0 ≤ B_ent := by linarith
        calc ∑ i : Fin p, ‖(Yc j i : ℂ)‖ ^ 2
            ≤ ∑ _i : Fin p, B_ent ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              simp only [Yc, clampCols_apply, Complex.norm_real, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampVec_le hB0 (Y j) i) 2
          _ = (p : ℝ) * B_ent ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hq_le : ‖qj j Yc‖ ≤ (p : ℝ) * B_ent ^ 2 / ((n : ℝ) * z.im) := by
        calc ‖qj j Yc‖ = ‖star (fun i ↦ (Yc j i : ℂ)) ⬝ᵥ (A_D *ᵥ fun i ↦ (Yc j i : ℂ))‖ := by
              dsimp only [qj, Yof]; rw [looQuad_def, hqf]
          _ ≤ ‖A_D‖ * ∑ i : Fin p, ‖(Yc j i : ℂ)‖ ^ 2 := norm_quadForm_le_l2_opNorm_mul_sum_sq _ _
          _ ≤ (1 / ((n : ℝ) * z.im)) * ((p : ℝ) * B_ent ^ 2) :=
              mul_le_mul hAD hu_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
          _ = (p : ℝ) * B_ent ^ 2 / ((n : ℝ) * z.im) := by ring
      have ht_le : ‖tDj j Yc‖ ≤ (p : ℝ) / ((n : ℝ) * z.im) := by
        dsimp only [tDj]; rw [norm_mul, norm_inv, Complex.norm_natCast]
        have h1 := norm_trace_gramRes_mul_le (zeroCol (Yof Yc) j) hz
          (1 : Matrix (Fin p) (Fin p) ℂ)
        rw [Matrix.mul_one, norm_one] at h1
        calc (n : ℝ)⁻¹ * ‖(gramRes (zeroCol (Yof Yc) j) z).trace‖
            ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (1 / z.im)) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (p : ℝ) / ((n : ℝ) * z.im) := by ring
      exact (norm_sub_le _ _).trans ((add_le_add hq_le ht_le).trans_eq (by ring))
    have hce_pt (y : Fin n → Fin p → ℝ) :
        coordExpect μ j g_clamp y ≤
          (‖z‖ / z.im) *
            (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
              (Real.sqrt (n : ℝ) * z.im)) := by
      rw [coordExpect_def]
      set Yc := clampCols B_ent y
      set D0 := gramRes (zeroCol (Yof Yc) j) z
      have hfrob : Matrix.frobeniusSqC D0 ≤ (p : ℝ) / z.im ^ 2 := by
        have hD0 : ‖D0‖ ≤ z.im⁻¹ := by
          simpa [abs_of_pos hz] using l2_opNorm_gramRes_le (zeroCol (Yof Yc) j) hz.ne'
        calc Matrix.frobeniusSqC D0 = Matrix.frobeniusSqC (D0 * 1) := by rw [Matrix.mul_one]
          _ ≤ ‖D0‖ ^ 2 * Matrix.frobeniusSqC (1 : Matrix (Fin p) (Fin p) ℂ) :=
              frobeniusSqC_mul_le_left _ _
          _ ≤ (z.im⁻¹) ^ 2 * (p : ℝ) := by
              have h1f : Matrix.frobeniusSqC (1 : Matrix (Fin p) (Fin p) ℂ) = (p : ℝ) := by
                rw [Matrix.frobeniusSqC_def]
                have hrow (i : Fin p) : ∑ k : Fin p,
                    ‖(1 : Matrix (Fin p) (Fin p) ℂ) i k‖ ^ 2 = 1 := by
                  rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm])
                    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
                  simp
                simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
              rw [h1f]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hD0 2)
                (Nat.cast_nonneg p)
          _ = (p : ℝ) / z.im ^ 2 := by rw [inv_pow, div_eq_mul_inv, mul_comm]
      have hcol_bdd := ae_forall_abs_le_map_col hZ hZ_bdd j
      have hcongr : ∫ u, g_clamp (Function.update y j u) ∂(μ j) =
          ∫ u, g (Function.update Yc j u) ∂(μ j) := by
        refine integral_congr_ae (hcol_bdd.mono fun u hu ↦ ?_)
        dsimp only [g_clamp]
        congr 1; funext l
        by_cases hlj : l = j
        · subst hlj; simp [clampCols_apply, clampVec_eq_self hu]
        · simp [Yc, clampCols_apply, Function.update_of_ne hlj]
      rw [hcongr]
      have hzero_upd (u : Fin p → ℝ) :
          zeroCol (Yof (Function.update Yc j u)) j = zeroCol (Yof Yc) j := by
        dsimp only [Yof]
        rw [zeroCol_scaledSqrtMul_eq, zeroCol_scaledSqrtMul_eq, Function.update_idem]
      have ht_upd (u : Fin p → ℝ) : tDj j (Function.update Yc j u) =
          ((n : ℂ)⁻¹) * (D0 * B1.map Complex.ofReal).trace := by
        dsimp only [tDj, D0, B1]
        rw [hzero_upd, Matrix.map_one Complex.ofReal (by simp) (by simp), Matrix.mul_one]
      have hpt_le (u : Fin p → ℝ) : g (Function.update Yc j u) ≤
          (‖z‖ / z.im) * ‖qj j (Function.update Yc j u) -
            ((n : ℂ)⁻¹) * (D0 * B1.map Complex.ofReal).trace‖ := by
        dsimp only [g]
        rw [norm_mul, ht_upd]
        exact mul_le_mul_of_nonneg_right (norm_looBeta_le _ j hz) (norm_nonneg _)
      have hq_int : Integrable (fun u ↦
          ‖qj j (Function.update Yc j u) -
            ((n : ℂ)⁻¹) * (D0 * B1.map Complex.ofReal).trace‖ ^ 2) (μ j) := by
        have hrew : ∀ u, qj j (Function.update Yc j u) =
            star (colVecC (scaledSqrtMul B1 (matrixOfCols (Function.update Yc j u))) j) ⬝ᵥ
              (D0 *ᵥ colVecC (scaledSqrtMul B1 (matrixOfCols (Function.update Yc j u))) j) :=
          fun u ↦ by dsimp only [qj, Yof, D0]; rw [looQuad_def, hzero_upd]
        simpa only [hrew] using
          integrable_norm_quadForm_scaled_sub_trace_pow B1 hZ hZ_bdd Yc j D0 2
      have hq_L1 : Integrable (fun u ↦
          ‖qj j (Function.update Yc j u) -
            ((n : ℂ)⁻¹) * (D0 * B1.map Complex.ofReal).trace‖) (μ j) := by
        have hrew : ∀ u, qj j (Function.update Yc j u) =
            star (colVecC (scaledSqrtMul B1 (matrixOfCols (Function.update Yc j u))) j) ⬝ᵥ
              (D0 *ᵥ colVecC (scaledSqrtMul B1 (matrixOfCols (Function.update Yc j u))) j) :=
          fun u ↦ by dsimp only [qj, Yof, D0]; rw [looQuad_def, hzero_upd]
        simpa only [hrew, pow_one] using
          integrable_norm_quadForm_scaled_sub_trace_pow B1 hZ hZ_bdd Yc j D0 1
      have hg_int : Integrable (fun u ↦ g (Function.update Yc j u)) (μ j) := by
        refine (hq_L1.const_mul (‖z‖ / z.im)).mono'
          (((hβ_m.mul (hq_m.sub ht_m)).norm).comp (measurable_update_col Yc j)).aestronglyMeasurable
          (ae_of_all _ fun u ↦ ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_le u
      have hcs := sq_integral_mul_le_mul_integral_sq hq_int (integrable_const (1 ^ 2 : ℝ))
        (by simpa using hq_L1)
      simp only [one_pow, mul_one, integral_const, probReal_univ, smul_eq_mul] at hcs
      have hmom2 := stage2_looQuad_moment_le Matrix.PosSemidef.one hZ hZ_bdd hB1 hM4 hz hB1_norm
        Yc j hfrob 0
      have hmom2' : ∫ u, ‖qj j (Function.update Yc j u) -
          ((n : ℂ)⁻¹) * (D0 * B1.map Complex.ofReal).trace‖ ^ 2 ∂(μ j) ≤
          4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ)) / ((n : ℝ) * z.im ^ 2) := by
        refine hmom2.trans_eq ?_
        norm_num
        field_simp [hn_pos.ne', hz.ne']; ring
      have hL1_le : ∫ u, ‖qj j (Function.update Yc j u) -
          ((n : ℂ)⁻¹) * (D0 * B1.map Complex.ofReal).trace‖ ∂(μ j) ≤
          Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
            (Real.sqrt (n : ℝ) * z.im) := by
        have hsq_le := hcs.trans hmom2'
        refine (Real.le_sqrt_of_sq_le hsq_le).trans_eq ?_
        rw [Real.sqrt_div (by have := (quadMomentConst_pos 0).le; positivity),
          Real.sqrt_mul hn_pos.le, Real.sqrt_sq hz.le]
      calc ∫ u, g (Function.update Yc j u) ∂(μ j)
          ≤ ∫ u, (‖z‖ / z.im) * ‖qj j (Function.update Yc j u) -
              ((n : ℂ)⁻¹) * (D0 * B1.map Complex.ofReal).trace‖ ∂(μ j) :=
            integral_mono hg_int (hq_L1.const_mul _) hpt_le
        _ = (‖z‖ / z.im) * ∫ u, ‖qj j (Function.update Yc j u) -
              ((n : ℂ)⁻¹) * (D0 * B1.map Complex.ofReal).trace‖ ∂(μ j) :=
            integral_const_mul _ _
        _ ≤ (‖z‖ / z.im) *
              (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
                (Real.sqrt (n : ℝ) * z.im)) :=
            mul_le_mul_of_nonneg_left hL1_le (by positivity)
    have hmap_int : ∫ ω, g_clamp (cols ω) ∂P = ∫ y, g_clamp y ∂Measure.pi μ := by
      rw [← hmap, integral_map (aemeasurable_pi_iff.2 hY_meas) hg_meas.aestronglyMeasurable]
    have heq_ω (ω : Ω) : g_clamp (cols ω) = g (cols ω) := by
      dsimp only [g_clamp]; rw [clampCols_eq_self fun l i ↦ hZ_bdd ω i l]
    have hce_int := integral_coordExpect μ j hg_meas hg_bdd
    calc ‖∫ ω, looBeta (Yof (cols ω)) j z * (qj j (cols ω) - tDj j (cols ω)) ∂P‖
        ≤ ∫ ω, g (cols ω) ∂P := norm_integral_le_integral_norm _
      _ = ∫ ω, g_clamp (cols ω) ∂P := by simp_rw [heq_ω]
      _ = ∫ y, coordExpect μ j g_clamp y ∂Measure.pi μ := by rw [hmap_int, ← hce_int]
      _ ≤ ∫ _y, (‖z‖ / z.im) *
            (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
              (Real.sqrt (n : ℝ) * z.im)) ∂Measure.pi μ := by
          have hce_m := measurable_coordExpect μ j hg_meas
          have hce_i : Integrable (coordExpect μ j g_clamp) (Measure.pi μ) :=
            Integrable.of_bound hce_m.aestronglyMeasurable C_g (ae_of_all _ fun y ↦ by
              rw [coordExpect_def]
              exact (norm_integral_le_integral_norm _).trans
                ((integral_mono (Integrable.of_bound
                  (hg_meas.comp (measurable_update_col y j)).aestronglyMeasurable C_g
                  (ae_of_all _ fun u ↦ hg_bdd _)).norm (integrable_const C_g)
                  fun u ↦ by rw [Real.norm_eq_abs]; exact hg_bdd _).trans_eq (by simp)))
          exact integral_mono hce_i (integrable_const _) hce_pt
      _ = (‖z‖ / z.im) *
            (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
              (Real.sqrt (n : ℝ) * z.im)) := by simp
  -- Piece 2: `‖p⁻¹ ∑ j ∫ looBeta * (tDj - tD)‖`
  have hp2_j (j : Fin n) :
      ‖∫ ω, looBeta (Yof (cols ω)) j z * (tDj j (cols ω) - tD (cols ω)) ∂P‖ ≤
        (‖z‖ / z.im) / ((n : ℝ) * z.im) := by
    have hpt (ω : Ω) :
        ‖looBeta (Yof (cols ω)) j z * (tDj j (cols ω) - tD (cols ω))‖ ≤
          (‖z‖ / z.im) / ((n : ℝ) * z.im) := by
      dsimp only [tDj, tD]
      rw [norm_mul, ← mul_sub, ← Matrix.trace_sub, norm_mul, norm_inv, Complex.norm_natCast]
      have h1 := norm_trace_gramRes_sub_loo_mul_le (Yof (cols ω)) j hz
        (1 : Matrix (Fin p) (Fin p) ℂ)
      rw [Matrix.mul_one, norm_one] at h1
      have hneg : (gramRes (zeroCol (Yof (cols ω)) j) z - gramRes (Yof (cols ω)) z).trace =
          -(gramRes (Yof (cols ω)) z - gramRes (zeroCol (Yof (cols ω)) j) z).trace := by
        rw [← Matrix.trace_neg, neg_sub]
      rw [hneg, norm_neg]
      calc ‖looBeta (Yof (cols ω)) j z‖ *
              ((n : ℝ)⁻¹ *
                ‖(gramRes (Yof (cols ω)) z - gramRes (zeroCol (Yof (cols ω)) j) z).trace‖)
          ≤ (‖z‖ / z.im) * ((n : ℝ)⁻¹ * (1 / z.im)) :=
            mul_le_mul (norm_looBeta_le _ j hz) (mul_le_mul_of_nonneg_left h1 (by positivity))
              (by positivity) (by positivity)
        _ = (‖z‖ / z.im) / ((n : ℝ) * z.im) := by ring
    exact (norm_integral_le_of_norm_le_const (ae_of_all P hpt)).trans_eq (by simp [probReal_univ])
  -- Piece 3: `‖z * ∫ (s - sbar) * (tD - E[tD])‖` via `variance_trace_gramRes_mul_le`
  have hp3 :
      ‖z * ∫ ω, (s ω - sbar) * (tD (cols ω) - ∫ ω', tD (cols ω') ∂P) ∂P‖ ≤
        ((n : ℝ) / (p : ℝ)) * ‖z‖ *
          (16 * burkholderEvenConst 1 / ((n : ℝ) * z.im ^ 2)) := by
    have hs_tD (ω : Ω) : s ω = ((n : ℂ) / (p : ℂ)) * tD (cols ω) := by
      have h1 : s ω = ((p : ℂ)⁻¹) * (gramRes (Yof (cols ω)) z).trace := hs_eq ω
      rw [h1]; dsimp only [tD]; field_simp [hp_ne, hn_ne]
    have htD_m : Measurable tD := by
      have hrew : tD = fun Y ↦ ((n : ℂ)⁻¹) *
          (gramRes (Yof Y) z * (1 : Matrix (Fin p) (Fin p) ℂ)).trace := by ext Y; simp [tD]
      rw [hrew]; exact measurable_const.mul (measurable_trace_gramRes_mul B1 1 z)
    have htD_int : Integrable (fun ω ↦ tD (cols ω)) P :=
      Integrable.of_bound
        (htD_m.comp_aemeasurable (aemeasurable_pi_iff.2 hY_meas)).aestronglyMeasurable
        ((p : ℝ) / ((n : ℝ) * z.im)) (ae_of_all _ fun ω ↦ by
          dsimp only [tD]; rw [norm_mul, norm_inv, Complex.norm_natCast]
          have h1 := norm_trace_gramRes_mul_le (Yof (cols ω)) hz (1 : Matrix (Fin p) (Fin p) ℂ)
          rw [Matrix.mul_one, norm_one] at h1
          calc (n : ℝ)⁻¹ * ‖(gramRes (Yof (cols ω)) z).trace‖
              ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (1 / z.im)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (p : ℝ) / ((n : ℝ) * z.im) := by ring)
    have hsbar_eq : sbar = ((n : ℂ) / (p : ℂ)) * ∫ ω', tD (cols ω') ∂P := by
      dsimp only [sbar]; simp_rw [hs_tD]; exact integral_const_mul _ _
    have hpull : ∫ ω, (s ω - sbar) * (tD (cols ω) - ∫ ω', tD (cols ω') ∂P) ∂P =
        ((n : ℂ) / (p : ℂ)) *
          ∫ ω, (tD (cols ω) - ∫ ω', tD (cols ω') ∂P) *
            (tD (cols ω) - ∫ ω', tD (cols ω') ∂P) ∂P := by
      have hrew : (fun ω ↦ (s ω - sbar) * (tD (cols ω) - ∫ ω', tD (cols ω') ∂P)) =
          fun ω ↦ ((n : ℂ) / (p : ℂ)) *
            ((tD (cols ω) - ∫ ω', tD (cols ω') ∂P) *
              (tD (cols ω) - ∫ ω', tD (cols ω') ∂P)) := by
        ext ω; rw [hs_tD ω, hsbar_eq]; ring
      rw [hrew, integral_const_mul]
    rw [hpull, norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hvar := variance_trace_gramRes_mul_le B1 (1 : Matrix (Fin p) (Fin p) ℂ)
      hZ.aemeasurable_entry hZ.iIndepFun hz
    rw [norm_one, one_pow, mul_one] at hvar
    have htD_rew : ∀ ω, tD (cols ω) =
        ((n : ℂ)⁻¹) * (gramRes (scaledSqrtMul B1 (Z ω)) z * 1).trace := fun ω ↦ by
      simp [tD, Yof, cols]
    have hint_norm_sq :
        ‖∫ ω, (tD (cols ω) - ∫ ω', tD (cols ω') ∂P) *
            (tD (cols ω) - ∫ ω', tD (cols ω') ∂P) ∂P‖ ≤
          16 * burkholderEvenConst 1 / ((n : ℝ) * z.im ^ 2) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have heq_n : (fun ω ↦ ‖(tD (cols ω) - ∫ ω', tD (cols ω') ∂P) *
          (tD (cols ω) - ∫ ω', tD (cols ω') ∂P)‖) =
          fun ω ↦ ‖(n : ℂ)⁻¹ * (gramRes (scaledSqrtMul B1 (Z ω)) z * 1).trace -
            ∫ ω', (n : ℂ)⁻¹ * (gramRes (scaledSqrtMul B1 (Z ω')) z * 1).trace ∂P‖ ^ 2 := by
        ext ω; rw [norm_mul, ← sq]; simp_rw [htD_rew]
      rw [heq_n]; exact hvar
    calc ‖z‖ * ((n : ℝ) / (p : ℝ) * ‖∫ ω, (tD (cols ω) - ∫ ω', tD (cols ω') ∂P) *
            (tD (cols ω) - ∫ ω', tD (cols ω') ∂P) ∂P‖)
        ≤ ‖z‖ * ((n : ℝ) / (p : ℝ) *
            (16 * burkholderEvenConst 1 / ((n : ℝ) * z.im ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_norm_sq (by positivity))
            (norm_nonneg z)
      _ = ((n : ℝ) / (p : ℝ)) * ‖z‖ *
            (16 * burkholderEvenConst 1 / ((n : ℝ) * z.im ^ 2)) := by ring
  -- Sum over `j : Fin n` and combine
  have hsum1 : ‖((p : ℂ)⁻¹) * ∑ j : Fin n,
      ∫ ω, looBeta (Yof (cols ω)) j z * (qj j (cols ω) - tDj j (cols ω)) ∂P‖ ≤
      ((n : ℝ) / (p : ℝ)) * (‖z‖ / z.im) *
        (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
          (Real.sqrt (n : ℝ) * z.im)) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (p : ℝ)⁻¹ * ‖∑ j : Fin n,
            ∫ ω, looBeta (Yof (cols ω)) j z * (qj j (cols ω) - tDj j (cols ω)) ∂P‖
        ≤ (p : ℝ)⁻¹ * ∑ j : Fin n,
            ‖∫ ω, looBeta (Yof (cols ω)) j z * (qj j (cols ω) - tDj j (cols ω)) ∂P‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (p : ℝ)⁻¹ * ∑ _j : Fin n, ((‖z‖ / z.im) *
            (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
              (Real.sqrt (n : ℝ) * z.im))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hp1_j j) (by positivity)
      _ = ((n : ℝ) / (p : ℝ)) * (‖z‖ / z.im) *
            (Real.sqrt (4 * quadMomentConst 0 * M4 * ((p : ℝ) / (n : ℝ))) /
              (Real.sqrt (n : ℝ) * z.im)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hsum2 : ‖((p : ℂ)⁻¹) * ∑ j : Fin n,
      ∫ ω, looBeta (Yof (cols ω)) j z * (tDj j (cols ω) - tD (cols ω)) ∂P‖ ≤
      ((n : ℝ) / (p : ℝ)) * (‖z‖ / z.im) * (1 / ((n : ℝ) * z.im)) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (p : ℝ)⁻¹ * ‖∑ j : Fin n,
            ∫ ω, looBeta (Yof (cols ω)) j z * (tDj j (cols ω) - tD (cols ω)) ∂P‖
        ≤ (p : ℝ)⁻¹ * ∑ j : Fin n,
            ‖∫ ω, looBeta (Yof (cols ω)) j z * (tDj j (cols ω) - tD (cols ω)) ∂P‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (p : ℝ)⁻¹ * ∑ _j : Fin n, ((‖z‖ / z.im) / ((n : ℝ) * z.im)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hp2_j j) (by positivity)
      _ = ((n : ℝ) / (p : ℝ)) * (‖z‖ / z.im) * (1 / ((n : ℝ) * z.im)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hp_pos.ne', hn_pos.ne']
  refine (add_le_add (add_le_add hsum1 hsum2) hp3).trans_eq ?_
  field_simp [hp_pos.ne', hn_pos.ne', hz.ne']; ring

/-- **Stage-1 lower-edge high-probability eigenvalue count bound**: for `0 < c < 1` and
`0 < ε < (1 - √c)²`, there exists `C_N1 > 0` such that eventually for all `k`, the lower-edge
eigenvalue count below `(1 - √c)² - 3ε/8` exceeds `C_N1 * (n k)^(13/20)` with probability at most
`ENNReal.ofReal (((n k)^50)⁻¹)`. -/
theorem lowerStage1_eigCountLt_highProb_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    [∀ k, Nonempty (Fin (n k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hc_lt1 : c < 1) (hM₄ : 0 < M₄)
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < marchenkoPasturLowerEdge c) :
    ∃ C_N1 : ℝ, 0 < C_N1 ∧
      ∀ᶠ k in atTop,
        P {ω | C_N1 * (n k : ℝ) ^ ((13 : ℝ) / 20) <
            (eigCountLt
              (Matrix.isHermitian_sampleCovariance (stdTruncMatrix X P (p k) (n k) ω))
              (marchenkoPasturLowerEdge c - 3 * ε / 8) : ℝ)} ≤
          ENNReal.ofReal (((n k : ℝ) ^ 50)⁻¹) := by
  have hc_pos : 0 < c := hS.aspectRatio_pos
  have hn_top : Tendsto n atTop atTop := hS.tendsto_sampleSize_atTop
  set a_lim : ℝ := marchenkoPasturLowerEdge c
  set a₀ : ℝ := a_lim - ε / 8
  set a₁ : ℝ := a_lim - 3 * ε / 8
  set δ : ℝ := ε / 4
  have hδ_pos : 0 < δ := by positivity
  have ha₁_pos : 0 < a₁ := by dsimp only [a₁]; linarith
  have ha₁_eq : a₁ = a₀ - δ := by dsimp only [a₁, a₀, δ]; ring
  have halim_le1 : a_lim ≤ 1 := by
    dsimp only [a_lim]
    rw [marchenkoPasturLowerEdge_def]
    have h1 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
    have h2 : Real.sqrt c ≤ 1 := Real.sqrt_le_one.mpr hc_lt1.le
    nlinarith
  set M4' : ℝ := 32 * M₄ + 32
  have hM4'_ge1 : 1 ≤ M4' := by dsimp only [M4']; linarith
  set c_lo : ℝ := c / 2
  have hc_lo_pos : 0 < c_lo := half_pos hc_pos
  set c_hi : ℝ := (c + 1) / 2
  have hc_lt_hi : c < c_hi := by dsimp only [c_hi]; linarith
  have hc_hi_lt1 : c_hi < 1 := by dsimp only [c_hi]; linarith
  set Z_max : ℝ := 3
  set C_res_num : ℝ :=
    Real.sqrt (4 * quadMomentConst 0 * M4' * c_hi) + (1 + 16 * burkholderEvenConst 1)
  have hC_res_num_pos : 0 < C_res_num := by
    have := burkholderEvenConst_pos 1; dsimp only [C_res_num]; positivity
  set C_res0 : ℝ := (1 / c_lo) * Z_max * C_res_num
  have hC_res0_pos : 0 < C_res0 := by dsimp only [C_res0, Z_max]; positivity
  set C_bias0 : ℝ := (2 / (ε / 4)) * C_res0
  have hC_bias0_pos : 0 < C_bias0 := by dsimp only [C_bias0]; positivity
  set C_N1 : ℝ :=
    (a₁ + 2) * (20 * c_hi * (8 * (c_lo⁻¹ + C_bias0) + 6 / δ ^ 8))
  have hC_N1_pos : 0 < C_N1 := by
    have : 0 < c_hi := hc_pos.trans hc_lt_hi
    dsimp only [C_N1]; positivity
  refine ⟨C_N1, hC_N1_pos, ?_⟩
  -- Continuity of `(1 - √y)^2` at `c` gives `a₀ ≤ (1 - √(p k / n k))^2` eventually
  let c_seq : ℕ → ℝ := fun k ↦ (p k : ℝ) / (n k : ℝ)
  have hcont_edge : Continuous (fun x : ℝ ↦ (1 - Real.sqrt x) ^ 2) := by fun_prop
  have hev_edge : ∀ᶠ k in atTop, a₀ ≤ (1 - Real.sqrt (c_seq k)) ^ 2 := by
    have hlt : a₀ < (1 - Real.sqrt c) ^ 2 := by
      dsimp only [a₀, a_lim]; rw [marchenkoPasturLowerEdge_def]; linarith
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
  obtain ⟨C_exp, hC_exp_pos, hC_exp⟩ :=
    exists_exp_neg_rpow_le (α := (1 : ℝ) / 5) (β := 52) (c₀ := 1 / 4) (by norm_num) (by norm_num)
  have hev_v0 : ∀ᶠ k in atTop, (n k : ℝ) ^ (-(1 : ℝ) / 20) ≤ 1 / 4 := by
    have h := (tendsto_rpow_neg_zero hn_top (by norm_num : (0 : ℝ) < 1 / 20)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    exact h.mono fun _ hk ↦ by rw [show -(1 : ℝ) / 20 = -((1 : ℝ) / 20) by ring]; exact hk.le
  have hev_stab : ∀ᶠ k in atTop,
      c_hi * Z_max * (64 * C_res0 / (ε / 4) ^ 2) * (n k : ℝ) ^ (-(1 : ℝ) / 4) ≤ (ε / 4) / 2 := by
    set C_s : ℝ := c_hi * Z_max * (64 * C_res0 / (ε / 4) ^ 2)
    have hpos : C_s * 0 < (ε / 4) / 2 := by rw [mul_zero]; positivity
    have h := ((tendsto_rpow_neg_zero hn_top (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      C_s).eventually (Iio_mem_nhds hpos)
    exact h.mono fun _ hk ↦ by rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring]; exact hk.le
  have hev_tail : ∀ᶠ k in atTop,
      16 * (a₁ + 2) * C_exp * (n k : ℝ) ^ (-(39 : ℝ) / 20) ≤ 1 := by
    set C_t : ℝ := 16 * (a₁ + 2) * C_exp
    have hpos : C_t * 0 < (1 : ℝ) := by rw [mul_zero]; norm_num
    have h := ((tendsto_rpow_neg_zero hn_top (by norm_num : (0 : ℝ) < 39 / 20)).const_mul
      C_t).eventually (Iio_mem_nhds hpos)
    exact h.mono fun _ hk ↦ by rw [show -(39 : ℝ) / 20 = -((39 : ℝ) / 20) by ring]; exact hk.le
  filter_upwards [hev_edge, hev_clo, hev_chi, hev_var, hev_mean, hev_v0, hev_stab, hev_tail]
    with k hedge_k hclo_k hchi_k hvar_k hmean_k hv0_le hstab_k htail_k
  have hn_posN : 0 < n k := hS.sampleSize_pos k
  have hp_posN : 0 < p k := hS.featureDim_pos k
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hn_posN
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr hp_posN
  have hn_ge1 : (1 : ℝ) ≤ n k := by exact_mod_cast hn_posN
  set v₀ : ℝ := (n k : ℝ) ^ (-(1 : ℝ) / 20)
  have hv0_pos : 0 < v₀ := Real.rpow_pos_of_pos hn_pos _
  set t_fluc : ℝ := (n k : ℝ) ^ (-(7 : ℝ) / 20)
  have ht_pos : 0 < t_fluc := Real.rpow_pos_of_pos hn_pos _
  set Zk : Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ := stdTruncMatrix X P (p k) (n k)
  have hZk : IsStandardizedFourthMomentMatrix Zk P M4' :=
    isStandardizedFourthMomentMatrix_stdTruncMatrix hX hn_posN hvar_k hmean_k
  have hL1 : 1 ≤ truncLevel (n k) := truncLevel_ge_one hn_posN
  have hBent_ge1 : 1 ≤ 4 * truncLevel (n k) := by linarith
  have hZk_bdd : ∀ ω i j, |Zk ω i j| ≤ 4 * truncLevel (n k) := fun ω i j ↦ by
    simpa [Zk, stdTruncMatrix_apply] using
      abs_stdTruncEntry_le hn_posN hvar_k (hmean_k.trans hL1) (X ω (i.val, j.val))
  set yk : ℝ≥0 := ⟨c_seq k, by positivity⟩
  have hyk_lt1 : yk < 1 := by exact_mod_cast hchi_k.trans_lt hc_hi_lt1
  -- Grid covering `[0, a₁)`
  set M_k : ℕ := Nat.ceil (a₁ / (2 * v₀)) + 1
  let u_grid : ℕ → ℝ := fun l ↦ a₁ - (2 * (l : ℝ) + 1) * v₀
  let z_grid : ℕ → ℕ → ℂ := fun l j ↦
    (u_grid l : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v₀ : ℝ) : ℂ) * I
  have hcover_k : a₁ ≤ 2 * (M_k : ℝ) * v₀ := by
    have h1 : a₁ / (2 * v₀) ≤ (Nat.ceil (a₁ / (2 * v₀)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (a₁ / (2 * v₀)) : ℝ) ≤ (M_k : ℝ) := by
      dsimp only [M_k]; push_cast; linarith
    have h3 := (div_le_iff₀ (by positivity)).mp (h1.trans h2)
    linarith
  have hMk_mul_v0 : (M_k : ℝ) * v₀ ≤ a₁ + 2 := by
    have ha₁_div_nn : 0 ≤ a₁ / (2 * v₀) := div_nonneg ha₁_pos.le (by positivity)
    have hceil_lt := Nat.ceil_lt_add_one ha₁_div_nn
    have hMk_le : (M_k : ℝ) ≤ a₁ / (2 * v₀) + 2 := by dsimp only [M_k]; push_cast; linarith
    calc (M_k : ℝ) * v₀ ≤ (a₁ / (2 * v₀) + 2) * v₀ := mul_le_mul_of_nonneg_right hMk_le hv0_pos.le
      _ = a₁ / 2 + 2 * v₀ := by field_simp [hv0_pos.ne']
      _ ≤ a₁ + 2 := by linarith
  -- Stage-0 bias bound at every grid point `(l, j)`
  have hbias_pt (l : ℕ) (hl : l ∈ Finset.range M_k) (j : ℕ) (hj : j ∈ Finset.range 4) :
      let z := z_grid l j
      let s : Ω → ℂ := fun ω ↦ resolventTransform
        ((Matrix.sampleCovariance (Zk ω)).spectralMeasure
          (Matrix.isHermitian_sampleCovariance (Zk ω)) : Measure ℝ) z
      ‖(∫ ω, s ω ∂P) - resolventTransform (TauCeti.Probability.marchenkoPastur yk) z‖ ≤
        C_bias0 * t_fluc := by
    intro z s
    set vj : ℝ := Real.sqrt ((j : ℝ) + 1) * v₀
    have hj_le3 : (j : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsq_ge1 : 1 ≤ Real.sqrt ((j : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hsq_le2 : Real.sqrt ((j : ℝ) + 1) ≤ 2 := by
      calc Real.sqrt ((j : ℝ) + 1) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hvj_ge : v₀ ≤ vj := by simpa [vj] using mul_le_mul_of_nonneg_right hsq_ge1 hv0_pos.le
    have hvj_le : vj ≤ 2 * v₀ := mul_le_mul_of_nonneg_right hsq_le2 hv0_pos.le
    have hvj_pos : 0 < vj := lt_of_lt_of_le hv0_pos hvj_ge
    have hz_im : z.im = vj := by simp [z, z_grid, vj]
    have hz_pos : 0 < z.im := by rw [hz_im]; exact hvj_pos
    have hz_im_hi : z.im ≤ 4 := by rw [hz_im]; linarith
    have hu_hi : u_grid l ≤ (1 - Real.sqrt yk) ^ 2 - δ := by
      have hv_nn : (0 : ℝ) ≤ (2 * (l : ℝ) + 1) * v₀ := by positivity
      change u_grid l ≤ (1 - Real.sqrt (c_seq k)) ^ 2 - δ
      dsimp only [u_grid]; linarith [ha₁_eq, hedge_k]
    have hu_lo : -1 ≤ u_grid l := by
      have hl_le : (l : ℝ) ≤ (Nat.ceil (a₁ / (2 * v₀)) : ℝ) := by
        have : l < Nat.ceil (a₁ / (2 * v₀)) + 1 := Finset.mem_range.mp hl
        exact_mod_cast Nat.lt_succ_iff.mp this
      have hceil_lt :=
        Nat.ceil_lt_add_one (div_nonneg ha₁_pos.le (by positivity : (0 : ℝ) ≤ 2 * v₀))
      have h2lv : 2 * (l : ℝ) * v₀ ≤ a₁ + 2 * v₀ := by
        calc 2 * (l : ℝ) * v₀ = (l : ℝ) * (2 * v₀) := by ring
          _ ≤ (a₁ / (2 * v₀) + 1) * (2 * v₀) :=
              mul_le_mul_of_nonneg_right (hl_le.trans hceil_lt.le) (by positivity)
          _ = a₁ + 2 * v₀ := by field_simp [hv0_pos.ne']
      dsimp only [u_grid]; linarith
    have hz_re : z.re = u_grid l := by simp [z, z_grid]
    have hz_norm : ‖z‖ ≤ Z_max := by
      have hu_abs : |u_grid l| ≤ 1 := abs_le.mpr ⟨hu_lo, by
        have hv_nn : (0 : ℝ) ≤ (2 * (l : ℝ) + 1) * v₀ := by positivity
        dsimp only [u_grid, a₁]; linarith [halim_le1]⟩
      calc ‖z‖ ≤ ‖(u_grid l : ℂ)‖ + ‖(vj : ℂ) * I‖ := norm_add_le _ _
        _ = |u_grid l| + vj := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Complex.norm_I,
              mul_one, Real.norm_of_nonneg hvj_pos.le]
        _ ≤ 1 + 1 := add_le_add hu_abs (by linarith)
        _ ≤ Z_max := by dsimp only [Z_max]; norm_num
    obtain ⟨_, hzs_im, _⟩ := isotropic_stieltjes_quad_master hZk hZk_bdd hz_pos
    have hres_le := isotropic_stage0_quad_residual_le hZk hZk_bdd hBent_ge1 hM4'_ge1 hz_pos
    set res : ℂ := ((∫ ω, s ω ∂P) - resolventTransform (TauCeti.Probability.marchenkoPastur yk) z) *
      ((yk : ℂ) * z * ((∫ ω, s ω ∂P) +
          resolventTransform (TauCeti.Probability.marchenkoPastur yk) z) +
        (z + (yk : ℂ) - 1))
    have hres_rate : ‖res‖ ≤ C_res0 * (n k : ℝ) ^ (-(2 : ℝ) / 5) := by
      have hnp : (n k : ℝ) / (p k : ℝ) ≤ 1 / c_lo := by
        have h1 : (n k : ℝ) / (p k : ℝ) = (c_seq k)⁻¹ := by dsimp only [c_seq]; rw [inv_div]
        rw [h1, one_div]; exact inv_anti₀ hc_lo_pos hclo_k
      have hsq_n : Real.sqrt (n k : ℝ) ≤ (n k : ℝ) := by
        calc Real.sqrt (n k : ℝ) ≤ Real.sqrt ((n k : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_right hn_pos.le hn_ge1)
          _ = (n k : ℝ) := Real.sqrt_sq hn_pos.le
      have hsum_le :
          Real.sqrt (4 * quadMomentConst 0 * M4' * c_seq k) / (Real.sqrt (n k : ℝ) * z.im) +
              (1 + 16 * burkholderEvenConst 1) / ((n k : ℝ) * z.im) ≤
            C_res_num / (Real.sqrt (n k : ℝ) * v₀) := by
        have ht1 :
            Real.sqrt (4 * quadMomentConst 0 * M4' * c_seq k) / (Real.sqrt (n k : ℝ) * z.im) ≤
              Real.sqrt (4 * quadMomentConst 0 * M4' * c_hi) / (Real.sqrt (n k : ℝ) * v₀) := by
          refine div_le_div₀ (by positivity) (Real.sqrt_le_sqrt ?_) (by positivity) ?_
          · have := (quadMomentConst_pos 0).le; gcongr
          · rw [hz_im]; gcongr
        have ht2 : (1 + 16 * burkholderEvenConst 1) / ((n k : ℝ) * z.im) ≤
            (1 + 16 * burkholderEvenConst 1) / (Real.sqrt (n k : ℝ) * v₀) := by
          have := (burkholderEvenConst_pos 1).le
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          rw [hz_im]; exact mul_le_mul hsq_n hvj_ge hv0_pos.le hn_pos.le
        exact (add_le_add ht1 ht2).trans_eq (by dsimp only [C_res_num]; ring)
      have hzv : ‖z‖ / z.im ≤ Z_max / v₀ := by
        rw [hz_im]; exact div_le_div₀ (by dsimp only [Z_max]; norm_num) hz_norm hv0_pos hvj_ge
      have hpow : (Real.sqrt (n k : ℝ) * v₀ ^ 2)⁻¹ = (n k : ℝ) ^ (-(2 : ℝ) / 5) := by
        rw [Real.sqrt_eq_rpow]; dsimp only [v₀]
        rw [← Real.rpow_natCast ((n k : ℝ) ^ (-(1 : ℝ) / 20)) 2, ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
        congr 1; norm_num
      calc ‖res‖
          ≤ (1 / c_lo) * (Z_max / v₀) * (C_res_num / (Real.sqrt (n k : ℝ) * v₀)) := by
            refine hres_le.trans (mul_le_mul (mul_le_mul hnp hzv (by positivity) (by positivity))
              hsum_le ?_ (by positivity))
            have := (burkholderEvenConst_pos 1).le; positivity
        _ = C_res0 * (Real.sqrt (n k : ℝ) * v₀ ^ 2)⁻¹ := by
            dsimp only [C_res0]; field_simp [hv0_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
        _ = C_res0 * (n k : ℝ) ^ (-(2 : ℝ) / 5) := by rw [hpow]
    have hsmall : ‖(yk : ℂ) * z‖ * (‖res‖ / ((z.im / 64) * δ ^ 2)) ≤ δ / 2 := by
      have hyz : ‖(yk : ℂ) * z‖ ≤ c_hi * Z_max := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg yk.coe_nonneg]
        exact mul_le_mul hchi_k hz_norm (norm_nonneg z) (by linarith [hc_pos, hc_lt_hi])
      have hdiv : ‖res‖ / ((z.im / 64) * δ ^ 2) ≤
          (64 * C_res0 / δ ^ 2) * (n k : ℝ) ^ (-(1 : ℝ) / 4) := by
        have hz_ge : (v₀ / 64) * δ ^ 2 ≤ (z.im / 64) * δ ^ 2 := by rw [hz_im]; gcongr
        have hres_310 : ‖res‖ ≤ C_res0 * (n k : ℝ) ^ (-(3 : ℝ) / 10) :=
          hres_rate.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) hC_res0_pos.le)
        calc ‖res‖ / ((z.im / 64) * δ ^ 2)
            ≤ (C_res0 * (n k : ℝ) ^ (-(3 : ℝ) / 10)) / ((v₀ / 64) * δ ^ 2) :=
              div_le_div₀ (by positivity) hres_310 (by positivity) hz_ge
          _ = (64 * C_res0 / δ ^ 2) * ((n k : ℝ) ^ (-(3 : ℝ) / 10) * v₀⁻¹) := by
              field_simp [hv0_pos.ne', hδ_pos.ne']
          _ = (64 * C_res0 / δ ^ 2) * (n k : ℝ) ^ (-(1 : ℝ) / 4) := by
              congr 1; dsimp only [v₀]
              rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; norm_num
      calc ‖(yk : ℂ) * z‖ * (‖res‖ / ((z.im / 64) * δ ^ 2))
          ≤ (c_hi * Z_max) * ((64 * C_res0 / δ ^ 2) * (n k : ℝ) ^ (-(1 : ℝ) / 4)) :=
            mul_le_mul hyz hdiv (by positivity) (by linarith [hc_pos, hc_lt_hi, hC_res0_pos])
        _ = c_hi * Z_max * (64 * C_res0 / (ε / 4) ^ 2) * (n k : ℝ) ^ (-(1 : ℝ) / 4) := by
            dsimp only [δ]; ring
        _ ≤ (ε / 4) / 2 := hstab_k
    have hstab := norm_sub_marchenkoPastur_of_quad_residual hyk_lt1 hδ_pos
      (by rwa [hz_re]) (by rwa [hz_re]) hz_pos hz_im_hi hzs_im rfl hsmall
    have hexp_le : (n k : ℝ) ^ (-(2 : ℝ) / 5) ≤ t_fluc :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    calc ‖(∫ ω, s ω ∂P) - resolventTransform (TauCeti.Probability.marchenkoPastur yk) z‖
        ≤ (2 / δ) * (C_res0 * (n k : ℝ) ^ (-(2 : ℝ) / 5)) :=
          hstab.trans (mul_le_mul_of_nonneg_left hres_rate (by positivity))
      _ ≤ (2 / δ) * (C_res0 * t_fluc) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hC_res0_pos.le)
            (by positivity)
      _ = C_bias0 * t_fluc := by dsimp only [C_bias0, δ]; ring
  -- Union bound over the `4 * M_k` grid points using `tD` McDiarmid concentration
  let tD_pt : ℕ → ℕ → Ω → ℂ := fun l j ω ↦
    ((n k : ℂ)⁻¹) * (gramRes (scaledSqrtMul 1 (Zk ω)) (z_grid l j) * 1).trace
  let E_st : ℕ → ℕ → Set Ω := fun l j ↦
    {ω | t_fluc ≤ ‖tD_pt l j ω - ∫ ω', tD_pt l j ω' ∂P‖}
  let E_bad : Set Ω := ⋃ l ∈ Finset.range M_k, ⋃ j ∈ Finset.range 4, E_st l j
  have hsub_bad :
      {ω | C_N1 * (n k : ℝ) ^ ((13 : ℝ) / 20) <
          (eigCountLt (Matrix.isHermitian_sampleCovariance (Zk ω)) a₁ : ℝ)} ⊆ E_bad := by
    intro ω hω
    by_contra hnot
    have hnot_st : ∀ l ∈ Finset.range M_k, ∀ j ∈ Finset.range 4, ω ∉ E_st l j :=
      fun l hl j hj h ↦ hnot (Set.mem_biUnion hl (Set.mem_biUnion hj h))
    have herr_all : ∀ l ∈ Finset.range M_k, ∀ j ∈ Finset.range (3 + 1),
        let u := a₁ - (2 * (l : ℝ) + 1) * v₀
        ‖resolventTransform ((Matrix.sampleCovariance (Zk ω)).spectralMeasure
              (Matrix.isHermitian_sampleCovariance (Zk ω)) : Measure ℝ)
            ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v₀ : ℝ) : ℂ) * I) -
          resolventTransform (TauCeti.Probability.marchenkoPastur yk)
            ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v₀ : ℝ) : ℂ) * I)‖ ≤
          (c_lo⁻¹ + C_bias0) * t_fluc := by
      intro l hl j hj u
      set z := z_grid l j
      have hz_pos : 0 < z.im := by
        simp only [z, z_grid, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
        exact mul_pos (Real.sqrt_pos.mpr (by positivity)) hv0_pos
      have htD_fluc : ‖tD_pt l j ω - ∫ ω', tD_pt l j ω' ∂P‖ < t_fluc :=
        not_le.mp (hnot_st l hl j hj)
      let s_fn : Ω → ℂ := fun ω' ↦ resolventTransform
        ((Matrix.sampleCovariance (Zk ω')).spectralMeasure
          (Matrix.isHermitian_sampleCovariance (Zk ω')) : Measure ℝ) z
      have hs_tD (ω' : Ω) : s_fn ω' = ((n k : ℂ) / (p k : ℂ)) * tD_pt l j ω' := by
        dsimp only [s_fn, tD_pt, z]
        rw [Matrix.resolventTransform_spectralMeasure_real _ hz_pos.ne', Fintype.card_fin,
          Matrix.mul_one, gramRes_scaledSqrtMul_one_eq]
        have hp_ne : (p k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_posN.ne'
        have hn_ne : (n k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_posN.ne'
        field_simp [hp_ne, hn_ne]
        rfl
      have hs_fluc : ‖s_fn ω - ∫ ω', s_fn ω' ∂P‖ ≤ c_lo⁻¹ * t_fluc := by
        have hmean : ∫ ω', s_fn ω' ∂P = ((n k : ℂ) / (p k : ℂ)) * ∫ ω', tD_pt l j ω' ∂P := by
          simp_rw [hs_tD]; exact integral_const_mul _ _
        rw [hs_tD ω, hmean, ← mul_sub, norm_mul, norm_div, Complex.norm_natCast,
          Complex.norm_natCast]
        have hnp : (n k : ℝ) / (p k : ℝ) ≤ c_lo⁻¹ := by
          have h1 : (n k : ℝ) / (p k : ℝ) = (c_seq k)⁻¹ := by dsimp only [c_seq]; rw [inv_div]
          rw [h1]; exact inv_anti₀ hc_lo_pos hclo_k
        exact mul_le_mul hnp htD_fluc.le (norm_nonneg _) (by positivity)
      have hbias_lj := hbias_pt l hl j hj
      dsimp only at hbias_lj
      have htri := norm_sub_le_norm_sub_add_norm_sub (s_fn ω) (∫ ω', s_fn ω' ∂P)
        (resolventTransform (TauCeti.Probability.marchenkoPastur yk) z)
      calc ‖s_fn ω - resolventTransform (TauCeti.Probability.marchenkoPastur yk) z‖
          ≤ c_lo⁻¹ * t_fluc + C_bias0 * t_fluc := htri.trans (add_le_add hs_fluc hbias_lj)
        _ = (c_lo⁻¹ + C_bias0) * t_fluc := (add_mul _ _ _).symm
    have hsupp_ae : ∀ᵐ s ∂TauCeti.Probability.marchenkoPastur yk,
        (1 - Real.sqrt yk) ^ 2 ≤ s := by
      have hsupp := TauCeti.Probability.support_marchenkoPastur_of_le_one hyk_lt1.le
      have hae : ∀ᵐ s ∂TauCeti.Probability.marchenkoPastur yk,
          s ∈ Icc ((1 - Real.sqrt yk) ^ 2) ((1 + Real.sqrt yk) ^ 2) := by
        rw [← hsupp]; exact Measure.support_mem_ae
      exact hae.mono fun s hs ↦ hs.1
    have ha₁_yk : a₁ ≤ (1 - Real.sqrt yk) ^ 2 - δ := by
      change a₁ ≤ (1 - Real.sqrt (c_seq k)) ^ 2 - δ; linarith [ha₁_eq, hedge_k]
    have hcnt := eigCountLt_le_of_grid_stieltjes_err_lower
      (Matrix.posSemidef_sampleCovariance (Zk ω)) 3 M_k hsupp_ae hδ_pos hv0_pos ha₁_pos ha₁_yk
      hcover_k herr_all
    have hv0_pow7 : v₀ ^ 7 = t_fluc := by
      dsimp only [v₀, t_fluc]
      rw [← Real.rpow_natCast ((n k : ℝ) ^ (-(1 : ℝ) / 20)) 7, ← Real.rpow_mul hn_pos.le]
      congr 1; norm_num
    have hn_tfluc : (n k : ℝ) * t_fluc = (n k : ℝ) ^ ((13 : ℝ) / 20) := by
      calc (n k : ℝ) * t_fluc = (n k : ℝ) ^ (1 : ℝ) * (n k : ℝ) ^ (-(7 : ℝ) / 20) := by
            rw [Real.rpow_one]
        _ = (n k : ℝ) ^ ((13 : ℝ) / 20) := by rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    have hp_le_chi : (p k : ℝ) ≤ c_hi * (n k : ℝ) := (div_le_iff₀ hn_pos).mp hchi_k
    have hcnt_le : (eigCountLt (Matrix.isHermitian_sampleCovariance (Zk ω)) a₁ : ℝ) ≤
        C_N1 * (n k : ℝ) ^ ((13 : ℝ) / 20) := by
      refine hcnt.trans ?_
      have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [show 2 * 3 + 1 = 7 by norm_num, show 2 * 3 + 2 = 8 by norm_num, Nat.cast_ofNat, hfac3,
        hv0_pow7]
      have h1 : (M_k : ℝ) * (((3 + 1 : ℝ) * (3 + 2 : ℝ)) * (p k : ℝ) * v₀ *
          ((2 : ℝ) ^ 3 * ((c_lo⁻¹ + C_bias0) * t_fluc) + 6 * t_fluc / δ ^ 8)) ≤
          (a₁ + 2) * (20 * c_hi * (8 * (c_lo⁻¹ + C_bias0) + 6 / δ ^ 8)) *
            ((n k : ℝ) * t_fluc) := by
        have hrew : (M_k : ℝ) * (((3 + 1 : ℝ) * (3 + 2 : ℝ)) * (p k : ℝ) * v₀ *
            ((2 : ℝ) ^ 3 * ((c_lo⁻¹ + C_bias0) * t_fluc) + 6 * t_fluc / δ ^ 8)) =
            ((M_k : ℝ) * v₀) * (p k : ℝ) * (20 * (8 * (c_lo⁻¹ + C_bias0) + 6 / δ ^ 8) * t_fluc) :=
          by ring
        rw [hrew]
        calc ((M_k : ℝ) * v₀) * (p k : ℝ) *
                (20 * (8 * (c_lo⁻¹ + C_bias0) + 6 / δ ^ 8) * t_fluc)
            ≤ (a₁ + 2) * (c_hi * (n k : ℝ)) *
                (20 * (8 * (c_lo⁻¹ + C_bias0) + 6 / δ ^ 8) * t_fluc) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hMk_mul_v0 hp_le_chi hp_pos.le (by positivity)) (by positivity)
          _ = (a₁ + 2) * (20 * c_hi * (8 * (c_lo⁻¹ + C_bias0) + 6 / δ ^ 8)) *
                ((n k : ℝ) * t_fluc) := by ring
      rw [hn_tfluc] at h1
      exact h1
    exact not_lt.mpr hcnt_le hω
  -- McDiarmid probability bound on each `E_st l j`
  have hP_st (l j : ℕ) :
      P (E_st l j) ≤ ENNReal.ofReal (4 * C_exp * (n k : ℝ) ^ (-(52 : ℝ))) := by
    have hvj_ge : v₀ ≤ (z_grid l j).im := by
      simp only [z_grid, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
      have hsq1 : 1 ≤ Real.sqrt ((j : ℝ) + 1) :=
        Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
      simpa using mul_le_mul_of_nonneg_right hsq1 hv0_pos.le
    have hz_pos : 0 < (z_grid l j).im := lt_of_lt_of_le hv0_pos hvj_ge
    have hmc := measureReal_norm_trace_gramRes_mul_sub_mean_ge_le hZk.aemeasurable_entry
      hZk.iIndepFun (B := (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ)) hz_pos
      (1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) zero_lt_one (by rw [norm_one]) ht_pos.le
    have hexp_arg : (1 / 4 : ℝ) * (n k : ℝ) ^ ((1 : ℝ) / 5) ≤
        (n k : ℝ) * (z_grid l j).im ^ 2 * t_fluc ^ 2 / (4 * 1 ^ 2) := by
      have hv_sq : v₀ ^ 2 ≤ (z_grid l j).im ^ 2 := pow_le_pow_left₀ hv0_pos.le hvj_ge 2
      have hprod : (n k : ℝ) * v₀ ^ 2 * t_fluc ^ 2 = (n k : ℝ) ^ ((1 : ℝ) / 5) := by
        dsimp only [v₀, t_fluc]
        rw [← Real.rpow_natCast ((n k : ℝ) ^ (-(1 : ℝ) / 20)) 2,
          ← Real.rpow_natCast ((n k : ℝ) ^ (-(7 : ℝ) / 20)) 2,
          ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le]
        calc (n k : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 20 * (2 : ℕ)) *
              (n k : ℝ) ^ (-(7 : ℝ) / 20 * (2 : ℕ))
            = (n k : ℝ) ^ (1 : ℝ) * (n k : ℝ) ^ (-(1 : ℝ) / 20 * (2 : ℕ)) *
                (n k : ℝ) ^ (-(7 : ℝ) / 20 * (2 : ℕ)) := by rw [Real.rpow_one]
          _ = (n k : ℝ) ^ ((1 : ℝ) / 5) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; norm_num
      rw [one_pow, mul_one, ← hprod, one_div_mul_eq_div]; gcongr
    have hexp_le : Real.exp (-(n k : ℝ) * (z_grid l j).im ^ 2 * t_fluc ^ 2 / (4 * 1 ^ 2)) ≤
        C_exp * (n k : ℝ) ^ (-(52 : ℝ)) := by
      calc Real.exp (-(n k : ℝ) * (z_grid l j).im ^ 2 * t_fluc ^ 2 / (4 * 1 ^ 2))
          = Real.exp (-((n k : ℝ) * (z_grid l j).im ^ 2 * t_fluc ^ 2 / (4 * 1 ^ 2))) := by ring_nf
        _ ≤ Real.exp (-((1 / 4 : ℝ) * (n k : ℝ) ^ ((1 : ℝ) / 5))) :=
            Real.exp_le_exp.mpr (neg_le_neg hexp_arg)
        _ ≤ C_exp * (n k : ℝ) ^ (-(52 : ℝ)) := hC_exp (n k : ℝ) hn_ge1
    have hreal_le : P.real (E_st l j) ≤ 4 * C_exp * (n k : ℝ) ^ (-(52 : ℝ)) := by
      refine hmc.trans ?_
      calc 4 * Real.exp (-(n k : ℝ) * (z_grid l j).im ^ 2 * t_fluc ^ 2 / (4 * 1 ^ 2))
          ≤ 4 * (C_exp * (n k : ℝ) ^ (-(52 : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le (by norm_num)
        _ = 4 * C_exp * (n k : ℝ) ^ (-(52 : ℝ)) := by ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (E_st l j))]
    exact ENNReal.ofReal_le_ofReal (by simpa [Measure.real] using hreal_le)
  -- Union bound over `4 * M_k` points
  set p_one : ℝ := 4 * C_exp * (n k : ℝ) ^ (-(52 : ℝ))
  calc P {ω | C_N1 * (n k : ℝ) ^ ((13 : ℝ) / 20) <
          (eigCountLt (Matrix.isHermitian_sampleCovariance (Zk ω)) a₁ : ℝ)}
      ≤ P E_bad := measure_mono hsub_bad
    _ ≤ ∑ l ∈ Finset.range M_k, P (⋃ j ∈ Finset.range 4, E_st l j) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ l ∈ Finset.range M_k, ∑ j ∈ Finset.range 4, P (E_st l j) :=
        Finset.sum_le_sum fun l _ ↦ measure_biUnion_finset_le _ _
    _ ≤ ∑ _l ∈ Finset.range M_k, ∑ _j ∈ Finset.range 4, ENNReal.ofReal p_one :=
        Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦ hP_st l j
    _ = ENNReal.ofReal ((M_k : ℝ) * (4 * p_one)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
        rw [← ENNReal.ofReal_natCast M_k, ← ENNReal.ofReal_ofNat 4,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg M_k)]
    _ ≤ ENNReal.ofReal (((n k : ℝ) ^ 50)⁻¹) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hMk_le : (M_k : ℝ) ≤ (a₁ + 2) * (n k : ℝ) ^ ((1 : ℝ) / 20) := by
          have hv0_inv : v₀⁻¹ = (n k : ℝ) ^ ((1 : ℝ) / 20) := by
            dsimp only [v₀]; rw [← Real.rpow_neg hn_pos.le]; congr 1; norm_num
          calc (M_k : ℝ) = ((M_k : ℝ) * v₀) * v₀⁻¹ := by field_simp [hv0_pos.ne']
            _ ≤ (a₁ + 2) * v₀⁻¹ := mul_le_mul_of_nonneg_right hMk_mul_v0 (by positivity)
            _ = (a₁ + 2) * (n k : ℝ) ^ ((1 : ℝ) / 20) := by rw [hv0_inv]
        have hpow_comb : (n k : ℝ) ^ ((1 : ℝ) / 20) * (n k : ℝ) ^ (-(52 : ℝ)) =
            (n k : ℝ) ^ (-(39 : ℝ) / 20) * ((n k : ℝ) ^ 50)⁻¹ := by
          rw [← Real.rpow_natCast (n k : ℝ) 50, ← Real.rpow_neg hn_pos.le,
            ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 1; norm_num
        calc (M_k : ℝ) * (4 * p_one)
            ≤ ((a₁ + 2) * (n k : ℝ) ^ ((1 : ℝ) / 20)) * (4 * p_one) :=
              mul_le_mul_of_nonneg_right hMk_le (by positivity)
          _ = (16 * (a₁ + 2) * C_exp) *
                ((n k : ℝ) ^ ((1 : ℝ) / 20) * (n k : ℝ) ^ (-(52 : ℝ))) := by
              dsimp only [p_one]; ring
          _ = (16 * (a₁ + 2) * C_exp * (n k : ℝ) ^ (-(39 : ℝ) / 20)) *
                ((n k : ℝ) ^ 50)⁻¹ := by rw [hpow_comb]; ring
          _ ≤ 1 * ((n k : ℝ) ^ 50)⁻¹ := mul_le_mul_of_nonneg_right htail_k (by positivity)
          _ = ((n k : ℝ) ^ 50)⁻¹ := one_mul _

/-! ### Section 2: Stage-2 Lower-Edge Leave-One-Out Good-Event Helpers -/

/-- Leave-one-out Frobenius, `tD2` norm, and `1 + tDj` lower bound on the lower-edge good event
`eigCountLt (sampleCovariance (update Y j 0)) a₁ ≤ N₁ + 1` when `(N₁ + 1) / (n * z.im) ≤ 1 / 2`. -/
theorem lowerStage2_frobenius_on_good1 {p n : ℕ} [Nonempty (Fin n)] {z : ℂ} (hz : 0 < z.im)
    {a₁ δ_gap N₁ : ℝ} (hδ : 0 < δ_gap) (hre : z.re ≤ a₁ - δ_gap)
    (hN_small : (N₁ + 1) / ((n : ℝ) * z.im) ≤ 1 / 2)
    (j : Fin n) (Y : Fin n → Fin p → ℝ)
    (hY : (eigCountLt (Matrix.isHermitian_sampleCovariance
      (matrixOfCols (Function.update Y j 0))) a₁ : ℝ) ≤ N₁ + 1) :
    let B1 : Matrix (Fin p) (Fin p) ℝ := 1
    let D0 := gramRes (zeroCol (scaledSqrtMul B1 (matrixOfCols Y)) j) z
    let F1_bd : ℝ := (p : ℝ) / δ_gap ^ 2 + (N₁ + 1) / z.im ^ 2
    let F2_bd : ℝ := (p : ℝ) / δ_gap ^ 4 + (N₁ + 1) / z.im ^ 4
    Matrix.frobeniusSqC D0 ≤ F1_bd ∧
      Matrix.frobeniusSqC (D0 * D0) ≤ F2_bd ∧
      ‖((n : ℂ)⁻¹) * (D0 * D0).trace‖ ≤ F1_bd / (n : ℝ) ∧
      (1 / 2 : ℝ) ≤ ‖1 + ((n : ℂ)⁻¹) * D0.trace‖ := by
  intro B1 D0 F1_bd F2_bd
  have hn_posN : 0 < n := Fin.pos_iff_nonempty.mpr ‹_›
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_posN
  have hD0_eq : D0 = ((Matrix.sampleCovariance
      (matrixOfCols (Function.update Y j 0))).map Complex.ofReal - z • 1)⁻¹ := by
    dsimp only [D0, B1]
    rw [zeroCol_scaledSqrtMul_eq, gramRes_scaledSqrtMul_one_eq]
  obtain ⟨hf1, hf2, hre_lb, _⟩ := resolvent_bounds_of_eigCountLt hn_posN
    (Matrix.isHermitian_sampleCovariance (matrixOfCols (Function.update Y j 0))) hδ hz hre
  rw [← hD0_eq] at hf1 hf2 hre_lb
  have hf1' : Matrix.frobeniusSqC D0 ≤ F1_bd := hf1.trans (by dsimp only [F1_bd]; gcongr)
  have hf2' : Matrix.frobeniusSqC (D0 * D0) ≤ F2_bd := hf2.trans (by dsimp only [F2_bd]; gcongr)
  have ht2 : ‖((n : ℂ)⁻¹) * (D0 * D0).trace‖ ≤ F1_bd / (n : ℝ) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have htr : ‖(D0 * D0).trace‖ ≤ F1_bd := by
      calc ‖(D0 * D0).trace‖
          ≤ Real.sqrt (Matrix.frobeniusSqC D0) * Real.sqrt (Matrix.frobeniusSqC D0) :=
            norm_trace_mul_le_sqrt_frobeniusSqC D0 D0
        _ = Matrix.frobeniusSqC D0 := Real.mul_self_sqrt (Matrix.frobeniusSqC_nonneg D0)
        _ ≤ F1_bd := hf1'
    calc (n : ℝ)⁻¹ * ‖(D0 * D0).trace‖ ≤ (n : ℝ)⁻¹ * F1_bd :=
          mul_le_mul_of_nonneg_left htr (by positivity)
      _ = F1_bd / (n : ℝ) := by ring
  have hgap : (1 / 2 : ℝ) ≤ ‖1 + ((n : ℂ)⁻¹) * D0.trace‖ := by
    have hcnt_div : (eigCountLt (Matrix.isHermitian_sampleCovariance
        (matrixOfCols (Function.update Y j 0))) a₁ : ℝ) / ((n : ℝ) * z.im) ≤ 1 / 2 :=
      (div_le_div_of_nonneg_right hY (by positivity)).trans hN_small
    have hre_half : (1 / 2 : ℝ) ≤ (1 + ((n : ℂ)⁻¹) * D0.trace).re := by linarith
    exact hre_half.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  exact ⟨hf1', hf2', ht2, hgap⟩

/-- Probability bound on the complement of the leave-one-out lower-edge good event via rank-one
Weyl interlacing `eigCountLt_zeroCol_le_succ`. -/
theorem lowerStage2_bad_col_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin n)] {M4 : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    {a₁ N₁ p₁ : ℝ} (hp₁_nn : 0 ≤ p₁)
    (hStage1 : P {ω | N₁ < (eigCountLt
        (Matrix.isHermitian_sampleCovariance (Z ω)) a₁ : ℝ)} ≤ ENNReal.ofReal p₁)
    (j : Fin n) :
    let μ : Fin n → Measure (Fin p → ℝ) := fun l ↦ P.map (fun ω i ↦ Z ω i l)
    let good : Set (Fin n → Fin p → ℝ) :=
      {Y | (eigCountLt (Matrix.isHermitian_sampleCovariance
        (matrixOfCols (Function.update Y j 0))) a₁ : ℝ) ≤ N₁ + 1}
    (Measure.pi μ).real goodᶜ ≤ p₁ := by
  intro μ good
  let Ycols : Fin n → Ω → Fin p → ℝ := fun l ω i ↦ Z ω i l
  have hY_meas : ∀ l, AEMeasurable (Ycols l) P :=
    aemeasurable_cols_of_entries hZ.aemeasurable_entry
  have hY_indep : iIndepFun Ycols P :=
    iIndepFun_cols_of_iIndepFun_entries hZ.aemeasurable_entry hZ.iIndepFun
  have hmap : P.map (fun ω l ↦ Ycols l ω) = Measure.pi μ := hY_indep.map_fun_eq_pi_map hY_meas
  have hgood_meas : MeasurableSet good :=
    measurableSet_le (measurable_eigCountLt_zeroCol_sampleCovariance j a₁) measurable_const
  have hsub : (fun ω l ↦ Ycols l ω) ⁻¹' goodᶜ ⊆
      {ω | N₁ < (eigCountLt (Matrix.isHermitian_sampleCovariance (Z ω)) a₁ : ℝ)} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_compl_iff, good, Set.mem_ofPred_eq, not_le] at hω ⊢
    set B1 : Matrix (Fin p) (Fin p) ℝ := 1
    set Yω := scaledSqrtMul B1 (Z ω)
    have hY_eq : matrixOfCols (fun l ↦ Ycols l ω) = Z ω := matrixOfCols_cols (Z ω)
    have h0_eq : zeroCol Yω j * (zeroCol Yω j)ᵀ =
        Matrix.sampleCovariance (matrixOfCols (Function.update (fun l ↦ Ycols l ω) j 0)) := by
      dsimp only [Yω, B1]
      rw [← hY_eq, zeroCol_scaledSqrtMul_eq, scaledSqrtMul_mul_transpose_eq,
        Matrix.anisotropicSampleCovariance_def, cfc_sqrt_one_eq_lower p,
        Matrix.one_mul, Matrix.mul_one]
    have hS_eq : Yω * Yωᵀ = Matrix.sampleCovariance (Z ω) := by
      dsimp only [Yω, B1]
      rw [scaledSqrtMul_mul_transpose_eq, Matrix.anisotropicSampleCovariance_def,
        cfc_sqrt_one_eq_lower p, Matrix.one_mul, Matrix.mul_one]
    have hS0 : (zeroCol Yω j * (zeroCol Yω j)ᵀ).IsHermitian := by
      rw [h0_eq]; exact Matrix.isHermitian_sampleCovariance _
    have hS : (Yω * Yωᵀ).IsHermitian := by
      rw [hS_eq]; exact Matrix.isHermitian_sampleCovariance _
    have hle := eigCountLt_zeroCol_le_succ Yω j a₁ hS0 hS
    have hsame0 : eigCountLt hS0 a₁ = eigCountLt (Matrix.isHermitian_sampleCovariance
        (matrixOfCols (Function.update (fun l ↦ Ycols l ω) j 0))) a₁ := by
      simp only [eigCountLt_def]; congr 1; ext i; simp [h0_eq]
    have hsame : eigCountLt hS a₁ =
        eigCountLt (Matrix.isHermitian_sampleCovariance (Z ω)) a₁ := by
      simp only [eigCountLt_def]; congr 1; ext i; simp [hS_eq]
    rw [hsame0, hsame] at hle
    have hle_r : (eigCountLt (Matrix.isHermitian_sampleCovariance
        (matrixOfCols (Function.update (fun l ↦ Ycols l ω) j 0))) a₁ : ℝ) ≤
        (eigCountLt (Matrix.isHermitian_sampleCovariance (Z ω)) a₁ : ℝ) + 1 := by
      exact_mod_cast hle
    linarith
  have hmap_eq : (Measure.pi μ) goodᶜ = P ((fun ω l ↦ Ycols l ω) ⁻¹' goodᶜ) := by
    rw [← hmap, Measure.map_apply_of_aemeasurable (aemeasurable_pi_iff.2 hY_meas) hgood_meas.compl]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hmap_eq.le.trans ((measure_mono hsub).trans hStage1))
  rwa [ENNReal.toReal_ofReal hp₁_nn] at hreal

end ProbabilityTheory
