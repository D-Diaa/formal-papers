module

public import PaperLib.Probability.SpikedSampleCovariance.LowerEdgeMoments

/-!
# Stage-2 Lower-Edge Bias Sharpening

This module establishes the Stage-2 `O(n⁻¹)` Marchenko–Pastur quadratic residual bound below the
lower spectral edge `(1 - √c)²` (`0 < c < 1`) by splitting `looBeta_j = (1 + tDj)⁻¹ + ...` on the
leave-one-out lower-edge good event and combining with the 2nd central moment consequence of
`lowerStage2_pointwise_moment32_tD_le`.

## Main declarations

- `ProbabilityTheory.lowerStage2ResConst`,
  `ProbabilityTheory.lowerStage2_quad_residual_le`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix MatrixOrder NNReal
open scoped Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Section 1: Leave-One-Out Measurability and Term-1 / Term-2 Column Bounds -/

/-- Measurability of `Y ↦ looBeta (scaledSqrtMul 1 (matrixOfCols Y)) j z`. -/
private theorem measurable_looBeta_one {p n : ℕ} (j : Fin n) (z : ℂ) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦
      looBeta (scaledSqrtMul (1 : Matrix (Fin p) (Fin p) ℝ) (matrixOfCols Y)) j z) := by
  set B1 : Matrix (Fin p) (Fin p) ℝ := 1
  have hcol : Measurable (fun Y : Fin n → Fin p → ℝ ↦
      colVecC (scaledSqrtMul B1 (matrixOfCols Y)) j) := by
    have hrew : (fun Y : Fin n → Fin p → ℝ ↦ colVecC (scaledSqrtMul B1 (matrixOfCols Y)) j) =
        fun Y ↦ ((Real.sqrt (n : ℝ) : ℂ)⁻¹) •
          ((CFC.sqrt B1).map Complex.ofReal *ᵥ fun i ↦ (Y j i : ℂ)) := by
      ext Y i; exact congrFun (colVecC_scaledSqrtMul_eq B1 (matrixOfCols Y) j) i
    rw [hrew, measurable_pi_iff]; intro i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact measurable_const.mul (Finset.measurable_sum _ fun l _ ↦
      measurable_const.mul (Complex.measurable_ofReal.comp
        ((measurable_pi_apply l).comp (measurable_pi_apply j))))
  have hD := measurable_gramRes_zeroCol_matrixOfCols B1 j z
  have hq : Measurable (fun Y : Fin n → Fin p → ℝ ↦
      star (colVecC (scaledSqrtMul B1 (matrixOfCols Y)) j) ⬝ᵥ
        (gramRes (zeroCol (scaledSqrtMul B1 (matrixOfCols Y)) j) z *ᵥ
          colVecC (scaledSqrtMul B1 (matrixOfCols Y)) j)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def]
    exact Finset.measurable_sum _ fun a _ ↦
      (Complex.continuous_conj.measurable.comp ((measurable_pi_apply a).comp hcol)).mul
        (Finset.measurable_sum _ fun b _ ↦
          ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hD)).mul
            ((measurable_pi_apply b).comp hcol))
  have hrew : (fun Y : Fin n → Fin p → ℝ ↦ looBeta (scaledSqrtMul B1 (matrixOfCols Y)) j z) =
      fun Y ↦ (1 + star (colVecC (scaledSqrtMul B1 (matrixOfCols Y)) j) ⬝ᵥ
        (gramRes (zeroCol (scaledSqrtMul B1 (matrixOfCols Y)) j) z *ᵥ
          colVecC (scaledSqrtMul B1 (matrixOfCols Y)) j))⁻¹ := by
    ext Y; simp only [looBeta_def, looQuad_def]
  rw [hrew]; exact (measurable_const.add hq).inv

/-- Helper packaging `p_bad_u` on the lower-edge strip to avoid giant exponential literals in tactic
contexts. -/
private def lowerStage2BadU (p n : ℕ) (M4 B_ent δ_gap N₁ v : ℝ) : ℝ :=
  let F1_bd : ℝ := (p : ℝ) / δ_gap ^ 2 + (N₁ + 1) / v ^ 2
  ((2 : ℝ) ^ 64 * quadMomentConst 6 * M4 ^ 64 *
    ((F1_bd / (n : ℝ) ^ 2) ^ 64 +
      B_ent ^ (2 * 2 ^ (6 + 1) - 4) * (1 / ((n : ℝ) * v)) ^ (2 ^ (6 + 1) - 2) *
        (F1_bd / (n : ℝ) ^ 2))) / ((1 / 2 : ℝ) / 2) ^ 128

private theorem lowerStage2BadU_nonneg (p n : ℕ) {M4 B_ent δ_gap N₁ v : ℝ}
    (hM4 : 0 ≤ M4) (hB : 0 ≤ B_ent) (hN₁ : 0 ≤ N₁) (hv : 0 ≤ v) :
    0 ≤ lowerStage2BadU p n M4 B_ent δ_gap N₁ v := by
  have hq6 := (quadMomentConst_pos 6).le
  have hM4_0 : 0 ≤ M4 := hM4
  dsimp only [lowerStage2BadU]
  have hp64 : 0 ≤ M4 ^ 64 := pow_nonneg hM4_0 64
  positivity

/-- Term-1 per-column bound `‖∫ looBeta_j * (q_j - tDj)‖` on the lower-edge strip. -/
private theorem lowerStage2_bias_term1_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)] {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) {a₁ δ_gap N₁ p₁ : ℝ}
    (hδ : 0 < δ_gap) (hre : z.re ≤ a₁ - δ_gap) (hN₁ : 0 ≤ N₁) (hp₁_nn : 0 ≤ p₁)
    (hN_small : (N₁ + 1) / ((n : ℝ) * z.im) ≤ 1 / 2)
    (hStage1 : P {ω | N₁ < (eigCountLt
        (Matrix.isHermitian_sampleCovariance (Z ω)) a₁ : ℝ)} ≤ ENNReal.ofReal p₁)
    (j : Fin n) :
    let cols : Ω → Fin n → Fin p → ℝ := fun ω l i ↦ Z ω i l
    let Yof : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin n) ℝ :=
      fun Y ↦ scaledSqrtMul (1 : Matrix (Fin p) (Fin p) ℝ) (matrixOfCols Y)
    let qj : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦ looQuad (Yof Y) j z
    let tDj : (Fin n → Fin p → ℝ) → ℂ :=
      fun Y ↦ ((n : ℂ)⁻¹) * (gramRes (zeroCol (Yof Y) j) z).trace
    let F1_bd : ℝ := (p : ℝ) / δ_gap ^ 2 + (N₁ + 1) / z.im ^ 2
    let D1_univ : ℝ := (‖z‖ / z.im + (1 / 2 : ℝ)⁻¹) *
      (((p : ℝ) * B_ent ^ 2 + (p : ℝ)) * (1 / ((n : ℝ) * z.im)))
    ‖∫ ω, looBeta (Yof (cols ω)) j z * (qj (cols ω) - tDj (cols ω)) ∂P‖ ≤
      32 * quadMomentConst 0 * M4 * (F1_bd / (n : ℝ) ^ 2) +
        D1_univ * (lowerStage2BadU p n M4 B_ent δ_gap N₁ z.im + p₁) := by
  intro cols Yof qj tDj F1_bd D1_univ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  set B1 : Matrix (Fin p) (Fin p) ℝ := 1
  have hB1_norm : ‖B1‖ ≤ 1 := l2_opNorm_one_le_lower p
  set gap_β : ℝ := 1 / 2
  have hgap : 0 < gap_β := by norm_num
  set p_bad_u : ℝ := lowerStage2BadU p n M4 B_ent δ_gap N₁ z.im
  have hpbu_nn : 0 ≤ p_bad_u :=
    lowerStage2BadU_nonneg p n (by linarith) (by linarith) hN₁ hz.le
  set C_qR : ℝ := ((p : ℝ) * B_ent ^ 2 + (p : ℝ)) * (1 / ((n : ℝ) * z.im))
  have hD1_nn : 0 ≤ D1_univ := by dsimp only [D1_univ]; positivity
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
  let Dj_fn : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℂ :=
    fun Y ↦ gramRes (zeroCol (Yof Y) j) z
  let good : Set (Fin n → Fin p → ℝ) :=
    {Y | (eigCountLt (Matrix.isHermitian_sampleCovariance
      (matrixOfCols (Function.update Y j 0))) a₁ : ℝ) ≤ N₁ + 1}
  have hgood_meas : MeasurableSet good :=
    measurableSet_le (measurable_eigCountLt_zeroCol_sampleCovariance j a₁) measurable_const
  have htDj_m : Measurable tDj :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).comp
        ((measurable_pi_apply i).comp (measurable_gramRes_zeroCol_matrixOfCols B1 j z)))
  let β0 : (Fin n → Fin p → ℝ) → ℂ := good.indicator (fun Y ↦ (1 + tDj Y)⁻¹)
  have hβ0_meas : Measurable β0 := (measurable_const.add htDj_m).inv.indicator hgood_meas
  have hβ0_bdd (Y : Fin n → Fin p → ℝ) : ‖β0 Y‖ ≤ gap_β⁻¹ := by
    dsimp only [β0]
    by_cases hY : Y ∈ good
    · rw [Set.indicator_of_mem hY, norm_inv]
      exact inv_anti₀ hgap (lowerStage2_frobenius_on_good1 hz hδ hre hN_small j Y hY).2.2.2
    · rw [Set.indicator_of_notMem hY, norm_zero]; positivity
  have hDj_upd (Y : Fin n → Fin p → ℝ) (u : Fin p → ℝ) :
      Dj_fn (Function.update Y j u) = Dj_fn Y := by
    dsimp only [Dj_fn, Yof]
    rw [zeroCol_scaledSqrtMul_eq, zeroCol_scaledSqrtMul_eq, Function.update_idem]
  have hβ0_upd (Y : Fin n → Fin p → ℝ) (u : Fin p → ℝ) :
      β0 (Function.update Y j u) = β0 Y := by
    have ht : tDj (Function.update Y j u) = tDj Y := by
      dsimp only [tDj]; rw [zeroCol_scaledSqrtMul_eq, zeroCol_scaledSqrtMul_eq,
        Function.update_idem]
    have hmem : Function.update Y j u ∈ good ↔ Y ∈ good := by
      simp only [good, Set.mem_ofPred_eq, Function.update_idem]
    dsimp only [β0]
    by_cases hY : Y ∈ good
    · rw [Set.indicator_of_mem (hmem.mpr hY), Set.indicator_of_mem hY, ht]
    · rw [Set.indicator_of_notMem (mt hmem.mp hY), Set.indicator_of_notMem hY]
  have hq_m : Measurable qj := by
    have hcol : Measurable (fun Y : Fin n → Fin p → ℝ ↦ colVecC (Yof Y) j) := by
      have hrew : (fun Y : Fin n → Fin p → ℝ ↦ colVecC (Yof Y) j) =
          fun Y ↦ ((Real.sqrt (n : ℝ) : ℂ)⁻¹) •
            ((CFC.sqrt B1).map Complex.ofReal *ᵥ fun i ↦ (Y j i : ℂ)) := by
        ext Y i; exact congrFun (colVecC_scaledSqrtMul_eq B1 (matrixOfCols Y) j) i
      rw [hrew, measurable_pi_iff]; intro i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      exact measurable_const.mul (Finset.measurable_sum _ fun l _ ↦
        measurable_const.mul (Complex.measurable_ofReal.comp
          ((measurable_pi_apply l).comp (measurable_pi_apply j))))
    have hD := measurable_gramRes_zeroCol_matrixOfCols B1 j z
    have hrew : qj = fun Y ↦ star (colVecC (Yof Y) j) ⬝ᵥ (gramRes (zeroCol (Yof Y) j) z *ᵥ
        colVecC (Yof Y) j) := by ext Y; exact looQuad_def (Yof Y) j z
    rw [hrew]; simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def]
    exact Finset.measurable_sum _ fun a _ ↦
      (Complex.continuous_conj.measurable.comp ((measurable_pi_apply a).comp hcol)).mul
        (Finset.measurable_sum _ fun b _ ↦
          ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hD)).mul
            ((measurable_pi_apply b).comp hcol))
  let f1 : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦
    β0 (clampCols B_ent Y) * (qj (clampCols B_ent Y) - tDj (clampCols B_ent Y))
  let f2 : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦
    (looBeta (Yof (clampCols B_ent Y)) j z - β0 (clampCols B_ent Y)) *
      (qj (clampCols B_ent Y) - tDj (clampCols B_ent Y))
  have hcl := measurable_clampCols B_ent (n := n) (p := p)
  have hf1_meas : Measurable f1 := (hβ0_meas.comp hcl).mul ((hq_m.sub htDj_m).comp hcl)
  have hf2_meas : Measurable f2 :=
    (((measurable_looBeta_one j z).sub hβ0_meas).comp hcl).mul ((hq_m.sub htDj_m).comp hcl)
  have hq_cl_bdd (Y : Fin n → Fin p → ℝ) :
      ‖qj (clampCols B_ent Y) - tDj (clampCols B_ent Y)‖ ≤ C_qR := by
    set Yc := clampCols B_ent Y
    have hupd : Function.update Yc j (Yc j) = Yc := Function.update_eq_self j Yc
    have hqf := quadForm_colVecC_scaledSqrtMul_eq B1 Yc j (Yc j) (Dj_fn Yc)
    rw [hupd] at hqf
    set A_D := ((n : ℂ)⁻¹) • ((CFC.sqrt B1).map Complex.ofReal * Dj_fn Yc *
      (CFC.sqrt B1).map Complex.ofReal)
    have hAD : ‖A_D‖ ≤ 1 / ((n : ℝ) * z.im) := by
      have h1 := (norm_and_frobeniusSqC_scaled_conj_le (n := n) Matrix.PosSemidef.one hB1_norm
        (Dj_fn Yc)).1
      have hD : ‖Dj_fn Yc‖ ≤ z.im⁻¹ := by
        simpa [abs_of_pos hz] using l2_opNorm_gramRes_le (zeroCol (Yof Yc) j) hz.ne'
      calc ‖A_D‖ ≤ 1 * ‖Dj_fn Yc‖ / (n : ℝ) := h1
        _ ≤ 1 * z.im⁻¹ / (n : ℝ) := by gcongr
        _ = 1 / ((n : ℝ) * z.im) := by rw [div_eq_mul_inv, one_div, mul_inv]; ring
    have hu_sq : ∑ i : Fin p, ‖(Yc j i : ℂ)‖ ^ 2 ≤ (p : ℝ) * B_ent ^ 2 := by
      have hB0 : 0 ≤ B_ent := by linarith
      calc ∑ i : Fin p, ‖(Yc j i : ℂ)‖ ^ 2
          ≤ ∑ _i : Fin p, B_ent ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            simp only [Yc, clampCols_apply, Complex.norm_real, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampVec_le hB0 (Y j) i) 2
        _ = (p : ℝ) * B_ent ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hq_le : ‖qj Yc‖ ≤ (p : ℝ) * B_ent ^ 2 * (1 / ((n : ℝ) * z.im)) := by
      calc ‖qj Yc‖ = ‖star (fun i ↦ (Yc j i : ℂ)) ⬝ᵥ (A_D *ᵥ fun i ↦ (Yc j i : ℂ))‖ := by
            dsimp only [qj, Yof]; rw [looQuad_def, hqf]
        _ ≤ ‖A_D‖ * ∑ i : Fin p, ‖(Yc j i : ℂ)‖ ^ 2 := norm_quadForm_le_l2_opNorm_mul_sum_sq _ _
        _ ≤ (1 / ((n : ℝ) * z.im)) * ((p : ℝ) * B_ent ^ 2) :=
            mul_le_mul hAD hu_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = (p : ℝ) * B_ent ^ 2 * (1 / ((n : ℝ) * z.im)) := by ring
    have ht_le : ‖tDj Yc‖ ≤ (p : ℝ) * (1 / ((n : ℝ) * z.im)) := by
      dsimp only [tDj]; rw [norm_mul, norm_inv, Complex.norm_natCast]
      have h1 := norm_trace_gramRes_mul_le (zeroCol (Yof Yc) j) hz (1 : Matrix (Fin p) (Fin p) ℂ)
      rw [Matrix.mul_one, norm_one] at h1
      calc (n : ℝ)⁻¹ * ‖(gramRes (zeroCol (Yof Yc) j) z).trace‖
          ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (1 / z.im)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (p : ℝ) * (1 / ((n : ℝ) * z.im)) := by ring
    exact (norm_sub_le _ _).trans ((add_le_add hq_le ht_le).trans_eq (by dsimp only [C_qR]; ring))
  have hf1_bdd (Y : Fin n → Fin p → ℝ) : ‖f1 Y‖ ≤ gap_β⁻¹ * C_qR := by
    dsimp only [f1]; rw [norm_mul]
    exact mul_le_mul (hβ0_bdd _) (hq_cl_bdd Y) (norm_nonneg _) (by positivity)
  have hf2_bdd (Y : Fin n → Fin p → ℝ) : ‖f2 Y‖ ≤ D1_univ := by
    dsimp only [f2]; rw [norm_mul]
    exact mul_le_mul ((norm_sub_le _ _).trans
      (add_le_add (norm_looBeta_le _ j hz) (hβ0_bdd _))) (hq_cl_bdd Y) (norm_nonneg _)
      (by positivity)
  have hae_u : ∀ᵐ u ∂(μ j), clampVec B_ent u = u :=
    (ae_forall_abs_le_map_col hZ hZ_bdd j).mono fun u hu ↦ clampVec_eq_self hu
  have hcl_upd (w : Fin n → Fin p → ℝ) (u : Fin p → ℝ) (hu : clampVec B_ent u = u) :
      clampCols B_ent (Function.update w j u) = Function.update (clampCols B_ent w) j u := by
    funext l; by_cases hlj : l = j
    · subst hlj; simp [hu]
    · simp [Function.update_of_ne hlj]
  have hf1_zero : ∫ Y, f1 Y ∂Measure.pi μ = 0 := by
    rw [← integral_coordExpect_complex μ j hf1_meas hf1_bdd]
    have hinner (w : Fin n → Fin p → ℝ) : ∫ u, f1 (Function.update w j u) ∂(μ j) = 0 := by
      set w' := clampCols B_ent w
      have ht_upd (u : Fin p → ℝ) : tDj (Function.update w' j u) = tDj w' := by
        dsimp only [tDj]; rw [zeroCol_scaledSqrtMul_eq, zeroCol_scaledSqrtMul_eq,
          Function.update_idem]
      have hcongr : ∫ u, f1 (Function.update w j u) ∂(μ j) =
          β0 w' * ∫ u, (qj (Function.update w' j u) - tDj w') ∂(μ j) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (hae_u.mono fun u hu ↦ ?_)
        dsimp only [f1]; rw [hcl_upd w u hu, hβ0_upd w' u, ht_upd u]
      rw [hcongr]
      have hq_rew : (fun u ↦ qj (Function.update w' j u)) = fun u ↦
          star (colVecC (Yof (Function.update w' j u)) j) ⬝ᵥ
            (Dj_fn w' *ᵥ colVecC (Yof (Function.update w' j u)) j) := by
        ext u; dsimp only [qj]; rw [looQuad_def]; congr 2; exact hDj_upd w' u
      have hq_int : Integrable (fun u ↦ qj (Function.update w' j u)) (μ j) := by
        have hm : Measurable (fun u ↦ qj (Function.update w' j u)) := by
          rw [hq_rew]; exact measurable_quadForm_scaled B1 w' j (Dj_fn w')
        refine Integrable.of_bound hm.aestronglyMeasurable (C_qR + ‖tDj w'‖)
          (hae_u.mono fun u hu ↦ ?_)
        have hq_le := hq_cl_bdd (Function.update w j u)
        rw [hcl_upd w u hu, ht_upd u] at hq_le
        linarith [norm_le_norm_sub_add (qj (Function.update w' j u)) (tDj w')]
      have hq_mean : ∫ u, qj (Function.update w' j u) ∂(μ j) = tDj w' := by
        rw [hq_rew]
        have hm := integral_quadForm_scaled_eq_trace Matrix.PosSemidef.one hZ hZ_bdd w' j (Dj_fn w')
        rw [hm]; dsimp only [B1, tDj, Dj_fn]
        rw [Matrix.map_one Complex.ofReal (by simp) (by simp), Matrix.mul_one]
      rw [integral_sub hq_int (integrable_const _), hq_mean, integral_const, probReal_univ,
        one_smul, sub_self, mul_zero]
    simp_rw [hinner, integral_zero]
  have hP_eq_f2 : ∫ ω, looBeta (Yof (cols ω)) j z * (qj (cols ω) - tDj (cols ω)) ∂P =
      ∫ Y, f2 Y ∂Measure.pi μ := by
    have h1 : ∫ ω, looBeta (Yof (cols ω)) j z * (qj (cols ω) - tDj (cols ω)) ∂P =
        ∫ Y, (f1 Y + f2 Y) ∂Measure.pi μ := by
      rw [← hmap, integral_map hcols_meas
        (show AEStronglyMeasurable (fun Y ↦ f1 Y + f2 Y) (P.map cols) from
          (hf1_meas.add hf2_meas).aestronglyMeasurable)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [f1, f2]; rw [clampCols_eq_self fun l i ↦ hZ_bdd ω i l]; ring
    have hf1_int : Integrable f1 (Measure.pi μ) :=
      Integrable.of_bound hf1_meas.aestronglyMeasurable (gap_β⁻¹ * C_qR) (ae_of_all _ hf1_bdd)
    have hf2_int : Integrable f2 (Measure.pi μ) :=
      Integrable.of_bound hf2_meas.aestronglyMeasurable D1_univ (ae_of_all _ hf2_bdd)
    rw [h1, integral_add hf1_int hf2_int, hf1_zero, zero_add]
  rw [hP_eq_f2]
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
  have hgood_box_compl : (Measure.pi μ).real (Bbox ∩ good)ᶜ ≤ p₁ := by
    rw [Set.compl_inter]
    refine (measureReal_union_le _ _).trans ?_
    have h0 : (Measure.pi μ).real Bboxᶜ = 0 := by simp [Measure.real, hBbox_compl]
    rw [h0, zero_add]
    exact lowerStage2_bad_col_prob_le hZ hp₁_nn hStage1 j
  have hce_on_good (w : Fin n → Fin p → ℝ) (hw : w ∈ Bbox ∩ good) :
      coordExpect μ j (fun W ↦ ‖f2 W‖) w ≤
        32 * quadMomentConst 0 * M4 * (F1_bd / (n : ℝ) ^ 2) + D1_univ * p_bad_u := by
    obtain ⟨hw_box, hw1⟩ := hw
    have hcl_w : clampCols B_ent w = w := clampCols_eq_self hw_box
    obtain ⟨hf1_le, _, _, hw2⟩ :=
      lowerStage2_frobenius_on_good1 hz hδ hre hN_small j w hw1
    set D0 := Dj_fn w
    set t1 := tDj w
    let q1u : (Fin p → ℝ) → ℂ := fun u ↦ looQuad (Yof (Function.update w j u)) j z
    let Sbad : Set (Fin p → ℝ) := {u | gap_β / 2 < ‖q1u u - t1‖}
    have hq1_eq (u : Fin p → ℝ) : q1u u = star (colVecC (Yof (Function.update w j u)) j) ⬝ᵥ
        (D0 *ᵥ colVecC (Yof (Function.update w j u)) j) := by
      simp only [q1u, looQuad_def, D0]; congr 2; exact hDj_upd w u
    have hq1_fun : q1u = fun u ↦ star (colVecC (Yof (Function.update w j u)) j) ⬝ᵥ
        (D0 *ᵥ colVecC (Yof (Function.update w j u)) j) := funext hq1_eq
    have ht1_eq : t1 = ((n : ℂ)⁻¹) * (D0 * B1.map Complex.ofReal).trace := by
      dsimp only [t1, tDj, D0, Dj_fn, B1]
      rw [Matrix.map_one Complex.ofReal (by simp) (by simp), Matrix.mul_one]
    have hSbad_meas : MeasurableSet Sbad := by
      have hm : Measurable q1u := by rw [hq1_fun]; exact measurable_quadForm_scaled B1 w j D0
      exact measurableSet_lt measurable_const (hm.sub measurable_const).norm
    have hSbad_prob : (μ j).real Sbad ≤ p_bad_u := by
      have h := stage2_bad_u_prob_le Matrix.PosSemidef.one hZ hZ_bdd hB1 hM4 hz hB1_norm hgap
        w j hf1_le
      dsimp only [Sbad, q1u, Yof, t1, tDj, D0, Dj_fn, B1, p_bad_u, lowerStage2BadU, gap_β] at h ⊢
      rw [Matrix.map_one Complex.ofReal (by simp) (by simp), Matrix.mul_one] at h
      refine (show (μ j).real _ ≤ _ from h).trans_eq ?_; norm_num
    have hf2u_int : Integrable (fun u ↦ ‖f2 (Function.update w j u)‖) (μ j) :=
      Integrable.of_bound (hf2_meas.comp (measurable_update_col w j)).norm.aestronglyMeasurable
        D1_univ (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hf2_bdd _)
    have hq1_int : Integrable (fun u ↦ ‖q1u u - t1‖ ^ 2) (μ j) := by
      rw [hq1_fun, ht1_eq]
      exact integrable_norm_quadForm_scaled_sub_trace_pow B1 hZ hZ_bdd w j D0 2
    have hq1_L2 : ∫ u, ‖q1u u - t1‖ ^ 2 ∂(μ j) ≤
        4 * quadMomentConst 0 * M4 * (F1_bd / (n : ℝ) ^ 2) := by
      rw [ht1_eq]
      have h := stage2_looQuad_moment_le Matrix.PosSemidef.one hZ hZ_bdd hB1 hM4 hz hB1_norm w j
        hf1_le 0
      dsimp only [q1u, Yof, D0, Dj_fn, B1] at h ⊢
      refine h.trans_eq ?_; norm_num; ring
    rw [coordExpect_def, ← integral_add_compl hSbad_meas hf2u_int, add_comm]
    refine add_le_add ?_ ?_
    · have hdom_int : Integrable (fun u ↦ 8 * ‖q1u u - t1‖ ^ 2) (μ j) := hq1_int.const_mul 8
      have hae_pt : ∀ᵐ u ∂((μ j).restrict Sbadᶜ),
          ‖f2 (Function.update w j u)‖ ≤ 8 * ‖q1u u - t1‖ ^ 2 := by
        filter_upwards [ae_restrict_of_ae hae_u, ae_restrict_mem hSbad_meas.compl]
          with u hu hu_not
        have hq1_le : ‖q1u u - t1‖ ≤ gap_β / 2 := not_lt.mp hu_not
        have h1q_ge : gap_β / 2 ≤ ‖1 + q1u u‖ := by
          have htri := norm_sub_norm_le (1 + t1) (-(q1u u - t1))
          have heq : 1 + t1 - -(q1u u - t1) = 1 + q1u u := by ring
          rw [heq, norm_neg] at htri; linarith [hw2, hq1_le, htri]
        have h1q_ne : 1 + q1u u ≠ 0 := norm_pos_iff.mp (by linarith)
        have h1t_ne : 1 + t1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hgap hw2)
        have hβ_sub : looBeta (Yof (Function.update w j u)) j z - (1 + t1)⁻¹ =
            -looBeta (Yof (Function.update w j u)) j z * (1 + t1)⁻¹ * (q1u u - t1) := by
          rw [looBeta_def]
          change (1 + q1u u)⁻¹ - (1 + t1)⁻¹ = -(1 + q1u u)⁻¹ * (1 + t1)⁻¹ * (q1u u - t1)
          field_simp [h1q_ne, h1t_ne]; ring
        have hβ_norm : ‖looBeta (Yof (Function.update w j u)) j z - (1 + t1)⁻¹‖ ≤
            8 * ‖q1u u - t1‖ := by
          rw [hβ_sub, norm_mul, norm_mul, norm_neg, looBeta_def, norm_inv, norm_inv]
          have h1 : ‖1 + q1u u‖⁻¹ ≤ 4 := by
            calc ‖1 + q1u u‖⁻¹ ≤ (gap_β / 2)⁻¹ := inv_anti₀ (by positivity) h1q_ge
              _ = 4 := by dsimp only [gap_β]; norm_num
          have h2 : ‖1 + t1‖⁻¹ ≤ 2 := by
            calc ‖1 + t1‖⁻¹ ≤ gap_β⁻¹ := inv_anti₀ hgap hw2
              _ = 2 := by dsimp only [gap_β]; norm_num
          calc ‖1 + q1u u‖⁻¹ * ‖1 + t1‖⁻¹ * ‖q1u u - t1‖
              ≤ 4 * 2 * ‖q1u u - t1‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by norm_num))
                  (norm_nonneg _)
            _ = 8 * ‖q1u u - t1‖ := by ring
        have hf2_eq : f2 (Function.update w j u) =
            (looBeta (Yof (Function.update w j u)) j z - (1 + t1)⁻¹) * (q1u u - t1) := by
          dsimp only [f2]
          rw [hcl_upd w u hu, hcl_w, hβ0_upd w u]
          have ht_upd : tDj (Function.update w j u) = t1 := by
            dsimp only [t1, tDj]; rw [zeroCol_scaledSqrtMul_eq, zeroCol_scaledSqrtMul_eq,
              Function.update_idem]
          have hβ_w : β0 w = (1 + t1)⁻¹ := Set.indicator_of_mem hw1 _
          rw [ht_upd, hβ_w]
        rw [hf2_eq, norm_mul]
        calc ‖looBeta (Yof (Function.update w j u)) j z - (1 + t1)⁻¹‖ * ‖q1u u - t1‖
            ≤ (8 * ‖q1u u - t1‖) * ‖q1u u - t1‖ :=
              mul_le_mul_of_nonneg_right hβ_norm (norm_nonneg _)
          _ = 8 * ‖q1u u - t1‖ ^ 2 := by ring
      calc ∫ u in Sbadᶜ, ‖f2 (Function.update w j u)‖ ∂(μ j)
          ≤ ∫ u in Sbadᶜ, 8 * ‖q1u u - t1‖ ^ 2 ∂(μ j) :=
            integral_mono_ae hf2u_int.integrableOn hdom_int.integrableOn hae_pt
        _ ≤ ∫ u, 8 * ‖q1u u - t1‖ ^ 2 ∂(μ j) :=
            setIntegral_le_integral hdom_int (ae_of_all _ fun _ ↦ by positivity)
        _ = 8 * ∫ u, ‖q1u u - t1‖ ^ 2 ∂(μ j) := integral_const_mul _ _
        _ ≤ 8 * (4 * quadMomentConst 0 * M4 * (F1_bd / (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hq1_L2 (by norm_num)
        _ = 32 * quadMomentConst 0 * M4 * (F1_bd / (n : ℝ) ^ 2) := by ring
    · calc ∫ u in Sbad, ‖f2 (Function.update w j u)‖ ∂(μ j)
          ≤ ∫ _u in Sbad, D1_univ ∂(μ j) :=
            setIntegral_mono_on hf2u_int.integrableOn (integrableOn_const (measure_ne_top _ _))
              hSbad_meas fun u _ ↦ hf2_bdd _
        _ = D1_univ * (μ j).real Sbad := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ D1_univ * p_bad_u := mul_le_mul_of_nonneg_left hSbad_prob hD1_nn
  have hce_bd (w : Fin n → Fin p → ℝ) : coordExpect μ j (fun W ↦ ‖f2 W‖) w ≤ D1_univ := by
    rw [coordExpect_def]
    have hint : Integrable (fun u ↦ ‖f2 (Function.update w j u)‖) (μ j) :=
      Integrable.of_bound (hf2_meas.comp (measurable_update_col w j)).norm.aestronglyMeasurable
        D1_univ (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hf2_bdd _)
    exact (integral_mono hint (integrable_const D1_univ) fun u ↦ hf2_bdd _).trans_eq (by simp)
  have hce_int : Integrable (coordExpect μ j (fun W ↦ ‖f2 W‖)) (Measure.pi μ) :=
    Integrable.of_bound (measurable_coordExpect μ j hf2_meas.norm).aestronglyMeasurable D1_univ
      (ae_of_all _ fun w ↦ by
        have hnn : 0 ≤ coordExpect μ j (fun W ↦ ‖f2 W‖) w :=
          integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_of_nonneg hnn]; exact hce_bd w)
  have hgood_box_meas : MeasurableSet (Bbox ∩ good) := hBbox_meas.inter hgood_meas
  rw [← integral_add_compl hgood_box_meas hce_int]
  set G1 := 32 * quadMomentConst 0 * M4 * (F1_bd / (n : ℝ) ^ 2) + D1_univ * p_bad_u
  have hG1_nn : 0 ≤ G1 := by
    have := (quadMomentConst_pos 0).le
    dsimp only [G1]; positivity
  have hpi_le_one : (Measure.pi μ).real (Bbox ∩ good) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hlin (a b c d : ℝ) : (a + b * c) * 1 + b * d = a + b * (c + d) := by ring
  calc (∫ w in Bbox ∩ good, coordExpect μ j (fun W ↦ ‖f2 W‖) w ∂Measure.pi μ) +
        (∫ w in (Bbox ∩ good)ᶜ, coordExpect μ j (fun W ↦ ‖f2 W‖) w ∂Measure.pi μ)
      ≤ (∫ _w in Bbox ∩ good, G1 ∂Measure.pi μ) +
          (∫ _w in (Bbox ∩ good)ᶜ, D1_univ ∂Measure.pi μ) :=
        add_le_add
          (setIntegral_mono_on hce_int.integrableOn (integrableOn_const (measure_ne_top _ _))
            hgood_box_meas hce_on_good)
          (setIntegral_mono_on hce_int.integrableOn (integrableOn_const (measure_ne_top _ _))
            hgood_box_meas.compl fun w _ ↦ hce_bd w)
    _ = G1 * (Measure.pi μ).real (Bbox ∩ good) + D1_univ * (Measure.pi μ).real (Bbox ∩ good)ᶜ := by
        rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_comm _ G1,
          mul_comm _ D1_univ]
    _ ≤ G1 * 1 + D1_univ * p₁ :=
        add_le_add (mul_le_mul_of_nonneg_left hpi_le_one hG1_nn)
          (mul_le_mul_of_nonneg_left hgood_box_compl hD1_nn)
    _ = 32 * quadMomentConst 0 * M4 * (F1_bd / (n : ℝ) ^ 2) + D1_univ * (p_bad_u + p₁) :=
        hlin _ D1_univ p_bad_u p₁

/-- Term-2 per-column bound `‖∫ looBeta_j * (tDj - tD)‖` on the lower-edge strip. -/
private theorem lowerStage2_bias_term2_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)] {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) {a₁ δ_gap N₁ p₁ : ℝ}
    (hδ : 0 < δ_gap) (hre : z.re ≤ a₁ - δ_gap) (hN₁ : 0 ≤ N₁) (hp₁_nn : 0 ≤ p₁)
    (hN_small : (N₁ + 1) / ((n : ℝ) * z.im) ≤ 1 / 2)
    (hStage1 : P {ω | N₁ < (eigCountLt
        (Matrix.isHermitian_sampleCovariance (Z ω)) a₁ : ℝ)} ≤ ENNReal.ofReal p₁)
    (j : Fin n) :
    let cols : Ω → Fin n → Fin p → ℝ := fun ω l i ↦ Z ω i l
    let Yof : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin n) ℝ :=
      fun Y ↦ scaledSqrtMul (1 : Matrix (Fin p) (Fin p) ℝ) (matrixOfCols Y)
    let tD : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦ ((n : ℂ)⁻¹) * (gramRes (Yof Y) z).trace
    let tDj : (Fin n → Fin p → ℝ) → ℂ :=
      fun Y ↦ ((n : ℂ)⁻¹) * (gramRes (zeroCol (Yof Y) j) z).trace
    let F1_bd : ℝ := (p : ℝ) / δ_gap ^ 2 + (N₁ + 1) / z.im ^ 2
    let D2_univ : ℝ := (‖z‖ / z.im) * (1 / ((n : ℝ) * z.im))
    ‖∫ ω, looBeta (Yof (cols ω)) j z * (tDj (cols ω) - tD (cols ω)) ∂P‖ ≤
      16 * (F1_bd / (n : ℝ) ^ 2) +
        D2_univ * (lowerStage2BadU p n M4 B_ent δ_gap N₁ z.im + p₁) := by
  intro cols Yof tD tDj F1_bd D2_univ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  set B1 : Matrix (Fin p) (Fin p) ℝ := 1
  have hB1_norm : ‖B1‖ ≤ 1 := l2_opNorm_one_le_lower p
  set gap_β : ℝ := 1 / 2
  have hgap : 0 < gap_β := by norm_num
  set p_bad_u : ℝ := lowerStage2BadU p n M4 B_ent δ_gap N₁ z.im
  have hpbu_nn : 0 ≤ p_bad_u :=
    lowerStage2BadU_nonneg p n (by linarith) (by linarith) hN₁ hz.le
  have hD2_nn : 0 ≤ D2_univ := by positivity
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
  let Dj_fn : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℂ :=
    fun Y ↦ gramRes (zeroCol (Yof Y) j) z
  let good : Set (Fin n → Fin p → ℝ) :=
    {Y | (eigCountLt (Matrix.isHermitian_sampleCovariance
      (matrixOfCols (Function.update Y j 0))) a₁ : ℝ) ≤ N₁ + 1}
  have hgood_meas : MeasurableSet good :=
    measurableSet_le (measurable_eigCountLt_zeroCol_sampleCovariance j a₁) measurable_const
  let g2 : (Fin n → Fin p → ℝ) → ℝ := fun Y ↦ ‖looBeta (Yof Y) j z * (tDj Y - tD Y)‖
  have hg2_meas : Measurable g2 := by
    have ht1 : Measurable tD := by
      have hrew : tD = fun Y ↦ ((n : ℂ)⁻¹) *
          (gramRes (Yof Y) z * (1 : Matrix (Fin p) (Fin p) ℂ)).trace := by ext Y; simp [tD]
      rw [hrew]; exact measurable_const.mul (measurable_trace_gramRes_mul B1 1 z)
    have ht2 : Measurable tDj :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_pi_apply i).comp
          ((measurable_pi_apply i).comp (measurable_gramRes_zeroCol_matrixOfCols B1 j z)))
    exact ((measurable_looBeta_one j z).mul (ht2.sub ht1)).norm
  have hg2_bdd (Y : Fin n → Fin p → ℝ) : g2 Y ≤ D2_univ := by
    dsimp only [g2, tDj, tD]
    rw [norm_mul, ← mul_sub, ← Matrix.trace_sub, norm_mul, norm_inv, Complex.norm_natCast]
    have hneg : (gramRes (zeroCol (Yof Y) j) z - gramRes (Yof Y) z).trace =
        -(gramRes (Yof Y) z - gramRes (zeroCol (Yof Y) j) z).trace := by
      rw [← Matrix.trace_neg, neg_sub]
    have h1 := norm_trace_gramRes_sub_loo_mul_le (Yof Y) j hz (1 : Matrix (Fin p) (Fin p) ℂ)
    rw [Matrix.mul_one, norm_one] at h1
    rw [hneg, norm_neg]
    calc ‖looBeta (Yof Y) j z‖ * ((n : ℝ)⁻¹ *
            ‖(gramRes (Yof Y) z - gramRes (zeroCol (Yof Y) j) z).trace‖)
        ≤ (‖z‖ / z.im) * ((n : ℝ)⁻¹ * (1 / z.im)) :=
          mul_le_mul (norm_looBeta_le _ j hz) (mul_le_mul_of_nonneg_left h1 (by positivity))
            (by positivity) (by positivity)
      _ = D2_univ := by dsimp only [D2_univ]; ring
  have hP_le : ‖∫ ω, looBeta (Yof (cols ω)) j z * (tDj (cols ω) - tD (cols ω)) ∂P‖ ≤
      ∫ Y, coordExpect μ j g2 Y ∂Measure.pi μ := by
    calc ‖∫ ω, looBeta (Yof (cols ω)) j z * (tDj (cols ω) - tD (cols ω)) ∂P‖
        ≤ ∫ ω, g2 (cols ω) ∂P := norm_integral_le_integral_norm _
      _ = ∫ Y, g2 Y ∂Measure.pi μ := by
          rw [← hmap, integral_map hcols_meas hg2_meas.aestronglyMeasurable]
      _ = ∫ Y, coordExpect μ j g2 Y ∂Measure.pi μ :=
          (integral_coordExpect μ j hg2_meas (Cf := D2_univ) fun Y ↦ by
            rw [abs_of_nonneg (norm_nonneg _)]; exact hg2_bdd Y).symm
  refine hP_le.trans ?_
  have hce_on_good (w : Fin n → Fin p → ℝ) (hw : w ∈ good) :
      coordExpect μ j g2 w ≤ 16 * (F1_bd / (n : ℝ) ^ 2) + D2_univ * p_bad_u := by
    obtain ⟨hf1_le, _, _, hw2⟩ :=
      lowerStage2_frobenius_on_good1 hz hδ hre hN_small j w hw
    set D0 := Dj_fn w
    set t1 := tDj w
    have hzero_upd (u : Fin p → ℝ) :
        zeroCol (Yof (Function.update w j u)) j = zeroCol (Yof w) j := by
      dsimp only [Yof]
      rw [zeroCol_scaledSqrtMul_eq, zeroCol_scaledSqrtMul_eq, Function.update_idem]
    let q1u : (Fin p → ℝ) → ℂ := fun u ↦ looQuad (Yof (Function.update w j u)) j z
    have hq1_eq (u : Fin p → ℝ) : q1u u = star (colVecC (Yof (Function.update w j u)) j) ⬝ᵥ
        (D0 *ᵥ colVecC (Yof (Function.update w j u)) j) := by
      simp only [q1u, looQuad_def, D0, Dj_fn, hzero_upd]
    have hq1_fun : q1u = fun u ↦ star (colVecC (Yof (Function.update w j u)) j) ⬝ᵥ
        (D0 *ᵥ colVecC (Yof (Function.update w j u)) j) := funext hq1_eq
    have ht1_eq : t1 = ((n : ℂ)⁻¹) * (D0 * B1.map Complex.ofReal).trace := by
      dsimp only [t1, tDj, D0, Dj_fn, B1]
      rw [Matrix.map_one Complex.ofReal (by simp) (by simp), Matrix.mul_one]
    let Sbad : Set (Fin p → ℝ) := {u | gap_β / 2 < ‖q1u u - t1‖}
    have hSbad_meas : MeasurableSet Sbad := by
      have hm : Measurable q1u := by rw [hq1_fun]; exact measurable_quadForm_scaled B1 w j D0
      exact measurableSet_lt measurable_const (hm.sub measurable_const).norm
    have hSbad_prob : (μ j).real Sbad ≤ p_bad_u := by
      have h := stage2_bad_u_prob_le Matrix.PosSemidef.one hZ hZ_bdd hB1 hM4 hz hB1_norm hgap
        w j hf1_le
      dsimp only [Sbad, q1u, Yof, t1, tDj, D0, Dj_fn, B1, p_bad_u, lowerStage2BadU, gap_β] at h ⊢
      rw [Matrix.map_one Complex.ofReal (by simp) (by simp), Matrix.mul_one] at h
      refine (show (μ j).real _ ≤ _ from h).trans_eq ?_; norm_num
    have hg2u_int : Integrable (fun u ↦ g2 (Function.update w j u)) (μ j) :=
      Integrable.of_bound (hg2_meas.comp (measurable_update_col w j)).aestronglyMeasurable
        D2_univ (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hg2_bdd _)
    let qH : (Fin p → ℝ) → ℂ := fun u ↦
      star (colVecC (Yof (Function.update w j u)) j) ⬝ᵥ
        ((D0ᴴ * D0) *ᵥ colVecC (Yof (Function.update w j u)) j)
    have hqH_int : Integrable qH (μ j) := by
      set Tℂ := (CFC.sqrt B1).map Complex.ofReal
      set AH := ((n : ℂ)⁻¹) • (Tℂ * (D0ᴴ * D0) * Tℂ)
      have hcol_bdd := ae_forall_abs_le_map_col hZ hZ_bdd j
      refine Integrable.of_bound
        (measurable_quadForm_scaled B1 w j (D0ᴴ * D0)).aestronglyMeasurable
        (‖AH‖ * ((p : ℝ) * B_ent ^ 2)) (hcol_bdd.mono fun u hu ↦ ?_)
      dsimp only [qH]; rw [quadForm_colVecC_scaledSqrtMul_eq B1 w j u (D0ᴴ * D0)]
      refine (norm_quadForm_le_l2_opNorm_mul_sum_sq AH _).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg AH))
      calc ∑ i : Fin p, ‖(u i : ℂ)‖ ^ 2
          ≤ ∑ _i : Fin p, B_ent ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hu i) 2
        _ = (p : ℝ) * B_ent ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hqH_re_nn (u : Fin p → ℝ) : 0 ≤ (qH u).re := by
      have hv : star (colVecC (Yof (Function.update w j u)) j) =
          colVecC (Yof (Function.update w j u)) j := by ext i; simp [colVecC_def]
      exact (norm_quadForm_gramRes_mul_le (zeroCol (Yof w) j) z 1 hv).2
    have hqH_re_int : ∫ u, (qH u).re ∂(μ j) ≤ F1_bd / (n : ℝ) := by
      have hre_eq : ∫ u, (qH u).re ∂(μ j) = (∫ u, qH u ∂(μ j)).re :=
        Complex.reCLM.integral_comp_comm hqH_int
      rw [hre_eq, integral_quadForm_scaled_eq_trace Matrix.PosSemidef.one hZ hZ_bdd w j
        (D0ᴴ * D0)]
      refine (Complex.re_le_norm _).trans ?_
      rw [show B1.map Complex.ofReal = 1 from Matrix.map_one Complex.ofReal (by simp) (by simp),
        Matrix.mul_one, norm_mul, norm_inv, Complex.norm_natCast]
      have htr_le : ‖(D0ᴴ * D0).trace‖ ≤ F1_bd := by
        calc ‖(D0ᴴ * D0).trace‖
            ≤ Real.sqrt (Matrix.frobeniusSqC D0ᴴ) * Real.sqrt (Matrix.frobeniusSqC D0) :=
              norm_trace_mul_le_sqrt_frobeniusSqC _ _
          _ = Matrix.frobeniusSqC D0 := by
              rw [frobeniusSqC_conjTranspose, Real.mul_self_sqrt (Matrix.frobeniusSqC_nonneg _)]
          _ ≤ F1_bd := hf1_le
      calc (n : ℝ)⁻¹ * ‖(D0ᴴ * D0).trace‖ ≤ (n : ℝ)⁻¹ * F1_bd :=
            mul_le_mul_of_nonneg_left htr_le (by positivity)
        _ = F1_bd / (n : ℝ) := by ring
    rw [coordExpect_def, ← integral_add_compl hSbad_meas hg2u_int, add_comm]
    refine add_le_add ?_ ?_
    · set c_t2 : ℝ := (n : ℝ)⁻¹ * 16
      have hpt (u : Fin p → ℝ) (hu : u ∈ Sbadᶜ) :
          g2 (Function.update w j u) ≤ c_t2 * (qH u).re := by
        have hq1_le : ‖q1u u - t1‖ ≤ gap_β / 2 := not_lt.mp hu
        have h1q_ge : gap_β / 2 ≤ ‖1 + q1u u‖ := by
          have htri := norm_sub_norm_le (1 + t1) (-(q1u u - t1))
          have heq : 1 + t1 - -(q1u u - t1) = 1 + q1u u := by ring
          rw [heq, norm_neg] at htri; linarith [hw2, hq1_le, htri]
        have hβ_bd : ‖looBeta (Yof (Function.update w j u)) j z‖ ≤ 4 := by
          rw [looBeta_def, norm_inv]
          calc ‖1 + q1u u‖⁻¹ ≤ (gap_β / 2)⁻¹ := inv_anti₀ (by positivity) h1q_ge
            _ = 4 := by dsimp only [gap_β]; norm_num
        have htr := trace_gramRes_sub_loo_mul (Yof (Function.update w j u)) j hz.ne'
          (1 : Matrix (Fin p) (Fin p) ℂ)
        rw [hzero_upd, Matrix.mul_one] at htr
        have hid : looBeta (Yof (Function.update w j u)) j z *
            (tDj (Function.update w j u) - tD (Function.update w j u)) =
            ((n : ℂ)⁻¹) * (looBeta (Yof (Function.update w j u)) j z) ^ 2 *
              (star (colVecC (Yof (Function.update w j u)) j) ⬝ᵥ
                ((D0 * 1 * D0) *ᵥ colVecC (Yof (Function.update w j u)) j)) := by
          dsimp only [tDj, tD]
          rw [hzero_upd, ← mul_sub, ← Matrix.trace_sub]
          have hneg : (D0 - gramRes (Yof (Function.update w j u)) z).trace =
              -(gramRes (Yof (Function.update w j u)) z - D0).trace := by
            rw [← Matrix.trace_neg, neg_sub]
          rw [hneg, htr]; ring
        have hv : star (colVecC (Yof (Function.update w j u)) j) =
            colVecC (Yof (Function.update w j u)) j := by ext i; simp [colVecC_def]
        have hsand := (norm_quadForm_gramRes_mul_le (zeroCol (Yof w) j) z
          (1 : Matrix (Fin p) (Fin p) ℂ) hv).1
        rw [norm_one, one_mul] at hsand
        dsimp only [g2]
        rw [hid, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
        calc (n : ℝ)⁻¹ * ‖looBeta (Yof (Function.update w j u)) j z‖ ^ 2 *
                ‖star (colVecC (Yof (Function.update w j u)) j) ⬝ᵥ
                  ((D0 * 1 * D0) *ᵥ colVecC (Yof (Function.update w j u)) j)‖
            ≤ (n : ℝ)⁻¹ * 4 ^ 2 * (qH u).re :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) hβ_bd 2) (by positivity))
                hsand (norm_nonneg _) (by positivity)
          _ = c_t2 * (qH u).re := by dsimp only [c_t2]; ring
      have hdom_int : Integrable (fun u ↦ c_t2 * (qH u).re) (μ j) := hqH_int.re.const_mul c_t2
      calc ∫ u in Sbadᶜ, g2 (Function.update w j u) ∂(μ j)
          ≤ ∫ u in Sbadᶜ, c_t2 * (qH u).re ∂(μ j) :=
            setIntegral_mono_on hg2u_int.integrableOn hdom_int.integrableOn hSbad_meas.compl hpt
        _ ≤ ∫ u, c_t2 * (qH u).re ∂(μ j) :=
            setIntegral_le_integral hdom_int (ae_of_all _ fun u ↦ mul_nonneg (by positivity)
              (hqH_re_nn u))
        _ = c_t2 * ∫ u, (qH u).re ∂(μ j) := integral_const_mul _ _
        _ ≤ c_t2 * (F1_bd / (n : ℝ)) := mul_le_mul_of_nonneg_left hqH_re_int (by positivity)
        _ = 16 * (F1_bd / (n : ℝ) ^ 2) := by dsimp only [c_t2]; ring
    · calc ∫ u in Sbad, g2 (Function.update w j u) ∂(μ j)
          ≤ ∫ _u in Sbad, D2_univ ∂(μ j) :=
            setIntegral_mono_on hg2u_int.integrableOn (integrableOn_const (measure_ne_top _ _))
              hSbad_meas fun u _ ↦ hg2_bdd _
        _ = D2_univ * (μ j).real Sbad := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ D2_univ * p_bad_u := mul_le_mul_of_nonneg_left hSbad_prob hD2_nn
  have hce_bd (w : Fin n → Fin p → ℝ) : coordExpect μ j g2 w ≤ D2_univ := by
    rw [coordExpect_def]
    have hint : Integrable (fun u ↦ g2 (Function.update w j u)) (μ j) :=
      Integrable.of_bound (hg2_meas.comp (measurable_update_col w j)).aestronglyMeasurable
        D2_univ (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hg2_bdd _)
    exact (integral_mono hint (integrable_const D2_univ) fun u ↦ hg2_bdd _).trans_eq (by simp)
  have hce_int : Integrable (coordExpect μ j g2) (Measure.pi μ) :=
    Integrable.of_bound (measurable_coordExpect μ j hg2_meas).aestronglyMeasurable D2_univ
      (ae_of_all _ fun w ↦ by
        have hnn : 0 ≤ coordExpect μ j g2 w := integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_of_nonneg hnn]; exact hce_bd w)
  have hbad_y_prob : (Measure.pi μ).real goodᶜ ≤ p₁ :=
    lowerStage2_bad_col_prob_le hZ hp₁_nn hStage1 j
  rw [← integral_add_compl hgood_meas hce_int]
  set G2 := 16 * (F1_bd / (n : ℝ) ^ 2) + D2_univ * p_bad_u
  have hG2_nn : 0 ≤ G2 := by dsimp only [G2]; positivity
  have hpi_le_one : (Measure.pi μ).real good ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hlin (a b c d : ℝ) : (a + b * c) * 1 + b * d = a + b * (c + d) := by ring
  calc (∫ w in good, coordExpect μ j g2 w ∂Measure.pi μ) +
        (∫ w in goodᶜ, coordExpect μ j g2 w ∂Measure.pi μ)
      ≤ (∫ _w in good, G2 ∂Measure.pi μ) + (∫ _w in goodᶜ, D2_univ ∂Measure.pi μ) :=
        add_le_add
          (setIntegral_mono_on hce_int.integrableOn (integrableOn_const (measure_ne_top _ _))
            hgood_meas hce_on_good)
          (setIntegral_mono_on hce_int.integrableOn (integrableOn_const (measure_ne_top _ _))
            hgood_meas.compl fun w _ ↦ hce_bd w)
    _ = G2 * (Measure.pi μ).real good + D2_univ * (Measure.pi μ).real goodᶜ := by
        rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_comm _ G2,
          mul_comm _ D2_univ]
    _ ≤ G2 * 1 + D2_univ * p₁ :=
        add_le_add (mul_le_mul_of_nonneg_left hpi_le_one hG2_nn)
          (mul_le_mul_of_nonneg_left hbad_y_prob hD2_nn)
    _ = 16 * (F1_bd / (n : ℝ) ^ 2) + D2_univ * (p_bad_u + p₁) :=
        hlin _ D2_univ p_bad_u p₁

/-! ### Section 2: Stage-2 Quadratic Residual `O(n⁻¹)` Bound -/

/-- Explicit `n`-independent constant for the Stage-2 lower-edge quadratic residual
`C_res2 * n⁻¹`. -/
def lowerStage2ResConst (M4 c_lo c_hi Z_max C_F1 C_pby C_V2 : ℝ) : ℝ :=
  let gap_β : ℝ := 1 / 2
  let C_pbu := ((2 : ℝ) ^ 64 * quadMomentConst 6 * M4 ^ 64 *
    ((1 ^ 2 * C_F1) ^ 64 + (16 * 1) ^ 126 * (1 ^ 2 * C_F1))) / (gap_β / 2) ^ 128
  let C_D1 := (Z_max + gap_β⁻¹) * (17 * c_hi)
  let C_D2 := Z_max
  (1 / c_lo) *
    (32 * quadMomentConst 0 * M4 * C_F1 +
      16 * C_F1 +
      (C_D1 + C_D2) * (C_pbu + C_pby) +
      Z_max * C_V2)

theorem lowerStage2ResConst_nonneg {M4 c_lo c_hi Z_max C_F1 C_pby C_V2 : ℝ}
    (hM4 : 0 ≤ M4) (hclo : 0 < c_lo) (hchi : 0 ≤ c_hi) (hZ : 0 ≤ Z_max)
    (hCF1 : 0 ≤ C_F1) (hCpby : 0 ≤ C_pby) (hCV2 : 0 ≤ C_V2) :
    0 ≤ lowerStage2ResConst M4 c_lo c_hi Z_max C_F1 C_pby C_V2 := by
  have hq0 := (quadMomentConst_pos 0).le
  have hq6 := (quadMomentConst_pos 6).le
  have hM4_0 : 0 ≤ M4 := hM4
  dsimp only [lowerStage2ResConst]
  have hm1 : 0 ≤ 32 * quadMomentConst 0 * M4 * C_F1 :=
    mul_nonneg (mul_nonneg (by positivity) hM4_0) hCF1
  have hm64 : 0 ≤ M4 ^ 64 := pow_nonneg hM4_0 64
  positivity

/-- **Pointwise Stage-2 lower-edge quadratic residual bound**: along `v ≥ n^(-1/12)`,
`‖(sbar - m₀) * (y z (sbar + m₀) + (z + y - 1))‖ ≤ lowerStage2ResConst ... * n⁻¹`. -/
theorem lowerStage2_quad_residual_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)] {M4 : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ 4 * (n : ℝ) ^ ((11 : ℝ) / 40)) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) (hv_lb : (n : ℝ) ^ (-(1 : ℝ) / 12) ≤ z.im)
    {c_lo c_hi Z_max a₁ δ_gap N₁ p₁ C_F1 C_pby C_V2 : ℝ}
    (hclo_pos : 0 < c_lo) (hclo : c_lo ≤ (p : ℝ) / (n : ℝ)) (hchi : (p : ℝ) / (n : ℝ) ≤ c_hi)
    (hz_le : ‖z‖ ≤ Z_max) (hδ : 0 < δ_gap) (hre : z.re ≤ a₁ - δ_gap)
    (hN₁ : 0 ≤ N₁) (hp₁_nn : 0 ≤ p₁) (hCF1 : 0 ≤ C_F1) (hCpby : 0 ≤ C_pby) (hCV2 : 0 ≤ C_V2)
    (hN_small : (N₁ + 1) / ((n : ℝ) * z.im) ≤ 1 / 2)
    (hF1_le : (p : ℝ) / δ_gap ^ 2 + (N₁ + 1) / z.im ^ 2 ≤ C_F1 * (n : ℝ))
    (hpby_le : p₁ ≤ C_pby * (n : ℝ) ^ (-(50 : ℝ)))
    (hStage1 : P {ω | N₁ < (eigCountLt
        (Matrix.isHermitian_sampleCovariance (Z ω)) a₁ : ℝ)} ≤ ENNReal.ofReal p₁)
    (htD_L2 : ∫ ω, ‖((n : ℂ)⁻¹) * (gramRes (scaledSqrtMul 1 (Z ω)) z).trace -
        ∫ ω', ((n : ℂ)⁻¹) * (gramRes (scaledSqrtMul 1 (Z ω')) z).trace ∂P‖ ^ 2 ∂P ≤
      C_V2 * (n : ℝ) ^ (-(2 : ℝ))) :
    let s : Ω → ℂ := fun ω ↦
      resolventTransform ((Matrix.sampleCovariance (Z ω)).spectralMeasure
        (Matrix.isHermitian_sampleCovariance (Z ω)) : Measure ℝ) z
    let sbar : ℂ := ∫ ω, s ω ∂P
    let y : ℝ≥0 := ⟨(p : ℝ) / (n : ℝ), by positivity⟩
    let m₀ : ℂ := resolventTransform (TauCeti.Probability.marchenkoPastur y) z
    ‖(sbar - m₀) * ((y : ℂ) * z * (sbar + m₀) + (z + (y : ℂ) - 1))‖ ≤
      lowerStage2ResConst M4 c_lo c_hi Z_max C_F1 C_pby C_V2 * (n : ℝ)⁻¹ := by
  intro s sbar y m₀
  have hp_posN : 0 < p := Fin.pos_iff_nonempty.mpr ‹_›
  have hn_posN : 0 < n := Fin.pos_iff_nonempty.mpr ‹_›
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_posN
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_posN
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_posN.ne'
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_posN.ne'
  have hZ_nn : 0 ≤ Z_max := (norm_nonneg z).trans hz_le
  have hchi_nn : 0 ≤ c_hi := (by positivity : 0 ≤ (p : ℝ) / (n : ℝ)).trans hchi
  set B_ent : ℝ := 4 * (n : ℝ) ^ ((11 : ℝ) / 40)
  have hB1 : 1 ≤ B_ent := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((11 : ℝ) / 40) := Real.one_le_rpow hn1 (by norm_num)
    dsimp only [B_ent]; linarith only [h1]
  set gap_β : ℝ := 1 / 2
  set F1_bd : ℝ := (p : ℝ) / δ_gap ^ 2 + (N₁ + 1) / z.im ^ 2
  have hF1_nn : 0 ≤ F1_bd := by positivity
  have hF1_div : F1_bd / (n : ℝ) ^ 2 ≤ C_F1 * (n : ℝ)⁻¹ := by
    calc F1_bd / (n : ℝ) ^ 2 ≤ (C_F1 * (n : ℝ)) / (n : ℝ) ^ 2 := by gcongr
      _ = C_F1 * (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
  set p_bad_u : ℝ := lowerStage2BadU p n M4 B_ent δ_gap N₁ z.im
  have hpbu_nn : 0 ≤ p_bad_u :=
    lowerStage2BadU_nonneg p n (by linarith) (by linarith) hN₁ hz.le
  set C_pbu : ℝ := ((2 : ℝ) ^ 64 * quadMomentConst 6 * M4 ^ 64 *
    ((1 ^ 2 * C_F1) ^ 64 + (16 * 1) ^ 126 * (1 ^ 2 * C_F1))) / (gap_β / 2) ^ 128
  have hCpbu_nn : 0 ≤ C_pbu := by
    have := (quadMomentConst_pos 6).le; dsimp only [C_pbu]; positivity
  have hvinv : z.im⁻¹ ≤ (n : ℝ) ^ ((1 : ℝ) / 12) := by
    calc z.im⁻¹ ≤ ((n : ℝ) ^ (-(1 : ℝ) / 12))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hv_lb
      _ = (n : ℝ) ^ ((1 : ℝ) / 12) := by rw [← Real.rpow_neg hn_pos.le]; congr 1; norm_num
  have hpbu_le : p_bad_u ≤ C_pbu * (n : ℝ) ^ (-(47 : ℝ)) := by
    have hF1_rpow : F1_bd / (n : ℝ) ^ 2 ≤ (1 ^ 2 * C_F1) * (n : ℝ) ^ (-(1 : ℝ)) := by
      simpa [Real.rpow_neg_one] using hF1_div
    have ht1 : (F1_bd / (n : ℝ) ^ 2) ^ 64 ≤
        (1 ^ 2 * C_F1) ^ 64 * (n : ℝ) ^ (-(47 : ℝ)) := by
      have h1 := pow_le_pow_left₀ (by positivity) hF1_rpow 64
      rw [mul_pow (1 ^ 2 * C_F1), ← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ))) 64,
        ← Real.rpow_mul hn_pos.le] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by positivity))
    have hbu1 : B_ent ^ 2 * (1 / ((n : ℝ) * z.im)) ≤ (16 * 1) * (n : ℝ) ^ (-(11 : ℝ) / 30) := by
      have hBsq : B_ent ^ 2 = 16 * (n : ℝ) ^ ((11 : ℝ) / 20) := by
        dsimp only [B_ent]
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((11 : ℝ) / 40)) 2, ← Real.rpow_mul hn_pos.le]
        norm_num
      rw [hBsq, one_div, mul_inv]
      calc 16 * (n : ℝ) ^ ((11 : ℝ) / 20) * ((n : ℝ)⁻¹ * z.im⁻¹)
          ≤ 16 * (n : ℝ) ^ ((11 : ℝ) / 20) * ((n : ℝ)⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 12)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvinv (by positivity))
              (by positivity)
        _ = (16 * 1) * ((n : ℝ) ^ ((11 : ℝ) / 20) *
              ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 12))) := by
            rw [Real.rpow_neg_one]; ring
        _ = (16 * 1) * (n : ℝ) ^ (-(11 : ℝ) / 30) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 2; norm_num
    have ht2 : B_ent ^ (2 * 2 ^ (6 + 1) - 4) * (1 / ((n : ℝ) * z.im)) ^ (2 ^ (6 + 1) - 2) *
          (F1_bd / (n : ℝ) ^ 2) ≤
        (16 * 1) ^ 126 * (1 ^ 2 * C_F1) * (n : ℝ) ^ (-(47 : ℝ)) := by
      rw [show 2 * 2 ^ (6 + 1) - 4 = 2 * 126 by norm_num,
        show 2 ^ (6 + 1) - 2 = 126 by norm_num, pow_mul, ← mul_pow]
      have h1 : (B_ent ^ 2 * (1 / ((n : ℝ) * z.im))) ^ 126 ≤
          (16 * 1) ^ 126 * (n : ℝ) ^ (-(231 : ℝ) / 5) := by
        have h := pow_le_pow_left₀ (by positivity) hbu1 126
        rw [mul_pow (16 * 1), ← Real.rpow_natCast ((n : ℝ) ^ (-(11 : ℝ) / 30)) 126,
          ← Real.rpow_mul hn_pos.le] at h
        exact h.trans_eq (by congr 2; norm_num)
      calc (B_ent ^ 2 * (1 / ((n : ℝ) * z.im))) ^ 126 * (F1_bd / (n : ℝ) ^ 2)
          ≤ ((16 * 1) ^ 126 * (n : ℝ) ^ (-(231 : ℝ) / 5)) *
              ((1 ^ 2 * C_F1) * (n : ℝ) ^ (-(1 : ℝ))) :=
            mul_le_mul h1 hF1_rpow (by positivity) (by positivity)
        _ = (16 * 1) ^ 126 * (1 ^ 2 * C_F1) *
              ((n : ℝ) ^ (-(231 : ℝ) / 5) * (n : ℝ) ^ (-(1 : ℝ))) := by rw [mul_mul_mul_comm]
        _ = (16 * 1) ^ 126 * (1 ^ 2 * C_F1) * (n : ℝ) ^ (-(236 : ℝ) / 5) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
        _ ≤ (16 * 1) ^ 126 * (1 ^ 2 * C_F1) * (n : ℝ) ^ (-(47 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
              (by positivity)
    have hq6 := (quadMomentConst_pos 6).le
    have hsum := (add_le_add ht1 ht2).trans_eq (add_mul _ _ _).symm
    dsimp only [p_bad_u, lowerStage2BadU, C_pbu, gap_β]
    have hmul_div (a b c d : ℝ) : (a * (b * c)) / d = (a * b) / d * c := by ring
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity))
      (by positivity)).trans_eq (hmul_div _ _ _ _)
  let Yof : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin n) ℝ :=
    fun Y ↦ scaledSqrtMul (1 : Matrix (Fin p) (Fin p) ℝ) (matrixOfCols Y)
  let cols : Ω → Fin n → Fin p → ℝ := fun ω j i ↦ Z ω i j
  let tD : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦ ((n : ℂ)⁻¹) * (gramRes (Yof Y) z).trace
  let tDj : Fin n → (Fin n → Fin p → ℝ) → ℂ :=
    fun j Y ↦ ((n : ℂ)⁻¹) * (gramRes (zeroCol (Yof Y) j) z).trace
  let qj : Fin n → (Fin n → Fin p → ℝ) → ℂ := fun j Y ↦ looQuad (Yof Y) j z
  obtain ⟨hs_eq, _, hmaster⟩ := isotropic_stieltjes_quad_master hZ hZ_bdd hz
  rw [hmaster]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  set C_qR : ℝ := ((p : ℝ) * B_ent ^ 2 + (p : ℝ)) * (1 / ((n : ℝ) * z.im))
  set D1_univ : ℝ := (‖z‖ / z.im + gap_β⁻¹) * C_qR
  set D2_univ : ℝ := (‖z‖ / z.im) * (1 / ((n : ℝ) * z.im))
  have hp1_j (j : Fin n) :
      ‖∫ ω, looBeta (Yof (cols ω)) j z * (qj j (cols ω) - tDj j (cols ω)) ∂P‖ ≤
        32 * quadMomentConst 0 * M4 * (F1_bd / (n : ℝ) ^ 2) + D1_univ * (p_bad_u + p₁) :=
    lowerStage2_bias_term1_le hZ hZ_bdd hB1 hM4 hz hδ hre hN₁ hp₁_nn hN_small hStage1 j
  have hp2_j (j : Fin n) :
      ‖∫ ω, looBeta (Yof (cols ω)) j z * (tDj j (cols ω) - tD (cols ω)) ∂P‖ ≤
        16 * (F1_bd / (n : ℝ) ^ 2) + D2_univ * (p_bad_u + p₁) :=
    lowerStage2_bias_term2_le hZ hZ_bdd hB1 hM4 hz hδ hre hN₁ hp₁_nn hN_small hStage1 j
  have hp3 :
      ‖z * ∫ ω, (s ω - sbar) * (tD (cols ω) - ∫ ω', tD (cols ω') ∂P) ∂P‖ ≤
        (1 / c_lo) * (Z_max * C_V2) * (n : ℝ)⁻¹ := by
    have hs_tD (ω : Ω) : s ω = ((n : ℂ) / (p : ℂ)) * tD (cols ω) := by
      have h1 : s ω = ((p : ℂ)⁻¹) * (gramRes (Yof (cols ω)) z).trace := hs_eq ω
      rw [h1]; dsimp only [tD]; field_simp [hp_ne, hn_ne]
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
    have hnp : (n : ℝ) / (p : ℝ) ≤ 1 / c_lo := by
      have h1 : (n : ℝ) / (p : ℝ) = ((p : ℝ) / (n : ℝ))⁻¹ := (inv_div _ _).symm
      rw [h1, one_div]; exact inv_anti₀ hclo_pos hclo
    have htD_rew : ∀ ω, tD (cols ω) = ((n : ℂ)⁻¹) * (gramRes (scaledSqrtMul 1 (Z ω)) z).trace :=
      fun ω ↦ by simp [tD, Yof, cols]
    have hint_sq : ‖∫ ω, (tD (cols ω) - ∫ ω', tD (cols ω') ∂P) *
        (tD (cols ω) - ∫ ω', tD (cols ω') ∂P) ∂P‖ ≤ C_V2 * (n : ℝ)⁻¹ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have heq_n : (fun ω ↦ ‖(tD (cols ω) - ∫ ω', tD (cols ω') ∂P) *
          (tD (cols ω) - ∫ ω', tD (cols ω') ∂P)‖) =
          fun ω ↦ ‖(n : ℂ)⁻¹ * (gramRes (scaledSqrtMul 1 (Z ω)) z).trace -
            ∫ ω', (n : ℂ)⁻¹ * (gramRes (scaledSqrtMul 1 (Z ω')) z).trace ∂P‖ ^ 2 := by
        ext ω; rw [norm_mul, ← sq]; simp_rw [htD_rew]
      rw [heq_n]
      refine htD_L2.trans ?_
      rw [← Real.rpow_neg_one (n : ℝ)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) hCV2
    calc ‖z‖ * ((n : ℝ) / (p : ℝ) * ‖∫ ω, (tD (cols ω) - ∫ ω', tD (cols ω') ∂P) *
            (tD (cols ω) - ∫ ω', tD (cols ω') ∂P) ∂P‖)
        ≤ Z_max * ((1 / c_lo) * (C_V2 * (n : ℝ)⁻¹)) :=
          mul_le_mul hz_le (mul_le_mul hnp hint_sq (norm_nonneg _) (by positivity))
            (by positivity) hZ_nn
      _ = (1 / c_lo) * (Z_max * C_V2) * (n : ℝ)⁻¹ := by ring
  have hp_le : (p : ℝ) ≤ c_hi * (n : ℝ) := (div_le_iff₀ hn_pos).mp hchi
  have hCqR_le : C_qR ≤ (17 * c_hi) * (n : ℝ) ^ (1 : ℝ) := by
    have hBsq : B_ent ^ 2 = 16 * (n : ℝ) ^ ((11 : ℝ) / 20) := by
      dsimp only [B_ent]
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((11 : ℝ) / 40)) 2, ← Real.rpow_mul hn_pos.le]
      norm_num
    have h1 : (p : ℝ) * B_ent ^ 2 + (p : ℝ) ≤ 17 * c_hi * (n : ℝ) ^ ((31 : ℝ) / 20) := by
      have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((11 : ℝ) / 20) := Real.one_le_rpow hn1 (by norm_num)
      calc (p : ℝ) * B_ent ^ 2 + (p : ℝ)
          = (p : ℝ) * (16 * (n : ℝ) ^ ((11 : ℝ) / 20) + 1) := by rw [hBsq]; ring
        _ ≤ (c_hi * (n : ℝ)) * (17 * (n : ℝ) ^ ((11 : ℝ) / 20)) :=
            mul_le_mul hp_le (by linarith only [hge1]) (by positivity) (by positivity)
        _ = 17 * c_hi * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((11 : ℝ) / 20)) := by
            rw [Real.rpow_one]; ring
        _ = 17 * c_hi * (n : ℝ) ^ ((31 : ℝ) / 20) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
    have h2 : 1 / ((n : ℝ) * z.im) ≤ (n : ℝ) ^ (-(11 : ℝ) / 12) := by
      rw [one_div, mul_inv]
      calc (n : ℝ)⁻¹ * z.im⁻¹ ≤ (n : ℝ)⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 12) :=
            mul_le_mul_of_nonneg_left hvinv (by positivity)
        _ = (n : ℝ) ^ (-(11 : ℝ) / 12) := by
            rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; congr 1; norm_num
    calc C_qR ≤ (17 * c_hi * (n : ℝ) ^ ((31 : ℝ) / 20)) * (n : ℝ) ^ (-(11 : ℝ) / 12) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (17 * c_hi) * ((n : ℝ) ^ ((31 : ℝ) / 20) * (n : ℝ) ^ (-(11 : ℝ) / 12)) := by ring
      _ = (17 * c_hi) * (n : ℝ) ^ ((19 : ℝ) / 30) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num
      _ ≤ (17 * c_hi) * (n : ℝ) ^ (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
            (by positivity)
  have hD1_le : D1_univ ≤ ((Z_max + gap_β⁻¹) * (17 * c_hi)) * (n : ℝ) ^ (2 : ℝ) := by
    have h1 : ‖z‖ / z.im + gap_β⁻¹ ≤ (Z_max + gap_β⁻¹) * (n : ℝ) ^ (1 : ℝ) := by
      have hvinv1 : z.im⁻¹ ≤ (n : ℝ) ^ (1 : ℝ) :=
        hvinv.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
      have h1le : (1 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by simpa using hn1
      calc ‖z‖ / z.im + gap_β⁻¹ = ‖z‖ * z.im⁻¹ + gap_β⁻¹ * 1 := by rw [div_eq_mul_inv, mul_one]
        _ ≤ Z_max * (n : ℝ) ^ (1 : ℝ) + gap_β⁻¹ * (n : ℝ) ^ (1 : ℝ) :=
            add_le_add (mul_le_mul hz_le hvinv1 (by positivity) hZ_nn)
              (mul_le_mul_of_nonneg_left h1le (by positivity))
        _ = (Z_max + gap_β⁻¹) * (n : ℝ) ^ (1 : ℝ) := (add_mul _ _ _).symm
    calc D1_univ ≤ ((Z_max + gap_β⁻¹) * (n : ℝ) ^ (1 : ℝ)) *
            ((17 * c_hi) * (n : ℝ) ^ (1 : ℝ)) :=
          mul_le_mul h1 hCqR_le (by positivity) (by positivity)
      _ = ((Z_max + gap_β⁻¹) * (17 * c_hi)) *
            ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 : ℝ)) := by rw [mul_mul_mul_comm]
      _ = ((Z_max + gap_β⁻¹) * (17 * c_hi)) * (n : ℝ) ^ (2 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num
  have hD2_le : D2_univ ≤ Z_max * (n : ℝ) ^ (2 : ℝ) := by
    have h1 : ‖z‖ / z.im ≤ Z_max * (n : ℝ) ^ ((1 : ℝ) / 12) := by
      rw [div_eq_mul_inv]; exact mul_le_mul hz_le hvinv (by positivity) hZ_nn
    have h2 : 1 / ((n : ℝ) * z.im) ≤ (n : ℝ) ^ (-(11 : ℝ) / 12) := by
      rw [one_div, mul_inv]
      calc (n : ℝ)⁻¹ * z.im⁻¹ ≤ (n : ℝ)⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 12) :=
            mul_le_mul_of_nonneg_left hvinv (by positivity)
        _ = (n : ℝ) ^ (-(11 : ℝ) / 12) := by
            rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; congr 1; norm_num
    calc D2_univ ≤ (Z_max * (n : ℝ) ^ ((1 : ℝ) / 12)) * (n : ℝ) ^ (-(11 : ℝ) / 12) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = Z_max * ((n : ℝ) ^ ((1 : ℝ) / 12) * (n : ℝ) ^ (-(11 : ℝ) / 12)) := by ring
      _ = Z_max * (n : ℝ) ^ (-(5 : ℝ) / 6) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num
      _ ≤ Z_max * (n : ℝ) ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) hZ_nn
  have hp_sum : p_bad_u + p₁ ≤ (C_pbu + C_pby) * (n : ℝ) ^ (-(47 : ℝ)) := by
    have hpby47 : p₁ ≤ C_pby * (n : ℝ) ^ (-(47 : ℝ)) :=
      hpby_le.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) hCpby)
    exact (add_le_add hpbu_le hpby47).trans_eq (add_mul _ _ _).symm
  have htail_le : D1_univ * (p_bad_u + p₁) + D2_univ * (p_bad_u + p₁) ≤
      (((Z_max + gap_β⁻¹) * (17 * c_hi) + Z_max) * (C_pbu + C_pby)) * (n : ℝ)⁻¹ := by
    have hD12 := (add_le_add hD1_le hD2_le).trans_eq (add_mul _ _ _).symm
    calc D1_univ * (p_bad_u + p₁) + D2_univ * (p_bad_u + p₁)
        = (D1_univ + D2_univ) * (p_bad_u + p₁) := (add_mul _ _ _).symm
      _ ≤ (((Z_max + gap_β⁻¹) * (17 * c_hi) + Z_max) * (n : ℝ) ^ (2 : ℝ)) *
            ((C_pbu + C_pby) * (n : ℝ) ^ (-(47 : ℝ))) :=
          mul_le_mul hD12 hp_sum (add_nonneg hpbu_nn hp₁_nn) (by positivity)
      _ = (((Z_max + gap_β⁻¹) * (17 * c_hi) + Z_max) * (C_pbu + C_pby)) *
            ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(47 : ℝ))) := by rw [mul_mul_mul_comm]
      _ = (((Z_max + gap_β⁻¹) * (17 * c_hi) + Z_max) * (C_pbu + C_pby)) *
            (n : ℝ) ^ (-(45 : ℝ)) := by rw [← Real.rpow_add hn_pos]; congr 2; norm_num
      _ ≤ (((Z_max + gap_β⁻¹) * (17 * c_hi) + Z_max) * (C_pbu + C_pby)) * (n : ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one (n : ℝ)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
            (by positivity)
  have hnp : (n : ℝ) / (p : ℝ) ≤ 1 / c_lo := by
    have h1 : (n : ℝ) / (p : ℝ) = ((p : ℝ) / (n : ℝ))⁻¹ := (inv_div _ _).symm
    rw [h1, one_div]; exact inv_anti₀ hclo_pos hclo
  have hsum1 : ‖((p : ℂ)⁻¹) * ∑ j : Fin n,
      ∫ ω, looBeta (Yof (cols ω)) j z * (qj j (cols ω) - tDj j (cols ω)) ∂P‖ ≤
      (1 / c_lo) * (32 * quadMomentConst 0 * M4 * (F1_bd / (n : ℝ) ^ 2) +
        D1_univ * (p_bad_u + p₁)) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ‖∑ j : Fin n,
        ∫ ω, looBeta (Yof (cols ω)) j z * (qj j (cols ω) - tDj j (cols ω)) ∂P‖ ≤
        (n : ℝ) * (32 * quadMomentConst 0 * M4 * (F1_bd / (n : ℝ) ^ 2) +
          D1_univ * (p_bad_u + p₁)) := by
      refine (norm_sum_le Finset.univ _).trans ?_
      exact (Finset.sum_le_sum fun j _ ↦ hp1_j j).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    have hnn : 0 ≤ 32 * quadMomentConst 0 * M4 * (F1_bd / (n : ℝ) ^ 2) +
        D1_univ * (p_bad_u + p₁) := by
      have := (quadMomentConst_pos 0).le
      dsimp only [D1_univ, C_qR]; positivity
    calc (p : ℝ)⁻¹ * ‖∑ j : Fin n,
            ∫ ω, looBeta (Yof (cols ω)) j z * (qj j (cols ω) - tDj j (cols ω)) ∂P‖
        ≤ (p : ℝ)⁻¹ * ((n : ℝ) * (32 * quadMomentConst 0 * M4 * (F1_bd / (n : ℝ) ^ 2) +
            D1_univ * (p_bad_u + p₁))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((n : ℝ) / (p : ℝ)) * (32 * quadMomentConst 0 * M4 * (F1_bd / (n : ℝ) ^ 2) +
            D1_univ * (p_bad_u + p₁)) := by ring
      _ ≤ (1 / c_lo) * (32 * quadMomentConst 0 * M4 * (F1_bd / (n : ℝ) ^ 2) +
            D1_univ * (p_bad_u + p₁)) := mul_le_mul_of_nonneg_right hnp hnn
  have hsum2 : ‖((p : ℂ)⁻¹) * ∑ j : Fin n,
      ∫ ω, looBeta (Yof (cols ω)) j z * (tDj j (cols ω) - tD (cols ω)) ∂P‖ ≤
      (1 / c_lo) * (16 * (F1_bd / (n : ℝ) ^ 2) + D2_univ * (p_bad_u + p₁)) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ‖∑ j : Fin n,
        ∫ ω, looBeta (Yof (cols ω)) j z * (tDj j (cols ω) - tD (cols ω)) ∂P‖ ≤
        (n : ℝ) * (16 * (F1_bd / (n : ℝ) ^ 2) + D2_univ * (p_bad_u + p₁)) := by
      refine (norm_sum_le Finset.univ _).trans ?_
      exact (Finset.sum_le_sum fun j _ ↦ hp2_j j).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    have hnn : 0 ≤ 16 * (F1_bd / (n : ℝ) ^ 2) + D2_univ * (p_bad_u + p₁) := by
      dsimp only [D2_univ]; positivity
    calc (p : ℝ)⁻¹ * ‖∑ j : Fin n,
            ∫ ω, looBeta (Yof (cols ω)) j z * (tDj j (cols ω) - tD (cols ω)) ∂P‖
        ≤ (p : ℝ)⁻¹ * ((n : ℝ) * (16 * (F1_bd / (n : ℝ) ^ 2) + D2_univ * (p_bad_u + p₁))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((n : ℝ) / (p : ℝ)) * (16 * (F1_bd / (n : ℝ) ^ 2) + D2_univ * (p_bad_u + p₁)) := by ring
      _ ≤ (1 / c_lo) * (16 * (F1_bd / (n : ℝ) ^ 2) + D2_univ * (p_bad_u + p₁)) :=
          mul_le_mul_of_nonneg_right hnp hnn
  have hq0_nn := (quadMomentConst_pos 0).le
  have hM4_0 : 0 ≤ M4 := by linarith
  have hm1 : 32 * quadMomentConst 0 * M4 * (F1_bd / (n : ℝ) ^ 2) ≤
      (32 * quadMomentConst 0 * M4 * C_F1) * (n : ℝ)⁻¹ :=
    (mul_le_mul_of_nonneg_left hF1_div
      (mul_nonneg (by positivity) hM4_0)).trans_eq (by ring)
  have hm2 : 16 * (F1_bd / (n : ℝ) ^ 2) ≤ (16 * C_F1) * (n : ℝ)⁻¹ :=
    (mul_le_mul_of_nonneg_left hF1_div (by positivity)).trans_eq (by ring)
  refine (add_le_add (add_le_add hsum1 hsum2) hp3).trans ?_
  have hcomb (c a b d e f : ℝ) :
      c * (a + b) + c * (d + e) + c * f * (n : ℝ)⁻¹ =
        c * ((a + d) + ((b + e) + f * (n : ℝ)⁻¹)) := by ring
  rw [hcomb]
  have hinner :
      (32 * quadMomentConst 0 * M4 * (F1_bd / (n : ℝ) ^ 2) + 16 * (F1_bd / (n : ℝ) ^ 2)) +
          ((D1_univ * (p_bad_u + p₁) + D2_univ * (p_bad_u + p₁)) +
            (Z_max * C_V2) * (n : ℝ)⁻¹) ≤
        (32 * quadMomentConst 0 * M4 * C_F1 + 16 * C_F1 +
          ((Z_max + gap_β⁻¹) * (17 * c_hi) + Z_max) * (C_pbu + C_pby) +
          Z_max * C_V2) * (n : ℝ)⁻¹ := by
    have hfac (a b c d r : ℝ) : (a * r + b * r) + (c * r + d * r) = (a + b + c + d) * r := by ring
    exact (add_le_add (add_le_add hm1 hm2) (add_le_add htail_le le_rfl)).trans_eq (hfac _ _ _ _ _)
  have hconst_eq :
      (1 / c_lo) *
          (32 * quadMomentConst 0 * M4 * C_F1 + 16 * C_F1 +
            ((Z_max + gap_β⁻¹) * (17 * c_hi) + Z_max) * (C_pbu + C_pby) +
            Z_max * C_V2) =
        lowerStage2ResConst M4 c_lo c_hi Z_max C_F1 C_pby C_V2 := rfl
  exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq
    ((mul_assoc (1 / c_lo) _ (n : ℝ)⁻¹).symm.trans (congrArg (· * (n : ℝ)⁻¹) hconst_eq))

end ProbabilityTheory
