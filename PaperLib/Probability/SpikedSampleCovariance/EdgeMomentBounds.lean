module

public import PaperLib.Probability.SpikedSampleCovariance.EdgeBetaBounds

/-!
# Stage-2 32nd-Moment Fluctuation Bounds at the Spectral Edge

This module proves the non-asymptotic Stage-2 32nd-moment fluctuation bound
`ProbabilityTheory.stage2_fluc_moment32_le` and its 2nd-moment corollary
`ProbabilityTheory.integral_sq_le_of_integral_pow32_le`, applying the leave-one-out complex
Burkholder–Rosenthal inequality (`m = 16`) with the clamped Stage-2 predictor
`G_j(Y) = n⁻¹ tr(D_j) - 1_{good_j} n⁻¹ (1 + tD_j)⁻¹ tD2_j`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-- Coordinate-expectation bound for `‖Δ j‖^r` (`r = 2 ^ (k_q + 1)`) on the good event `good j`. -/
private theorem stage2_good_coordExpect_pow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) {U a₁ δ_gap N₁ gap_β : ℝ}
    (hB_U : ‖B‖ ≤ U) (hδ : 0 < δ_gap) (hre : a₁ + δ_gap ≤ z.re)
    (hN₁ : 0 ≤ N₁) (hgap : 0 < gap_β)
    (j : Fin n) (y : Fin n → Fin p → ℝ)
    (hy1 : (eigCountGt (Matrix.isHermitian_anisotropicSampleCovariance B
      (matrixOfCols (Function.update y j 0))) a₁ : ℝ) ≤ N₁)
    (hy2 : gap_β ≤ ‖1 + ((n : ℂ)⁻¹) *
      (gramRes (zeroCol (scaledSqrtMul B (matrixOfCols y)) j) z * B.map Complex.ofReal).trace‖)
    (k_q : ℕ) :
    let μ : Fin n → Measure (Fin p → ℝ) := fun l ↦ P.map (fun ω i ↦ Z ω i l)
    let Yof : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin n) ℝ :=
      fun Y ↦ scaledSqrtMul B (matrixOfCols Y)
    let Dj : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℂ :=
      fun Y ↦ gramRes (zeroCol (Yof Y) j) z
    let tDj : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦ ((n : ℂ)⁻¹) * (Dj Y * B.map Complex.ofReal).trace
    let tD2j : (Fin n → Fin p → ℝ) → ℂ :=
      fun Y ↦ ((n : ℂ)⁻¹) * (Dj Y * Dj Y * B.map Complex.ofReal).trace
    let good : Set (Fin n → Fin p → ℝ) :=
      {Y | (eigCountGt (Matrix.isHermitian_anisotropicSampleCovariance B
          (matrixOfCols (Function.update Y j 0))) a₁ : ℝ) ≤ N₁} ∩
      {Y | gap_β ≤ ‖1 + tDj Y‖}
    let Δ : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦
      ((n : ℂ)⁻¹) * (gramRes (Yof Y) z).trace -
        (((n : ℂ)⁻¹) * (Dj Y).trace -
          good.indicator (fun Y ↦ ((n : ℂ)⁻¹) * (1 + tDj Y)⁻¹ * tD2j Y) Y)
    let F1_bd : ℝ := (p : ℝ) / δ_gap ^ 2 + N₁ / z.im ^ 2
    let F2_bd : ℝ := (p : ℝ) / δ_gap ^ 4 + N₁ / z.im ^ 4
    let T2_bd : ℝ := U * (F1_bd / (n : ℝ))
    let D_univ : ℝ := ((n : ℝ) * z.im)⁻¹ + T2_bd / ((n : ℝ) * gap_β)
    let q1_mom : ℕ → ℝ := fun k ↦
      let q := 2 ^ (k + 1)
      (2 : ℝ) ^ (2 ^ k) * quadMomentConst k * M4 ^ (2 ^ k) *
        ((U ^ 2 * F1_bd / (n : ℝ) ^ 2) ^ (2 ^ k) +
          B_ent ^ (2 * q - 4) * (U / ((n : ℝ) * z.im)) ^ (q - 2) *
            (U ^ 2 * F1_bd / (n : ℝ) ^ 2))
    let q2_mom : ℕ → ℝ := fun k ↦
      let q := 2 ^ (k + 1)
      (2 : ℝ) ^ (2 ^ k) * quadMomentConst k * M4 ^ (2 ^ k) *
        ((U ^ 2 * F2_bd / (n : ℝ) ^ 2) ^ (2 ^ k) +
          B_ent ^ (2 * q - 4) * (U / ((n : ℝ) * z.im ^ 2)) ^ (q - 2) *
            (U ^ 2 * F2_bd / (n : ℝ) ^ 2))
    let r := 2 ^ (k_q + 1)
    coordExpect μ j (fun Y ↦ ‖Δ Y‖ ^ r) y ≤
      (2 : ℝ) ^ (r - 1) * ((2 / ((n : ℝ) * gap_β)) ^ r * q2_mom k_q +
          (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ r * q1_mom k_q) +
        D_univ ^ r * (q1_mom 6 / (gap_β / 2) ^ 128) := by
  intro μ Yof Dj tDj tD2j good Δ F1_bd F2_bd T2_bd D_univ q1_mom q2_mom r
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hU_nn : 0 ≤ U := (norm_nonneg B).trans hB_U
  have hF1_nn : 0 ≤ F1_bd := by positivity
  have hT2_nn : 0 ≤ T2_bd := by positivity
  have hDu_nn : 0 ≤ D_univ := by positivity
  have hr1 : 1 ≤ r := Nat.one_le_pow _ _ (by norm_num)
  have hμj_prob : IsProbabilityMeasure (μ j) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (aemeasurable_cols_of_entries hZ.aemeasurable_entry j)
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨hf1, hf2, ht2⟩ := stage2_frobenius_on_good1 hz hB_U hδ hre j y hy1
  set D0 := Dj y
  set t1 := tDj y
  set t2 := tD2j y
  set Tℂ := (CFC.sqrt B).map Complex.ofReal
  set A2 := ((n : ℂ)⁻¹) • (Tℂ * (D0 * D0) * Tℂ)
  have hzero_upd (u : Fin p → ℝ) :
      zeroCol (Yof (Function.update y j u)) j = zeroCol (Yof y) j := by
    dsimp only [Yof]; rw [zeroCol_scaledSqrtMul_eq, zeroCol_scaledSqrtMul_eq, Function.update_idem]
  have hDj_upd (u : Fin p → ℝ) : Dj (Function.update y j u) = D0 := by
    dsimp only [Dj, D0]; rw [hzero_upd]
  have hA2_norm : ‖A2‖ ≤ U / ((n : ℝ) * z.im ^ 2) := by
    have h1 := (norm_and_frobeniusSqC_scaled_conj_le (n := n) hB hB_U (D0 * D0)).1
    have hD0 : ‖D0‖ ≤ z.im⁻¹ := by
      simpa [abs_of_pos hz] using l2_opNorm_gramRes_le (zeroCol (Yof y) j) hz.ne'
    have hD02 : ‖D0 * D0‖ ≤ (z.im ^ 2)⁻¹ := (Matrix.l2_opNorm_mul D0 D0).trans (by
      calc ‖D0‖ * ‖D0‖ ≤ z.im⁻¹ * z.im⁻¹ := mul_le_mul hD0 hD0 (norm_nonneg _) (by positivity)
        _ = (z.im ^ 2)⁻¹ := by rw [sq, mul_inv])
    calc ‖A2‖ ≤ U * ‖D0 * D0‖ / (n : ℝ) := h1
      _ ≤ U * (z.im ^ 2)⁻¹ / (n : ℝ) := by gcongr
      _ = U / ((n : ℝ) * z.im ^ 2) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have hA2_frob : Matrix.frobeniusSqC A2 ≤ U ^ 2 * F2_bd / (n : ℝ) ^ 2 :=
    (norm_and_frobeniusSqC_scaled_conj_le (n := n) hB hB_U (D0 * D0)).2.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf2 (sq_nonneg U)) (sq_nonneg _))
  let q1u : (Fin p → ℝ) → ℂ := fun u ↦ looQuad (Yof (Function.update y j u)) j z
  let q2u : (Fin p → ℝ) → ℂ := fun u ↦
    star (colVecC (Yof (Function.update y j u)) j) ⬝ᵥ
      ((D0 * D0) *ᵥ colVecC (Yof (Function.update y j u)) j)
  have hq1_eq (u : Fin p → ℝ) : q1u u = star (colVecC (Yof (Function.update y j u)) j) ⬝ᵥ
      (D0 *ᵥ colVecC (Yof (Function.update y j u)) j) := by
    simp only [q1u, looQuad_def, D0, Dj, hzero_upd]
  have hq1_fun : q1u = fun u ↦ star (colVecC (Yof (Function.update y j u)) j) ⬝ᵥ
      (D0 *ᵥ colVecC (Yof (Function.update y j u)) j) := funext hq1_eq
  have hq1_mom : ∫ u, ‖q1u u - t1‖ ^ r ∂(μ j) ≤ q1_mom k_q :=
    stage2_looQuad_moment_le hB hZ hZ_bdd hB1 hM4 hz hB_U y j hf1 k_q
  have hq2_mom : ∫ u, ‖q2u u - t2‖ ^ r ∂(μ j) ≤ q2_mom k_q := by
    refine (integral_norm_quadForm_scaled_sub_trace_pow_le hB hZ hZ_bdd hB1 hM4 y j k_q
      (D0 * D0)).trans ?_
    dsimp only [q2_mom]
    have hc_nn : 0 ≤ (2 : ℝ) ^ (2 ^ k_q) * quadMomentConst k_q * M4 ^ (2 ^ k_q) := by
      have hq := (quadMomentConst_pos k_q).le; positivity
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc_nn
    · exact pow_le_pow_left₀ (Matrix.frobeniusSqC_nonneg A2) hA2_frob _
    · refine mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg A2) hA2_norm _) (by positivity))
        hA2_frob (Matrix.frobeniusSqC_nonneg A2) (by positivity)
  have hq1_int : Integrable (fun u ↦ ‖q1u u - t1‖ ^ r) (μ j) := by
    rw [hq1_fun]
    exact integrable_norm_quadForm_scaled_sub_trace_pow B hZ hZ_bdd y j D0 r
  have hq2_int : Integrable (fun u ↦ ‖q2u u - t2‖ ^ r) (μ j) :=
    integrable_norm_quadForm_scaled_sub_trace_pow B hZ hZ_bdd y j (D0 * D0) r
  let Sbad : Set (Fin p → ℝ) := {u | gap_β / 2 < ‖q1u u - t1‖}
  have hSbad_meas : MeasurableSet Sbad := by
    have hm : Measurable q1u := by rw [hq1_fun]; exact measurable_quadForm_scaled B y j D0
    exact measurableSet_lt measurable_const (hm.sub measurable_const).norm
  have hSbad_prob : (μ j).real Sbad ≤ q1_mom 6 / (gap_β / 2) ^ 128 :=
    stage2_bad_u_prob_le hB hZ hZ_bdd hB1 hM4 hz hB_U hgap y j hf1
  have hmem_upd (u : Fin p → ℝ) : Function.update y j u ∈ good := by
    have h1 : tDj (Function.update y j u) = t1 := by dsimp only [tDj, t1]; rw [hDj_upd]
    exact ⟨by simpa only [Set.mem_ofPred_eq, Function.update_idem] using hy1,
      by simpa only [Set.mem_ofPred_eq, h1] using hy2⟩
  have hΔ_eq (u : Fin p → ℝ) : Δ (Function.update y j u) =
      -((n : ℂ)⁻¹) * looBeta (Yof (Function.update y j u)) j z * (q2u u - t2) -
      ((n : ℂ)⁻¹) * (looBeta (Yof (Function.update y j u)) j z - (1 + t1)⁻¹) * t2 := by
    have htr := trace_gramRes_sub_loo_mul (Yof (Function.update y j u)) j hz.ne' 1
    rw [Matrix.mul_one, Matrix.mul_one, hzero_upd] at htr
    have hFg : ((n : ℂ)⁻¹) * (gramRes (Yof (Function.update y j u)) z).trace -
        ((n : ℂ)⁻¹) * D0.trace =
        -((n : ℂ)⁻¹) * looBeta (Yof (Function.update y j u)) j z * q2u u := by
      dsimp only [q2u, D0, Dj]; rw [← mul_sub, ← Matrix.trace_sub, htr]; ring
    dsimp only [Δ]
    rw [Set.indicator_of_mem (hmem_upd u), hDj_upd]
    have h1 : tDj (Function.update y j u) = t1 := by dsimp only [tDj, t1]; rw [hDj_upd]
    have h2 : tD2j (Function.update y j u) = t2 := by dsimp only [tD2j, t2]; rw [hDj_upd]
    rw [h1, h2]
    linear_combination hFg
  have hΔ_univ (u : Fin p → ℝ) : ‖Δ (Function.update y j u)‖ ≤ D_univ := by
    have hrew : Δ (Function.update y j u) =
        ((n : ℂ)⁻¹) * ((gramRes (Yof (Function.update y j u)) z - D0) *
          (1 : Matrix (Fin p) (Fin p) ℂ)).trace +
        ((n : ℂ)⁻¹) * (1 + t1)⁻¹ * t2 := by
      dsimp only [Δ]
      rw [Set.indicator_of_mem (hmem_upd u), hDj_upd, Matrix.mul_one, Matrix.trace_sub]
      have h1 : tDj (Function.update y j u) = t1 := by dsimp only [tDj, t1]; rw [hDj_upd]
      have h2 : tD2j (Function.update y j u) = t2 := by dsimp only [tD2j, t2]; rw [hDj_upd]
      rw [h1, h2]; ring
    rw [hrew]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_inv, Complex.norm_natCast]
      have h1 := norm_trace_gramRes_sub_loo_mul_le (Yof (Function.update y j u)) j hz
        (1 : Matrix (Fin p) (Fin p) ℂ)
      rw [norm_one, hzero_upd] at h1
      calc (n : ℝ)⁻¹ * ‖((gramRes (Yof (Function.update y j u)) z - D0) * 1).trace‖
          ≤ (n : ℝ)⁻¹ * (1 / z.im) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((n : ℝ) * z.im)⁻¹ := by rw [one_div, ← mul_inv]
    · rw [norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_natCast]
      have hinv_le : ‖1 + t1‖⁻¹ ≤ gap_β⁻¹ := inv_anti₀ hgap hy2
      calc (n : ℝ)⁻¹ * ‖1 + t1‖⁻¹ * ‖t2‖
          ≤ (n : ℝ)⁻¹ * gap_β⁻¹ * T2_bd :=
            mul_le_mul (mul_le_mul_of_nonneg_left hinv_le (by positivity)) ht2
              (norm_nonneg _) (by positivity)
        _ = T2_bd / ((n : ℝ) * gap_β) := by ring
  have hΔ_good_u (u : Fin p → ℝ) (hu : u ∉ Sbad) :
      ‖Δ (Function.update y j u)‖ ≤
        (2 / ((n : ℝ) * gap_β)) * ‖q2u u - t2‖ +
          (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) * ‖q1u u - t1‖ := by
    have hq1_le : ‖q1u u - t1‖ ≤ gap_β / 2 := not_lt.mp hu
    have h1q_ge : gap_β / 2 ≤ ‖1 + q1u u‖ := by
      have htri := norm_sub_norm_le (1 + t1) (-(q1u u - t1))
      have heq : 1 + t1 - -(q1u u - t1) = 1 + q1u u := by ring
      rw [heq, norm_neg] at htri
      linarith [hy2, hq1_le, htri]
    have h1q_ne : 1 + q1u u ≠ 0 := norm_pos_iff.mp (by linarith)
    have h1t_ne : 1 + t1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hgap hy2)
    have hβ_bd : ‖looBeta (Yof (Function.update y j u)) j z‖ ≤ 2 / gap_β := by
      rw [looBeta_def, norm_inv]
      calc ‖1 + q1u u‖⁻¹ ≤ (gap_β / 2)⁻¹ := inv_anti₀ (by positivity) h1q_ge
        _ = 2 / gap_β := by rw [inv_div]
    have hβ_sub : looBeta (Yof (Function.update y j u)) j z - (1 + t1)⁻¹ =
        -looBeta (Yof (Function.update y j u)) j z * (1 + t1)⁻¹ * (q1u u - t1) := by
      rw [looBeta_def]
      change (1 + q1u u)⁻¹ - (1 + t1)⁻¹ = -(1 + q1u u)⁻¹ * (1 + t1)⁻¹ * (q1u u - t1)
      field_simp [h1q_ne, h1t_ne]; ring
    rw [hΔ_eq u, hβ_sub]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, norm_neg, norm_inv, Complex.norm_natCast]
      calc (n : ℝ)⁻¹ * ‖looBeta (Yof (Function.update y j u)) j z‖ * ‖q2u u - t2‖
          ≤ (n : ℝ)⁻¹ * (2 / gap_β) * ‖q2u u - t2‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hβ_bd (by positivity)) (norm_nonneg _)
        _ = (2 / ((n : ℝ) * gap_β)) * ‖q2u u - t2‖ := by ring
    · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_inv, norm_inv,
        Complex.norm_natCast]
      have h1t_inv : ‖1 + t1‖⁻¹ ≤ gap_β⁻¹ := inv_anti₀ hgap hy2
      calc (n : ℝ)⁻¹ * (‖looBeta (Yof (Function.update y j u)) j z‖ * ‖1 + t1‖⁻¹ *
              ‖q1u u - t1‖) * ‖t2‖
          ≤ (n : ℝ)⁻¹ * ((2 / gap_β) * gap_β⁻¹ * ‖q1u u - t1‖) * T2_bd := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul hβ_bd h1t_inv (by positivity) (by positivity)) (norm_nonneg _))
                (by positivity))
              ht2 (norm_nonneg _) (by positivity)
        _ = (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) * ‖q1u u - t1‖ := by
            rw [sq]; field_simp [hn_pos.ne', hgap.ne']
  have hΔ_int : Integrable (fun u ↦ ‖Δ (Function.update y j u)‖ ^ r) (μ j) := by
    have hm_F : Measurable (fun u ↦ ((n : ℂ)⁻¹) *
        (gramRes (Yof (Function.update y j u)) z).trace) := by
      have hrew : (fun u ↦ ((n : ℂ)⁻¹) * (gramRes (Yof (Function.update y j u)) z).trace) =
          (fun Y ↦ ((n : ℂ)⁻¹) *
            (gramRes (Yof Y) z * (1 : Matrix (Fin p) (Fin p) ℂ)).trace) ∘
            (fun u ↦ Function.update y j u) := by
        ext u; simp
      rw [hrew]
      exact (measurable_const.mul (measurable_trace_gramRes_mul B 1 z)).comp
        (measurable_update_col y j)
    have hm_Δ : Measurable (fun u ↦ Δ (Function.update y j u)) := by
      have hrew : (fun u ↦ Δ (Function.update y j u)) =
          fun u ↦ ((n : ℂ)⁻¹) * (gramRes (Yof (Function.update y j u)) z).trace -
            (((n : ℂ)⁻¹) * D0.trace - ((n : ℂ)⁻¹) * (1 + t1)⁻¹ * t2) := by
        ext u; dsimp only [Δ]
        rw [Set.indicator_of_mem (hmem_upd u), hDj_upd]
        have h1 : tDj (Function.update y j u) = t1 := by dsimp only [tDj, t1]; rw [hDj_upd]
        have h2 : tD2j (Function.update y j u) = t2 := by dsimp only [tD2j, t2]; rw [hDj_upd]
        rw [h1, h2]
      rw [hrew]; exact hm_F.sub measurable_const
    exact Integrable.of_bound (hm_Δ.norm.pow_const r).aestronglyMeasurable (D_univ ^ r)
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hΔ_univ u) r)
  have hsplit : coordExpect μ j (fun Y ↦ ‖Δ Y‖ ^ r) y =
      (∫ u in Sbadᶜ, ‖Δ (Function.update y j u)‖ ^ r ∂(μ j)) +
        (∫ u in Sbad, ‖Δ (Function.update y j u)‖ ^ r ∂(μ j)) := by
    rw [coordExpect_def, ← integral_add_compl hSbad_meas hΔ_int, add_comm]
  rw [hsplit]
  refine add_le_add ?_ ?_
  · set c2 : ℝ := 2 / ((n : ℝ) * gap_β)
    set c1 : ℝ := 2 * T2_bd / ((n : ℝ) * gap_β ^ 2)
    have hdom_int : Integrable (fun u ↦ (2 : ℝ) ^ (r - 1) *
        (c2 ^ r * ‖q2u u - t2‖ ^ r + c1 ^ r * ‖q1u u - t1‖ ^ r)) (μ j) :=
      (((hq2_int).const_mul (c2 ^ r)).add ((hq1_int).const_mul (c1 ^ r))).const_mul _
    have hpt (u : Fin p → ℝ) (hu : u ∈ Sbadᶜ) :
        ‖Δ (Function.update y j u)‖ ^ r ≤
          (2 : ℝ) ^ (r - 1) * (c2 ^ r * ‖q2u u - t2‖ ^ r + c1 ^ r * ‖q1u u - t1‖ ^ r) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hΔ_good_u u hu) r
      have h2 : (c2 * ‖q2u u - t2‖ + c1 * ‖q1u u - t1‖) ^ r ≤
          (2 : ℝ) ^ (r - 1) * ((c2 * ‖q2u u - t2‖) ^ r + (c1 * ‖q1u u - t1‖) ^ r) :=
        add_pow_le_two_pow_mul (by positivity) (by positivity) hr1
      rw [mul_pow, mul_pow] at h2; exact h1.trans h2
    calc ∫ u in Sbadᶜ, ‖Δ (Function.update y j u)‖ ^ r ∂(μ j)
        ≤ ∫ u in Sbadᶜ, (2 : ℝ) ^ (r - 1) *
            (c2 ^ r * ‖q2u u - t2‖ ^ r + c1 ^ r * ‖q1u u - t1‖ ^ r) ∂(μ j) :=
          setIntegral_mono_on hΔ_int.integrableOn hdom_int.integrableOn hSbad_meas.compl hpt
      _ ≤ ∫ u, (2 : ℝ) ^ (r - 1) *
            (c2 ^ r * ‖q2u u - t2‖ ^ r + c1 ^ r * ‖q1u u - t1‖ ^ r) ∂(μ j) :=
          setIntegral_le_integral hdom_int (ae_of_all _ fun _ ↦ by positivity)
      _ = (2 : ℝ) ^ (r - 1) * (c2 ^ r * (∫ u, ‖q2u u - t2‖ ^ r ∂(μ j)) +
            c1 ^ r * (∫ u, ‖q1u u - t1‖ ^ r ∂(μ j))) := by
          rw [integral_const_mul, integral_add (hq2_int.const_mul _) (hq1_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (2 : ℝ) ^ (r - 1) * (c2 ^ r * q2_mom k_q + c1 ^ r * q1_mom k_q) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hq2_mom (by positivity))
            (mul_le_mul_of_nonneg_left hq1_mom (by positivity))) (by positivity)
  · calc ∫ u in Sbad, ‖Δ (Function.update y j u)‖ ^ r ∂(μ j)
        ≤ ∫ _u in Sbad, D_univ ^ r ∂(μ j) :=
          setIntegral_mono_on hΔ_int.integrableOn (integrableOn_const (measure_ne_top _ _))
            hSbad_meas fun u _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hΔ_univ u) r
      _ = D_univ ^ r * (μ j).real Sbad := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ D_univ ^ r * (q1_mom 6 / (gap_β / 2) ^ 128) :=
          mul_le_mul_of_nonneg_left hSbad_prob (by positivity)

/-- **Non-asymptotic Stage-2 32nd-moment fluctuation bound**: applies the leave-one-out complex
Burkholder–Rosenthal inequality (`m = 16`) with the clamped Stage-2 predictor
`G_j(Y) = n⁻¹ tr(D_j) - 1_{good_j} n⁻¹ (1 + tD_j)⁻¹ tD2_j` to bound the 32nd central moment
`∫ ω, ‖m_n(ω) - E[m_n]‖ ^ 32 ∂P` in terms of the Stage-1 count bound `N₁`, tail `p₁`,
and denominator margin `gap_β`. -/
theorem stage2_fluc_moment32_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) {U a₁ δ_gap N₁ p₁ gap_β : ℝ}
    (hB_U : ‖B‖ ≤ U) (ha₁ : 0 < a₁) (hδ : 0 < δ_gap) (hre : a₁ + δ_gap ≤ z.re)
    (hN₁ : 0 ≤ N₁) (hp₁_nn : 0 ≤ p₁) (hgap : 0 < gap_β)
    (hStage1 : P {ω | N₁ < (eigCountGt
        (Matrix.isHermitian_anisotropicSampleCovariance B (Z ω)) a₁ : ℝ)} ≤
      ENNReal.ofReal p₁)
    (hmean_tD : 2 * gap_β ≤
      ‖1 + ((n : ℂ)⁻¹) *
        ∫ ω, (gramRes (scaledSqrtMul B (Z ω)) z * B.map Complex.ofReal).trace ∂P‖)
    (hstep_tD : U / ((n : ℝ) * z.im) ≤ gap_β / 2) :
    let m : Ω → ℂ := fun ω ↦ resolventTransform
      ((Matrix.companionSampleCovariance B (Z ω)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hB (Z ω)) : Measure ℝ) z
    let F1_bd : ℝ := (p : ℝ) / δ_gap ^ 2 + N₁ / z.im ^ 2
    let F2_bd : ℝ := (p : ℝ) / δ_gap ^ 4 + N₁ / z.im ^ 4
    let T2_bd : ℝ := U * (F1_bd / (n : ℝ))
    let D_univ : ℝ := ((n : ℝ) * z.im)⁻¹ + T2_bd / ((n : ℝ) * gap_β)
    let q1_mom : ℕ → ℝ := fun k_q ↦
      let q := 2 ^ (k_q + 1)
      (2 : ℝ) ^ (2 ^ k_q) * quadMomentConst k_q * M4 ^ (2 ^ k_q) *
        ((U ^ 2 * F1_bd / (n : ℝ) ^ 2) ^ (2 ^ k_q) +
          B_ent ^ (2 * q - 4) * (U / ((n : ℝ) * z.im)) ^ (q - 2) *
            (U ^ 2 * F1_bd / (n : ℝ) ^ 2))
    let q2_mom : ℕ → ℝ := fun k_q ↦
      let q := 2 ^ (k_q + 1)
      (2 : ℝ) ^ (2 ^ k_q) * quadMomentConst k_q * M4 ^ (2 ^ k_q) *
        ((U ^ 2 * F2_bd / (n : ℝ) ^ 2) ^ (2 ^ k_q) +
          B_ent ^ (2 * q - 4) * (U / ((n : ℝ) * z.im ^ 2)) ^ (q - 2) *
            (U ^ 2 * F2_bd / (n : ℝ) ^ 2))
    let p_bad_u : ℝ := q1_mom 6 / (gap_β / 2) ^ 128
    let M_good2 : ℝ :=
      2 * ((2 / ((n : ℝ) * gap_β)) ^ 2 * q2_mom 0 +
          (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 2 * q1_mom 0) +
        D_univ ^ 2 * p_bad_u
    let M_good32 : ℝ :=
      (2 : ℝ) ^ 31 * ((2 / ((n : ℝ) * gap_β)) ^ 32 * q2_mom 4 +
          (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 32 * q1_mom 4) +
        D_univ ^ 32 * p_bad_u
    let p_bad_y : ℝ :=
      p₁ + 4 * Real.exp (-(n : ℝ) * z.im ^ 2 * (gap_β / 2) ^ 2 / (4 * (U + 1) ^ 2))
    ∫ ω, ‖m ω - ∫ ω', m ω' ∂P‖ ^ 32 ∂P ≤
      (2 : ℝ) ^ 48 * burkholderEvenConst 16 *
        ((n : ℝ) ^ 16 * (M_good2 ^ 16 + D_univ ^ 32 * p_bad_y) +
          (n : ℝ) * (M_good32 + D_univ ^ 32 * p_bad_y)) := by
  intro m F1_bd F2_bd T2_bd D_univ q1_mom q2_mom p_bad_u M_good2 M_good32 p_bad_y
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hU_nn : 0 ≤ U := (norm_nonneg B).trans hB_U
  have hF1_nn : 0 ≤ F1_bd := by positivity
  have hT2_nn : 0 ≤ T2_bd := by positivity
  have hDu_nn : 0 ≤ D_univ := by positivity
  set Bℂ : Matrix (Fin p) (Fin p) ℂ := B.map Complex.ofReal
  let Ycols : Fin n → Ω → Fin p → ℝ := fun j ω i ↦ Z ω i j
  have hY_meas : ∀ j, AEMeasurable (Ycols j) P :=
    aemeasurable_cols_of_entries hZ.aemeasurable_entry
  have hY_indep : iIndepFun Ycols P :=
    iIndepFun_cols_of_iIndepFun_entries hZ.aemeasurable_entry hZ.iIndepFun
  let μ : Fin n → Measure (Fin p → ℝ) := fun j ↦ P.map (Ycols j)
  have hμ_prob : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦
    ⟨by rw [Measure.map_apply_of_aemeasurable (hY_meas j) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let Yof : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin n) ℝ :=
    fun Y ↦ scaledSqrtMul B (matrixOfCols Y)
  let F : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦ ((n : ℂ)⁻¹) * (gramRes (Yof Y) z).trace
  have hm_eq_F_add (ω : Ω) :
      m ω = F (fun j ↦ Ycols j ω) + ((n : ℂ)⁻¹) * (((p : ℂ) - (n : ℂ)) / z) := by
    dsimp only [m, F, Yof, Ycols]
    rw [matrixOfCols_cols, resolventTransform_companionSampleCovariance_eq_trace_compRes hB (Z ω)
      hz.ne']
    set Yω := scaledSqrtMul B (Z ω)
    have htr_diff := Matrix.trace_inv_conjTranspose_mul_self_sub_mul_conjTranspose_self
      (Yω.map Complex.ofReal) hz.ne'
    rw [← compRes_def, ← gramRes_def] at htr_diff
    have hsub : (compRes Yω z).trace = (gramRes Yω z).trace + ((p : ℂ) - (n : ℂ)) / z := by
      linear_combination htr_diff
    rw [hsub, mul_add]
  have hF_meas : Measurable F := by
    have hrew : F = fun Y ↦ ((n : ℂ)⁻¹) *
        (gramRes (Yof Y) z * (1 : Matrix (Fin p) (Fin p) ℂ)).trace := by
      ext Y; simp [F]
    rw [hrew]; exact measurable_const.mul (measurable_trace_gramRes_mul B 1 z)
  have hF_bdd : ∀ Y, ‖F Y‖ ≤ (p : ℝ) / ((n : ℝ) * z.im) := fun Y ↦ by
    dsimp only [F]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 := norm_trace_gramRes_mul_le (Yof Y) hz (1 : Matrix (Fin p) (Fin p) ℂ)
    rw [Matrix.mul_one, norm_one] at h1
    calc (n : ℝ)⁻¹ * ‖(gramRes (Yof Y) z).trace‖ ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (1 / z.im)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (p : ℝ) / ((n : ℝ) * z.im) := by ring
  have hF_int : Integrable (fun ω ↦ F (fun j ↦ Ycols j ω)) P :=
    Integrable.of_bound
      (hF_meas.comp_aemeasurable (aemeasurable_pi_iff.2 hY_meas)).aestronglyMeasurable
      ((p : ℝ) / ((n : ℝ) * z.im)) (ae_of_all _ fun ω ↦ hF_bdd _)
  have hdiff_eq (ω : Ω) :
      m ω - ∫ ω', m ω' ∂P = F (fun j ↦ Ycols j ω) - ∫ ω', F (fun j ↦ Ycols j ω') ∂P := by
    simp_rw [hm_eq_F_add]
    rw [integral_add hF_int (integrable_const _), integral_const, probReal_univ, one_smul]; ring
  simp_rw [hdiff_eq]
  let Dj : Fin n → (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℂ :=
    fun j Y ↦ gramRes (zeroCol (Yof Y) j) z
  let tDj : Fin n → (Fin n → Fin p → ℝ) → ℂ := fun j Y ↦ ((n : ℂ)⁻¹) * (Dj j Y * Bℂ).trace
  let tD2j : Fin n → (Fin n → Fin p → ℝ) → ℂ :=
    fun j Y ↦ ((n : ℂ)⁻¹) * (Dj j Y * Dj j Y * Bℂ).trace
  let good : Fin n → Set (Fin n → Fin p → ℝ) := fun j ↦
    {Y | (eigCountGt (Matrix.isHermitian_anisotropicSampleCovariance B
      (matrixOfCols (Function.update Y j 0))) a₁ : ℝ) ≤ N₁} ∩ {Y | gap_β ≤ ‖1 + tDj j Y‖}
  have htDj_meas (j : Fin n) : Measurable (tDj j) := by
    have hmat : Measurable (fun Y ↦ Dj j Y * Bℂ) :=
      (measurable_gramRes_zeroCol_matrixOfCols B j z).mul measurable_const
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hmat))
  have htD2j_meas (j : Fin n) : Measurable (tD2j j) := by
    have hDj := measurable_gramRes_zeroCol_matrixOfCols B j z
    have hmat : Measurable (fun Y ↦ Dj j Y * Dj j Y * Bℂ) := (hDj.mul hDj).mul measurable_const
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hmat))
  have hgood_meas (j : Fin n) : MeasurableSet (good j) :=
    (measurableSet_le (measurable_eigCountGt_zeroCol_anisotropic hB j ha₁) measurable_const).inter
      (measurableSet_le measurable_const (measurable_const.add (htDj_meas j)).norm)
  let G : Fin n → (Fin n → Fin p → ℝ) → ℂ := fun j Y ↦
    ((n : ℂ)⁻¹) * (Dj j Y).trace -
      (good j).indicator (fun Y ↦ ((n : ℂ)⁻¹) * (1 + tDj j Y)⁻¹ * tD2j j Y) Y
  have hDj_upd (j : Fin n) (Y : Fin n → Fin p → ℝ) (u : Fin p → ℝ) :
      Dj j (Function.update Y j u) = Dj j Y := by
    dsimp only [Dj, Yof]
    rw [zeroCol_scaledSqrtMul_eq, zeroCol_scaledSqrtMul_eq, Function.update_idem]
  have hG_indep (j : Fin n) (Y : Fin n → Fin p → ℝ) (u : Fin p → ℝ) :
      G j (Function.update Y j u) = G j Y := by
    dsimp only [G]
    have h1 : tDj j (Function.update Y j u) = tDj j Y := by dsimp only [tDj]; rw [hDj_upd]
    have h2 : tD2j j (Function.update Y j u) = tD2j j Y := by dsimp only [tD2j]; rw [hDj_upd]
    have hmem : Function.update Y j u ∈ good j ↔ Y ∈ good j := by
      simp only [good, Set.mem_inter_iff, Set.mem_ofPred_eq, Function.update_idem, h1]
    rw [hDj_upd]; congr 1
    by_cases hY : Y ∈ good j
    · rw [Set.indicator_of_mem (hmem.mpr hY), Set.indicator_of_mem hY, h1, h2]
    · rw [Set.indicator_of_notMem (mt hmem.mp hY), Set.indicator_of_notMem hY]
  have hG_meas (j : Fin n) : Measurable (G j) := by
    have htr : Measurable (fun Y ↦ ((n : ℂ)⁻¹) * (Dj j Y).trace) :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_pi_apply i).comp
          ((measurable_pi_apply i).comp (measurable_gramRes_zeroCol_matrixOfCols B j z)))
    have hcorr : Measurable (fun Y ↦ ((n : ℂ)⁻¹) * (1 + tDj j Y)⁻¹ * tD2j j Y) :=
      (measurable_const.mul (measurable_const.add (htDj_meas j)).inv).mul (htD2j_meas j)
    exact htr.sub (hcorr.indicator (hgood_meas j))
  have hind_bd (j : Fin n) (Y : Fin n → Fin p → ℝ) :
      ‖(good j).indicator (fun Y ↦ ((n : ℂ)⁻¹) * (1 + tDj j Y)⁻¹ * tD2j j Y) Y‖ ≤
        T2_bd / ((n : ℝ) * gap_β) := by
    by_cases hY : Y ∈ good j
    · rw [Set.indicator_of_mem hY, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_natCast]
      have ht2 := (stage2_frobenius_on_good1 hz hB_U hδ hre j Y hY.1).2.2
      have hinv_le : ‖1 + tDj j Y‖⁻¹ ≤ gap_β⁻¹ := inv_anti₀ hgap hY.2
      calc (n : ℝ)⁻¹ * ‖1 + tDj j Y‖⁻¹ * ‖tD2j j Y‖
          ≤ (n : ℝ)⁻¹ * gap_β⁻¹ * T2_bd :=
            mul_le_mul (mul_le_mul_of_nonneg_left hinv_le (by positivity)) ht2
              (norm_nonneg _) (by positivity)
        _ = T2_bd / ((n : ℝ) * gap_β) := by ring
    · rw [Set.indicator_of_notMem hY, norm_zero]; positivity
  have hG_bdd :
      ∀ j Y, ‖G j Y‖ ≤ (p : ℝ) / ((n : ℝ) * z.im) + T2_bd / ((n : ℝ) * gap_β) := fun j Y ↦ by
    dsimp only [G]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hind_bd j Y))
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 := norm_trace_gramRes_mul_le (zeroCol (Yof Y) j) hz (1 : Matrix (Fin p) (Fin p) ℂ)
    rw [Matrix.mul_one, norm_one] at h1
    calc (n : ℝ)⁻¹ * ‖(Dj j Y).trace‖ ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (1 / z.im)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (p : ℝ) / ((n : ℝ) * z.im) := by ring
  let Δ : Fin n → (Fin n → Fin p → ℝ) → ℂ := fun j Y ↦ F Y - G j Y
  have hΔ_univ (j : Fin n) (Y : Fin n → Fin p → ℝ) : ‖Δ j Y‖ ≤ D_univ := by
    have hrew : Δ j Y =
        ((n : ℂ)⁻¹) * ((gramRes (Yof Y) z - Dj j Y) * (1 : Matrix (Fin p) (Fin p) ℂ)).trace +
        (good j).indicator (fun Y ↦ ((n : ℂ)⁻¹) * (1 + tDj j Y)⁻¹ * tD2j j Y) Y := by
      dsimp only [Δ, F, G]; rw [Matrix.mul_one, Matrix.trace_sub]; ring
    rw [hrew]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hind_bd j Y))
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 := norm_trace_gramRes_sub_loo_mul_le (Yof Y) j hz (1 : Matrix (Fin p) (Fin p) ℂ)
    rw [norm_one] at h1
    calc (n : ℝ)⁻¹ * ‖((gramRes (Yof Y) z - Dj j Y) * 1).trace‖
        ≤ (n : ℝ)⁻¹ * (1 / z.im) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((n : ℝ) * z.im)⁻¹ := by rw [one_div, ← mul_inv]
  have hbad_y_prob (j : Fin n) : (Measure.pi μ).real (good j)ᶜ ≤ p_bad_y :=
    stage2_bad_col_prob_le hB hZ hz hB_U ha₁ hp₁_nn hgap hStage1 hmean_tD hstep_tD j
  have hce_bd (j : Fin n) (r : ℕ) (y : Fin n → Fin p → ℝ) :
      coordExpect μ j (fun Y ↦ ‖Δ j Y‖ ^ r) y ≤ D_univ ^ r := by
    rw [coordExpect_def]
    have hm : Measurable (fun u ↦ ‖Δ j (Function.update y j u)‖ ^ r) :=
      (((hF_meas.sub (hG_meas j)).comp (measurable_update_col y j)).norm).pow_const r
    have hint : Integrable (fun u ↦ ‖Δ j (Function.update y j u)‖ ^ r) (μ j) :=
      Integrable.of_bound hm.aestronglyMeasurable (D_univ ^ r)
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hΔ_univ j _) r)
    exact (integral_mono hint (integrable_const (D_univ ^ r)) fun u ↦
      pow_le_pow_left₀ (norm_nonneg _) (hΔ_univ j _) r).trans_eq (by simp)
  have hpi_real_le_one (s : Set (Fin n → Fin p → ℝ)) : (Measure.pi μ).real s ≤ 1 :=
    (measureReal_mono (subset_univ s)).trans_eq probReal_univ
  have hros := integral_norm_sub_mean_pow_two_mul_le_of_leaveOneOut hY_meas hY_indep
    hF_meas hF_bdd G hG_meas hG_bdd hG_indep (m := 16) (by norm_num)
  refine hros.trans ?_
  have hc_nn : 0 ≤ (2 : ℝ) ^ 48 * burkholderEvenConst 16 :=
    mul_nonneg (by positivity) (burkholderEvenConst_pos 16).le
  rw [show 3 * 16 = 48 by norm_num]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc_nn
  · have hterm (j : Fin n) :
        ∫ y, (coordExpect μ j (fun w ↦ ‖Δ j w‖ ^ 2) y) ^ 16 ∂Measure.pi μ ≤
          M_good2 ^ 16 + D_univ ^ 32 * p_bad_y := by
      have hce_meas : Measurable (coordExpect μ j (fun w ↦ ‖Δ j w‖ ^ 2)) :=
        measurable_coordExpect μ j (((hF_meas.sub (hG_meas j)).norm).pow_const 2)
      have hce_nn (y : Fin n → Fin p → ℝ) : 0 ≤ coordExpect μ j (fun w ↦ ‖Δ j w‖ ^ 2) y :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hint16 : Integrable (fun y ↦ (coordExpect μ j (fun w ↦ ‖Δ j w‖ ^ 2) y) ^ 16)
          (Measure.pi μ) :=
        Integrable.of_bound (hce_meas.pow_const 16).aestronglyMeasurable (D_univ ^ 32)
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (hce_nn y) 16),
              show (32 : ℕ) = 2 * 16 by norm_num, pow_mul]
            exact pow_le_pow_left₀ (hce_nn y) (hce_bd j 2 y) 16)
      rw [← integral_add_compl (hgood_meas j) hint16]
      refine add_le_add ?_ ?_
      · calc ∫ y in good j, (coordExpect μ j (fun w ↦ ‖Δ j w‖ ^ 2) y) ^ 16 ∂Measure.pi μ
            ≤ ∫ _y in good j, M_good2 ^ 16 ∂Measure.pi μ :=
              setIntegral_mono_on hint16.integrableOn (integrableOn_const (measure_ne_top _ _))
                (hgood_meas j) fun y hy ↦ pow_le_pow_left₀ (hce_nn y) (by
                  have h' : coordExpect μ j (fun w ↦ ‖Δ j w‖ ^ 2) y ≤
                      (2 : ℝ) ^ 1 * ((2 / ((n : ℝ) * gap_β)) ^ 2 * q2_mom 0 +
                          (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 2 * q1_mom 0) +
                        D_univ ^ 2 * p_bad_u :=
                    stage2_good_coordExpect_pow_le hB hZ hZ_bdd hB1 hM4 hz hB_U hδ hre hN₁
                      hgap j y hy.1 hy.2 0
                  dsimp only [M_good2]
                  simpa only [pow_one] using h') 16
          _ = M_good2 ^ 16 * (Measure.pi μ).real (good j) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ M_good2 ^ 16 * 1 := mul_le_mul_of_nonneg_left (hpi_real_le_one _) (by positivity)
          _ = M_good2 ^ 16 := mul_one _
      · calc ∫ y in (good j)ᶜ, (coordExpect μ j (fun w ↦ ‖Δ j w‖ ^ 2) y) ^ 16 ∂Measure.pi μ
            ≤ ∫ _y in (good j)ᶜ, D_univ ^ 32 ∂Measure.pi μ :=
              setIntegral_mono_on hint16.integrableOn (integrableOn_const (measure_ne_top _ _))
                (hgood_meas j).compl fun y _ ↦ by
                  rw [show (32 : ℕ) = 2 * 16 by norm_num, pow_mul]
                  exact pow_le_pow_left₀ (hce_nn y) (hce_bd j 2 y) 16
          _ = D_univ ^ 32 * (Measure.pi μ).real (good j)ᶜ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ D_univ ^ 32 * p_bad_y := mul_le_mul_of_nonneg_left (hbad_y_prob j) (by positivity)
    calc (n : ℝ) ^ (16 - 1) *
            ∑ j : Fin n, ∫ y, (coordExpect μ j (fun w ↦ ‖Δ j w‖ ^ 2) y) ^ 16 ∂Measure.pi μ
        ≤ (n : ℝ) ^ 15 * ∑ _j : Fin n, (M_good2 ^ 16 + D_univ ^ 32 * p_bad_y) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (by positivity)
      _ = (n : ℝ) ^ 16 * (M_good2 ^ 16 + D_univ ^ 32 * p_bad_y) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, ← pow_succ]
  · have hterm (j : Fin n) :
        ∫ y, ‖Δ j y‖ ^ 32 ∂Measure.pi μ ≤ M_good32 + D_univ ^ 32 * p_bad_y := by
      have hce_eq : ∫ y, ‖Δ j y‖ ^ 32 ∂Measure.pi μ =
          ∫ y, coordExpect μ j (fun w ↦ ‖Δ j w‖ ^ 32) y ∂Measure.pi μ :=
        (integral_coordExpect μ j (((hF_meas.sub (hG_meas j)).norm).pow_const 32)
          (Cf := D_univ ^ 32) fun y ↦ by
            rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hΔ_univ j y) 32).symm
      rw [hce_eq]
      have hce_meas : Measurable (coordExpect μ j (fun w ↦ ‖Δ j w‖ ^ 32)) :=
        measurable_coordExpect μ j (((hF_meas.sub (hG_meas j)).norm).pow_const 32)
      have hce_nn (y : Fin n → Fin p → ℝ) : 0 ≤ coordExpect μ j (fun w ↦ ‖Δ j w‖ ^ 32) y :=
        integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
      have hint_ce : Integrable (coordExpect μ j (fun w ↦ ‖Δ j w‖ ^ 32)) (Measure.pi μ) :=
        Integrable.of_bound hce_meas.aestronglyMeasurable (D_univ ^ 32)
          (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hce_nn y)]; exact hce_bd j 32 y)
      rw [← integral_add_compl (hgood_meas j) hint_ce]
      refine add_le_add ?_ ?_
      · calc ∫ y in good j, coordExpect μ j (fun w ↦ ‖Δ j w‖ ^ 32) y ∂Measure.pi μ
            ≤ ∫ _y in good j, M_good32 ∂Measure.pi μ :=
              setIntegral_mono_on hint_ce.integrableOn (integrableOn_const (measure_ne_top _ _))
                (hgood_meas j) fun y hy ↦ by
                  have h := stage2_good_coordExpect_pow_le hB hZ hZ_bdd hB1 hM4 hz hB_U hδ hre hN₁
                    hgap j y hy.1 hy.2 4
                  dsimp only [M_good32, p_bad_u]
                  exact h
          _ = M_good32 * (Measure.pi μ).real (good j) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ M_good32 * 1 := mul_le_mul_of_nonneg_left (hpi_real_le_one _) (by
              have hq4 := (quadMomentConst_pos 4).le
              have hq6 := (quadMomentConst_pos 6).le
              dsimp only [M_good32, p_bad_u, q1_mom, q2_mom]; positivity)
          _ = M_good32 := mul_one _
      · calc ∫ y in (good j)ᶜ, coordExpect μ j (fun w ↦ ‖Δ j w‖ ^ 32) y ∂Measure.pi μ
            ≤ ∫ _y in (good j)ᶜ, D_univ ^ 32 ∂Measure.pi μ :=
              setIntegral_mono_on hint_ce.integrableOn (integrableOn_const (measure_ne_top _ _))
                (hgood_meas j).compl fun y _ ↦ hce_bd j 32 y
          _ = D_univ ^ 32 * (Measure.pi μ).real (good j)ᶜ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ D_univ ^ 32 * p_bad_y := mul_le_mul_of_nonneg_left (hbad_y_prob j) (by positivity)
    calc ∑ j : Fin n, ∫ y, ‖Δ j y‖ ^ 32 ∂Measure.pi μ
        ≤ ∑ _j : Fin n, (M_good32 + D_univ ^ 32 * p_bad_y) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (n : ℝ) * (M_good32 + D_univ ^ 32 * p_bad_y) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Elementary 2nd-moment consequence of a 32nd-moment bound: if `∫ ‖f‖^32 ≤ R` with `0 < R`, then
`∫ ‖f‖^2 ≤ 2 * R ^ (1 / 16)`. -/
theorem integral_sq_le_of_integral_pow32_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℂ} {C R : ℝ} (hf_meas : AEMeasurable f P)
    (hf_bdd : ∀ ω, ‖f ω‖ ≤ C) (hR : 0 < R) (h32 : ∫ ω, ‖f ω‖ ^ 32 ∂P ≤ R) :
    ∫ ω, ‖f ω‖ ^ 2 ∂P ≤ 2 * R ^ ((1 : ℝ) / 16) := by
  set A : ℝ := R ^ ((1 : ℝ) / 16)
  have hA : 0 < A := Real.rpow_pos_of_pos hR _
  have hA16 : A ^ 16 = R := by
    dsimp only [A]
    rw [← Real.rpow_natCast (R ^ ((1 : ℝ) / 16)) 16, ← Real.rpow_mul hR.le]
    norm_num
  have hint2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
    Integrable.of_bound (hf_meas.norm.pow_const 2).aestronglyMeasurable (max 0 C ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hf_bdd ω).trans (le_max_right _ _)) 2)
  have hint32 : Integrable (fun ω ↦ ‖f ω‖ ^ 32) P :=
    Integrable.of_bound (hf_meas.norm.pow_const 32).aestronglyMeasurable (max 0 C ^ 32)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hf_bdd ω).trans (le_max_right _ _)) 32)
  have hdom : Integrable (fun ω ↦ A + ‖f ω‖ ^ 32 / A ^ 15) P :=
    (integrable_const A).add (hint32.div_const (A ^ 15))
  calc ∫ ω, ‖f ω‖ ^ 2 ∂P
      ≤ ∫ ω, (A + ‖f ω‖ ^ 32 / A ^ 15) ∂P :=
        integral_mono hint2 hdom fun ω ↦ sq_le_add_pow32_div (norm_nonneg _) hA
    _ = A + (∫ ω, ‖f ω‖ ^ 32 ∂P) / A ^ 15 := by
        rw [integral_add (integrable_const A) (hint32.div_const _), integral_const, probReal_univ,
          one_smul, integral_div]
    _ ≤ A + R / A ^ 15 := by gcongr
    _ = 2 * A := by
        rw [← hA16, show (16 : ℕ) = 15 + 1 from rfl, pow_succ]
        field_simp [hA.ne']; ring

end ProbabilityTheory
