module

public import PaperLib.Probability.SpikedSampleCovariance.LowerEdgeBootstrap

/-!
# Stage-2 Lower-Edge 32nd Central Moment Bounds

This module establishes the 32nd central moment bound for the normalized Gram resolvent trace
`n⁻¹ tr D(z)` in Stage 2 of the lower-edge resolvent bootstrap for `0 < c < 1`:

1. **Good-event conditional moment bound (`lowerStage2_good_coordExpect_pow_le`)**: combines
   `lowerStage2_frobenius_on_good1` with `stage2_looQuad_moment_le` and high-probability
   `looBeta` localization (`stage2_bad_u_prob_le`).
2. **Leave-one-out 32nd central moment bounds (`lowerStage2_fluc_moment32_tD_le` and
   `lowerStage2_pointwise_moment32_tD_le`)**: combines `lowerStage2_bad_col_prob_le` with the
   complex Burkholder–Rosenthal leave-one-out inequality (`m = 16`) to prove
   `∫ ‖n⁻¹ tr D - E[n⁻¹ tr D]‖ ^ 32 ≤ lowerStage2Mom32Const ... * n ^ (-32)`.

## Main declarations

- `ProbabilityTheory.lowerStage2BadU`,
  `ProbabilityTheory.lowerStage2Mom32Const`,
  `ProbabilityTheory.lowerStage2_fluc_moment32_tD_le`,
  `ProbabilityTheory.lowerStage2_pointwise_moment32_tD_le`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix MatrixOrder NNReal
open scoped Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Section 1: Stage-2 Leave-One-Out 32nd Central Moment Bound for `n⁻¹ tr D` -/

/-- Leave-one-out conditional `2^(k_q + 1)`-th moment bound on the lower-edge good event. -/
private theorem lowerStage2_good_coordExpect_pow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)] {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) {a₁ δ_gap N₁ : ℝ} (hδ : 0 < δ_gap) (hre : z.re ≤ a₁ - δ_gap)
    (hN₁ : 0 ≤ N₁) (hN_small : (N₁ + 1) / ((n : ℝ) * z.im) ≤ 1 / 2)
    (j : Fin n) (y : Fin n → Fin p → ℝ)
    (hy1 : (eigCountLt (Matrix.isHermitian_sampleCovariance
      (matrixOfCols (Function.update y j 0))) a₁ : ℝ) ≤ N₁ + 1)
    (k_q : ℕ) :
    let μ : Fin n → Measure (Fin p → ℝ) := fun l ↦ P.map (fun ω i ↦ Z ω i l)
    let B1 : Matrix (Fin p) (Fin p) ℝ := 1
    let Yof : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin n) ℝ :=
      fun Y ↦ scaledSqrtMul B1 (matrixOfCols Y)
    let Dj : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℂ :=
      fun Y ↦ gramRes (zeroCol (Yof Y) j) z
    let tDj : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦ ((n : ℂ)⁻¹) * (Dj Y).trace
    let tD2j : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦ ((n : ℂ)⁻¹) * (Dj Y * Dj Y).trace
    let good : Set (Fin n → Fin p → ℝ) :=
      {Y | (eigCountLt (Matrix.isHermitian_sampleCovariance
        (matrixOfCols (Function.update Y j 0))) a₁ : ℝ) ≤ N₁ + 1}
    let Δ : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦
      ((n : ℂ)⁻¹) * (gramRes (Yof Y) z).trace -
        (((n : ℂ)⁻¹) * (Dj Y).trace -
          good.indicator (fun W ↦ ((n : ℂ)⁻¹) * (1 + tDj W)⁻¹ * tD2j W) Y)
    let F1_bd : ℝ := (p : ℝ) / δ_gap ^ 2 + (N₁ + 1) / z.im ^ 2
    let F2_bd : ℝ := (p : ℝ) / δ_gap ^ 4 + (N₁ + 1) / z.im ^ 4
    let T2_bd : ℝ := F1_bd / (n : ℝ)
    let D_univ : ℝ := ((n : ℝ) * z.im)⁻¹ + T2_bd / ((n : ℝ) * (1 / 2))
    let q1_mom : ℕ → ℝ := fun k ↦
      let q := 2 ^ (k + 1)
      (2 : ℝ) ^ (2 ^ k) * quadMomentConst k * M4 ^ (2 ^ k) *
        ((F1_bd / (n : ℝ) ^ 2) ^ (2 ^ k) +
          B_ent ^ (2 * q - 4) * (1 / ((n : ℝ) * z.im)) ^ (q - 2) * (F1_bd / (n : ℝ) ^ 2))
    let q2_mom : ℕ → ℝ := fun k ↦
      let q := 2 ^ (k + 1)
      (2 : ℝ) ^ (2 ^ k) * quadMomentConst k * M4 ^ (2 ^ k) *
        ((F2_bd / (n : ℝ) ^ 2) ^ (2 ^ k) +
          B_ent ^ (2 * q - 4) * (1 / ((n : ℝ) * z.im ^ 2)) ^ (q - 2) * (F2_bd / (n : ℝ) ^ 2))
    let r := 2 ^ (k_q + 1)
    coordExpect μ j (fun Y ↦ ‖Δ Y‖ ^ r) y ≤
      (2 : ℝ) ^ (r - 1) * ((2 / ((n : ℝ) * (1 / 2))) ^ r * q2_mom k_q +
          (2 * T2_bd / ((n : ℝ) * (1 / 2) ^ 2)) ^ r * q1_mom k_q) +
        D_univ ^ r * (q1_mom 6 / ((1 / 2 : ℝ) / 2) ^ 128) := by
  intro μ B1 Yof Dj tDj tD2j good Δ F1_bd F2_bd T2_bd D_univ q1_mom q2_mom r
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hB1_norm : ‖B1‖ ≤ 1 := l2_opNorm_one_le_lower p
  have hF1_nn : 0 ≤ F1_bd := by positivity
  have hT2_nn : 0 ≤ T2_bd := by positivity
  have hDu_nn : 0 ≤ D_univ := by positivity
  have hr1 : 1 ≤ r := Nat.one_le_pow _ _ (by norm_num)
  have hμj_prob : IsProbabilityMeasure (μ j) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (aemeasurable_cols_of_entries hZ.aemeasurable_entry j)
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨hf1, hf2, ht2, hy2⟩ :=
    lowerStage2_frobenius_on_good1 hz hδ hre hN_small j y hy1
  set D0 := Dj y
  set t1 := tDj y
  set t2 := tD2j y
  set Tℂ := (CFC.sqrt B1).map Complex.ofReal
  set A2 := ((n : ℂ)⁻¹) • (Tℂ * (D0 * D0) * Tℂ)
  have hzero_upd (u : Fin p → ℝ) :
      zeroCol (Yof (Function.update y j u)) j = zeroCol (Yof y) j := by
    dsimp only [Yof]; rw [zeroCol_scaledSqrtMul_eq, zeroCol_scaledSqrtMul_eq, Function.update_idem]
  have hDj_upd (u : Fin p → ℝ) : Dj (Function.update y j u) = D0 := by
    dsimp only [Dj, D0]; rw [hzero_upd]
  have hA2_norm : ‖A2‖ ≤ 1 / ((n : ℝ) * z.im ^ 2) := by
    have h1 := (norm_and_frobeniusSqC_scaled_conj_le (n := n) Matrix.PosSemidef.one hB1_norm
      (D0 * D0)).1
    have hD0 : ‖D0‖ ≤ z.im⁻¹ := by
      simpa [abs_of_pos hz] using l2_opNorm_gramRes_le (zeroCol (Yof y) j) hz.ne'
    have hD02 : ‖D0 * D0‖ ≤ (z.im ^ 2)⁻¹ := (Matrix.l2_opNorm_mul D0 D0).trans (by
      calc ‖D0‖ * ‖D0‖ ≤ z.im⁻¹ * z.im⁻¹ := mul_le_mul hD0 hD0 (norm_nonneg _) (by positivity)
        _ = (z.im ^ 2)⁻¹ := by rw [sq, mul_inv])
    calc ‖A2‖ ≤ 1 * ‖D0 * D0‖ / (n : ℝ) := h1
      _ ≤ 1 * (z.im ^ 2)⁻¹ / (n : ℝ) := by gcongr
      _ = 1 / ((n : ℝ) * z.im ^ 2) := by rw [div_eq_mul_inv, one_div, mul_inv]; ring
  have hA2_frob : Matrix.frobeniusSqC A2 ≤ F2_bd / (n : ℝ) ^ 2 := by
    have h1 := (norm_and_frobeniusSqC_scaled_conj_le (n := n) Matrix.PosSemidef.one hB1_norm
      (D0 * D0)).2
    have h2 : 1 ^ 2 * Matrix.frobeniusSqC (D0 * D0) ≤ F2_bd := by linarith
    exact h1.trans (div_le_div_of_nonneg_right h2 (sq_nonneg _))
  let q1u : (Fin p → ℝ) → ℂ := fun u ↦ looQuad (Yof (Function.update y j u)) j z
  let q2u : (Fin p → ℝ) → ℂ := fun u ↦
    star (colVecC (Yof (Function.update y j u)) j) ⬝ᵥ
      ((D0 * D0) *ᵥ colVecC (Yof (Function.update y j u)) j)
  have hq1_eq (u : Fin p → ℝ) : q1u u = star (colVecC (Yof (Function.update y j u)) j) ⬝ᵥ
      (D0 *ᵥ colVecC (Yof (Function.update y j u)) j) := by
    simp only [q1u, looQuad_def, D0, Dj, hzero_upd]
  have hq1_fun : q1u = fun u ↦ star (colVecC (Yof (Function.update y j u)) j) ⬝ᵥ
      (D0 *ᵥ colVecC (Yof (Function.update y j u)) j) := funext hq1_eq
  have ht1_eq : t1 = ((n : ℂ)⁻¹) * (D0 * B1.map Complex.ofReal).trace := by
    dsimp only [t1, tDj, D0, B1]
    rw [Matrix.map_one Complex.ofReal (by simp) (by simp), Matrix.mul_one]
  have ht2_eq : t2 = ((n : ℂ)⁻¹) * (D0 * D0 * B1.map Complex.ofReal).trace := by
    dsimp only [t2, tD2j, D0, B1]
    rw [Matrix.map_one Complex.ofReal (by simp) (by simp), Matrix.mul_one]
  have hq1_mom : ∫ u, ‖q1u u - t1‖ ^ r ∂(μ j) ≤ q1_mom k_q := by
    rw [ht1_eq]
    have h := stage2_looQuad_moment_le Matrix.PosSemidef.one hZ hZ_bdd hB1 hM4 hz hB1_norm y j hf1
      k_q
    dsimp only [q1u, Yof, D0, Dj, B1, q1_mom] at h ⊢
    simpa only [one_pow, one_mul] using h
  have hq2_mom : ∫ u, ‖q2u u - t2‖ ^ r ∂(μ j) ≤ q2_mom k_q := by
    rw [ht2_eq]
    refine (integral_norm_quadForm_scaled_sub_trace_pow_le Matrix.PosSemidef.one hZ hZ_bdd hB1 hM4
      y j k_q (D0 * D0)).trans ?_
    dsimp only [q2_mom]
    have hc_nn : 0 ≤ (2 : ℝ) ^ (2 ^ k_q) * quadMomentConst k_q * M4 ^ (2 ^ k_q) := by
      have := (quadMomentConst_pos k_q).le; positivity
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc_nn
    · exact pow_le_pow_left₀ (Matrix.frobeniusSqC_nonneg A2) hA2_frob _
    · refine mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg A2) hA2_norm _) (by positivity))
        hA2_frob (Matrix.frobeniusSqC_nonneg A2) (by positivity)
  have hq1_int : Integrable (fun u ↦ ‖q1u u - t1‖ ^ r) (μ j) := by
    rw [hq1_fun, ht1_eq]
    exact integrable_norm_quadForm_scaled_sub_trace_pow B1 hZ hZ_bdd y j D0 r
  have hq2_int : Integrable (fun u ↦ ‖q2u u - t2‖ ^ r) (μ j) := by
    rw [ht2_eq]
    exact integrable_norm_quadForm_scaled_sub_trace_pow B1 hZ hZ_bdd y j (D0 * D0) r
  set gap_β : ℝ := 1 / 2
  have hgap : 0 < gap_β := by norm_num
  let Sbad : Set (Fin p → ℝ) := {u | gap_β / 2 < ‖q1u u - t1‖}
  have hSbad_meas : MeasurableSet Sbad := by
    have hm : Measurable q1u := by rw [hq1_fun]; exact measurable_quadForm_scaled B1 y j D0
    exact measurableSet_lt measurable_const (hm.sub measurable_const).norm
  have hSbad_prob : (μ j).real Sbad ≤ q1_mom 6 / (gap_β / 2) ^ 128 := by
    have h := stage2_bad_u_prob_le Matrix.PosSemidef.one hZ hZ_bdd hB1 hM4 hz hB1_norm hgap y j hf1
    dsimp only [Sbad, q1u, Yof, t1, tDj, D0, Dj, B1, q1_mom] at h ⊢
    rw [Matrix.map_one Complex.ofReal (by simp) (by simp), Matrix.mul_one] at h
    simpa only [one_pow, one_mul] using h
  have hmem_upd (u : Fin p → ℝ) : Function.update y j u ∈ good := by
    simpa only [good, Set.mem_ofPred_eq, Function.update_idem] using hy1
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
    rw [h1, h2]; linear_combination hFg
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
      rw [heq, norm_neg] at htri; linarith [hy2, hq1_le, htri]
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
            (fun u ↦ Function.update y j u) := by ext u; simp
      rw [hrew]
      exact (measurable_const.mul (measurable_trace_gramRes_mul B1 1 z)).comp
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
  rw [coordExpect_def, ← integral_add_compl hSbad_meas hΔ_int, add_comm]
  refine add_le_add ?_ ?_
  · set c2 : ℝ := 2 / ((n : ℝ) * gap_β)
    set c1 : ℝ := 2 * T2_bd / ((n : ℝ) * gap_β ^ 2)
    have hdom_int : Integrable (fun u ↦ (2 : ℝ) ^ (r - 1) *
        (c2 ^ r * ‖q2u u - t2‖ ^ r + c1 ^ r * ‖q1u u - t1‖ ^ r)) (μ j) :=
      ((hq2_int.const_mul (c2 ^ r)).add (hq1_int.const_mul (c1 ^ r))).const_mul _
    have hpt_good (u : Fin p → ℝ) (hu : u ∈ Sbadᶜ) :
        ‖Δ (Function.update y j u)‖ ^ r ≤ (2 : ℝ) ^ (r - 1) *
          (c2 ^ r * ‖q2u u - t2‖ ^ r + c1 ^ r * ‖q1u u - t1‖ ^ r) := by
      have ha : 0 ≤ c2 * ‖q2u u - t2‖ := by positivity
      have hb : 0 ≤ c1 * ‖q1u u - t1‖ := by positivity
      have hconv : (c2 * ‖q2u u - t2‖ + c1 * ‖q1u u - t1‖) ^ r ≤
          (2 : ℝ) ^ (r - 1) * ((c2 * ‖q2u u - t2‖) ^ r + (c1 * ‖q1u u - t1‖) ^ r) :=
        add_pow_le ha hb r
      rw [mul_pow, mul_pow] at hconv
      exact (pow_le_pow_left₀ (norm_nonneg _) (hΔ_good_u u hu) r).trans hconv
    calc ∫ u in Sbadᶜ, ‖Δ (Function.update y j u)‖ ^ r ∂(μ j)
        ≤ ∫ u in Sbadᶜ, (2 : ℝ) ^ (r - 1) *
            (c2 ^ r * ‖q2u u - t2‖ ^ r + c1 ^ r * ‖q1u u - t1‖ ^ r) ∂(μ j) :=
          setIntegral_mono_on hΔ_int.integrableOn hdom_int.integrableOn hSbad_meas.compl hpt_good
      _ ≤ ∫ u, (2 : ℝ) ^ (r - 1) *
            (c2 ^ r * ‖q2u u - t2‖ ^ r + c1 ^ r * ‖q1u u - t1‖ ^ r) ∂(μ j) :=
          setIntegral_le_integral hdom_int (ae_of_all _ fun u ↦ by positivity)
      _ = (2 : ℝ) ^ (r - 1) *
            (c2 ^ r * ∫ u, ‖q2u u - t2‖ ^ r ∂(μ j) + c1 ^ r * ∫ u, ‖q1u u - t1‖ ^ r ∂(μ j)) := by
          rw [integral_const_mul, integral_add (hq2_int.const_mul _) (hq1_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (2 : ℝ) ^ (r - 1) * (c2 ^ r * q2_mom k_q + c1 ^ r * q1_mom k_q) := by
          gcongr
  · calc ∫ u in Sbad, ‖Δ (Function.update y j u)‖ ^ r ∂(μ j)
        ≤ ∫ _u in Sbad, D_univ ^ r ∂(μ j) :=
          setIntegral_mono_on hΔ_int.integrableOn (integrableOn_const (measure_ne_top _ _))
            hSbad_meas fun u _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hΔ_univ u) r
      _ = D_univ ^ r * (μ j).real Sbad := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ D_univ ^ r * (q1_mom 6 / (gap_β / 2) ^ 128) :=
          mul_le_mul_of_nonneg_left hSbad_prob (by positivity)

/-- Non-asymptotic Burkholder–Rosenthal (`m = 16`) 32nd central moment bound for `n⁻¹ tr D` on the
lower-edge strip. -/
theorem lowerStage2_fluc_moment32_tD_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)] {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) (hB1 : 1 ≤ B_ent) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) {a₁ δ_gap N₁ p₁ : ℝ}
    (hδ : 0 < δ_gap) (hre : z.re ≤ a₁ - δ_gap) (hN₁ : 0 ≤ N₁) (hp₁_nn : 0 ≤ p₁)
    (hN_small : (N₁ + 1) / ((n : ℝ) * z.im) ≤ 1 / 2)
    (hStage1 : P {ω | N₁ < (eigCountLt
        (Matrix.isHermitian_sampleCovariance (Z ω)) a₁ : ℝ)} ≤ ENNReal.ofReal p₁) :
    let tD : Ω → ℂ := fun ω ↦
      ((n : ℂ)⁻¹) * (gramRes (scaledSqrtMul (1 : Matrix (Fin p) (Fin p) ℝ) (Z ω)) z).trace
    let F1_bd : ℝ := (p : ℝ) / δ_gap ^ 2 + (N₁ + 1) / z.im ^ 2
    let F2_bd : ℝ := (p : ℝ) / δ_gap ^ 4 + (N₁ + 1) / z.im ^ 4
    let T2_bd : ℝ := F1_bd / (n : ℝ)
    let D_univ : ℝ := ((n : ℝ) * z.im)⁻¹ + T2_bd / ((n : ℝ) * (1 / 2))
    let q1_mom : ℕ → ℝ := fun k_q ↦
      let q := 2 ^ (k_q + 1)
      (2 : ℝ) ^ (2 ^ k_q) * quadMomentConst k_q * M4 ^ (2 ^ k_q) *
        ((F1_bd / (n : ℝ) ^ 2) ^ (2 ^ k_q) +
          B_ent ^ (2 * q - 4) * (1 / ((n : ℝ) * z.im)) ^ (q - 2) * (F1_bd / (n : ℝ) ^ 2))
    let q2_mom : ℕ → ℝ := fun k_q ↦
      let q := 2 ^ (k_q + 1)
      (2 : ℝ) ^ (2 ^ k_q) * quadMomentConst k_q * M4 ^ (2 ^ k_q) *
        ((F2_bd / (n : ℝ) ^ 2) ^ (2 ^ k_q) +
          B_ent ^ (2 * q - 4) * (1 / ((n : ℝ) * z.im ^ 2)) ^ (q - 2) * (F2_bd / (n : ℝ) ^ 2))
    let p_bad_u : ℝ := q1_mom 6 / ((1 / 2 : ℝ) / 2) ^ 128
    let M_good2 : ℝ :=
      2 * ((2 / ((n : ℝ) * (1 / 2))) ^ 2 * q2_mom 0 +
          (2 * T2_bd / ((n : ℝ) * (1 / 2) ^ 2)) ^ 2 * q1_mom 0) +
        D_univ ^ 2 * p_bad_u
    let M_good32 : ℝ :=
      (2 : ℝ) ^ 31 * ((2 / ((n : ℝ) * (1 / 2))) ^ 32 * q2_mom 4 +
          (2 * T2_bd / ((n : ℝ) * (1 / 2) ^ 2)) ^ 32 * q1_mom 4) +
        D_univ ^ 32 * p_bad_u
    ∫ ω, ‖tD ω - ∫ ω', tD ω' ∂P‖ ^ 32 ∂P ≤
      (2 : ℝ) ^ 48 * burkholderEvenConst 16 *
        ((n : ℝ) ^ 16 * (M_good2 ^ 16 + D_univ ^ 32 * p₁) +
          (n : ℝ) * (M_good32 + D_univ ^ 32 * p₁)) := by
  intro tD F1_bd F2_bd T2_bd D_univ q1_mom q2_mom p_bad_u M_good2 M_good32
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hF1_nn : 0 ≤ F1_bd := by positivity
  have hT2_nn : 0 ≤ T2_bd := by positivity
  have hDu_nn : 0 ≤ D_univ := by positivity
  set B1 : Matrix (Fin p) (Fin p) ℝ := 1
  set gap_β : ℝ := 1 / 2
  have hgap : 0 < gap_β := by norm_num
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
    fun Y ↦ scaledSqrtMul B1 (matrixOfCols Y)
  let F : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦ ((n : ℂ)⁻¹) * (gramRes (Yof Y) z).trace
  have hF_meas : Measurable F := by
    have hrew : F = fun Y ↦ ((n : ℂ)⁻¹) *
        (gramRes (Yof Y) z * (1 : Matrix (Fin p) (Fin p) ℂ)).trace := by ext Y; simp [F]
    rw [hrew]; exact measurable_const.mul (measurable_trace_gramRes_mul B1 1 z)
  have hF_bdd (Y : Fin n → Fin p → ℝ) : ‖F Y‖ ≤ (p : ℝ) / ((n : ℝ) * z.im) := by
    dsimp only [F]; rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 := norm_trace_gramRes_mul_le (Yof Y) hz (1 : Matrix (Fin p) (Fin p) ℂ)
    rw [Matrix.mul_one, norm_one] at h1
    calc (n : ℝ)⁻¹ * ‖(gramRes (Yof Y) z).trace‖ ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (1 / z.im)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (p : ℝ) / ((n : ℝ) * z.im) := by ring
  let Dj : Fin n → (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℂ :=
    fun j Y ↦ gramRes (zeroCol (Yof Y) j) z
  let tDj : Fin n → (Fin n → Fin p → ℝ) → ℂ := fun j Y ↦ ((n : ℂ)⁻¹) * (Dj j Y).trace
  let tD2j : Fin n → (Fin n → Fin p → ℝ) → ℂ := fun j Y ↦ ((n : ℂ)⁻¹) * (Dj j Y * Dj j Y).trace
  let good : Fin n → Set (Fin n → Fin p → ℝ) := fun j ↦
    {Y | (eigCountLt (Matrix.isHermitian_sampleCovariance
      (matrixOfCols (Function.update Y j 0))) a₁ : ℝ) ≤ N₁ + 1}
  have htDj_meas (j : Fin n) : Measurable (tDj j) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).comp
        ((measurable_pi_apply i).comp (measurable_gramRes_zeroCol_matrixOfCols B1 j z)))
  have htD2j_meas (j : Fin n) : Measurable (tD2j j) := by
    have hDj := measurable_gramRes_zeroCol_matrixOfCols B1 j z
    have hmat : Measurable (fun Y ↦ Dj j Y * Dj j Y) := hDj.mul hDj
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hmat))
  have hgood_meas (j : Fin n) : MeasurableSet (good j) :=
    measurableSet_le (measurable_eigCountLt_zeroCol_sampleCovariance j a₁) measurable_const
  let G : Fin n → (Fin n → Fin p → ℝ) → ℂ := fun j Y ↦
    ((n : ℂ)⁻¹) * (Dj j Y).trace -
      (good j).indicator (fun W ↦ ((n : ℂ)⁻¹) * (1 + tDj j W)⁻¹ * tD2j j W) Y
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
      simp only [good, Set.mem_ofPred_eq, Function.update_idem]
    rw [hDj_upd]; congr 1
    by_cases hY : Y ∈ good j
    · rw [Set.indicator_of_mem (hmem.mpr hY), Set.indicator_of_mem hY, h1, h2]
    · rw [Set.indicator_of_notMem (mt hmem.mp hY), Set.indicator_of_notMem hY]
  have hG_meas (j : Fin n) : Measurable (G j) :=
    (htDj_meas j).sub
      (((measurable_const.mul (measurable_const.add (htDj_meas j)).inv).mul
        (htD2j_meas j)).indicator (hgood_meas j))
  have hind_bd (j : Fin n) (Y : Fin n → Fin p → ℝ) :
      ‖(good j).indicator (fun W ↦ ((n : ℂ)⁻¹) * (1 + tDj j W)⁻¹ * tD2j j W) Y‖ ≤
        T2_bd / ((n : ℝ) * gap_β) := by
    by_cases hY : Y ∈ good j
    · rw [Set.indicator_of_mem hY, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_natCast]
      obtain ⟨_, _, ht2, hy2⟩ :=
        lowerStage2_frobenius_on_good1 hz hδ hre hN_small j Y hY
      have hinv_le : ‖1 + tDj j Y‖⁻¹ ≤ gap_β⁻¹ := inv_anti₀ hgap hy2
      calc (n : ℝ)⁻¹ * ‖1 + tDj j Y‖⁻¹ * ‖tD2j j Y‖
          ≤ (n : ℝ)⁻¹ * gap_β⁻¹ * T2_bd :=
            mul_le_mul (mul_le_mul_of_nonneg_left hinv_le (by positivity)) ht2
              (norm_nonneg _) (by positivity)
        _ = T2_bd / ((n : ℝ) * gap_β) := by ring
    · rw [Set.indicator_of_notMem hY, norm_zero]; positivity
  have hG_bdd : ∀ j Y, ‖G j Y‖ ≤ (p : ℝ) / ((n : ℝ) * z.im) + T2_bd / ((n : ℝ) * gap_β) :=
    fun j Y ↦ by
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
        (good j).indicator (fun W ↦ ((n : ℂ)⁻¹) * (1 + tDj j W)⁻¹ * tD2j j W) Y := by
      dsimp only [Δ, F, G]; rw [Matrix.mul_one, Matrix.trace_sub]; ring
    rw [hrew]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hind_bd j Y))
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 := norm_trace_gramRes_sub_loo_mul_le (Yof Y) j hz (1 : Matrix (Fin p) (Fin p) ℂ)
    rw [norm_one] at h1
    calc (n : ℝ)⁻¹ * ‖((gramRes (Yof Y) z - Dj j Y) * 1).trace‖
        ≤ (n : ℝ)⁻¹ * (1 / z.im) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((n : ℝ) * z.im)⁻¹ := by rw [one_div, ← mul_inv]
  have hbad_y_prob (j : Fin n) : (Measure.pi μ).real (good j)ᶜ ≤ p₁ :=
    lowerStage2_bad_col_prob_le hZ hp₁_nn hStage1 j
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
  have hF_eq : ∀ ω, F (fun j ↦ Ycols j ω) = tD ω := fun ω ↦ by
    dsimp only [F, Yof, Ycols, tD, B1]; rw [matrixOfCols_cols]
  have hros := integral_norm_sub_mean_pow_two_mul_le_of_leaveOneOut hY_meas hY_indep
    hF_meas hF_bdd G hG_meas hG_bdd hG_indep (m := 16) (by norm_num)
  simp_rw [hF_eq] at hros
  refine hros.trans ?_
  have hc_nn : 0 ≤ (2 : ℝ) ^ 48 * burkholderEvenConst 16 :=
    mul_nonneg (by positivity) (burkholderEvenConst_pos 16).le
  rw [show 3 * 16 = 48 by norm_num]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc_nn
  · have hterm (j : Fin n) :
        ∫ y, (coordExpect μ j (fun w ↦ ‖Δ j w‖ ^ 2) y) ^ 16 ∂Measure.pi μ ≤
          M_good2 ^ 16 + D_univ ^ 32 * p₁ := by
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
                      (2 : ℝ) ^ 1 * ((2 / ((n : ℝ) * (1 / 2))) ^ 2 * q2_mom 0 +
                          (2 * T2_bd / ((n : ℝ) * (1 / 2) ^ 2)) ^ 2 * q1_mom 0) +
                        D_univ ^ 2 * p_bad_u :=
                    lowerStage2_good_coordExpect_pow_le hZ hZ_bdd hB1 hM4 hz hδ hre hN₁
                      hN_small j y hy 0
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
          _ ≤ D_univ ^ 32 * p₁ := mul_le_mul_of_nonneg_left (hbad_y_prob j) (by positivity)
    calc (n : ℝ) ^ (16 - 1) *
            ∑ j : Fin n, ∫ y, (coordExpect μ j (fun w ↦ ‖Δ j w‖ ^ 2) y) ^ 16 ∂Measure.pi μ
        ≤ (n : ℝ) ^ 15 * ∑ _j : Fin n, (M_good2 ^ 16 + D_univ ^ 32 * p₁) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (by positivity)
      _ = (n : ℝ) ^ 16 * (M_good2 ^ 16 + D_univ ^ 32 * p₁) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, ← pow_succ]
  · have hterm (j : Fin n) :
        ∫ y, ‖Δ j y‖ ^ 32 ∂Measure.pi μ ≤ M_good32 + D_univ ^ 32 * p₁ := by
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
                (hgood_meas j) fun y hy ↦
                  lowerStage2_good_coordExpect_pow_le hZ hZ_bdd hB1 hM4 hz hδ hre hN₁
                    hN_small j y hy 4
          _ = M_good32 * (Measure.pi μ).real (good j) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ M_good32 * 1 := mul_le_mul_of_nonneg_left (hpi_real_le_one _) (by
              have := (quadMomentConst_pos 4).le
              have := (quadMomentConst_pos 6).le
              dsimp only [M_good32, p_bad_u, q1_mom, q2_mom]; positivity)
          _ = M_good32 := mul_one _
      · calc ∫ y in (good j)ᶜ, coordExpect μ j (fun w ↦ ‖Δ j w‖ ^ 32) y ∂Measure.pi μ
            ≤ ∫ _y in (good j)ᶜ, D_univ ^ 32 ∂Measure.pi μ :=
              setIntegral_mono_on hint_ce.integrableOn (integrableOn_const (measure_ne_top _ _))
                (hgood_meas j).compl fun y _ ↦ hce_bd j 32 y
          _ = D_univ ^ 32 * (Measure.pi μ).real (good j)ᶜ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ D_univ ^ 32 * p₁ := mul_le_mul_of_nonneg_left (hbad_y_prob j) (by positivity)
    calc ∑ j : Fin n, ∫ y, ‖Δ j y‖ ^ 32 ∂Measure.pi μ
        ≤ ∑ _j : Fin n, (M_good32 + D_univ ^ 32 * p₁) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (n : ℝ) * (M_good32 + D_univ ^ 32 * p₁) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Explicit `n`-independent constant for the Stage-2 32nd central moment bound of `n⁻¹ tr D` on
the lower-edge strip. -/
def lowerStage2Mom32Const (M4 C_F1 C_F2 C_pby : ℝ) : ℝ :=
  let gap_β : ℝ := 1 / 2
  let C_Du := 1 + 1 * C_F1 / gap_β
  let C_pbu := ((2 : ℝ) ^ 64 * quadMomentConst 6 * M4 ^ 64 *
    ((1 ^ 2 * C_F1) ^ 64 + (16 * 1) ^ 126 * (1 ^ 2 * C_F1))) / (gap_β / 2) ^ 128
  let C_q10 := 4 * quadMomentConst 0 * M4 * (1 ^ 2 * C_F1)
  let C_q20 := 4 * quadMomentConst 0 * M4 * (1 ^ 2 * C_F2)
  let C_q14 := (2 : ℝ) ^ 16 * quadMomentConst 4 * M4 ^ 16 *
    ((1 ^ 2 * C_F1) ^ 16 + (16 * 1) ^ 30 * (1 ^ 2 * C_F1))
  let C_q24 := (2 : ℝ) ^ 16 * quadMomentConst 4 * M4 ^ 16 *
    ((1 ^ 2 * C_F2) ^ 16 + (16 * 1) ^ 30 * (1 ^ 2 * C_F2))
  let C_Mg2 := 2 * ((2 / gap_β) ^ 2 * C_q20 + (2 * 1 * C_F1 / gap_β ^ 2) ^ 2 * C_q10) +
    C_Du ^ 2 * C_pbu
  let C_Mg32 := (2 : ℝ) ^ 31 *
    ((2 / gap_β) ^ 32 * C_q24 + (2 * 1 * C_F1 / gap_β ^ 2) ^ 32 * C_q14) + C_Du ^ 32 * C_pbu
  (2 : ℝ) ^ 48 * burkholderEvenConst 16 *
    (C_Mg2 ^ 16 + C_Mg32 + 2 * C_Du ^ 32 * C_pby) + 1

theorem lowerStage2Mom32Const_pos {M4 C_F1 C_F2 C_pby : ℝ} (hM4 : 0 ≤ M4)
    (hCF1 : 0 ≤ C_F1) (hCF2 : 0 ≤ C_F2) (hCpby : 0 ≤ C_pby) :
    0 < lowerStage2Mom32Const M4 C_F1 C_F2 C_pby := by
  have hb16 := (burkholderEvenConst_pos 16).le
  have hq0 := (quadMomentConst_pos 0).le
  have hq4 := (quadMomentConst_pos 4).le
  have hq6 := (quadMomentConst_pos 6).le
  have hM4_0 : 0 ≤ M4 := hM4
  dsimp only [lowerStage2Mom32Const]
  have hq10 : 0 ≤ 4 * quadMomentConst 0 * M4 * (1 ^ 2 * C_F1) :=
    mul_nonneg (mul_nonneg (by positivity) hM4_0) (by positivity)
  have hq20 : 0 ≤ 4 * quadMomentConst 0 * M4 * (1 ^ 2 * C_F2) :=
    mul_nonneg (mul_nonneg (by positivity) hM4_0) (by positivity)
  positivity

/-- Pointwise Stage-2 32nd central moment bound
`∫ ‖tD - E[tD]‖^32 ≤ lowerStage2Mom32Const ... * n^(-32)` along `v ≥ n^(-1/12)`. -/
theorem lowerStage2_pointwise_moment32_tD_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)] {M4 : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ 4 * (n : ℝ) ^ ((11 : ℝ) / 40)) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) (hv_lb : (n : ℝ) ^ (-(1 : ℝ) / 12) ≤ z.im)
    {a₁ δ_gap N₁ p₁ C_F1 C_F2 C_pby : ℝ}
    (hδ : 0 < δ_gap) (hre : z.re ≤ a₁ - δ_gap)
    (hN₁ : 0 ≤ N₁) (hp₁_nn : 0 ≤ p₁) (hCF1 : 0 ≤ C_F1) (hCpby : 0 ≤ C_pby)
    (hN_small : (N₁ + 1) / ((n : ℝ) * z.im) ≤ 1 / 2)
    (hF1_le : (p : ℝ) / δ_gap ^ 2 + (N₁ + 1) / z.im ^ 2 ≤ C_F1 * (n : ℝ))
    (hF2_le : (p : ℝ) / δ_gap ^ 4 + (N₁ + 1) / z.im ^ 4 ≤ C_F2 * (n : ℝ))
    (hpby_le : p₁ ≤ C_pby * (n : ℝ) ^ (-(50 : ℝ)))
    (hStage1 : P {ω | N₁ < (eigCountLt
        (Matrix.isHermitian_sampleCovariance (Z ω)) a₁ : ℝ)} ≤ ENNReal.ofReal p₁) :
    let tD : Ω → ℂ := fun ω ↦
      ((n : ℂ)⁻¹) * (gramRes (scaledSqrtMul (1 : Matrix (Fin p) (Fin p) ℝ) (Z ω)) z).trace
    ∫ ω, ‖tD ω - ∫ ω', tD ω' ∂P‖ ^ 32 ∂P ≤
      lowerStage2Mom32Const M4 C_F1 C_F2 C_pby * (n : ℝ) ^ (-(32 : ℝ)) := by
  intro tD
  have hn_posN : 0 < n := Fin.pos_iff_nonempty.mpr ‹_›
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_posN
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_posN
  set B_ent : ℝ := 4 * (n : ℝ) ^ ((11 : ℝ) / 40)
  have hB1 : 1 ≤ B_ent := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((11 : ℝ) / 40) := Real.one_le_rpow hn1 (by norm_num)
    dsimp only [B_ent]; linarith only [h1]
  set gap_β : ℝ := 1 / 2
  have hgap : 0 < gap_β := by norm_num
  set F1_bd : ℝ := (p : ℝ) / δ_gap ^ 2 + (N₁ + 1) / z.im ^ 2
  set F2_bd : ℝ := (p : ℝ) / δ_gap ^ 4 + (N₁ + 1) / z.im ^ 4
  set T2_bd : ℝ := F1_bd / (n : ℝ)
  set D_univ : ℝ := ((n : ℝ) * z.im)⁻¹ + T2_bd / ((n : ℝ) * gap_β)
  set q1_mom : ℕ → ℝ := fun k_q ↦
    let q := 2 ^ (k_q + 1)
    (2 : ℝ) ^ (2 ^ k_q) * quadMomentConst k_q * M4 ^ (2 ^ k_q) *
      ((F1_bd / (n : ℝ) ^ 2) ^ (2 ^ k_q) +
        B_ent ^ (2 * q - 4) * (1 / ((n : ℝ) * z.im)) ^ (q - 2) * (F1_bd / (n : ℝ) ^ 2))
  set q2_mom : ℕ → ℝ := fun k_q ↦
    let q := 2 ^ (k_q + 1)
    (2 : ℝ) ^ (2 ^ k_q) * quadMomentConst k_q * M4 ^ (2 ^ k_q) *
      ((F2_bd / (n : ℝ) ^ 2) ^ (2 ^ k_q) +
        B_ent ^ (2 * q - 4) * (1 / ((n : ℝ) * z.im ^ 2)) ^ (q - 2) * (F2_bd / (n : ℝ) ^ 2))
  set p_bad_u : ℝ := q1_mom 6 / (gap_β / 2) ^ 128
  set M_good2 : ℝ :=
    2 * ((2 / ((n : ℝ) * gap_β)) ^ 2 * q2_mom 0 +
        (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 2 * q1_mom 0) +
      D_univ ^ 2 * p_bad_u
  set M_good32 : ℝ :=
    (2 : ℝ) ^ 31 * ((2 / ((n : ℝ) * gap_β)) ^ 32 * q2_mom 4 +
        (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 32 * q1_mom 4) +
      D_univ ^ 32 * p_bad_u
  have hF1_nn : 0 ≤ F1_bd := by positivity
  have hF2_nn : 0 ≤ F2_bd := by positivity
  have hT2_le : T2_bd ≤ 1 * C_F1 := by
    rw [one_mul]; dsimp only [T2_bd]
    calc F1_bd / (n : ℝ) ≤ (C_F1 * (n : ℝ)) / (n : ℝ) := by gcongr
      _ = C_F1 := by field_simp [hn_pos.ne']
  have hF1_div : F1_bd / (n : ℝ) ^ 2 ≤ (1 ^ 2 * C_F1) * (n : ℝ) ^ (-(1 : ℝ)) := by
    rw [one_pow, one_mul, Real.rpow_neg_one]
    calc F1_bd / (n : ℝ) ^ 2 ≤ (C_F1 * (n : ℝ)) / (n : ℝ) ^ 2 := by gcongr
      _ = C_F1 * (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
  have hF2_div : F2_bd / (n : ℝ) ^ 2 ≤ (1 ^ 2 * C_F2) * (n : ℝ) ^ (-(1 : ℝ)) := by
    rw [one_pow, one_mul, Real.rpow_neg_one]
    calc F2_bd / (n : ℝ) ^ 2 ≤ (C_F2 * (n : ℝ)) / (n : ℝ) ^ 2 := by gcongr
      _ = C_F2 * (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
  set C_Du : ℝ := 1 + 1 * C_F1 / gap_β
  have hDu_le : D_univ ≤ C_Du * (n : ℝ) ^ (-(11 : ℝ) / 12) := by
    have h1 : ((n : ℝ) * z.im)⁻¹ ≤ (n : ℝ) ^ (-(11 : ℝ) / 12) := by
      have hinv : z.im⁻¹ ≤ (n : ℝ) ^ ((1 : ℝ) / 12) := by
        calc z.im⁻¹ ≤ ((n : ℝ) ^ (-(1 : ℝ) / 12))⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hv_lb
          _ = (n : ℝ) ^ ((1 : ℝ) / 12) := by rw [← Real.rpow_neg hn_pos.le]; congr 1; norm_num
      rw [mul_inv]
      calc (n : ℝ)⁻¹ * z.im⁻¹ ≤ (n : ℝ)⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 12) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (n : ℝ) ^ (-(11 : ℝ) / 12) := by
            rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; congr 1; norm_num
    have h2 : T2_bd / ((n : ℝ) * gap_β) ≤ (1 * C_F1 / gap_β) * (n : ℝ) ^ (-(11 : ℝ) / 12) := by
      calc T2_bd / ((n : ℝ) * gap_β)
          ≤ (1 * C_F1) / ((n : ℝ) * gap_β) := by gcongr
        _ = (1 * C_F1 / gap_β) * (n : ℝ) ^ (-(1 : ℝ)) := by
            rw [Real.rpow_neg_one]; field_simp [hn_pos.ne', hgap.ne']
        _ ≤ (1 * C_F1 / gap_β) * (n : ℝ) ^ (-(11 : ℝ) / 12) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
              (by positivity)
    exact (add_le_add h1 h2).trans_eq (by dsimp only [C_Du]; ring)
  have hbu1 : B_ent ^ 2 * (1 / ((n : ℝ) * z.im)) ≤ (16 * 1) * (n : ℝ) ^ (-(11 : ℝ) / 30) := by
    have hvinv : z.im⁻¹ ≤ (n : ℝ) ^ ((1 : ℝ) / 12) := by
      calc z.im⁻¹ ≤ ((n : ℝ) ^ (-(1 : ℝ) / 12))⁻¹ :=
            inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hv_lb
        _ = (n : ℝ) ^ ((1 : ℝ) / 12) := by rw [← Real.rpow_neg hn_pos.le]; congr 1; norm_num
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
  have hbu2 : B_ent ^ 2 * (1 / ((n : ℝ) * z.im ^ 2)) ≤ (16 * 1) * (n : ℝ) ^ (-(17 : ℝ) / 60) := by
    have hv2inv : (z.im ^ 2)⁻¹ ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := by
      have hv2 : (n : ℝ) ^ (-(1 : ℝ) / 6) ≤ z.im ^ 2 := by
        have h := pow_le_pow_left₀ (Real.rpow_pos_of_pos hn_pos _).le hv_lb 2
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ) / 12)) 2, ← Real.rpow_mul hn_pos.le] at h
        exact (by congr 1; norm_num :
          (n : ℝ) ^ (-(1 : ℝ) / 6) = (n : ℝ) ^ (-(1 : ℝ) / 12 * (2 : ℕ))).trans_le h
      calc (z.im ^ 2)⁻¹ ≤ ((n : ℝ) ^ (-(1 : ℝ) / 6))⁻¹ :=
            inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hv2
        _ = (n : ℝ) ^ ((1 : ℝ) / 6) := by rw [← Real.rpow_neg hn_pos.le]; congr 1; norm_num
    have hBsq : B_ent ^ 2 = 16 * (n : ℝ) ^ ((11 : ℝ) / 20) := by
      dsimp only [B_ent]
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((11 : ℝ) / 40)) 2, ← Real.rpow_mul hn_pos.le]
      norm_num
    rw [hBsq, one_div, mul_inv]
    calc 16 * (n : ℝ) ^ ((11 : ℝ) / 20) * ((n : ℝ)⁻¹ * (z.im ^ 2)⁻¹)
        ≤ 16 * (n : ℝ) ^ ((11 : ℝ) / 20) * ((n : ℝ)⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv2inv (by positivity))
            (by positivity)
      _ = (16 * 1) * ((n : ℝ) ^ ((11 : ℝ) / 20) *
            ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 6))) := by
          rw [Real.rpow_neg_one]; ring
      _ = (16 * 1) * (n : ℝ) ^ (-(17 : ℝ) / 60) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 2; norm_num
  set C_pbu : ℝ := ((2 : ℝ) ^ 64 * quadMomentConst 6 * M4 ^ 64 *
    ((1 ^ 2 * C_F1) ^ 64 + (16 * 1) ^ 126 * (1 ^ 2 * C_F1))) / (gap_β / 2) ^ 128
  have hCpbu_nn : 0 ≤ C_pbu := by have := (quadMomentConst_pos 6).le; dsimp only [C_pbu]; positivity
  have hpbu_le : p_bad_u ≤ C_pbu * (n : ℝ) ^ (-(47 : ℝ)) := by
    have ht1 : (F1_bd / (n : ℝ) ^ 2) ^ (2 ^ 6) ≤
        (1 ^ 2 * C_F1) ^ 64 * (n : ℝ) ^ (-(47 : ℝ)) := by
      have h1 := pow_le_pow_left₀ (by positivity) hF1_div 64
      rw [mul_pow (1 ^ 2 * C_F1), ← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ))) 64,
        ← Real.rpow_mul hn_pos.le] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by positivity))
    have ht2 : B_ent ^ (2 * 2 ^ (6 + 1) - 4) * (1 / ((n : ℝ) * z.im)) ^ (2 ^ (6 + 1) - 2) *
          (F1_bd / (n : ℝ) ^ 2) ≤
        (16 * 1) ^ 126 * (1 ^ 2 * C_F1) * (n : ℝ) ^ (-(47 : ℝ)) := by
      have hpeq : B_ent ^ (2 * 2 ^ (6 + 1) - 4) * (1 / ((n : ℝ) * z.im)) ^ (2 ^ (6 + 1) - 2) =
          (B_ent ^ 2 * (1 / ((n : ℝ) * z.im))) ^ 126 := by
        rw [show 2 * 2 ^ (6 + 1) - 4 = 2 * 126 by norm_num,
          show 2 ^ (6 + 1) - 2 = 126 by norm_num, pow_mul, ← mul_pow]
      rw [hpeq]
      have h1 : (B_ent ^ 2 * (1 / ((n : ℝ) * z.im))) ^ 126 ≤
          (16 * 1) ^ 126 * (n : ℝ) ^ (-(231 : ℝ) / 5) := by
        have h := pow_le_pow_left₀ (by positivity) hbu1 126
        rw [mul_pow (16 * 1), ← Real.rpow_natCast ((n : ℝ) ^ (-(11 : ℝ) / 30)) 126,
          ← Real.rpow_mul hn_pos.le] at h
        exact h.trans_eq (by congr 2; norm_num)
      calc (B_ent ^ 2 * (1 / ((n : ℝ) * z.im))) ^ 126 * (F1_bd / (n : ℝ) ^ 2)
          ≤ ((16 * 1) ^ 126 * (n : ℝ) ^ (-(231 : ℝ) / 5)) *
              ((1 ^ 2 * C_F1) * (n : ℝ) ^ (-(1 : ℝ))) :=
            mul_le_mul h1 hF1_div (by positivity) (by positivity)
        _ = (16 * 1) ^ 126 * (1 ^ 2 * C_F1) *
              ((n : ℝ) ^ (-(231 : ℝ) / 5) * (n : ℝ) ^ (-(1 : ℝ))) := by rw [mul_mul_mul_comm]
        _ = (16 * 1) ^ 126 * (1 ^ 2 * C_F1) * (n : ℝ) ^ (-(236 : ℝ) / 5) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
        _ ≤ (16 * 1) ^ 126 * (1 ^ 2 * C_F1) * (n : ℝ) ^ (-(47 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
              (by positivity)
    have h64 : (2 ^ 6 : ℕ) = 64 := by norm_num
    have hsum : (F1_bd / (n : ℝ) ^ 2) ^ 64 +
        B_ent ^ (2 * 2 ^ (6 + 1) - 4) * (1 / ((n : ℝ) * z.im)) ^ (2 ^ (6 + 1) - 2) *
          (F1_bd / (n : ℝ) ^ 2) ≤
        ((1 ^ 2 * C_F1) ^ 64 + (16 * 1) ^ 126 * (1 ^ 2 * C_F1)) * (n : ℝ) ^ (-(47 : ℝ)) := by
      rw [h64] at ht1; exact (add_le_add ht1 ht2).trans_eq (add_mul _ _ _).symm
    have hq6 := (quadMomentConst_pos 6).le
    dsimp only [p_bad_u, q1_mom, C_pbu]
    rw [h64]
    calc ((2 : ℝ) ^ 64 * quadMomentConst 6 * M4 ^ 64 *
            ((F1_bd / (n : ℝ) ^ 2) ^ 64 +
              B_ent ^ (2 * 2 ^ (6 + 1) - 4) * (1 / ((n : ℝ) * z.im)) ^ (2 ^ (6 + 1) - 2) *
                (F1_bd / (n : ℝ) ^ 2))) / (gap_β / 2) ^ 128
        ≤ ((2 : ℝ) ^ 64 * quadMomentConst 6 * M4 ^ 64 *
            (((1 ^ 2 * C_F1) ^ 64 + (16 * 1) ^ 126 * (1 ^ 2 * C_F1)) *
              (n : ℝ) ^ (-(47 : ℝ)))) / (gap_β / 2) ^ 128 := by
          gcongr
      _ = ((2 : ℝ) ^ 64 * quadMomentConst 6 * M4 ^ 64 *
            ((1 ^ 2 * C_F1) ^ 64 + (16 * 1) ^ 126 * (1 ^ 2 * C_F1))) / (gap_β / 2) ^ 128 *
            (n : ℝ) ^ (-(47 : ℝ)) := by ring
  set C_q10 : ℝ := 4 * quadMomentConst 0 * M4 * (1 ^ 2 * C_F1)
  set C_q20 : ℝ := 4 * quadMomentConst 0 * M4 * (1 ^ 2 * C_F2)
  have hq0_nn := (quadMomentConst_pos 0).le
  have hq4_nn := (quadMomentConst_pos 4).le
  have hq10_le : q1_mom 0 ≤ C_q10 * (n : ℝ) ^ (-(1 : ℝ)) := by
    have heq : q1_mom 0 = 4 * quadMomentConst 0 * M4 * (F1_bd / (n : ℝ) ^ 2) := by
      dsimp only [q1_mom]; norm_num; ring
    rw [heq]; dsimp only [C_q10]
    exact (mul_le_mul_of_nonneg_left hF1_div (by positivity)).trans_eq
      (mul_assoc (4 * quadMomentConst 0 * M4) _ _).symm
  have hq20_le : q2_mom 0 ≤ C_q20 * (n : ℝ) ^ (-(1 : ℝ)) := by
    have heq : q2_mom 0 = 4 * quadMomentConst 0 * M4 * (F2_bd / (n : ℝ) ^ 2) := by
      dsimp only [q2_mom]; norm_num; ring
    rw [heq]; dsimp only [C_q20]
    exact (mul_le_mul_of_nonneg_left hF2_div (by positivity)).trans_eq
      (mul_assoc (4 * quadMomentConst 0 * M4) _ _).symm
  set C_q14 : ℝ := (2 : ℝ) ^ 16 * quadMomentConst 4 * M4 ^ 16 *
    ((1 ^ 2 * C_F1) ^ 16 + (16 * 1) ^ 30 * (1 ^ 2 * C_F1))
  set C_q24 : ℝ := (2 : ℝ) ^ 16 * quadMomentConst 4 * M4 ^ 16 *
    ((1 ^ 2 * C_F2) ^ 16 + (16 * 1) ^ 30 * (1 ^ 2 * C_F2))
  have hq14_le : q1_mom 4 ≤ C_q14 * (n : ℝ) ^ (-(1 : ℝ)) := by
    have ht1 : (F1_bd / (n : ℝ) ^ 2) ^ 16 ≤ (1 ^ 2 * C_F1) ^ 16 * (n : ℝ) ^ (-(1 : ℝ)) := by
      have h := pow_le_pow_left₀ (by positivity) hF1_div 16
      rw [mul_pow (1 ^ 2 * C_F1), ← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ))) 16,
        ← Real.rpow_mul hn_pos.le] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by positivity))
    have ht2 : B_ent ^ 60 * (1 / ((n : ℝ) * z.im)) ^ 30 * (F1_bd / (n : ℝ) ^ 2) ≤
        (16 * 1) ^ 30 * (1 ^ 2 * C_F1) * (n : ℝ) ^ (-(1 : ℝ)) := by
      have h1 : B_ent ^ 60 * (1 / ((n : ℝ) * z.im)) ^ 30 ≤ (16 * 1) ^ 30 := by
        rw [show (60 : ℕ) = 2 * 30 by norm_num, pow_mul, ← mul_pow]
        have h := pow_le_pow_left₀ (by positivity) hbu1 30
        rw [mul_pow (16 * 1), ← Real.rpow_natCast ((n : ℝ) ^ (-(11 : ℝ) / 30)) 30,
          ← Real.rpow_mul hn_pos.le] at h
        refine h.trans ?_
        have hr1 : (n : ℝ) ^ (-(11 : ℝ) / 30 * (30 : ℕ)) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_exponent_le hn1
            (show -(11 : ℝ) / 30 * (30 : ℕ) ≤ 0 by norm_num)
        simpa using mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ (16 * (1 : ℝ)) ^ 30)
      exact (mul_le_mul h1 hF1_div (by positivity) (by positivity)).trans_eq
        (mul_assoc ((16 * (1 : ℝ)) ^ 30) _ _).symm
    dsimp only [q1_mom, C_q14]
    have hnorm : (2 ^ 4 : ℕ) = 16 ∧ 2 * 2 ^ (4 + 1) - 4 = 60 ∧ 2 ^ (4 + 1) - 2 = 30 := by norm_num
    rw [hnorm.1, hnorm.2.1, hnorm.2.2]
    exact (mul_le_mul_of_nonneg_left ((add_le_add ht1 ht2).trans_eq (add_mul _ _ _).symm)
      (by positivity)).trans_eq (mul_assoc ((2 : ℝ) ^ 16 * quadMomentConst 4 * M4 ^ 16) _ _).symm
  have hq24_le : q2_mom 4 ≤ C_q24 * (n : ℝ) ^ (-(1 : ℝ)) := by
    have ht1 : (F2_bd / (n : ℝ) ^ 2) ^ 16 ≤ (1 ^ 2 * C_F2) ^ 16 * (n : ℝ) ^ (-(1 : ℝ)) := by
      have h := pow_le_pow_left₀ (by positivity) hF2_div 16
      rw [mul_pow (1 ^ 2 * C_F2), ← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ))) 16,
        ← Real.rpow_mul hn_pos.le] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by positivity))
    have ht2 : B_ent ^ 60 * (1 / ((n : ℝ) * z.im ^ 2)) ^ 30 * (F2_bd / (n : ℝ) ^ 2) ≤
        (16 * 1) ^ 30 * (1 ^ 2 * C_F2) * (n : ℝ) ^ (-(1 : ℝ)) := by
      have h1 : B_ent ^ 60 * (1 / ((n : ℝ) * z.im ^ 2)) ^ 30 ≤ (16 * 1) ^ 30 := by
        rw [show (60 : ℕ) = 2 * 30 by norm_num, pow_mul, ← mul_pow]
        have h := pow_le_pow_left₀ (by positivity) hbu2 30
        rw [mul_pow (16 * 1), ← Real.rpow_natCast ((n : ℝ) ^ (-(17 : ℝ) / 60)) 30,
          ← Real.rpow_mul hn_pos.le] at h
        refine h.trans ?_
        have hr1 : (n : ℝ) ^ (-(17 : ℝ) / 60 * (30 : ℕ)) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_exponent_le hn1
            (show -(17 : ℝ) / 60 * (30 : ℕ) ≤ 0 by norm_num)
        simpa using mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ (16 * (1 : ℝ)) ^ 30)
      exact (mul_le_mul h1 hF2_div (by positivity) (by positivity)).trans_eq
        (mul_assoc ((16 * (1 : ℝ)) ^ 30) _ _).symm
    dsimp only [q2_mom, C_q24]
    have hnorm : (2 ^ 4 : ℕ) = 16 ∧ 2 * 2 ^ (4 + 1) - 4 = 60 ∧ 2 ^ (4 + 1) - 2 = 30 := by norm_num
    rw [hnorm.1, hnorm.2.1, hnorm.2.2]
    exact (mul_le_mul_of_nonneg_left ((add_le_add ht1 ht2).trans_eq (add_mul _ _ _).symm)
      (by positivity)).trans_eq (mul_assoc ((2 : ℝ) ^ 16 * quadMomentConst 4 * M4 ^ 16) _ _).symm
  have hT2_nn : 0 ≤ T2_bd := by dsimp only [T2_bd]; positivity
  have hDu_nn : 0 ≤ D_univ := by dsimp only [D_univ]; positivity
  have hCDu_nn : 0 ≤ C_Du := by dsimp only [C_Du]; positivity
  have hq1_nn (k_q : ℕ) : 0 ≤ q1_mom k_q := by
    have := (quadMomentConst_pos k_q).le; dsimp only [q1_mom]; positivity
  have hq2_nn (k_q : ℕ) : 0 ≤ q2_mom k_q := by
    have := (quadMomentConst_pos k_q).le; dsimp only [q2_mom]; positivity
  have hpbu_nn : 0 ≤ p_bad_u := div_nonneg (hq1_nn 6) (by positivity)
  have hMg2_nn : 0 ≤ M_good2 := by
    dsimp only [M_good2]; have := hq1_nn 0; have := hq2_nn 0; positivity
  set C_Mg2 : ℝ := 2 * ((2 / gap_β) ^ 2 * C_q20 + (2 * 1 * C_F1 / gap_β ^ 2) ^ 2 * C_q10) +
    C_Du ^ 2 * C_pbu
  have hMg2_le : M_good2 ≤ C_Mg2 * (n : ℝ) ^ (-(3 : ℝ)) := by
    have h1 : (2 / ((n : ℝ) * gap_β)) ^ 2 * q2_mom 0 ≤
        (2 / gap_β) ^ 2 * C_q20 * (n : ℝ) ^ (-(3 : ℝ)) := by
      have hfac : (2 / ((n : ℝ) * gap_β)) ^ 2 = (2 / gap_β) ^ 2 * (n : ℝ) ^ (-(2 : ℝ)) := by
        rw [show 2 / ((n : ℝ) * gap_β) = (2 / gap_β) * (n : ℝ)⁻¹ by
            field_simp [hn_pos.ne', hgap.ne'],
          mul_pow, inv_pow, ← Real.rpow_two (n : ℝ), ← Real.rpow_neg hn_pos.le]
      calc (2 / ((n : ℝ) * gap_β)) ^ 2 * q2_mom 0
          ≤ (2 / ((n : ℝ) * gap_β)) ^ 2 * (C_q20 * (n : ℝ) ^ (-(1 : ℝ))) :=
            mul_le_mul_of_nonneg_left hq20_le (by positivity)
        _ = (2 / gap_β) ^ 2 * C_q20 * ((n : ℝ) ^ (-(2 : ℝ)) * (n : ℝ) ^ (-(1 : ℝ))) := by
            rw [hfac, mul_mul_mul_comm]
        _ = (2 / gap_β) ^ 2 * C_q20 * (n : ℝ) ^ (-(3 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
    have h2 : (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 2 * q1_mom 0 ≤
        (2 * 1 * C_F1 / gap_β ^ 2) ^ 2 * C_q10 * (n : ℝ) ^ (-(3 : ℝ)) := by
      have ha : 2 * T2_bd / ((n : ℝ) * gap_β ^ 2) ≤
          (2 * 1 * C_F1 / gap_β ^ 2) * (n : ℝ)⁻¹ := by
        calc 2 * T2_bd / ((n : ℝ) * gap_β ^ 2)
            ≤ 2 * (1 * C_F1) / ((n : ℝ) * gap_β ^ 2) := by gcongr
          _ = (2 * 1 * C_F1 / gap_β ^ 2) * (n : ℝ)⁻¹ := by field_simp [hn_pos.ne', hgap.ne']
      have hcoef : (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 2 ≤
          (2 * 1 * C_F1 / gap_β ^ 2) ^ 2 * (n : ℝ) ^ (-(2 : ℝ)) := by
        have hb := pow_le_pow_left₀ (by positivity) ha 2
        rw [mul_pow (2 * 1 * C_F1 / gap_β ^ 2), inv_pow, ← Real.rpow_two (n : ℝ),
          ← Real.rpow_neg hn_pos.le] at hb
        exact hb
      calc (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 2 * q1_mom 0
          ≤ ((2 * 1 * C_F1 / gap_β ^ 2) ^ 2 * (n : ℝ) ^ (-(2 : ℝ))) *
              (C_q10 * (n : ℝ) ^ (-(1 : ℝ))) :=
            mul_le_mul hcoef hq10_le (hq1_nn 0) (by positivity)
        _ = (2 * 1 * C_F1 / gap_β ^ 2) ^ 2 * C_q10 *
              ((n : ℝ) ^ (-(2 : ℝ)) * (n : ℝ) ^ (-(1 : ℝ))) := by rw [mul_mul_mul_comm]
        _ = (2 * 1 * C_F1 / gap_β ^ 2) ^ 2 * C_q10 * (n : ℝ) ^ (-(3 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
    have h3 : D_univ ^ 2 * p_bad_u ≤ C_Du ^ 2 * C_pbu * (n : ℝ) ^ (-(3 : ℝ)) := by
      have hd2 : D_univ ^ 2 ≤ C_Du ^ 2 * (n : ℝ) ^ (-(11 : ℝ) / 6) := by
        have h := pow_le_pow_left₀ hDu_nn hDu_le 2
        rw [mul_pow C_Du, ← Real.rpow_natCast ((n : ℝ) ^ (-(11 : ℝ) / 12)) 2,
          ← Real.rpow_mul hn_pos.le] at h
        exact h.trans_eq (by congr 2; norm_num)
      calc D_univ ^ 2 * p_bad_u
          ≤ (C_Du ^ 2 * (n : ℝ) ^ (-(11 : ℝ) / 6)) * (C_pbu * (n : ℝ) ^ (-(47 : ℝ))) :=
            mul_le_mul hd2 hpbu_le hpbu_nn (by positivity)
        _ = C_Du ^ 2 * C_pbu * ((n : ℝ) ^ (-(11 : ℝ) / 6) * (n : ℝ) ^ (-(47 : ℝ))) := by
            rw [mul_mul_mul_comm]
        _ = C_Du ^ 2 * C_pbu * (n : ℝ) ^ (-(293 : ℝ) / 6) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
        _ ≤ C_Du ^ 2 * C_pbu * (n : ℝ) ^ (-(3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
              (mul_nonneg (pow_nonneg hCDu_nn 2) hCpbu_nn)
    have h12 := (mul_le_mul_of_nonneg_left ((add_le_add h1 h2).trans_eq (add_mul _ _ _).symm)
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (mul_assoc (2 : ℝ) _ _).symm
    exact (add_le_add h12 h3).trans_eq (add_mul _ _ _).symm
  set C_Mg32 : ℝ := (2 : ℝ) ^ 31 *
    ((2 / gap_β) ^ 32 * C_q24 + (2 * 1 * C_F1 / gap_β ^ 2) ^ 32 * C_q14) + C_Du ^ 32 * C_pbu
  have hDu32_le : D_univ ^ 32 ≤ C_Du ^ 32 := by
    have h := pow_le_pow_left₀ hDu_nn hDu_le 32
    rw [mul_pow C_Du, ← Real.rpow_natCast ((n : ℝ) ^ (-(11 : ℝ) / 12)) 32,
      ← Real.rpow_mul hn_pos.le] at h
    refine h.trans ?_
    have hr1 : (n : ℝ) ^ (-(11 : ℝ) / 12 * (32 : ℕ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1
        (show -(11 : ℝ) / 12 * (32 : ℕ) ≤ 0 by norm_num)
    simpa using mul_le_mul_of_nonneg_left hr1 (pow_nonneg hCDu_nn 32)
  have hMg32_le : M_good32 ≤ C_Mg32 * (n : ℝ) ^ (-(33 : ℝ)) := by
    have h1 : (2 / ((n : ℝ) * gap_β)) ^ 32 * q2_mom 4 ≤
        (2 / gap_β) ^ 32 * C_q24 * (n : ℝ) ^ (-(33 : ℝ)) := by
      have hfac : (2 / ((n : ℝ) * gap_β)) ^ 32 = (2 / gap_β) ^ 32 * (n : ℝ) ^ (-(32 : ℝ)) := by
        rw [show 2 / ((n : ℝ) * gap_β) = (2 / gap_β) * (n : ℝ)⁻¹ by
            field_simp [hn_pos.ne', hgap.ne'],
          mul_pow, inv_pow, ← Real.rpow_natCast (n : ℝ) 32, ← Real.rpow_neg hn_pos.le,
          Nat.cast_ofNat]
      calc (2 / ((n : ℝ) * gap_β)) ^ 32 * q2_mom 4
          ≤ (2 / ((n : ℝ) * gap_β)) ^ 32 * (C_q24 * (n : ℝ) ^ (-(1 : ℝ))) :=
            mul_le_mul_of_nonneg_left hq24_le (by positivity)
        _ = (2 / gap_β) ^ 32 * C_q24 * ((n : ℝ) ^ (-(32 : ℝ)) * (n : ℝ) ^ (-(1 : ℝ))) := by
            rw [hfac, mul_mul_mul_comm]
        _ = (2 / gap_β) ^ 32 * C_q24 * (n : ℝ) ^ (-(33 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
    have h2 : (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 32 * q1_mom 4 ≤
        (2 * 1 * C_F1 / gap_β ^ 2) ^ 32 * C_q14 * (n : ℝ) ^ (-(33 : ℝ)) := by
      have ha : 2 * T2_bd / ((n : ℝ) * gap_β ^ 2) ≤
          (2 * 1 * C_F1 / gap_β ^ 2) * (n : ℝ)⁻¹ := by
        calc 2 * T2_bd / ((n : ℝ) * gap_β ^ 2)
            ≤ 2 * (1 * C_F1) / ((n : ℝ) * gap_β ^ 2) := by gcongr
          _ = (2 * 1 * C_F1 / gap_β ^ 2) * (n : ℝ)⁻¹ := by field_simp [hn_pos.ne', hgap.ne']
      have hcoef : (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 32 ≤
          (2 * 1 * C_F1 / gap_β ^ 2) ^ 32 * (n : ℝ) ^ (-(32 : ℝ)) := by
        have hb := pow_le_pow_left₀ (by positivity) ha 32
        rw [mul_pow (2 * 1 * C_F1 / gap_β ^ 2), inv_pow, ← Real.rpow_natCast (n : ℝ) 32,
          ← Real.rpow_neg hn_pos.le] at hb
        exact hb
      calc (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 32 * q1_mom 4
          ≤ ((2 * 1 * C_F1 / gap_β ^ 2) ^ 32 * (n : ℝ) ^ (-(32 : ℝ))) *
              (C_q14 * (n : ℝ) ^ (-(1 : ℝ))) :=
            mul_le_mul hcoef hq14_le (hq1_nn 4) (by positivity)
        _ = (2 * 1 * C_F1 / gap_β ^ 2) ^ 32 * C_q14 *
              ((n : ℝ) ^ (-(32 : ℝ)) * (n : ℝ) ^ (-(1 : ℝ))) := by rw [mul_mul_mul_comm]
        _ = (2 * 1 * C_F1 / gap_β ^ 2) ^ 32 * C_q14 * (n : ℝ) ^ (-(33 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
    have h3 : D_univ ^ 32 * p_bad_u ≤ C_Du ^ 32 * C_pbu * (n : ℝ) ^ (-(33 : ℝ)) := by
      calc D_univ ^ 32 * p_bad_u
          ≤ C_Du ^ 32 * (C_pbu * (n : ℝ) ^ (-(47 : ℝ))) :=
            mul_le_mul hDu32_le hpbu_le hpbu_nn (pow_nonneg hCDu_nn 32)
        _ = C_Du ^ 32 * C_pbu * (n : ℝ) ^ (-(47 : ℝ)) := (mul_assoc (C_Du ^ 32) _ _).symm
        _ ≤ C_Du ^ 32 * C_pbu * (n : ℝ) ^ (-(33 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
              (mul_nonneg (pow_nonneg hCDu_nn 32) hCpbu_nn)
    have h12 := (mul_le_mul_of_nonneg_left ((add_le_add h1 h2).trans_eq (add_mul _ _ _).symm)
      (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 31)).trans_eq (mul_assoc ((2 : ℝ) ^ 31) _ _).symm
    exact (add_le_add h12 h3).trans_eq (add_mul _ _ _).symm
  have htermA : (n : ℝ) ^ 16 * M_good2 ^ 16 ≤ C_Mg2 ^ 16 * (n : ℝ) ^ (-(32 : ℝ)) := by
    have h1 := pow_le_pow_left₀ hMg2_nn hMg2_le 16
    rw [mul_pow C_Mg2, ← Real.rpow_natCast ((n : ℝ) ^ (-(3 : ℝ))) 16,
      ← Real.rpow_mul hn_pos.le] at h1
    have hpow16 : (n : ℝ) ^ (16 : ℕ) = (n : ℝ) ^ (16 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 16, Nat.cast_ofNat]
    calc (n : ℝ) ^ 16 * M_good2 ^ 16
        ≤ (n : ℝ) ^ 16 * (C_Mg2 ^ 16 * (n : ℝ) ^ (-(3 : ℝ) * (16 : ℕ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_Mg2 ^ 16 * ((n : ℝ) ^ (16 : ℝ) * (n : ℝ) ^ (-(3 : ℝ) * (16 : ℕ))) := by
          rw [mul_left_comm, hpow16]
      _ = C_Mg2 ^ 16 * (n : ℝ) ^ (-(32 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num
  have htermB : (n : ℝ) * M_good32 ≤ C_Mg32 * (n : ℝ) ^ (-(32 : ℝ)) := by
    calc (n : ℝ) * M_good32
        ≤ (n : ℝ) * (C_Mg32 * (n : ℝ) ^ (-(33 : ℝ))) :=
          mul_le_mul_of_nonneg_left hMg32_le hn_pos.le
      _ = C_Mg32 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(33 : ℝ))) := by
          rw [mul_left_comm, Real.rpow_one]
      _ = C_Mg32 * (n : ℝ) ^ (-(32 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num
  have htermC : (n : ℝ) ^ 16 * (D_univ ^ 32 * p₁) ≤
      C_Du ^ 32 * C_pby * (n : ℝ) ^ (-(32 : ℝ)) := by
    have h1 : D_univ ^ 32 * p₁ ≤ C_Du ^ 32 * C_pby * (n : ℝ) ^ (-(50 : ℝ)) :=
      (mul_le_mul hDu32_le hpby_le hp₁_nn (pow_nonneg hCDu_nn 32)).trans_eq
        (mul_assoc (C_Du ^ 32) _ _).symm
    have hpow16 : (n : ℝ) ^ (16 : ℕ) = (n : ℝ) ^ (16 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 16, Nat.cast_ofNat]
    calc (n : ℝ) ^ 16 * (D_univ ^ 32 * p₁)
        ≤ (n : ℝ) ^ 16 * (C_Du ^ 32 * C_pby * (n : ℝ) ^ (-(50 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_Du ^ 32 * C_pby * ((n : ℝ) ^ (16 : ℝ) * (n : ℝ) ^ (-(50 : ℝ))) := by
          rw [mul_left_comm, hpow16]
      _ = C_Du ^ 32 * C_pby * (n : ℝ) ^ (-(34 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num
      _ ≤ C_Du ^ 32 * C_pby * (n : ℝ) ^ (-(32 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
            (mul_nonneg (pow_nonneg hCDu_nn 32) hCpby)
  have htermD : (n : ℝ) * (D_univ ^ 32 * p₁) ≤
      C_Du ^ 32 * C_pby * (n : ℝ) ^ (-(32 : ℝ)) := by
    have hn_le16 : (n : ℝ) ≤ (n : ℝ) ^ 16 := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ 16 := pow_le_pow_right₀ hn1 (by norm_num)
    exact (mul_le_mul_of_nonneg_right hn_le16 (mul_nonneg (pow_nonneg hDu_nn 32) hp₁_nn)).trans
      htermC
  have hb16 := (burkholderEvenConst_pos 16).le
  have hsum : (n : ℝ) ^ 16 * (M_good2 ^ 16 + D_univ ^ 32 * p₁) +
        (n : ℝ) * (M_good32 + D_univ ^ 32 * p₁) ≤
      (C_Mg2 ^ 16 + C_Mg32 + 2 * C_Du ^ 32 * C_pby) * (n : ℝ) ^ (-(32 : ℝ)) := by
    rw [mul_add ((n : ℝ) ^ 16), mul_add (n : ℝ)]
    have hfac (a b c d r : ℝ) : (a * r + c * d * r) + (b * r + c * d * r) =
        (a + b + 2 * c * d) * r := by ring
    exact (add_le_add (add_le_add htermA htermC) (add_le_add htermB htermD)).trans_eq
      (hfac (C_Mg2 ^ 16) C_Mg32 (C_Du ^ 32) C_pby ((n : ℝ) ^ (-(32 : ℝ))))
  have hmain := mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ (2 : ℝ) ^ 48 * burkholderEvenConst 16)
  rw [← mul_assoc] at hmain
  have hconst_eq :
      (2 : ℝ) ^ 48 * burkholderEvenConst 16 *
          (C_Mg2 ^ 16 + C_Mg32 + 2 * C_Du ^ 32 * C_pby) + 1 =
        lowerStage2Mom32Const M4 C_F1 C_F2 C_pby := rfl
  have hbase := lowerStage2_fluc_moment32_tD_le hZ hZ_bdd hB1 hM4 hz hδ hre hN₁ hp₁_nn hN_small
    hStage1
  refine hbase.trans ?_
  rw [← hconst_eq, add_mul, one_mul]
  exact le_add_of_le_of_nonneg hmain (Real.rpow_pos_of_pos hn_pos _).le

end ProbabilityTheory
