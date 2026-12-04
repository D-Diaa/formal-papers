module

public import PaperLib.Probability.SpikedSampleCovariance.SilversteinEdge

/-!
# Empirical Stieltjes Transforms, Real-Axis Companion Inversion, and Nested i.i.d. Integrability

This module provides reusable (under standard Lean axioms) infrastructure in
`namespace PaperLib.ProbabilityTheory` for
asymptotic spectral estimation in spiked sample covariance and two-stage product ensembles:

1. **Nested i.i.d. uniform fourth-moment integrability and half-sample schedules**:
   every standardized finite-fourth-moment i.i.d. array satisfies `1 ≤ M₄` (hence `0 < M₄`) and
   has uniformly fourth-moment integrable top-left slices `nestedMatrixSlice X (p k) (n k)` along
   arbitrary dimension schedules; Marchenko–Pastur schedules transfer cleanly under half-sampling
   (`n k / 2`), even truncation (`2 * (n k / 2)`), and sample-size doubling (`2 * m k`).
2. **Real-axis companion Stieltjes transform and Silverstein inversion**:
   the real-axis companion Stieltjes transform `companionStieltjesReal c μ z` satisfies the exact
   inversion identity `companionStieltjesReal c (generalizedMarchenkoPasturMeasure c H)
   (silversteinPsi c H x) = -x⁻¹` above `silversteinSpikeThreshold c H`, yielding the two-stage
   recovery identity `-(companionStieltjesReal c F₂ ((y₁ / α) ^ 2) * √((y₁ / α) ^ 2))⁻¹ = α`.
3. **Leave-`S`-out empirical Stieltjes and companion Stieltjes consistency**:
   for positive-semidefinite random matrices with limiting spectral distribution `F`, bulk edge
   control above `upperSupportEdge F`, and separation of unexcluded spikes from `zSeq → z`,
   `empiricalStieltjesExclude`, `companionEmpiricalStieltjesExclude`,
   `upperTailEmpiricalStieltjes`, `upperTailCompanionStieltjes`, and the inverse / square-root
   estimators converge in probability to their deterministic real-axis limits.

## Main declarations

- `IsStandardizedFourthMomentIIDArray.hasUniformFourthMomentIntegrability_nestedMatrixSlice`,
  `IsStandardizedFourthMomentIIDArray.one_le_fourthMomentBound`,
  `IsStandardizedFourthMomentIIDArray.fourthMomentBound_pos`:
  uniform fourth-moment integrability and moment lower bound for nested i.i.d. arrays.
- `IsMarchenkoPasturSchedule.halfSample`, `IsMarchenkoPasturSchedule.evenDropOne`,
  `IsMarchenkoPasturSchedule.twoMul`, `IsMarchenkoPasturSchedule.of_twoMul`,
  `isMarchenkoPasturSchedule_twoMul_iff`:
  half-sample, even-truncation, and sample-doubling schedule transfers.
- `companionStieltjesReal`, `companionStieltjesReal_le_neg_inv`, `companionStieltjesReal_neg`,
  `companionStieltjesReal_generalizedMarchenkoPasturMeasure_silversteinPsi`,
  `neg_inv_companionStieltjesReal_generalizedMarchenkoPasturMeasure_silversteinPsi`,
  `twoStage_neg_inv_companionStieltjesReal_div_sqrt`:
  real-axis companion Stieltjes transform and one- and two-stage Silverstein inversion identities.
- `empiricalStieltjesExclude`, `companionEmpiricalStieltjesExclude`,
  `upperTailEmpiricalStieltjes`, `upperTailCompanionStieltjes`,
  `HasLimitingSpectralDistributionInProb.tendstoInMeasure_integral_of_continuous_eq_const`,
  `tendstoInMeasure_empiricalStieltjesExclude`,
  `tendstoInMeasure_companionEmpiricalStieltjesExclude`,
  `tendstoInMeasure_upperTailCompanionStieltjes`,
  `tendstoInMeasure_upperTailCompanionStieltjes_const`,
  `tendstoInMeasure_neg_inv_companionEmpiricalStieltjesExclude`,
  `tendstoInMeasure_neg_inv_mul_sqrt_companionEmpiricalStieltjesExclude`,
  `tendstoInMeasure_neg_inv_mul_sqrt_upperTailCompanionStieltjes`:
  leave-`S`-out and upper-tail empirical Stieltjes consistency theorems.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.ProbabilityTheory

/-! ### Nested i.i.d. uniform fourth-moment integrability and half-sample schedules -/

section NestedIIDAndSchedules

private lemma setLIntegral_pow_four_tail_eq_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (R : ℝ) :
    (∫⁻ ω in {ω : Ω | R < |Y ω|}, ENNReal.ofReal ((Y ω) ^ 4) ∂P) =
      ∫⁻ x : ℝ, ({x : ℝ | R < |x|}).indicator (fun t ↦ ENNReal.ofReal (t ^ 4)) x ∂(P.map Y) := by
  let Y' : Ω → ℝ := hY.mk Y
  have hY'_meas : Measurable Y' := hY.measurable_mk
  have hYY' : Y =ᵐ[P] Y' := hY.ae_eq_mk
  have hset_ae : ({ω : Ω | R < |Y ω|} : Set Ω) =ᵐ[P] {ω : Ω | R < |Y' ω|} :=
    hYY'.mono fun _ hω ↦ by simp [hω]
  have hmeas_tail : MeasurableSet {x : ℝ | R < |x|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hmeas_pre : MeasurableSet {ω : Ω | R < |Y' ω|} := hY'_meas hmeas_tail
  have hmeas_g : Measurable (({x : ℝ | R < |x|}).indicator (fun t : ℝ ↦ ENNReal.ofReal (t ^ 4))) :=
    (ENNReal.continuous_ofReal.measurable.comp (continuous_pow 4).measurable).indicator hmeas_tail
  calc
    (∫⁻ ω in {ω : Ω | R < |Y ω|}, ENNReal.ofReal ((Y ω) ^ 4) ∂P)
        = ∫⁻ ω in {ω : Ω | R < |Y' ω|}, ENNReal.ofReal ((Y ω) ^ 4) ∂P := by
          rw [Measure.restrict_congr_set hset_ae]
    _ = ∫⁻ ω in {ω : Ω | R < |Y' ω|}, ENNReal.ofReal ((Y' ω) ^ 4) ∂P :=
          lintegral_congr_ae <| (ae_restrict_of_ae hYY').mono fun _ hω ↦ by dsimp only; rw [hω]
    _ = ∫⁻ ω, ({x : ℝ | R < |x|}).indicator (fun t ↦ ENNReal.ofReal (t ^ 4)) (Y' ω) ∂P := by
          rw [← lintegral_indicator hmeas_pre]
          exact lintegral_congr fun ω ↦ by by_cases hω : R < |Y' ω| <;> simp [hω]
    _ = ∫⁻ ω, ({x : ℝ | R < |x|}).indicator (fun t ↦ ENNReal.ofReal (t ^ 4)) (Y ω) ∂P :=
          lintegral_congr_ae <| hYY'.symm.mono fun _ hω ↦ by dsimp only; rw [hω]
    _ = ∫⁻ x : ℝ, ({x : ℝ | R < |x|}).indicator (fun t ↦ ENNReal.ofReal (t ^ 4)) x ∂(P.map Y) :=
          (lintegral_map' hmeas_g.aemeasurable hY).symm

/-- Every sequence of top-left slices `nestedMatrixSlice X (p k) (n k)` of a standardized
fourth-moment i.i.d. array satisfies `HasUniformFourthMomentIntegrability`. -/
theorem IsStandardizedFourthMomentIIDArray.hasUniformFourthMomentIntegrability_nestedMatrixSlice
    {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℕ × ℕ → ℝ} {P : Measure Ω} {M₄ : ℝ}
    (hX : IsStandardizedFourthMomentIIDArray X P M₄) (p n : ℕ → ℕ) :
    HasUniformFourthMomentIntegrability (fun k ↦ nestedMatrixSlice X (p k) (n k)) P := by
  rw [isStandardizedFourthMomentIIDArray_iff] at hX
  rcases hX with ⟨_, hid, hint1, _, _, hint4, _⟩
  let f : Ω → ℝ := fun ω ↦ X ω (0, 0)
  let μ : Measure ℝ := P.map f
  let b : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (x ^ 4)
  have hb_meas : Measurable b := by fun_prop
  let g : ℕ → ℝ → ℝ≥0∞ := fun m x ↦ ({t : ℝ | (m + 1 : ℝ) < |t|}).indicator b x
  have hbound_fin : ∫⁻ x : ℝ, b x ∂μ ≠ ⊤ := by
    dsimp only [μ]
    rw [lintegral_map' hb_meas.aemeasurable hint1.aestronglyMeasurable.aemeasurable]
    have hfin := hint4.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)] at hfin
    exact hfin.ne
  have hg_lim : ∀ᵐ x ∂μ, Tendsto (fun m : ℕ ↦ g m x) atTop (𝓝 0) :=
    ae_of_all _ fun x ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt |x|
      refine tendsto_const_nhds.congr' <| (eventually_ge_atTop N).mono fun m hm ↦ ?_
      have hm' : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      simp [g, show ¬ ((m + 1 : ℝ) < |x|) by linarith]
  have htend : Tendsto (fun m : ℕ ↦ ∫⁻ x : ℝ, g m x ∂μ) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence b
        (fun m ↦ hb_meas.indicator (isOpen_lt continuous_const continuous_abs).measurableSet)
        (fun m ↦ ae_of_all _ fun x ↦ Set.indicator_le_self _ _ x) hbound_fin hg_lim
  rw [hasUniformFourthMomentIntegrability_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  refine ⟨(N + 1 : ℝ), by positivity, fun k i j ↦ ?_⟩
  have hid_ij := hid (i.val, j.val)
  have htail := setLIntegral_pow_four_tail_eq_map hid_ij.aemeasurable_fst (N + 1 : ℝ)
  rw [hid_ij.map_eq] at htail
  simpa only [nestedMatrixSlice_apply] using htail.trans_le hN.le

/-- On a probability space, the fourth-moment bound `M₄` of any standardized fourth-moment i.i.d.
array satisfies `1 ≤ M₄`. -/
theorem IsStandardizedFourthMomentIIDArray.one_le_fourthMomentBound
    {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℕ × ℕ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {M₄ : ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) : 1 ≤ M₄ := by
  rw [isStandardizedFourthMomentIIDArray_iff] at hX
  rcases hX with ⟨_, _, hint1, _, hvar, hint4, hle4⟩
  have hsq_int : Integrable (fun ω ↦ (X ω (0, 0)) ^ 2) P :=
    (hint4.add (integrable_const (1 : ℝ))).mono' (hint1.aestronglyMeasurable.pow 2) <|
      ae_of_all _ fun ω ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg ((X ω (0, 0)) ^ 2 - 1)]
  have hle_int : ∫ ω, (2 * (X ω (0, 0)) ^ 2 - 1) ∂P ≤ ∫ ω, (X ω (0, 0)) ^ 4 ∂P :=
    integral_mono ((hsq_int.const_mul 2).sub (integrable_const 1)) hint4 fun ω ↦ by
      nlinarith [sq_nonneg ((X ω (0, 0)) ^ 2 - 1)]
  have hlhs : ∫ ω, (2 * (X ω (0, 0)) ^ 2 - 1) ∂P = 1 := by
    rw [integral_sub (hsq_int.const_mul 2) (integrable_const 1), integral_const_mul, hvar,
      integral_const, probReal_univ, one_smul]; norm_num
  linarith

/-- On a probability space, the fourth-moment bound `M₄` of any standardized fourth-moment i.i.d.
array is strictly positive. -/
theorem IsStandardizedFourthMomentIIDArray.fourthMomentBound_pos
    {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℕ × ℕ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {M₄ : ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) : 0 < M₄ :=
  zero_lt_one.trans_le (IsStandardizedFourthMomentIIDArray.one_le_fourthMomentBound hX)

/-- Doubling the sample size sequence halves the limiting aspect ratio in a Marchenko–Pastur
schedule. -/
theorem IsMarchenkoPasturSchedule.twoMul {p m : ℕ → ℕ} {c : ℝ}
    (h : IsMarchenkoPasturSchedule p m (2 * c)) :
    IsMarchenkoPasturSchedule p (fun k ↦ 2 * m k) c := by
  rw [isMarchenkoPasturSchedule_iff]
  refine ⟨h.featureDim_pos, fun k ↦ Nat.mul_pos two_pos (h.sampleSize_pos k),
    tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left (m k) two_pos) h.tendsto_sampleSize_atTop,
    by linarith [h.aspectRatio_pos], ?_⟩
  have hlim := h.tendsto_aspectRatio.div_const (2 : ℝ)
  rw [show (2 * c) / 2 = c by ring] at hlim
  exact hlim.congr fun k ↦ by push_cast; ring

/-- Conversely, a Marchenko–Pastur schedule with even sample sizes `2 * m k` and aspect ratio `c`
yields a schedule for `m k` with aspect ratio `2 * c`. -/
theorem IsMarchenkoPasturSchedule.of_twoMul {p m : ℕ → ℕ} {c : ℝ}
    (h : IsMarchenkoPasturSchedule p (fun k ↦ 2 * m k) c) :
    IsMarchenkoPasturSchedule p m (2 * c) := by
  rw [isMarchenkoPasturSchedule_iff]
  refine ⟨h.featureDim_pos, fun k ↦ by have := h.sampleSize_pos k; omega, ?_,
    mul_pos two_pos h.aspectRatio_pos,
    (h.tendsto_aspectRatio.const_mul (2 : ℝ)).congr fun k ↦ by push_cast; ring⟩
  rw [tendsto_atTop_atTop]; intro b
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp h.tendsto_sampleSize_atTop (2 * b)
  exact ⟨N, fun k hk ↦ by have := hN k hk; omega⟩

/-- Equivalence between Marchenko–Pastur schedules at sample sizes `2 * m k` (aspect ratio `c`)
and `m k` (aspect ratio `2 * c`). -/
theorem isMarchenkoPasturSchedule_twoMul_iff {p m : ℕ → ℕ} {c : ℝ} :
    IsMarchenkoPasturSchedule p (fun k ↦ 2 * m k) c ↔
      IsMarchenkoPasturSchedule p m (2 * c) :=
  ⟨IsMarchenkoPasturSchedule.of_twoMul, IsMarchenkoPasturSchedule.twoMul⟩

/-- Halving the sample size sequence (`n k / 2`) doubles the limiting aspect ratio in a
Marchenko–Pastur schedule whenever `2 ≤ n k` for all `k`. -/
theorem IsMarchenkoPasturSchedule.halfSample {p n : ℕ → ℕ} {c : ℝ}
    (h : IsMarchenkoPasturSchedule p n c) (hn2 : ∀ k, 2 ≤ n k) :
    IsMarchenkoPasturSchedule p (fun k ↦ n k / 2) (2 * c) := by
  have hm_pos : ∀ k, 0 < n k / 2 := fun k ↦ by have := hn2 k; omega
  have hm_top : Tendsto (fun k ↦ n k / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp h.tendsto_sampleSize_atTop (2 * b)
    exact ⟨N, fun k hk ↦ by have := hN k hk; omega⟩
  have hratio : Tendsto (fun k ↦ (n k : ℝ) / ((n k / 2 : ℕ) : ℝ)) atTop (𝓝 (2 : ℝ)) := by
    have hinv0 : Tendsto (fun k ↦ (1 : ℝ) / ((n k / 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm_top)
    have hupper : Tendsto (fun k ↦ (2 : ℝ) + 1 / ((n k / 2 : ℕ) : ℝ)) atTop (𝓝 2) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (2 : ℝ))).add hinv0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun k ↦ ?_)
      (fun k ↦ ?_)
    · rw [le_div_iff₀ (Nat.cast_pos.mpr (hm_pos k))]
      exact_mod_cast (show 2 * (n k / 2) ≤ n k by omega)
    · have hpos : (0 : ℝ) < ((n k / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (hm_pos k)
      rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
      exact_mod_cast (show n k ≤ 2 * (n k / 2) + 1 by omega)
  rw [isMarchenkoPasturSchedule_iff]
  refine ⟨h.featureDim_pos, hm_pos, hm_top, mul_pos two_pos h.aspectRatio_pos, ?_⟩
  have hmul := h.tendsto_aspectRatio.mul hratio
  rw [mul_comm c 2] at hmul
  exact hmul.congr fun k ↦ by
    have hn_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (h.sampleSize_pos k).ne'
    field_simp [hn_ne]

/-- Dropping at most one observation to make sample sizes even (`2 * (n k / 2)`) preserves a
Marchenko–Pastur schedule whenever `2 ≤ n k` for all `k`. -/
theorem IsMarchenkoPasturSchedule.evenDropOne {p n : ℕ → ℕ} {c : ℝ}
    (h : IsMarchenkoPasturSchedule p n c) (hn2 : ∀ k, 2 ≤ n k) :
    IsMarchenkoPasturSchedule p (fun k ↦ 2 * (n k / 2)) c :=
  IsMarchenkoPasturSchedule.twoMul (IsMarchenkoPasturSchedule.halfSample h hn2)

end NestedIIDAndSchedules

/-! ### Real-axis companion Stieltjes transform and Silverstein inversion -/

section CompanionStieltjesReal

/-- Real-axis companion Stieltjes transform
`m̃_{c, μ}(z) = c ∫ (t - z)⁻¹ dμ(t) + (c - 1) / z`. -/
noncomputable def companionStieltjesReal (c : ℝ) (μ : Measure ℝ) (z : ℝ) : ℝ :=
  c * (∫ t : ℝ, (t - z)⁻¹ ∂μ) + (c - 1) / z

/-- Definitional expansion of `companionStieltjesReal`. -/
theorem companionStieltjesReal_def (c : ℝ) (μ : Measure ℝ) (z : ℝ) :
    companionStieltjesReal c μ z = c * (∫ t : ℝ, (t - z)⁻¹ ∂μ) + (c - 1) / z := (rfl)

/-- At `c = 0`, `companionStieltjesReal 0 μ z = -z⁻¹`. -/
@[simp, grind =]
theorem companionStieltjesReal_zero_left (μ : Measure ℝ) (z : ℝ) :
    companionStieltjesReal 0 μ z = -z⁻¹ := by
  rw [companionStieltjesReal_def, zero_mul, zero_add, zero_sub, neg_div, one_div]

/-- At `c = 1`, `companionStieltjesReal 1 μ z = ∫ t, (t - z)⁻¹ ∂μ`. -/
@[simp, grind =]
theorem companionStieltjesReal_one_left (μ : Measure ℝ) (z : ℝ) :
    companionStieltjesReal 1 μ z = ∫ t : ℝ, (t - z)⁻¹ ∂μ := by
  rw [companionStieltjesReal_def, one_mul, sub_self, zero_div, add_zero]

/-- Evaluation of `companionStieltjesReal` at a Dirac measure `Measure.dirac a`. -/
@[simp, grind =]
theorem companionStieltjesReal_dirac (c a z : ℝ) :
    companionStieltjesReal c (Measure.dirac a) z = c * (a - z)⁻¹ + (c - 1) / z := by
  rw [companionStieltjesReal_def, integral_dirac]

/-- Above `upperSupportEdge F`, the real-axis companion Stieltjes transform satisfies
`companionStieltjesReal c F z ≤ -z⁻¹` for every `0 ≤ c`. -/
theorem companionStieltjesReal_le_neg_inv {F : Measure ℝ} (hF : IsCompactNonnegProbMeasure F)
    {c z : ℝ} (hc : 0 ≤ c) (hz : upperSupportEdge F < z) :
    companionStieltjesReal c F z ≤ -z⁻¹ := by
  have := hF.isProbabilityMeasure
  have hz_pos : 0 < z := hF.upperSupportEdge_nonneg.trans_lt hz
  have hint : Integrable (fun t : ℝ ↦ (t - z)⁻¹) F :=
    hF.integrable_of_continuousOn <| ContinuousOn.inv₀
      (continuousOn_id.sub continuousOn_const) fun _ ht ↦ sub_ne_zero.mpr (ht.2.trans_lt hz).ne
  have hle : ∫ t : ℝ, (t - z)⁻¹ ∂F ≤ -z⁻¹ := by
    calc ∫ t : ℝ, (t - z)⁻¹ ∂F ≤ ∫ _ : ℝ, -z⁻¹ ∂F :=
          integral_mono_ae hint (integrable_const _) <|
            hF.ae_mem_Icc_upperSupportEdge.mono fun t ⟨ht0, htu⟩ ↦ by
              dsimp only
              rw [show (t - z)⁻¹ = -(z - t)⁻¹ by rw [← neg_sub z t, inv_neg], neg_le_neg_iff]
              exact inv_anti₀ (sub_pos.mpr (htu.trans_lt hz)) (by linarith)
      _ = -z⁻¹ := by simp
  rw [companionStieltjesReal_def]
  have halg : c * (-z⁻¹) + (c - 1) / z = -z⁻¹ := by field_simp [hz_pos.ne']; ring
  linarith [mul_le_mul_of_nonneg_left hle hc]

/-- Above `upperSupportEdge F`, `companionStieltjesReal c F z` is strictly negative for `0 ≤ c`. -/
theorem companionStieltjesReal_neg {F : Measure ℝ} (hF : IsCompactNonnegProbMeasure F)
    {c z : ℝ} (hc : 0 ≤ c) (hz : upperSupportEdge F < z) :
    companionStieltjesReal c F z < 0 :=
  (companionStieltjesReal_le_neg_inv hF hc hz).trans_lt <|
    neg_lt_zero.mpr (inv_pos.mpr (hF.upperSupportEdge_nonneg.trans_lt hz))

/-- **Real-axis Silverstein inversion identity**: for `0 < c`, `IsCompactNonnegProbMeasure H`, and
`silversteinSpikeThreshold c H < x`,
`companionStieltjesReal c (generalizedMarchenkoPasturMeasure c H) (silversteinPsi c H x) = -x⁻¹`.
-/
theorem companionStieltjesReal_generalizedMarchenkoPasturMeasure_silversteinPsi
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H) {c x : ℝ} (hc : 0 < c)
    (hx : silversteinSpikeThreshold c H < x) :
    companionStieltjesReal c (generalizedMarchenkoPasturMeasure c H) (silversteinPsi c H x) =
      -x⁻¹ := by
  let μ := generalizedMarchenkoPasturMeasure c H
  let y := silversteinPsi c H x
  have hμ := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hc hH
  have := hμ.isProbabilityMeasure
  have hx_pos : 0 < x := hH.upperSupportEdge_nonneg.trans_lt
    ((upperSupportEdge_le_silversteinSpikeThreshold hH c).trans_lt hx)
  have huμ_y : upperSupportEdge μ < y :=
    upperSupportEdge_generalizedMarchenkoPasturMeasure_lt_silversteinPsi hH hc hx
  have hy_pos : 0 < y := hμ.upperSupportEdge_nonneg.trans_lt huμ_y
  have hint_sub : Integrable (fun s : ℝ ↦ (s - y)⁻¹) μ :=
    hμ.integrable_of_continuousOn (ContinuousOn.inv₀
      (continuousOn_id.sub continuousOn_const) fun _ hs ↦ by linarith [hs.2])
  have hint_rel : ∫ s : ℝ, s / (y - s) ∂μ = -y * (∫ s : ℝ, (s - y)⁻¹ ∂μ) - 1 := by
    have hcongr : (∫ s : ℝ, s / (y - s) ∂μ) = ∫ s : ℝ, (-y * (s - y)⁻¹ - 1) ∂μ :=
      integral_congr_ae <| hμ.ae_mem_Icc_upperSupportEdge.mono fun s ⟨_, hsu⟩ ↦ by
        field_simp [sub_ne_zero.mpr (hsu.trans_lt huμ_y).ne',
          sub_ne_zero.mpr (hsu.trans_lt huμ_y).ne]; ring
    rw [hcongr, integral_sub (hint_sub.const_mul (-y)) (integrable_const 1), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hself : silversteinPsi c μ y = y ^ 2 / x :=
    silversteinPsi_generalizedMarchenkoPasturMeasure_self hH hc hx
  rw [silversteinPsi_def, hint_rel] at hself
  rw [companionStieltjesReal_def]
  have hmul : -y ^ 2 * (c * (∫ s : ℝ, (s - y)⁻¹ ∂μ) + (c - 1) / y) = -y ^ 2 * (-x⁻¹) := by
    rw [show -y ^ 2 * (c * (∫ s : ℝ, (s - y)⁻¹ ∂μ) + (c - 1) / y) =
        y * (1 + c * (-y * (∫ s : ℝ, (s - y)⁻¹ ∂μ) - 1)) by field_simp [hy_pos.ne']; ring, hself]
    field_simp [hx_pos.ne']
  exact mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 hy_pos.ne')) hmul

/-- Exact spike recovery via negative reciprocal of the real-axis companion Stieltjes transform:
`-(companionStieltjesReal c (generalizedMarchenkoPasturMeasure c H) (silversteinPsi c H x))⁻¹ = x`.
-/
theorem neg_inv_companionStieltjesReal_generalizedMarchenkoPasturMeasure_silversteinPsi
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H) {c x : ℝ} (hc : 0 < c)
    (hx : silversteinSpikeThreshold c H < x) :
    -(companionStieltjesReal c (generalizedMarchenkoPasturMeasure c H)
        (silversteinPsi c H x))⁻¹ = x := by
  rw [companionStieltjesReal_generalizedMarchenkoPasturMeasure_silversteinPsi hH hc hx,
    inv_neg, neg_neg, inv_inv]

/-- **Two-stage Silverstein spike recovery identity**: for `0 < c`, `IsCompactNonnegProbMeasure H`,
`0 < α`, and a doubly supercritical spike `α` with `y₁ = ψ_{c, H₂}(α²)` and `y₂ = (y₁ / α)²`,
`-(companionStieltjesReal c F₂ y₂ * √y₂)⁻¹ = α`, where `H₂ = H.map (· ^ 2)`,
`F₁ = F_{c, H₂}`, and `F₂ = F_{c, F₁}`. -/
theorem twoStage_neg_inv_companionStieltjesReal_div_sqrt
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H) {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (h1 : silversteinSpikeThreshold c (Measure.map (fun t : ℝ ↦ t ^ 2) H) < α ^ 2)
    (h2 : silversteinSpikeThreshold c
        (generalizedMarchenkoPasturMeasure c (Measure.map (fun t : ℝ ↦ t ^ 2) H)) <
      silversteinPsi c (Measure.map (fun t : ℝ ↦ t ^ 2) H) (α ^ 2)) :
    -(companionStieltjesReal c
        (generalizedMarchenkoPasturMeasure c
          (generalizedMarchenkoPasturMeasure c (Measure.map (fun t : ℝ ↦ t ^ 2) H)))
        ((silversteinPsi c (Measure.map (fun t : ℝ ↦ t ^ 2) H) (α ^ 2) / α) ^ 2) *
      Real.sqrt ((silversteinPsi c (Measure.map (fun t : ℝ ↦ t ^ 2) H) (α ^ 2) / α) ^ 2))⁻¹ =
      α := by
  let H₂ := Measure.map (fun t : ℝ ↦ t ^ 2) H
  let F₁ := generalizedMarchenkoPasturMeasure c H₂
  let y₁ := silversteinPsi c H₂ (α ^ 2)
  have hH₂ : IsCompactNonnegProbMeasure H₂ := hH.map_sq
  have hF₁ : IsCompactNonnegProbMeasure F₁ :=
    isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hc hH₂
  have hy₁_pos : 0 < y₁ := silversteinPsi_pos_of_gt_spikeThreshold hH₂ hc.le h1
  have hm₂ : companionStieltjesReal c (generalizedMarchenkoPasturMeasure c F₁) ((y₁ / α) ^ 2) =
      -y₁⁻¹ := by
    rw [show (y₁ / α) ^ 2 = silversteinPsi c F₁ y₁ by
      rw [silversteinPsi_generalizedMarchenkoPasturMeasure_self hH₂ hc h1, div_pow]]
    exact companionStieltjesReal_generalizedMarchenkoPasturMeasure_silversteinPsi hF₁ hc h2
  change -(companionStieltjesReal c (generalizedMarchenkoPasturMeasure c F₁) ((y₁ / α) ^ 2) *
    Real.sqrt ((y₁ / α) ^ 2))⁻¹ = α
  rw [hm₂, Real.sqrt_sq (div_nonneg hy₁_pos.le hα.le),
    show -y₁⁻¹ * (y₁ / α) = -α⁻¹ by field_simp [hy₁_pos.ne', hα.ne'], inv_neg, neg_neg, inv_inv]

/-- Concrete witness: `companionStieltjesReal 1 (Measure.dirac 1) 2 = -1`. -/
theorem companionStieltjesReal_one_dirac_one_two :
    companionStieltjesReal 1 (Measure.dirac 1) 2 = -1 := by
  simp; norm_num

end CompanionStieltjesReal

/-! ### Leave-`S`-out empirical Stieltjes transforms and consistency in probability -/

section EmpiricalStieltjesDefs

/-- Leave-`S`-out empirical Stieltjes transform of a real Hermitian matrix `M`, averaging
`(λ_i - z)⁻¹` over all decreasingly ordered eigenvalues `i : Fin p` with `i.val ∉ S`,
normalized by `(p - S.card)⁻¹`. -/
noncomputable def empiricalStieltjesExclude {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (S : Finset ℕ) (z : ℝ) : ℝ :=
  ((p - S.card : ℕ) : ℝ)⁻¹ *
    ∑ i : Fin p, if i.val ∈ S then 0 else (hM.nthEigenvalue i.val - z)⁻¹

/-- Definitional expansion of `empiricalStieltjesExclude`. -/
theorem empiricalStieltjesExclude_def {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (S : Finset ℕ) (z : ℝ) :
    empiricalStieltjesExclude hM S z =
      ((p - S.card : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin p, if i.val ∈ S then 0 else (hM.nthEigenvalue i.val - z)⁻¹ := (rfl)

/-- For `S = ∅`, `empiricalStieltjesExclude` averages `(λ_i - z)⁻¹` over all `p` eigenvalues. -/
@[simp, grind =]
theorem empiricalStieltjesExclude_empty {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (z : ℝ) :
    empiricalStieltjesExclude hM ∅ z = (p : ℝ)⁻¹ * ∑ i : Fin p, (hM.nthEigenvalue i.val - z)⁻¹ := by
  simp [empiricalStieltjesExclude_def]

private lemma integral_spectralMeasure_eq_sum_nthEigenvalue {p : ℕ} [Nonempty (Fin p)]
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    ∫ t : ℝ, f t ∂(M.spectralMeasure hM : Measure ℝ) =
      (p : ℝ)⁻¹ * ∑ i : Fin p, f (hM.nthEigenvalue i.val) := by
  rw [Matrix.integral_spectralMeasure_eq_sum_eigenvalues₀ M hM f,
    ← Equiv.sum_comp (finCongr (Fintype.card_fin p).symm), smul_eq_mul]
  congr 1
  · rw [Fintype.card_fin]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.val < Fintype.card (Fin p) := by simp
    rw [hM.nthEigenvalue_of_lt hi]; rfl

/-- For `S = ∅` and nonempty `Fin p`, `empiricalStieltjesExclude` coincides with the real-axis
Stieltjes integral of the empirical spectral measure. -/
theorem empiricalStieltjesExclude_empty_eq_integral_spectralMeasure {p : ℕ} [Nonempty (Fin p)]
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsHermitian) (z : ℝ) :
    empiricalStieltjesExclude hM ∅ z =
      ∫ t : ℝ, (t - z)⁻¹ ∂(M.spectralMeasure hM : Measure ℝ) := by
  rw [empiricalStieltjesExclude_empty,
    integral_spectralMeasure_eq_sum_nthEigenvalue hM (fun t ↦ (t - z)⁻¹)]

/-- `empiricalStieltjesExclude` depends only on the characteristic polynomial of `M`. -/
theorem empiricalStieltjesExclude_eq_of_charpoly_eq {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hchar : A.charpoly = B.charpoly)
    (S : Finset ℕ) (z : ℝ) :
    empiricalStieltjesExclude hA S z = empiricalStieltjesExclude hB S z := by
  simp only [empiricalStieltjesExclude_def, hA.nthEigenvalue_eq_of_charpoly_eq hB hchar]

/-- Leave-`S`-out companion empirical Stieltjes transform
`c * empiricalStieltjesExclude hM S z + (c - 1) / z`. -/
noncomputable def companionEmpiricalStieltjesExclude {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (c : ℝ) (S : Finset ℕ) (z : ℝ) : ℝ :=
  c * empiricalStieltjesExclude hM S z + (c - 1) / z

/-- Definitional expansion of `companionEmpiricalStieltjesExclude`. -/
theorem companionEmpiricalStieltjesExclude_def {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (c : ℝ) (S : Finset ℕ) (z : ℝ) :
    companionEmpiricalStieltjesExclude hM c S z =
      c * empiricalStieltjesExclude hM S z + (c - 1) / z := (rfl)

/-- At `c = 0`, `companionEmpiricalStieltjesExclude hM 0 S z = -z⁻¹`. -/
@[simp, grind =]
theorem companionEmpiricalStieltjesExclude_zero_left {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (S : Finset ℕ) (z : ℝ) :
    companionEmpiricalStieltjesExclude hM 0 S z = -z⁻¹ := by
  rw [companionEmpiricalStieltjesExclude_def, zero_mul, zero_add, zero_sub, neg_div, one_div]

/-- At `c = 1`, `companionEmpiricalStieltjesExclude hM 1 S z = empiricalStieltjesExclude hM S z`. -/
@[simp, grind =]
theorem companionEmpiricalStieltjesExclude_one_left {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (S : Finset ℕ) (z : ℝ) :
    companionEmpiricalStieltjesExclude hM 1 S z = empiricalStieltjesExclude hM S z := by
  rw [companionEmpiricalStieltjesExclude_def, one_mul, sub_self, zero_div, add_zero]

/-- `companionEmpiricalStieltjesExclude` depends only on the characteristic polynomial of `M`. -/
theorem companionEmpiricalStieltjesExclude_eq_of_charpoly_eq {p : ℕ}
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hchar : A.charpoly = B.charpoly) (c : ℝ) (S : Finset ℕ) (z : ℝ) :
    companionEmpiricalStieltjesExclude hA c S z = companionEmpiricalStieltjesExclude hB c S z := by
  rw [companionEmpiricalStieltjesExclude_def, companionEmpiricalStieltjesExclude_def,
    empiricalStieltjesExclude_eq_of_charpoly_eq hA hB hchar]

/-- Upper-tail empirical Stieltjes transform excluding the top `j + 1` eigenvalues
(`0, 1, …, j`), i.e., averaging `(λ_i - z)⁻¹` over `i > j` with denominator `p - (j + 1)`. -/
noncomputable def upperTailEmpiricalStieltjes {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (j : ℕ) (z : ℝ) : ℝ :=
  empiricalStieltjesExclude hM (Finset.range (j + 1)) z

/-- Definitional expansion of `upperTailEmpiricalStieltjes`. -/
theorem upperTailEmpiricalStieltjes_def {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (j : ℕ) (z : ℝ) :
    upperTailEmpiricalStieltjes hM j z =
      empiricalStieltjesExclude hM (Finset.range (j + 1)) z := (rfl)

/-- Explicit sum representation of `upperTailEmpiricalStieltjes` over indices `j < i.val`. -/
theorem upperTailEmpiricalStieltjes_eq {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (j : ℕ) (z : ℝ) :
    upperTailEmpiricalStieltjes hM j z =
      ((p - (j + 1) : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin p, if j < i.val then (hM.nthEigenvalue i.val - z)⁻¹ else 0 := by
  rw [upperTailEmpiricalStieltjes_def, empiricalStieltjesExclude_def, Finset.card_range]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : j < i.val
  · simp [hi, Finset.mem_range, show ¬ i.val < j + 1 by omega]
  · simp [hi, Finset.mem_range, show i.val < j + 1 by omega]

/-- Upper-tail companion empirical Stieltjes transform excluding the top `j + 1` eigenvalues. -/
noncomputable def upperTailCompanionStieltjes {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (c : ℝ) (j : ℕ) (z : ℝ) : ℝ :=
  companionEmpiricalStieltjesExclude hM c (Finset.range (j + 1)) z

/-- Definitional expansion of `upperTailCompanionStieltjes`. -/
theorem upperTailCompanionStieltjes_def {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (c : ℝ) (j : ℕ) (z : ℝ) :
    upperTailCompanionStieltjes hM c j z =
      companionEmpiricalStieltjesExclude hM c (Finset.range (j + 1)) z := (rfl)

/-- Concrete evaluation on the `2 × 2` identity matrix: excluding index `0` at `z = 2` gives `-1`.
-/
theorem empiricalStieltjesExclude_one_fin2 :
    empiricalStieltjesExclude (Matrix.isHermitian_one (n := Fin 2) (α := ℝ)) {0} 2 = -1 := by
  have heig : ∀ i : Fin 2,
      (Matrix.isHermitian_one (n := Fin 2) (α := ℝ)).nthEigenvalue i.val = 1 := by
    intro i
    have hi : i.val < Fintype.card (Fin 2) := by simpa using i.isLt
    rw [(Matrix.isHermitian_one (n := Fin 2) (α := ℝ)).nthEigenvalue_of_lt hi]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    let k : Fin 2 := e ⟨i.val, hi⟩
    have hmul := (Matrix.isHermitian_one (n := Fin 2) (α := ℝ)).mulVec_eigenvectorBasis k
    have hne : ⇑((Matrix.isHermitian_one (n := Fin 2) (α := ℝ)).eigenvectorBasis k) ≠
        (0 : Fin 2 → ℝ) := fun h0 ↦
      (Matrix.isHermitian_one (n := Fin 2) (α := ℝ)).eigenvectorBasis.orthonormal.ne_zero
        k (WithLp.ofLp_injective 2 h0)
    rw [Matrix.one_mulVec] at hmul
    have hv : (Matrix.isHermitian_one (n := Fin 2) (α := ℝ)).eigenvalues k = 1 :=
      (smul_left_injective ℝ hne (by simpa [one_smul] using hmul)).symm
    have hspec :=
      (Matrix.isHermitian_one (n := Fin 2) (α := ℝ)).eigenvalues_apply_equivOfCardEq ⟨i.val, hi⟩
    exact hspec.symm.trans hv
  rw [empiricalStieltjesExclude_def]
  simp [Fin.sum_univ_two, heig]; norm_num

end EmpiricalStieltjesDefs

/-! #### Convergence-in-measure continuous mapping and step-function Portmanteau lemma -/

section EmpiricalStieltjesProofHelpers

private lemma tendstoInMeasure_const_seq {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [PseudoMetricSpace E] {a : ℕ → E} {a₀ : E} (ha : Tendsto a atTop (𝓝 a₀)) :
    TendstoInMeasure P (fun k (_ : Ω) ↦ a k) atTop (fun _ ↦ a₀) := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε
  refine tendsto_const_nhds.congr' <|
    ((tendsto_iff_dist_tendsto_zero.mp ha).eventually (gt_mem_nhds hε)).mono fun k hk ↦ ?_
  have hempty : {_ω : Ω | ε ≤ dist (a k) a₀} = ∅ := by ext _; simp [not_le.mpr hk]
  dsimp only; rw [hempty, measure_empty]

private lemma tendstoInMeasure_prodMk_const {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [PseudoMetricSpace E] [PseudoMetricSpace F] {ι : Type*} {l : Filter ι}
    {f : ι → Ω → E} {g : ι → Ω → F} {a : E} {b : F}
    (hf : TendstoInMeasure P f l (fun _ ↦ a)) (hg : TendstoInMeasure P g l (fun _ ↦ b)) :
    TendstoInMeasure P (fun i ω ↦ (f i ω, g i ω)) l (fun _ ↦ (a, b)) := by
  rw [tendstoInMeasure_iff_dist] at hf hg ⊢; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hf ε hε).add (hg ε hε)) (fun _ ↦ bot_le) fun i ↦
    (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simpa only [Set.mem_ofPred_eq, Prod.dist_eq, le_sup_iff, Set.mem_union] using hω

private lemma tendstoInMeasure_comp_continuousAt_const {Ω E F : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [PseudoMetricSpace E] [PseudoMetricSpace F] {ι : Type*} {l : Filter ι}
    {f : ι → Ω → E} {a : E} {φ : E → F}
    (hf : TendstoInMeasure P f l (fun _ ↦ a)) (hφ : ContinuousAt φ a) :
    TendstoInMeasure P (fun i ω ↦ φ (f i ω)) l (fun _ ↦ φ a) := by
  rw [tendstoInMeasure_iff_dist] at hf ⊢; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf δ hδ_pos)
    (fun _ ↦ bot_le) fun i ↦ measure_mono fun ω hω ↦ by
      by_contra hlt; exact not_lt.mpr hω (hδ (not_le.mp hlt))

private lemma tendstoInMeasure_finset_sum_const {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} {l : Filter ι} (s : Finset α) {f : α → ι → Ω → ℝ} {a : α → ℝ}
    (hf : ∀ x ∈ s, TendstoInMeasure P (f x) l (fun _ ↦ a x)) :
    TendstoInMeasure P (fun i ω ↦ ∑ x ∈ s, f x i ω) l (fun _ ↦ ∑ x ∈ s, a x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [tendstoInMeasure_iff_dist]; intro ε hε
    simpa [not_le.mpr hε] using tendsto_const_nhds (x := (0 : ℝ≥0∞)) (f := l)
  | insert x s hx ih =>
    have hadd := tendstoInMeasure_comp_continuousAt_const (φ := fun q : ℝ × ℝ ↦ q.1 + q.2)
      (tendstoInMeasure_prodMk_const (hf x (Finset.mem_insert_self x s))
        (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)))
      continuous_add.continuousAt
    simpa only [Finset.sum_insert hx] using hadd

private lemma exists_atom_free_in_Ioo_local (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) : ∃ t ∈ Ioo a b, μ {t} = 0 := by
  have hcount : Set.Countable {t : ℝ | 0 < μ {t}} := by
    simpa [Set.ofPred_eq_eq_singleton] using
      Measure.countable_meas_level_set_pos (μ := μ) measurable_id
  have hunc : ¬ (Ioo a b).Countable := fun hc ↦
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' <| by
      simpa [Real.volume_Ioo] using hc.measure_zero (μ := volume)
  obtain ⟨t, ht, ht0⟩ := Set.not_subset.mp (fun hsub ↦ hunc (hcount.mono hsub))
  exact ⟨t, ht, nonpos_iff_eq_zero.mp (le_of_not_gt ht0)⟩

private noncomputable def stepApprox (x : ℕ → ℝ) (g : ℝ → ℝ) (M : ℕ) (t : ℝ) : ℝ :=
  g (x M) - ∑ m ∈ Finset.range M, (g (x (m + 1)) - g (x m)) *
    (Iic (x m)).indicator (fun _ : ℝ ↦ (1 : ℝ)) t

private lemma stepApprox_eval {x : ℕ → ℝ} (hx : StrictMono x) (g : ℝ → ℝ) (M : ℕ) (t : ℝ) :
    (t ≤ x 0 → stepApprox x g M t = g (x 0)) ∧
    (x M < t → stepApprox x g M t = g (x M)) ∧
    (∀ j < M, x j < t → t ≤ x (j + 1) → stepApprox x g M t = g (x (j + 1))) := by
  refine ⟨fun ht0 ↦ ?_, fun htM ↦ ?_, fun j hj hlt hle ↦ ?_⟩
  · have hsum : ∑ m ∈ Finset.range M, (g (x (m + 1)) - g (x m)) *
        (Iic (x m)).indicator (fun _ : ℝ ↦ (1 : ℝ)) t =
        ∑ m ∈ Finset.range M, (g (x (m + 1)) - g (x m)) :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [Set.indicator_of_mem (ht0.trans (hx.monotone (Nat.zero_le m))), mul_one]
    rw [stepApprox, hsum, Finset.sum_range_sub (fun m ↦ g (x m)) M]; ring
  · have hsum : ∑ m ∈ Finset.range M, (g (x (m + 1)) - g (x m)) *
        (Iic (x m)).indicator (fun _ : ℝ ↦ (1 : ℝ)) t = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [Set.indicator_of_notMem
          (not_le.mpr ((hx (Finset.mem_range.mp hm)).trans htM)), mul_zero]
    rw [stepApprox, hsum, sub_zero]
  · rw [stepApprox, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hj)]
    have hfirst : ∑ m ∈ Finset.range (j + 1), (g (x (m + 1)) - g (x m)) *
        (Iic (x m)).indicator (fun _ : ℝ ↦ (1 : ℝ)) t = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [Set.indicator_of_notMem (not_le.mpr ((hx.monotone hmj).trans_lt hlt)), mul_zero]
    have hsecond : ∑ m ∈ Finset.Ico (j + 1) M, (g (x (m + 1)) - g (x m)) *
        (Iic (x m)).indicator (fun _ : ℝ ↦ (1 : ℝ)) t = g (x M) - g (x (j + 1)) := by
      have hcongr : ∑ m ∈ Finset.Ico (j + 1) M, (g (x (m + 1)) - g (x m)) *
          (Iic (x m)).indicator (fun _ : ℝ ↦ (1 : ℝ)) t =
          ∑ m ∈ Finset.Ico (j + 1) M, (g (x (m + 1)) - g (x m)) :=
        Finset.sum_congr rfl fun m hm ↦ by
          rw [Set.indicator_of_mem (hle.trans (hx.monotone (Finset.mem_Ico.mp hm).1)), mul_one]
      have hsplit := Finset.sum_range_add_sum_Ico (fun m ↦ g (x (m + 1)) - g (x m))
        (Nat.succ_le_of_lt hj)
      rw [Finset.sum_range_sub (fun m ↦ g (x m)) M,
        Finset.sum_range_sub (fun m ↦ g (x m)) (j + 1)] at hsplit
      linarith
    rw [hfirst, zero_add, hsecond]; ring

private lemma real_trichotomy_grid {x : ℕ → ℝ} (M : ℕ) (t : ℝ) :
    t ≤ x 0 ∨ x M < t ∨ ∃ j < M, x j < t ∧ t ≤ x (j + 1) := by
  induction M with
  | zero => exact (le_or_gt t (x 0)).imp id Or.inl
  | succ M ih =>
    rcases ih with h0 | hM | ⟨j, hj, h1, h2⟩
    · exact Or.inl h0
    · rcases le_or_gt t (x (M + 1)) with hle | hgt
      · exact Or.inr (Or.inr ⟨M, Nat.lt_succ_self M, hM, hle⟩)
      · exact Or.inr (Or.inl hgt)
    · exact Or.inr (Or.inr ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩)

private lemma integral_stepApprox_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (x : ℕ → ℝ) (g : ℝ → ℝ) (M : ℕ) :
    ∫ t : ℝ, stepApprox x g M t ∂μ =
      g (x M) - ∑ m ∈ Finset.range M, (g (x (m + 1)) - g (x m)) * cdf μ (x m) := by
  have hint_term : ∀ m ∈ Finset.range M, Integrable (fun t : ℝ ↦
      (g (x (m + 1)) - g (x m)) * (Iic (x m)).indicator (fun _ : ℝ ↦ (1 : ℝ)) t) μ :=
    fun m _ ↦ ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).const_mul _
  dsimp only [stepApprox]
  rw [integral_sub (integrable_const _) (integrable_finsetSum _ hint_term),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ hint_term]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_const_mul, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
    mul_one, cdf_eq_real]

private lemma integrable_of_continuous_eq_const {μ : Measure ℝ} [IsFiniteMeasure μ]
    {g : ℝ → ℝ} (hg_cont : Continuous g) {a b : ℝ} (hab : a ≤ b)
    (hg_left : ∀ t ≤ a, g t = g a) (hg_right : ∀ t, b ≤ t → g t = g b) :
    Integrable g μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hg_cont.continuousOn
  refine Integrable.of_bound hg_cont.aestronglyMeasurable C (ae_of_all _ fun t ↦ ?_)
  rcases le_or_gt t a with hta | hta
  · rw [hg_left t hta]; exact hC a ⟨le_rfl, hab⟩
  · rcases le_or_gt b t with hbt | hbt
    · rw [hg_right t hbt]; exact hC b ⟨hab, le_rfl⟩
    · exact hC t ⟨hta.le, hbt.le⟩

/-- **Portmanteau integral transfer in probability**: if the empirical spectral distribution of a
sequence of random real Hermitian matrices converges in probability to `F`, then for every
continuous function `g : ℝ → ℝ` that is constant outside a compact interval `[a, b]`, the
empirical spectral integral `∫ g d(spectralMeasure (A k ω))` converges in probability to
`∫ g dF`. -/
theorem HasLimitingSpectralDistributionInProb.tendstoInMeasure_integral_of_continuous_eq_const
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    {A : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ} {hA : ∀ k ω, (A k ω).IsHermitian}
    {F : Measure ℝ} (hlsd : HasLimitingSpectralDistributionInProb P hA F)
    {g : ℝ → ℝ} (hg_cont : Continuous g) {a b : ℝ} (hab : a < b)
    (hg_left : ∀ t ≤ a, g t = g a) (hg_right : ∀ t, b ≤ t → g t = g b) :
    TendstoInMeasure P
      (fun k ω ↦ ∫ t : ℝ, g t ∂((A k ω).spectralMeasure (hA k ω) : Measure ℝ))
      atTop (fun _ ↦ ∫ t : ℝ, g t ∂F) := by
  rw [hasLimitingSpectralDistributionInProb_iff] at hlsd
  have := hlsd.1
  rw [tendstoInMeasure_iff_norm]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := a - 1) (b := b + 1)).uniformContinuousOn_of_continuous
      hg_cont.continuousOn) (ε / 3) (by positivity)
  let h : ℝ := min (δ / 3) (1 / 2)
  have hh_pos : 0 < h := lt_min (by positivity) (by norm_num)
  have hh_le_half : h ≤ 1 / 2 := min_le_right _ _
  have hh_le_δ : 3 * h ≤ δ := by linarith [min_le_left (δ / 3) (1 / 2)]
  obtain ⟨M, hM⟩ := exists_nat_gt ((b - a) / h + 1)
  have hM_bound : b ≤ a - h + (M : ℝ) * h := by
    have h2 := mul_lt_mul_of_pos_right hM hh_pos
    rw [add_mul, div_mul_cancel₀ _ hh_pos.ne', one_mul] at h2; linarith
  have hex : ∀ m : ℕ, ∃ y ∈ Ioo (a - h + (m : ℝ) * h) (a + (m : ℝ) * h), F {y} = 0 := fun m ↦
    exists_atom_free_in_Ioo_local F (by linarith)
  choose x hx_mem hx_zero using hex
  have hx_mono : StrictMono x := strictMono_nat_of_lt_succ fun m ↦ by
    have h1 := (hx_mem m).2; have h2 := (hx_mem (m + 1)).1; push_cast at h2; linarith
  have hx0_le : x 0 ≤ a := by have := (hx_mem 0).2; simp at this; exact this.le
  have hx0_ge : a - 1 ≤ x 0 := by have := (hx_mem 0).1; simp at this; linarith
  have hb_le_xM : b ≤ x M := hM_bound.trans (hx_mem M).1.le
  have happrox : ∀ t : ℝ, |g t - stepApprox x g M t| ≤ ε / 3 := fun t ↦ by
    have hev := stepApprox_eval hx_mono g M t
    rcases real_trichotomy_grid M t with ht0 | htM | ⟨j, hj, hlt, hle⟩
    · rw [hev.1 ht0, hg_left t (ht0.trans hx0_le), hg_left (x 0) hx0_le, sub_self, abs_zero]
      positivity
    · rw [hev.2.1 htM, hg_right t (hb_le_xM.trans htM.le), hg_right (x M) hb_le_xM, sub_self,
        abs_zero]; positivity
    · rw [hev.2.2 j hj hlt hle]
      rcases le_or_gt b t with hbt | hbt
      · rw [hg_right t hbt, hg_right (x (j + 1)) (hbt.trans hle), sub_self, abs_zero]; positivity
      · have h1 := (hx_mem j).1; have h2 := (hx_mem (j + 1)).2; push_cast at h2
        have hdist : dist t (x (j + 1)) < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
        have ht_mem : t ∈ Icc (a - 1) (b + 1) :=
          ⟨by linarith [hx_mono.monotone (Nat.zero_le j)], by linarith⟩
        have hxj_mem : x (j + 1) ∈ Icc (a - 1) (b + 1) :=
          ⟨by linarith [hx_mono.monotone (Nat.zero_le (j + 1))], by linarith⟩
        have hd := hδ t ht_mem (x (j + 1)) hxj_mem hdist
        rw [Real.dist_eq] at hd; exact hd.le
  have hΦ_int : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      |∫ t : ℝ, g t ∂μ - ∫ t : ℝ, stepApprox x g M t ∂μ| ≤ ε / 3 := fun μ _ ↦ by
    have hg_int := integrable_of_continuous_eq_const (μ := μ) hg_cont hab.le hg_left hg_right
    have hΦ_int' : Integrable (stepApprox x g M) μ := (integrable_const _).sub <|
      integrable_finsetSum _ fun _ _ ↦
        ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).const_mul _
    rw [← integral_sub hg_int hΦ_int']
    calc |∫ t : ℝ, (g t - stepApprox x g M t) ∂μ|
        = ‖∫ t : ℝ, (g t - stepApprox x g M t) ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t : ℝ, ‖g t - stepApprox x g M t‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, (ε / 3) ∂μ := integral_mono (hg_int.sub hΦ_int').norm (integrable_const _)
          fun t ↦ by simpa [Real.norm_eq_abs] using happrox t
      _ = ε / 3 := by simp
  have hsum_lim : TendstoInMeasure P
      (fun k ω ↦ ∑ m ∈ Finset.range M, (g (x (m + 1)) - g (x m)) *
        cdf ((A k ω).spectralMeasure (hA k ω) : Measure ℝ) (x m))
      atTop
      (fun _ ↦ ∑ m ∈ Finset.range M, (g (x (m + 1)) - g (x m)) * cdf F (x m)) :=
    tendstoInMeasure_finset_sum_const (Finset.range M) fun m _ ↦
      tendstoInMeasure_comp_continuousAt_const (hlsd.2 (x m) (hx_zero m))
        (continuous_const.mul continuous_id).continuousAt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendstoInMeasure_iff_norm.mp hsum_lim) (ε / 3) (by positivity))
    (fun _ ↦ bot_le) fun k ↦ measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  have h1 := hΦ_int ((A k ω).spectralMeasure (hA k ω) : Measure ℝ)
  have h2 := hΦ_int F
  have hdiff : |∫ t : ℝ, stepApprox x g M t ∂((A k ω).spectralMeasure (hA k ω) : Measure ℝ) -
      ∫ t : ℝ, stepApprox x g M t ∂F| =
      |(∑ m ∈ Finset.range M, (g (x (m + 1)) - g (x m)) *
          cdf ((A k ω).spectralMeasure (hA k ω) : Measure ℝ) (x m)) -
        (∑ m ∈ Finset.range M, (g (x (m + 1)) - g (x m)) * cdf F (x m))| := by
    rw [integral_stepApprox_eq, integral_stepApprox_eq,
      show (g (x M) - ∑ m ∈ Finset.range M, (g (x (m + 1)) - g (x m)) *
            cdf ((A k ω).spectralMeasure (hA k ω) : Measure ℝ) (x m)) -
          (g (x M) - ∑ m ∈ Finset.range M, (g (x (m + 1)) - g (x m)) * cdf F (x m)) =
        -((∑ m ∈ Finset.range M, (g (x (m + 1)) - g (x m)) *
            cdf ((A k ω).spectralMeasure (hA k ω) : Measure ℝ) (x m)) -
          (∑ m ∈ Finset.range M, (g (x (m + 1)) - g (x m)) * cdf F (x m))) by ring, abs_neg]
  have htri1 := abs_sub_le (∫ t : ℝ, g t ∂((A k ω).spectralMeasure (hA k ω) : Measure ℝ))
    (∫ t : ℝ, stepApprox x g M t ∂((A k ω).spectralMeasure (hA k ω) : Measure ℝ))
    (∫ t : ℝ, g t ∂F)
  have htri2 := abs_sub_le
    (∫ t : ℝ, stepApprox x g M t ∂((A k ω).spectralMeasure (hA k ω) : Measure ℝ))
    (∫ t : ℝ, stepApprox x g M t ∂F) (∫ t : ℝ, g t ∂F)
  rw [abs_sub_comm (∫ t : ℝ, stepApprox x g M t ∂F)] at htri2
  linarith

private lemma clampedStieltjes_continuous {u z Δ : ℝ} (hu : 0 ≤ u) (hΔ : 0 < Δ)
    (huz : u + Δ < z) : Continuous (fun t : ℝ ↦ (max 0 (min t (u + Δ)) - z)⁻¹) :=
  Continuous.inv₀ ((continuous_const.max (continuous_id.min continuous_const)).sub continuous_const)
    fun t ↦ sub_ne_zero.mpr (by
      have h0 : (0 : ℝ) ≤ u + Δ := by linarith
      linarith [max_le h0 (min_le_right t (u + Δ))])

private lemma clampedStieltjes_abs_le {u z Δ : ℝ} (hu : 0 ≤ u) (hΔ : 0 < Δ)
    (huz : u + 2 * Δ ≤ z) (t : ℝ) :
    |(max 0 (min t (u + Δ)) - z)⁻¹| ≤ Δ⁻¹ := by
  have h0 : (0 : ℝ) ≤ u + Δ := by linarith
  have hpos : Δ ≤ z - max 0 (min t (u + Δ)) := by linarith [max_le h0 (min_le_right t (u + Δ))]
  rw [abs_inv, abs_sub_comm, abs_of_pos (hΔ.trans_le hpos)]
  exact inv_anti₀ hΔ hpos

private lemma inv_sub_inv_bound {x z w Δ δz : ℝ} (hΔ : 0 < Δ) (hw : |w - z| < δz)
    (h1 : Δ ≤ w - x) (h2 : Δ ≤ z - x) : |(x - w)⁻¹ - (x - z)⁻¹| ≤ δz / Δ ^ 2 := by
  have h1p : 0 < w - x := hΔ.trans_le h1
  have h2p : 0 < z - x := hΔ.trans_le h2
  have halg : (x - w)⁻¹ - (x - z)⁻¹ = (w - z) / ((w - x) * (z - x)) := by
    field_simp [show x - w ≠ 0 by linarith, show x - z ≠ 0 by linarith, h1p.ne', h2p.ne']; ring
  rw [halg, abs_div, abs_of_pos (mul_pos h1p h2p)]
  exact div_le_div₀ (by linarith [abs_nonneg (w - z)]) hw.le (sq_pos_of_pos hΔ)
    ((sq Δ).symm ▸ mul_le_mul h1 h2 hΔ.le h1p.le)

private lemma empiricalStieltjesExclude_error_bound {p r : ℕ}
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef) {S : Finset ℕ}
    {u z w Δ δz : ℝ} (hu : 0 ≤ u) (hΔ : 0 < Δ) (huz : u + 3 * Δ ≤ z)
    (hδz_le : δz ≤ Δ) (hw : |w - z| < δz) (hpS : S.card < p)
    (hbulk : hM.isHermitian.nthEigenvalue r ≤ u + Δ)
    {η : ℕ → ℝ} (hη_pos : ∀ i ∈ (Finset.range r).filter (· ∉ S), 0 < η i)
    (hsep : ∀ i ∈ (Finset.range r).filter (· ∉ S),
      η i ≤ |hM.isHermitian.nthEigenvalue i - w|) :
    let g : ℝ → ℝ := fun t ↦ (max 0 (min t (u + Δ)) - z)⁻¹
    let Iemp : ℝ := (p : ℝ)⁻¹ * ∑ i : Fin p, g (hM.isHermitian.nthEigenvalue i.val)
    |empiricalStieltjesExclude hM.isHermitian S w - Iemp| ≤
      ((p - S.card : ℕ) : ℝ)⁻¹ * (∑ i ∈ (Finset.range r).filter (· ∉ S), (η i)⁻¹) +
        (S.card : ℝ) * Δ⁻¹ / ((p - S.card : ℕ) : ℝ) +
        δz / Δ ^ 2 + ((r + S.card : ℕ) : ℝ) * Δ⁻¹ / (p : ℝ) := by
  intro g Iemp
  let m : ℕ := p - S.card
  let lam : Fin p → ℝ := fun i ↦ hM.isHermitian.nthEigenvalue i.val
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hpS)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hpS)
  have hbulk_eig : ∀ i : Fin p, r ≤ i.val → 0 ≤ lam i ∧ lam i ≤ u + Δ := fun i hi ↦
    ⟨hM.nthEigenvalue_nonneg i.val, (hM.nthEigenvalue_antitone hi).trans hbulk⟩
  let Ahead : ℝ := ∑ i : Fin p, if i.val < r ∧ i.val ∉ S then (lam i - w)⁻¹ else 0
  let Bw : ℝ := ∑ i : Fin p, if r ≤ i.val ∧ i.val ∉ S then (lam i - w)⁻¹ else 0
  let Bz : ℝ := ∑ i : Fin p, if r ≤ i.val ∧ i.val ∉ S then (lam i - z)⁻¹ else 0
  have hsplit :
      empiricalStieltjesExclude hM.isHermitian S w = (m : ℝ)⁻¹ * Ahead + (m : ℝ)⁻¹ * Bw := by
    rw [empiricalStieltjesExclude_def, ← mul_add]; congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hiS : i.val ∈ S
    · simp [hiS]
    · rcases lt_or_ge i.val r with hir | hir <;> simp [lam, hiS, hir, not_le.mpr, not_lt.mpr]
  have hT1 : |(m : ℝ)⁻¹ * Ahead| ≤
      (m : ℝ)⁻¹ * ∑ i ∈ (Finset.range r).filter (· ∉ S), (η i)⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm_pos.le)
    have hsub : Finset.image (fun i : Fin p ↦ i.val)
        (Finset.univ.filter fun i : Fin p ↦ i.val < r ∧ i.val ∉ S) ⊆
        (Finset.range r).filter (· ∉ S) := fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, h2⟩
    calc |Ahead| ≤ ∑ i : Fin p, |if i.val < r ∧ i.val ∉ S then (lam i - w)⁻¹ else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin p, if i.val < r ∧ i.val ∉ S then (η i.val)⁻¹ else 0 :=
          Finset.sum_le_sum fun i _ ↦ by
            by_cases hc : i.val < r ∧ i.val ∉ S
            · have hmem : i.val ∈ (Finset.range r).filter (· ∉ S) :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc.1, hc.2⟩
              simpa [lam, hc, abs_inv] using inv_anti₀ (hη_pos i.val hmem) (hsep i.val hmem)
            · simp [hc]
      _ = ∑ j ∈ Finset.image (fun i : Fin p ↦ i.val)
            (Finset.univ.filter fun i : Fin p ↦ i.val < r ∧ i.val ∉ S), (η j)⁻¹ := by
          rw [← Finset.sum_filter, Finset.sum_image fun _ _ _ _ h ↦ Fin.ext h]
      _ ≤ ∑ j ∈ (Finset.range r).filter (· ∉ S), (η j)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ inv_nonneg.mpr (hη_pos j hj).le
  have hT2 : |((m : ℝ)⁻¹ - (p : ℝ)⁻¹) * Bw| ≤ (S.card : ℝ) * Δ⁻¹ / (m : ℝ) := by
    have hBw : |Bw| ≤ (p : ℝ) * Δ⁻¹ :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ by
        by_cases hc : r ≤ i.val ∧ i.val ∉ S
        · have hgt : Δ ≤ w - lam i := by linarith [(hbulk_eig i hc.1).2, (abs_lt.mp hw).1]
          simpa [hc, abs_inv, abs_sub_comm, abs_of_pos (hΔ.trans_le hgt)] using inv_anti₀ hΔ hgt
        · simp [hc, inv_nonneg.mpr hΔ.le]).trans_eq (by simp)
    have hcoef : (m : ℝ)⁻¹ - (p : ℝ)⁻¹ = (S.card : ℝ) / ((m : ℝ) * (p : ℝ)) := by
      have hcast : (m : ℝ) = (p : ℝ) - (S.card : ℝ) := Nat.cast_sub hpS.le
      rw [hcast]; field_simp [hm_pos.ne', hp_pos.ne',
        show (p : ℝ) - (S.card : ℝ) ≠ 0 by rw [← hcast]; exact hm_pos.ne']; ring
    rw [abs_mul, hcoef, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hBw (by positivity)).trans_eq
      (by field_simp [hm_pos.ne', hp_pos.ne'])
  have hT3 : |(p : ℝ)⁻¹ * Bw - (p : ℝ)⁻¹ * Bz| ≤ δz / Δ ^ 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
    have hsum_le : |Bw - Bz| ≤ (p : ℝ) * (δz / Δ ^ 2) := by
      rw [show Bw - Bz = ∑ i : Fin p,
        if r ≤ i.val ∧ i.val ∉ S then (lam i - w)⁻¹ - (lam i - z)⁻¹ else 0 by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases hc : r ≤ i.val ∧ i.val ∉ S <;> simp [hc]]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ by
        by_cases hc : r ≤ i.val ∧ i.val ∉ S
        · simpa [hc] using inv_sub_inv_bound hΔ hw
            (by linarith [(hbulk_eig i hc.1).2, (abs_lt.mp hw).1])
            (by linarith [(hbulk_eig i hc.1).2])
        · simp [hc, div_nonneg (by linarith [abs_nonneg (w - z)] : 0 ≤ δz) (sq_nonneg Δ)]).trans_eq
        (by simp)
    exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hp_pos.le)).trans_eq
      (by field_simp [hp_pos.ne'])
  have hT4 : |(p : ℝ)⁻¹ * Bz - Iemp| ≤ ((r + S.card : ℕ) : ℝ) * Δ⁻¹ / (p : ℝ) := by
    let bad : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ i.val < r ∨ i.val ∈ S
    have hcard_bad : bad.card ≤ r + S.card := by
      have hsub : Finset.image (fun i : Fin p ↦ i.val) bad ⊆ Finset.range r ∪ S := fun j hj ↦ by
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        simpa [Finset.mem_union, Finset.mem_range] using (Finset.mem_filter.mp hi).2
      calc bad.card = (Finset.image (fun i : Fin p ↦ i.val) bad).card :=
            (Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext h).symm
        _ ≤ (Finset.range r ∪ S).card := Finset.card_le_card hsub
        _ ≤ (Finset.range r).card + S.card := Finset.card_union_le _ _
        _ = r + S.card := by rw [Finset.card_range]
    have hdiff_eq : (p : ℝ)⁻¹ * Bz - Iemp = -(p : ℝ)⁻¹ * ∑ i ∈ bad, g (lam i) := by
      dsimp only [Iemp]
      rw [neg_mul, ← mul_neg, ← mul_sub]; congr 1
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      dsimp only [bad]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (if r ≤ i.val ∧ i.val ∉ S then (lam i - z)⁻¹ else 0) - g (lam i) =
        if i.val < r ∨ i.val ∈ S then -g (lam i) else 0
      by_cases hb : i.val < r ∨ i.val ∈ S
      · have hnb : ¬ (r ≤ i.val ∧ i.val ∉ S) := fun ⟨h1, h2⟩ ↦ hb.elim (not_lt.mpr h1) h2
        simp [hb, hnb]
      · push Not at hb
        have hm := hbulk_eig i hb.1
        have hg_eq : g (lam i) = (lam i - z)⁻¹ := by
          dsimp only [g]; rw [min_eq_left hm.2, max_eq_right hm.1]
        simp [hb.1, hb.2, hg_eq]
    rw [hdiff_eq, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hp_pos)]
    have hsum_bad : |∑ i ∈ bad, g (lam i)| ≤ (bad.card : ℝ) * Δ⁻¹ :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦
        clampedStieltjes_abs_le hu hΔ (by linarith) (lam i)).trans_eq (by simp)
    calc (p : ℝ)⁻¹ * |∑ i ∈ bad, g (lam i)|
        ≤ (p : ℝ)⁻¹ * ((bad.card : ℝ) * Δ⁻¹) :=
          mul_le_mul_of_nonneg_left hsum_bad (inv_nonneg.mpr hp_pos.le)
      _ ≤ (p : ℝ)⁻¹ * (((r + S.card : ℕ) : ℝ) * Δ⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_bad) (inv_nonneg.mpr hΔ.le))
            (inv_nonneg.mpr hp_pos.le)
      _ = ((r + S.card : ℕ) : ℝ) * Δ⁻¹ / (p : ℝ) := by ring
  rw [show empiricalStieltjesExclude hM.isHermitian S w - Iemp =
      (m : ℝ)⁻¹ * Ahead + ((m : ℝ)⁻¹ - (p : ℝ)⁻¹) * Bw +
        ((p : ℝ)⁻¹ * Bw - (p : ℝ)⁻¹ * Bz) + ((p : ℝ)⁻¹ * Bz - Iemp) by rw [hsplit]; ring]
  linarith [abs_add_le ((m : ℝ)⁻¹ * Ahead + ((m : ℝ)⁻¹ - (p : ℝ)⁻¹) * Bw +
      ((p : ℝ)⁻¹ * Bw - (p : ℝ)⁻¹ * Bz)) ((p : ℝ)⁻¹ * Bz - Iemp),
    abs_add_le ((m : ℝ)⁻¹ * Ahead + ((m : ℝ)⁻¹ - (p : ℝ)⁻¹) * Bw)
      ((p : ℝ)⁻¹ * Bw - (p : ℝ)⁻¹ * Bz),
    abs_add_le ((m : ℝ)⁻¹ * Ahead) (((m : ℝ)⁻¹ - (p : ℝ)⁻¹) * Bw)]

private lemma tendstoInMeasure_neg_inv_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {a : ℝ} (hf : TendstoInMeasure P f atTop (fun _ ↦ a)) (ha : a ≠ 0) :
    TendstoInMeasure P (fun k ω ↦ -(f k ω)⁻¹) atTop (fun _ ↦ -a⁻¹) :=
  tendstoInMeasure_comp_continuousAt_const (φ := fun x : ℝ ↦ -x⁻¹) hf
    (ContinuousAt.neg (ContinuousAt.inv₀ continuousAt_id ha))

private lemma tendstoInMeasure_mul_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : ℕ → Ω → ℝ} {a b : ℝ} (hf : TendstoInMeasure P f atTop (fun _ ↦ a))
    (hg : TendstoInMeasure P g atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun k ω ↦ f k ω * g k ω) atTop (fun _ ↦ a * b) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  set δ₁ : ℝ := min 1 (ε / (2 * (|b| + 1)))
  set δ₂ : ℝ := ε / (2 * (|a| + 1))
  have hδ₁ : 0 < δ₁ := lt_min one_pos (by positivity)
  have hδ₂ : 0 < δ₂ := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hf δ₁ hδ₁).add (hg δ₂ hδ₂)) (fun _ ↦ bot_le) fun k ↦
    (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.norm_eq_abs] at hω ⊢
  by_contra hlt
  push Not at hlt
  have h1 : |f k ω - a| * |b| < ε / 2 := by
    have hle : δ₁ ≤ ε / (2 * (|b| + 1)) := min_le_right _ _
    have hmul : |f k ω - a| * |b| < (ε / (2 * (|b| + 1))) * (|b| + 1) := by
      calc |f k ω - a| * |b| ≤ |f k ω - a| * (|b| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < δ₁ * (|b| + 1) := mul_lt_mul_of_pos_right hlt.1 (by positivity)
        _ ≤ (ε / (2 * (|b| + 1))) * (|b| + 1) := mul_le_mul_of_nonneg_right hle (by positivity)
    have hsimp : (ε / (2 * (|b| + 1))) * (|b| + 1) = ε / 2 := by
      field_simp [show |b| + 1 ≠ 0 by positivity]
    linarith
  have h2 : |f k ω| * |g k ω - b| < ε / 2 := by
    have hfk : |f k ω| ≤ |a| + 1 := by
      have h1' : |f k ω - a| < 1 := hlt.1.trans_le (min_le_left _ _)
      linarith [abs_sub_abs_le_abs_sub (f k ω) a]
    have hmul : |f k ω| * |g k ω - b| < (|a| + 1) * δ₂ :=
      (mul_le_mul_of_nonneg_right hfk (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hlt.2 (by positivity))
    have hsimp : (|a| + 1) * δ₂ = ε / 2 := by
      dsimp only [δ₂]; field_simp [show |a| + 1 ≠ 0 by positivity]
    linarith
  have htri : |f k ω * g k ω - a * b| ≤ |f k ω| * |g k ω - b| + |f k ω - a| * |b| := by
    rw [show f k ω * g k ω - a * b = f k ω * (g k ω - b) + (f k ω - a) * b by ring]
    simpa [abs_mul] using abs_add_le (f k ω * (g k ω - b)) ((f k ω - a) * b)
  linarith

private lemma tendstoInMeasure_neg_inv_mul_sqrt_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : ℕ → Ω → ℝ} {a b : ℝ} (hf : TendstoInMeasure P f atTop (fun _ ↦ a))
    (hg : TendstoInMeasure P g atTop (fun _ ↦ b)) (hab : a * Real.sqrt b ≠ 0) :
    TendstoInMeasure P (fun k ω ↦ -(f k ω * Real.sqrt (g k ω))⁻¹) atTop
      (fun _ ↦ -(a * Real.sqrt b)⁻¹) :=
  tendstoInMeasure_neg_inv_const
    (tendstoInMeasure_mul_const hf
      (tendstoInMeasure_comp_continuousAt_const (φ := Real.sqrt) hg
        Real.continuous_sqrt.continuousAt)) hab

end EmpiricalStieltjesProofHelpers

section EmpiricalStieltjesConsistency

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
  {A : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {F : Measure ℝ} {zSeq : ℕ → Ω → ℝ} {z : ℝ}

/-- **General Leave-`S`-Out Empirical Stieltjes Consistency Theorem** (Bai–Ding 2012; Yao–Zheng–Bai
2015): for positive-semidefinite random matrices `A k` of size `p k → ∞` whose empirical spectral
distribution converges in probability to `F`, with bulk edge control at index `r`, spectral
evaluation `zSeq → z > upperSupportEdge F` in probability, and probabilistic separation from `zSeq`
for all unexcluded spikes `i < r` (`i ∉ S`), the leave-`S`-out empirical Stieltjes transform
converges in probability to `∫ t, (t - z)⁻¹ ∂F`. -/
theorem tendstoInMeasure_empiricalStieltjesExclude
    (hp : Tendsto p atTop atTop) (hpsd : ∀ k ω, (A k ω).PosSemidef)
    (hF : IsCompactNonnegProbMeasure F)
    (hlsd : HasLimitingSpectralDistributionInProb P (fun k ω ↦ (hpsd k ω).isHermitian) F)
    (hz : TendstoInMeasure P zSeq atTop (fun _ ↦ z)) (hz_gt : upperSupportEdge F < z)
    (S : Finset ℕ) (r : ℕ)
    (hbulk : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun k ↦ P {ω | upperSupportEdge F + δ < (hpsd k ω).isHermitian.nthEigenvalue r})
        atTop (𝓝 0))
    (hsep : ∀ i < r, i ∉ S → ∃ η : ℝ, 0 < η ∧
      Tendsto (fun k ↦ P {ω | |(hpsd k ω).isHermitian.nthEigenvalue i - zSeq k ω| < η})
        atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun k ω ↦ empiricalStieltjesExclude (hpsd k ω).isHermitian S (zSeq k ω))
      atTop (fun _ ↦ ∫ t : ℝ, (t - z)⁻¹ ∂F) := by
  let u : ℝ := upperSupportEdge F
  have hu : 0 ≤ u := hF.upperSupportEdge_nonneg
  let Δ : ℝ := (z - u) / 3
  have hΔ : 0 < Δ := by dsimp [Δ, u]; linarith
  have huz : u + 3 * Δ ≤ z := by dsimp [Δ]; linarith
  let g : ℝ → ℝ := fun t ↦ (max 0 (min t (u + Δ)) - z)⁻¹
  have hg_F : ∫ t : ℝ, g t ∂F = ∫ t : ℝ, (t - z)⁻¹ ∂F :=
    integral_congr_ae <| hF.ae_mem_Icc_upperSupportEdge.mono fun t ⟨ht0, htu⟩ ↦ by
      dsimp only [g]; rw [min_eq_left (htu.trans (by dsimp [u]; linarith)), max_eq_right ht0]
  have hIemp_lim : TendstoInMeasure P
      (fun k ω ↦ (p k : ℝ)⁻¹ * ∑ i : Fin (p k), g ((hpsd k ω).isHermitian.nthEigenvalue i.val))
      atTop (fun _ ↦ ∫ t : ℝ, (t - z)⁻¹ ∂F) := by
    have hg_cont : Continuous g := clampedStieltjes_continuous hu hΔ (by linarith)
    have hport :=
      HasLimitingSpectralDistributionInProb.tendstoInMeasure_integral_of_continuous_eq_const
        hlsd hg_cont (a := 0) (b := u + Δ) (by linarith)
        (fun t ht ↦ by
          dsimp only [g]
          rw [min_eq_left (ht.trans (by linarith)), max_eq_left ht,
            min_eq_left (by linarith : (0 : ℝ) ≤ u + Δ), max_self])
        (fun t ht ↦ by dsimp only [g]; rw [min_eq_right ht, min_self])
    rw [hg_F] at hport
    exact hport.congr_left fun k ↦ ae_of_all _ fun ω ↦
      integral_spectralMeasure_eq_sum_nthEigenvalue (hpsd k ω).isHermitian g
  let T : Finset ℕ := (Finset.range r).filter (· ∉ S)
  have hsep' : ∀ i : ℕ, ∃ η : ℝ, 0 < η ∧ (i ∈ T →
      Tendsto (fun k ↦ P {ω | |(hpsd k ω).isHermitian.nthEigenvalue i - zSeq k ω| < η})
        atTop (𝓝 0)) := fun i ↦ by
    by_cases hi : i ∈ T
    · rcases Finset.mem_filter.mp hi with ⟨hr, hS⟩
      obtain ⟨η, hη, ht⟩ := hsep i (Finset.mem_range.mp hr) hS
      exact ⟨η, hη, fun _ ↦ ht⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hi⟩
  choose η hη_pos hη_lim using hsep'
  let Chead : ℝ := ∑ i ∈ T, (η i)⁻¹
  rw [tendstoInMeasure_iff_norm]; intro ε hε
  let δz : ℝ := min Δ ((ε / 6) * Δ ^ 2)
  have hδz_pos : 0 < δz := lt_min hΔ (by positivity)
  have hδz_err : δz / Δ ^ 2 ≤ ε / 6 := (div_le_iff₀ (sq_pos_of_pos hΔ)).mpr (min_le_right _ _)
  have hp_sub_top : Tendsto (fun k ↦ ((p k - S.card : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp <| tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hp (b + S.card)
      exact ⟨N, fun k hk ↦ by have := hN k hk; omega⟩
  have hev_head : ∀ᶠ k in atTop, ((p k - S.card : ℕ) : ℝ)⁻¹ * Chead < ε / 6 :=
    (by simpa using (tendsto_inv_atTop_zero.comp hp_sub_top).mul_const Chead :
      Tendsto (fun k ↦ ((p k - S.card : ℕ) : ℝ)⁻¹ * Chead) atTop (𝓝 0)).eventually
      (gt_mem_nhds (by positivity))
  have hev_card : ∀ᶠ k in atTop, (S.card : ℝ) * Δ⁻¹ / ((p k - S.card : ℕ) : ℝ) < ε / 6 :=
    (tendsto_const_nhds.div_atTop hp_sub_top).eventually (gt_mem_nhds (by positivity))
  have hev_bad : ∀ᶠ k in atTop, ((r + S.card : ℕ) : ℝ) * Δ⁻¹ / (p k : ℝ) < ε / 6 :=
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hp)).eventually
      (gt_mem_nhds (by positivity))
  have h1 : Tendsto (fun k ↦ P {ω | δz ≤ |zSeq k ω - z|}) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using (tendstoInMeasure_iff_norm.mp hz) δz hδz_pos
  have h3 : Tendsto (fun k ↦ P {ω | ε / 6 ≤ |(p k : ℝ)⁻¹ *
      (∑ i : Fin (p k), g ((hpsd k ω).isHermitian.nthEigenvalue i.val)) -
        ∫ t : ℝ, (t - z)⁻¹ ∂F|}) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using (tendstoInMeasure_iff_norm.mp hIemp_lim) (ε / 6) (by positivity)
  have h4 : Tendsto (fun k ↦ ∑ i ∈ T,
      P {ω | |(hpsd k ω).isHermitian.nthEigenvalue i - zSeq k ω| < η i}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum T fun i hi ↦ hη_lim i hi
  have hsum_zero : Tendsto (fun k ↦ P {ω | δz ≤ |zSeq k ω - z|} +
      P {ω | u + Δ < (hpsd k ω).isHermitian.nthEigenvalue r} +
      P {ω | ε / 6 ≤ |(p k : ℝ)⁻¹ *
        (∑ i : Fin (p k), g ((hpsd k ω).isHermitian.nthEigenvalue i.val)) -
          ∫ t : ℝ, (t - z)⁻¹ ∂F|} +
      ∑ i ∈ T, P {ω | |(hpsd k ω).isHermitian.nthEigenvalue i - zSeq k ω| < η i})
      atTop (𝓝 0) := by simpa using ((h1.add (hbulk Δ hΔ)).add h3).add h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hp.eventually_gt_atTop S.card, hev_head, hev_card, hev_bad] with
    k hpS hhd hcd hbd
  let E1 : Set Ω := {ω | δz ≤ |zSeq k ω - z|}
  let E2 : Set Ω := {ω | u + Δ < (hpsd k ω).isHermitian.nthEigenvalue r}
  let E3 : Set Ω := {ω | ε / 6 ≤ |(p k : ℝ)⁻¹ *
      (∑ i : Fin (p k), g ((hpsd k ω).isHermitian.nthEigenvalue i.val)) -
        ∫ t : ℝ, (t - z)⁻¹ ∂F|}
  let E4 : Set Ω := ⋃ i ∈ T, {ω | |(hpsd k ω).isHermitian.nthEigenvalue i - zSeq k ω| < η i}
  have hsub : {ω : Ω | ε ≤ ‖empiricalStieltjesExclude (hpsd k ω).isHermitian S (zSeq k ω) -
      ∫ t : ℝ, (t - z)⁻¹ ∂F‖} ⊆ ((E1 ∪ E2) ∪ E3) ∪ E4 := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, not_or, E1, E2, E3, E4, Set.mem_iUnion, Set.mem_ofPred_eq,
      not_exists, not_le, not_lt] at hnot
    rcases hnot with ⟨⟨⟨hw, hbk⟩, himp⟩, hsp⟩
    have herr := empiricalStieltjesExclude_error_bound (hpsd k ω) (S := S) (r := r)
      hu hΔ huz (min_le_left _ _) hw hpS hbk (fun i _ ↦ hη_pos i) (fun i hi ↦ hsp i hi)
    have htri := abs_sub_le (empiricalStieltjesExclude (hpsd k ω).isHermitian S (zSeq k ω))
      ((p k : ℝ)⁻¹ * ∑ i : Fin (p k), g ((hpsd k ω).isHermitian.nthEigenvalue i.val))
      (∫ t : ℝ, (t - z)⁻¹ ∂F)
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω; linarith
  calc P {ω : Ω | ε ≤ ‖empiricalStieltjesExclude (hpsd k ω).isHermitian S (zSeq k ω) -
          ∫ t : ℝ, (t - z)⁻¹ ∂F‖}
      ≤ P (((E1 ∪ E2) ∪ E3) ∪ E4) := measure_mono hsub
    _ ≤ P E1 + P E2 + P E3 + P E4 := by
        calc P (((E1 ∪ E2) ∪ E3) ∪ E4) ≤ P ((E1 ∪ E2) ∪ E3) + P E4 := measure_union_le _ _
          _ ≤ (P (E1 ∪ E2) + P E3) + P E4 := by gcongr; exact measure_union_le _ _
          _ ≤ P E1 + P E2 + P E3 + P E4 := by gcongr; exact measure_union_le _ _
    _ ≤ P E1 + P E2 + P E3 +
          ∑ i ∈ T, P {ω | |(hpsd k ω).isHermitian.nthEigenvalue i - zSeq k ω| < η i} := by
        gcongr; exact measure_biUnion_finset_le T _

/-- **Leave-`S`-Out Companion Empirical Stieltjes Consistency**: under the same hypotheses as
`tendstoInMeasure_empiricalStieltjesExclude` together with `cSeq → c`, the companion empirical
Stieltjes transform converges in probability to `companionStieltjesReal c F z`. -/
theorem tendstoInMeasure_companionEmpiricalStieltjesExclude
    (hp : Tendsto p atTop atTop) (hpsd : ∀ k ω, (A k ω).PosSemidef)
    (hF : IsCompactNonnegProbMeasure F)
    (hlsd : HasLimitingSpectralDistributionInProb P (fun k ω ↦ (hpsd k ω).isHermitian) F)
    {cSeq : ℕ → ℝ} {c : ℝ} (hc : Tendsto cSeq atTop (𝓝 c))
    (hz : TendstoInMeasure P zSeq atTop (fun _ ↦ z)) (hz_gt : upperSupportEdge F < z)
    (S : Finset ℕ) (r : ℕ)
    (hbulk : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun k ↦ P {ω | upperSupportEdge F + δ < (hpsd k ω).isHermitian.nthEigenvalue r})
        atTop (𝓝 0))
    (hsep : ∀ i < r, i ∉ S → ∃ η : ℝ, 0 < η ∧
      Tendsto (fun k ↦ P {ω | |(hpsd k ω).isHermitian.nthEigenvalue i - zSeq k ω| < η})
        atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun k ω ↦ companionEmpiricalStieltjesExclude (hpsd k ω).isHermitian (cSeq k) S (zSeq k ω))
      atTop (fun _ ↦ companionStieltjesReal c F z) := by
  have hz_ne : z ≠ 0 := (hF.upperSupportEdge_nonneg.trans_lt hz_gt).ne'
  have hm := tendstoInMeasure_empiricalStieltjesExclude hp hpsd hF hlsd hz hz_gt S r hbulk hsep
  have htriple := tendstoInMeasure_prodMk_const
    (tendstoInMeasure_prodMk_const (tendstoInMeasure_const_seq hc) hm) hz
  have hcont : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 * q.1.2 + (q.1.1 - 1) / q.2)
      ((c, ∫ t : ℝ, (t - z)⁻¹ ∂F), z) :=
    (((continuous_fst.comp continuous_fst).mul
      (continuous_snd.comp continuous_fst)).continuousAt).add
      ((((continuous_fst.comp continuous_fst).sub continuous_const).continuousAt).div
        continuous_snd.continuousAt hz_ne)
  simpa only [companionEmpiricalStieltjesExclude_def, companionStieltjesReal_def] using
    tendstoInMeasure_comp_continuousAt_const
      (φ := fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 * q.1.2 + (q.1.1 - 1) / q.2) htriple hcont

/-- **Upper-Tail Companion Empirical Stieltjes Consistency** (general aspect-ratio sequence
`cSeq → c`): specialization of `tendstoInMeasure_companionEmpiricalStieltjesExclude` to
`S = Finset.range (j + 1)`, requiring separation only for strictly smaller spikes `j < i < r`. -/
theorem tendstoInMeasure_upperTailCompanionStieltjes
    (hp : Tendsto p atTop atTop) (hpsd : ∀ k ω, (A k ω).PosSemidef)
    (hF : IsCompactNonnegProbMeasure F)
    (hlsd : HasLimitingSpectralDistributionInProb P (fun k ω ↦ (hpsd k ω).isHermitian) F)
    {cSeq : ℕ → ℝ} {c : ℝ} (hc : Tendsto cSeq atTop (𝓝 c))
    (hz : TendstoInMeasure P zSeq atTop (fun _ ↦ z)) (hz_gt : upperSupportEdge F < z) (j r : ℕ)
    (hbulk : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun k ↦ P {ω | upperSupportEdge F + δ < (hpsd k ω).isHermitian.nthEigenvalue r})
        atTop (𝓝 0))
    (hsep : ∀ i, j < i → i < r → ∃ η : ℝ, 0 < η ∧
      Tendsto (fun k ↦ P {ω | |(hpsd k ω).isHermitian.nthEigenvalue i - zSeq k ω| < η})
        atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun k ω ↦ upperTailCompanionStieltjes (hpsd k ω).isHermitian (cSeq k) j (zSeq k ω))
      atTop (fun _ ↦ companionStieltjesReal c F z) :=
  tendstoInMeasure_companionEmpiricalStieltjesExclude hp hpsd hF hlsd hc hz hz_gt
    (Finset.range (j + 1)) r hbulk fun i hir hiS ↦
      hsep i (by rw [Finset.mem_range] at hiS; omega) hir

/-- **Upper-Tail Companion Empirical Stieltjes Consistency** (fixed aspect ratio `c`):
specialization of `tendstoInMeasure_upperTailCompanionStieltjes` to a constant aspect ratio `c`. -/
theorem tendstoInMeasure_upperTailCompanionStieltjes_const
    (hp : Tendsto p atTop atTop) (hpsd : ∀ k ω, (A k ω).PosSemidef)
    (hF : IsCompactNonnegProbMeasure F)
    (hlsd : HasLimitingSpectralDistributionInProb P (fun k ω ↦ (hpsd k ω).isHermitian) F)
    (c : ℝ) (hz : TendstoInMeasure P zSeq atTop (fun _ ↦ z))
    (hz_gt : upperSupportEdge F < z) (j r : ℕ)
    (hbulk : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun k ↦ P {ω | upperSupportEdge F + δ < (hpsd k ω).isHermitian.nthEigenvalue r})
        atTop (𝓝 0))
    (hsep : ∀ i, j < i → i < r → ∃ η : ℝ, 0 < η ∧
      Tendsto (fun k ↦ P {ω | |(hpsd k ω).isHermitian.nthEigenvalue i - zSeq k ω| < η})
        atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun k ω ↦ upperTailCompanionStieltjes (hpsd k ω).isHermitian c j (zSeq k ω))
      atTop (fun _ ↦ companionStieltjesReal c F z) :=
  tendstoInMeasure_upperTailCompanionStieltjes hp hpsd hF hlsd tendsto_const_nhds hz hz_gt j r
    hbulk hsep

/-- **Negative-reciprocal companion empirical Stieltjes consistency**: for `0 ≤ c`,
`-(companionEmpiricalStieltjesExclude ... )⁻¹` converges in probability to
`-(companionStieltjesReal c F z)⁻¹`. -/
theorem tendstoInMeasure_neg_inv_companionEmpiricalStieltjesExclude
    (hp : Tendsto p atTop atTop) (hpsd : ∀ k ω, (A k ω).PosSemidef)
    (hF : IsCompactNonnegProbMeasure F)
    (hlsd : HasLimitingSpectralDistributionInProb P (fun k ω ↦ (hpsd k ω).isHermitian) F)
    {cSeq : ℕ → ℝ} {c : ℝ} (hc_nonneg : 0 ≤ c) (hc : Tendsto cSeq atTop (𝓝 c))
    (hz : TendstoInMeasure P zSeq atTop (fun _ ↦ z)) (hz_gt : upperSupportEdge F < z)
    (S : Finset ℕ) (r : ℕ)
    (hbulk : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun k ↦ P {ω | upperSupportEdge F + δ < (hpsd k ω).isHermitian.nthEigenvalue r})
        atTop (𝓝 0))
    (hsep : ∀ i < r, i ∉ S → ∃ η : ℝ, 0 < η ∧
      Tendsto (fun k ↦ P {ω | |(hpsd k ω).isHermitian.nthEigenvalue i - zSeq k ω| < η})
        atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun k ω ↦ -(companionEmpiricalStieltjesExclude (hpsd k ω).isHermitian
        (cSeq k) S (zSeq k ω))⁻¹)
      atTop (fun _ ↦ -(companionStieltjesReal c F z)⁻¹) :=
  tendstoInMeasure_neg_inv_const
    (tendstoInMeasure_companionEmpiricalStieltjesExclude hp hpsd hF hlsd hc hz hz_gt S r
      hbulk hsep)
    (companionStieltjesReal_neg hF hc_nonneg hz_gt).ne

/-- **Two-stage spike-estimator consistency transfer**: for `0 ≤ c`,
`-(companionEmpiricalStieltjesExclude ... * Real.sqrt (zSeq k ω))⁻¹` converges in probability to
`-(companionStieltjesReal c F z * Real.sqrt z)⁻¹`. -/
theorem tendstoInMeasure_neg_inv_mul_sqrt_companionEmpiricalStieltjesExclude
    (hp : Tendsto p atTop atTop) (hpsd : ∀ k ω, (A k ω).PosSemidef)
    (hF : IsCompactNonnegProbMeasure F)
    (hlsd : HasLimitingSpectralDistributionInProb P (fun k ω ↦ (hpsd k ω).isHermitian) F)
    {cSeq : ℕ → ℝ} {c : ℝ} (hc_nonneg : 0 ≤ c) (hc : Tendsto cSeq atTop (𝓝 c))
    (hz : TendstoInMeasure P zSeq atTop (fun _ ↦ z)) (hz_gt : upperSupportEdge F < z)
    (S : Finset ℕ) (r : ℕ)
    (hbulk : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun k ↦ P {ω | upperSupportEdge F + δ < (hpsd k ω).isHermitian.nthEigenvalue r})
        atTop (𝓝 0))
    (hsep : ∀ i < r, i ∉ S → ∃ η : ℝ, 0 < η ∧
      Tendsto (fun k ↦ P {ω | |(hpsd k ω).isHermitian.nthEigenvalue i - zSeq k ω| < η})
        atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun k ω ↦ -(companionEmpiricalStieltjesExclude (hpsd k ω).isHermitian
        (cSeq k) S (zSeq k ω) * Real.sqrt (zSeq k ω))⁻¹)
      atTop (fun _ ↦ -(companionStieltjesReal c F z * Real.sqrt z)⁻¹) :=
  tendstoInMeasure_neg_inv_mul_sqrt_const
    (tendstoInMeasure_companionEmpiricalStieltjesExclude hp hpsd hF hlsd hc hz hz_gt S r
      hbulk hsep)
    hz
    (mul_ne_zero (companionStieltjesReal_neg hF hc_nonneg hz_gt).ne
      (Real.sqrt_pos.mpr (hF.upperSupportEdge_nonneg.trans_lt hz_gt)).ne')

/-- Upper-tail specialization of
`tendstoInMeasure_neg_inv_mul_sqrt_companionEmpiricalStieltjesExclude` for
`S = Finset.range (j + 1)`. -/
theorem tendstoInMeasure_neg_inv_mul_sqrt_upperTailCompanionStieltjes
    (hp : Tendsto p atTop atTop) (hpsd : ∀ k ω, (A k ω).PosSemidef)
    (hF : IsCompactNonnegProbMeasure F)
    (hlsd : HasLimitingSpectralDistributionInProb P (fun k ω ↦ (hpsd k ω).isHermitian) F)
    {cSeq : ℕ → ℝ} {c : ℝ} (hc_nonneg : 0 ≤ c) (hc : Tendsto cSeq atTop (𝓝 c))
    (hz : TendstoInMeasure P zSeq atTop (fun _ ↦ z)) (hz_gt : upperSupportEdge F < z) (j r : ℕ)
    (hbulk : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun k ↦ P {ω | upperSupportEdge F + δ < (hpsd k ω).isHermitian.nthEigenvalue r})
        atTop (𝓝 0))
    (hsep : ∀ i, j < i → i < r → ∃ η : ℝ, 0 < η ∧
      Tendsto (fun k ↦ P {ω | |(hpsd k ω).isHermitian.nthEigenvalue i - zSeq k ω| < η})
        atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun k ω ↦ -(upperTailCompanionStieltjes (hpsd k ω).isHermitian (cSeq k) j (zSeq k ω) *
        Real.sqrt (zSeq k ω))⁻¹)
      atTop (fun _ ↦ -(companionStieltjesReal c F z * Real.sqrt z)⁻¹) :=
  tendstoInMeasure_neg_inv_mul_sqrt_companionEmpiricalStieltjesExclude hp hpsd hF hlsd hc_nonneg
    hc hz hz_gt (Finset.range (j + 1)) r hbulk fun i hir hiS ↦
      hsep i (by rw [Finset.mem_range] at hiS; omega) hir

end EmpiricalStieltjesConsistency

end PaperLib.ProbabilityTheory
